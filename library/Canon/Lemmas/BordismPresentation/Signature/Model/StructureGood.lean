/-
The structure cells of the componentwise-signature bordism bicategory are good.
-/
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.BordismPresentation.Signature.Model.BoundingGluing

/-!
# The structure cells are good

The associators of the compositions and the comparisons of the tensor product with the
compositions only regroup pieces, and their diffeomorphisms regroup the bounding 3-manifolds in
the same way.  So every representative of these 2-cells, of their inverses and of the identity
2-cells is good at both ends.

## Main definitions

* `BordismPresentation.Signature.IsGoodCell`.

## Main results

* `isGoodCell_id`, `isGoodCell_associator`, `isGoodCell_tensorComp`: with the inverses.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff CategoryTheory.Prod
open Set Function Topology BordismB BordismB.CSig Bordism

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- Every representative of the 2-cell is good at both ends. -/
def IsGoodCell {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  ∀ x, TwoClass.mk x = B.hom₂ η → IsTargetGood x ∧ IsSourceGood x

/-- The inverse of an invertible 2-cell over a mapping cylinder is over that of the inverse
diffeomorphism. -/
theorem bordismClass_inv {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ≅ g)
    {P : CollarDiffeo (B.hom f).bordism (B.hom g).bordism}
    (hP : (B.hom₂ η.hom).bordismClass = TwoBordism.Class.ofDiffeo P) :
    (B.hom₂ η.inv).bordismClass = TwoBordism.Class.ofDiffeo P.symm := by
  have h₁ := (B.cells.isVComp η.hom η.inv).eq_vcomp
  rw [η.hom_inv_id, B.cells.hom₂_id, hP] at h₁
  calc (B.hom₂ η.inv).bordismClass
      = TwoBordism.Class.vcomp (TwoBordism.Class.id _) (B.hom₂ η.inv).bordismClass :=
        (TwoBordism.Class.id_vcomp _).symm
    _ = TwoBordism.Class.vcomp
          (TwoBordism.Class.vcomp (TwoBordism.Class.ofDiffeo P.symm) (.ofDiffeo P))
          (B.hom₂ η.inv).bordismClass := by
        rw [TwoBordism.Class.vcomp_ofDiffeo, ← TwoBordism.Class.ofDiffeo_refl,
          show P.symm.trans P = CollarDiffeo.refl _ from
            CollarDiffeo.ext fun q => P.toDiffeomorph.apply_symm_apply q]
    _ = _ := by rw [TwoBordism.Class.vcomp_assoc, ← h₁, TwoBordism.Class.vcomp_id]

/-- An invertible 2-cell over the mapping cylinder of a diffeomorphism which extends over the
bounding 3-manifolds is good, and so is its inverse. -/
theorem isGoodCell_of_extends {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ≅ g)
    {ψ : (B.hom f).bordism.carrier → (B.hom g).bordism.carrier}
    (hψ : (B.hom₂ η.hom).bordismClass.IsMappingCylinder ψ)
    (hext : ExtendsOverBounding (f := B.hom f) (g := B.hom g) ψ) :
    IsGoodCell η.hom ∧ IsGoodCell η.inv := by
  obtain ⟨P, hP, he⟩ := hψ.exists_eq_ofDiffeo
  have hψP : ψ = P := funext fun q => (hP q).symm
  subst hψP
  refine ⟨fun x hx => hext.isGood (x := x) ?_, fun x hx => hext.symm.isGood (x := x) ?_⟩
  · rw [← hx] at hψ
    exact hψ
  · have e := bordismClass_inv η he
    rw [← hx] at e
    show (TwoClass.mk x).bordismClass.IsMappingCylinder _
    rw [e]
    exact TwoBordism.Class.isMappingCylinder_ofDiffeo _

/-- The identity 2-cells are good. -/
theorem isGoodCell_id {a b : B.toSymMonBicat.carrier} (f : a ⟶ b) : IsGoodCell (B := B) (𝟙 f) := by
  refine (isGoodCell_of_extends (Iso.refl f) (ψ := id) ?_ ?_).1
  · show (B.hom₂ (𝟙 f)).bordismClass.IsMappingCylinder id
    rw [B.cells.hom₂_id, ← TwoBordism.Class.ofDiffeo_refl]
    exact TwoBordism.Class.isMappingCylinder_ofDiffeo _
  · exact ⟨⟨id, continuous_id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      id, continuous_id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **The associators are good**, with their inverses. -/
theorem isGoodCell_associator {a b c d : B.toSymMonBicat.carrier} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : IsGoodCell (α_ f g h).hom ∧ IsGoodCell (α_ f g h).inv := by
  obtain ⟨Θ, hΘ, e₁, e₂, e₃⟩ := B.cells.associator f g h
  refine isGoodCell_of_extends (α_ f g h) hΘ ?_
  set K := B.bicategoryCells
  obtain ⟨hfgG, -, fgI, fgS, fgS', fgO⟩ := K.isGluing f g
  obtain ⟨hghG, -, ghI, ghS, ghS', ghO⟩ := K.isGluing g h
  obtain ⟨hlG, -, lI, lS, lS', lO⟩ := K.isGluing (f ≫ g) h
  obtain ⟨hrG, -, rI, rS, rS', rO⟩ := K.isGluing f (g ≫ h)
  -- where the factors meet in the two composites
  have glue : ∀ {a b c : B.toSymMonBicat.carrier} (u : a ⟶ b) (v : b ⟶ c) (p),
      K.boundInl u v ((B.hom u).boundaryIncl ((B.hom u).inclOut p)) =
        K.boundInr u v ((B.hom v).boundaryIncl ((B.hom v).inclIn p)) := fun u v p =>
    ((K.isGluing u v).2.1.2.2.1.2 _ _).2 ⟨p, rfl, rfl⟩
  have cont : ∀ {a b c : B.toSymMonBicat.carrier} (u : a ⟶ b) (v : b ⟶ c),
      Continuous (K.boundInl u v) ∧ Continuous (K.boundInr u v) := fun u v =>
    (K.isGluing u v).2.1.1
  have cl := cont (f ≫ g) h
  have cr := cont f (g ≫ h)
  constructor
  · obtain ⟨w, hw, w₁, w₂⟩ := exists_boundingMap_of_isGluing (K.isGluing f g) cr.1
      (cr.2.comp (cont g h).1) fun p => (glue f (g ≫ h) p).trans
          (congrArg (K.boundInr f (g ≫ h)) (ghI p))
    obtain ⟨Φ, hΦ, Φ₁, Φ₂⟩ := exists_boundingMap_of_isGluing (K.isGluing (f ≫ g) h) hw
      (cr.2.comp (cont g h).2) fun p => by
        rw [fgO p, w₂]
        exact congrArg (K.boundInr f (g ≫ h)) (glue g h p)
    refine ⟨Φ, hΦ, fun p => by rw [lI, Φ₁, fgI, w₁, rI], fun p => ?_,
      fun p => by rw [lO, Φ₂, rO, ghO]; rfl⟩
    rcases hlG.range_union.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [lS, Φ₁]
      rcases hfgG.range_union.ge (mem_univ q) with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [fgS, w₁, e₁, rS]
      · rw [fgS', w₂, e₂, rS', ghS]
        rfl
    · rw [lS', Φ₂, e₃, rS', ghS']
      rfl
  · obtain ⟨w, hw, w₁, w₂⟩ := exists_boundingMap_of_isGluing (K.isGluing g h)
      (cl.1.comp (cont f g).2) cl.2 fun p => by
        rw [comp_apply, ← glue (f ≫ g) h p, fgO]
    obtain ⟨Φ, hΦ, Φ₁, Φ₂⟩ := exists_boundingMap_of_isGluing (K.isGluing f (g ≫ h))
      (cl.1.comp (cont f g).1) hw fun p =>
        ((congrArg (K.boundInl (f ≫ g) h) (glue f g p)).trans (w₁ _).symm).trans
          (congrArg w (ghI p).symm)
    refine ⟨Φ, hΦ, fun p => by rw [rI, Φ₁, lI, fgI]; rfl, fun p => ?_,
      fun p => by rw [rO, Φ₂, ghO, w₂, lO]⟩
    rcases hlG.range_union.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [lS]
      rcases hfgG.range_union.ge (mem_univ q) with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [fgS, e₁, rS, Φ₁]
        rfl
      · rw [fgS', e₂, rS', Φ₂, ghS, w₁]
        rfl
    · rw [lS', e₃, rS', Φ₂, ghS', w₂]

/-- **The comparisons of the tensor product with the compositions are good**, with their
inverses. -/
theorem isGoodCell_tensorComp {a a' a'' b b' b'' : B.toSymMonBicat.carrier} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    IsGoodCell (B.toSymMonBicat.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom ∧
      IsGoodCell (B.toSymMonBicat.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).inv := by
  obtain ⟨Θ, hΘ, e₁, e₂, e₃, e₄⟩ := B.cells.tensorComp f f' g g'
  refine isGoodCell_of_extends (B.toSymMonBicat.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')) hΘ ?_
  set K := B.bicategoryCells
  let M := B.toSymMonBicat.monoidal
  obtain ⟨fG, -, fI, fS, fS', fO⟩ := K.isGluing f f'
  obtain ⟨gG, -, gI, gS, gS', gO⟩ := K.isGluing g g'
  obtain ⟨rG, -, rI, rS, rS', rO⟩ := K.isGluing (M.tensorHom f g) (M.tensorHom f' g')
  have glue : ∀ {a b c : B.toSymMonBicat.carrier} (u : a ⟶ b) (v : b ⟶ c) (p),
      K.boundInl u v ((B.hom u).boundaryIncl ((B.hom u).inclOut p)) =
        K.boundInr u v ((B.hom v).boundaryIncl ((B.hom v).inclIn p)) := fun u v p =>
    ((K.isGluing u v).2.1.2.2.1.2 _ _).2 ⟨p, rfl, rfl⟩
  obtain ⟨⟨hs, -⟩, hS, -, uS₁, uS₂, uI₁, uI₂, uO₁, uO₂, -⟩ := B.isTensorUnion.1 (f ≫ f') (g ≫ g')
  obtain ⟨⟨-, ht⟩, -, hb, vS₁, vS₂, vI₁, vI₂, vO₁, vO₂, -⟩ := B.isTensorUnion.1 f g
  obtain ⟨⟨hm, ht'⟩, -, hb', wS₁, wS₂, wI₁, wI₂, wO₁, wO₂, -⟩ := B.isTensorUnion.1 f' g'
  have cr := (K.isGluing (M.tensorHom f g) (M.tensorHom f' g')).2.1.1
  have cu := (B.isTensorUnion.1 (f ≫ f') (g ≫ g')).2.2.1
  have cv : Continuous (B.boundTensorInl f g) ∧ Continuous (B.boundTensorInr f g) :=
    ⟨hb.2.2.1.1.contMDiff.continuous, hb.2.2.2.1.contMDiff.continuous⟩
  have cw : Continuous (B.boundTensorInl f' g') ∧ Continuous (B.boundTensorInr f' g') :=
    ⟨hb'.2.2.1.1.contMDiff.continuous, hb'.2.2.2.1.contMDiff.continuous⟩
  have cl : Continuous (B.boundTensorInl (f ≫ f') (g ≫ g')) ∧
      Continuous (B.boundTensorInr (f ≫ f') (g ≫ g')) :=
    ⟨cu.2.2.1.1.contMDiff.continuous, cu.2.2.2.1.contMDiff.continuous⟩
  constructor
  · obtain ⟨w₁, hw₁, a₁, a₂⟩ := exists_boundingMap_of_isGluing (K.isGluing f f')
      (cr.1.comp cv.1) (cr.2.comp cw.1) fun p =>
        ((congrArg _ (vO₁ _ p).symm).trans (glue _ _ _)).trans (congrArg _ (wI₁ _ p))
    obtain ⟨w₂, hw₂, b₁, b₂⟩ := exists_boundingMap_of_isGluing (K.isGluing g g')
      (cr.1.comp cv.2) (cr.2.comp cw.2) fun p =>
        ((congrArg _ (vO₂ _ p).symm).trans (glue _ _ _)).trans (congrArg _ (wI₂ _ p))
    obtain ⟨Φ, hΦ, Φ₁, Φ₂⟩ := exists_boundingMap_of_isDisjointUnion
      (B.isTensorUnion.1 (f ≫ f') (g ≫ g')) hw₁ hw₂
    refine ⟨Φ, hΦ, fun p => ?_, fun p => ?_, fun p => ?_⟩
    · rcases hs.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ((congrArg Φ (uI₁ _ q)).trans (Φ₁ _)).trans ((congrArg w₁ (fI q)).trans ((a₁ _).trans
          ((congrArg _ (vI₁ _ q).symm).trans (rI _).symm)))
      · exact ((congrArg Φ (uI₂ _ q)).trans (Φ₂ _)).trans ((congrArg w₂ (gI q)).trans ((b₁ _).trans
          ((congrArg _ (vI₂ _ q).symm).trans (rI _).symm)))
    · rcases hS.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · refine ((congrArg Φ (uS₁ _ q)).trans (Φ₁ _)).trans ?_
        rcases fG.range_union.ge (mem_univ q) with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [e₁, rS]
          exact (congrArg w₁ (fS r)).trans ((a₁ _).trans (congrArg _ (vS₁ _ r).symm))
        · rw [e₂, rS']
          exact (congrArg w₁ (fS' r)).trans ((a₂ _).trans (congrArg _ (wS₁ _ r).symm))
      · refine ((congrArg Φ (uS₂ _ q)).trans (Φ₂ _)).trans ?_
        rcases gG.range_union.ge (mem_univ q) with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [e₃, rS]
          exact (congrArg w₂ (gS r)).trans ((b₁ _).trans (congrArg _ (vS₂ _ r).symm))
        · rw [e₄, rS']
          exact (congrArg w₂ (gS' r)).trans ((b₂ _).trans (congrArg _ (wS₂ _ r).symm))
    · rcases ht'.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ((congrArg Φ (uO₁ _ q)).trans (Φ₁ _)).trans ((congrArg w₁ (fO q)).trans ((a₂ _).trans
          ((congrArg _ (wO₁ _ q).symm).trans (rO _).symm)))
      · exact ((congrArg Φ (uO₂ _ q)).trans (Φ₂ _)).trans ((congrArg w₂ (gO q)).trans ((b₂ _).trans
          ((congrArg _ (wO₂ _ q).symm).trans (rO _).symm)))
  · obtain ⟨w₁, hw₁, a₁, a₂⟩ := exists_boundingMap_of_isDisjointUnion (B.isTensorUnion.1 f g)
      (cl.1.comp (K.isGluing f f').2.1.1.1) (cl.2.comp (K.isGluing g g').2.1.1.1)
    obtain ⟨w₂, hw₂, b₁, b₂⟩ := exists_boundingMap_of_isDisjointUnion (B.isTensorUnion.1 f' g')
      (cl.1.comp (K.isGluing f f').2.1.1.2) (cl.2.comp (K.isGluing g g').2.1.1.2)
    obtain ⟨Φ, hΦ, Φ₁, Φ₂⟩ := exists_boundingMap_of_isGluing
      (K.isGluing (M.tensorHom f g) (M.tensorHom f' g')) hw₁ hw₂ fun p => by
        rcases ht.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact ((congrArg w₁ (vO₁ _ q)).trans (a₁ _)).trans
            ((congrArg _ (glue f f' q)).trans ((b₁ _).symm.trans (congrArg w₂ (wI₁ _ q).symm)))
        · exact ((congrArg w₁ (vO₂ _ q)).trans (a₂ _)).trans
            ((congrArg _ (glue g g' q)).trans ((b₂ _).symm.trans (congrArg w₂ (wI₂ _ q).symm)))
    refine ⟨Φ, hΦ, fun p => ?_, fun p => ?_, fun p => ?_⟩
    · rcases hs.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact (congrArg Φ (rI _)).trans ((Φ₁ _).trans ((congrArg w₁ (vI₁ _ q)).trans ((a₁ _).trans
          ((congrArg _ (fI q).symm).trans (uI₁ _ q).symm))))
      · exact (congrArg Φ (rI _)).trans ((Φ₁ _).trans ((congrArg w₁ (vI₂ _ q)).trans ((a₂ _).trans
          ((congrArg _ (gI q).symm).trans (uI₂ _ q).symm))))
    · rcases hS.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rcases fG.range_union.ge (mem_univ q) with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [e₁, rS, Φ₁]
          exact (congrArg w₁ (vS₁ _ r)).trans ((a₁ _).trans ((congrArg _ (fS r).symm).trans
            (uS₁ _ _).symm))
        · rw [e₂, rS', Φ₂]
          exact (congrArg w₂ (wS₁ _ r)).trans ((b₁ _).trans ((congrArg _ (fS' r).symm).trans
            (uS₁ _ _).symm))
      · rcases gG.range_union.ge (mem_univ q) with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [e₃, rS, Φ₁]
          exact (congrArg w₁ (vS₂ _ r)).trans ((a₂ _).trans ((congrArg _ (gS r).symm).trans
            (uS₂ _ _).symm))
        · rw [e₄, rS', Φ₂]
          exact (congrArg w₂ (wS₂ _ r)).trans ((b₂ _).trans ((congrArg _ (gS' r).symm).trans
            (uS₂ _ _).symm))
    · rcases ht'.2.1.sup_eq_top.ge (mem_univ p) with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact (congrArg Φ (rO _)).trans ((Φ₂ _).trans ((congrArg w₂ (wO₁ _ q)).trans ((b₁ _).trans
          ((congrArg _ (fO q).symm).trans (uO₁ _ q).symm))))
      · exact (congrArg Φ (rO _)).trans ((Φ₂ _).trans ((congrArg w₂ (wO₂ _ q)).trans ((b₂ _).trans
          ((congrArg _ (gO q).symm).trans (uO₂ _ q).symm))))

end BordismPresentation.Signature

end
