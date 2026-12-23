/-
The unit of an adjunction among all 2-morphisms.
-/
import Canon.Lemmas.FurtherTheory.CircleValue.Proofs.Insertion
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowConjugate
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCellValues
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The unit of an adjunction among all 2-morphisms

In a complete 3-fold Segal space the component of the unit of an adjunction `c ⊣ a` in the space of
all 2-morphisms depends only on the component of `a` in the space of all 1-morphisms.

* `FurtherProofs.TVRT.exists_unit_conj`: units of adjunctions between equivalences.
* `FurtherProofs.TVRT.exists_inverse_arrows`: arrows of an isomorphism of the homotopy category.
* `FurtherProofs.TVRT.doubleArrow_eq_of_isUnitArrow`: the component of a unit.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion FurtherTheory BraidedDualizability BraidedDualizability.Reading
open PrTensor.BrTensPresentation (arrowsOver)
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open scoped Bicategory

universe v w w' u'

namespace FurtherProofs.TVRT

/-- Between equivalences, the unit of an adjunction is the unit of any adjunction whose right
adjoint is conjugate to the given one, whiskered. -/
theorem exists_unit_conj {B : Type u'} [Bicategory.{w, w'} B] {x y x' y' : B}
    (U : Bicategory.Equivalence x' x) (V : Bicategory.Equivalence y y') {c : x ⟶ y} {a : y ⟶ x}
    (adj : c ⊣ a) {c' : x' ⟶ y'} {a' : y' ⟶ x'} (adj' : c' ⊣ a')
    (k : a' ≅ V.inv ≫ a ≫ U.inv) :
    ∃ (ι : 𝟙 x' ≅ U.hom ≫ 𝟙 x ≫ U.inv) (θ : U.hom ≫ (c ≫ a) ≫ U.inv ≅ c' ≫ a'),
      adj'.unit = ι.hom ≫ U.hom ◁ (adj.unit ▷ U.inv) ≫ θ.hom := by
  let A : U.hom ⊣ U.inv := ⟨U.unit.hom, U.counit.hom, U.left_triangle_hom, U.right_triangle_hom⟩
  let D : V.hom ⊣ V.inv := ⟨V.unit.hom, V.counit.hom, V.left_triangle_hom, V.right_triangle_hom⟩
  let T := A.comp (adj.comp D)
  let k' := k ≪≫ (α_ _ _ _).symm
  let e := (Bicategory.conjugateIsoEquiv adj' T).symm k'
  have h : adj'.unit ≫ c' ◁ k'.hom = T.unit ≫ e.hom ▷ _ := by
    have := Bicategory.Adjunction.unit_conjugateEquiv adj' T e.hom
    rwa [← Bicategory.conjugateIsoEquiv_apply_hom, Equiv.apply_symm_apply] at this
  refine ⟨U.unit ≪≫ Bicategory.whiskerLeftIso _ (λ_ _).symm,
    Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso c
      ((λ_ a).symm ≪≫ Bicategory.whiskerRightIso V.unit a)) _) ≪⊗≫
    (Bicategory.whiskerRightIso e _ ≪≫ Bicategory.whiskerLeftIso c' k'.symm), ?_⟩
  have h' : adj'.unit = T.unit ≫ e.hom ▷ _ ≫ c' ◁ k'.inv := by
    rw [← reassoc_of% h, ← Bicategory.whiskerLeft_comp, k'.hom_inv_id, Bicategory.whiskerLeft_id,
      Category.comp_id]
  rw [h']
  clear_value e k'
  simp only [T, A, D, bicategoricalIsoComp, Bicategory.Adjunction.comp_unit,
    Bicategory.Adjunction.compUnit, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom]
  bicategory

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} {hX : IsCompleteNFoldSegal X}
  {B : Type u'} [Bicategory.{w, w'} B] (C : Comparison hX B)

/-- An isomorphism of the homotopy category and its inverse are the classes of arrows whose images
in a comparison bicategory are inverse to each other. -/
theorem exists_inverse_arrows {x y : X.Obj} (e : hoCat.mk x ≅ hoCat.mk y) :
    ∃ (f : (X.homSpace x y).Obj) (g : (X.homSpace y x).Obj), hoCat.homMk f = e.hom ∧
      hoCat.homMk g = e.inv ∧
      Nonempty (𝟙 _ ≅ (C.hom x y).obj (hoCat.mk f) ≫ (C.hom y x).obj (hoCat.mk g)) ∧
      Nonempty ((C.hom y x).obj (hoCat.mk g) ≫ (C.hom x y).obj (hoCat.mk f) ≅ 𝟙 _) := by
  have hS := (isCompleteSegalSpace_zeroSlice hX).1
  obtain ⟨f, hf⟩ := hoCat.exists_homMk_eq hS e.hom
  obtain ⟨g, hg⟩ := hoCat.exists_homMk_eq hS e.inv
  have key : ∀ {x y : X.Obj} (f : (X.homSpace x y).Obj) (g : (X.homSpace y x).Obj),
      hoCat.homMk f ≫ hoCat.homMk g = 𝟙 _ → Nonempty ((C.hom x y).obj (hoCat.mk f) ≫
        (C.hom y x).obj (hoCat.mk g) ≅ 𝟙 _) := fun {x y} f g h => by
    obtain ⟨c, hc, ⟨i⟩⟩ := FFT.exists_hom_comp_iso C f g
    obtain ⟨j⟩ := nonempty_iso_of_homMk_eq hX (hc.trans (h.trans (hoCat.homMk_idHom x).symm))
    exact ⟨i.symm ≪≫ (C.hom x x).mapIso j ≪≫ C.idIso x⟩
  obtain ⟨i⟩ := key f g (by rw [hf, hg, e.hom_inv_id])
  exact ⟨f, g, hf, hg, ⟨i.symm⟩, key g f (by rw [hf, hg, e.inv_hom_id])⟩

/-- Units of adjunctions, read in a comparison bicategory, whose right adjoints differ by
isomorphisms of the homotopy category are equivalent among all arrows between arrows. -/
theorem isEquivalentObj_of_unit [∀ x y, (C.hom x y).EssSurj] {u p u' p' : X.Obj}
    {c : (X.homSpace u p).Obj} {a : (X.homSpace p u).Obj} {o w : (X.homSpace u u).Obj}
    (adj : (C.hom u p).obj (hoCat.mk c) ⊣ (C.hom p u).obj (hoCat.mk a))
    (j : (C.hom u u).obj (hoCat.mk o) ≅ 𝟙 _)
    (t : (C.hom u u).obj (hoCat.mk w) ≅
      (C.hom u p).obj (hoCat.mk c) ≫ (C.hom p u).obj (hoCat.mk a))
    {η : ((X.homSpace u u).homSpace o w).Obj}
    (hη : (C.hom u u).map (hoCat.homMk η) = j.hom ≫ adj.unit ≫ t.inv)
    {c' : (X.homSpace u' p').Obj} {a' : (X.homSpace p' u').Obj} {o' w' : (X.homSpace u' u').Obj}
    (adj' : (C.hom u' p').obj (hoCat.mk c') ⊣ (C.hom p' u').obj (hoCat.mk a'))
    (j' : (C.hom u' u').obj (hoCat.mk o') ≅ 𝟙 _)
    (t' : (C.hom u' u').obj (hoCat.mk w') ≅
      (C.hom u' p').obj (hoCat.mk c') ≫ (C.hom p' u').obj (hoCat.mk a'))
    {η' : ((X.homSpace u' u').homSpace o' w').Obj}
    (hη' : (C.hom u' u').map (hoCat.homMk η') = j'.hom ≫ adj'.unit ≫ t'.inv)
    (q : hoCat.mk p' ≅ hoCat.mk p) (r : hoCat.mk u ≅ hoCat.mk u')
    (h : hoCat.homMk a' = q.hom ≫ hoCat.homMk a ≫ r.hom) :
    IsEquivalentObj ((X.curry.obj (op ⦋1⦌)).curry.obj (op ⦋1⦌))
      (objMap (arrowsOver (homSpaceArrow X u' u') o' w') η')
      (objMap (arrowsOver (homSpaceArrow X u u) o w) η) := by
  obtain ⟨f, g, -, hg, ⟨i₁⟩, ⟨i₂⟩⟩ := exists_inverse_arrows C q.symm
  obtain ⟨f', g', -, hg', ⟨i₁'⟩, ⟨i₂'⟩⟩ := exists_inverse_arrows C r.symm
  let V := Bicategory.Equivalence.mkOfAdjointifyCounit i₁ i₂
  let U := Bicategory.Equivalence.mkOfAdjointifyCounit i₁' i₂'
  obtain ⟨d, hd, ⟨id⟩⟩ := FFT.exists_hom_comp_iso C a g'
  obtain ⟨d', hd', ⟨id'⟩⟩ := FFT.exists_hom_comp_iso C g d
  obtain ⟨s⟩ := nonempty_iso_of_homMk_eq (a := a') (a' := d') hX (by rw [hd', hd, hg, hg']; exact h)
  obtain ⟨ι, θ, hθ⟩ := exists_unit_conj U V adj adj'
    ((C.hom p' u').mapIso s ≪≫ id' ≪≫ Bicategory.whiskerLeftIso _ id)
  let W := Bicategory.Equivalence.mkOfAdjointifyCounit U.counit.symm U.unit.symm
  refine FFT.isEquivalentObj_arrowsOver_of_eq C W W
    (j' ≪≫ ι ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso j.symm _))
    (t' ≪≫ θ.symm ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso t.symm _)) η' η ?_
  rw [hη', hη, hθ]
  simp [W, Bicategory.Equivalence.mkOfAdjointifyCounit]

/-- The same for objects and arrows given in the homotopy categories, with the levels of the spaces
of arrows named. -/
theorem π₀_doubleArrow_eq_of_unit {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1 + 2)}
    {hX : IsCompleteNFoldSegal X} {B : Type u'} [Bicategory.{w, w'} B]
    (C : Comparison (n := n + 1) hX B) [∀ x y, (C.hom x y).EssSurj] {u p u' p' : X.Obj}
    {c : hoCat (homSpace (n := n + 1 + 1) X u p)} {a : hoCat (homSpace (n := n + 1 + 1) X p u)}
    {o w : hoCat (homSpace (n := n + 1 + 1) X u u)}
    (adj : (C.hom u p).obj c ⊣ (C.hom p u).obj a) (j : (C.hom u u).obj o ≅ 𝟙 _)
    (t : (C.hom u u).obj w ≅ (C.hom u p).obj c ≫ (C.hom p u).obj a)
    {η : hoCat (homSpace (n := n + 1) (homSpace (n := n + 1 + 1) X u u) o.as w.as)}
    (hη : (C.hom u u).map (hoCat.homMk η.as) = j.hom ≫ adj.unit ≫ t.inv)
    {c' : hoCat (homSpace (n := n + 1 + 1) X u' p')}
    {a' : hoCat (homSpace (n := n + 1 + 1) X p' u')}
    {o' w' : hoCat (homSpace (n := n + 1 + 1) X u' u')}
    (adj' : (C.hom u' p').obj c' ⊣ (C.hom p' u').obj a') (j' : (C.hom u' u').obj o' ≅ 𝟙 _)
    (t' : (C.hom u' u').obj w' ≅ (C.hom u' p').obj c' ≫ (C.hom p' u').obj a')
    {η' : hoCat (homSpace (n := n + 1) (homSpace (n := n + 1 + 1) X u' u') o'.as w'.as)}
    (hη' : (C.hom u' u').map (hoCat.homMk η'.as) = j'.hom ≫ adj'.unit ≫ t'.inv)
    (q : hoCat.mk p' ≅ hoCat.mk p) (r : hoCat.mk u ≅ hoCat.mk u')
    (h : hoCat.homMk a'.as = q.hom ≫ hoCat.homMk a.as ≫ r.hom) :
    SSet.π₀.mk (objMap (arrowsOver (homSpaceArrow (n := n + 1 + 1) X u u) o.as w.as) η.as) =
      SSet.π₀.mk
        (objMap (arrowsOver (homSpaceArrow (n := n + 1 + 1) X u' u') o'.as w'.as) η'.as) :=
  ((isEquivalentObj_iff_of_isCompleteNFoldSegal (BrTensModel.isCompleteNFoldSegal_arrows
    (BrTensModel.isCompleteNFoldSegal_arrows hX ⦋1⦌) ⦋1⦌) _ _).1
      (isEquivalentObj_of_unit C adj j t hη adj' j' t' hη' q r h)).symm

/-- Units of adjunctions whose right adjoints differ by isomorphisms of the homotopy category lie
in one component of the space of all arrows between arrows. -/
theorem π₀_doubleArrow_eq_of_isUnitArrow {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {u p u' p' : X.Obj}
    {c : (X.homSpace u p).Obj} {a : (X.homSpace p u).Obj} {w : (X.homSpace u u).Obj}
    {τ : (arrowSpan hX u p u).Point c a w}
    {η : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)} (hη : IsUnitArrow hX τ η)
    {c' : (X.homSpace u' p').Obj} {a' : (X.homSpace p' u').Obj} {w' : (X.homSpace u' u').Obj}
    {τ' : (arrowSpan hX u' p' u').Point c' a' w'}
    {η' : hoCat ((X.homSpace u' u').homSpace (X.idHom u') w')} (hη' : IsUnitArrow hX τ' η')
    (q : hoCat.mk p' ≅ hoCat.mk p) (r : hoCat.mk u ≅ hoCat.mk u')
    (h : hoCat.homMk a' = q.hom ≫ hoCat.homMk a ≫ r.hom) :
    SSet.π₀.mk (objMap (arrowsOver (homSpaceArrow X u u) (X.idHom u) w) η.as) =
      SSet.π₀.mk (objMap (arrowsOver (homSpaceArrow X u' u') (X.idHom u') w') η'.as) := by
  have hC : ∀ x y, ((markedComparison (n := n + 1) hX).hom x y).EssSurj :=
    essSurj_markedHom (n := n + 1) hX
  refine hη.elim fun adj i => i.elim fun j e => hη'.elim fun adj' i' => i'.elim fun j' e' => ?_
  have key := π₀_doubleArrow_eq_of_unit (markedComparison (n := n + 1) hX) adj j
    ((arrowFrame hX u p u).iso τ) (η := η) e adj' j' ((arrowFrame hX u' p' u').iso τ') (η' := η')
    e' q r h
  dsimp only [hoCat.mk] at key
  with_reducible exact key

/-- **The component of a unit**: units of adjunctions whose right adjoints lie in one component of
the space of all 1-morphisms lie in one component of the space of all 2-morphisms. -/
theorem doubleArrow_eq_of_isUnitArrow {X : NUpleSimplicialSpace.{v} 3}
    (hX : IsCompleteNFoldSegal X) {u p u' p' : X.Obj}
    {c : (X.homSpace u p).Obj} {a : (X.homSpace p u).Obj} {w : (X.homSpace u u).Obj}
    {τ : (arrowSpan (n := 0) hX u p u).Point c a w}
    {η : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)}
    (hη : IsUnitArrow (n := 0) hX τ η)
    {c' : (X.homSpace u' p').Obj} {a' : (X.homSpace p' u').Obj} {w' : (X.homSpace u' u').Obj}
    {τ' : (arrowSpan (n := 0) hX u' p' u').Point c' a' w'}
    {η' : hoCat ((X.homSpace u' u').homSpace (X.idHom u') w')}
    (hη' : IsUnitArrow (n := 0) hX τ' η')
    (h : SSet.π₀.mk (objMap (homSpaceArrow X p u) a) =
      SSet.π₀.mk (objMap (homSpaceArrow X p' u') a')) :
    SSet.π₀.mk (objMap (doubleArrowMap X (X.idHom u) w) η.as) =
      SSet.π₀.mk (objMap (doubleArrowMap X (X.idHom u') w') η'.as) := by
  obtain ⟨q, r, k⟩ := ArrowConjugate.exists_iso_of_π₀_eq hX a a' h
  with_reducible have key := π₀_doubleArrow_eq_of_isUnitArrow (n := 0) hX hη hη' q r k
  dsimp only [arrowsOver] at key
  dsimp only [doubleArrowMap]
  with_reducible exact key

end FurtherProofs.TVRT
