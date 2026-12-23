/-
Comparison of two circle pseudomonoids of a componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Model.CircleCellsUnique
import Canon.Lemmas.BordismPresentation.Presentation.Classification.CompareId
import Canon.Lemmas.BordismPresentation.Signature.Forget.Paragraph
import Canon.Lemmas.BordismPresentation.Signature.Model.BallSplit
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.CircleExtend
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.GoodStructure
import Canon.Lemmas.BordismPresentation.Signature.Model.UnitSquareGood
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Reach

/-!
# Two circle pseudomonoids are compared along an equivalence

The cells of two circle pseudomonoids are forwarded to two inputs of the circle, which are
conjugate.  An equivalence over the cylinder, with squares of weight zero over the conjugating
isomorphisms, compares the pseudomonoids: both sides of each of the five equations are good cells
of weight zero with one class of bordisms, hence equal.

## Main results

* `BordismPresentation.Signature.exists_cellsCompare_of_isCirclePseudomonoid`: the comparison.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
open BordismPresentation.Model BordismPresentation.Classification
open scoped Manifold ContDiff CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- Circles bounded by contractible surfaces are the ends of a 1-cell over the cylinder which is
bounded by a ball. -/
theorem exists_ballHom_cylinder {a b : B.toSymMonBicat.carrier}
    (ha : HasContractibleParts (B.obj a).bounding.carrier)
    (hb : HasContractibleParts (B.obj b).bounding.carrier)
    (hx : (B.obj a).manifold = circleObj) (hy : (B.obj b).manifold = circleObj) :
    ∃ g : a ⟶ b, IsBallBounded (B.hom g) ∧
      Nonempty (B.cells.bord hx hy g ≅ 𝟙 circleObj) := by
  have := ha.subsingleton_H1
  have := hb.subsingleton_H1
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : ConnectedSpace (BordismB.cylinder circle).carrier :=
    (cylinderDiffeomorph circle).toHomeomorph.symm.surjective.connectedSpace
      (cylinderDiffeomorph circle).toHomeomorph.symm.continuous
  obtain ⟨g₀, hg₀, hV⟩ := exists_ballHom_of_genus_eq_zero (B.obj a) (B.obj b)
    (M := circle) (N := circle) hx hy (W := BordismB.cylinder circle)
    fun c => genus_ofDiffeo (Diffeomorph.refl _ _ _) (preserves_refl circle) c
  obtain ⟨g, rfl⟩ := B.hom.surjective g₀
  suffices h : ∀ {X Y : (BordismBicat 1).carrier} (hx : (B.obj a).manifold = X)
      (hy : (B.obj b).manifold = Y) (S : X ⟶ Y), HEq (B.hom g).bordism S →
        Nonempty (B.cells.bord hx hy g ≅ S) from ⟨g, hV, h hx hy _ hg₀⟩
  intro X Y hx hy S hS
  refine ⟨eqToIso ?_⟩
  subst hx hy
  exact eq_of_heq hS

/-- An isomorphism of bordisms lifts to a good isomorphism of weight zero, between ends with the
extension property. -/
theorem exists_iso_forwards {a b : B.toSymMonBicat.carrier} {X Y : (BordismBicat 1).carrier}
    {hx : (B.obj a).manifold = X} {hy : (B.obj b).manifold = Y} {f g : a ⟶ b}
    [TietzeExtension.{0, 0} (B.hom f).bounding.carrier]
    [TietzeExtension.{0, 0} (B.hom g).bounding.carrier] {f' g' : X ⟶ Y}
    (i : B.cells.bord hx hy f ≅ f') (j : B.cells.bord hx hy g ≅ g') (e' : f' ≅ g') :
    ∃ e : f ≅ g, HoldsBothWays (IsGoodZero (B := B)) e ∧
      B.cells.Forwards hx hy i j e.hom e'.hom := by
  obtain ⟨η, hη, zη⟩ := exists_cell_forwards i j e'.hom
  obtain ⟨θ, hθ, zθ⟩ := exists_cell_forwards j i e'.inv
  have gη := isTargetGoodCell_of_tietzeExtension η
  have gθ := isTargetGoodCell_of_tietzeExtension θ
  have hf : B.cells.Forwards hx hy i i (𝟙 f) (e'.hom ≫ e'.inv) := by
    rw [e'.hom_inv_id]; exact MonoidalCells.Forwards.id i
  have hg : B.cells.Forwards hx hy j j (𝟙 g) (e'.inv ≫ e'.hom) := by
    rw [e'.inv_hom_id]; exact MonoidalCells.Forwards.id j
  have h₁ : η ≫ θ = 𝟙 f := B.hom₂.injective (WeightsDetermine.eq_of_hasZeroSignature
    (weightsDetermine _ _) (hasZeroSignature_comp_of_isTargetGood zη zθ gη)
    (B.bicategoryCells.hom₂_id f) (B.cells.forget_eq_iff.1 ((hη.comp hθ).forget_eq hf)))
  have h₂ : θ ≫ η = 𝟙 g := B.hom₂.injective (WeightsDetermine.eq_of_hasZeroSignature
    (weightsDetermine _ _) (hasZeroSignature_comp_of_isTargetGood zθ zη gθ)
    (B.bicategoryCells.hom₂_id g) (B.cells.forget_eq_iff.1 ((hθ.comp hη).forget_eq hg)))
  exact ⟨⟨η, θ, h₁, h₂⟩, ⟨⟨zη, gη⟩, zθ, gθ⟩, hη⟩

/-- The square `n` is good of weight zero and forwarded to the square `n₀`. -/
private def IsForwardedSquare {a a' b b' : B.toSymMonBicat.carrier}
    {X X' Y Y' : (BordismBicat 1).carrier} {ha : (B.obj a).manifold = X}
    {ha' : (B.obj a').manifold = X'} {hb : (B.obj b).manifold = Y}
    {hb' : (B.obj b').manifold = Y'} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    {u₀ : X ⟶ X'} {v₀ : Y ⟶ Y'} {x₀ : X ⟶ Y} {x₀' : X' ⟶ Y'}
    (iu : B.cells.bord ha ha' u ≅ u₀) (iv : B.cells.bord hb hb' v ≅ v₀)
    (ix : B.cells.bord ha hb x ≅ x₀) (ix' : B.cells.bord ha' hb' x' ≅ x₀')
    (n : u ≫ x' ≅ x ≫ v) (n₀ : u₀ ≫ x₀' ≅ x₀ ≫ v₀) : Prop :=
  B.cells.Forwards ha hb' (B.cells.compCmp iu ix') (B.cells.compCmp ix iv) n.hom n₀.hom ∧
    HoldsBothWays (IsGoodZero (B := B)) n

section Squares

variable {a a' b b' c c' d d' : B.toSymMonBicat.carrier}
  {X X' Y Y' Z Z' U U' : (BordismBicat 1).carrier} {ha : (B.obj a).manifold = X}
  {ha' : (B.obj a').manifold = X'} {hb : (B.obj b).manifold = Y}
  {hb' : (B.obj b').manifold = Y'} {hc : (B.obj c).manifold = Z}
  {hc' : (B.obj c').manifold = Z'} {hd : (B.obj d).manifold = U}
  {hd' : (B.obj d').manifold = U'}
  {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {t : d ⟶ d'}
  {u₀ : X ⟶ X'} {v₀ : Y ⟶ Y'} {w₀ : Z ⟶ Z'} {t₀ : U ⟶ U'}
  {iu : B.cells.bord ha ha' u ≅ u₀} {iv : B.cells.bord hb hb' v ≅ v₀}
  {iw : B.cells.bord hc hc' w ≅ w₀} {it : B.cells.bord hd hd' t ≅ t₀}

/-- The good cells of weight zero are closed. -/
private theorem closed : IsCellClosed B.toSymMonBicat
    (fun a => HasContractibleParts (B.obj a).bounding.carrier) (IsGoodZero (B := B)) :=
  isCellClosed_isGoodZero (fun _ _ => weightsDetermine _ _) (hasGoodStructureCells B)

/-- Composites of good isomorphisms of weight zero. -/
private theorem holdsBothWays_trans {f g h : a ⟶ b} {e : f ≅ g} {e' : g ≅ h}
    (he : HoldsBothWays (IsGoodZero (B := B)) e) (he' : HoldsBothWays (IsGoodZero (B := B)) e') :
    HoldsBothWays (IsGoodZero (B := B)) (e ≪≫ e') :=
  ⟨closed.comp he.1 he'.1, closed.comp he'.2 he.2⟩

/-- Forwarded squares are pasted to forwarded squares. -/
private theorem IsForwardedSquare.paste (sb : HasContractibleParts (B.obj b).bounding.carrier)
    (sb' : HasContractibleParts (B.obj b').bounding.carrier) {x₁ : a ⟶ b} {x₁' : a' ⟶ b'}
    {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} {y₁ : X ⟶ Y} {y₁' : X' ⟶ Y'} {y₂ : Y ⟶ Z} {y₂' : Y' ⟶ Z'}
    {i₁ : B.cells.bord ha hb x₁ ≅ y₁} {i₁' : B.cells.bord ha' hb' x₁' ≅ y₁'}
    {i₂ : B.cells.bord hb hc x₂ ≅ y₂} {i₂' : B.cells.bord hb' hc' x₂' ≅ y₂'}
    {n₁ : u ≫ x₁' ≅ x₁ ≫ v} {m₁ : u₀ ≫ y₁' ≅ y₁ ≫ v₀} {n₂ : v ≫ x₂' ≅ x₂ ≫ w}
    {m₂ : v₀ ≫ y₂' ≅ y₂ ≫ w₀} (h₁ : IsForwardedSquare iu iv i₁ i₁' n₁ m₁)
    (h₂ : IsForwardedSquare iv iw i₂ i₂' n₂ m₂) :
    IsForwardedSquare iu iw (B.cells.compCmp i₁ i₂) (B.cells.compCmp i₁' i₂')
      (pasteNat n₁ n₂) (pasteNat m₁ m₂) := by
  have C := closed (B := B)
  refine ⟨(MonoidalCells.Forwards.associator (K := B.cells) iu i₁' i₂').inv.comp <|
    (h₁.1.whiskerRight i₂').comp <|
    (MonoidalCells.Forwards.associator (K := B.cells) i₁ iv i₂').comp <| (h₂.1.whiskerLeft i₁).comp
      (MonoidalCells.Forwards.associator (K := B.cells) i₁ i₂ iw).inv, ?_⟩
  exact holdsBothWays_trans ⟨(C.associator _ _ _).2, (C.associator _ _ _).1⟩ <|
    holdsBothWays_trans ⟨C.whiskerRight _ sb' h₁.2.1, C.whiskerRight _ sb' h₁.2.2⟩ <|
    holdsBothWays_trans (C.associator _ _ _) <|
    holdsBothWays_trans ⟨C.whiskerLeft _ sb h₂.2.1, C.whiskerLeft _ sb h₂.2.2⟩
      ⟨(C.associator _ _ _).2, (C.associator _ _ _).1⟩

/-- The square of an identity is forwarded. -/
private theorem isForwardedSquare_idNat :
    IsForwardedSquare iu iu (B.cells.idIso ha) (B.cells.idIso ha') (idNat u) (idNat u₀) :=
  ⟨(MonoidalCells.Forwards.rightUnitor (K := B.cells) iu).comp
      (MonoidalCells.Forwards.leftUnitor (K := B.cells) iu).inv,
    holdsBothWays_trans (closed.rightUnitor u) ⟨(closed.leftUnitor u).2, (closed.leftUnitor u).1⟩⟩

/-- Tensor products of forwarded squares are forwarded. -/
private theorem IsForwardedSquare.tensor {x : a ⟶ b} {x' : a' ⟶ b'} {y : c ⟶ d} {y' : c' ⟶ d'}
    {x₀ : X ⟶ Y} {x₀' : X' ⟶ Y'} {y₀ : Z ⟶ U} {y₀' : Z' ⟶ U'}
    {ix : B.cells.bord ha hb x ≅ x₀} {ix' : B.cells.bord ha' hb' x' ≅ x₀'}
    {iy : B.cells.bord hc hd y ≅ y₀} {iy' : B.cells.bord hc' hd' y' ≅ y₀'}
    {σ : u ≫ x' ≅ x ≫ v} {σ₀ : u₀ ≫ x₀' ≅ x₀ ≫ v₀} {τ : w ≫ y' ≅ y ≫ t}
    {τ₀ : w₀ ≫ y₀' ≅ y₀ ≫ t₀} (h₁ : IsForwardedSquare iu iv ix ix' σ σ₀)
    (h₂ : IsForwardedSquare iw it iy iy' τ τ₀) :
    IsForwardedSquare (B.cells.tensorCmp iu iw) (B.cells.tensorCmp iv it)
      (B.cells.tensorCmp ix iy) (B.cells.tensorCmp ix' iy')
      (B.toSymMonBicat.monoidal.tensorNat σ τ) ((BordismBicat 1).monoidal.tensorNat σ₀ τ₀) := by
  have C := closed (B := B)
  exact ⟨(MonoidalCells.Forwards.tensorator (K := B.cells) iu ix' iw iy').comp <|
    (h₁.1.tensor h₂.1).comp
      (MonoidalCells.Forwards.tensorator (K := B.cells) ix iv iy it).inv,
    holdsBothWays_trans (C.tensorator _ _ _ _) <| holdsBothWays_trans (C.tensorHomIso h₁.2 h₂.2)
      ⟨(C.tensorator _ _ _ _).2, (C.tensorator _ _ _ _).1⟩⟩

/-- Forwarded squares commute with forwarded cells when their images do. -/
private theorem squareComm_of_forwards (sa' : HasContractibleParts (B.obj a').bounding.carrier)
    (sb : HasContractibleParts (B.obj b).bounding.carrier) {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {x₀ y₀ : X ⟶ Y} {x₀' y₀' : X' ⟶ Y'} {ix : B.cells.bord ha hb x ≅ x₀}
    {iy : B.cells.bord ha hb y ≅ y₀} {ix' : B.cells.bord ha' hb' x' ≅ x₀'}
    {iy' : B.cells.bord ha' hb' y' ≅ y₀'} {n : u ≫ x' ≅ x ≫ v} {n₀ : u₀ ≫ x₀' ≅ x₀ ≫ v₀}
    {m : u ≫ y' ≅ y ≫ v} {m₀ : u₀ ≫ y₀' ≅ y₀ ≫ v₀} {σ : x ⟶ y} {σ₀ : x₀ ⟶ y₀}
    {σ' : x' ⟶ y'} {σ₀' : x₀' ⟶ y₀'} (hn : IsForwardedSquare iu iv ix ix' n n₀)
    (hm : IsForwardedSquare iu iv iy iy' m m₀) (hσ : B.cells.Forwards ha hb ix iy σ σ₀)
    (hσ' : B.cells.Forwards ha' hb' ix' iy' σ' σ₀') (zσ : IsGoodZero (B := B) σ)
    (zσ' : IsGoodZero (B := B) σ') (h : SquareComm n₀ m₀ σ₀ σ₀') : SquareComm n m σ σ' := by
  have C := closed (B := B)
  refine B.hom₂.injective (WeightsDetermine.eq_of_hasZeroSignature (weightsDetermine _ _)
    (C.comp (C.whiskerLeft u sa' zσ') hm.2.1).1 (C.comp hn.2.1 (C.whiskerRight v sb zσ)).1
    (B.cells.forget_eq_iff.1 (((hσ'.whiskerLeft iu).comp hm.1).forget_eq
      (h.symm ▸ hn.1.comp (hσ.whiskerRight iv)))))

end Squares

/-- **Two circle pseudomonoids are compared** along an equivalence of their objects. -/
theorem exists_cellsCompare_of_isCirclePseudomonoid (B : ComponentwiseSignatureBordismBicategory)
    {P P' : BalancedPseudomonoid B.toSymMonBicat} (hP : B.IsCirclePseudomonoid P)
    (hP' : B.IsCirclePseudomonoid P') :
    ∃ g : P.carrier ⟶ P'.carrier, Bicategory.IsEquivalence g ∧
      ∃ sm se, CellsCompare B.toSymMonBicat g sm se P.assoc P.leftUnit P.rightUnit P.braid P.twist
        P'.assoc P'.leftUnit P'.rightUnit P'.braid P'.twist := by
  let K := B.cells
  let T := (BordismBicat 1).monoidal
  have hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b) :=
    fun a b => weightsDetermine (B.obj a) (B.obj b)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hG⟩ := exists_isGoodData hdet hP
  obtain ⟨hD, I, hI, hx, em, _, eu, _, hF, -⟩ := hG
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hG'⟩ := exists_isGoodData hdet hP'
  obtain ⟨hD', I', hI', hx', em', _, eu', _, hF', -⟩ := hG'
  obtain ⟨e, d, cα, cl, cr, cc, ct⟩ := hI.exists_conj hI'
  have base := cellsCompare_id (BordismBicat 1) e d cα cl cr cc ct
  have hA : IsDiscBounded (B.obj P.carrier) := hD.disc
  have hA' : IsDiscBounded (B.obj P'.carrier) := hD'.disc
  have sA := HasContractibleParts.of_isDiscBounded hA
  have sA' := HasContractibleParts.of_isDiscBounded hA'
  obtain ⟨g, hg, ⟨ig⟩⟩ := exists_ballHom_cylinder sA sA' hx hx'
  obtain ⟨g', -, ⟨ig'⟩⟩ := exists_ballHom_cylinder sA' sA hx' hx
  have hinv := invertibleOverCylinders_bicategory B
  refine ⟨g, ⟨g', nonempty_iso_of_bord_iso hinv hx hx (K.idIso hx ≪≫ (λ_ (𝟙 circleObj)).symm ≪≫
      (K.compCmp ig ig').symm), nonempty_iso_of_bord_iso hinv hx' hx'
      (K.compCmp ig' ig ≪≫ λ_ (𝟙 circleObj) ≪≫ (K.idIso hx').symm)⟩, ?_⟩
  -- the two squares
  have := tietzeExtension_of_isDiscBounded hA
  have := tietzeExtension_of_isDiscBounded hA'
  have := tietzeExtension_of_isBallBounded hg
  have := tietzeExtension_of_isBallBounded hD.mul
  have := tietzeExtension_of_isBallBounded hD'.mul
  have := tietzeExtension_of_isBallBounded hD.unit
  have := tietzeExtension_of_isBallBounded hD'.unit
  have := tietzeExtension_hom_tensor_comp g g P'.mul
  have := tietzeExtension_hom_comp P.mul g hA
  have := tietzeExtension_hom_comp P.one g hA
  let sm₀ := idLegs (T.tensorIdIso circleObj circleObj) (Iso.refl _) e
  let se₀ := idLegs (Iso.refl (𝟙 T.tensorUnit.unit)) (Iso.refl _) d
  obtain ⟨sm, gm, fm⟩ := exists_iso_forwards (K.compCmp (K.tensorCmp ig ig) em')
    (K.compCmp em ig) sm₀
  obtain ⟨se', gu, fu⟩ := exists_iso_forwards eu' (K.compCmp eu ig) ((λ_ I'.unit).symm ≪≫ se₀)
  have C := closed (B := B)
  have Sm : IsForwardedSquare (K.tensorCmp ig ig) ig em em' sm sm₀ := ⟨fm, gm⟩
  have Se : IsForwardedSquare (K.idIso K.obj_unit_eq) ig eu eu' (λ_ P'.one ≪≫ se') se₀ :=
    ⟨by
        have h := (MonoidalCells.Forwards.leftUnitor (K := B.cells) eu').comp fu
        have e₀ : (λ_ I'.unit).hom ≫ ((λ_ I'.unit).symm ≪≫ se₀).hom = se₀.hom :=
          Iso.hom_inv_id_assoc _ _
        exact e₀ ▸ h,
      holdsBothWays_trans (C.leftUnitor _) gu⟩
  have Si : IsForwardedSquare ig ig (K.idIso hx) (K.idIso hx') (idNat g) (idNat (𝟙 circleObj)) :=
    isForwardedSquare_idNat
  have sAA := C.small_tensor sA sA
  have sAA' := C.small_tensor sA' sA'
  have sU := C.small_unit
  have zW := B.zeroWeightCells
  have zL : HoldsBothWays (IsGoodZero (B := B)) (B.toSymMonBicat.monoidal.tensorUnit.lNat g) :=
    holdsBothWays_isGoodZero (hdet _ _) (zW.2.2.2.2.2.1 g) (isGoodCell_lNat g)
  have zR : HoldsBothWays (IsGoodZero (B := B)) (B.toSymMonBicat.monoidal.tensorUnit.rNat g) :=
    holdsBothWays_isGoodZero (hdet _ _) (zW.2.2.2.2.2.2.2.1 g) (isGoodCell_rNat g)
  have SA : IsForwardedSquare (K.tensorCmp (K.tensorCmp ig ig) ig)
      (K.tensorCmp ig (K.tensorCmp ig ig)) (K.assocCmp hx hx hx) (K.assocCmp hx' hx' hx')
      (B.toSymMonBicat.monoidal.assocNat g g g) (T.assocNat (𝟙 _) (𝟙 _) (𝟙 _)) :=
    ⟨MonoidalCells.Forwards.assocNat (K := B.cells) ig ig ig, C.assocNat g g g⟩
  have SB : IsForwardedSquare (K.tensorCmp ig ig) (K.tensorCmp ig ig) (K.braidCmp hx hx)
      (K.braidCmp hx' hx') (B.toSymMonBicat.symmetric.braiding.bNat g g)
      ((BordismBicat 1).symmetric.braiding.bNat (𝟙 circleObj) (𝟙 circleObj)) :=
    ⟨MonoidalCells.Forwards.braidingNat (K := B.cells) ig ig, C.braidingNat g g⟩
  refine ⟨sm, λ_ P'.one ≪≫ se', ?_, ?_, ?_, ?_, ?_⟩
  · exact squareComm_of_forwards (C.small_tensor sAA' sA') sA ((Sm.tensor Si).paste sAA sAA' Sm)
      (SA.paste (C.small_tensor sA sAA) (C.small_tensor sA' sAA')
        ((Si.tensor Sm).paste sAA sAA' Sm)) hF.assoc hF'.assoc hD.assoc.1 hD'.assoc.1 base.assoc
  · exact squareComm_of_forwards (C.small_tensor sU sA') sA ((Se.tensor Si).paste sAA sAA' Sm)
      ⟨MonoidalCells.Forwards.leftUnitorNat (K := B.cells) ig, zL⟩ hF.leftUnit hF'.leftUnit
      hD.leftUnit.1 hD'.leftUnit.1 base.leftUnit
  · exact squareComm_of_forwards (C.small_tensor sA' sU) sA ((Si.tensor Se).paste sAA sAA' Sm)
      ⟨MonoidalCells.Forwards.rightUnitorNat (K := B.cells) ig, zR⟩ hF.rightUnit hF'.rightUnit
      hD.rightUnit.1 hD'.rightUnit.1 base.rightUnit
  · exact squareComm_of_forwards sAA' sA Sm (SB.paste sAA sAA' Sm) hF.braid hF'.braid hD.braid.1
      hD'.braid.1 base.braid
  · exact squareComm_of_forwards sA' sA Si Si hF.twist hF'.twist hD.twist.1 hD'.twist.1
      base.twist

end BordismPresentation.Signature

end
