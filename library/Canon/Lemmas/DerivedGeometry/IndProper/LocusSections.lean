import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.IndProper.SubprestackAdjointable
import Canon.Lemmas.InfinityCat.FullyFaithfulLeftAdjointHom
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.MarkedDescent.ValuedSections

/-!
# Sheaves on a subprestack as sections over the dg points in it

The dg points of the subprestack on a set of points are the dg points with point in the set, so
pullback to it is restriction of sections.  A fully faithful left adjoint of this restriction,
with essential image the sections with zero values over another set of points, makes every sheaf on
the subprestack extend to a sheaf with these zero values, on morphisms out of which pullback is
bijective.

## Main definitions and results

* `DerivedGeometry.Prestack.subprestack.dgPointsIso`: the dg points of a subprestack.
* `DerivedGeometry.Prestack.ZeroValuesOn`: sheaves with zero values over a set of points, kept by
  pullback by `DerivedGeometry.Prestack.zeroValuesOn_pullback`.
* `DerivedGeometry.Prestack.exists_zeroValuesOn_pullback_iso`,
  `DerivedGeometry.Prestack.bijective_map_of_zeroValuesOn`: the extensions.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.MarkedPair
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.MarkedPair

/-- Restriction along an isomorphism is one. -/
theorem isIso_restriction_iso {X K C S : SSet.{u}} (q : X ⟶ S) {v : K ⟶ S} {u : C ⟶ S}
    (e : C ≅ K) (h : e.hom ≫ v = u) : IsIso (restriction q e.hom h) := by
  subst h
  refine ⟨restriction q e.inv (e.inv_hom_id_assoc v), ?_, ?_⟩
  · rw [restriction_comp]
    simp only [Iso.inv_hom_id]
    exact restriction_id q _
  · rw [restriction_comp]
    simp only [Iso.hom_inv_id]
    exact restriction_id q _

end InfinityCat.MarkedPair

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {S : Set (Y.points _⦋0⦌)}
  (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S)

/-- The dg points with point in a set. -/
abbrev dgPointsIn (S : Set (Y.points _⦋0⦌)) : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌) :=
  ((dgPoints Y).ι ≫ fst _ _).app _ ⁻¹' S

/-- **The dg points of a subprestack** are the dg points with point in it. -/
def subprestack.dgPointsIso :
    (dgPoints (subprestack _ hS) : SSet.{u + 1}) ≅
      (InfinityCat.fullSubcomplex _ (dgPointsIn S) : SSet.{u + 1}) :=
  (isPullback_dgPointsMap (subprestackMap _ hS)).isoIsPullback _ _
    (InfinityCat.isPullback_fullMap ((dgPoints Y).ι ≫ fst _ _) rfl)

/-- The identification is over all dg points. -/
theorem subprestack.dgPointsIso_hom_ι :
    (dgPointsIso hS).hom ≫ (InfinityCat.fullSubcomplex _ (dgPointsIn S)).ι =
      dgPointsMap (subprestackMap _ hS) :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

variable [Algebra ℚ k] (hM : IsCoCartesianFibration (moduleFamilyProj k))
  (O : Set (Y.points _⦋0⦌))

/-- The sections with zero values over the dg points with point in a set. -/
def zeroSections : Set ((sectionsOver (moduleOneProj k) (dgPoints.algebra Y)) _⦋0⦌) :=
  {x | ∀ b ∈ dgPointsIn O,
    IsFibreZero (moduleOneProj k) ((pointsSectionFamily Y).app _ (b, x))}

/-- The sheaves with zero values over the points of `U` mapping into `O`. -/
def ZeroValuesOn ⦃U : Prestack k⦄ (t : U ⟶ Y) : ObjectProperty (qcohHo.obj (op U)) := fun N =>
  (sectionsIso hM U).inv.app _ N.as.as ∈ zeroSections ((Hom.points t).app _ ⁻¹' O)

/-- **Zero values pass to pullbacks.** -/
theorem zeroValuesOn_pullback ⦃U U' : Prestack k⦄ (t : U ⟶ Y) (r : U' ⟶ U)
    (N : qcohHo.obj (op U)) (h : ZeroValuesOn hM O t N) :
    ZeroValuesOn hM O (r ≫ t) ((sheafPullback r).obj N) := by
  intro b hb
  have e₁ : (sectionsIso hM U').inv.app _ ((underlyingPullback r).app (op ⦋0⦌) N.as.as) =
      (restriction (moduleOneProj k) (dgPointsMap r) (dgPointsMap_algebra r)).app _
        ((sectionsIso hM U).inv.app _ N.as.as) := by
    refine (congrArg ((sectionsIso hM U').inv.app (op ⦋0⦌)) ?_).trans
      (Iso.hom_inv_id_app_apply (sectionsIso hM U') (op ⦋0⦌) _)
    refine (congrArg ((underlyingPullback r).app (op ⦋0⦌))
      (Iso.inv_hom_id_app_apply (sectionsIso hM U) (op ⦋0⦌) N.as.as).symm).trans ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (sectionsIso_hom_comp_underlyingPullback hM r) (op ⦋0⦌)) _
  show IsFibreZero (moduleOneProj k) ((pointsSectionFamily U').app _
    (b, (sectionsIso hM U').inv.app _ ((underlyingPullback r).app (op ⦋0⦌) N.as.as)))
  rw [e₁]
  exact (congrArg (IsFibreZero (moduleOneProj k)) (congrArg
    (fun m => m.app (op ⦋0⦌) (b, (sectionsIso hM U).inv.app _ N.as.as))
    (restriction_family (q := moduleOneProj k) (dgPointsMap r) (dgPointsMap_algebra r)))).mpr
      (h ((dgPointsMap r).app _ b) hb)

variable {U : Prestack k} (t : U ⟶ Y)
  {L : sectionsOver (moduleOneProj k) ((InfinityCat.fullSubcomplex _
      (dgPointsIn ((Hom.points t).app _ ⁻¹' S))).ι ≫ dgPoints.algebra U) ⟶
    sectionsOver (moduleOneProj k) (dgPoints.algebra U)}
  (hL : IsLeftAdjoint L (restriction (moduleOneProj k)
    (InfinityCat.fullSubcomplex _ (dgPointsIn ((Hom.points t).app _ ⁻¹' S))).ι rfl))
  (hff : InfinityCat.IsFullyFaithful L)
  (himg : essentialImage L =
    InfinityCat.fullSubcomplex _ (zeroSections ((Hom.points t).app _ ⁻¹' O)))

open subprestack in
include hM hL hff himg in
/-- A left adjoint of restriction of sections, on sheaves. -/
theorem exists_isLeftAdjoint_underlyingPullback_subprestack :
    ∃ L' : (QCoh (subprestack _ (preimage_closed hS t)) : SSet.{u + 1}) ⟶ QCoh U,
      IsLeftAdjoint L' (underlyingPullback (subprestackMap _ (preimage_closed hS t))) ∧
        InfinityCat.IsFullyFaithful L' ∧
        ∀ N : (QCoh U : SSet.{u + 1}) _⦋0⦌, N ∈ (essentialImage L').obj (op ⦋0⦌) ↔
          (sectionsIso hM U).inv.app _ N ∈ zeroSections ((Hom.points t).app _ ⁻¹' O) := by
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  let A := InfinityCat.fullSubcomplex _ (dgPointsIn ((Hom.points t).app _ ⁻¹' S))
  let Z := subprestack _ (preimage_closed hS t)
  let e := dgPointsIso (preimage_closed hS t)
  have he : e.hom ≫ A.ι = dgPointsMap (subprestackMap _ (preimage_closed hS t)) :=
    dgPointsIso_hom_ι (preimage_closed hS t)
  have hr : e.hom ≫ A.ι ≫ dgPoints.algebra U = dgPoints.algebra Z := by
    rw [← Category.assoc, he, dgPointsMap_algebra]
  have := quasicategory_sectionsOver hq.1 (dgPoints.algebra U)
  have := quasicategory_sectionsOver hq.1 (A.ι ≫ dgPoints.algebra U)
  have := quasicategory_sectionsOver hq.1 (dgPoints.algebra Z)
  have := quasicategory_of_iso (sectionsIso hM Z)
  have := quasicategory_of_iso (sectionsIso hM U)
  have := isIso_restriction_iso (moduleOneProj k) e hr
  have hψ : IsEquivalence (restriction (moduleOneProj k) e.hom hr ≫ (sectionsIso hM Z).hom) :=
    isEquivalence_of_isIso_map _
  obtain ⟨L', h₁, h₂, h₃⟩ := exists_isLeftAdjoint_isFullyFaithful_of_equivalence
    (isEquivalence_of_isIso_map (sectionsIso hM U).inv) hψ hL hff
    (G := underlyingPullback (subprestackMap _ (preimage_closed hS t))) (by
      rw [Iso.inv_comp_eq, sectionsIso_hom_comp_underlyingPullback, ← Category.assoc,
        restriction_comp]
      refine congrArg (· ≫ (sectionsIso hM Z).hom) ?_
      congr 1)
  refine ⟨L', h₁, h₂, fun N => ?_⟩
  rw [h₃, himg]
  exact (vertex_mem_fullSubcomplex_iff _).trans (vertex_mem_fullSubcomplex_iff _)

open subprestack in
include hM hL hff himg in
/-- **Sheaves on the subprestack extend to sheaves with zero values over `O`.** -/
theorem exists_zeroValuesOn_pullback_iso
    (M : qcohHo.obj (op (subprestack _ (preimage_closed hS t)))) :
    ∃ N, ZeroValuesOn hM O t N ∧
      Nonempty ((sheafPullback (subprestackMap _ (preimage_closed hS t))).obj N ≅ M) := by
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun W : Prestack k => quasicategory_sectionsOver hq.1 (dgPoints.algebra W)
  have := fun W : Prestack k => quasicategory_of_iso (sectionsIso hM W)
  obtain ⟨L', h₁, h₂, h₃⟩ :=
    exists_isLeftAdjoint_underlyingPullback_subprestack hS hM O t hL hff himg
  obtain ⟨d, hd, he⟩ := h₁.exists_app_iso h₂ M.as.as
  exact ⟨HomotopyCategory.mk (V := (truncation 2).obj (QCoh U : SSet.{u + 1})) d, (h₃ d).1 hd, he⟩

open subprestack in
include hM hL hff himg in
/-- **Pullback to the subprestack is bijective on morphisms out of sheaves with zero values over
`O`.** -/
theorem bijective_map_of_zeroValuesOn (N : qcohHo.obj (op U)) (hN : ZeroValuesOn hM O t N)
    (W : qcohHo.obj (op U)) :
    Function.Bijective fun φ : N ⟶ W =>
      (sheafPullback (subprestackMap _ (preimage_closed hS t))).map φ := by
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun W : Prestack k => quasicategory_sectionsOver hq.1 (dgPoints.algebra W)
  have := fun W : Prestack k => quasicategory_of_iso (sectionsIso hM W)
  obtain ⟨L', h₁, h₂, h₃⟩ :=
    exists_isLeftAdjoint_underlyingPullback_subprestack hS hM O t hL hff himg
  exact h₁.bijective_map_of_mem_essentialImage h₂ ((h₃ N.as.as).2 hN) W

end DerivedGeometry.Prestack

end
