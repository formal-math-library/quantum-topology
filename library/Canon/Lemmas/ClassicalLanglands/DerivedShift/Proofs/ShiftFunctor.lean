/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.Mukai.Proofs.StableDerived
import Canon.Lemmas.ClassicalLanglands.DerivedFamily
import Canon.Lemmas.ClassicalLanglands.DerivedShift.Proofs.Suspension
import Canon.Lemmas.ClassicalLanglands.DerivedShift.TensorUnit
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.ObjectCohomology
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelObjects
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelTransport

/-!
# Tensoring with the structure sheaf in a degree is the shift

On the derived infinity-category of quasi-coherent sheaves on a quasi-compact separated scheme,
which is stable, tensoring with the structure sheaf in degree `-n` is the shift `[n]` of a stable
infinity-category: the `n`-fold suspension, or loops.

See more: Lurie, *Higher algebra*, Section 1.1.2.

## Main results

* `AlgebraicGeometry.Scheme.isShiftFunctor_iff_suspension`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.DerivedHo CobordismGeneral.Localisation

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

/-- On a localisation of the K-flat complexes of quasi-coherent sheaves a composite of suspensions
and loops is tensoring with the structure sheaf in a degree. -/
theorem Modules.areNaturallyEquivalent_comp_pow {X : Scheme.{u}} [X.IsSeparated] [CompactSpace X]
    {C : SSet.{u + 1}} (hC : IsStableCategory C)
    {l : nerve (isKFlatQuasicoherent X).FullSubcategory ⟶ C}
    (hl : IsLocalizationAt (nerveEdges (kFlatQuasiIso X)) l) {T Λ : End C}
    (h : AreShiftFunctors C T Λ) (m k : ℕ) :
    AreNaturallyEquivalent (l ≫ (T ^ m) ≫ (Λ ^ k))
      (nerveMap (tensorUnitDegree X ((m : ℤ) - k)) ≫ l) := by
  obtain ⟨n, U, hU, hc⟩ := exists_finite_affine_cover X
  have hV (i : ULift.{u} (Fin n)) : IsAffineOpen (U i.down) := hU _
  have hcV : ⨆ i : ULift.{u} (Fin n), U i.down = ⊤ := (Equiv.ulift.iSup_comp (g := U)).trans hc
  have := hC.quasicategory
  exact areNaturallyEquivalent_comp_pow_of_replacement hC h
    (isLocalizationAt_nerveMap_toKFlat hV hcV hl)
    (kFlat_roundTrip (D := ⟨C, this⟩) (loc := ObjectProperty.homMk l) hV hcV hl)
    (ofKFlatShiftIso X ((m : ℤ) - k)).symm

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} {X : P.FullSubcategory}
  [X.obj.left.IsSeparated] [CompactSpace X.obj.left]

omit X [X.obj.left.IsSeparated] [CompactSpace X.obj.left] in
/-- The nerve of a constant functor, followed by a map. -/
theorem nerveMap_const_comp {K : Type*} [Category* K] (O : K) {D : SSet} (l : nerve K ⟶ D) :
    nerveMap ((Functor.const K).obj O) ≫ l =
      SSet.const (l.app (op ⦋0⦌) (nerveEquiv.symm O)) :=
  (congrArg (· ≫ l) (rfl : nerveMap _ = SSet.const (X := nerve K) (nerveEquiv.symm O))).trans
    (const_comp _ l)

/-- Tensoring with the structure sheaf in degree `-n`, on K-flat complexes. -/
theorem IsFamilyShift.areNaturallyEquivalent_modelLocalization (h : IsDerivedQCohFamily P L q)
    {n : ℤ} {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X}
    (hF : IsFamilyShift q L n F) :
    AreNaturallyEquivalent (h.modelLocalization X ≫ F)
      (nerveMap (tensorUnitDegree X.obj.left n) ≫ h.modelLocalization X) := by
  have := h.quasicategory_derivedQCoh X
  obtain ⟨c, hc, T, hT, e⟩ := hF
  let l := h.modelLocalization X
  let O := unitDegree X.obj.left n
  let d := l.app (op ⦋0⦌) (nerveEquiv.symm O)
  obtain ⟨a, ha⟩ := h.exists_edge_of_isSheafInDegree (Iso.refl _) (c := d) ⟨O, h.isModelledOn O,
    fun m hm => (HomologicalComplex.exactAt_iff_isZero_homology _ m).1
      (HomologicalComplex.exactAt_single_obj _ _ _ m hm),
    ⟨HomologicalComplex.singleObjHomologySelfIso _ _ _⟩⟩ hc
  let K := (isKFlatQuasicoherent X.obj.left).FullSubcategory
  let cO : K ⥤ K := (Functor.const K).obj O
  have hconst : nerveMap cO ≫ l = SSet.const d := nerveMap_const_comp O l
  have key := (hT.areNaturallyEquivalent_modelLocalization h).comp_left
    (nerveMap ((𝟭 K).prod' cO))
  have e' : AreNaturallyEquivalent (l ≫ F) (lift l (SSet.const c) ≫ T) := by
    have := e.comp_left l
    rwa [← Category.assoc, comp_lift, Category.comp_id, comp_const] at this
  refine e'.trans (AreNaturallyEquivalent.trans ?_ key)
  have h₁ : AreNaturallyEquivalent (lift l (SSet.const c))
      (nerveMap ((𝟭 K).prod' cO) ≫ h.pairLocalization X) := by
    rw [comp_lift]
    refine Operators.areNaturallyEquivalent_lift (areNaturallyEquivalent_refl _) ?_
    exact hconst ▸ (areNaturallyEquivalent_const_of_edge a ha).symm
  exact Category.assoc (nerveMap ((𝟭 K).prod' cO)) (h.pairLocalization X) T ▸ h₁.comp_right T

/-- In a family of derived categories the shift `[m - k]` is the `m`-fold suspension followed by the
`k`-fold loops. -/
theorem isFamilyShift_iff_suspension (h : IsDerivedQCohFamily P L q)
    {T Λ : End (familyValue q X : SSet.{u + 1})}
    (hT : AreShiftFunctors (familyValue q X : SSet.{u + 1}) T Λ) {m k : ℕ}
    {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X} :
    IsFamilyShift q L (m - k) F ↔ AreNaturallyEquivalent F ((T ^ m) ≫ (Λ ^ k)) := by
  have hC := isStableCategory_derivedQCoh h X
  have := hC.quasicategory
  have hl := h.isLocalizationAt_modelLocalization X
  have key {G} (hG : IsFamilyShift q L (m - k) G) :
      AreNaturallyEquivalent G ((T ^ m) ≫ (Λ ^ k)) :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hl this
      (natEquiv_of_areNaturallyEquivalent ((hG.areNaturallyEquivalent_modelLocalization h).trans
        (Modules.areNaturallyEquivalent_comp_pow hC hl hT m k).symm)))
  refine ⟨key, fun e => ?_⟩
  obtain ⟨V, hV⟩ := IsTransportTensor.exists_isTransportTensor.{u, u + 1}
    h.isCoCartesianFibration (h.isEquivalence_lift_rho X)
  obtain ⟨c, hc⟩ := h.exists_isPlacedSheaf_unit X (-((m : ℤ) - k))
  exact ⟨c, hc, V, hV, e.trans (key ⟨c, hc, V, hV, areNaturallyEquivalent_refl _⟩).symm⟩

/-- **The shift `[m - k]` of `D(X)` is the `m`-fold suspension followed by the `k`-fold loops of the
stable infinity-category `D(X)`.** -/
theorem isShiftFunctor_iff_suspension {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S]
    {E : SSet.{u + 1}} {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
    {q : E ⟶ operatorBase (quasicompactSeparated S)} {X : (quasicompactSeparated S).FullSubcategory}
    {T Λ : End (derivedQCoh q X : SSet.{u + 1})}
    (h : AreShiftFunctors (derivedQCoh q X : SSet.{u + 1}) T Λ) {m k : ℕ}
    {F : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q X} :
    IsShiftFunctor q L (m - k) F ↔ AreNaturallyEquivalent F ((T ^ m) ≫ (Λ ^ k)) := by
  have := X.property.2
  have := isSeparated_left X.obj
  have := X.property.1
  have := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  exact isShiftFunctor_iff.trans (isFamilyShift_iff_suspension (isDerivedQCohFamily_qcohFamily S) h)

end AlgebraicGeometry.Scheme
