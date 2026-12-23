import Canon.Bridge.Proofs.SpinModular.FrameClasses.Naturality
import Canon.Bridge.Proofs.SpinModular.Link.Refinement
import Canon.Bridge.Proofs.SpinModular.Link.StatementPresentation

/-!
# The graded invariant of a class of frames

A class of frames with the value `c` on turns has as graded value that of any gluing in space, at
the negatives of its surgery values.  Diffeomorphisms preserve the value and the values of all
classes sum to the invariant of the manifold.

## Main definitions

* `Canon.SpinModular.IsClassGradedValue`: the graded values of a class.

## Main results

* `Canon.SpinModular.isClassGradedValue_of_evaluation`
* `Canon.SpinModular.IsClassGradedValue.eq_pullback`
* `Canon.SpinModular.isInvariant_iff_eq_finsum`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Function
open scoped Manifold ContDiff

universe w v u

namespace Canon.SpinModular

open _root_.SpinModular

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsModularCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Fintype (SimpleClass C)]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The number `z` is a graded value of the class of frames `s`: on some gluing in space it is
the graded value of the link at the negatives of the surgery values of the class. -/
def IsClassGradedValue {A : Type*} [AddCommGroup A] (D : ℂ) (deg : SimpleClass C → A) (c : A)
    (o : Manifold.Orientation (𝓡 3) M)
    (s : singularHomology 1 (PositiveFrames o.toOther 3) →+ A) (z : ℂ) : Prop :=
  ∃ (F : SpatialFramedLink) (τ : Fin F.numComponents → ℝ × ℂ → E3) (ψ : SphereThree → M)
    (σ : Fin F.numComponents → ℝ × ℂ → M) (v : Fin F.numComponents → A),
    F.toLink.HasTubeFramings τ F.framingNumber ∧
      F.toLink.IsSurgeryGluing o.toOther τ ψ σ ∧ HasSurgeryValues F ψ c s v ∧
      z = gradedValue ℂ D deg F (-v)

variable {D : ℂ} {A : Type*} [AddCommGroup A] [Finite A] {deg : SimpleClass C → A} {c : A}
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
  [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M'] {o' : Manifold.Orientation (𝓡 3) M'}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [ConnectedSpace M'] in
/-- **Classes that correspond under an orientation-preserving diffeomorphism have one value.** -/
theorem IsClassGradedValue.eq_pullback (hdeg : IsDegree ℂ deg)
    (hJ : ∃ J : AddChar A ℂ → SimpleClass C, (∀ χ, IsBraidingClass deg χ (J χ)) ∧
      (∀ χ, deg (J χ) = 0) ∧ ∀ χ, twistScalar ℂ (J χ).rep = χ c)
    (hD : D ^ 2 = sphericalDim ℂ C) (hc : c + c = 0) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M')
    (hΦ : IsOrientationPreserving o.toOther o'.toOther Φ)
    {s' : singularHomology 1 (PositiveFrames o'.toOther 3) →+ A}
    (hs' : ∀ γ, IsPlaneTurn γ → s' (closedCurveClass γ) = c) {z z' : ℂ}
    (hz : IsClassGradedValue D deg c o (pullbackClass Φ hΦ s') z)
    (hz' : IsClassGradedValue D deg c o' s' z') : z = z' := by
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := hJ
  obtain ⟨F, τ, ψ, σ, v, hτ, g, hv, rfl⟩ := hz
  obtain ⟨F', τ', ψ', σ', v', hτ', g', hv', rfl⟩ := hz'
  refine gradedValue_eq_of_class hdeg J hJ1 hJ2 hJ3 (by rw [← sq, hD]) hτ
    (isSurgeryGluing_map g Φ hΦ) hτ' g' (s := -s') (fun γ hγ => ?_)
    (hasSurgeryValues_neg hc ((hasSurgeryValues_pullbackClass_iff g Φ hΦ hc hs' v).1 hv))
    (hasSurgeryValues_neg hc hv')
  rw [AddMonoidHom.neg_apply, hs' γ hγ, neg_eq_of_add_eq_zero_left hc]

omit [ConnectedSpace M] in
/-- **A class has at most one value.** -/
theorem IsClassGradedValue.unique (hdeg : IsDegree ℂ deg)
    (hJ : ∃ J : AddChar A ℂ → SimpleClass C, (∀ χ, IsBraidingClass deg χ (J χ)) ∧
      (∀ χ, deg (J χ) = 0) ∧ ∀ χ, twistScalar ℂ (J χ).rep = χ c)
    (hD : D ^ 2 = sphericalDim ℂ C) (hc : c + c = 0)
    {s : singularHomology 1 (PositiveFrames o.toOther 3) →+ A}
    (hs : ∀ γ, IsPlaneTurn γ → s (closedCurveClass γ) = c) {z z' : ℂ}
    (hz : IsClassGradedValue D deg c o s z) (hz' : IsClassGradedValue D deg c o s z') : z = z' := by
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := hJ
  obtain ⟨F, τ, ψ, σ, v, hτ, g, hv, rfl⟩ := hz
  obtain ⟨F', τ', ψ', σ', v', hτ', g', hv', rfl⟩ := hz'
  refine gradedValue_eq_of_class hdeg J hJ1 hJ2 hJ3 (by rw [← sq, hD]) hτ g hτ' g' (s := -s)
    (fun γ hγ => ?_) (hasSurgeryValues_neg hc hv) (hasSurgeryValues_neg hc hv')
  rw [AddMonoidHom.neg_apply, hs γ hγ, neg_eq_of_add_eq_zero_left hc]

/-- **The invariant is the sum of the values of the classes.** -/
theorem isInvariant_iff_eq_finsum (hdeg : IsDegree ℂ deg)
    (hJ : ∃ J : AddChar A ℂ → SimpleClass C, (∀ χ, IsBraidingClass deg χ (J χ)) ∧
      (∀ χ, deg (J χ) = 0) ∧ ∀ χ, twistScalar ℂ (J χ).rep = χ c)
    (hD : D ^ 2 = sphericalDim ℂ C) (hc : c + c = 0)
    (hmod : TensorCat.IsModular ℂ (TensorCat.otherTwist C))
    (hsimple : ∀ X : C, Simple X → IsSimpleObject ℂ X) {ι : Type*}
    (e : ι ≃ {s : singularHomology 1 (PositiveFrames o.toOther 3) →+ A //
      ∀ γ, IsPlaneTurn γ → s (closedCurveClass γ) = c})
    {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin F.numComponents → ℝ × ℂ → M} (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o.toOther τ ψ σ)
    (f : ι → ℂ) (hf : ∀ i, IsClassGradedValue D deg c o (e i).1 (f i)) :
    Finite ι ∧ ∀ z, ReshetikhinTuraev.IsInvariant ℂ (TensorCat.otherTwist C) D M o z ↔
      z = ∑ᶠ i, f i := by
  classical
  have hS : IsUnit (sMatrix ℂ C) := by
    have h := IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)
    convert h
    rfl
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := id hJ
  refine ⟨Finite.of_equiv _ (e.trans (surgeryValuesEquiv hc hτ g)).symm, fun z => ?_⟩
  rw [isInvariant_iff_eq_linkValue o hD hmod hsimple hτ g,
    ← finsum_gradedValue_eq_linkValue hS hdeg J hJ1 hJ2 hJ3 D hc hτ g, ← finsum_comp_equiv e]
  refine Iff.of_eq (congrArg (z = ·) (finsum_congr fun i => ?_))
  exact (IsClassGradedValue.unique hdeg hJ hD hc (e i).2 ⟨F, τ, ψ, σ, _, hτ, g,
    hasSurgeryValues_surgeryValuesEquiv hc hτ g (e i), rfl⟩ (hf i))

variable {G : Type w} [CommGroup G] {dg : TensorCat.SimpleClass C → G} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A normalised evaluation is a class value, when the degrees are the surgery values of the
class. -/
theorem isClassGradedValue_of_evaluation
    (hmod : TensorCat.IsModular ℂ (TensorCat.otherTwist C)) (hD : D ^ 2 = sphericalDim ℂ C)
    {L₀ : Knot.Link (𝓡 3) E3 m} {v : Fin m → ℝ → E3}
    {hv : ∀ i, IsFraming (L₀.toPeriodOne.curve i) (v i)} {τ : Fin m → ℝ × ℂ → E3}
    {ψ : SphereThree → M} {σ : Fin m → ℝ × ℂ → M}
    (hτ : L₀.toPeriodOne.HasTubeFramings τ
      (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber)
    (g : L₀.toPeriodOne.IsSurgeryGluing o.toOther τ ψ σ)
    (hmat : L.toLink.linkingMatrix L.framing =
      (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).linkingMatrix)
    {d : Fin m → G} {Z : ℂ}
    (hZ : Z = RibbonValue.weightedValue ℂ ⟨L₀.toPeriodOne, v, hv⟩
      (fun s : SimpleClass C => s.rep)
      fun i => degreeWeight ℂ (additiveDegree dg) (-Additive.ofMul (d i)))
    {a : Additive G} {s : singularHomology 1 (PositiveFrames o.toOther 3) →+ Additive G}
    (hs : HasSurgeryValues (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink) ψ a s
      (Additive.ofMul ∘ d)) :
    IsClassGradedValue D (additiveDegree dg) a o s
      (ReshetikhinTuraev.normalisedEvaluation ℂ (TensorCat.otherTwist C) D L Z) := by
  have hD0 : D ≠ 0 := fun h0 => by
    refine sphericalDim_ne_zero_of_isUnit_sMatrix (k := ℂ) (C := C) ?_ (by rw [← hD, h0]; ring)
    have h := IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)
    convert h
  have hp : TensorCat.gaussSum ℂ (TensorCat.otherTwist C) (-1) = gaussSumInv ℂ C := by
    have h := TensorCat.otherGaussSumInv_eq ℂ (TensorCat.isRibbon_otherTwist C) hmod.1
    rw [TensorCat.toOtherRibbonCategory_otherTwist] at h
    exact h.symm
  refine ⟨⟨L₀.toPeriodOne, v, hv⟩, τ, ψ, σ, _, hτ, g, hs, ?_⟩
  subst hZ
  refine (normalisedEvaluation_eq_gradedValue hD0 hp (gaussSum_mul_gaussSum_eq_sq hmod hD) (L₀ := ⟨L₀.toPeriodOne, v, hv⟩)
    (Equiv.refl (Fin m)) hmat fun i => (d i)⁻¹).trans ?_
  rfl

end Canon.SpinModular

end
