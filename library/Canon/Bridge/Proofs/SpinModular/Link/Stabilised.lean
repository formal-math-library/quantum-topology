import Canon.Bridge.Proofs.SpinModular.Link.Refinement
import Canon.Bridge.Proofs.SpinModular.Link.StatementPresentation
import Canon.Lemmas.Kirby.SurgeryBetti
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# The normalisation by the unknots

Dividing by the values of the two unknots multiplies the normalised value by `D` to the power one
more than the nullity of the linking matrix, which is the first Betti number of the manifold.  So
stabilised values are the invariant and its refined values times one factor.

## Main results

* `Canon.SpinModular.stabilisedEvaluation_eq_mul_normalisedEvaluation`
* `Canon.SpinModular.isStabilisedSpinValue_iff`
* `Canon.SpinModular.isInvariant_iff_eq_normalisedEvaluation`
* `Canon.SpinModular.isStabilisedValue_iff`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe v u

namespace Canon.SpinModular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {D : ℂ} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L.toLink} {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

section Normalisation

variable [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear ℂ C]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} (θ : 𝟭 C ≅ 𝟭 C) (hD : D ≠ 0)

include hD

/-- The normalisation by the unknots against that by `D`. -/
theorem stabilisedEvaluation_eq_mul_normalisedEvaluation (h : Kirby.IsSurgeryExterior L T M o g)
    (F : ℂ) :
    ReshetikhinTuraev.stabilisedEvaluation ℂ θ L F =
      D ^ ((AlgebraicTopology.bettiNumber 1 M).toNat + 1) *
        ReshetikhinTuraev.normalisedEvaluation ℂ θ D L F := by
  have hb := Kirby.toNat_bettiNumber_add_inertia h.1 h.2.1.choose rfl
  rw [ReshetikhinTuraev.normalisedEvaluation, mul_left_comm, ← zpow_natCast, ← zpow_add₀ hD,
    show (_ : ℤ) + _ = 0 by push_cast; omega, zpow_zero, mul_one]

/-- **Stabilised spin values are refined values times the factor.** -/
theorem isStabilisedSpinValue_iff [ConnectedSpace M] {G : Type*} [CommGroup G]
    (deg : TensorCat.SimpleClass C → G) {p₀ : Manifold.OrientedFrameBundle o} {c : G}
    (σ : Manifold.GeneralisedSpinStructure o p₀ c) (z : ℂ) :
    ReshetikhinTuraev.IsStabilisedSpinValue ℂ θ deg σ z ↔
      ∃ y, ReshetikhinTuraev.IsSpinRefinedValue ℂ θ deg D σ y ∧
        z = D ^ ((AlgebraicTopology.bettiNumber 1 M).toNat + 1) * y := by
  constructor
  · rintro ⟨m, L, T, g, d, F, h, hd, hF, rfl⟩
    exact ⟨_, ⟨m, L, T, g, d, F, h, hd, hF, rfl⟩,
      stabilisedEvaluation_eq_mul_normalisedEvaluation θ hD h F⟩
  · rintro ⟨y, ⟨m, L, T, g, d, F, h, hd, hF, rfl⟩, rfl⟩
    exact ⟨m, L, T, g, d, F, h, hd, hF,
      (stabilisedEvaluation_eq_mul_normalisedEvaluation θ hD h F).symm⟩

end Normalisation

variable [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory ℂ C]
  [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep] [Fintype (SimpleClass C)]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  (hmod : TensorCat.IsModular ℂ (TensorCat.otherTwist C)) (hD : D ^ 2 = sphericalDim ℂ C)

include hmod hD

/-- **The invariant is the normalised value of any surgery link.** -/
theorem isInvariant_iff_eq_normalisedEvaluation (h : Kirby.IsSurgeryExterior L T M o g) {F : ℂ}
    (hF : ReshetikhinTuraev.IsGradedEvaluation ℂ (TensorCat.otherTwist C) (fun _ => ()) L
      (fun _ => ()) F) (y : ℂ) :
    ReshetikhinTuraev.IsInvariant ℂ (TensorCat.otherTwist C) D M o y ↔
      y = ReshetikhinTuraev.normalisedEvaluation ℂ (TensorCat.otherTwist C) D L F := by
  have hdeg : IsDegree ℂ (additiveDegree (C := C) fun _ : TensorCat.SimpleClass C => ()) :=
    fun _ _ _ _ => Subsingleton.elim _ _
  have := hmod.1.1
  have hD0 : D ≠ 0 := fun h0 => sphericalDim_ne_zero_of_isUnit_sMatrix
    (IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)) (by rw [← hD, h0]; ring)
  have hn := TensorCat.otherGaussSumInv_eq ℂ (TensorCat.isRibbon_otherTwist C) hmod.1
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at hn
  obtain ⟨L₀, v, hv, τ, ψ, σ, hτ, hg, hmat, hval, -⟩ := exists_gluing_of_evaluation hdeg h hF
  subst hval
  rw [isInvariant_iff_eq_linkValue o hD hmod (fun X hX =>
    (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX) (F := ⟨L₀.toPeriodOne, v, hv⟩) hτ hg]
  refine Iff.of_eq (congrArg (y = ·) (((normalisedEvaluation_eq_gradedValue hD0 hn.symm
    (gaussSum_mul_gaussSum_eq_sq hmod hD) (L₀ := ⟨L₀.toPeriodOne, v, hv⟩) (Equiv.refl (Fin m)) hmat
    fun _ => ()).trans ?_).symm))
  rw [← sum_gradedValue D (additiveDegree (C := C) fun _ : TensorCat.SimpleClass C => ()),
    Fintype.sum_unique]
  exact congrArg _ (funext fun _ => Subsingleton.elim _ _)

/-- **Stabilised values are the invariant times the factor.** -/
theorem isStabilisedValue_iff (z : ℂ) :
    ReshetikhinTuraev.IsStabilisedValue ℂ (TensorCat.otherTwist C) o z ↔
      ∃ y, ReshetikhinTuraev.IsInvariant ℂ (TensorCat.otherTwist C) D M o y ∧
        z = D ^ ((AlgebraicTopology.bettiNumber 1 M).toNat + 1) * y := by
  have hD0 : D ≠ 0 := fun h0 => sphericalDim_ne_zero_of_isUnit_sMatrix
    (IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)) (by rw [← hD, h0]; ring)
  constructor
  · rintro ⟨m, L, F, ⟨-, T, hlk, e, g, hg, hsm, hor⟩, hF, rfl⟩
    have h : Kirby.IsSurgeryExterior L T M o g := ⟨hlk, ⟨e, hg⟩, hsm, hor⟩
    exact ⟨_, (isInvariant_iff_eq_normalisedEvaluation hmod hD h hF _).2 rfl,
      stabilisedEvaluation_eq_mul_normalisedEvaluation _ hD0 h F⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨m, L, T, g, h, hev⟩ :=
      exists_presentation_evaluation o (TensorCat.otherTwist C)
        fun _ : TensorCat.SimpleClass C => ()
    obtain ⟨F, hF⟩ := hev fun _ => ()
    rw [(isInvariant_iff_eq_normalisedEvaluation hmod hD h hF y).1 hy,
      ← stabilisedEvaluation_eq_mul_normalisedEvaluation _ hD0 h F]
    obtain ⟨hlk, ⟨e, hg⟩, hsm, hor⟩ := h
    exact ⟨m, L, F, ⟨inferInstance, T, hlk, e, g, hg, hsm, hor⟩, hF, rfl⟩

end Canon.SpinModular

end
