import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Mathlib.Geometry.Manifold.Instances.Real


noncomputable section

namespace DeRham.BoundaryInterval

open scoped Manifold ContDiff
open ContinuousAlternatingMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  (M : Type*) [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
theorem formInChartFin_const (c : ℝ) (x : M) :
    LieGroup.formInChartFin I' (fun _ : M ↦ constOfIsEmpty ℝ E' (Fin 0) c) x =
      fun _ ↦ constOfIsEmpty ℝ E' (Fin 0) c := by
  funext y
  ext v
  rfl

omit [FiniteDimensional ℝ E'] in
theorem const_mem_closedForms (c : ℝ) :
    (fun _ : M ↦ constOfIsEmpty ℝ E' (Fin 0) c) ∈ DeRham.closedForms I' M 0 := by
  have hs : (fun _ : M ↦ constOfIsEmpty ℝ E' (Fin 0) c) ∈ DeRham.smoothForms I' M 0 :=
    fun x ↦ by
      rw [formInChartFin_const]
      exact contDiffOn_const
  refine Submodule.mem_map.2 ⟨⟨_, hs⟩, LinearMap.mem_ker.2 (funext fun x ↦ ?_), rfl⟩
  show LieGroup.extDerivForm I' (fun _ : M ↦ constOfIsEmpty ℝ E' (Fin 0) c) x = 0
  rw [LieGroup.extDerivForm, formInChartFin_const,
    extDerivWithin_constOfIsEmpty (fun _ : E' ↦ c)
      (I'.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))]
  ext
  simp [fderivWithin_const_apply]

omit [FiniteDimensional ℝ E'] in
theorem nontrivial_cohomology_zero [Nonempty M] : Nontrivial (DeRham.cohomology I' M 0) := by
  have hc := const_mem_closedForms I' M 1
  refine nontrivial_of_ne ⟨_, Submodule.mem_map_of_mem hc⟩ 0 fun h ↦ ?_
  have h' : (DeRham.exactForms I' M 0).mkQ (fun _ : M ↦ constOfIsEmpty ℝ E' (Fin 0) 1) = 0 :=
    congrArg Subtype.val h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h'
  have h2 := congrArg (fun a ↦ a (Classical.arbitrary M) (Fin.elim0 : Fin 0 → E'))
    ((Submodule.mem_bot ℝ).1 h')
  simp only [constOfIsEmpty_apply, Pi.zero_apply, coe_zero, one_ne_zero] at h2

theorem nontrivial_cohomology_zero_Icc :
    Nontrivial (DeRham.cohomology (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) 0) :=
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  nontrivial_cohomology_zero (𝓡∂ 1) (Set.Icc (0 : ℝ) 1)

theorem not_boundaryless_halfSpace : ¬ (𝓡∂ 1).Boundaryless := by
  intro h
  have hr := h.range_eq_univ
  rw [range_modelWithCornersEuclideanHalfSpace] at hr
  have hm : EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) ∈ {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} :=
    hr ▸ Set.mem_univ _
  simp only [Set.mem_ofPred_eq, PiLp.single_apply, if_true] at hm
  linarith

theorem boundary_Icc_nonempty : ((𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1)).Nonempty := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [boundary_Icc]
  exact Set.insert_nonempty _ _

theorem widening_Icc :
    Nontrivial (DeRham.cohomology (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) 0) ∧ ¬ (𝓡∂ 1).Boundaryless :=
  ⟨nontrivial_cohomology_zero_Icc, not_boundaryless_halfSpace⟩

theorem widening_discrete :
    letI : TopologicalSpace (Set ℕ) := ⊥
    haveI : DiscreteTopology (Set ℕ) := ⟨rfl⟩
    letI : ChartedSpace (Fin 0 → ℝ) (Set ℕ) := ChartedSpace.ofDiscreteTopology
    haveI : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ (Set ℕ) := IsManifold.of_discreteTopology _
    Nontrivial (DeRham.cohomology 𝓘(ℝ, Fin 0 → ℝ) (Set ℕ) 0) ∧
      ¬ SecondCountableTopology (Set ℕ) := by
  let : TopologicalSpace (Set ℕ) := ⊥
  have : DiscreteTopology (Set ℕ) := ⟨rfl⟩
  let : ChartedSpace (Fin 0 → ℝ) (Set ℕ) := ChartedSpace.ofDiscreteTopology
  have : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ (Set ℕ) := IsManifold.of_discreteTopology _
  refine ⟨nontrivial_cohomology_zero 𝓘(ℝ, Fin 0 → ℝ) (Set ℕ), fun _ ↦ ?_⟩
  have : Countable (Set ℕ) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end DeRham.BoundaryInterval
