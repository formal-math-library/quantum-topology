/-
The oriented kernel vectors of the moduli spaces of index one.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOnePair
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliEnd
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionSigns
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingSwitchTheory

/-!
# Oriented tangents of moduli spaces of index one

The operator at a point of a moduli space of index one is switchable between the framing of the
class at the early end and the one of its own late end.  So each point has, up to positive
multiples, one kernel vector of sign one, the positive one.

## Main definitions

* `FarTopology.InstantonClosed.IsPositiveKernelVector`: the positive kernel vectors.

## Main results

* `FarTopology.InstantonClosed.isSwitchable_pathForm`: the operators at the points are switchable.
* `FarTopology.InstantonClosed.isPositiveKernelVector_or_neg`,
  `FarTopology.InstantonClosed.IsPositiveKernelVector.exists_pos_smul`: one positive ray at each
  point.
* `FarTopology.InstantonClosed.exists_isPositiveKernelVector`: it exists.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

/-- The kernel vector `k` at the point `x` is positive: its sign between the framing of the class
at the early end and that of the late end of `x` is one. -/
def IsPositiveKernelVector (x : moduliSpace H d d' a c) (k : PairPath M) : Prop :=
  k ∈ sections e ∧ k ≠ 0 ∧ H.linearizedOperator (pathForm x.1) k = 0 ∧
    IsIndexOneSign H (d.framing a) (pointFraming d' (moduliEnd x.1)) (pathForm x.1) k 1

omit [CompactSpace M] in
/-- A point of the moduli space is a solution of index one to its late end. -/
theorem isIndexOneSolution_pathForm (x : moduliSpace H d d' a c) :
    IsIndexOneSolution H (d.rep a) (moduliEnd x.1) (pathForm x.1) := by
  obtain ⟨B, g, hg, hB, hF⟩ := x.2
  rwa [moduliEnd_eq hB.1 hF,
    show pathForm x.1 = B from funext fun t => funext fun i => funext fun y => hF t y i]

variable [T2Space M] (hH : HasMovingSwitchTheory P π P' π' fun _ : Unit => H.operatorAt)

omit [T2Space M] in
include hH in
/-- **The operators at the points are switchable** to the framings of their late ends. -/
theorem isSwitchable_pathForm (x : moduliSpace H d d' a c) :
    IsSwitchable e (fun t => H.operatorAt t (pathForm x.1 t)) (d.framing a)
      (pointFraming d' (moduliEnd x.1)) :=
  hH.switchable () _ _ _ _ _
    (by rw [← pointFraming_rep d a]
        exact isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a))
    (isEndFraming_moduliEnd x)
    (isEndPath_of_homotopy_isFlowLine (isIndexOneSolution_pathForm x).1)

variable [ConnectedSpace M] (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (hreg : H.IsRegular)

include hH hM hπ hπ' hreg

/-- A kernel section at a point has one sign, and it is a unit. -/
theorem existsUnique_sign_kernel (x : moduliSpace H d d' a c) {k : PairPath M}
    (hk : k ∈ sections e) (hne : k ≠ 0) (hk0 : H.linearizedOperator (pathForm x.1) k = 0) :
    ∃! σ, IsIndexOneSign H (d.framing a) (pointFraming d' (moduliEnd x.1)) (pathForm x.1) k σ ∧
      IsUnit σ :=
  (isSwitchable_pathForm hH x).existsUnique_isIndexOneSign
    (sectionsSubmodule_le_orientationSubmodule (by
      rw [← SetLike.mem_coe, coe_sectionsSubmodule]
      exact hk)) hk0
    (exists_isIndexOnePair hM hπ hπ' hreg ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
      ⟨(isEndFraming_moduliEnd x).1, (isEndFraming_moduliEnd x).2.1⟩
      (isIndexOneSolution_pathForm x) hk hne hk0)

/-- **A positive tangent at each point**: a kernel section or its negative. -/
theorem isPositiveKernelVector_or_neg (x : moduliSpace H d d' a c) {k : PairPath M}
    (hk : k ∈ sections e) (hne : k ≠ 0) (hk0 : H.linearizedOperator (pathForm x.1) k = 0) :
    IsPositiveKernelVector x k ∨ IsPositiveKernelVector x (-k) := by
  obtain ⟨σ, ⟨hσ, hσu⟩, -⟩ := existsUnique_sign_kernel hH hM hπ hπ' hreg x hk hne hk0
  rcases Int.isUnit_iff.1 hσu with rfl | rfl
  · exact .inl ⟨hk, hne, hk0, hσ⟩
  · have hks : k ∈ sectionsSubmodule e := by rwa [← SetLike.mem_coe, coe_sectionsSubmodule]
    have hko := sectionsSubmodule_le_orientationSubmodule hks
    refine .inr ⟨?_, neg_ne_zero.2 hne, ?_, ?_⟩
    · rw [← coe_sectionsSubmodule]
      exact neg_mem hks
    · rw [show H.linearizedOperator (pathForm x.1) (-k) =
        -H.linearizedOperator (pathForm x.1) k from
          (isLinearMap_homotopyOperator H (isIndexOneSolution_pathForm x).1.1
            (orientationSubmodule_le_smoothPaths (e := e))).map_neg ⟨k, hko⟩, hk0, neg_zero]
    · have h := hσ.smul (by rw [← coe_orientationSubmodule]; exact hko)
        (r := -1) (by norm_num)
      simpa using h

/-- **One positive ray at each point.** -/
theorem IsPositiveKernelVector.exists_pos_smul {x : moduliSpace H d d' a c} {k k' : PairPath M}
    (h : IsPositiveKernelVector x k) (h' : IsPositiveKernelVector x k') :
    ∃ r : ℝ, 0 < r ∧ k' = r • k := by
  obtain ⟨-, v, hv, -, -, hline⟩ := isIndexOneSolution_pathForm x
  obtain ⟨r₁, hr₁⟩ := hline k h.1 h.2.2.1
  obtain ⟨r₂, hr₂⟩ := hline k' h'.1 h'.2.2.1
  have hr₁0 : r₁ ≠ 0 := fun h0 => h.2.1 (by rw [hr₁, h0, zero_smul])
  have hkk : k' = (r₂ / r₁) • k := by rw [hr₁, hr₂, smul_smul, div_mul_cancel₀ _ hr₁0]
  have hr : r₂ / r₁ ≠ 0 := fun h0 => h'.2.1 (by rw [hkk, h0, zero_smul])
  exact exists_pos_eq_smul_of_isIndexOneSign (by
    rw [← coe_orientationSubmodule]
    exact sectionsSubmodule_le_orientationSubmodule (by
      rw [← SetLike.mem_coe, coe_sectionsSubmodule]
      exact h.1)) h.2.2.2 h'.2.2.2 ⟨_, hr, hkk⟩
    (existsUnique_sign_kernel hH hM hπ hπ' hreg x h'.1 h'.2.1 h'.2.2.1)

/-- **Each point has a positive kernel vector.** -/
theorem exists_isPositiveKernelVector (x : moduliSpace H d d' a c) :
    ∃ k, IsPositiveKernelVector x k := by
  obtain ⟨-, v, hv, hne, hv0, -⟩ := isIndexOneSolution_pathForm x
  rcases isPositiveKernelVector_or_neg hH hM hπ hπ' hreg x hv hne hv0 with h | h
  · exact ⟨v, h⟩
  · exact ⟨-v, h⟩

omit hH hM hπ hπ' hreg [T2Space M] [ConnectedSpace M] in
/-- Positive multiples of a positive kernel vector are positive. -/
theorem IsPositiveKernelVector.pos_smul {x : moduliSpace H d d' a c} {k : PairPath M}
    (h : IsPositiveKernelVector x k) {r : ℝ} (hr : 0 < r) : IsPositiveKernelVector x (r • k) := by
  have hks : k ∈ sectionsSubmodule e := by rw [← SetLike.mem_coe, coe_sectionsSubmodule]; exact h.1
  have hko := sectionsSubmodule_le_orientationSubmodule hks
  refine ⟨?_, smul_ne_zero hr.ne' h.2.1, ?_, ?_⟩
  · rw [← coe_sectionsSubmodule]
    exact Submodule.smul_mem _ r hks
  · rw [show H.linearizedOperator (pathForm x.1) (r • k) =
      r • H.linearizedOperator (pathForm x.1) k from
        (isLinearMap_homotopyOperator H (isIndexOneSolution_pathForm x).1.1
          (orientationSubmodule_le_smoothPaths (e := e))).map_smul r ⟨k, hko⟩, h.2.2.1, smul_zero]
  · have hs := h.2.2.2.smul (by rw [← coe_orientationSubmodule]; exact hko) hr.ne'
    simpa [sign_pos hr] using hs

end FarTopology.InstantonClosed

end
