/-
The solutions of a semilinear equation near a regular flow line are given by its kernel.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Coordinates
import Canon.Lemmas.Analysis.SemilinearFlow.LinearSolutions
import Canon.Lemmas.Analysis.SemilinearFlow.SolutionCharts

/-!
# Charts by the kernel of the linearised equation

The circle acts on the solutions of a semilinear equation.  If the linearised equation along a flow
line is onto, then its bounded solutions are a chart for the solutions near the flow line, up to
rotations.

## Main definition

* `SemilinearFlow.IsRotationChart b lam J U N ρ Z`: the members of `Z` in the ball of radius `ρ` are
  solutions, and each solution near one of them belongs to exactly one member, up to rotations.

## Main result

* `SemilinearFlow.IsFlowLine.exists_isRotationChart`: **charts by the kernel**.
-/

open Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The family `Z` is a chart for the solutions of `y' + D y + N y = 0` in `U`, up to rotations: it
is continuous, and near its members each solution belongs to exactly one of them. -/
structure IsRotationChart (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (J : H →L[ℝ] H) (U : Set H)
    (N : H → H) {K : Type*} [NormedAddCommGroup K] (ρ : ℝ) (Z : K → ℝ →ᵇ H) : Prop where
  isSolution {a : K} : a ∈ ball 0 ρ → IsSolution b lam (fun t => -N (Z a t)) (Z a)
  mem {a : K} : a ∈ ball 0 ρ → ∀ t, Z a t ∈ U
  exists_angles {a : K} : a ∈ ball 0 ρ → ∃ α : K → ℝ → ℝ, ∀ r > 0, ∀ᶠ a' in 𝓝 a,
    (∀ s t, |α a' s - α a' t| ≤ r * |s - t|) ∧ ∀ t, ‖rotate J (α a' t) (Z a' t) - Z a t‖ ≤ r
  eq_of_rotate {a a' : K} : a ∈ ball 0 ρ → a' ∈ ball 0 ρ →
    ∀ θ, (∀ t, Z a t = rotate J θ (Z a' t)) → a = a'
  exists_eq {a : K} : a ∈ ball 0 ρ → ∀ W ∈ 𝓝 a, ∃ r > 0, ∀ z : ℝ →ᵇ H,
    IsSolution b lam (fun t => -N (z t)) z → (∀ t, ∃ α, ‖rotate J α (z t) - Z a t‖ ≤ r) →
      ∃ a' ∈ W, ∃ θ, ∀ t, z t = rotate J θ (Z a' t)

variable {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H} {U : Set H} {N : H → H}

/-- Charts may be made smaller. -/
theorem IsRotationChart.mono {K : Type*} [NormedAddCommGroup K] {ρ ρ' : ℝ} {Z : K → ℝ →ᵇ H}
    (h : IsRotationChart b lam J U N ρ Z) (hρ : ρ' ≤ ρ) : IsRotationChart b lam J U N ρ' Z :=
  ⟨fun ha => h.isSolution (ball_subset_ball hρ ha), fun ha => h.mem (ball_subset_ball hρ ha),
    fun ha => h.exists_angles (ball_subset_ball hρ ha), fun ha ha' =>
      h.eq_of_rotate (ball_subset_ball hρ ha) (ball_subset_ball hρ ha'),
        fun ha => h.exists_eq (ball_subset_ball hρ ha)⟩

/-- Functions which do not see rotations are positive near the origin if they are so there. -/
theorem IsRotationChart.exists_forall_pos {K : Type*} [NormedAddCommGroup K] {ρ : ℝ}
    {Z : K → ℝ →ᵇ H} (h : IsRotationChart b lam J U N ρ Z) (hρ : 0 < ρ) {f : (ℝ →ᵇ H) → ℝ}
    (hf : ∀ r > 0, ∃ s > 0, ∀ w : ℝ →ᵇ H,
      (∀ t, ∃ α, ‖rotate J α (w t) - Z 0 t‖ ≤ s) → ‖f w - f (Z 0)‖ ≤ r) (h0 : 0 < f (Z 0)) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧ ∀ a ∈ ball 0 ρ', 0 < f (Z a) := by
  obtain ⟨s, hs, h1⟩ := hf (f (Z 0) / 2) (half_pos h0)
  obtain ⟨α, hα⟩ := h.exists_angles (mem_ball_self hρ)
  obtain ⟨ρ', hρ', h2⟩ := Metric.eventually_nhds_iff_ball.1 (hα s hs)
  refine ⟨min ρ ρ', lt_min hρ hρ', min_le_left _ _, fun a ha => ?_⟩
  have h3 := abs_le.1 (h1 (Z a) fun t => ⟨α a t,
    (h2 a (ball_subset_ball (min_le_right _ _) ha)).2 t⟩)
  linarith

variable [CompleteSpace H] {x x' : H} {y : ℝ →ᵇ H}

/-- **The solutions near a regular flow line** `y` are the members of a family `Z` over the kernel
`K` of the linearised equation, up to rotations.  A given function `f` of paths is linear on this
family, unless its derivative at `y` is zero on `K`. -/
theorem IsFlowLine.exists_isRotationChart (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hJ : IsCircleAction b lam J) (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U)
    (hUJ : ∀ x ∈ U, J x ≠ 0)
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x))
    (hy : IsFlowLine b lam N x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    {K : Submodule ℝ (ℝ →ᵇ H)} [FiniteDimensional ℝ K]
    (hK : ∀ w, w ∈ K ↔ IsLinearSolution b lam J N y 0 w)
    (hKJ : ∀ w ∈ K, (∀ t, ∃ r : ℝ, w t = r • J (y t)) → w = 0)
    (hs : ∀ g : ℝ →ᵇ H, ∃ w : ℝ →ᵇ H, IsLinearSolution b lam J N y g w) {f : (ℝ →ᵇ H) → ℝ}
    {f' : (ℝ →ᵇ H) →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' y)
    (hfJ : ∀ z : ℝ →ᵇ H, ∀ r > 0, ∃ s > 0, ∀ w : ℝ →ᵇ H,
      (∀ t, ∃ α, ‖rotate J α (w t) - z t‖ ≤ s) → ‖f w - f z‖ ≤ r) :
    ∃ ρ > 0, ∃ Z : K → ℝ →ᵇ H, IsRotationChart b lam J U N ρ Z ∧ Z 0 = y ∧
      ((∃ w : K, f' w ≠ 0) → ∀ a ∈ ball 0 ρ, f (Z a) = f y + f' a) := by
  obtain ⟨κ, ℓ, hκ, hℓ, hκJ, hκf⟩ :=
    hJ.exists_coordinates_of_function (fun t => hUJ _ (hyU t)) K hKJ hf hfJ
  have hκJ' (z w : ℝ →ᵇ H) (h : ∀ t, ∃ α, rotate J α (w t) = z t) : κ w = κ z := by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun r hr => ?_))
    obtain ⟨s, hs, h1⟩ := hκJ z r hr
    rw [zero_add]
    exact h1 w fun t => (h t).imp fun α hα => by rw [hα, sub_self, norm_zero]; exact hs.le
  have hs' (g : ℝ →ᵇ H) (c : K) : ∃! w : ℝ →ᵇ H, IsLinearSolution b lam J N y g w ∧ ℓ w = c := by
    obtain ⟨w, hw⟩ := hs g
    refine ⟨w + (c - ℓ w : K), ⟨?_, by rw [map_add, hℓ, add_sub_cancel]⟩, fun w' hw' => ?_⟩
    · simpa using isLinearSolution_smul_add_smul (g'' := g) (r := 1) (r' := 1) hw
        ((hK _).1 (c - ℓ w).2) fun _ => by simp
    · have h1 : w' - w ∈ K := (hK _).2 (by
        simpa [sub_eq_add_neg] using isLinearSolution_smul_add_smul (g'' := 0)
          (r := 1) (r' := -1) hw'.1 hw fun _ => by simp)
      have h2 := hℓ ⟨w' - w, h1⟩
      rw [map_sub, hw'.2] at h2
      rw [h2, add_sub_cancel]
  obtain ⟨δ, hδ, ρ, hρ, Z₀, hZ₀, hZc, hZu⟩ :=
    hy.exists_invariant_chart hfin hJ hU hN hUJ hNJ hyU hx hx' hκ hκJ' hs'
  obtain ⟨β, hβ⟩ := hZu y hy.isSolution (fun t => ⟨0, by simp [hδ.le]⟩) (mem_ball_self hρ)
  choose Z hZ using fun a => hJ.exists_rotatePath (continuous_const (y := β)) (Z₀ (κ y + a))
  have hball {a : K} (ha : a ∈ ball 0 ρ) : κ y + a ∈ ball (κ y) ρ := by
    simpa [mem_ball_iff_norm] using ha
  have hκZ {a : K} (ha : a ∈ ball 0 ρ) : κ (Z a) = κ y + a :=
    (hκJ' _ _ fun t => ⟨-β, by rw [hZ, hJ.rotate_neg_rotate]⟩).trans (hZ₀ _ (hball ha)).2.1
  refine ⟨ρ, hρ, Z, ⟨fun {a} ha => ?_, fun {a} ha t => ?_, fun {a} ha => ?_,
    fun {a a'} ha ha' θ h => ?_, fun {a} ha W hW => ?_⟩, by ext1 t; rw [hZ, add_zero, hβ],
      fun h a ha => by rw [← hκf h, ← hκf h, hκZ ha, Submodule.coe_add, map_add]⟩
  · have h1 := hJ.isSolution_rotate hfin (hZ₀ _ (hball ha)).1 (θ := fun _ => β) (θ' := fun _ => 0)
      fun t => hasDerivAt_const t _
    simpa only [funext (hZ a), (hNJ β _ ((hZ₀ _ (hball ha)).2.2 _).1).2, map_neg, zero_smul,
      add_zero] using h1
  · rw [hZ]
    exact (hNJ β _ ((hZ₀ _ (hball ha)).2.2 t).1).1
  · obtain ⟨α, hα⟩ := hZc _ (hball ha)
    refine ⟨fun a' => α (κ y + a'), fun r hr => ?_⟩
    refine (((continuous_const_add (κ y)).tendsto a).eventually (hα r hr)).mono fun a' h =>
      ⟨h.1, fun t => ?_⟩
    rw [hZ, hZ, hJ.rotate_rotate, add_comm, ← hJ.rotate_rotate, ← map_sub, hJ.norm_rotate]
    exact h.2 t
  · exact add_left_cancel ((hκZ ha).symm.trans ((hκJ' _ _ fun t => ⟨θ, (h t).symm⟩).symm.trans
      (hκZ ha')))
  · obtain ⟨r, hr, h1⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hW (isOpen_ball.mem_nhds ha))
    obtain ⟨s, hs, h2⟩ := hκJ (Z a) r hr
    refine ⟨min s δ, lt_min hs hδ, fun z hz hza => ?_⟩
    have h3 : κ z - κ y ∈ closedBall a r := by
      have h3 := h2 z fun t => (hza t).imp fun α hα => hα.trans (min_le_left _ _)
      rwa [hκZ ha, ← sub_sub, ← mem_closedBall_iff_norm] at h3
    have h4 : κ z ∈ ball (κ y) ρ := mem_ball_iff_norm.2 (mem_ball_zero_iff.1 (h1 h3).2)
    obtain ⟨θ, hθ⟩ := hZu z hz (fun t => by
      obtain ⟨α, hα⟩ := hza t
      obtain ⟨-, α', hα'⟩ := (hZ₀ _ (hball ha)).2.2 t
      refine ⟨α' - β + α, ?_⟩
      have h5 : rotate J (α' - β) (Z a t) = rotate J α' (Z₀ (κ y + a) t) := by
        rw [hZ, hJ.rotate_rotate, sub_add_cancel]
      rw [← h5] at hα'
      refine (norm_sub_le_norm_sub_add_norm_sub _ (rotate J (α' - β) (Z a t)) _).trans ?_
      rw [← hJ.rotate_rotate, ← map_sub, hJ.norm_rotate]
      linarith [min_le_right s δ]) h4
    refine ⟨_, (h1 h3).1, θ - β, fun t => ?_⟩
    rw [hZ, hJ.rotate_rotate, sub_add_cancel, add_sub_cancel, hθ]

end SemilinearFlow
