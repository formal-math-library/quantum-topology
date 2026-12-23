import Canon.AlgebraicTopology.TQFT.TopologicalOrder.ToricCode
import Mathlib.Analysis.InnerProductSpace.PiL2

open SquareLattice

noncomputable section

namespace ToricCodeCheck

open scoped Classical in
/-- The vortex state is `0` exactly when no configuration has vortex set `V`: the value `0` is met
only off the source's regime. -/
theorem squareLattice_vortexState_eq_zero_iff {L M : ℕ} [NeZero L] [NeZero M]
    (V : Finset (ZMod L × ZMod M)) :
    vortexState V = 0 ↔
      ¬ ∃ s : Z2GaugeField (Edge L M), ∀ p, HasVortex s p ↔ p ∈ V := by
  constructor
  · rintro h ⟨s, hs⟩
    have hx : vortexState V s = 0 := by rw [h]; rfl
    simp only [vortexState, PiLp.toLp_apply, if_pos hs, Complex.ofReal_eq_zero,
      inv_eq_zero, Real.sqrt_eq_zero', Nat.cast_nonpos, Finset.card_eq_zero] at hx
    have hmem : s ∈ Finset.univ.filter
        (fun t : Z2GaugeField (Edge L M) => ∀ p, HasVortex t p ↔ p ∈ V) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hs
    rw [hx] at hmem
    exact Finset.notMem_empty _ hmem
  · intro h
    ext s
    simp only [vortexState, PiLp.toLp_apply, PiLp.zero_apply]
    rw [if_neg]
    exact fun hs => h ⟨s, hs⟩

open scoped Classical in
/-- On the source's regime (some configuration has vortex set `V`) the vortex state is a unit
vector: `c = (#{s})^{-1/2}` is the normalization factor. -/
theorem norm_vortexState {L M : ℕ} [NeZero L] [NeZero M] (V : Finset (ZMod L × ZMod M))
    (h : ∃ s : Z2GaugeField (Edge L M), ∀ p, HasVortex s p ↔ p ∈ V) :
    ‖vortexState V‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [vortexState, PiLp.toLp_apply]
  simp only [apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  obtain ⟨s, hs⟩ := h
  have hmem : s ∈ Finset.univ.filter
      (fun t : Z2GaugeField (Edge L M) => ∀ p, HasVortex t p ↔ p ∈ V) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hs
  have hpos : (0 : ℝ) < (Finset.univ.filter
      (fun t : Z2GaugeField (Edge L M) => ∀ p, HasVortex t p ↔ p ∈ V)).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨s, hmem⟩
  exact mul_inv_cancel₀ hpos.ne'

/-- Vortices in pairs: on the `3 × 3` torus the state with vortices on `(0, 0)` and `(0, 2)` is
nonzero (flip the edge `((0, 0), 0)`, shared by those two plaquettes). -/
theorem vortexState_pair_ne_zero :
    vortexState ({(0, 0), (0, 2)} : Finset (ZMod 3 × ZMod 3)) ≠ 0 := by
  rw [Ne, squareLattice_vortexState_eq_zero_iff, not_not]
  refine ⟨Pi.mulSingle ((0, 0), 0) (-1), ?_⟩
  unfold HasVortex plaquetteVariable plaquetteBoundary
  decide

end ToricCodeCheck
