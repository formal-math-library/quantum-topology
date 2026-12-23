/-
Lemmas only: moved structures depend on their coefficients uniformly in the time.
-/
import Canon.Lemmas.BareCurves.Chain.Move
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.NearbyFamily
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Moved structures at all times

## Main result

* `BareCurves.IsTamedFamily.exists_forall_isWithin_movedField`: structures that are moved by
  templates are uniformly continuous in the coefficients, for all times of a compact set.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V} {A : Set T} {N : ℕ}
  {R : Fin N → EndoField E X}

/-- Structures that are moved by templates are **uniformly continuous in the coefficients**, for all
times of a compact set, and so are the combinations of the templates.  The coefficients are near a
set `S` with bounded and invertible combinations. -/
theorem IsTamedFamily.exists_forall_isWithin_movedField (h : IsTamedFamily w σ J J₀ i)
    (hA : IsCompact A) (hR : IsTemplate (range i) R) {S : Set (Fin N → ℝ)} {r : ℝ} (hr : 0 < r)
    (hS : ∀ c ∈ S, ∀ c', ‖c' - c‖ ≤ r → ‖c'‖ ≤ r⁻¹ ∧
      ∀ x, IsUnit (1 + ∑ j, c' j • structureAt (R j) x : E →L[ℝ] E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ A, ∀ c ∈ S, ∀ c', ‖c' - c‖ ≤ δ → ∀ x,
      IsWithin (σ t) (J t) ε x (movedField R (J₀ t) c' x) (movedField R (J₀ t) c x) ∧
        IsWithin (σ t) (J t) ε x (∑ j, c' j • R j x) (∑ j, c j • R j x) := by
  obtain ⟨C, hC, -, hRC⟩ := hR.exists_support
  have hS₁ : ∀ c ∈ closure S, ‖c‖ ≤ r⁻¹ ∧
      ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E) := fun c hc => by
    obtain ⟨b, hb, hbc⟩ := Metric.mem_closure_iff.1 hc r hr
    exact hS b hb c (by rw [← dist_eq_norm]; exact hbc.le)
  have hS₂ : IsCompact (closure S) := Metric.isCompact_of_isClosed_isBounded isClosed_closure
    ((Metric.isBounded_closedBall (x := 0) (r := r⁻¹)).subset fun c hc => by
      simpa using (hS₁ c hc).1)
  have h1 : ∀ᶠ d in 𝓝 (0 : Fin N → ℝ), ∀ q ∈ A ×ˢ closure S, ∀ x ∈ C,
      IsWithin (σ q.1) (J q.1) ε x (movedField R (J₀ q.1) (q.2 + d) x)
        (movedField R (J₀ q.1) q.2 x) ∧
      IsWithin (σ q.1) (J q.1) ε x (∑ j, (q.2 + d) j • R j x) (∑ j, q.2 j • R j x) := by
    refine (hA.prod hS₂).eventually_forall_of_forall_eventually fun ⟨t₀, c₀⟩ hq => ?_
    have hJ := (h.isSmoothFamily t₀).isAlmostComplexStructure
    obtain ⟨δ, hδ, -, h2⟩ := h.isContinuousFamily.exists_forall_le_two_mul hJ (h.isTamed t₀) hC
      one_pos
    have h3 := (hR.isSmoothFamily_movedField (h.isSmoothFamily' t₀)
      (hS₁ c₀ hq.2).2).eventually_forall_isWithin hJ (h.isTamed t₀) hC (ε := ε / 4) (by positivity)
    obtain ⟨η, hη, h4⟩ := hR.exists_forall_isWithin_sum hJ (h.isTamed t₀) (half_pos hε)
    have h5 : Tendsto (fun z : (Fin N → ℝ) × T × (Fin N → ℝ) => (z.2.1, z.2.2 + z.1))
        (𝓝 (0, (t₀, c₀))) (𝓝 (t₀, c₀)) := by
      have h6 : Continuous fun z : (Fin N → ℝ) × T × (Fin N → ℝ) => (z.2.1, z.2.2 + z.1) := by
        fun_prop
      simpa using h6.tendsto (0, (t₀, c₀))
    have h6 : Tendsto (fun z : (Fin N → ℝ) × T × (Fin N → ℝ) => z.2.1) (𝓝 (0, (t₀, c₀)))
        (𝓝 t₀) := Continuous.tendsto (by fun_prop) _
    filter_upwards [h5.eventually h3, continuousAt_snd.eventually h3, h6.eventually
      (h2.and ((h.isSmoothFamily t₀).eventually_isWithin (h.isTamed t₀) hC hδ)),
      continuousAt_fst.eventually (Metric.closedBall_mem_nhds 0 hη)] with z hz hz' ht hd x hx
    have h7 {B B' : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
        (hB : IsWithin (σ t₀) (J t₀) (ε / 2) x B B') : IsWithin (σ z.2.1) (J z.2.1) ε x B B' :=
      fun v => by
        have h8 (v) := ht.1 x hx (J z.2.1 x) (ht.2 x hx) v
        have h9 := mul_le_mul_of_nonneg_left (h8 v).1 (sq_nonneg ε)
        linarith [(h8 ((B - B') v)).2, hB v]
    refine ⟨h7 ?_, h7 (h4 _ _ ?_ x)⟩
    · have h8 := isWithin_two_mul (h.isTamed t₀) (isWithin_symm (hz x hx))
        (isWithin_symm (hz' x hx))
      rwa [show 2 * (ε / 4) = ε / 2 by ring] at h8
    · simpa using hd
  obtain ⟨δ, hδ, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  refine ⟨δ, hδ, fun t ht c hc c' hcc x => ?_⟩
  by_cases hx : x ∈ C
  · have h3 := h2 (x := c' - c) (by simpa using hcc) (t, c) ⟨ht, subset_closure hc⟩ x hx
    rwa [add_sub_cancel] at h3
  · have h3 (c : Fin N → ℝ) : ∑ j, c j • R j x = 0 := Finset.sum_eq_zero fun j _ => by
      rw [hRC j x hx, smul_zero]
    rw [movedField_eq fun j => .inr (hRC j x hx), movedField_eq fun j => .inr (hRC j x hx), h3, h3]
    exact ⟨isWithin_self (h.isTamed t) _ _ _, isWithin_self (h.isTamed t) _ _ _⟩

end BareCurves
