/-
The turns of two frames of the contact planes round a puncture.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingNumbers
import Canon.Lemmas.EmbeddedContact.Index.ChernNumber
import Canon.Lemmas.EmbeddedContact.Index.ReparametrisedEnds
import Canon.Lemmas.EmbeddedContact.ReebFlow

/-!
# Turns of frames round a puncture

Near a puncture a surface follows a closed orbit several times.  So the quotient of two frames of
the contact planes turns round the puncture as often as along the orbit, times the multiplicity.

## Main results

* `EmbeddedContact.order_eq_neg_mul`: an order from windings.
* `EmbeddedContact.Parametrisation.IsEnd.order_eq`: the order of a quotient of two frames.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold
open BorderedFloer.Strips.Adjunction (HasOrder)

noncomputable section

namespace EmbeddedContact

/-- The order of a function is its winding number on small circles. -/
theorem order_eq_neg_mul {G : ℂ → ℂ} {a : ℂ} {k d : ℤ} (h : HasOrder G a k) (σ : ℤˣ)
    (hd : ∀ᶠ r : ℝ in 𝓝[>] 0, Ends.HasWinding (fun t => G (a + r *
      Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I))) 1 d) : k = -(σ * d) := by
  obtain ⟨R, L, hL, he⟩ := h
  obtain ⟨r, hr, h0, φ, hφ, hf, hφd⟩ :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT (Real.exp_pos R))).and hd).exists
  let w (t : ℝ) : ℂ := (Real.log r : ℂ) + -((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I
  have hw (t : ℝ) : (w t).re < R := by
    simpa [w] using (Real.log_lt_iff_lt_exp hr.1).2 hr.2
  have hwe (t : ℝ) : Complex.exp (w t) =
      r * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr.1]
  have h1 := HeegaardFloer.ModelDisk.sub_eq_sub_of_exp_eq (ϑ := fun t => (L (w t)).im)
    (ϑ' := fun t => 2 * Real.pi * φ t) zero_le_one
    (Complex.continuous_im.comp_continuousOn (hL.comp (by fun_prop) fun t _ => hw t))
    (by fun_prop) fun t _ => by
      have h2 := hf t
      simp only [← hwe, (he _ (hw t)).1, Complex.norm_exp] at h2
      nth_rw 1 [← Complex.re_add_im (L (w t))] at h2
      rw [Complex.exp_add, Complex.ofReal_exp] at h2
      simpa using mul_left_cancel₀ (Complex.exp_ne_zero _) h2
  have h2 : (L (w 1)).im - (L (w 0)).im = -(σ * k * (2 * Real.pi)) := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · have h3 : w 0 = w 1 + 2 * Real.pi * Complex.I := by simp [w]
      rw [h3, (he _ (hw 1)).2]
      simp
    · have h3 : w 1 = w 0 + 2 * Real.pi * Complex.I := by simp [w]
      rw [h3, (he _ (hw 0)).2]
      simp
  have h3 : (d : ℝ) = -(σ * k) := by
    simp only [h2, ← mul_sub, hφd] at h1
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have h4 : d = -(σ * k) := by exact_mod_cast h3
  rw [h4]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

namespace Parametrisation

/-- What holds near a puncture holds on small circles round it. -/
theorem eventually_endPoint {M : Type*} {u : Parametrisation M} {p : u.Domain} (σ : ℤˣ)
    {P : u.Domain → Prop} (h : ∀ᶠ z in 𝓝[≠] p, P z) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ, P (u.endPoint p σ (r, t)) := by
  have h1 := ((tendsto_chartAt_symm p).comp (tendsto_circle _ σ)).eventually h
  rw [← principal_univ, eventually_prod_principal_iff] at h1
  exact h1.mono fun r hr t => hr t (mem_univ t)

/-- Small circles round a puncture are continuous. -/
theorem eventually_continuous_endPoint {M : Type*} {u : Parametrisation M} {p : u.Domain} (σ : ℤˣ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Continuous fun t : ℝ => u.endPoint p σ (r, t) := by
  have h1 := ((tendsto_circle (chartAt ℂ p p) σ).mono_right nhdsWithin_le_nhds).eventually
    ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source (mem_chart_source ℂ p)))
  rw [← principal_univ, eventually_prod_principal_iff] at h1
  exact h1.mono fun r hr => (chartAt ℂ p).continuousOn_symm.comp_continuous (by fun_prop)
    fun t => hr t (mem_univ t)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M} {p : u.Domain} {σ : ℤˣ} {C : Set M}
  {m : ℕ}

/-- A function of the points of the manifold turns round a puncture as often as along the orbit,
times the multiplicity. -/
theorem IsEnd.order_eq [T2Space M] (hα : IsContactForm o α) (h : u.IsEnd α p σ C m) {q : M → ℂ}
    (hq : ∀ y ∈ C, ContinuousAt q y) {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T)
    (hC : range γ = C) {d : ℤ} (hd : Ends.HasWinding (fun t => q (γ t)) T d) {K : u.Domain → ℂ}
    (hK : ∀ᶠ z in 𝓝[≠] p, ContinuousAt K z ∧ K z = q (u.map z).2) {k : ℤ}
    (ho : HasOrder (fun ζ => K ((chartAt ℂ p).symm ζ)) (chartAt ℂ p p) k) :
    k = -(σ * (m * d)) := by
  obtain ⟨hm, γ', T', c, hγ', hC', -, hW⟩ := h
  obtain ⟨rfl, b, hb⟩ := exists_shift hα hγ hγ' (hC'.trans hC.symm)
  have hγc : Continuous γ := hγ.2.1.1.continuous
  have hCc : IsClosed C := hC ▸
    (hγ.2.2.1.compact_of_continuous hγ.1.ne' hγc).isClosed
  have hqc : Continuous fun t => q (γ t) := continuous_iff_continuousAt.2 fun t =>
    (hq _ (hC ▸ mem_range_self t)).comp (f := γ) hγc.continuousAt
  have hg : Ends.HasWinding (fun t => q (γ (m * T' * t + (c + b)))) 1 (m * d) := by
    obtain ⟨h0, φ, hφ, hfφ, h1⟩ := hd.comp_add_const
      (fun t => congrArg q (hγ.2.2.1 t)) m (c + b)
    exact ⟨fun t => h0 _, fun t => φ (m * T' * t), by fun_prop, fun t => hfφ _, by simpa using h1⟩
  have hWn : {y : M × M | y.2 ∈ C → ‖q y.1 - q y.2‖ < ‖q y.2‖} ∈ 𝓝ˢ (diagonal M) := by
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨y, y'⟩ (rfl : y = y')
    by_cases hy : y ∈ C
    · have hy0 : q y ≠ 0 := by
        obtain ⟨t, rfl⟩ := hC ▸ hy
        exact hd.1 t
      have h1 : ContinuousAt (fun z : M × M => q z.1) (y, y) :=
        (hq y hy).comp_of_eq continuousAt_fst rfl
      have h2 : ContinuousAt (fun z : M × M => q z.2) (y, y) :=
        (hq y hy).comp_of_eq continuousAt_snd rfl
      filter_upwards [(h1.sub h2).norm.eventually_lt h2.norm (by simpa)] with z hz _ using hz
    · filter_upwards [(hCc.isOpen_compl.preimage continuous_snd).mem_nhds hy] with z hz h
      exact absurd h hz
  refine order_eq_neg_mul ho σ ?_
  filter_upwards [hW _ hWn, eventually_endPoint σ hK, eventually_continuous_endPoint σ]
    with r h1 h2 h3
  refine hg.of_norm_sub_lt (hqc.comp (by fun_prop)) ?_ (r := 1) (continuous_iff_continuousAt.2
    fun t => (h2 t).1.comp (f := fun t : ℝ => u.endPoint p σ (r, t)) h3.continuousAt) ?_ fun t => ?_
  · have h4 := hγ.2.2.1.nat_mul m (c + b)
    rw [add_comm] at h4
    simpa using congrArg q h4
  · have h4 : u.endPoint p σ (r, 1) = u.endPoint p σ (r, 0) := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endPoint, Complex.exp_neg]
    exact congrArg K h4
  · have h4 := h1 t (hC' ▸ mem_range_self _)
    rw [hb, ← (h2 t).2, add_right_comm, add_comm] at h4
    rw [Complex.ofReal_one, one_mul, one_mul]
    exact h4

end Parametrisation

end EmbeddedContact
