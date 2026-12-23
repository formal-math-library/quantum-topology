/-
The index of a triangle from the arguments at the three ends of the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerMap
import Canon.Lemmas.FloerAnalysis.TRI.PolygonIndexJumps
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# The index of a triangle in the punctured strip

The strip `0 ≤ Re w ≤ 1` without the origin is the triangle without its vertices.  Let `φ` be half
an argument of the turns of the three tori on its edges, in a trivialisation along the triangle,
with limits along the two edges at each of the three ends, the puncture read in its own strip
coordinate.  Then `π μ` is the jump at the outgoing end plus its corner angle, minus the same sums
at the two incoming ends.

## Main results

* `FloerAnalysis.Polygon.triangle_edge_limits`: the limits at the ends of the three arcs.
* `FloerAnalysis.Polygon.pi_mul_triangleIndex_eq`: the index.
* `FloerAnalysis.Polygon.pi_mul_triangleIndex_eq_of_deformation`: the index for deformed lines.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real

/-- The closed strip without the origin. -/
def puncturedStrip : Set ℂ :=
  {w | w.re ∈ Icc (0 : ℝ) 1} \ {0}

/-- The coordinate on the strip of the point at the angle `s`. -/
def edgePoint (s : ℝ) : ℂ :=
  stripInv (Complex.exp (s * I))

/-- On an open arc that avoids the three vertices the coordinate is a point of the punctured
strip, continuous in the angle, and the map of the strip gives back the point. -/
theorem edgePoint_spec {K : Set ℝ}
    (hK : ∀ s ∈ K, Complex.exp (s * I) ∉ ({-I, -1, I} : Set ℂ)) :
    ContinuousOn edgePoint K ∧ ∀ s ∈ K,
      edgePoint s ∈ puncturedStrip ∧ stripMap (edgePoint s) = Complex.exp (s * I) := by
  have hn : ∀ s : ℝ, ‖Complex.exp (s * I)‖ ≤ 1 := fun s => (norm_exp_ofReal_mul_I s).le
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hK
  refine ⟨continuousOn_stripInv.comp (by fun_prop) fun s hs =>
    ⟨mem_closedBall_zero_iff.2 (hn s), by simp [(hK s hs).1, (hK s hs).2.2]⟩, fun s hs => ?_⟩
  have e := stripMap_stripInv_of_ne (hn s) (hK s hs).1 (hK s hs).2.2
  refine ⟨⟨re_stripInv_mem (hn s) (hK s hs).1 (hK s hs).2.2, fun h => (hK s hs).2.1 ?_⟩, e⟩
  rw [← e, show stripInv (Complex.exp (s * I)) = 0 from h, stripMap_zero_eq]

/-- The three open arcs are the line `Re w = 1` and the two halves of the line `Re w = 0`. -/
theorem edgePoint_arcs :
    (∀ s ∈ Ioo (-(π / 2)) (π / 2), edgePoint s ∈ puncturedStrip ∧
      stripMap (edgePoint s) = Complex.exp (s * I) ∧ (edgePoint s).re = 1) ∧
    (∀ s ∈ Ioo (π / 2) π, edgePoint s ∈ puncturedStrip ∧
      stripMap (edgePoint s) = Complex.exp (s * I) ∧ (edgePoint s).re = 0 ∧
        0 < (edgePoint s).im) ∧
    ∀ s ∈ Ioo π (3 * π / 2), edgePoint s ∈ puncturedStrip ∧
      stripMap (edgePoint s) = Complex.exp (s * I) ∧ (edgePoint s).re = 0 ∧
        (edgePoint s).im < 0 := by
  have hre : ∀ s : ℝ, (Complex.exp (s * I)).re = Real.cos s := exp_ofReal_mul_I_re
  have him : ∀ s : ℝ, (Complex.exp (s * I)).im = Real.sin s := exp_ofReal_mul_I_im
  have hoff : ∀ s : ℝ, Real.cos s ≠ 0 → (Real.cos s ≤ 0 → Real.sin s ≠ 0) →
      Complex.exp (s * I) ∉ ({-I, -1, I} : Set ℂ) := fun s hc hs => by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h => hc ?_, fun h => ?_, fun h => hc ?_⟩
    · rw [← hre, h]; simp
    · refine hs ?_ ?_
      · rw [← hre, h]; simp
      · rw [← him, h]; simp
    · rw [← hre, h]; simp
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have hc := Real.cos_pos_of_mem_Ioo hs
    obtain ⟨-, h⟩ := edgePoint_spec (K := {s}) fun r hr => by
      rw [mem_singleton_iff.1 hr]
      exact hoff s hc.ne' fun h => absurd h (not_le.2 hc)
    obtain ⟨hm, he⟩ := h s rfl
    exact ⟨hm, he, re_stripInv_eq_one (norm_exp_ofReal_mul_I s) (hre s ▸ hc)⟩
  · have hc := Real.cos_neg_of_pi_div_two_lt_of_lt hs.1 (by linarith [hs.2, Real.pi_pos])
    have hsn := Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1, Real.pi_pos]) hs.2
    obtain ⟨-, h⟩ := edgePoint_spec (K := {s}) fun r hr => by
      rw [mem_singleton_iff.1 hr]
      exact hoff s hc.ne fun _ => hsn.ne'
    obtain ⟨hm, he⟩ := h s rfl
    refine ⟨hm, he, re_stripInv_eq_zero (norm_exp_ofReal_mul_I s) (hre s ▸ hc), ?_⟩
    rw [← im_stripMap_pos_iff hm.1, he, him]
    exact hsn
  · have hc := Real.cos_neg_of_pi_div_two_lt_of_lt (x := s) (by linarith [hs.1, Real.pi_pos])
      (by linarith [hs.2])
    have hsn : Real.sin s < 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2, Real.pi_pos])
        (by linarith [hs.1])
    obtain ⟨-, h⟩ := edgePoint_spec (K := {s}) fun r hr => by
      rw [mem_singleton_iff.1 hr]
      exact hoff s hc.ne fun _ => hsn.ne
    obtain ⟨hm, he⟩ := h s rfl
    refine ⟨hm, he, re_stripInv_eq_zero (norm_exp_ofReal_mul_I s) (hre s ▸ hc), ?_⟩
    rw [← im_stripMap_neg_iff hm.1, he, him]
    exact hsn

/-- A function on the punctured strip with limits along the two edges at its three ends, read on
the three open arcs of the triangle: it is continuous with these limits at their ends. -/
theorem triangle_edge_limits {φ : ℂ → ℝ} (hφ : ContinuousOn φ puncturedStrip)
    {o₀ o₁ x₀ x₁ y₀ y₁ : ℝ}
    (ho₀ : Tendsto (fun t : ℝ => φ (t * I)) atTop (𝓝 o₀))
    (ho₁ : Tendsto (fun t : ℝ => φ (1 + t * I)) atTop (𝓝 o₁))
    (hx₀ : Tendsto (fun t : ℝ => φ (t * I)) atBot (𝓝 x₀))
    (hx₁ : Tendsto (fun t : ℝ => φ (1 + t * I)) atBot (𝓝 x₁))
    (hy₀ : Tendsto (fun t : ℝ => φ (cornerInv 0 (t * I))) atBot (𝓝 y₀))
    (hy₁ : Tendsto (fun t : ℝ => φ (cornerInv 0 (1 + t * I))) atBot (𝓝 y₁)) :
    (ContinuousOn (φ ∘ edgePoint) (Ioo (-(π / 2)) (π / 2)) ∧
      ContinuousOn (φ ∘ edgePoint) (Ioo (π / 2) π) ∧
      ContinuousOn (φ ∘ edgePoint) (Ioo π (3 * π / 2))) ∧
    (Tendsto (φ ∘ edgePoint) (𝓝[>] (-(π / 2))) (𝓝 x₁) ∧
      Tendsto (φ ∘ edgePoint) (𝓝[<] (π / 2)) (𝓝 o₁)) ∧
    (Tendsto (φ ∘ edgePoint) (𝓝[>] (π / 2)) (𝓝 o₀) ∧
      Tendsto (φ ∘ edgePoint) (𝓝[<] π) (𝓝 y₀)) ∧
    (Tendsto (φ ∘ edgePoint) (𝓝[>] π) (𝓝 y₁) ∧
      Tendsto (φ ∘ edgePoint) (𝓝[<] (3 * π / 2)) (𝓝 x₀)) := by
  have hπ := Real.pi_pos
  obtain ⟨ha, hc, hb⟩ := edgePoint_arcs
  have hcont : ∀ {K : Set ℝ}, (∀ s ∈ K, edgePoint s ∈ puncturedStrip ∧
      stripMap (edgePoint s) = Complex.exp (s * I)) → ContinuousOn (φ ∘ edgePoint) K := by
    intro K hK
    refine hφ.comp (edgePoint_spec fun s hs h => ?_).1 fun s hs => (hK s hs).1
    obtain ⟨hm, he⟩ := hK s hs
    rw [← he] at h
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h | h
    · exact stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hm.1.1 hm.1.2) h
    · exact hm.2 ((stripMap_eq_neg_one_iff hm.1).1 h)
    · exact stripMap_ne_I hm.1 h
  refine ⟨⟨hcont fun s hs => ⟨(ha s hs).1, (ha s hs).2.1⟩,
    hcont fun s hs => ⟨(hc s hs).1, (hc s hs).2.1⟩,
    hcont fun s hs => ⟨(hb s hs).1, (hb s hs).2.1⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals
    have hexp : Continuous fun s : ℝ => Complex.exp (s * I) := by fun_prop
    have eI : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by apply Complex.ext <;> simp
    have eN : Complex.exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
    have eN' : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
      rw [show (3 * π / 2 : ℝ) = -(π / 2) + 2 * π by ring, ofReal_add, add_mul, Complex.exp_add,
        eN, ofReal_mul, ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
    -- deep in the two ends of the strip
    have htop : ∀ {s₀ : ℝ} {l : Filter ℝ}, Tendsto (fun s : ℝ => s) l (𝓝 s₀) →
        Complex.exp ((s₀ : ℂ) * I) = I → (∀ᶠ s in l, Complex.exp ((s : ℝ) * I) ≠ I) →
        Tendsto (fun s => (edgePoint s).im) l atTop := fun hl he hne => by
      have h := tendsto_stripInv_inv_mul_atTop one_ne_zero
      simp only [inv_one, one_mul, norm_one] at h
      refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hne.mono fun s hs =>
        ⟨mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I s).le, hs⟩⟩)
      have h' := (hexp.tendsto _).comp hl
      rwa [he] at h'
    have hbot : ∀ {s₀ : ℝ} {l : Filter ℝ}, Tendsto (fun s : ℝ => s) l (𝓝 s₀) →
        Complex.exp ((s₀ : ℂ) * I) = -I → (∀ᶠ s in l, Complex.exp ((s : ℝ) * I) ≠ -I) →
        Tendsto (fun s => (edgePoint s).im) l atBot := fun hl he hne => by
      have h := tendsto_stripInv_inv_mul_atBot one_ne_zero
      simp only [inv_one, one_mul] at h
      refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hne⟩)
      have h' := (hexp.tendsto _).comp hl
      rwa [he] at h'
    -- the point of an edge from its height
    have hform : ∀ {s e : ℝ}, (edgePoint s).re = e → edgePoint s = e + (edgePoint s).im * I :=
      fun h => by rw [← h, re_add_im]
  · refine (hx₁.comp (hbot (tendsto_id.mono_left nhdsWithin_le_nhds) eN ?_)).congr' ?_
    all_goals filter_upwards [Ioo_mem_nhdsGT (by linarith : -(π / 2) < π / 2)] with s hs
    · intro h
      have := (Real.cos_pos_of_mem_Ioo hs).ne'
      rw [← exp_ofReal_mul_I_re, h] at this
      simp at this
    · simp only [Function.comp]
      rw [hform (ha s hs).2.2, ofReal_one]
      simp
  · refine (ho₁.comp (htop (tendsto_id.mono_left nhdsWithin_le_nhds) eI ?_)).congr' ?_
    all_goals filter_upwards [Ioo_mem_nhdsLT (by linarith : -(π / 2) < π / 2)] with s hs
    · intro h
      have := (Real.cos_pos_of_mem_Ioo hs).ne'
      rw [← exp_ofReal_mul_I_re, h] at this
      simp at this
    · simp only [Function.comp]
      rw [hform (ha s hs).2.2, ofReal_one]
      simp
  · refine (ho₀.comp (htop (tendsto_id.mono_left nhdsWithin_le_nhds) eI ?_)).congr' ?_
    all_goals filter_upwards [Ioo_mem_nhdsGT (by linarith : π / 2 < π)] with s hs
    · intro h
      have h0 := (hc s hs).1.1
      have h1 := (hc s hs).2.1
      rw [h] at h1
      exact stripMap_ne_I h0 h1
    · simp only [Function.comp]
      rw [hform (hc s hs).2.2.1, ofReal_zero, zero_add]
      simp
  · -- the upper side of the puncture
    have h0 : Tendsto (fun s => (edgePoint s).im) (𝓝[<] π) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (continuousOn_stripInv (-1) ⟨by simp, by simp [Complex.ext_iff]⟩).tendsto
        rw [show stripInv (-1) = 0 by rw [← stripMap_zero_eq, stripInv_stripMap (by simp)]] at h
        refine (Complex.continuous_im.tendsto 0).comp (h.comp (tendsto_nhdsWithin_iff.2
          ⟨exp_pi_mul_I ▸ (hexp.tendsto π).mono_left nhdsWithin_le_nhds, ?_⟩))
        filter_upwards [Ioo_mem_nhdsLT (by linarith : π / 2 < π)] with s hs
        refine ⟨mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I s).le, fun h' => ?_⟩
        rw [← (hc s hs).2.1] at h'
        rcases h' with h' | h'
        · exact stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero (hc s hs).1.1.1 (hc s hs).1.1.2) h'
        · exact stripMap_ne_I (hc s hs).1.1 h'
      · filter_upwards [Ioo_mem_nhdsLT (by linarith : π / 2 < π)] with s hs
          using (hc s hs).2.2.2
    have hτ : Tendsto (fun t : ℝ => Real.log (1 - Real.exp (-(π * t))) / π) (𝓝[>] 0) atBot := by
      refine Tendsto.atBot_div_const hπ (Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
      · have h : Continuous fun t : ℝ => 1 - Real.exp (-(π * t)) := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hπ ht)))
    refine ((hy₀.comp hτ).comp h0).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : π / 2 < π)] with s hs
    simp only [Function.comp]
    congr 1
    set t := (edgePoint s).im with ht
    have hpos : 0 < 1 - Real.exp (-(π * t)) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hπ (hc s hs).2.2.2)))
    rw [hform (hc s hs).2.2.1, ← ht, cornerInv, ofReal_zero, zero_add, zero_mul, zero_add,
      show -((π : ℂ) * I * ((Real.log (1 - Real.exp (-(π * t))) / π : ℝ) * I)) =
        ((Real.log (1 - Real.exp (-(π * t))) : ℝ) : ℂ) by
        push_cast; field_simp
        linear_combination (-(Real.log (1 - Real.exp (-(π * t))) : ℂ)) * I_mul_I,
      ← ofReal_exp, Real.exp_log hpos, ← ofReal_one, ← ofReal_sub, sub_sub_cancel,
      ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
    push_cast
    field_simp
    linear_combination -(t : ℂ) * I_mul_I
  · -- the lower side of the puncture
    have h0 : Tendsto (fun s => (edgePoint s).im) (𝓝[>] π) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (continuousOn_stripInv (-1) ⟨by simp, by simp [Complex.ext_iff]⟩).tendsto
        rw [show stripInv (-1) = 0 by rw [← stripMap_zero_eq, stripInv_stripMap (by simp)]] at h
        refine (Complex.continuous_im.tendsto 0).comp (h.comp (tendsto_nhdsWithin_iff.2
          ⟨exp_pi_mul_I ▸ (hexp.tendsto π).mono_left nhdsWithin_le_nhds, ?_⟩))
        filter_upwards [Ioo_mem_nhdsGT (by linarith : π < 3 * π / 2)] with s hs
        refine ⟨mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I s).le, fun h' => ?_⟩
        rw [← (hb s hs).2.1] at h'
        rcases h' with h' | h'
        · exact stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero (hb s hs).1.1.1 (hb s hs).1.1.2) h'
        · exact stripMap_ne_I (hb s hs).1.1 h'
      · filter_upwards [Ioo_mem_nhdsGT (by linarith : π < 3 * π / 2)] with s hs
          using (hb s hs).2.2.2
    have hτ : Tendsto (fun t : ℝ => Real.log (Real.exp (-(π * t)) - 1) / π) (𝓝[<] 0) atBot := by
      refine Tendsto.atBot_div_const hπ (Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
      · have h : Continuous fun t : ℝ => Real.exp (-(π * t)) - 1 := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.2 (Real.one_lt_exp_iff.2 (neg_pos.2 (mul_neg_of_pos_of_neg hπ ht)))
    refine ((hy₁.comp hτ).comp h0).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : π < 3 * π / 2)] with s hs
    simp only [Function.comp]
    congr 1
    set t := (edgePoint s).im with ht
    have hpos : 0 < Real.exp (-(π * t)) - 1 :=
      sub_pos.2 (Real.one_lt_exp_iff.2 (neg_pos.2 (mul_neg_of_pos_of_neg hπ (hb s hs).2.2.2)))
    rw [hform (hb s hs).2.2.1, ← ht, cornerInv, ofReal_zero, zero_add, zero_mul, zero_add,
      show -((π : ℂ) * I * (1 + (Real.log (Real.exp (-(π * t)) - 1) / π : ℝ) * I)) =
        ((Real.log (Real.exp (-(π * t)) - 1) : ℝ) : ℂ) + -(π * I) by
        push_cast; field_simp
        linear_combination (-(Real.log (Real.exp (-(π * t)) - 1) : ℂ)) * I_mul_I,
      Complex.exp_add, exp_neg, exp_pi_mul_I, ← ofReal_exp, Real.exp_log hpos,
      show (1 : ℂ) - ((Real.exp (-(π * t)) - 1 : ℝ) : ℂ) * (-1)⁻¹ =
        ((Real.exp (-(π * t)) : ℝ) : ℂ) by push_cast; norm_num,
      ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
    push_cast
    field_simp
    linear_combination -(t : ℂ) * I_mul_I
  · refine (hx₀.comp (hbot (tendsto_id.mono_left nhdsWithin_le_nhds) eN' ?_)).congr' ?_
    all_goals filter_upwards [Ioo_mem_nhdsLT (by linarith : π < 3 * π / 2)] with s hs
    · intro h
      have h0 := (hb s hs).1.1
      have h1 := (hb s hs).2.1
      rw [h] at h1
      exact stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero h0.1 h0.2) h1
    · simp only [Function.comp]
      rw [hform (hb s hs).2.2.1, ofReal_zero, zero_add]
      simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] {q : (Fin d → S) → X}
  {a b c : Fin d → Circle → S} {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)}
  {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {φ : ℂ → ℝ} {o₀ o₁ x₀ x₁ y₀ y₁ Θx Θy Θv : ℝ} {μ : ℤ}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

/-- The three arcs of a triangle are not trivial. -/
theorem triangleTimes_lt : ∀ i < 3, triangleTimes i < triangleTimes (i + 1)
  | 0, _ => by simp only [triangleTimes]; linarith [Real.pi_pos]
  | 1, _ => by simp only [triangleTimes]; linarith [Real.pi_pos]
  | 2, _ => by simp only [triangleTimes]; linarith [Real.pi_pos]
  | n + 3, h => by omega

include hq hfib hbij in
/-- The index of a triangle from the jumps at the ends of the punctured strip of half an argument
of the turns of its edges. -/
theorem pi_mul_triangleIndex_eq (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hu : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u)
    (hΘx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hΘy : IsCornerAngle q (fun k => range (b k)) (fun k => range (c k)) y Θy)
    (hΘv : IsCornerAngle q (fun k => range (a k)) (fun k => range (c k)) v Θv)
    (h : HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      x y v u μ)
    (hΨ : IsTrivialization u Ψ) (hφ : ContinuousOn φ puncturedStrip)
    (hφa : ∀ w ∈ puncturedStrip, w.re = 1 → ∀ σ : Fin d → Circle,
      q (fun j => a j (σ j)) = diskExtension u (stripMap w) →
      Complex.exp ((2 * φ w : ℝ) * I) = turn (frameDet q a σ (Ψ (stripMap w))))
    (hφc : ∀ w ∈ puncturedStrip, w.re = 0 → 0 < w.im → ∀ σ : Fin d → Circle,
      q (fun j => c j (σ j)) = diskExtension u (stripMap w) →
      Complex.exp ((2 * φ w : ℝ) * I) = turn (frameDet q c σ (Ψ (stripMap w))))
    (hφb : ∀ w ∈ puncturedStrip, w.re = 0 → w.im < 0 → ∀ σ : Fin d → Circle,
      q (fun j => b j (σ j)) = diskExtension u (stripMap w) →
      Complex.exp ((2 * φ w : ℝ) * I) = turn (frameDet q b σ (Ψ (stripMap w))))
    (ho₀ : Tendsto (fun t : ℝ => φ (t * I)) atTop (𝓝 o₀))
    (ho₁ : Tendsto (fun t : ℝ => φ (1 + t * I)) atTop (𝓝 o₁))
    (hx₀ : Tendsto (fun t : ℝ => φ (t * I)) atBot (𝓝 x₀))
    (hx₁ : Tendsto (fun t : ℝ => φ (1 + t * I)) atBot (𝓝 x₁))
    (hy₀ : Tendsto (fun t : ℝ => φ (cornerInv 0 (t * I))) atBot (𝓝 y₀))
    (hy₁ : Tendsto (fun t : ℝ => φ (cornerInv 0 (1 + t * I))) atBot (𝓝 y₁)) :
    π * μ = (o₁ - o₀ + Θv) - (x₁ - x₀ + Θx) - (y₁ - y₀ + Θy) := by
  obtain ⟨⟨ca, cc, cb⟩, ⟨la, ra⟩, ⟨lc, rc⟩, lb, rb⟩ :=
    triangle_edge_limits hφ ho₀ ho₁ hx₀ hx₁ hy₀ hy₁
  obtain ⟨ea, ec, eb⟩ := edgePoint_arcs
  have hfam : ∀ i < 3, IsCurveFamily (triangleFamilies a b c i) := fun i hi => by
    match i, hi with
    | 0, _ => exact ha
    | 1, _ => exact hc
    | 2, _ => exact hb
  have key := (hasPolygonIndex_of_hasTriangleIndex hq hfib hbij ha hb hc hab hbc hac hu hΘx hΘy
    hΘv h).eq_edge_increases hq hfib (φ := fun _ => φ ∘ edgePoint)
    (A := fun i => match i with | 0 => x₁ | 1 => o₀ | _ => y₁)
    (B := fun i => match i with | 0 => o₁ | 1 => y₀ | _ => x₀)
    triangleTimes_lt triangleTimes_three hfam hΨ
    (fun i hi => by
      match i, hi with
      | 0, _ => exact ca
      | 1, _ => exact cc
      | 2, _ => exact cb)
    (fun i hi s hs σ hσ => by
      match i, hi with
      | 0, _ =>
        obtain ⟨hm, he, hr⟩ := ea s hs
        simp only [Function.comp, ← he] at hσ ⊢
        exact hφa _ hm hr σ hσ
      | 1, _ =>
        obtain ⟨hm, he, hr, hi'⟩ := ec s hs
        simp only [Function.comp, ← he] at hσ ⊢
        exact hφc _ hm hr hi' σ hσ
      | 2, _ =>
        obtain ⟨hm, he, hr, hi'⟩ := eb s hs
        simp only [Function.comp, ← he] at hσ ⊢
        exact hφb _ hm hr hi' σ hσ)
    (fun i hi => by
      match i, hi with
      | 0, _ => exact la
      | 1, _ => exact lc
      | 2, _ => exact lb)
    (fun i hi => by
      match i, hi with
      | 0, _ => exact ra
      | 1, _ => exact rc
      | 2, _ => exact rb)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, triangleAngles] at key
  linarith

include hq hfib hbij in
/-- The index of a triangle from the jumps at the ends of the punctured strip of half an argument
along lines to which those of the edges are deformed, and the changes at the ends of the edges. -/
theorem pi_mul_triangleIndex_eq_of_deformation (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hu : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u)
    (hΘx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hΘy : IsCornerAngle q (fun k => range (b k)) (fun k => range (c k)) y Θy)
    (hΘv : IsCornerAngle q (fun k => range (a k)) (fun k => range (c k)) v Θv)
    (h : HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      x y v u μ)
    (hΨ : IsTrivialization u Ψ) {D : ℕ → ℝ × ℝ → ℂ}
    (hDc : ∀ i < 3,
      ContinuousOn (D i) (Icc 0 1 ×ˢ Icc (triangleTimes i) (triangleTimes (i + 1))))
    (hD0 : ∀ i < 3, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (triangleTimes i) (triangleTimes (i + 1)),
      D i p ≠ 0)
    (hDΨ : ∀ i < 3, ∀ s ∈ Icc (triangleTimes i) (triangleTimes (i + 1)),
      ∀ σ : Fin d → Circle,
      q (fun j => triangleFamilies a b c i j (σ j)) = diskExtension u (Complex.exp (s * I)) →
      turn (D i (0, s)) =
        turn (frameDet q (triangleFamilies a b c i) σ (Ψ (Complex.exp (s * I)))))
    {η₀ η₁ : ℕ → ℝ → ℝ} (hη₀c : ∀ i < 3, ContinuousOn (η₀ i) (Icc 0 1))
    (hη₁c : ∀ i < 3, ContinuousOn (η₁ i) (Icc 0 1))
    (hη₀ : ∀ i < 3, ∀ r ∈ Icc (0 : ℝ) 1,
      Complex.exp ((2 * η₀ i r : ℝ) * I) = turn (D i (r, triangleTimes i)))
    (hη₁ : ∀ i < 3, ∀ r ∈ Icc (0 : ℝ) 1,
      Complex.exp ((2 * η₁ i r : ℝ) * I) = turn (D i (r, triangleTimes (i + 1))))
    (hφ : ContinuousOn φ puncturedStrip)
    (hφa : ∀ s ∈ Ioo (-(π / 2)) (π / 2),
      Complex.exp ((2 * φ (edgePoint s) : ℝ) * I) = turn (D 0 (1, s)))
    (hφc : ∀ s ∈ Ioo (π / 2) π,
      Complex.exp ((2 * φ (edgePoint s) : ℝ) * I) = turn (D 1 (1, s)))
    (hφb : ∀ s ∈ Ioo π (3 * π / 2),
      Complex.exp ((2 * φ (edgePoint s) : ℝ) * I) = turn (D 2 (1, s)))
    (ho₀ : Tendsto (fun t : ℝ => φ (t * I)) atTop (𝓝 o₀))
    (ho₁ : Tendsto (fun t : ℝ => φ (1 + t * I)) atTop (𝓝 o₁))
    (hx₀ : Tendsto (fun t : ℝ => φ (t * I)) atBot (𝓝 x₀))
    (hx₁ : Tendsto (fun t : ℝ => φ (1 + t * I)) atBot (𝓝 x₁))
    (hy₀ : Tendsto (fun t : ℝ => φ (cornerInv 0 (t * I))) atBot (𝓝 y₀))
    (hy₁ : Tendsto (fun t : ℝ => φ (cornerInv 0 (1 + t * I))) atBot (𝓝 y₁)) :
    π * μ = (o₁ - o₀ - ((η₁ 0 1 - η₁ 0 0) - (η₀ 1 1 - η₀ 1 0)) + Θv)
      - (x₁ - x₀ - ((η₀ 0 1 - η₀ 0 0) - (η₁ 2 1 - η₁ 2 0)) + Θx)
      - (y₁ - y₀ - ((η₀ 2 1 - η₀ 2 0) - (η₁ 1 1 - η₁ 1 0)) + Θy) := by
  obtain ⟨⟨ca, cc, cb⟩, ⟨la, ra⟩, ⟨lc, rc⟩, lb, rb⟩ :=
    triangle_edge_limits hφ ho₀ ho₁ hx₀ hx₁ hy₀ hy₁
  have hfam : ∀ i < 3, IsCurveFamily (triangleFamilies a b c i) := fun i hi => by
    match i, hi with
    | 0, _ => exact ha
    | 1, _ => exact hc
    | 2, _ => exact hb
  have key := (hasPolygonIndex_of_hasTriangleIndex hq hfib hbij ha hb hc hab hbc hac hu hΘx hΘy
    hΘv h).eq_edge_increases_of_deformation hq hfib (φ := fun _ => φ ∘ edgePoint)
    (A := fun i => match i with | 0 => x₁ | 1 => o₀ | _ => y₁)
    (B := fun i => match i with | 0 => o₁ | 1 => y₀ | _ => x₀)
    triangleTimes_lt triangleTimes_three hfam hΨ hDc hD0 hDΨ hη₀c hη₁c hη₀ hη₁
    (fun i hi => by
      match i, hi with
      | 0, _ => exact ca
      | 1, _ => exact cc
      | 2, _ => exact cb)
    (fun i hi s hs => by
      match i, hi with
      | 0, _ => exact hφa s hs
      | 1, _ => exact hφc s hs
      | 2, _ => exact hφb s hs)
    (fun i hi => by
      match i, hi with
      | 0, _ => exact la
      | 1, _ => exact lc
      | 2, _ => exact lb)
    (fun i hi => by
      match i, hi with
      | 0, _ => exact ra
      | 1, _ => exact rc
      | 2, _ => exact rb)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, triangleAngles] at key
  linarith

end FloerAnalysis.Polygon
