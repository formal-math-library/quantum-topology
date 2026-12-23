/-
Drawing words of cups and caps as the zeros of a smooth function on the plane.
-/
import Canon.FurtherNotions.AnnularIsotopy.Realization
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Lagrange

/-!
# Words of cups and caps drawn by equations

A word of cups and caps is drawn in a strip of the plane as the set of the zeros of one smooth
function.  On a horizontal line that meets no cup or cap this function is, up to a positive factor,
the product of the distances to the strings.

## Main results

* `ComparisonTheorems.AnnularIsotopy.Drawing.exists_draws`: every word that fits between two rows of
  points is drawn between these two rows.
-/

namespace ComparisonTheorems.AnnularIsotopy.Drawing

open Set Filter AnnularTL PlanarAlgebraB
open scoped ContDiff Topology

/-! ### Drawings -/

/-- The zeros of `G` between the heights `s` and `t` draw the word `l`: its cups and caps are at
the points `u`, from top to bottom, elsewhere the zeros run through the strip from top to bottom,
and all of them lie over the interval from `α` to `β`. -/
structure Draws (α β : ℝ) (G : ℂ → ℝ) (s t : ℝ) (u : List ℂ) (l : List (ℕ × Bool)) : Prop where
  /-- The zeros lie over the open interval from `α` to `β`. -/
  re_mem : ∀ z, z.im ∈ Icc s t → G z = 0 → z.re ∈ Ioo α β
  /-- The cups and caps are at the points `u`. -/
  turnsAs : List.Forall₂ (TurnsAs {z | G z = 0}) u l
  /-- The cups and caps lie inside the strip. -/
  im_mem : ∀ q ∈ u, q.im ∈ Ioo s t
  /-- The cups and caps are ordered from top to bottom. -/
  pairwise : u.Pairwise fun q q' => q'.im < q.im
  /-- The function is regular at the cups and caps. -/
  fderiv_ne : ∀ q ∈ u, fderiv ℝ G q ≠ 0
  /-- At all other points the zeros form a curve that is not horizontal. -/
  fderiv_one_ne : ∀ z, z.im ∈ Icc s t → G z = 0 → z ∉ u → fderiv ℝ G z 1 ≠ 0

/-- Whether a curve turns at some points as a word says depends on the curve near these points and
at their heights. -/
theorem forall₂_turnsAs_congr {T T' : Set ℂ} {u : List ℂ} {l : List (ℕ × Bool)}
    (h : List.Forall₂ (TurnsAs T) u l) (hT : ∀ q ∈ u, (∀ z, z.im = q.im → (z ∈ T ↔ z ∈ T')) ∧
      ∀ᶠ z in 𝓝 q, z ∈ T ↔ z ∈ T') : List.Forall₂ (TurnsAs T') u l := by
  induction h with
  | nil => exact .nil
  | @cons q g u l h _ ih =>
    refine .cons ?_ (ih fun q hq => hT q (List.mem_cons_of_mem _ hq))
    obtain ⟨hrow, hnear⟩ := hT q List.mem_cons_self
    obtain ⟨hq, hc, f, hf, hf', hd⟩ := h
    refine ⟨(hrow q rfl).1 hq, ?_, f, hf, ?_, hd⟩
    · rw [← hc]
      congr 1
      ext z
      exact ⟨fun hz => ⟨(hrow z hz.2.1).2 hz.1, hz.2⟩, fun hz => ⟨(hrow z hz.2.1).1 hz.1, hz.2⟩⟩
    · filter_upwards [hnear, hf'] with z h₁ h₂
      rw [← h₁, h₂]

variable {α β : ℝ}

namespace Draws

variable {G G' : ℂ → ℝ} {s h t : ℝ} {u u' : List ℂ} {l l' : List (ℕ × Bool)}

/-- Only the values near the strip matter for a drawing. -/
theorem congr (hG : Draws α β G s t u l) (h : ∀ z, z.im ∈ Icc s t → G =ᶠ[𝓝 z] G') :
    Draws α β G' s t u l where
  re_mem z hz hz' := hG.re_mem z hz ((h z hz).eq_of_nhds.trans hz')
  turnsAs := forall₂_turnsAs_congr hG.turnsAs fun q hq => by
    have hq' := Ioo_subset_Icc_self (hG.im_mem q hq)
    refine ⟨fun z hz => ?_, (h q hq').mono fun z hz => ?_⟩
    · rw [mem_ofPred_eq, mem_ofPred_eq, (h z (hz ▸ hq')).eq_of_nhds]
    · rw [mem_ofPred_eq, mem_ofPred_eq, hz]
  im_mem := hG.im_mem
  pairwise := hG.pairwise
  fderiv_ne q hq := by
    rw [← (h q (Ioo_subset_Icc_self (hG.im_mem q hq))).fderiv_eq]
    exact hG.fderiv_ne q hq
  fderiv_one_ne z hz hz' hu := by
    rw [← (h z hz).fderiv_eq]
    exact hG.fderiv_one_ne z hz ((h z hz).eq_of_nhds.trans hz') hu

/-- Drawings in two strips one above the other form one drawing. -/
theorem append (hst : h ∈ Icc s t) (hG : Draws α β G h t u l) (hG' : Draws α β G s h u' l') :
    Draws α β G s t (u ++ u') (l ++ l') where
  re_mem z hz hz' := by
    rcases le_total h z.im with h' | h'
    · exact hG.re_mem z ⟨h', hz.2⟩ hz'
    · exact hG'.re_mem z ⟨hz.1, h'⟩ hz'
  turnsAs := List.rel_append hG.turnsAs hG'.turnsAs
  im_mem q hq := by
    rcases List.mem_append.1 hq with hq | hq
    · exact ⟨hst.1.trans_lt (hG.im_mem q hq).1, (hG.im_mem q hq).2⟩
    · exact ⟨(hG'.im_mem q hq).1, (hG'.im_mem q hq).2.trans_le hst.2⟩
  pairwise := List.pairwise_append.2 ⟨hG.pairwise, hG'.pairwise, fun q hq q' hq' =>
    (hG'.im_mem q' hq').2.trans (hG.im_mem q hq).1⟩
  fderiv_ne q hq := (List.mem_append.1 hq).elim (hG.fderiv_ne q) (hG'.fderiv_ne q)
  fderiv_one_ne z hz hz' hu := by
    rw [List.mem_append, not_or] at hu
    rcases le_total h z.im with h' | h'
    · exact hG.fderiv_one_ne z ⟨h', hz.2⟩ hz' hu.1
    · exact hG'.fderiv_one_ne z ⟨hz.1, h'⟩ hz' hu.2

end Draws

/-- Smooth functions that agree near a horizontal line are glued along it. -/
theorem exists_glue {G₁ G₂ : ℂ → ℝ} {h : ℝ} (h₁ : ContDiff ℝ ∞ G₁) (h₂ : ContDiff ℝ ∞ G₂)
    (hG : ∀ z, z.im = h → G₁ =ᶠ[𝓝 z] G₂) : ∃ G, ContDiff ℝ ∞ G ∧
      (∀ z, h ≤ z.im → G₁ =ᶠ[𝓝 z] G) ∧ ∀ z, z.im ≤ h → G₂ =ᶠ[𝓝 z] G := by
  let G : ℂ → ℝ := fun z => if h ≤ z.im then G₁ z else G₂ z
  have ha : ∀ z, h ≤ z.im → G₁ =ᶠ[𝓝 z] G := by
    intro z hz
    rcases hz.eq_or_lt with hz | hz
    · filter_upwards [hG z hz.symm] with w hw
      simp only [G]
      split_ifs
      · rfl
      · exact hw
    · filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
      exact (if_pos hw.le).symm
  have hb : ∀ z, z.im ≤ h → G₂ =ᶠ[𝓝 z] G := by
    intro z hz
    rcases hz.eq_or_lt with hz | hz
    · exact (hG z hz).symm.trans (ha z hz.ge)
    · filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hz)] with w hw
      exact (if_neg hw.not_ge).symm
  refine ⟨G, contDiff_iff_contDiffAt.2 fun z => ?_, ha, hb⟩
  rcases le_total h z.im with hz | hz
  · exact h₁.contDiffAt.congr_of_eventuallyEq (ha z hz).symm
  · exact h₂.contDiffAt.congr_of_eventuallyEq (hb z hz).symm

/-! ### Rows of points -/

/-- The polynomial with the given zeros vanishes at these numbers only. -/
theorem prod_sub_eq_zero {S : Finset ℝ} {x : ℝ} : ∏ a ∈ S, (x - a) = 0 ↔ x ∈ S := by
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

/-- The product of the signed distances to distinct points has a nonzero derivative at each of
them. -/
theorem exists_hasDerivAt_prod_sub {ι : Type*} {s : Finset ι} {v : ι → ℝ} (hv : InjOn v s) {i : ι}
    (hi : i ∈ s) : ∃ d ≠ 0, HasDerivAt (fun x => ∏ j ∈ s, (x - v j)) d (v i) := by
  classical
  refine ⟨∏ j ∈ s.erase i, (v i - v j), Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 ?_, ?_⟩
  · exact fun h => Finset.ne_of_mem_erase hj (hv (Finset.mem_of_mem_erase hj) hi h.symm)
  · have h := (Lagrange.nodal s v).hasDerivAt (v i)
    rw [Lagrange.eval_nodal_derivative_eval_node_eq hi, Lagrange.eval_nodal] at h
    simpa only [Lagrange.eval_nodal] using h

/-- The derivative in the horizontal direction is that of the function on a horizontal line. -/
theorem fderiv_one_eq {G : ℂ → ℝ} {z : ℂ} {d : ℝ} (hG : DifferentiableAt ℝ G z)
    (h : HasDerivAt (fun x : ℝ => G ⟨x, z.im⟩) d z.re) : fderiv ℝ G z 1 = d := by
  have h₁ : HasDerivAt (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) 1 z.re := by
    have h₂ := (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const (z.im * Complex.I)
    simpa [Complex.mk_eq_add_mul_I] using h₂
  exact (hG.hasFDerivAt.comp_hasDerivAt z.re h₁).unique h

/-- A smooth function that passes from `0` to `1` between `s` and `t`. -/
theorem exists_transition {s t : ℝ} (hst : s < t) : ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧
    (∀ v, S v ∈ Icc (0 : ℝ) 1) ∧ (∀ v ≤ s, S =ᶠ[𝓝 v] 0) ∧ ∀ v, t ≤ v → S =ᶠ[𝓝 v] 1 := by
  have h : 0 < t - s := sub_pos.2 hst
  refine ⟨fun v => Real.smoothTransition (3 * (v - s) / (t - s) - 1),
    Real.smoothTransition.contDiff.comp (by fun_prop), fun v =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun v hv => ?_,
    fun v hv => ?_⟩
  · have hv' : v < s + (t - s) / 3 := by linarith
    filter_upwards [gt_mem_nhds hv'] with w hw
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, div_le_one h]
    linarith
  · have hv' : t - (t - s) / 3 < v := by linarith
    filter_upwards [lt_mem_nhds hv'] with w hw
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ h]
    linarith

/-- A function that on every horizontal line of a strip is the product of the signed distances to
distinct points draws the empty word. -/
theorem draws_nil {ι : Type*} {S : Finset ι} {f : ℝ → ι → ℝ} (hf : ∀ y, InjOn (f y) S)
    (hf' : ∀ y, ∀ i ∈ S, f y i ∈ Ioo α β) {G : ℂ → ℝ} (hG : Differentiable ℝ G) {s t : ℝ}
    (h : ∀ z, z.im ∈ Icc s t → G z = ∏ i ∈ S, (z.re - f z.im i)) : Draws α β G s t [] [] where
  re_mem z hz hz' := by
    obtain ⟨i, hi, h'⟩ := Finset.prod_eq_zero_iff.1 ((h z hz).symm.trans hz')
    exact sub_eq_zero.1 h' ▸ hf' _ i hi
  turnsAs := .nil
  im_mem := by simp
  pairwise := .nil
  fderiv_ne := by simp
  fderiv_one_ne z hz hz' _ := by
    obtain ⟨i, hi, h'⟩ := Finset.prod_eq_zero_iff.1 ((h z hz).symm.trans hz')
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_prod_sub (hf z.im) hi
    rwa [fderiv_one_eq (hG z) ((sub_eq_zero.1 h' ▸ hd').congr_of_eventuallyEq
      (.of_forall fun x => h ⟨x, z.im⟩ hz))]

/-- Two rows of equally many points are joined by strings that run from top to bottom. -/
theorem exists_draws_nil {s t : ℝ} (hst : s < t) {X Y : Finset ℝ} (hX : ↑X ⊆ Ioo α β)
    (hY : ↑Y ⊆ Ioo α β) (h : X.card = Y.card) :
    ∃ G, ContDiff ℝ ∞ G ∧ Draws α β G s t [] [] ∧
      (∀ z, t ≤ z.im → G =ᶠ[𝓝 z] fun w => ∏ a ∈ X, (w.re - a)) ∧
      ∀ z, z.im ≤ s → G =ᶠ[𝓝 z] fun w => ∏ a ∈ Y, (w.re - a) := by
  obtain ⟨S, hS, hS01, hS0, hS1⟩ := exists_transition hst
  let x := X.orderEmbOfFin rfl
  let y := Y.orderEmbOfFin h.symm
  let f : ℝ → Fin X.card → ℝ := fun v i => (1 - S v) * y i + S v * x i
  have hG : ContDiff ℝ ∞ fun z : ℂ => ∏ i, (z.re - f z.im i) := by
    refine contDiff_prod fun i _ => ?_
    have h₁ : ContDiff ℝ ∞ fun z : ℂ => S z.im := hS.comp Complex.imCLM.contDiff
    have h₂ : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
    exact h₂.sub (((contDiff_const.sub h₁).mul contDiff_const).add (h₁.mul contDiff_const))
  have hf : ∀ v, StrictMono (f v) := by
    intro v i j hij
    have h₁ := x.strictMono hij
    have h₂ := y.strictMono hij
    have h₃ := hS01 v
    simp only [f]
    rcases h₃.1.eq_or_lt with h₄ | h₄
    · simpa [← h₄] using h₂
    · nlinarith [mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.2 h₃.2), mul_lt_mul_of_pos_left h₁ h₄]
  refine ⟨_, hG, draws_nil (fun v => (hf v).injective.injOn) (fun v i _ => ?_)
    (hG.differentiable (by simp)) fun z _ => rfl, fun z hz => ?_, fun z hz => ?_⟩
  · exact convex_Ioo α β (hY (Y.orderEmbOfFin_mem _ i)) (hX (X.orderEmbOfFin_mem _ i))
      (sub_nonneg.2 (hS01 _).2) (hS01 _).1 (by ring)
  · filter_upwards [Complex.continuous_im.continuousAt.eventually (hS1 _ hz)] with w hw
    have h₂ := Finset.prod_map Finset.univ x.toEmbedding (fun a => w.re - a)
    rw [Finset.map_orderEmbOfFin_univ] at h₂
    simp [f, hw, h₂]
  · filter_upwards [Complex.continuous_im.continuousAt.eventually (hS0 _ hz)] with w hw
    have h₂ := Finset.prod_map Finset.univ y.toEmbedding (fun a => w.re - a)
    rw [Finset.map_orderEmbOfFin_univ] at h₂
    simp [f, hw, h₂]

/-- A smooth function whose zeros are vertical strings at the points of `X` and one more string,
which turns at the point `c + m * I` and ends on the two vertical lines at the distance `r`. -/
theorem exists_turn {X : Finset ℝ} {c r : ℝ} (hr : 0 < r) (hX : ∀ x ∈ X, x ∉ Icc (c - r) (c + r))
    {m k : ℝ} (hk : k ≠ 0) : ∃ G : ℂ → ℝ, ContDiff ℝ ∞ G ∧
      (∀ z, 1 ≤ k * (z.im - m) → G =ᶠ[𝓝 z] fun w => ∏ a ∈ X, (w.re - a)) ∧
      (∀ z, k * (z.im - m) ≤ -1 →
        G =ᶠ[𝓝 z] fun w => ∏ a ∈ insert (c - r) (insert (c + r) X), (w.re - a)) ∧
      (∀ z, G z = 0 → z.re ∈ X ∨ z.re ∈ Icc (c - r) (c + r)) ∧
      (∀ z, G z = 0 → z ≠ ⟨c, m⟩ → fderiv ℝ G z 1 ≠ 0) ∧ fderiv ℝ G ⟨c, m⟩ ≠ 0 ∧
      (∀ x, G ⟨x, m⟩ = 0 ↔ x ∈ X ∨ x = c) ∧
      ∀ᶠ z in 𝓝 ⟨c, m⟩, G z = 0 ↔ z.im = m - (z.re - c) ^ 2 / (r ^ 2 * k) := by
  obtain ⟨A, hA, hA01, hA0, hA1⟩ := exists_transition (show (-1 : ℝ) < -1 / 2 by norm_num)
  obtain ⟨C, hC, hC01, hC0, hC1⟩ := exists_transition (show (1 / 2 : ℝ) < 1 by norm_num)
  let B : ℝ → ℝ := fun v => A v * (v + 1) - 1
  let P : ℝ → ℝ := fun x => ∏ a ∈ X, (x - a)
  let Q : ℝ → ℝ → ℝ := fun v x => (1 - C v) * ((x - c) ^ 2 + r ^ 2 * B v) + C v
  let G : ℂ → ℝ := fun z => P z.re * Q (k * (z.im - m)) z.re
  have hB : ∀ v ≤ 0, -1 ≤ B v ∧ (B v = 0 → v = 0) := by
    intro v hv
    rcases le_or_gt v (-1) with h | h
    · simp [B, (hA0 v h).eq_of_nhds]
    · have h₁ : 0 ≤ A v * (v + 1) := mul_nonneg (hA01 v).1 (by linarith)
      have h₂ : A v * (v + 1) ≤ v + 1 := mul_le_of_le_one_left (by linarith) (hA01 v).2
      exact ⟨by simp only [B]; linarith, fun h₃ => by simp only [B] at h₃; linarith⟩
  have hC0' : ∀ v ≤ 0, C v = 0 := fun v hv => (hC0 v (by linarith)).eq_of_nhds
  have hB' : ∀ v, 0 ≤ v → B v = v := fun v hv => by
    simp [B, (hA1 v (by linarith)).eq_of_nhds]
  have hQ : ∀ v x, Q v x = 0 → v ≤ 0 ∧ x ∈ Icc (c - r) (c + r) ∧ (x = c → v = 0) := by
    intro v x h
    have hv : v ≤ 0 := by
      by_contra! hv
      have h₁ : 0 < (x - c) ^ 2 + r ^ 2 * v := by positivity
      have h₂ := hC01 v
      simp only [Q, hB' v hv.le] at h
      rcases h₂.1.eq_or_lt with h₃ | h₃
      · rw [← h₃] at h
        linarith
      · linarith [mul_nonneg (sub_nonneg.2 h₂.2) h₁.le]
    simp only [Q, hC0' v hv, sub_zero, one_mul, add_zero] at h
    have h₁ : |x - c| ≤ r := by
      refine abs_le_of_sq_le_sq ?_ hr.le
      nlinarith [(hB v hv).1, sq_nonneg r]
    refine ⟨hv, ⟨by linarith [(abs_le.1 h₁).1], by linarith [(abs_le.1 h₁).2]⟩, fun h₂ => ?_⟩
    exact (hB v hv).2 (by simpa [h₂, hr.ne'] using h)
  have hP₀ : ∀ x, P x = 0 ↔ x ∈ X := fun x => prod_sub_eq_zero
  have hP : ContDiff ℝ ∞ P := contDiff_prod fun a _ => contDiff_id.sub contDiff_const
  have hG : ContDiff ℝ ∞ G := by
    have h₁ : ContDiff ℝ ∞ fun z : ℂ => k * (z.im - m) :=
      contDiff_const.mul (Complex.imCLM.contDiff.sub contDiff_const)
    have h₂ : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
    have h₃ := hA.comp h₁
    have h₄ := hC.comp h₁
    refine (hP.comp h₂).mul (ContDiff.add (ContDiff.mul (contDiff_const.sub h₄)
      (((h₂.sub contDiff_const).pow 2).add (contDiff_const.mul ?_))) h₄)
    exact (h₃.mul (h₁.add contDiff_const)).sub contDiff_const
  have hcX : P c ≠ 0 := fun h => hX c ((hP₀ c).1 h) ⟨by linarith, by linarith⟩
  have him : ∀ z : ℂ, Tendsto (fun w : ℂ => k * (w.im - m)) (𝓝 z) (𝓝 (k * (z.im - m))) := fun z =>
    (continuous_const.mul (Complex.continuous_im.sub continuous_const)).continuousAt
  have hnear : ∀ᶠ z in 𝓝 ⟨c, m⟩, P z.re ≠ 0 ∧
      G z = P z.re * ((z.re - c) ^ 2 + r ^ 2 * (k * (z.im - m))) := by
    have h₀ : k * ((⟨c, m⟩ : ℂ).im - m) = 0 := by simp
    filter_upwards [(him ⟨c, m⟩).eventually (hC0 _ (h₀.trans_le (by norm_num))),
      (him ⟨c, m⟩).eventually (hA1 _ (by rw [h₀]; norm_num)),
      (hP.continuous.comp Complex.continuous_re).continuousAt.eventually_ne hcX] with z h₁ h₂ h₃
    exact ⟨h₃, by simp [G, Q, B, h₁, h₂]⟩
  refine ⟨G, hG, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hz' => ?_, fun h => ?_,
    fun x => by simp [G, Q, hC0' 0, hB' 0, hP₀, sub_eq_zero], ?_⟩
  · filter_upwards [(him z).eventually (hC1 _ hz)] with w hw
    simp [G, Q, P, hw]
  · filter_upwards [(him z).eventually (hC0 _ (hz.trans (by norm_num))),
      (him z).eventually (hA0 _ hz)] with w hw hw'
    rw [Finset.prod_insert, Finset.prod_insert]
    · simp only [G, Q, P, B, hw, hw', Pi.zero_apply]
      ring
    · exact fun h => hX _ h ⟨by linarith, le_rfl⟩
    · rw [Finset.mem_insert, not_or]
      exact ⟨by linarith, fun h => hX _ h ⟨le_rfl, by linarith⟩⟩
  · exact (mul_eq_zero.1 hz).imp (hP₀ _).1 fun h => (hQ _ _ h).2.1
  · have h₁ := ((((hasDerivAt_id z.re).sub_const c).pow 2).add_const
      (r ^ 2 * B (k * (z.im - m)))).const_mul (1 - C (k * (z.im - m)))
    have h₂ : fderiv ℝ G z 1 = deriv P z.re * Q (k * (z.im - m)) z.re +
        P z.re * ((1 - C (k * (z.im - m))) * (2 * (z.re - c))) :=
      fderiv_one_eq (hG.differentiable (by simp) z) ((hP.differentiable (by simp)
        z.re).hasDerivAt.mul ((h₁.add_const (C (k * (z.im - m)))).congr_deriv (by simp)))
    rw [h₂]
    by_cases hx : P z.re = 0
    · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_prod_sub (injOn_id (X : Set ℝ)) ((hP₀ _).1 hx)
      rw [hx, zero_mul, add_zero, show deriv P z.re = d from hd'.deriv]
      exact mul_ne_zero hd fun h => hX _ ((hP₀ _).1 hx) (hQ _ _ h).2.1
    · have h₃ := (mul_eq_zero.1 hz).resolve_left hx
      rw [h₃, mul_zero, zero_add, hC0' _ (hQ _ _ h₃).1, sub_zero, one_mul]
      refine mul_ne_zero hx (mul_ne_zero two_ne_zero (sub_ne_zero.2 fun h => hz' ?_))
      have h₄ := ((mul_eq_zero.1 ((hQ _ _ h₃).2.2 h)).resolve_left hk)
      exact Complex.ext h (sub_eq_zero.1 h₄)
  · have h₁ : HasDerivAt (fun y : ℝ => (⟨c, y⟩ : ℂ)) Complex.I m := by
      have h₁ := ((Complex.ofRealCLM.hasDerivAt (x := m)).mul_const Complex.I).const_add (c : ℂ)
      simpa [Complex.mk_eq_add_mul_I] using h₁
    have h₂ := (hG.differentiable (by simp) ⟨c, m⟩).hasFDerivAt.comp_hasDerivAt m h₁
    have h₃ := ((((hasDerivAt_id m).sub_const m).const_mul k).const_mul (r ^ 2)).const_mul (P c)
    have h₄ : (fun y => P c * (r ^ 2 * (k * (id y - m)))) =ᶠ[𝓝 m] G ∘ Complex.mk c :=
      (h₁.continuousAt.eventually hnear).mono fun y hy => by simpa using hy.2.symm
    have h₅ := (h₂.congr_of_eventuallyEq h₄).unique h₃
    rw [h, zero_apply, mul_one] at h₅
    exact mul_ne_zero hcX (mul_ne_zero (pow_ne_zero 2 hr.ne') hk) h₅.symm
  · filter_upwards [hnear] with z h₁
    rw [h₁.2, mul_eq_zero, or_iff_right h₁.1]
    constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring

/-- A row of points and the same row with two neighbouring points more are joined by vertical
strings and one cap, if the longer row is below (`b = true`), or one cup, if it is above. -/
theorem exists_draws_singleton {s t : ℝ} (hst : s < t) {X : Finset ℝ} (hX : ↑X ⊆ Ioo α β) {c r : ℝ}
    (hr : 0 < r) (hcr : Icc (c - r) (c + r) ⊆ Ioo α β) (hd : ∀ x ∈ X, x ∉ Icc (c - r) (c + r))
    (b : Bool) : ∃ G q, ContDiff ℝ ∞ G ∧ Draws α β G s t [q] [({x ∈ X | x < c}.card, b)] ∧
      (∀ z, (if b then t ≤ z.im else z.im ≤ s) → G =ᶠ[𝓝 z] fun w => ∏ a ∈ X, (w.re - a)) ∧
      ∀ z, (if b then z.im ≤ s else t ≤ z.im) →
        G =ᶠ[𝓝 z] fun w => ∏ a ∈ insert (c - r) (insert (c + r) X), (w.re - a) := by
  have h : 0 < (t - s) / 2 := by linarith
  obtain ⟨k, hk, hkb, hk₁⟩ : ∃ k : ℝ, k ≠ 0 ∧ (if b then 0 < k else k < 0) ∧
      k * ((t - s) / 2) = if b then 1 else -1 := by
    cases b
    · exact ⟨-((t - s) / 2)⁻¹, neg_ne_zero.2 (inv_ne_zero h.ne'), neg_neg_of_pos (inv_pos.2 h), by
        rw [neg_mul, inv_mul_cancel₀ h.ne']; rfl⟩
    · exact ⟨((t - s) / 2)⁻¹, inv_ne_zero h.ne', inv_pos.2 h, inv_mul_cancel₀ h.ne'⟩
  obtain ⟨G, hG, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_turn hr hd hk (m := (s + t) / 2)
  have hf : ∀ x, HasDerivAt (fun x : ℝ => (s + t) / 2 - (x - c) ^ 2 / (r ^ 2 * k))
      (-(2 * (x - c) / (r ^ 2 * k))) x := fun x => by
    simpa using ((((hasDerivAt_id x).sub_const c).pow 2).div_const (r ^ 2 * k)).const_sub _
  have hf' : ∀ x, HasDerivAt (fun x : ℝ => -(2 * (x - c) / (r ^ 2 * k))) (-(2 / (r ^ 2 * k))) x :=
    fun x => by
      simpa using ((((hasDerivAt_id x).sub_const c).const_mul 2).div_const (r ^ 2 * k)).fun_neg
  refine ⟨G, ⟨c, (s + t) / 2⟩, hG, ⟨fun z _ hz => ?_, .cons ⟨?_, ?_, fun x => (s + t) / 2 -
    (x - c) ^ 2 / (r ^ 2 * k), by fun_prop, h₇, ?_⟩ .nil, ?_, ?_, ?_, fun z _ hz hz' => ?_⟩, ?_, ?_⟩
  · exact (h₃ z hz).elim (fun h => hX h) fun h => hcr h
  · exact (h₆ c).2 (Or.inr rfl)
  · have h : {z | z ∈ {z | G z = 0} ∧ z.im = (s + t) / 2 ∧ z.re < c} =
        (fun x : ℝ => (⟨x, (s + t) / 2⟩ : ℂ)) '' ({x ∈ X | x < c} : Finset ℝ) := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, mem_image, Complex.mk.injEq, Finset.coe_filter]
      constructor
      · rintro ⟨h, rfl, hx⟩
        exact ⟨x, ⟨((h₆ x).1 h).resolve_right hx.ne, hx⟩, rfl, rfl⟩
      · rintro ⟨x, ⟨h, hx⟩, rfl, rfl⟩
        exact ⟨(h₆ x).2 (Or.inl h), rfl, hx⟩
    rw [h, Function.Injective.encard_image (fun x y hxy => congrArg Complex.re hxy),
      encard_coe_eq_coe_finsetCard]
  · rw [funext fun x => (hf x).deriv, (hf' c).deriv]
    have h : 0 < r ^ 2 := pow_pos hr 2
    cases b
    · exact ⟨by simp, neg_pos.2 (div_neg_of_pos_of_neg two_pos (mul_neg_of_pos_of_neg h hkb))⟩
    · exact ⟨by simp, neg_neg_of_pos (div_pos two_pos (mul_pos h hkb))⟩
  · simp only [List.mem_singleton, forall_eq, mem_Ioo]
    constructor <;> linarith
  · exact List.pairwise_singleton _ _
  · simpa using h₅
  · exact h₄ z hz (by simpa using hz')
  · refine fun z hz => h₁ z ?_
    cases b <;> simp only [Bool.false_eq_true, if_true, if_false] at hz hkb hk₁ <;> nlinarith
  · refine fun z hz => h₂ z ?_
    cases b <;> simp only [Bool.false_eq_true, if_true, if_false] at hz hkb hk₁ <;> nlinarith

/-- A row of points has a gap with any possible number of points on its left. -/
theorem exists_gap {X : Finset ℝ} (hαβ : α < β) (hX : ↑X ⊆ Ioo α β) {p : ℕ} (hp : p ≤ X.card) :
    ∃ c r, 0 < r ∧ Icc (c - r) (c + r) ⊆ Ioo α β ∧ (∀ x ∈ X, x ∉ Icc (c - r) (c + r)) ∧
      {x ∈ X | x < c}.card = p := by
  obtain ⟨c, hc, hcX, hcp⟩ : ∃ c ∈ Ioo α β, c ∉ X ∧ {x ∈ X | x < c}.card = p := by
    induction X using Finset.induction_on_max generalizing β with
    | empty => exact ⟨(α + β) / 2, ⟨by linarith, by linarith⟩, by simp, by simpa [eq_comm] using hp⟩
    | insert a X ha ih =>
      have haX : a ∉ X := fun h => (ha a h).false
      have ha' := hX (Finset.mem_insert_self a X)
      rcases hp.lt_or_eq with hp | hp
      · rw [Finset.card_insert_of_notMem haX, Nat.lt_succ_iff] at hp
        obtain ⟨c, hc, hcX, hcp⟩ := ih ha'.1
          (fun x hx => ⟨(hX (Finset.mem_insert_of_mem hx)).1, ha x hx⟩) hp
        refine ⟨c, ⟨hc.1, hc.2.trans ha'.2⟩, ?_, ?_⟩
        · rw [Finset.mem_insert, not_or]
          exact ⟨hc.2.ne, hcX⟩
        · rwa [Finset.filter_insert, if_neg hc.2.not_gt]
      · have h : ∀ x ∈ insert a X, x < (a + β) / 2 := by
          rw [Finset.forall_mem_insert]
          exact ⟨by linarith [ha'.2], fun x hx => by linarith [ha x hx, ha'.2]⟩
        exact ⟨(a + β) / 2, ⟨by linarith [ha'.1], by linarith [ha'.2]⟩, fun h' => (h _ h').false,
          by rw [Finset.filter_true_of_mem h, hp]⟩
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_Ioo.sdiff X.finite_toSet.isClosed).mem_nhds ⟨hc, hcX⟩)
  rw [Real.closedBall_eq_Icc] at hr'
  exact ⟨c, r, hr, hr'.trans sdiff_subset, fun x hx h => (hr' h).2 hx, hcp⟩

/-- Two neighbours in a row of points, with a given number of points on their left. -/
theorem exists_pair {X : Finset ℝ} {p : ℕ} (hp : p + 2 ≤ X.card) :
    ∃ (Y : Finset ℝ) (c r : ℝ), 0 < r ∧ (∀ x ∈ Y, x ∉ Icc (c - r) (c + r)) ∧
      X = insert (c - r) (insert (c + r) Y) ∧ {x ∈ Y | x < c}.card = p := by
  let e := X.orderEmbOfFin rfl
  let i : Fin X.card := ⟨p, by omega⟩
  let j : Fin X.card := ⟨p + 1, by omega⟩
  have hij : e i < e j := e.strictMono (Nat.lt_succ_self p)
  have h₁ : (e i + e j) / 2 - (e j - e i) / 2 = e i := by ring
  have h₂ : (e i + e j) / 2 + (e j - e i) / 2 = e j := by ring
  have hY : ∀ x ∈ (X.erase (e i)).erase (e j), ∃ k, e k = x ∧ (k < i ∨ j < k) := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase, ← Finset.mem_coe, ← X.range_orderEmbOfFin rfl] at hx
    obtain ⟨hj, hi, k, rfl⟩ := hx
    refine ⟨k, rfl, ?_⟩
    have h₃ : k ≠ i := fun h => hi (congrArg e h)
    have h₄ : k ≠ j := fun h => hj (congrArg e h)
    rw [Fin.ne_iff_vne] at h₃ h₄
    simp only [Fin.lt_def, i, j] at h₃ h₄ ⊢
    omega
  refine ⟨(X.erase (e i)).erase (e j), (e i + e j) / 2, (e j - e i) / 2, by linarith, ?_, ?_, ?_⟩
  · rw [h₁, h₂]
    intro x hx hx'
    obtain ⟨k, rfl, hk | hk⟩ := hY x hx
    · exact (e.strictMono hk).not_ge hx'.1
    · exact (e.strictMono hk).not_ge hx'.2
  · rw [h₁, h₂, Finset.insert_erase, Finset.insert_erase (X.orderEmbOfFin_mem _ _)]
    exact Finset.mem_erase.2 ⟨hij.ne', X.orderEmbOfFin_mem _ _⟩
  · have h : {x ∈ (X.erase (e i)).erase (e j) | x < (e i + e j) / 2} =
        (Finset.Iio i).map e.toEmbedding := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
      constructor
      · rintro ⟨hx, hx'⟩
        obtain ⟨k, rfl, hk | hk⟩ := hY x hx
        · exact ⟨k, hk, rfl⟩
        · linarith [e.strictMono hk]
      · rintro ⟨k, hk, rfl⟩
        have h₃ := e.strictMono hk
        refine ⟨Finset.mem_erase.2 ⟨(h₃.trans hij).ne, Finset.mem_erase.2 ⟨h₃.ne,
          X.orderEmbOfFin_mem _ _⟩⟩, ?_⟩
        change e k < _
        linarith
    rw [h, Finset.card_map, Fin.card_Iio]

/-- A word that fits between two rows of points is drawn between them. -/
theorem exists_draws {s t : ℝ} (hst : s < t) (hαβ : α < β) {X Y : Finset ℝ} (hX : ↑X ⊆ Ioo α β)
    (hY : ↑Y ⊆ Ioo α β) {l : List (ℕ × Bool)} (h : PlainValid X.card l Y.card) :
    ∃ G u, ContDiff ℝ ∞ G ∧ Draws α β G s t u l ∧
      (∀ z, t ≤ z.im → G =ᶠ[𝓝 z] fun w => ∏ a ∈ X, (w.re - a)) ∧
      ∀ z, z.im ≤ s → G =ᶠ[𝓝 z] fun w => ∏ a ∈ Y, (w.re - a) := by
  induction l generalizing t X with
  | nil =>
    obtain ⟨G, h⟩ := exists_draws_nil hst hX hY h
    exact ⟨G, [], h⟩
  | cons g l ih =>
    have hm : (s + t) / 2 < t := by linarith
    obtain ⟨Z, G₁, q, hZ, hZY, h₁, h₂, h₃, h₄⟩ : ∃ (Z : Finset ℝ) (G₁ : ℂ → ℝ) (q : ℂ),
        ↑Z ⊆ Ioo α β ∧ PlainValid Z.card l Y.card ∧ ContDiff ℝ ∞ G₁ ∧
        Draws α β G₁ ((s + t) / 2) t [q] [g] ∧
        (∀ z, t ≤ z.im → G₁ =ᶠ[𝓝 z] fun w => ∏ a ∈ X, (w.re - a)) ∧
        ∀ z, z.im ≤ (s + t) / 2 → G₁ =ᶠ[𝓝 z] fun w => ∏ a ∈ Z, (w.re - a) := by
      have hcard : ∀ {Z : Finset ℝ} {c r : ℝ}, 0 < r → (∀ x ∈ Z, x ∉ Icc (c - r) (c + r)) →
          (insert (c - r) (insert (c + r) Z)).card = Z.card + 2 := fun {Z c r} hr hZ => by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
        · exact fun h => hZ _ h ⟨by linarith, le_rfl⟩
        · rw [Finset.mem_insert, not_or]
          exact ⟨by linarith, fun h => hZ _ h ⟨le_rfl, by linarith⟩⟩
      obtain ⟨p, _ | _⟩ := g
      · obtain ⟨Z, c, r, hr, hZ, rfl, hp⟩ := exists_pair h.1
        have hc := hX (Finset.mem_insert_self _ _)
        have hc' := hX (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hZX : ↑Z ⊆ Ioo α β := fun x hx =>
          hX (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
        obtain ⟨G₁, q, h₁, h₂, h₃, h₄⟩ :=
          exists_draws_singleton hm hZX hr (Icc_subset_Ioo hc.1 hc'.2) hZ false
        rw [hp] at h₂
        refine ⟨Z, G₁, q, hZX, ?_, h₁, h₂, h₄, h₃⟩
        have h₅ := h.2
        rw [hcard hr hZ] at h₅
        exact h₅
      · obtain ⟨c, r, hr, hcr, hc, hp⟩ := exists_gap hαβ hX h.1
        obtain ⟨G₁, q, h₁, h₂, h₃, h₄⟩ := exists_draws_singleton hm hX hr hcr hc true
        rw [hp] at h₂
        refine ⟨_, G₁, q, ?_, ?_, h₁, h₂, h₃, h₄⟩
        · rw [Finset.coe_insert, Finset.coe_insert]
          exact insert_subset (hcr ⟨le_rfl, by linarith⟩)
            (insert_subset (hcr ⟨by linarith, le_rfl⟩) hX)
        · rw [hcard hr hc]
          exact h.2
    obtain ⟨G₂, u, h₅, h₆, h₇, h₈⟩ := ih (t := (s + t) / 2) (by linarith) hZ hZY
    obtain ⟨G, hG, hG₁, hG₂⟩ := exists_glue (h := (s + t) / 2) h₁ h₅ fun z hz =>
      (h₄ z hz.le).trans (h₇ z hz.ge).symm
    exact ⟨G, [q] ++ u, hG, (h₂.congr fun z hz => hG₁ z hz.1).append ⟨by linarith, hm.le⟩
      (h₆.congr fun z hz => hG₂ z hz.2), fun z hz => (hG₁ z (hm.le.trans hz)).symm.trans (h₃ z hz),
      fun z hz => (hG₂ z (by linarith)).symm.trans (h₈ z hz)⟩

end ComparisonTheorems.AnnularIsotopy.Drawing
