/-
Straightening a moving polygon over a slab on which no two vertices pass each other.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Prism.SlabShift
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Polygon

/-!
# The map of a slab

A simple polygon moves linearly, each side in a fixed direction, and in a slab no two of its
vertices come over each other.  Then the vertices are columns and the sides are lines, of which two
either have a column in common or differ over every point that is under both.  So constants for the
shifts exist, and the shifts carry the polygon at each height onto that at the foot.  Divided by the
shift at the foot they fix everything below the slab.

## Main results

* `LowDimensionalTopology.Tower.SlabShift.exists_fits`.
* `LowDimensionalTopology.Tower.exists_slabHomeomorph`.
-/

open Set Function Filter

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A continuous function without zeros has one sign on a connected set. -/
theorem mul_pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S) (h : ∀ x ∈ S, f x ≠ 0) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : 0 < f x * f y := by
  rcases lt_trichotomy (f x * f y) 0 with hlt | heq | hgt
  · exfalso
    rcases mul_neg_iff.1 hlt with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hy hx hf ⟨h₂.le, h₁.le⟩
      exact h z hz hz0
    · obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hx hy hf ⟨h₁.le, h₂.le⟩
      exact h z hz hz0
  · exact absurd heq (mul_ne_zero (h x hx) (h y hy))
  · exact hgt

/-- A positive continuous function on a compact set lies strictly between large factors. -/
theorem eventually_mem_Ioo_inv {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {f : X → ℝ} (hf : ContinuousOn f S) (h : ∀ x ∈ S, 0 < f x) :
    ∀ᶠ M : ℝ in atTop, ∀ x ∈ S, f x ∈ Ioo M⁻¹ M := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨a, ha, hamin⟩ := hS.exists_isMinOn hne hf
  obtain ⟨b, hb, hbmax⟩ := hS.exists_isMaxOn hne hf
  filter_upwards [eventually_gt_atTop (f a)⁻¹, eventually_gt_atTop (f b),
    eventually_gt_atTop (0 : ℝ)] with M h₁ h₂ h₃ x hx
  exact ⟨((inv_lt_comm₀ h₃ (h a ha)).2 h₁).trans_le (hamin hx), (hbmax hx).trans_lt h₂⟩

/-- Where a function is negative at the zeros of a weight, large multiples of the weight bound
it on a compact set. -/
theorem eventually_le_mul {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {f p : X → ℝ} (hf : Continuous f) (hp : Continuous p) (hp0 : ∀ x, 0 ≤ p x)
    (h : ∀ x ∈ S, p x = 0 → f x < 0) : ∀ᶠ K : ℝ in atTop, ∀ x ∈ S, f x ≤ K * p x := by
  have hT : IsCompact (S ∩ f ⁻¹' Ici 0) := hS.inter_right (isClosed_Ici.preimage hf)
  have hpos : ∀ x ∈ S ∩ f ⁻¹' Ici 0, 0 < p x := fun x hx =>
    (hp0 x).lt_of_ne fun e => not_lt.2 hx.2 (h x hx.1 e.symm)
  rcases (S ∩ f ⁻¹' Ici 0).eq_empty_or_nonempty with he | hne
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with K hK x hx
    have hx' : f x < 0 := lt_of_not_ge fun hge => by
      have : x ∈ S ∩ f ⁻¹' Ici 0 := ⟨hx, hge⟩
      simp [he] at this
    exact hx'.le.trans (mul_nonneg hK (hp0 x))
  obtain ⟨a, ha, hamin⟩ := hT.exists_isMinOn hne hp.continuousOn
  obtain ⟨b, hb, hbmax⟩ := hS.exists_isMaxOn ⟨a, ha.1⟩ hf.continuousOn
  filter_upwards [eventually_ge_atTop (f b / p a), eventually_ge_atTop (0 : ℝ)] with K hK hK0 x hx
  rcases lt_or_ge (f x) 0 with hneg | hge
  · exact hneg.le.trans (mul_nonneg hK0 (hp0 x))
  · calc f x ≤ f b := hbmax hx
      _ = f b / p a * p a := (div_mul_cancel₀ _ (hpos a ha).ne').symm
      _ ≤ K * p x := mul_le_mul hK (hamin ⟨hx, hge⟩) (hpos a ha).le hK0

/-- A continuous function on a compact set is bounded by every large number. -/
theorem eventually_abs_le {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {f : X → ℝ} (hf : Continuous f) : ∀ᶠ B : ℝ in atTop, ∀ x ∈ S, |f x| ≤ B := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  filter_upwards [eventually_ge_atTop C] with B hB x hx
  exact (hC x hx).trans hB

/-- **Constants fit columns that do not pass and lines that meet only at common columns.** -/
theorem SlabShift.exists_fits {m : ℕ} (col : Fin m → ℝ →ᵃ[ℝ] ℝ) (line : Fin m → ℝ × ℝ →ᵃ[ℝ] ℝ)
    (lt rt : Fin m → Fin m) {base top : ℝ} (hle : base ≤ top)
    (hinj : ∀ t ∈ Icc base top, Injective fun j => col j t)
    (hpair : ∀ e f, (∃ j c, ∀ t ∈ Icc base top, ∀ x : ℝ,
        line e (t, x) - line f (t, x) = c * (x - col j t)) ∨
      ∀ t ∈ Icc base top, ∀ x ∈ Icc (col (lt e) t) (col (rt e) t) ∩
        Icc (col (lt f) t) (col (rt f) t), line e (t, x) ≠ line f (t, x)) :
    ∃ M B M' B' K, (SlabShift.mk col line lt rt base M B M' B' K).Fits top := by
  have hI : IsCompact (Icc base top) := isCompact_Icc
  have hcol : ∀ j, Continuous (col j) := fun j => (col j).continuous_of_finiteDimensional
  have hline : ∀ e, Continuous (line e) := fun e => (line e).continuous_of_finiteDimensional
  -- the columns
  obtain ⟨B, hB, hB0⟩ := ((eventually_all.2 fun j => eventually_abs_le hI (hcol j)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have hcolq : ∀ j k, ∀ᶠ M : ℝ in atTop, ∀ t ∈ Icc base top,
      col k base + bendShift M (col j t - col k t) ≤ col j base := fun j k => by
    rcases eq_or_ne j k with rfl | hjk
    · exact .of_forall fun M t _ => by simp
    have hne : ∀ t ∈ Icc base top, col j t - col k t ≠ 0 := fun t ht e =>
      hjk (hinj t ht (sub_eq_zero.1 e))
    have hd : Continuous fun t => col j t - col k t := (hcol j).sub (hcol k)
    filter_upwards [eventually_mem_Ioo_inv hI
      ((continuousOn_const (c := col j base - col k base)).div hd.continuousOn hne)
      fun t ht => by
        have := mul_pos_of_isPreconnected isPreconnected_Icc hd.continuousOn hne
          (left_mem_Icc.2 hle) ht
        rcases mul_pos_iff.1 this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        exacts [div_pos h₁ h₂, div_pos_of_neg_of_neg h₁ h₂]] with M hM t ht
    have := bendShift_le_mul (r := col j t - col k t) (Ioo_subset_Icc_self (hM t ht))
    simp only [Pi.div_apply, div_mul_cancel₀ _ (hne t ht)] at this
    linarith
  obtain ⟨M, hM, hM2⟩ := ((eventually_all.2 fun j => eventually_all.2 (hcolq j)).and
    (eventually_ge_atTop (2 : ℝ))).exists
  set ξ : ℝ → ℝ → ℝ := fun t x =>
    pinShift M (3 * B) (fun j => col j t) (fun j => col j base) x with hξ
  have hξc : Continuous fun q : ℝ × ℝ => ξ q.1 q.2 := continuous_pinShift
    (continuous_pi fun j => (hcol j).comp continuous_fst) (continuous_pi fun _ => continuous_const)
    continuous_snd
  have hbase : base ∈ Icc base top := left_mem_Icc.2 hle
  have hξcol : ∀ t ∈ Icc base top, ∀ j, ξ t (col j t) = col j base := fun t ht j =>
    pinShift_apply (b := fun j => col j t) (c := fun j => col j base) (f := j) hM2 le_rfl
      (hB j t ht) (abs_le.1 (hB j base hbase)).1 fun k => hM j k t ht
  have hξmono : ∀ t, Monotone (ξ t) := fun t =>
    (strictMono_pinShift (one_le_two.trans hM2) _ _).monotone
  -- the lines
  have hImg : IsCompact (Icc base top ×ˢ Icc (-B) B) := hI.prod isCompact_Icc
  set gap : Fin m → ℝ × ℝ → ℝ := fun e q =>
    max 0 (max (col (lt e) q.1 - q.2) (q.2 - col (rt e) q.1)) with hgap
  have hgapc : ∀ e, Continuous (gap e) := fun e => continuous_const.max
    ((((hcol _).comp continuous_fst).sub continuous_snd).max
      (continuous_snd.sub ((hcol _).comp continuous_fst)))
  set Ω : Fin m → Set (ℝ × ℝ) := fun e =>
    {q | q.1 ∈ Icc base top ∧ q.2 ∈ Icc (col (lt e) q.1) (col (rt e) q.1)} with hΩ
  have hΩcl : ∀ e, IsClosed (Ω e) := fun e => (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le ((hcol _).comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd ((hcol _).comp continuous_fst)))
  have hΩc : ∀ e, IsCompact (Ω e) := fun e => hImg.of_isClosed_subset (hΩcl e) fun q hq =>
    ⟨hq.1, (abs_le.1 (hB _ _ hq.1)).1.trans hq.2.1, hq.2.2.trans (abs_le.1 (hB _ _ hq.1)).2⟩
  have hΩv : ∀ e, Convex ℝ (Ω e) := fun e => by
    have : Ω e = (LinearMap.fst ℝ ℝ ℝ).toAffineMap ⁻¹' Icc base top ∩
        (((LinearMap.snd ℝ ℝ ℝ).toAffineMap -
            (col (lt e)).comp (LinearMap.fst ℝ ℝ ℝ).toAffineMap) ⁻¹' Ici 0 ∩
          ((col (rt e)).comp (LinearMap.fst ℝ ℝ ℝ).toAffineMap -
            (LinearMap.snd ℝ ℝ ℝ).toAffineMap) ⁻¹' Ici 0) := by
      ext q
      simp [hΩ]
    rw [this]
    exact ((convex_Icc _ _).affine_preimage _).inter
      (((convex_Ici _).affine_preimage _).inter ((convex_Ici _).affine_preimage _))
  let d : Fin m → Fin m → ℝ × ℝ → ℝ := fun e f q => line e q - line f q
  let d' : Fin m → Fin m → ℝ × ℝ → ℝ := fun e f q => d e f (base, ξ q.1 q.2)
  have hdc : ∀ e f, Continuous (d e f) := fun e f => (hline e).sub (hline f)
  have hd'c : ∀ e f, Continuous (d' e f) := fun e f =>
    (hdc e f).comp (continuous_const.prodMk hξc)
  have hfoot : ∀ e, ∀ q ∈ Ω e, ((base, ξ q.1 q.2) : ℝ × ℝ) ∈ Ω e := fun e q hq =>
    ⟨hbase, by rw [← hξcol q.1 hq.1 (lt e)]; exact hξmono _ hq.2.1,
      by rw [← hξcol q.1 hq.1 (rt e)]; exact hξmono _ hq.2.2⟩
  have hlineq : ∀ e f, ∀ᶠ M' : ℝ in atTop,
      (∀ q ∈ Ω e, bendShift M' (d e f q) ≤ d' e f q) ∨
        ∀ q ∈ Ω e ∩ Ω f, bendShift M' (d e f q) < d' e f q := fun e f => by
    rcases hpair e f with ⟨j, c, hc⟩ | hne
    · filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (2 : ℝ)] with M' hM' hM'2
      refine Or.inl fun q hq => ?_
      obtain ⟨t, x⟩ := q
      have e₁ : d e f (t, x) = c * (x - col j t) := hc t hq.1 x
      have e₂ : d' e f (t, x) = c * (ξ t x - ξ t (col j t)) := by
        rw [hξcol t hq.1 j]
        exact hc base hbase _
      rcases eq_or_ne x (col j t) with rfl | hx
      · simp [e₁, e₂]
      have hq' : (ξ t x - ξ t (col j t)) / (x - col j t) ∈ Icc M'⁻¹ M' := by
        have hinv : M'⁻¹ ≤ M⁻¹ := inv_anti₀ (by linarith) hM'
        rcases lt_or_gt_of_ne hx with hlt | hgt
        · have := pinShift_sub_le (R := 3 * B) (one_le_two.trans hM2) (fun j => col j t)
            (fun j => col j base) hlt.le
          rw [← neg_div_neg_eq, neg_sub, neg_sub, mem_Icc, le_div_iff₀ (sub_pos.2 hlt),
            div_le_iff₀ (sub_pos.2 hlt)]
          rw [div_eq_inv_mul] at this
          simp only [hξ]
          constructor <;> nlinarith [sub_pos.2 hlt]
        · have := pinShift_sub_le (R := 3 * B) (one_le_two.trans hM2) (fun j => col j t)
            (fun j => col j base) hgt.le
          rw [mem_Icc, le_div_iff₀ (sub_pos.2 hgt), div_le_iff₀ (sub_pos.2 hgt)]
          rw [div_eq_inv_mul] at this
          simp only [hξ]
          constructor <;> nlinarith [sub_pos.2 hgt]
      refine (bendShift_le_mul (r := d e f (t, x)) hq').trans_eq ?_
      rw [e₁, e₂]
      field_simp [sub_ne_zero.2 hx]
    · have hne' : ∀ q ∈ Ω e ∩ Ω f, d e f q ≠ 0 := fun q hq =>
        sub_ne_zero.2 (hne q.1 hq.1.1 q.2 ⟨hq.1.2, hq.2.2⟩)
      filter_upwards [eventually_mem_Ioo_inv ((hΩc e).inter (hΩc f))
        ((hd'c e f).continuousOn.div (hdc e f).continuousOn hne') fun q hq => by
          have := mul_pos_of_isPreconnected ((hΩv e).inter (hΩv f)).isPreconnected
            (hdc e f).continuousOn hne' (x := (base, ξ q.1 q.2))
            ⟨hfoot e q hq.1, hfoot f q hq.2⟩ hq
          rcases mul_pos_iff.1 this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          exacts [div_pos h₁ h₂, div_pos_of_neg_of_neg h₁ h₂]] with M' hM'
      refine Or.inr fun q hq => ?_
      have := bendShift_lt_mul (hne' q hq) (hM' q hq)
      rwa [Pi.div_apply, div_mul_cancel₀ _ (hne' q hq)] at this
  obtain ⟨M', hM', hM'2⟩ := ((eventually_all.2 fun e => eventually_all.2 (hlineq e)).and
    (eventually_ge_atTop (2 : ℝ))).exists
  have hpush : ∀ e f, ∀ᶠ K : ℝ in atTop,
      ∀ q ∈ Ω e, bendShift M' (d e f q) - d' e f q ≤ K * gap f q := fun e f => by
    rcases hM' e f with h | h
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with K hK q hq
      exact (sub_nonpos.2 (h q hq)).trans (mul_nonneg hK (le_max_left _ _))
    · refine eventually_le_mul (hΩc e) ?_ (hgapc f) (fun q => le_max_left _ _) fun q hq h0 => ?_
      · refine Continuous.sub ?_ (hd'c e f)
        unfold bendShift
        fun_prop
      · refine sub_neg.2 (h q ⟨hq, hq.1, ?_⟩)
        have h1 : max (col (lt f) q.1 - q.2) (q.2 - col (rt f) q.1) ≤ 0 := h0 ▸ le_max_right _ _
        exact ⟨by linarith [le_max_left (col (lt f) q.1 - q.2) (q.2 - col (rt f) q.1)],
          by linarith [le_max_right (col (lt f) q.1 - q.2) (q.2 - col (rt f) q.1)]⟩
  obtain ⟨K, hK, hK0⟩ := ((eventually_all.2 fun e => eventually_all.2 (hpush e)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨B', hB', hB'0⟩ := ((eventually_all.2 fun e =>
    (eventually_abs_le hImg (hline e)).and
      (eventually_abs_le hImg ((hline e).comp (continuous_const.prodMk hξc)) (f := fun q =>
        line e (base, ξ q.1 q.2)))).and (eventually_ge_atTop (0 : ℝ))).exists
  refine ⟨M, B, M', B', K, ⟨hle, hM2, hM'2, hK0, hB0, hB'0, hB, fun e t ht x hx => ?_,
    hM, fun e f t ht x hx => ?_⟩⟩
  · exact ⟨(hB' e).1 (t, x) ⟨ht, abs_le.1 hx⟩, (hB' e).2 (t, x) ⟨ht, abs_le.1 hx⟩⟩
  · have := hK e f (t, x) ⟨ht, hx⟩
    simp only [d, d'] at this
    change line f (base, ξ t x) + -K * gap f (t, x) + bendShift M' _ ≤ line e (base, ξ t x)
    linarith

/-- A point is on a segment of a slope when it is over it at the height of the line. -/
theorem mem_segment_iff_re_im {a b z : ℂ} {r : ℝ}
    (hr : b.im - a.im = r * (b.re - a.re)) :
    z ∈ segment ℝ a b ↔ z.re ∈ uIcc a.re b.re ∧ z.im = a.im + r * (z.re - a.re) := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← segment_eq_uIcc]
      exact ⟨p, q, hp, hq, hpq, by simp⟩
    · obtain rfl : p = 1 - q := by linarith
      simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, smul_eq_mul]
      linear_combination q * hr
  · rintro ⟨hre, him⟩
    rw [← segment_eq_uIcc] at hre
    obtain ⟨p, q, hp, hq, hpq, e⟩ := hre
    refine ⟨p, q, hp, hq, hpq, Complex.ext (by simpa using e) ?_⟩
    obtain rfl : p = 1 - q := by linarith
    simp only [smul_eq_mul] at e
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, him, ← e]
    linear_combination q * hr

/-- **A slab in which no two vertices pass is straightened** by a homeomorphism of space that keeps
the heights, moves only a bounded set and nothing below the slab, and carries the polygon at each
height, frozen above the slab up to `top`, onto that at the foot. -/
theorem exists_slabHomeomorph {m : ℕ} {p : ℕ → ℝ →ᵃ[ℝ] ℂ} {s s' top : ℝ} (hs : s ≤ s')
    (hp : ∀ t ∈ Icc s s', Plane.IsSimple m fun j => p j t)
    (hpar : ∀ j, ∃ d : ℂ, ∀ t, ∃ k : ℝ, p (j + 1) t - p j t = k • d)
    (hre : ∀ t ∈ Icc s s', ∀ i < m, ∀ j < m, (p i t).re = (p j t).re → i = j) :
    ∃ h : ℝ × ℂ ≃ₜ ℝ × ℂ, HasPieces ((10 ^ 15 * (m + 2) ^ 4) * (10 ^ 15 * (m + 2) ^ 4)) h ∧
      Bornology.IsBounded {q | h q ≠ q} ∧ (∀ q, (h q).1 = q.1) ∧ (∀ q, q.1 ≤ s → h q = q) ∧
      ∀ t ∈ Icc s top, (fun z => (h (t, z)).2) '' Plane.chain (fun j => p j (min t s')) 0 m =
        Plane.chain (fun j => p j s) 0 m := by
  classical
  have hs0 : s ∈ Icc s s' := left_mem_Icc.2 hs
  have hm : 3 ≤ m := (hp s hs0).three_le
  let nx : Fin m → Fin m := fun e => ⟨(e + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnx : ∀ (e : Fin m), ∀ t ∈ Icc s s', p (nx e) t = p (e + 1) t := fun e t ht =>
    (hp t ht).apply_mod _
  let col : Fin m → ℝ →ᵃ[ℝ] ℝ := fun j => Complex.reCLM.toLinearMap.toAffineMap.comp (p j)
  have hinj : ∀ t ∈ Icc s s', Injective fun j => col j t := fun t ht i j h =>
    Fin.ext (hre t ht i i.2 j j.2 h)
  have hne : ∀ e : Fin m, ∀ t ∈ Icc s s', col e t ≠ col (nx e) t := fun e t ht h => by
    have := congrArg Fin.val (hinj t ht h)
    simp only [nx] at this
    rcases Nat.lt_or_ge ((e : ℕ) + 1) m with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at this
      omega
    · rw [show (e : ℕ) + 1 = m by omega, Nat.mod_self] at this
      omega
  have hslope : ∀ e : Fin m, ∃ r : ℝ, ∀ t ∈ Icc s s',
      (p (nx e) t).im - (p e t).im = r * ((p (nx e) t).re - (p e t).re) := fun e => by
    obtain ⟨d, hd⟩ := hpar e
    refine ⟨d.im / d.re, fun t ht => ?_⟩
    obtain ⟨k, hk⟩ := hd t
    rw [← hnx e t ht] at hk
    have h₁ := congrArg Complex.re hk
    have h₂ := congrArg Complex.im hk
    simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      at h₁ h₂
    have hd0 : d.re ≠ 0 := fun h0 => hne e t ht (by
      show (p e t).re = (p (nx e) t).re
      rw [h0, mul_zero] at h₁
      linarith)
    rw [h₁, h₂]
    field_simp
  choose slope hslope using hslope
  let line : Fin m → ℝ × ℝ →ᵃ[ℝ] ℝ := fun e =>
    (Complex.imCLM.toLinearMap.toAffineMap.comp (p e)).comp (LinearMap.fst ℝ ℝ ℝ).toAffineMap +
      slope e • ((LinearMap.snd ℝ ℝ ℝ).toAffineMap - (col e).comp (LinearMap.fst ℝ ℝ ℝ).toAffineMap)
  have hline : ∀ e t x, line e (t, x) = (p e t).im + slope e * (x - (p e t).re) := fun e t x => rfl
  have hnxline : ∀ e, ∀ t ∈ Icc s s', line e (t, col (nx e) t) = (p (nx e) t).im := fun e t ht => by
    rw [hline]
    show (p e t).im + slope e * ((p (nx e) t).re - (p e t).re) = _
    linarith [hslope e t ht]
  let lt : Fin m → Fin m := fun e => if col e s < col (nx e) s then e else nx e
  let rt : Fin m → Fin m := fun e => if col e s < col (nx e) s then nx e else e
  have hspan : ∀ (e : Fin m), ∀ t ∈ Icc s s',
      uIcc (p e t).re (p (nx e) t).re = Icc (col (lt e) t) (col (rt e) t) := fun e t ht => by
    have hsign := mul_pos_of_isPreconnected isPreconnected_Icc
      (((col (nx e)).continuous_of_finiteDimensional.sub
        (col e).continuous_of_finiteDimensional).continuousOn)
      (fun t ht => sub_ne_zero.2 (hne e t ht).symm) hs0 ht
    show uIcc (col e t) (col (nx e) t) = _
    by_cases hlt : col e s < col (nx e) s <;> simp only [lt, rt, hlt, if_true, if_false]
    · simp only [Pi.sub_apply] at hsign
      exact uIcc_of_le (by nlinarith)
    · simp only [Pi.sub_apply] at hsign
      exact uIcc_of_ge (by nlinarith [(not_lt.1 hlt).lt_of_ne (hne e s hs0).symm])
  have hmem : ∀ t ∈ Icc s s', ∀ z : ℂ, z ∈ Plane.chain (fun j => p j t) 0 m ↔
      ∃ e : Fin m, z.re ∈ Icc (col (lt e) t) (col (rt e) t) ∧ z.im = line e (t, z.re) := by
    intro t ht z
    have key : ∀ e : Fin m, z ∈ segment ℝ (p e t) (p (e + 1) t) ↔
        z.re ∈ Icc (col (lt e) t) (col (rt e) t) ∧ z.im = line e (t, z.re) := fun e => by
      rw [← hnx e t ht, mem_segment_iff_re_im (hslope e t ht), hspan e t ht, hline]
    rw [Plane.mem_chain]
    exact ⟨fun ⟨l, _, hl, hz⟩ => ⟨⟨l, hl⟩, (key ⟨l, hl⟩).1 hz⟩,
      fun ⟨e, he⟩ => ⟨e, Nat.zero_le _, e.2, (key e).2 he⟩⟩
  obtain ⟨M, B, M', B', K, hD⟩ := SlabShift.exists_fits col line lt rt hs hinj fun e f => by
    rcases eq_or_ne e f with rfl | hef
    · exact Or.inl ⟨e, 0, fun t _ x => by ring⟩
    by_cases h₁ : nx e = f
    · refine Or.inl ⟨f, slope e - slope f, fun t ht x => ?_⟩
      subst h₁
      have := hnxline e t ht
      rw [hline] at this
      simp only [hline]
      show _ = (slope e - slope (nx e)) * (x - (p (nx e) t).re)
      change _ + slope e * ((p (nx e) t).re - _) = _ at this
      linear_combination this
    by_cases h₂ : nx f = e
    · refine Or.inl ⟨e, slope e - slope f, fun t ht x => ?_⟩
      subst h₂
      have := hnxline f t ht
      rw [hline] at this
      simp only [hline]
      show _ = (slope (nx f) - slope f) * (x - (p (nx f) t).re)
      change _ + slope f * ((p (nx f) t).re - _) = _ at this
      linear_combination -this
    refine Or.inr fun t ht x hx heq => ?_
    have hseg : ∀ g : Fin m, x ∈ Icc (col (lt g) t) (col (rt g) t) →
        (⟨x, line g (t, x)⟩ : ℂ) ∈ segment ℝ (p g t) (p (g + 1) t) := fun g hg => by
      rw [← hnx g t ht, mem_segment_iff_re_im (hslope g t ht), hspan g t ht]
      exact ⟨hg, hline g t x⟩
    have hmod : ∀ g : Fin m, (g : ℕ) % m = g := fun g => Nat.mod_eq_of_lt g.2
    rcases (hp t ht).eq_vertex_of_mem (a := (e : ℕ)) (b := (f : ℕ))
      (by rw [hmod, hmod]; exact Fin.val_ne_of_ne hef)
      (hseg e hx.1) (by rw [heq]; exact hseg f hx.2) with ⟨-, h⟩ | ⟨-, h⟩
    · exact h₁ (Fin.ext (h.trans (hmod f)))
    · exact h₂ (Fin.ext (h.trans (hmod e)))
  set D : SlabShift m := ⟨col, line, lt, rt, s, M, B, M', B', K⟩
  -- a level goes onto the foot
  have himage : ∀ t ∈ Icc s s', D.levelShift t '' Plane.chain (fun j => p j t) 0 m =
      Plane.chain (fun j => p j s) 0 m := fun t ht => by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨e, hx, hy⟩ := (hmem t ht z).1 hz
      rw [show z = ⟨z.re, line e (t, z.re)⟩ from Complex.ext rfl hy, hD.levelShift_line ht e hx]
      exact (hmem s hs0 _).2 ⟨e, ⟨(hD.colShift_col ht (lt e)).symm.le.trans
        ((hD.strictMono_colShift t).monotone hx.1), ((hD.strictMono_colShift t).monotone hx.2).trans
        (hD.colShift_col ht (rt e)).le⟩, rfl⟩
    · intro hw
      obtain ⟨e, hx, hy⟩ := (hmem s hs0 w).1 hw
      have hle : col (lt e) t ≤ col (rt e) t := by
        rw [← (hD.strictMono_colShift t).le_iff_le, hD.colShift_col ht, hD.colShift_col ht]
        exact hx.1.trans hx.2
      obtain ⟨x, hx', e'⟩ := intermediate_value_Icc hle
        (continuous_pinShift continuous_const continuous_const continuous_id).continuousOn
        (show w.re ∈ Icc (D.colShift t (col (lt e) t)) (D.colShift t (col (rt e) t)) by
          rwa [hD.colShift_col ht, hD.colShift_col ht])
      refine ⟨⟨x, line e (t, x)⟩, (hmem t ht _).2 ⟨e, hx', rfl⟩, ?_⟩
      rw [hD.levelShift_line ht e hx']
      exact Complex.ext e' (by rw [hy, ← e']; rfl)
  -- the time, frozen above and falling back to the foot
  set τ : ℝ → ℝ := fun t => max s (min t (min s' (s' + top - t))) with hτ
  have hτI : ∀ t, τ t ∈ Icc s s' := fun t =>
    ⟨le_max_left _ _, max_le hs ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hτp : HasPiecesOn 4 (fun q : ℝ × ℂ => τ q.1) univ :=
    ((hasPiecesOn_max (hasPiecesOn_const s) (hasPiecesOn_min
      (hasPiecesOn_affine (LinearMap.fst ℝ ℝ ℂ).toAffineMap univ) (hasPiecesOn_min
        (hasPiecesOn_const s') (hasPiecesOn_affine (AffineMap.const ℝ (ℝ × ℂ) (s' + top) -
          (LinearMap.fst ℝ ℝ ℂ).toAffineMap) univ)))).mono (by norm_num)).congr
      fun q _ => by simp [hτ]
  obtain ⟨Φ, hΦ, hΦv⟩ := hD.exists_homeomorph (σ := τ) (by rw [hτ]; fun_prop) hτI hτp
  obtain ⟨Φs, hΦs, hΦsv⟩ := hD.exists_homeomorph (σ := fun _ => s) continuous_const
    (fun _ => hs0) ((hasPiecesOn_const s).mono (by norm_num))
  have hkeep : ∀ q, (Φs.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← Φs.apply_symm_apply q, hΦsv]
  have hfix : ∀ q, τ q.1 = s → Φ.trans Φs.symm q = q := fun q hq => by
    rw [Homeomorph.trans_apply, Φs.symm_apply_eq, hΦv, hΦsv, hq]
  refine ⟨Φ.trans Φs.symm, hΦs.symm.comp hΦ, ?_, fun q => ?_, fun q hq => hfix q ?_,
    fun t ht => ?_⟩
  · refine isBounded_iff_forall_norm_le.2
      ⟨|s| + |s'| + |top| + 2 * (6 * B' + 6 * B), fun q hq => ?_⟩
    have hnn : 0 ≤ 6 * B' + 6 * B := by
      have := hD.colBound_nonneg; have := hD.lineBound_nonneg
      simp only [D] at *
      linarith
    by_contra hbig
    refine hq ?_
    rcases eq_or_ne (τ q.1) s with hτs | hτs
    · exact hfix q hτs
    have ht : |q.1| ≤ |s| + |s'| + |top| := by
      have h' : s < q.1 ∧ s < s' ∧ s + q.1 < s' + top := by
        simpa [hτ, max_eq_left_iff] using hτs
      rw [abs_le]
      constructor <;> linarith [neg_abs_le s, abs_nonneg s', abs_nonneg top, le_abs_self s',
        le_abs_self top, neg_abs_le top, h'.2.2, h'.1]
    have hz : 6 * B' + 6 * B ≤ |q.2.re| ∨ 6 * B' + 6 * B ≤ |q.2.im| := by
      by_contra hno
      push Not at hno
      refine hbig ?_
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact max_le (by linarith) ((Complex.norm_le_abs_re_add_abs_im _).trans
        (by linarith [abs_nonneg q.1]))
    rw [Homeomorph.trans_apply, Φs.symm_apply_eq, hΦv, hΦsv, hD.levelShift_eq_self (hτI q.1) hz,
      hD.levelShift_eq_self hs0 hz]
  · rw [Homeomorph.trans_apply, hkeep, hΦv]
  · exact max_eq_left ((min_le_left _ _).trans hq)
  · have hτt : τ t = min t s' := by
      simp only [hτ]
      rw [min_eq_left (show s' ≤ s' + top - t by linarith [ht.2]),
        max_eq_right (le_min ht.1 hs)]
    have hmt : min t s' ∈ Icc s s' := ⟨le_min ht.1 hs, min_le_right _ _⟩
    have hval : ∀ z, D.levelShift s (Φs.symm (t, z)).2 = z := fun z => by
      conv_rhs => rw [show z = (Φs (Φs.symm (t, z))).2 by rw [Φs.apply_symm_apply]]
      rw [hΦsv]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨z', hz', e⟩ := (himage s hs0).ge (hτt ▸ (himage _ hmt).le ⟨z, hz, rfl⟩ :
        D.levelShift (τ t) z ∈ _)
      have : z' = (Φs.symm (Φ (t, z))).2 := (hD.bijective_levelShift hs0).1 (by
        rw [e, hΦv, hval])
      show (Φs.symm (Φ (t, z))).2 ∈ _
      exact this ▸ hz'
    · intro hw
      obtain ⟨z, hz, e⟩ := (himage _ hmt).ge ((himage s hs0).le ⟨w, hw, rfl⟩)
      refine ⟨z, hz, (hD.bijective_levelShift hs0).1 ?_⟩
      show D.levelShift s (Φs.symm (Φ (t, z))).2 = _
      rw [hΦv, hval, hτt, e]

end LowDimensionalTopology.Tower
