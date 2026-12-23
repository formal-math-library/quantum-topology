import Canon.Lemmas.Lasagna.Twist.Shells.Angles

/-!
# Angles on a double cover of an annulus

A function `G` with one zero on an annulus has a double cover, the surface `z ^ 2 = G`, which is
branched at the zero.  It has angles relative to its part over a boundary circle on which `G` is
constant: cut open at the zero, the annulus is a square, the two square roots of `G` on it are the
sheets of the cover, and angles on the sheets agree where these are glued.

## Main results

* `Lasagna.exists_sq_eq_of_starConvex`: square roots of functions;
* `Lasagna.hasAngles_doubleCover`: angles on the double cover.
-/

open Set Function
open scoped Topology

noncomputable section

namespace Lasagna

/-- A continuous function has a continuous square root if the points where it is not zero form a
star-shaped set. -/
theorem exists_sq_eq_of_starConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} (hg : Continuous g) {c : E} (h : StarConvex ℝ c {q | g q ≠ 0}) :
    ∃ s : E → ℂ, Continuous s ∧ ∀ q, s q ^ 2 = g q := by
  classical
  rcases ({q | g q ≠ 0} : Set E).eq_empty_or_nonempty with h0 | hne
  · exact ⟨0, continuous_zero, fun q => by
      simpa using (not_not.1 fun hq => h0.subset (show q ∈ {q | g q ≠ 0} from hq)).symm⟩
  have hU : IsOpen {q | g q ≠ 0} := isOpen_ne_fun hg continuous_const
  have := h.contractibleSpace hne
  have := hU.locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨fun q : {q | g q ≠ 0} => g q, hg.comp continuous_subtype_val⟩ (a₀ := ⟨c, h.mem hne⟩)
    (e₀ := Complex.log (g c)) (Complex.exp_log (h.mem hne)) fun q => q.2
  let s : E → ℂ := fun q => if hq : g q ≠ 0 then Complex.exp (F ⟨q, hq⟩ / 2) else 0
  have hs : ∀ q, s q ^ 2 = g q := fun q => by
    by_cases hq : g q ≠ 0
    · simp only [s, dif_pos hq, ← Complex.exp_nat_mul]
      simpa [mul_div_cancel₀] using congrFun hF ⟨q, hq⟩
    · simp [s, not_not.1 hq]
  refine ⟨s, continuous_iff_continuousAt.2 fun q => ?_, hs⟩
  by_cases hq : g q ≠ 0
  · refine ContinuousOn.continuousAt (s := {q | g q ≠ 0}) ?_ (hU.mem_nhds hq)
    refine continuousOn_iff_continuous_domRestrict.2 (((Complex.continuous_exp.comp
      (F.continuous.div_const 2))).congr fun q => ?_)
    exact (dif_pos (t := fun hq => Complex.exp (F ⟨q, hq⟩ / 2)) q.2).symm
  · have hn : ∀ q, ‖s q‖ = Real.sqrt ‖g q‖ := fun q => by
      rw [← hs q, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    have h0 : s q = 0 := by simpa [not_not.1 hq] using hs q
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    refine (funext hn : (fun q => ‖s q‖) = _) ▸ ?_
    simpa [not_not.1 hq, comp_def] using (Real.continuous_sqrt.comp hg.norm).tendsto q

/-- A continuous function on a compact space that is constant on the fibres of a continuous map
comes from a function that is continuous on the image. -/
theorem exists_continuousOn_range {K X Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [Nonempty Y] {P : K → X}
    (hP : Continuous P) {a : K → Y} (ha : Continuous a) (h : FactorsThrough a P) :
    ∃ θ : X → Y, ContinuousOn θ (range P) ∧ ∀ q, θ (P q) = a q := by
  refine ⟨extend P a fun _ => Classical.arbitrary Y, ?_, h.extend_apply _⟩
  have hP' : Continuous (rangeFactorization P) := hP.subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict,
    (hP'.isClosedMap.isQuotientMap hP' rangeFactorization_surjective).continuous_iff]
  exact ha.congr fun q => (h.extend_apply (fun _ => Classical.arbitrary Y) q).symm

/-- Two angles of one number differ by a multiple of `2π`. -/
theorem cos_sub_eq_one {z : ℂ} (hz : z ≠ 0) {a b : ℝ}
    (ha : z.re = ‖z‖ * Real.cos a ∧ z.im = ‖z‖ * Real.sin a)
    (hb : z.re = ‖z‖ * Real.cos b ∧ z.im = ‖z‖ * Real.sin b) : Real.cos (a - b) = 1 := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [Real.cos_sub, mul_left_cancel₀ hn (ha.1.symm.trans hb.1),
    mul_left_cancel₀ hn (ha.2.symm.trans hb.2)]
  linarith [Real.cos_sq_add_sin_sq b]

/-- A function without zeros on the plane has a continuous angle with any given value among the
angles at one point. -/
theorem exists_angle_plane_eq {f : ℝ × ℝ → ℂ} (hf : Continuous f) (h0 : ∀ q, f q ≠ 0)
    (q₀ : ℝ × ℝ) : ∃ θ : ℝ × ℝ → ℝ, Continuous θ ∧ θ q₀ = (f q₀).arg ∧ ∀ q,
      (f q).re = ‖f q‖ * Real.cos (θ q) ∧ (f q).im = ‖f q‖ * Real.sin (θ q) := by
  obtain ⟨θ, hθ, h⟩ := exists_angle_plane hf h0
  have hd := cos_sub_eq_one (h0 q₀) (h q₀)
    ⟨(Complex.norm_mul_cos_arg _).symm, (Complex.norm_mul_sin_arg _).symm⟩
  have hd' : Real.sin (θ q₀ - (f q₀).arg) = 0 := by
    nlinarith [Real.cos_sq_add_sin_sq (θ q₀ - (f q₀).arg)]
  refine ⟨fun q => θ q - (θ q₀ - (f q₀).arg), hθ.sub continuous_const, by ring, fun q => ?_⟩
  simpa [Real.cos_sub (θ q), Real.sin_sub (θ q), hd, hd'] using h q

/-- Continuous angles that agree at one point of an interval agree on it. -/
theorem eq_of_cos_sub_eq_one {u v : ℝ} {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hc : ∀ t ∈ Icc u v, Real.cos (g t - h t) = 1) {r t : ℝ} (hr : r ∈ Icc u v) (e : g r = h r)
    (ht : t ∈ Icc u v) : g t = h t := by
  have huv : u ≤ v := hr.1.trans hr.2
  have hp : Continuous fun x => (projIcc u v huv x : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have := eq_of_cos_eq_one ((hg.comp hp).sub (hh.comp hp)) (fun x => hc _ (Subtype.coe_prop _)) t r
  simpa [projIcc_of_mem huv ht, projIcc_of_mem huv hr, e, sub_eq_zero] using this

/-- The nearest point of the square `[0, 1] × [θ₀, θ₀ + 2π]`. -/
def toSquare (θ₀ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (max 0 (min 1 q.1), max θ₀ (min (θ₀ + 2 * Real.pi) q.2))

variable {X : Type*} [TopologicalSpace X] [T2Space X] {p : ℝ × ℝ × ℂ → X} {G : ℝ × ℝ → ℂ}
  {t₀ θ₀ : ℝ}

theorem continuous_toSquare : Continuous (toSquare θ₀) := by
  unfold toSquare
  fun_prop

theorem toSquare_of_mem {t θ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc θ₀ (θ₀ + 2 * Real.pi)) :
    toSquare θ₀ (t, θ) = (t, θ) := by
  simp [toSquare, ht.1, ht.2, hθ.1, hθ.2]

theorem toSquare_mem (q : ℝ × ℝ) : (toSquare θ₀ q).1 ∈ Icc (0 : ℝ) 1 ∧
    (toSquare θ₀ q).2 ∈ Icc θ₀ (θ₀ + 2 * Real.pi) :=
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, le_max_left _ _,
    max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩

/-- **A square root over a square.** A function on the annulus with one zero has a continuous
square root on the square that is cut open at the zero. -/
theorem exists_root (hG : Continuous G) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ,
      G (t, θ) = 0 ↔ t = t₀ ∧ ∃ k : ℤ, θ = θ₀ + k * (2 * Real.pi)) :
    ∃ s : ℝ × ℝ → ℂ, Continuous s ∧ ∀ q, s q ^ 2 = G (toSquare θ₀ q) := by
  have hpi := Real.pi_pos
  have hz : ∀ q : ℝ × ℝ, G (toSquare θ₀ q) = 0 ↔
      q.1 = t₀ ∧ (q.2 ≤ θ₀ ∨ θ₀ + 2 * Real.pi ≤ q.2) := by
    refine fun q => (hzero _ (toSquare_mem (θ₀ := θ₀) q).1 _).trans
      (and_congr ⟨fun h => ?_, ?_⟩ ⟨?_, ?_⟩)
    · rcases max_cases 0 (min 1 q.1) with h' | h' <;> rcases min_cases 1 q.1 with h'' | h'' <;>
        simp only [toSquare] at h <;> linarith [ht₀.1, ht₀.2]
    · rintro rfl
      simp [toSquare, ht₀.1.le, ht₀.2.le]
    · rintro ⟨k, hk⟩
      by_contra! h
      rw [min_eq_right h.2.le, max_eq_right h.1.le] at hk
      have h₁ : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by nlinarith)
      have h₂ : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith)
      omega
    · rintro (h | h)
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h, hpi.le]⟩
  refine exists_sq_eq_of_starConvex (hG.comp continuous_toSquare) (c := (t₀, θ₀ + Real.pi))
    fun y hy a b ha hb hab h => ?_
  obtain ⟨h₁, h₂⟩ := (hz _).1 h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  obtain rfl : a = 1 - b := by linarith
  rcases hb.eq_or_lt with rfl | hb
  · rcases h₂ with h₂ | h₂ <;> linarith
  refine hy ((hz y).2 ⟨mul_left_cancel₀ hb.ne' (by linarith), h₂.imp ?_ ?_⟩) <;> intro h <;>
    nlinarith

section Root

variable (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ,
    G (t, θ) = 0 ↔ t = t₀ ∧ ∃ k : ℤ, θ = θ₀ + k * (2 * Real.pi))
  {s : ℝ × ℝ → ℂ} (hsG : ∀ q, s q ^ 2 = G (toSquare θ₀ q))

include hzero hsG in
/-- The root has one zero on the left side of the square. -/
theorem root_eq_zero_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : s (t, θ₀) = 0 ↔ t = t₀ := by
  rw [← sq_eq_zero_iff, hsG, toSquare_of_mem ht ⟨le_rfl, by linarith [Real.pi_pos]⟩, hzero t ht,
    and_iff_left ⟨0, by simp⟩]

include hzero hsG in
/-- **The root on the two sides of the square** is the same below the zero, and the same up to one
sign above it. -/
theorem root_sides (hGper : ∀ t θ, G (t, θ + 2 * Real.pi) = G (t, θ))
    (hG0 : ∀ θ, G (0, θ) = G (0, 0)) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hs : Continuous s) :
    (∀ t ∈ Icc 0 t₀, s (t, θ₀ + 2 * Real.pi) = s (t, θ₀)) ∧
      ∃ c : ℤˣ, ∀ t ∈ Icc t₀ 1, s (t, θ₀ + 2 * Real.pi) = (c : ℤ) * s (t, θ₀) := by
  have hpi := Real.pi_pos
  have hs0 := fun t (ht : t ∈ Icc (0 : ℝ) 1) => root_eq_zero_iff hzero hsG ht
  have hm : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le, ht₀.2.le⟩
  have hsq : ∀ t ∈ Icc (0 : ℝ) 1, s (t, θ₀ + 2 * Real.pi) ^ 2 = s (t, θ₀) ^ 2 := fun t ht => by
    rw [hsG, hsG, toSquare_of_mem ht ⟨le_rfl, by linarith⟩,
      toSquare_of_mem ht ⟨by linarith, le_rfl⟩, hGper]
  have hcl : ∀ θ, Continuous fun t => s (t, θ) := fun θ => by fun_prop
  have hbot : s (0, θ₀ + 2 * Real.pi) = s (0, θ₀) :=
    isPreconnected_univ.eq_of_sq_eq (f := fun θ => s (0, θ)) (g := fun _ => s (0, θ₀))
      (by fun_prop) continuousOn_const
      (fun θ _ => by simpa [hsG, toSquare] using (hG0 _).trans (hG0 _).symm)
      (fun _ => (hs0 0 ⟨le_rfl, zero_le_one⟩).not.2 ht₀.1.ne) (mem_univ θ₀) rfl (mem_univ _)
  have hmid₀ : s (t₀, θ₀) = 0 := (hs0 t₀ hm).2 rfl
  have hmid : s (t₀, θ₀ + 2 * Real.pi) = 0 := by simpa [hmid₀] using hsq t₀ hm
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases ht.2.eq_or_lt with rfl | h
    · rw [hmid, hmid₀]
    · exact isPreconnected_Ico.eq_of_sq_eq (f := fun t => s (t, θ₀ + 2 * Real.pi))
        (g := fun t => s (t, θ₀)) (hcl _).continuousOn (hcl _).continuousOn
        (fun t ht => hsq t ⟨ht.1, ht.2.le.trans hm.2⟩)
        (fun ht => (hs0 _ ⟨ht.1, ht.2.le.trans hm.2⟩).not.2 ht.2.ne) ⟨le_rfl, ht₀.1⟩ hbot ⟨ht.1, h⟩
  · rcases isPreconnected_Ioc.eq_or_eq_neg_of_sq_eq (f := fun t => s (t, θ₀ + 2 * Real.pi))
      (g := fun t => s (t, θ₀)) (hcl _).continuousOn (hcl _).continuousOn
      (fun t ht => hsq t ⟨hm.1.trans ht.1.le, ht.2⟩)
      (fun ht => (hs0 _ ⟨hm.1.trans ht.1.le, ht.2⟩).not.2 ht.1.ne') with h | h
    on_goal 1 => refine ⟨1, fun t ht => ?_⟩
    on_goal 2 => refine ⟨-1, fun t ht => ?_⟩
    all_goals
      rcases ht.1.eq_or_lt with rfl | h'
      · simp [hmid, hmid₀]
      · simpa using h ⟨h', ht.2⟩

end Root

/-- **Angles on a double cover.**  Let `p` be an embedding of the product of an annulus with the
plane, and `G` a function on the annulus with one zero, constant on the first boundary circle.  The
surface of its square roots has angles relative to its part over that circle. -/
theorem hasAngles_doubleCover (hp : Continuous p)
    (hper : ∀ t θ z, p (t, θ + 2 * Real.pi, z) = p (t, θ, z))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ θ θ' z z', p (t, θ, z) = p (t', θ', z') →
      t = t' ∧ z = z' ∧ ∃ k : ℤ, θ = θ' + k * (2 * Real.pi))
    (hG : Continuous G) (hGper : ∀ t θ, G (t, θ + 2 * Real.pi) = G (t, θ))
    (hG0 : ∀ θ, G (0, θ) = G (0, 0)) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ,
      G (t, θ) = 0 ↔ t = t₀ ∧ ∃ k : ℤ, θ = θ₀ + k * (2 * Real.pi)) :
    HasAngles {x | ∃ t ∈ Icc (0 : ℝ) 1, ∃ θ z, z ^ 2 = G (t, θ) ∧ x = p (t, θ, z)}
      {x | ∃ θ z, z ^ 2 = G (0, θ) ∧ x = p (0, θ, z)} := by
  have hpi := Real.pi_pos
  obtain ⟨s, hs, hsG⟩ := exists_root hG ht₀ hzero
  have hl : θ₀ ∈ Icc θ₀ (θ₀ + 2 * Real.pi) := ⟨le_rfl, by linarith⟩
  have hr : θ₀ + 2 * Real.pi ∈ Icc θ₀ (θ₀ + 2 * Real.pi) := ⟨by linarith, le_rfl⟩
  -- the two sheets
  let P : ℤˣ → ℝ × ℝ → X := fun e q => p ((toSquare θ₀ q).1, (toSquare θ₀ q).2, (e : ℤ) * s q)
  have hP : ∀ e, Continuous (P e) := fun e => hp.comp ((continuous_fst.comp
    continuous_toSquare).prodMk ((continuous_snd.comp continuous_toSquare).prodMk
      (continuous_const.mul hs)))
  have he : ∀ (e : ℤˣ) q, ((e : ℤ) * s q : ℂ) ^ 2 = G (toSquare θ₀ q) := fun e q => by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp [hsG]
  have hPC : ∀ e q, P e q ∈ {x | ∃ t ∈ Icc (0 : ℝ) 1, ∃ θ z, z ^ 2 = G (t, θ) ∧ x = p (t, θ, z)} :=
    fun e q => ⟨_, (toSquare_mem q).1, _, _, he e q, rfl⟩
  have hPB : ∀ e θ, P e (0, θ) ∈ {x | ∃ θ z, z ^ 2 = G (0, θ) ∧ x = p (0, θ, z)} :=
    fun e θ => ⟨(toSquare θ₀ (0, θ)).2, (e : ℤ) * s (0, θ), by simpa [toSquare] using he e (0, θ),
      by simp [P, toSquare]⟩
  have hex : ∀ x ∈ {x | ∃ t ∈ Icc (0 : ℝ) 1, ∃ θ z, z ^ 2 = G (t, θ) ∧ x = p (t, θ, z)},
      ∃ e, ∃ t ∈ Icc (0 : ℝ) 1, ∃ θ ∈ Icc θ₀ (θ₀ + 2 * Real.pi), P e (t, θ) = x := by
    rintro x ⟨t, ht, θ, z, hz, rfl⟩
    obtain ⟨θ', hθ', h⟩ := (show Periodic (fun θ => (G (t, θ), fun z => p (t, θ, z)))
      (2 * Real.pi) from fun θ => Prod.ext (hGper t θ) (funext (hper t θ))).exists_mem_Ico
        (by linarith) θ θ₀
    obtain ⟨hG', hp'⟩ := Prod.ext_iff.1 h
    have hq := toSquare_of_mem ht (Ico_subset_Icc_self hθ')
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hz.trans hG').trans
      ((congrArg G hq).symm.trans (hsG (t, θ')).symm)) with rfl | rfl
    · exact ⟨1, t, ht, θ', Ico_subset_Icc_self hθ', by
        simpa [P, hq] using (congrFun hp' _).symm⟩
    · exact ⟨-1, t, ht, θ', Ico_subset_Icc_self hθ', by
        simpa [P, hq] using (congrFun hp' _).symm⟩
  refine ⟨fun x hx => ?_, fun f hf h0 h1 => ?_⟩
  · obtain ⟨e, t, -, θ, -, rfl⟩ := hex x hx
    exact ⟨range (P e), range_subset_iff.2 (hPC e), isPreconnected_range (hP e), mem_range_self _,
      P e (0, 0), mem_range_self _, hPB e 0⟩
  -- their angles
  choose A hA hA₀ hfA using fun e => exists_angle_plane_eq (hf.comp_continuous (hP e) (hPC e))
    (fun q => h0 _ (hPC e q)) (t₀, θ₀)
  have hcos : ∀ e q e' q', P e q = P e' q' → Real.cos (A e q - A e' q') = 1 := fun e q e' q' h =>
    cos_sub_eq_one (h0 _ (hPC e q)) (hfA e q) (by rw [h]; exact hfA e' q')
  -- the roots and the angles on the two sides of the square
  have hs0 := fun t (ht : t ∈ Icc (0 : ℝ) 1) => root_eq_zero_iff hzero hsG ht
  obtain ⟨hlow, c, hc⟩ := root_sides hzero hsG hGper hG0 ht₀ hs
  have hglue : ∀ t ∈ Icc (0 : ℝ) 1, ∀ e e' : ℤˣ, ((e' : ℤ) * s (t, θ₀ + 2 * Real.pi) : ℂ) =
      (e : ℤ) * s (t, θ₀) → P e' (t, θ₀ + 2 * Real.pi) = P e (t, θ₀) := fun t ht e e' h => by
    simp only [P, toSquare_of_mem ht hr, toSquare_of_mem ht hl, h, hper]
  have hA₀' : ∀ e e', A e (t₀, θ₀) = A e' (t₀, θ₀) := fun e e' => by
    simp [hA₀, P, (hs0 t₀ ⟨ht₀.1.le, ht₀.2.le⟩).2 rfl]
  have hAc : ∀ e θ, Continuous fun t => A e (t, θ) := fun e θ => (hA e).comp (by fun_prop)
  have hAlow : ∀ e, ∀ t ∈ Icc 0 t₀, A e (t, θ₀ + 2 * Real.pi) = A e (t, θ₀) := fun e t ht =>
    eq_of_cos_sub_eq_one (hAc e _) (hAc e _)
      (fun t ht => hcos _ _ _ _ (hglue t ⟨ht.1, ht.2.trans ht₀.2.le⟩ e e (by rw [hlow t ht])))
      ⟨le_rfl, ht₀.1.le⟩ (eq_of_cos_eq_one (φ := fun θ => A e (0, θ)) ((hA e).comp (by fun_prop))
        (fun θ => cos_eq_one_of_eq_one (h1 _ (hPB e θ)) (hfA e (0, θ)).1) _ _) ht
  have hAup : ∀ e, ∀ t ∈ Icc t₀ 1, A e (t, θ₀ + 2 * Real.pi) = A (e * c) (t, θ₀) := fun e t ht =>
    eq_of_cos_sub_eq_one (hAc e _) (hAc _ _)
      (fun t ht => hcos _ _ _ _ (hglue t ⟨ht₀.1.le.trans ht.1, ht.2⟩ _ e (by
        rw [hc t ht]; push_cast; ring)))
      ⟨le_rfl, ht₀.2.le⟩ ((hAlow e t₀ ⟨ht₀.1.le, le_rfl⟩).trans (hA₀' _ _)) ht
  have hAeq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ e e' : ℤˣ, ((e' : ℤ) * s (t, θ₀) : ℂ) = (e : ℤ) * s (t, θ₀) →
      A e' (t, θ₀) = A e (t, θ₀) := fun t ht e e' h => by
    rcases mul_eq_mul_right_iff.1 h with h | h
    · rw [Units.ext (Int.cast_injective h)]
    · rw [(hs0 t ht).1 h, hA₀' e']
  have hseam : ∀ t ∈ Icc (0 : ℝ) 1, ∀ e e' : ℤˣ, ((e' : ℤ) * s (t, θ₀ + 2 * Real.pi) : ℂ) =
      (e : ℤ) * s (t, θ₀) → A e' (t, θ₀ + 2 * Real.pi) = A e (t, θ₀) := fun t ht e e' h => by
    rcases le_total t t₀ with h' | h'
    · exact (hAlow e' t ⟨ht.1, h'⟩).trans (hAeq t ht e e' (by rw [← h, hlow t ⟨ht.1, h'⟩]))
    · refine (hAup e' t ⟨h', ht.2⟩).trans (hAeq t ht e _ ?_)
      rw [← h, hc t ⟨h', ht.2⟩]
      push_cast
      ring
  obtain ⟨φ, hφ, hφA⟩ := exists_continuousOn_range
    (P := fun k : ℤˣ × Icc (0 : ℝ) 1 × Icc θ₀ (θ₀ + 2 * Real.pi) => P k.1 (k.2.1, k.2.2))
    (a := fun k => A k.1 (k.2.1, k.2.2))
    (continuous_prod_of_discrete_left.2 fun e => (hP e).comp (by fun_prop))
    (continuous_prod_of_discrete_left.2 fun e => (hA e).comp (by fun_prop)) (by
      rintro ⟨e, ⟨t, ht⟩, θ, hθ⟩ ⟨e', ⟨t', ht'⟩, θ', hθ'⟩ h
      simp only [P, toSquare_of_mem ht hθ, toSquare_of_mem ht' hθ'] at h
      obtain ⟨rfl, hz, k, hk⟩ := hinj t ht t' ht' _ _ _ _ h
      have hk₁ : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by nlinarith [hθ.2, hθ'.1])
      have hk₂ : -2 < k := by exact_mod_cast (show (-2 : ℝ) < k by nlinarith [hθ.1, hθ'.2])
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = -1 := by omega
      · obtain rfl : θ = θ' := by simpa using hk
        rcases mul_eq_mul_right_iff.1 hz with h' | h'
        · rw [Units.ext (Int.cast_injective h')]
        · obtain ⟨h₁, i, h₂⟩ := (hzero t ht θ).1 (by
            rw [← toSquare_of_mem ht hθ, ← hsG, h', sq, zero_mul])
          have hi₁ : i < 2 := by exact_mod_cast (show (i : ℝ) < 2 by nlinarith [hθ.2])
          have hi₂ : -1 < i := by exact_mod_cast (show (-1 : ℝ) < i by nlinarith [hθ.1])
          have hm : t₀ ∈ Icc 0 t₀ := ⟨ht₀.1.le, le_rfl⟩
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · simpa [h₁, h₂] using hA₀' e e'
          · simpa [h₁, h₂, hAlow _ t₀ hm] using hA₀' e e'
      · have h₁ : θ' = θ₀ := by push_cast at hk; linarith [hθ.2, hθ'.1]
        have h₂ : θ = θ₀ + 2 * Real.pi := by rw [hk, h₁]; simp
        simp only [h₁, h₂] at hz ⊢
        exact hseam t ht e' e hz
      · have h₁ : θ = θ₀ := by push_cast at hk; linarith [hθ.1, hθ'.2]
        have h₂ : θ' = θ₀ + 2 * Real.pi := by push_cast at hk; linarith
        simp only [h₁, h₂] at hz ⊢
        exact (hseam t ht e e' hz.symm).symm)
  refine ⟨φ, hφ.mono fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨e, t, ht, θ, hθ, rfl⟩ := hex x hx
  · exact ⟨(e, ⟨t, ht⟩, ⟨θ, hθ⟩), rfl⟩
  · exact hφA (e, ⟨t, ht⟩, ⟨θ, hθ⟩) ▸ hfA e (t, θ)

end Lasagna

end
