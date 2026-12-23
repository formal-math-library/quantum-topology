import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

namespace CircleHomeomorphIsotopy

open Real Set

/-- No integer multiple of `2π` lies strictly between `0` and `2π`. -/
theorem false_of_int_mul_two_pi_mem_Ioo {m : ℤ} (h0 : 0 < (m : ℝ) * (2 * π))
    (h1 : (m : ℝ) * (2 * π) < 2 * π) : False := by
  have hπ : 0 < π := pi_pos
  have a : (0 : ℝ) < m := by
    by_contra h
    push Not at h
    nlinarith
  have b : (m : ℝ) < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have a' : (0 : ℤ) < m := by exact_mod_cast a
  have b' : m < 1 := by exact_mod_cast b
  omega

/-- Two points of `[0, 1]` with the same image under `s ↦ exp (2πs)` are equal, or are the two
ends of the interval. -/
theorem eq_of_exp_eq {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : Circle.exp (2 * π * x) = Circle.exp (2 * π * y)) :
    x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ : 0 < π := pi_pos
  have e : x = y + m := by
    have : 2 * π * x = 2 * π * (y + m) := by rw [hm]; ring
    exact mul_left_cancel₀ (by positivity) this
  have h1 : (-1 : ℝ) ≤ m := by linarith [hx.1, hy.2]
  have h2 : (m : ℝ) ≤ 1 := by linarith [hx.2, hy.1]
  have h1' : (-1 : ℤ) ≤ m := by exact_mod_cast h1
  have h2' : m ≤ 1 := by exact_mod_cast h2
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl | rfl | rfl
  · push_cast at e
    right; left
    constructor <;> linarith [hx.1, hy.2]
  · push_cast at e
    left
    linarith
  · push_cast at e
    right; right
    constructor <;> linarith [hx.2, hy.1]

/-- Every point of the circle is `exp (2πs)` for some `s ∈ [0, 1)`. -/
theorem exists_Ico_exp_eq (z : Circle) : ∃ x ∈ Ico (0 : ℝ) 1, Circle.exp (2 * π * x) = z := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  refine ⟨Int.fract (θ / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  refine Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩
  have : (2 * π) ≠ 0 := by positivity
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- A continuous real function that is injective on `[0, 1)` is strictly monotone or strictly
antitone there. -/
theorem strictMonoOn_or_strictAntiOn_Ico {f : ℝ → ℝ} (hf : Continuous f)
    (hi : InjOn f (Ico 0 1)) : StrictMonoOn f (Ico 0 1) ∨ StrictAntiOn f (Ico 0 1) := by
  have hsub : ∀ c ∈ Ico (0 : ℝ) 1, Icc 0 c ⊆ Ico 0 1 :=
    fun c hc x hx => ⟨hx.1, hx.2.trans_lt hc.2⟩
  have hc : ∀ c ∈ Ico (0 : ℝ) 1, StrictMonoOn f (Icc 0 c) ∨ StrictAntiOn f (Icc 0 c) :=
    fun c hc => hf.continuousOn.strictMonoOn_of_injOn_Icc' hc.1 (hi.mono (hsub c hc))
  have hh : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_refl 0, one_pos⟩
  have hne : f 0 ≠ f (1 / 2) := fun h => by
    have := hi h0 hh h
    norm_num at this
  have hmax : ∀ y ∈ Ico (0 : ℝ) 1, max y (1 / 2) ∈ Ico (0 : ℝ) 1 := fun y hy =>
    ⟨le_max_of_le_right (by norm_num), max_lt hy.2 (by norm_num)⟩
  have hhalf : ∀ y ∈ Ico (0 : ℝ) 1, (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (max y (1 / 2)) := fun y _ =>
    ⟨by norm_num, le_max_right _ _⟩
  have hzero : ∀ y ∈ Ico (0 : ℝ) 1, (0 : ℝ) ∈ Icc (0 : ℝ) (max y (1 / 2)) := fun y hy =>
    ⟨le_refl 0, (hmax y hy).1⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    intro x hx y hy hxy
    have hm : StrictMonoOn f (Icc 0 (max y (1 / 2))) := by
      refine (hc _ (hmax y hy)).resolve_right fun ha => ?_
      have := ha (hzero y hy) (hhalf y hy) (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    exact hm ⟨hx.1, hxy.le.trans (le_max_left _ _)⟩ ⟨hy.1, le_max_left _ _⟩ hxy
  · right
    intro x hx y hy hxy
    have hm : StrictAntiOn f (Icc 0 (max y (1 / 2))) := by
      refine (hc _ (hmax y hy)).resolve_left fun ha => ?_
      have := ha (hzero y hy) (hhalf y hy) (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    exact hm ⟨hx.1, hxy.le.trans (le_max_left _ _)⟩ ⟨hy.1, le_max_left _ _⟩ hxy

/-- A continuous real function strictly monotone on `[0, 1)` is strictly monotone on `[0, 1]`. -/
theorem strictMonoOn_Icc_of_Ico {f : ℝ → ℝ} (hf : Continuous f)
    (hm : StrictMonoOn f (Ico 0 1)) : StrictMonoOn f (Icc 0 1) := by
  have hle : ∀ m ∈ Ico (0 : ℝ) 1, f m ≤ f 1 := by
    intro m hm'
    have hsub : closure (Ico m 1) ⊆ {y | f m ≤ f y} :=
      (isClosed_le continuous_const hf).closure_subset_iff.2 fun y hy =>
        hm.monotoneOn hm' ⟨hm'.1.trans hy.1, hy.2⟩ hy.1
    rw [closure_Ico (ne_of_lt hm'.2)] at hsub
    exact hsub ⟨hm'.2.le, le_refl 1⟩
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with h | hy1
  · rw [h]
    have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1, h ▸ hxy⟩
    have hmid : (x + 1) / 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx'.2]⟩
    exact (hm hx' hmid (by linarith [hx'.2])).trans_le (hle _ hmid)
  · exact hm ⟨hx.1, hxy.trans hy1⟩ ⟨hy.1, hy1⟩ hxy

/-- A continuous real function strictly antitone on `[0, 1)` is strictly antitone on `[0, 1]`. -/
theorem strictAntiOn_Icc_of_Ico {f : ℝ → ℝ} (hf : Continuous f)
    (hm : StrictAntiOn f (Ico 0 1)) : StrictAntiOn f (Icc 0 1) := by
  have h := strictMonoOn_Icc_of_Ico (f := fun x => -f x) hf.neg
    (fun x hx y hy hxy => neg_lt_neg (hm hx hy hxy))
  intro x hx y hy hxy
  exact neg_lt_neg_iff.1 (h hx hy hxy)

/-- For `0 ≤ t ≤ 1` and `P, Q > 0` the convex combination `(1 - t) * P + t * Q` is positive. -/
theorem convex_pos {t P Q : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hP : 0 < P) (hQ : 0 < Q) :
    0 < (1 - t) * P + t * Q := by
  rcases eq_or_lt_of_le ht0 with h | h
  · rw [← h]
    simpa using hP
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) hP.le, mul_pos h hQ]

/-- Let `f` be a continuous real lift of `s ↦ φ (exp (2πs))` on `[0, 1]`, with `φ` an injective
self-map of the circle. If `f` is strictly increasing on `[0, 1]`, then `f 1 = f 0 + 2π`. -/
theorem eq_add_two_pi {φ : Circle → Circle} (hφ : Function.Injective φ) {f : ℝ → ℝ}
    (hf : Continuous f) (hm : StrictMonoOn f (Icc 0 1))
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, Circle.exp (f x) = φ (Circle.exp (2 * π * x))) :
    f 1 = f 0 + 2 * π := by
  have hπ : 0 < π := pi_pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have he : Circle.exp (f 1) = Circle.exp (f 0) := by
    rw [hl 1 h1, hl 0 h0, mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero]
  obtain ⟨d, hd⟩ := Circle.exp_eq_exp.1 he
  have hlt : f 0 < f 1 := hm h0 h1 zero_lt_one
  have hd0 : (0 : ℝ) < d := by
    by_contra h
    push Not at h
    nlinarith
  have hd0' : (0 : ℤ) < d := by exact_mod_cast hd0
  by_contra hne
  have hd2 : (2 : ℤ) ≤ d := by
    by_contra h
    have : d = 1 := by omega
    subst this
    apply hne
    rw [hd]
    push_cast
    ring
  have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hbig : f 0 + 2 * (2 * π) ≤ f 1 := by nlinarith
  have hmem : f 0 + 2 * π ∈ Icc (f 0) (f 1) := ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hmem
  have hs0 : s ≠ 0 := by
    rintro rfl
    linarith
  have hs1 : s ≠ 1 := by
    rintro rfl
    linarith
  have hes : Circle.exp (2 * π * s) = Circle.exp (2 * π * 0) := by
    apply hφ
    rw [← hl s hs, ← hl 0 h0, hfs, Circle.exp_add_two_pi]
  rcases eq_of_exp_eq hs h0 hes with h | h | h
  · exact hs0 h
  · exact hs0 h.1
  · exact hs1 h.1

/-- Let `f` be a continuous real lift of `s ↦ g (exp (2πs))` on `[0, 1]`, strictly increasing there,
with `f 1 = f 0 + 2π`. Then `g` is joined to the identity by a continuous family of injective
self-maps of the circle. The proof takes `K (t, z) = z * exp (t * G z)`, where
`G (exp (2πs)) = f s - 2πs`. -/
theorem exists_isotopy_of_lift {g : Circle → Circle} {f : ℝ → ℝ} (hf : Continuous f)
    (hm : StrictMonoOn f (Icc 0 1)) (h1 : f 1 = f 0 + 2 * π)
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, Circle.exp (f x) = g (Circle.exp (2 * π * x))) :
    ∃ K : C(unitInterval × Circle, Circle),
      (∀ t, Function.Injective fun z => K (t, z)) ∧ (∀ z, K (0, z) = z) ∧
        ∀ z, K (1, z) = g z := by
  have hπ : 0 < π := pi_pos
  let E : C(unitInterval, Circle) := ⟨fun s => Circle.exp (2 * π * s), by fun_prop⟩
  have hEs : Function.Surjective E := fun z => by
    obtain ⟨x, hx, rfl⟩ := exists_Ico_exp_eq z
    exact ⟨⟨x, hx.1, hx.2.le⟩, rfl⟩
  have hq : Topology.IsQuotientMap E := .of_surjective_continuous hEs E.continuous
  let u : C(unitInterval, ℝ) := ⟨fun s => f s - 2 * π * s, by fun_prop⟩
  have hu : Function.FactorsThrough u E := by
    intro a b hab
    rcases eq_of_exp_eq a.2 b.2 hab with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Subtype.ext h]
    · change f a - 2 * π * a = f b - 2 * π * b
      rw [ha, hb, h1]
      ring
    · change f a - 2 * π * a = f b - 2 * π * b
      rw [ha, hb, h1]
      ring
  obtain ⟨G, hG⟩ : ∃ G : C(Circle, ℝ),
      ∀ x ∈ Icc (0 : ℝ) 1, G (Circle.exp (2 * π * x)) = f x - 2 * π * x :=
    ⟨hq.lift u hu, fun x hx => DFunLike.congr_fun (hq.lift_comp u hu) ⟨x, hx⟩⟩
  obtain ⟨K, hK⟩ : ∃ K : C(unitInterval × Circle, Circle),
      ∀ p, K p = p.2 * Circle.exp (p.1 * G p.2) :=
    ⟨⟨fun p => p.2 * Circle.exp (p.1 * G p.2), by fun_prop⟩, fun _ => rfl⟩
  have hKe : ∀ (t : unitInterval) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      K (t, Circle.exp (2 * π * x)) = Circle.exp (2 * π * x + t * (f x - 2 * π * x)) := by
    intro t x hx
    rw [hK, hG x hx, Circle.exp_add]
  have key : ∀ (t : unitInterval), ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico (0 : ℝ) 1, a < b →
      0 < (2 * π * b + t * (f b - 2 * π * b)) - (2 * π * a + t * (f a - 2 * π * a)) ∧
      (2 * π * b + t * (f b - 2 * π * b)) - (2 * π * a + t * (f a - 2 * π * a)) < 2 * π := by
    intro t a ha b hb hab
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have A0 : f a < f b := hm (Ico_subset_Icc_self ha) (Ico_subset_Icc_self hb) hab
    have A1 : f b < f 1 := hm (Ico_subset_Icc_self hb) ⟨zero_le_one, le_refl 1⟩ hb.2
    have A2 : f 0 ≤ f a :=
      hm.monotoneOn ⟨le_refl 0, zero_le_one⟩ (Ico_subset_Icc_self ha) ha.1
    have e1 : (2 * π * b + t * (f b - 2 * π * b)) - (2 * π * a + t * (f a - 2 * π * a)) =
        (1 - t) * (2 * π * (b - a)) + t * (f b - f a) := by ring
    have e2 : 2 * π - ((2 * π * b + t * (f b - 2 * π * b)) -
        (2 * π * a + t * (f a - 2 * π * a))) =
        (1 - t) * (2 * π - 2 * π * (b - a)) + t * (2 * π - (f b - f a)) := by ring
    have p1 := convex_pos ht0 ht1 (by nlinarith : 0 < 2 * π * (b - a))
      (by linarith : 0 < f b - f a)
    have p2 := convex_pos ht0 ht1 (by nlinarith [ha.1, hb.2] : 0 < 2 * π - 2 * π * (b - a))
      (by linarith : 0 < 2 * π - (f b - f a))
    constructor
    · rw [e1]
      exact p1
    · linarith
  refine ⟨K, ?_, ?_, ?_⟩
  · intro t z z' hzz'
    obtain ⟨x, hx, rfl⟩ := exists_Ico_exp_eq z
    obtain ⟨y, hy, rfl⟩ := exists_Ico_exp_eq z'
    replace hzz' : K (t, Circle.exp (2 * π * x)) = K (t, Circle.exp (2 * π * y)) := hzz'
    rw [hKe t x (Ico_subset_Icc_self hx), hKe t y (Ico_subset_Icc_self hy)] at hzz'
    obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 hzz'
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · obtain ⟨k1, k2⟩ := key t x hx y hy hxy
      exact (false_of_int_mul_two_pi_mem_Ioo (m := -m) (by push_cast; linarith)
        (by push_cast; linarith)).elim
    · rfl
    · obtain ⟨k1, k2⟩ := key t y hy x hx hxy
      exact (false_of_int_mul_two_pi_mem_Ioo (m := m) (by linarith) (by linarith)).elim
  · intro z
    rw [hK]
    simp
  · intro z
    obtain ⟨x, hx, rfl⟩ := exists_Ico_exp_eq z
    rw [hKe 1 x (Ico_subset_Icc_self hx), ← hl x (Ico_subset_Icc_self hx)]
    congr 1
    simp

end CircleHomeomorphIsotopy

open unitInterval in
/-- Every homeomorphism `φ` of the circle is joined to the identity, or its composite with the
inversion `z ↦ z⁻¹` is: there is a continuous `K : I × Circle → Circle`, injective in the circle
variable at each time, that is the identity at time `0` and, at time `1`, is `φ` or `z ↦ φ z⁻¹`. -/
theorem CircleHomeomorphIsotopy.exists_isotopy_id (φ : Circle ≃ₜ Circle) :
    ∃ K : C(I × Circle, Circle),
      (∀ t, Function.Injective fun z => K (t, z)) ∧ (∀ z, K (0, z) = z) ∧
        ((∀ z, K (1, z) = φ z) ∨ ∀ z, K (1, z) = φ z⁻¹) := by
  let γ : C(I, Circle) := ⟨fun s => φ (Circle.exp (2 * Real.pi * s)), by fun_prop⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : C(I, ℝ), ∀ s, Circle.exp (Γ s) = γ s := by
    obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (γ 0)
    exact ⟨Circle.isCoveringMap_exp.liftPath γ t₀ ht₀.symm,
      fun s => congr_fun (Circle.isCoveringMap_exp.liftPath_lifts γ t₀ ht₀.symm) s⟩
  let f : ℝ → ℝ := Set.IccExtend zero_le_one Γ
  have hf : Continuous f := Γ.continuous.Icc_extend'
  have hl : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Circle.exp (f x) = φ (Circle.exp (2 * Real.pi * x)) := by
    intro x hx
    change Circle.exp (Set.IccExtend zero_le_one Γ x) = _
    rw [Set.IccExtend_of_mem zero_le_one Γ hx]
    exact hΓ ⟨x, hx⟩
  have hinj : Set.InjOn f (Set.Ico 0 1) := by
    intro x hx y hy hxy
    have he : Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y) := by
      apply φ.injective
      rw [← hl x (Set.Ico_subset_Icc_self hx), ← hl y (Set.Ico_subset_Icc_self hy), hxy]
    rcases eq_of_exp_eq (Set.Ico_subset_Icc_self hx) (Set.Ico_subset_Icc_self hy) he with
      h | h | h
    · exact h
    · exact absurd h.2 (ne_of_lt hy.2)
    · exact absurd h.1 (ne_of_lt hx.2)
  rcases strictMonoOn_or_strictAntiOn_Ico hf hinj with hmo | han
  · have hm := strictMonoOn_Icc_of_Ico hf hmo
    have h1 := eq_add_two_pi φ.injective hf hm hl
    obtain ⟨K, a, b, c⟩ := exists_isotopy_of_lift (g := φ) hf hm h1 hl
    exact ⟨K, a, b, Or.inl c⟩
  · have ha := strictAntiOn_Icc_of_Ico hf han
    have hf' : Continuous fun x => f (1 - x) := hf.comp (continuous_const.sub continuous_id)
    have hm' : StrictMonoOn (fun x => f (1 - x)) (Set.Icc 0 1) := by
      intro x hx y hy hxy
      exact ha ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (by linarith)
    have hl' : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        Circle.exp (f (1 - x)) = φ (Circle.exp (2 * Real.pi * x))⁻¹ := by
      intro x hx
      rw [hl (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, ← Circle.exp_neg]
      congr 1
      exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
    have hψ : Function.Injective fun z : Circle => φ z⁻¹ := φ.injective.comp inv_injective
    have h1 := eq_add_two_pi hψ hf' hm' hl'
    obtain ⟨K, a, b, c⟩ := exists_isotopy_of_lift (g := fun z => φ z⁻¹) hf' hm' h1 hl'
    exact ⟨K, a, b, Or.inr c⟩
