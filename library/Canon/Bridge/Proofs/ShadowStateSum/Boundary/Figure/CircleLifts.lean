import Canon.Lemmas.Jordan.PlaneSchoenflies
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Cyclic order on the unit circle and maps through prescribed arcs

The cyclic order of three points of the circle is the sign of the area of their triangle.  A
map of the circle which keeps it may be prescribed on finitely many disjoint arcs, as long as
their angles come in the same order.

## Main results

* `Canon.ShadowRow.turn`: twice the signed area of a triangle;
* `Canon.ShadowRow.turn_circleMap_pos`: three angles increasing within one turn give a positive
  sign;
* `Canon.ShadowRow.exists_strictMonoOn_arcs`: a map of an interval through prescribed maps of
  subintervals;
* `Canon.ShadowRow.exists_circle_map`: the map of the circle given by one of the angles.
-/

open Set Metric Function
open scoped Real ComplexConjugate

noncomputable section

namespace Canon.ShadowRow

/-- Twice the signed area of the triangle with the given vertices. -/
def turn (x y z : ℂ) : ℝ := (conj (y - x) * (z - x)).im

theorem turn_rotate (x y z : ℂ) : turn y z x = turn x y z := by
  simp [turn, Complex.mul_im]; ring

theorem turn_swap (x y z : ℂ) : turn x z y = -turn x y z := by
  simp [turn, Complex.mul_im]; ring

theorem turn_conj (x y z : ℂ) : turn (conj x) (conj y) (conj z) = -turn x y z := by
  simp [turn, Complex.mul_im]; ring

@[simp]
theorem turn_self_left (x y : ℂ) : turn x x y = 0 := by simp [turn]

@[simp]
theorem turn_self_right (x y : ℂ) : turn x y x = 0 := by simp [turn]

@[simp]
theorem turn_self_end (x y : ℂ) : turn x y y = 0 := by
  simp [turn, Complex.mul_im]; ring

theorem turn_circleMap (a b d : ℝ) :
    turn (circleMap 0 1 a) (circleMap 0 1 b) (circleMap 0 1 d) =
      4 * Real.sin ((b - a) / 2) * Real.sin ((d - b) / 2) * Real.sin ((d - a) / 2) := by
  have e : turn (circleMap 0 1 a) (circleMap 0 1 b) (circleMap 0 1 d) =
      Real.sin (b - a) + Real.sin (d - b) - Real.sin (d - a) := by
    simp [turn, circleMap, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.sin_sub]
    ring
  set u := (b - a) / 2
  set v := (d - b) / 2
  have hu : b - a = 2 * u := by ring
  have hv : d - b = 2 * v := by ring
  have hw : (d - a) / 2 = u + v := by ring
  have hw' : d - a = 2 * (u + v) := by ring
  rw [e, hw, hu, hv, hw', Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add,
    Real.cos_add]
  linear_combination (-(2 * Real.sin v * Real.cos v)) * Real.sin_sq_add_cos_sq u
    + (-(2 * Real.sin u * Real.cos u)) * Real.sin_sq_add_cos_sq v

/-- Angles increasing within one turn give positively ordered points. -/
theorem turn_circleMap_pos {a b d : ℝ} (hab : a < b) (hbd : b < d) (hda : d < a + 2 * π) :
    0 < turn (circleMap 0 1 a) (circleMap 0 1 b) (circleMap 0 1 d) := by
  rw [turn_circleMap]
  have h₁ := Real.sin_pos_of_pos_of_lt_pi (x := (b - a) / 2) (by linarith) (by linarith)
  have h₂ := Real.sin_pos_of_pos_of_lt_pi (x := (d - b) / 2) (by linarith) (by linarith)
  have h₃ := Real.sin_pos_of_pos_of_lt_pi (x := (d - a) / 2) (by linarith) (by linarith)
  positivity

/-- Seen from the first point, the sign says which of the two others comes first. -/
theorem turn_circleMap_pos_iff {a b d : ℝ} (hb : b ∈ Ioo a (a + 2 * π))
    (hd : d ∈ Ioo a (a + 2 * π)) :
    0 < turn (circleMap 0 1 a) (circleMap 0 1 b) (circleMap 0 1 d) ↔ b < d := by
  refine ⟨fun h => ?_, fun h => turn_circleMap_pos hb.1 h hd.2⟩
  rcases lt_trichotomy b d with hlt | rfl | hgt
  · exact hlt
  · simp at h
  · have := turn_circleMap_pos hd.1 hgt hb.2
    rw [turn_swap] at this
    linarith

theorem circleMap_mem_unit (t : ℝ) : circleMap 0 1 t ∈ sphere (0 : ℂ) 1 :=
  circleMap_mem_sphere 0 zero_le_one t

theorem eq_of_circleMap_eq {s t : ℝ} (h : circleMap 0 1 s = circleMap 0 1 t)
    (hst : |s - t| < 2 * π) : s = t := by
  simp only [circleMap_zero, Complex.ofReal_one, one_mul] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hre : s = t + k * (2 * π) := by simpa using congrArg Complex.im hk
  rw [hre, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hst
  have hk0 : k = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    nlinarith [Real.two_pi_pos]
  simp [hre, hk0]

theorem exists_circleMap_eq (c : ℝ) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ t ∈ Ico c (c + 2 * π), circleMap 0 1 t = z := by
  have hz' : circleMap 0 1 z.arg = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.1 hz] at this
    simpa [circleMap] using this
  refine ⟨toIcoMod Real.two_pi_pos c z.arg, toIcoMod_mem_Ico _ _ _, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul, (periodic_circleMap 0 1).sub_zsmul_eq, hz']

theorem turn_ne_zero {x y z : ℂ} (hx : x ∈ sphere (0 : ℂ) 1) (hy : y ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ sphere (0 : ℂ) 1) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    turn x y z ≠ 0 := by
  obtain ⟨a, -, rfl⟩ := exists_circleMap_eq 0 hx
  obtain ⟨b, hb, rfl⟩ := exists_circleMap_eq a hy
  obtain ⟨d, hd, rfl⟩ := exists_circleMap_eq a hz
  have hb' : a < b := lt_of_le_of_ne hb.1 fun e => hxy (congrArg _ e)
  have hd' : a < d := lt_of_le_of_ne hd.1 fun e => hxz (congrArg _ e)
  rcases lt_trichotomy b d with h | rfl | h
  · exact (turn_circleMap_pos hb' h hd.2).ne'
  · exact absurd rfl hyz
  · rw [turn_swap]
    exact (neg_neg_of_pos (turn_circleMap_pos hd' h hb.2)).ne

/-- If two points are separated by a chord, the ends of the chord are separated by the chord
through the points. -/
theorem turn_opposite_swap {p q x y : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) (hq : q ∈ sphere (0 : ℂ) 1)
    (hx : x ∈ sphere (0 : ℂ) 1) (hy : y ∈ sphere (0 : ℂ) 1) (h₁ : 0 < turn p x q)
    (h₂ : turn p y q < 0) : 0 < turn x q y ∧ turn x p y < 0 := by
  obtain ⟨a, -, rfl⟩ := exists_circleMap_eq 0 hp
  obtain ⟨b, hb, rfl⟩ := exists_circleMap_eq a hx
  obtain ⟨m, hm, rfl⟩ := exists_circleMap_eq a hq
  obtain ⟨d, hd, rfl⟩ := exists_circleMap_eq a hy
  have hb' : a < b := lt_of_le_of_ne hb.1 fun e => by simp [← e] at h₁
  have hm' : a < m := lt_of_le_of_ne hm.1 fun e => by simp [← e] at h₁
  have hd' : a < d := lt_of_le_of_ne hd.1 fun e => by simp [← e] at h₂
  rw [turn_circleMap_pos_iff ⟨hb', hb.2⟩ ⟨hm', hm.2⟩] at h₁
  have hmd : m < d := by
    rw [turn_swap, neg_neg_iff_pos, turn_circleMap_pos_iff ⟨hm', hm.2⟩ ⟨hd', hd.2⟩] at h₂
    exact h₂
  refine ⟨turn_circleMap_pos h₁ hmd (by linarith [hd.2]), ?_⟩
  rw [turn_swap, turn_rotate, neg_neg_iff_pos]
  exact turn_circleMap_pos hb' (h₁.trans hmd) hd.2

/-! ### Maps of intervals through prescribed maps of subintervals -/

/-- Two increasing maps with common value at the common end of their intervals make one. -/
theorem exists_strictMonoOn_glue {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) {f g : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc b d))
    (hf : StrictMonoOn f (Icc a b)) (hg : StrictMonoOn g (Icc b d)) (he : f b = g b) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc a d) ∧ StrictMonoOn φ (Icc a d) ∧ EqOn φ f (Icc a b) ∧
      EqOn φ g (Icc b d) := by
  classical
  set φ : ℝ → ℝ := fun t => if t ≤ b then f t else g t with hφ
  have h₁ : EqOn φ f (Icc a b) := fun t ht => by simp only [hφ]; exact if_pos ht.2
  have h₂ : EqOn φ g (Icc b d) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp only [hφ]; rw [if_pos le_rfl, he]
    · simp only [hφ]; exact if_neg (not_le.2 hlt)
  rw [← Icc_union_Icc_eq_Icc hab hbd]
  exact ⟨φ, (hfc.congr h₁).union_of_isClosed (hgc.congr h₂) isClosed_Icc isClosed_Icc,
    (hf.congr h₁.symm).union (hg.congr h₂.symm) (isGreatest_Icc hab) (isLeast_Icc hbd), h₁, h₂⟩

theorem exists_strictMonoOn_affine {a b a' b' : ℝ} (h : a < b) (h' : a' < b') :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ φ a = a' ∧ φ b = b' := by
  have hk : 0 < (b' - a') / (b - a) := div_pos (by linarith) (by linarith)
  refine ⟨fun t => a' + (b' - a') / (b - a) * (t - a), by fun_prop, fun s t hst => ?_, by simp,
    ?_⟩
  · show a' + _ * (s - a) < a' + _ * (t - a)
    nlinarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hst a) hk]
  · show a' + (b' - a') / (b - a) * (b - a) = b'
    rw [div_mul_cancel₀ _ (by linarith : (b - a) ≠ 0)]
    ring

/-- An increasing map of an interval through prescribed increasing maps of disjoint subintervals
of its interior whose images come in the same order. -/
theorem exists_strictMonoOn_arcs {ι : Type*} (S : Finset ι) (l r : ι → ℝ) (f : ι → ℝ → ℝ) :
    ∀ {L R L' R' : ℝ}, L < R → L' < R' → (∀ i ∈ S, l i < r i) →
    (∀ i ∈ S, L < l i ∧ r i < R ∧ L' < f i (l i) ∧ f i (r i) < R') →
    (∀ i ∈ S, ContinuousOn (f i) (Icc (l i) (r i)) ∧ StrictMonoOn (f i) (Icc (l i) (r i))) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i < l j ∧ f i (r i) < f j (l j) ∨
      r j < l i ∧ f j (r j) < f i (l i)) →
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc L R) ∧ StrictMonoOn φ (Icc L R) ∧ φ L = L' ∧ φ R = R' ∧
      ∀ i ∈ S, EqOn φ (f i) (Icc (l i) (r i)) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro L R L' R' hLR hLR' hlr hin hf hord
    rcases S.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨φ, hc, hm, h₁, h₂⟩ := exists_strictMonoOn_affine hLR hLR'
      exact ⟨φ, hc.continuousOn, hm.strictMonoOn _, h₁, h₂, by simp⟩
    obtain ⟨m, hm, hmin⟩ := S.exists_min_image l hne
    obtain ⟨hLl, hrR, hLl', hrR'⟩ := hin m hm
    have hafter : ∀ j ∈ S.erase m, r m < l j ∧ f m (r m) < f j (l j) := fun j hj => by
      obtain ⟨hjm, hj⟩ := Finset.mem_erase.1 hj
      refine (hord m hm j hj hjm.symm).resolve_right fun h => ?_
      have := hlr j hj
      linarith [hmin j hj, h.1]
    obtain ⟨ψ, hψc, hψm, hψL, hψR, hψ⟩ := ih _ (Finset.erase_ssubset hm) hrR hrR'
      (fun j hj => hlr j (Finset.mem_of_mem_erase hj))
      (fun j hj => ⟨(hafter j hj).1, (hin j (Finset.mem_of_mem_erase hj)).2.1, (hafter j hj).2,
        (hin j (Finset.mem_of_mem_erase hj)).2.2.2⟩)
      (fun j hj => hf j (Finset.mem_of_mem_erase hj))
      fun i hi j hj => hord i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    obtain ⟨φ₀, hφ₀c, hφ₀m, hφ₀L, hφ₀l⟩ := exists_strictMonoOn_affine hLl hLl'
    obtain ⟨φ₁, h₁c, h₁m, h₁a, h₁b⟩ := exists_strictMonoOn_glue hLl.le (hlr m hm).le
      hφ₀c.continuousOn (hf m hm).1 (hφ₀m.strictMonoOn _) (hf m hm).2 hφ₀l
    obtain ⟨φ, hc, hmo, ha, hb⟩ := exists_strictMonoOn_glue (hLl.le.trans (hlr m hm).le) hrR.le
      h₁c hψc h₁m hψm ((h₁b (right_mem_Icc.2 (hlr m hm).le)).trans hψL.symm)
    refine ⟨φ, hc, hmo, ?_, ?_, fun i hi => ?_⟩
    · rw [ha ⟨le_rfl, hLl.le.trans (hlr m hm).le⟩, h₁a ⟨le_rfl, hLl.le⟩, hφ₀L]
    · rw [hb ⟨hrR.le, le_rfl⟩, hψR]
    · rcases eq_or_ne i m with rfl | him
      · intro t ht
        rw [ha ⟨hLl.le.trans ht.1, ht.2⟩, h₁b ht]
      · have hi' := Finset.mem_erase.2 ⟨him, hi⟩
        intro t ht
        rw [hb ⟨(hafter i hi').1.le.trans ht.1, ht.2.trans (hin i hi).2.1.le⟩, hψ i hi' ht]

/-! ### Factoring one parametrisation through another -/

/-- Two continuous parametrisations of compact spaces with the same identifications differ by a
continuous injection. -/
theorem exists_factor {S X Y : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {q : S → X} {q' : S → Y}
    (hq : Continuous q) (hq' : Continuous q') (h : ∀ a b, q a = q b ↔ q' a = q' b) :
    ∃ f : X → Y, ContinuousOn f (range q) ∧ InjOn f (range q) ∧ ∀ a, f (q a) = q' a := by
  set f : X → Y := q' ∘ invFun q
  have hf : ∀ a, f (q a) = q' a := fun a =>
    (h _ _).1 (invFun_eq ⟨a, rfl⟩ : q (invFun q (q a)) = q a)
  refine ⟨f, ?_, ?_, hf⟩
  · have hquot : Topology.IsQuotientMap (rangeFactorization q) :=
      (hq.rangeFactorization.isClosedMap).isQuotientMap hq.rangeFactorization
        rangeFactorization_surjective
    rw [continuousOn_iff_continuous_domRestrict]
    exact hquot.continuous_iff.2 (hq'.congr fun a => (hf a).symm)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    rwa [hf, hf, ← h] at e

/-- An increasing map of angles over one turn gives a map of the circle onto itself, and this
keeps the cyclic order. -/
theorem exists_circle_map {c : ℝ} {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc c (c + 2 * π)))
    (hm : StrictMonoOn φ (Icc c (c + 2 * π))) (hp : φ (c + 2 * π) = φ c + 2 * π) :
    ∃ h : ℂ → ℂ, ContinuousOn h (sphere 0 1) ∧ InjOn h (sphere 0 1) ∧
      h '' sphere 0 1 = sphere 0 1 ∧
      (∀ t ∈ Icc c (c + 2 * π), h (circleMap 0 1 t) = circleMap 0 1 (φ t)) ∧
      ∀ x ∈ sphere (0 : ℂ) 1, ∀ y ∈ sphere (0 : ℂ) 1, ∀ z ∈ sphere (0 : ℂ) 1,
        0 < turn x y z → 0 < turn (h x) (h y) (h z) := by
  set I := Icc c (c + 2 * π)
  have hpi := Real.two_pi_pos
  have : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
  have : Nonempty I := ⟨⟨c, le_rfl, by linarith⟩⟩
  have hwin : ∀ t ∈ I, φ t ∈ Icc (φ c) (φ c + 2 * π) := fun t ht =>
    ⟨hm.monotoneOn (left_mem_Icc.2 (by linarith)) ht ht.1,
      hp ▸ hm.monotoneOn ht (right_mem_Icc.2 (by linarith)) ht.2⟩
  have key : ∀ a b : I, circleMap 0 1 (a : ℝ) = circleMap 0 1 (b : ℝ) ↔
      circleMap 0 1 (φ a) = circleMap 0 1 (φ b) := by
    have hend : ∀ {u : ℝ}, circleMap 0 1 (u + 2 * π) = circleMap 0 1 u :=
      periodic_circleMap 0 1 _
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    wlog hab : a ≤ b generalizing a b
    · exact eq_comm.trans ((this b hb a ha (le_of_not_ge hab)).trans eq_comm)
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    by_cases h2 : a = c ∧ b = c + 2 * π
    · simp only [h2.1, h2.2, hp, hend]
    · have hlt' : b - a < 2 * π := by
        rcases eq_or_lt_of_le ha.1 with e | e
        · have : b < c + 2 * π := lt_of_le_of_ne hb.2 fun e' => h2 ⟨e.symm, e'⟩
          linarith
        · linarith [hb.2]
      have hlt'' : φ b - φ a < 2 * π := by
        rcases eq_or_lt_of_le ha.1 with e | e
        · have hb' : b < c + 2 * π := lt_of_le_of_ne hb.2 fun e' => h2 ⟨e.symm, e'⟩
          have := hm hb (right_mem_Icc.2 (by linarith)) hb'
          rw [hp, e] at this
          linarith
        · have := hm (left_mem_Icc.2 (by linarith)) ha e
          linarith [(hwin b hb).2]
      have hφ := hm ha hb hlt
      constructor <;> intro e
      · have := eq_of_circleMap_eq e (by rw [abs_sub_comm, abs_of_pos] <;> linarith)
        exact absurd this hlt.ne
      · have := eq_of_circleMap_eq e (by rw [abs_sub_comm, abs_of_pos] <;> linarith)
        exact absurd this hφ.ne
  obtain ⟨h, hhc, hhi, hh⟩ := exists_factor (q := fun t : I => circleMap 0 1 (t : ℝ))
    (q' := fun t : I => circleMap 0 1 (φ t))
    ((continuous_circleMap 0 1).comp continuous_subtype_val)
    ((continuous_circleMap 0 1).comp (continuousOn_iff_continuous_domRestrict.1 hc)) key
  have hrange : range (fun t : I => circleMap 0 1 (t : ℝ)) = sphere (0 : ℂ) 1 := by
    refine Subset.antisymm (range_subset_iff.2 fun t => circleMap_mem_unit _) fun z hz => ?_
    obtain ⟨t, ht, rfl⟩ := exists_circleMap_eq c hz
    exact ⟨⟨t, Ico_subset_Icc_self ht⟩, rfl⟩
  rw [hrange] at hhc hhi
  have hval : ∀ t ∈ I, h (circleMap 0 1 t) = circleMap 0 1 (φ t) := fun t ht => hh ⟨t, ht⟩
  refine ⟨h, hhc, hhi, Subset.antisymm ?_ fun z hz => ?_, hval, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht, rfl⟩ := exists_circleMap_eq c hz
    rw [hval t (Ico_subset_Icc_self ht)]
    exact circleMap_mem_unit _
  · obtain ⟨u, hu, rfl⟩ := exists_circleMap_eq (φ c) hz
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by linarith) hc
      (hp ▸ Ico_subset_Icc_self hu : u ∈ Icc (φ c) (φ (c + 2 * π)))
    exact ⟨_, circleMap_mem_unit t, hval t ht⟩
  · intro x hx y hy z hz hpos
    obtain ⟨a, ha, rfl⟩ := exists_circleMap_eq c hx
    obtain ⟨b, hb, rfl⟩ := exists_circleMap_eq c hy
    obtain ⟨d, hd, rfl⟩ := exists_circleMap_eq c hz
    rw [hval a (Ico_subset_Icc_self ha), hval b (Ico_subset_Icc_self hb),
      hval d (Ico_subset_Icc_self hd)]
    have ord : ∀ {s t u : ℝ}, s ∈ Ico c (c + 2 * π) → t ∈ Ico c (c + 2 * π) →
        u ∈ Ico c (c + 2 * π) → s < t → t < u →
        0 < turn (circleMap 0 1 (φ s)) (circleMap 0 1 (φ t)) (circleMap 0 1 (φ u)) ∧
          0 < turn (circleMap 0 1 s) (circleMap 0 1 t) (circleMap 0 1 u) :=
        fun {s t u} hs ht hu h h' => by
      refine ⟨turn_circleMap_pos (hm (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht) h)
        (hm (Ico_subset_Icc_self ht) (Ico_subset_Icc_self hu) h') ?_,
        turn_circleMap_pos h h' (by linarith [hs.1, hu.2])⟩
      have := hm (Ico_subset_Icc_self hu) (right_mem_Icc.2 (by linarith)) hu.2
      have := (hwin s (Ico_subset_Icc_self hs)).1
      linarith
    rcases lt_trichotomy a b with hab | rfl | hab
    · rcases lt_trichotomy b d with hbd | rfl | hbd
      · exact (ord ha hb hd hab hbd).1
      · simp at hpos
      · rcases lt_trichotomy a d with had | rfl | had
        · have := (ord ha hd hb had hbd).2
          rw [turn_swap] at this
          linarith
        · simp at hpos
        · rw [← turn_rotate, ← turn_rotate]
          exact (ord hd ha hb had hab).1
    · simp at hpos
    · rcases lt_trichotomy b d with hbd | rfl | hbd
      · rcases lt_trichotomy a d with had | rfl | had
        · have := (ord hb ha hd hab had).2
          rw [← turn_rotate, turn_swap] at hpos
          linarith [turn_rotate (circleMap 0 1 b) (circleMap 0 1 a) (circleMap 0 1 d)]
        · simp at hpos
        · rw [← turn_rotate]
          exact (ord hb hd ha hbd had).1
      · simp at hpos
      · have := (ord hd hb ha hbd hab).2
        rw [← turn_rotate, ← turn_rotate, turn_swap] at this
        linarith [turn_rotate (circleMap 0 1 d) (circleMap 0 1 a) (circleMap 0 1 b)]

end Canon.ShadowRow

end
