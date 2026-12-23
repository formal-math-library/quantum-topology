import Canon.CobordismLow.DimensionOne.Proofs.Lists.Words
import Canon.CobordismLow.DimensionOne.Proofs.Open.WalkHeight

/-!
# Walls with given walks

A walk through the slabs between `k + 1` levels, read from the right, is the walk of a smooth
height over the first time: the levels are the integers from `0` to `k`, numbered from the top,
the crossings lie at the half-integers, and near an integer the wall is in the slab that the
crossings beyond it lead to.  The height meets the levels at the crossings only and is regular
near all levels, also where the walk passes an outer slab.

## Main definitions

* `CobordismProgram.Walls.Planar.wallHeight l s`: the height of the walk `l` that ends in `s`.

## Main results

* `CobordismProgram.Walls.Planar.wallHeight_mem_Ioo`, `wallHeight_crossing`: where it is.
* `CobordismProgram.Walls.Planar.deriv_wallHeight_ne_zero`: it is regular near the levels.
* `CobordismProgram.Walls.Planar.exists_radius`: a radius for intervals about its cuts.
-/

open Set Real Filter
open CobordismLow.DimensionOne (markDir walkHeight crossingLine IsStep)
open CobordismLow.DimensionOne.Lists
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {k : ℕ} {α : Type*}

/-! ### The height of a walk between its crossings -/

/-- The blend of two lines through consecutive crossings is strictly beyond the first one and
less than one level away from it. -/
theorem exists_walkHeight_blend {p q : Mark k} (h : q.inn = p.out) (w : List (Mark k)) {u : ℝ}
    (hu : u ∈ Ioo (1 : ℝ) 2) :
    ∃ c ∈ Ioo (0 : ℝ) 1, walkHeight (p :: q :: w) u = p.1 + markDir p * c := by
  rw [(CobordismLow.DimensionOne.walkHeight_between p q w hu.2.le).1]
  obtain ⟨t, rfl⟩ : ∃ t, u = t + 1 := ⟨u - 1, by ring⟩
  have ht₀ : 0 < t := by linarith [hu.1]
  have ht₁ : t < 1 := by linarith [hu.2]
  simp only [add_sub_cancel_right, crossingLine]
  set T := smoothTransition t
  have hT₀ : 0 ≤ T := smoothTransition.nonneg t
  have hT₁ : T ≤ 1 := smoothTransition.le_one t
  rcases p with ⟨⟨i, hi⟩, b⟩
  rcases q with ⟨⟨i', hi'⟩, b'⟩
  simp only [Mark.inn, Mark.out] at h
  have hB : 0 < t * (1 - T) + (1 - t) * T ∧ t * (1 - T) + (1 - t) * T ≤ 1 := by
    constructor
    · rcases hT₀.eq_or_lt with e | e
      · rw [← e]
        linarith
      · nlinarith
    · nlinarith
  cases b <;> cases b' <;> simp [markDir] at h ⊢
  · obtain rfl : i = i' + 1 := h.symm
    exact ⟨3 / 4 * t + T / 4, ⟨by positivity, by linarith⟩, by push_cast; ring⟩
  · obtain rfl : i' = i := h
    exact ⟨3 / 4 * (t * (1 - T) + (1 - t) * T), ⟨by linarith, by linarith⟩, by ring⟩
  · obtain rfl : i' = i := by omega
    exact ⟨3 / 4 * (t * (1 - T) + (1 - t) * T), ⟨by linarith, by linarith⟩, by ring⟩
  · obtain rfl : i' = i + 1 := h
    exact ⟨3 / 4 * t + T / 4, ⟨by positivity, by linarith⟩, by push_cast; ring⟩

/-- Strictly beyond a crossing and less than a level away is the slab it leads to. -/
theorem mem_slab_out (p : Mark k) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    (p.1 : ℝ) + markDir p * c ∈ Ioo ((p.out : ℝ) - 1) p.out := by
  obtain ⟨⟨i, hi⟩, b⟩ := p
  obtain ⟨h₀, h₁⟩ := hc
  cases b <;> simp [markDir, Mark.out] <;> constructor <;> linarith

/-- Strictly before a crossing and less than a level away is the slab it comes from. -/
theorem mem_slab_inn (p : Mark k) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    (p.1 : ℝ) - markDir p * c ∈ Ioo ((p.inn : ℝ) - 1) p.inn := by
  obtain ⟨⟨i, hi⟩, b⟩ := p
  obtain ⟨h₀, h₁⟩ := hc
  cases b <;> simp [markDir, Mark.inn] <;> constructor <;> linarith

/-- Between two crossings the height is in their common slab. -/
theorem walkHeight_mem_slab {a b m : ℕ} {l P : List (Crossing k α)} (hw : Walk a l b) (hl : l ≠ [])
    (hP : P <+: l) (hPw : Walk a P m) {u : ℝ}
    (hu : u ∈ Ioo (P.length : ℝ) (P.length + 1)) :
    walkHeight (l.map Prod.fst) u ∈ Ioo ((m : ℝ) - 1) m := by
  induction P generalizing a l u with
  | nil =>
    obtain rfl : a = m := hPw
    obtain ⟨p, w, rfl⟩ := List.exists_cons_of_ne_nil hl
    simp only [List.length_nil, Nat.cast_zero, zero_add] at hu
    rw [List.map_cons, (CobordismLow.DimensionOne.walkHeight_of_le_one p.1 _ hu.2.le).1,
      ← hw.1, crossingLine]
    convert mem_slab_inn p.1 (c := 3 / 4 * (1 - u)) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      using 1
    ring
  | cons p P ih =>
    obtain ⟨w, rfl⟩ := hP
    obtain ⟨-, hP'⟩ := hPw
    obtain ⟨-, hw'⟩ := hw
    change Walk _ (P ++ w) b at hw'
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
    cases hlw : P ++ w with
    | nil =>
      obtain ⟨rfl, rfl⟩ : P = [] ∧ w = [] := List.append_eq_nil_iff.1 hlw
      obtain rfl : p.1.out = m := hP'
      simp only [List.length_nil, Nat.cast_zero, zero_add] at hu
      simp only [List.append_nil, List.map_cons, List.map_nil, walkHeight,
        crossingLine]
      convert mem_slab_out p.1 (c := 3 / 4 * (u - 1)) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        using 1
      ring
    | cons q r =>
      rw [List.cons_append, hlw] at hl ⊢
      rw [hlw] at hw'
      cases P with
      | nil =>
        obtain rfl : p.1.out = m := hP'
        simp only [List.length_nil, Nat.cast_zero, zero_add] at hu
        obtain ⟨c, hc, e⟩ := exists_walkHeight_blend (p := p.1) (q := q.1) hw'.1
          (r.map Prod.fst) (u := u) ⟨hu.1, by linarith [hu.2]⟩
        rw [List.map_cons, List.map_cons, e]
        exact mem_slab_out p.1 hc
      | cons q' P =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu ih
        rw [List.map_cons, List.map_cons, (CobordismLow.DimensionOne.walkHeight_of_two_le p.1 q.1
          _ (by linarith [hu.1, P.length.cast_nonneg (α := ℝ)])).1, ← List.map_cons]
        exact ih hw' (by simp) (hlw ▸ List.prefix_append _ _) hP'
          ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-! ### Walls -/

/-- The crossings with the levels moved up by one, between an added first and last level. -/
def raisedMarks (l : List (Crossing k α)) : List (Crossing (k + 2) α) :=
  l.map fun p ↦ ((p.1.1.castSucc.succ, p.1.2), p.2)

/-- The raised walk goes between the raised slabs. -/
theorem walk_raisedMarks {a b : ℕ} {l : List (Crossing k α)} (h : Walk a l b) :
    Walk (a + 1) (raisedMarks l) (b + 1) := by
  induction l generalizing a with
  | nil => simpa [raisedMarks] using h
  | cons p l ih =>
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, ?_⟩
    · cases hb : p.1.2 <;> simp [Mark.inn, hb]
    · convert ih h using 1
      · cases hb : p.1.2 <;> simp [Mark.out, hb]
      · rfl

/-- The raised walk is made of steps inside. -/
theorem isChain_raisedMarks {a b : ℕ} {l : List (Crossing k α)} (h : Walk a l b) :
    ((raisedMarks l).map Prod.fst).IsChain IsStep := by
  refine CobordismLow.DimensionOne.isChain_of_walk (walk_raisedMarks h) fun x hx ↦ ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 (List.dropLast_subset _ hx)
  obtain ⟨⟨⟨i, hi⟩, s⟩, x⟩ := p
  cases s <;> simp [Mark.out, IsEnd] <;> omega

variable (l : List (Crossing k α)) (s : ℕ)

/-- The height of the wall of a walk `l` that ends in the slab `s`, in dependence on the first
time. -/
def wallHeight (t : ℝ) : ℝ :=
  if l = [] then k + 1 / 2 - s
  else k + 1 - walkHeight ((raisedMarks l).map Prod.fst) (l.length + 1 / 2 - t)

/-- The height is smooth. -/
theorem contDiff_wallHeight : ContDiff ℝ ∞ (wallHeight l s) := by
  unfold wallHeight
  split_ifs
  · exact contDiff_const
  · exact contDiff_const.sub ((CobordismLow.DimensionOne.contDiff_walkHeight _).comp (by fun_prop))

variable {l s}

/-- **Near an integer the height is in the slab to which the crossings beyond lead.** -/
theorem wallHeight_mem_Ioo {b m : ℕ} {P Q : List (Crossing k α)} (hP : Walk b P m)
    (hQ : Walk m Q s) {t : ℝ} (ht : |t - Q.length| < 1 / 2) :
    wallHeight (P ++ Q) s t ∈ Ioo ((k : ℝ) - m) (k - m + 1) := by
  obtain ⟨ht₁, ht₂⟩ := abs_lt.1 ht
  rw [wallHeight]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
    obtain rfl : m = s := hQ
    constructor <;> linarith
  · have hmem := walkHeight_mem_slab (l := raisedMarks (P ++ Q)) (P := raisedMarks P)
      (walk_raisedMarks (walk_append.2 ⟨m, hP, hQ⟩))
      (by simpa [raisedMarks, ← imp_false] using h)
      (by simp [raisedMarks, List.map_append]) (walk_raisedMarks hP)
      (u := (P ++ Q).length + 1 / 2 - t)
      (by constructor <;> simp [raisedMarks] <;> linarith)
    obtain ⟨h₁, h₂⟩ := hmem
    push_cast at h₁ h₂
    constructor <;> linarith

/-- **At the crossings the height is their level and goes in their direction.** -/
theorem wallHeight_crossing (P : List (Crossing k α)) (p : Crossing k α) (Q : List (Crossing k α)) :
    wallHeight (P ++ p :: Q) s (Q.length + 1 / 2) = k - (p.1.1 : ℕ) ∧
      deriv (wallHeight (P ++ p :: Q) s) (Q.length + 1 / 2) = 3 / 4 * markDir p.1 := by
  set l := P ++ p :: Q
  have hl : l ≠ [] := by simp [l]
  have hr : P.length < ((raisedMarks l).map Prod.fst).length := by simp [raisedMarks, l]
  obtain ⟨hv, hd⟩ := CobordismLow.DimensionOne.walkHeight_natCast _ P.length hr
  have he : ((raisedMarks l).map Prod.fst)[P.length] = (p.1.1.castSucc.succ, p.1.2) := by
    simp [raisedMarks, l]
  rw [he] at hv hd
  have hu : (l.length : ℝ) + 1 / 2 - (Q.length + 1 / 2) = P.length + 1 := by
    simp [l]
    ring
  have hfun : wallHeight l s = fun t ↦
      k + 1 - walkHeight ((raisedMarks l).map Prod.fst) (l.length + 1 / 2 - t) :=
    funext fun t ↦ if_neg hl
  constructor
  · rw [hfun]
    simp only [hu, hv, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  · rw [hfun, deriv_const_sub, deriv_comp_const_sub, neg_neg, hu, hd]
    rfl

/-- Near the levels the height is regular. -/
theorem deriv_wallHeight_ne_zero {b : ℕ} (hw : Walk b l s) (hs : IsEnd k s) {t : ℝ}
    (j : Fin (k + 1)) (h : |wallHeight l s t - (j : ℕ)| ≤ 1 / 4) :
    deriv (wallHeight l s) t ≠ 0 := by
  by_cases hl : l = []
  · exfalso
    rw [wallHeight, if_pos hl, abs_le] at h
    have hj : ((j : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Fin.is_le j)
    rcases hs with rfl | rfl <;> push_cast at h <;>
      linarith [(j : ℕ).cast_nonneg (α := ℝ)]
  · have hfun : wallHeight l s = fun t ↦
        k + 1 - walkHeight ((raisedMarks l).map Prod.fst) (l.length + 1 / 2 - t) :=
      funext fun t ↦ if_neg hl
    rw [hfun, deriv_const_sub, deriv_comp_const_sub, neg_neg]
    refine CobordismLow.DimensionOne.deriv_walkHeight_ne_zero (isChain_raisedMarks hw)
      (by simpa [raisedMarks] using hl) ⟨k - j + 1, by omega⟩ ?_
    rw [hfun, abs_le] at h
    push_cast [Nat.cast_sub (Fin.is_le j)]
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]

/-- Near an integer after crossings that lead to an outer slab there is a radius within which
the height is off the levels by that radius. -/
theorem exists_radius {b : ℕ} (hw : Walk b l s) (N : Finset ℕ)
    (hN : ∀ i ∈ N, ∃ P Q m, l = P ++ Q ∧ Q.length = i ∧ Walk b P m ∧ Walk m Q s ∧ IsEnd k m) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 4), ∀ i ∈ N, ∀ t : ℝ, |t - i| ≤ ε →
      wallHeight l s t ∉ Icc (-ε) (k + ε) := by
  have hev : ∀ i ∈ N, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t : ℝ, |t - i| ≤ ε →
      wallHeight l s t ∉ Icc (-ε) (k + ε) := by
    intro i hi
    obtain ⟨P, Q, m, rfl, rfl, hP, hQ, hm⟩ := hN i hi
    obtain ⟨h₁, h₂⟩ := wallHeight_mem_Ioo hP hQ (t := Q.length) (by norm_num)
    set h := wallHeight (P ++ Q) s
    have hc : Continuous fun z : ℝ × ℝ ↦ (h z.2, z.1) :=
      ((contDiff_wallHeight _ _).continuous.comp continuous_snd).prodMk continuous_fst
    have hout : h Q.length < 0 ∨ (k : ℝ) < h Q.length := by
      rcases hm with rfl | rfl <;> push_cast at h₁ h₂
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have hnhds : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, (Q.length : ℝ)),
        h z.2 < -z.1 ∨ k + z.1 < h z.2 := by
      refine ((isOpen_lt (f := fun z : ℝ × ℝ ↦ h z.2) (g := fun z ↦ -z.1)
        (hc.fst) (by fun_prop)).union (isOpen_lt (f := fun z : ℝ × ℝ ↦ k + z.1)
          (g := fun z ↦ h z.2) (by fun_prop) hc.fst)).mem_nhds ?_
      simpa using hout
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε t ht hmem
    have hz : dist (ε, t) ((0 : ℝ), (Q.length : ℝ)) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hε, lt_of_le_of_lt (ht.trans (le_abs_self ε)) (by simpa using hε)⟩
    rcases hball hz with h' | h'
    · linarith [hmem.1]
    · linarith [hmem.2]
  have hall := (((eventually_all_finset N).2 hev).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨ε, h, hε⟩ := hall.exists
  exact ⟨ε, hε, h⟩

end CobordismProgram.Walls.Planar
