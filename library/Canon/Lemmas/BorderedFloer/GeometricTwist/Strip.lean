/-
The strips and the small faces of a twisted code.
-/
import Canon.Lemmas.BorderedFloer.GeometricTwist.Polygons

/-!
# Strips and small faces of a twisted code

The first cells of the strip form a counted triangle from a copy back to its old crossing, with
the label `2` at the extra point; it is the arrow `r → ρ₂ p` of the twist.  When the corner `2` at
the extra point is in the region of the base point, the twisted code has small faces if the old
one has: the first cell is a triangle, the others are squares, and the face of the old corner `3`
loses that corner.

## Main results

* `BorderedFloer.GeometricTwist.TwistSite.strip_mem_countedUnions`: the strip is counted.
* `BorderedFloer.GeometricTwist.TwistSite.hasSmallFaces_twist`: the twisted code has small faces.
-/

noncomputable section

namespace BorderedFloer.GeometricTwist

open Function HeegaardFloer

variable {m g : ℕ}

namespace TwistSite

variable {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {P : Finset (Fin m × ZMod 4)} {n : ℕ} (s : TwistSite p₀ edge low P n)

theorem mem_strip_of_kind {i k : ℕ} (hi : i ≤ n) {d : Fin (m + n) × ZMod 4}
    (h : s.kind d = Sum.inr k) : d ∈ s.strip i ↔ k < i := by
  rw [s.mem_strip_iff hi, h]
  exact ⟨fun ⟨a, ha, e⟩ => Sum.inr_injective e ▸ ha, fun hk => ⟨k, hk, rfl⟩⟩

theorem notMem_strip_of_kind {i : ℕ} (hi : i ≤ n) {d : Fin (m + n) × ZMod 4}
    {e : Fin m × ZMod 4} (h : s.kind d = Sum.inl e) : d ∉ s.strip i := by
  rw [s.mem_strip_iff hi, h]
  simp

/-- Two neighbouring corners, at a crossing on a strip. -/
def pairPattern (f : ZMod 4) (a b : Bool) (j : ZMod 4) : Bool :=
  if j = f then a else if j = f + 1 then b else false

theorem pattern_strip_old {i : ℕ} (hi : i ≤ n) {k : ℕ} (h : k < n) :
    pattern (s.strip i) (old n (s.pt (k + 1))) =
      pairPattern (s.dir (k + 1)) (decide (k + 1 < i)) (decide (k < i)) := by
  funext j
  simp only [pattern, pairPattern]
  rcases eq_add_cases (s.dir (k + 1)) j with rfl | rfl | rfl | rfl
  · rw [if_pos rfl, decide_eq_decide, s.mem_strip_of_kind hi (s.kind_dir h)]
  · rw [if_neg (self_ne_add _ (by decide)).symm, if_pos rfl, decide_eq_decide,
      s.mem_strip_of_kind hi (s.kind_left h.le)]
  all_goals
    rw [if_neg (self_ne_add _ (by decide)).symm, if_neg (add_ne_add_of_ne _ (by decide)),
      decide_eq_false_iff_not]
    refine s.notMem_strip_of_kind hi (s.kind_old_of_ne (s.pt_ne (by omega) h) _ fun _ => ?_)
    rw [s.pos_pt (by omega) h]
    exact ⟨(self_ne_add _ (by decide)).symm, add_ne_add_of_ne _ (by decide)⟩

theorem pattern_strip_copy {i : ℕ} (hi : i ≤ n) {k : ℕ} (h : k < n) :
    pattern (s.strip i) (s.copy (k + 1)) =
      pairPattern (s.dir (k + 1) + 2) (decide (k < i)) (decide (k + 1 < i)) := by
  have e : s.dir (k + 1) + 2 + 1 = s.dir (k + 1) + 3 := by rw [add_assoc]; rfl
  funext j
  simp only [pattern, pairPattern, e]
  rcases eq_add_cases (s.dir (k + 1)) j with rfl | rfl | rfl | rfl
  · rw [if_neg (self_ne_add _ (by decide)), if_neg (self_ne_add _ (by decide)),
      decide_eq_false_iff_not]
    exact s.notMem_strip_of_kind hi (s.kind_copy_of_ne (by omega) h
      (self_ne_add _ (by decide)) (self_ne_add _ (by decide)))
  · rw [if_neg (add_ne_add_of_ne _ (by decide)), if_neg (add_ne_add_of_ne _ (by decide)),
      decide_eq_false_iff_not]
    exact s.notMem_strip_of_kind hi (s.kind_copy_of_ne (by omega) h
      (add_ne_add_of_ne _ (by decide)) (add_ne_add_of_ne _ (by decide)))
  · rw [if_pos rfl, decide_eq_decide, s.mem_strip_of_kind hi (s.kind_copy_two h)]
  · rw [if_neg (add_ne_add_of_ne _ (by decide)), if_pos rfl, decide_eq_decide,
      s.mem_strip_of_kind hi (s.kind_copy_three (by omega) h)]

theorem pattern_strip_off {i : ℕ} (hi : i ≤ n) {p : Fin m} (hp : p ≠ p₀) (hpos : s.pos p = 0) :
    pattern (s.strip i) (old n p) = fun _ => false :=
  funext fun j => decide_eq_false
    (s.notMem_strip_of_kind hi (s.kind_old_of_ne hp j fun h => by omega))

theorem pattern_strip_extra {i : ℕ} (hi0 : 1 ≤ i) (hi : i ≤ n) :
    pattern (s.strip i) (old n p₀) = fun j => decide (j = 2) := by
  funext j
  simp only [pattern, decide_eq_decide]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  · simp only [show (0 : ZMod 4) ≠ 2 from by decide, iff_false]
    refine s.notMem_strip_of_kind hi (e := (p₀, 0)) ?_
    rw [s.kind_old, s.pos_self, if_neg (by simp; decide), if_neg (by simp; decide),
      if_neg (by omega), if_neg (by omega)]
  · simp only [show (1 : ZMod 4) ≠ 2 from by decide, iff_false]
    refine s.notMem_strip_of_kind hi (e := (p₀, 1)) ?_
    rw [s.kind_old, s.pos_self, if_neg (by simp; decide), if_neg (by simp; decide),
      if_neg (by omega), if_neg (by omega)]
  · have := s.kind_dir (Nat.zero_le n)
    rw [s.pt_zero, s.dir_zero] at this
    simp [s.mem_strip_of_kind hi this]
    omega
  · rw [s.mem_strip_of_kind hi s.kind_three]
    simp [show (3 : ZMod 4) ≠ 2 from by decide]
    omega

/-- The kinds of crossings of the twisted code, for the strips. -/
theorem crossing_cases (q : Fin (m + n)) :
    q = old n p₀ ∨ (∃ k, k < n ∧ q = old n (s.pt (k + 1))) ∨
      (∃ k, k < n ∧ q = s.copy (k + 1)) ∨ ∃ p, p ≠ p₀ ∧ s.pos p = 0 ∧ q = old n p := by
  rcases s.eq_old_or_copy q with ⟨p, rfl⟩ | ⟨k, h, h', rfl⟩
  · rcases s.pos_eq_zero_or p with ⟨h0, -⟩ | ⟨h, h', e⟩
    · by_cases hp : p = p₀
      · exact .inl (hp ▸ rfl)
      · exact .inr (.inr (.inr ⟨p, hp, h0, rfl⟩))
    · exact .inr (.inl ⟨s.pos p - 1, by omega, by rw [Nat.sub_add_cancel h, e]⟩)
  · exact .inr (.inr (.inl ⟨k - 1, by omega, by rw [Nat.sub_add_cancel h]⟩))

/-- The Euler sum of a strip. -/
theorem sum_eulerWeight_strip {i : ℕ} (hi0 : 1 ≤ i) (hi : i ≤ n) :
    ∑ q, eulerWeight (pattern (s.strip i) q) = -2 * ((i : ℤ) - 1) := by
  have key : ∀ (f : ZMod 4) (a b : Bool), eulerWeight (pairPattern f a b) =
      if a && b then -1 else 0 := by
    unfold eulerWeight pairPattern
    decide
  have hsum : ∑ k ∈ Finset.range n, (if k + 1 < i then (-1 : ℤ) else 0) = -((i : ℤ) - 1) := by
    rw [← Finset.sum_filter, show (Finset.range n).filter (fun k => k + 1 < i) =
      Finset.range (i - 1) from by ext k; simp; omega]
    simp [Nat.cast_sub hi0]
  have hold : ∀ k, k < n → eulerWeight (pattern (s.strip i) (old n (s.pt (k + 1)))) =
      if k + 1 < i then -1 else 0 := fun k h => by
    rw [s.pattern_strip_old hi h, key]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  have hcopy : ∀ k : Fin n, eulerWeight (pattern (s.strip i) (Fin.natAdd m k)) =
      if k.val + 1 < i then -1 else 0 := fun k => by
    rw [show Fin.natAdd m k = s.copy (k.val + 1) by
      rw [s.copy_eq_natAdd (by omega) k.isLt]; simp, s.pattern_strip_copy hi k.isLt, key]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  have hleft : ∑ p, eulerWeight (pattern (s.strip i) (old n p)) =
      ∑ k ∈ Finset.range n, eulerWeight (pattern (s.strip i) (old n (s.pt (k + 1)))) := by
    rw [← Finset.sum_image (f := fun p => eulerWeight (pattern (s.strip i) (old n p)))
      (g := fun k => s.pt (k + 1)) (s := Finset.range n) fun a ha b hb e => ?_]
    · refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
      by_cases hp0 : p = p₀
      · subst hp0
        rw [s.pattern_strip_extra hi0 hi]
        rfl
      · rcases s.pos_eq_zero_or p with ⟨h0, -⟩ | ⟨h, h', e⟩
        · rw [s.pattern_strip_off hi hp0 h0]
          rfl
        · exact absurd (Finset.mem_image.2
            ⟨s.pos p - 1, Finset.mem_range.2 (by omega), by rw [Nat.sub_add_cancel h, e]⟩) hp
    · simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      have := s.pt_injOn (Set.mem_Iic.2 (by omega : a + 1 ≤ n))
        (Set.mem_Iic.2 (by omega : b + 1 ≤ n)) e
      omega
  rw [Fin.sum_univ_add, show (∑ p : Fin m, eulerWeight (pattern (s.strip i) (Fin.castAdd n p))) =
    ∑ p, eulerWeight (pattern (s.strip i) (old n p)) from rfl, hleft,
    Finset.sum_congr rfl fun k hk => hold k (Finset.mem_range.1 hk),
    Finset.sum_congr rfl fun k _ => hcopy k, Fin.sum_univ_eq_sum_range
      (fun k => if k + 1 < i then (-1 : ℤ) else 0), hsum]
  ring

/-- The strip is connected. -/
theorem isFacewiseConnected_strip {i : ℕ} (hi0 : 1 ≤ i) (hi : i ≤ n) :
    IsFacewiseConnected s.twistEdge (s.strip i) := by
  refine ⟨⟨_, (s.mem_strip_of_kind hi (s.kind_dir (Nat.zero_le n))).2 (by omega)⟩,
    fun U ⟨hsub, hN, hF⟩ hne => ?_⟩
  have hS : s.restrictSet U ⊆ ∅ := fun d hd =>
    (s.cornerImage_mem_twistSet (by simp) d).1 (hsub (Finset.mem_filter.1 hd).2)
  have hU : U = s.twistSet ∅ (s.cellsOf U) := by
    conv_lhs => rw [s.eq_twistSet hF, Finset.subset_empty.1 hS]
  have hmem : ∀ {k}, k < n → ((old n (s.pt k), s.dir k) ∈ U ↔ k ∈ s.cellsOf U) ∧
      ((old n (s.pt (k + 1)), s.dir (k + 1) + 1) ∈ U ↔ k ∈ s.cellsOf U) := fun {k} hk => by
    obtain ⟨h0, h1, -⟩ := s.cell_mem_iff hF hk
    simp [cellsOf, hk, h0, h1]
  have hK : s.cellsOf U ⊆ Finset.range i := fun k hk => by
    have hkn : k < n := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    have := hsub ((hmem hkn).1.2 hk)
    rw [s.mem_strip_of_kind hi (s.kind_dir hkn.le)] at this
    exact Finset.mem_range.2 this
  have hstep : ∀ k, k + 1 < i → (k ∈ s.cellsOf U ↔ k + 1 ∈ s.cellsOf U) := fun k hk => by
    have hl : (old n (s.pt (k + 1)), s.dir (k + 1) + 1) ∈ s.strip i :=
      (s.mem_strip_of_kind hi (s.kind_left (by omega))).2 (by omega)
    have hr : (old n (s.pt (k + 1)), s.dir (k + 1)) ∈ s.strip i :=
      (s.mem_strip_of_kind hi (s.kind_dir (by omega))).2 hk
    rw [← (hmem (k := k) (by omega)).2, ← (hmem (k := k + 1) (by omega)).1]
    exact ⟨fun h => hN _ hr (.inl h), fun h => hN _ hl (.inr (by simpa using h))⟩
  obtain ⟨a, ha⟩ : (s.cellsOf U).Nonempty := by
    refine Finset.nonempty_iff_ne_empty.2 fun e => ?_
    obtain ⟨d, hd⟩ := hne
    rw [hU, e, mem_twistSet] at hd
    revert hd
    cases s.kind d with
    | inl e => simp [InTwistSet]
    | inr k => simp [InTwistSet]
  have hzero : ∀ k, k < i → (k ∈ s.cellsOf U ↔ 0 ∈ s.cellsOf U) := fun k hk => by
    induction k with
    | zero => rfl
    | succ k ih => rw [← hstep k hk, ih (by omega)]
  have h0 : 0 ∈ s.cellsOf U := (hzero a (Finset.mem_range.1 (hK ha))).1 ha
  rw [hU, hK.antisymm fun k hk => (hzero k (Finset.mem_range.1 hk)).2 h0]
  rfl

/-- The number of cells of a strip. -/
theorem card_image_faceOf_strip {i : ℕ} (hi : i ≤ n) :
    ((s.strip i).image (faceOf s.twistEdge)).card = i := by
  rw [show (s.strip i).image (faceOf s.twistEdge) =
      (Finset.range i).image fun k => s.twistSet ∅ {k} from ?_,
    Finset.card_image_of_injOn, Finset.card_range]
  · intro a ha b hb e
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have := congrArg s.cellsOf e
    simp only at this
    rw [s.cellsOf_twistSet ∅ (K := {a}) (by simp; omega),
      s.cellsOf_twistSet ∅ (K := {b}) (by simp; omega)] at this
    simpa using this
  · ext F
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨d, hd, e⟩ => ?_, fun ⟨k, hk, e⟩ => ?_⟩
    · obtain ⟨k, hk, hd⟩ := (s.mem_strip_iff hi).1 hd
      exact ⟨k, hk, by rw [← e, s.faceOf_cell (by omega) hd]⟩
    · exact ⟨_, (s.mem_strip_of_kind hi (s.kind_dir (by omega))).2 hk,
        by rw [s.faceOf_cell (by omega) (s.kind_dir (by omega)), e]⟩

variable {up : Fin m → Fin (g + 1)} {x : Finset (Fin m)}

/-- **The strip is counted** from a copy to its crossing. -/
theorem strip_mem_countedUnions (hx : IsBorderedGenerator p₀ low up x) {i : ℕ} (hi0 : 1 ≤ i)
    (hi : i ≤ n) (hix : s.pt i ∈ x) :
    s.strip i ∈ countedUnions (old n p₀) s.twistEdge s.twistBase
      (x.image (s.mainCrossing true)) (x.image (s.mainCrossing false)) := by
  have hclosed := s.faceNext_mem_strip i
  have hempty : ∀ d, faceNext edge d ∈ (∅ : Finset (Fin m × ZMod 4)) ↔
      d ∈ (∅ : Finset (Fin m × ZMod 4)) := by simp
  rw [mem_countedUnions]
  refine ⟨hclosed, (s.disjoint_twistBase_iff hempty _).2 (Finset.disjoint_empty_left _), ?_⟩
  have key : ∀ f : ZMod 4, ∀ a b : Bool, IsSurfacePattern (pairPattern f a b) ∧
      patternCount (pairPattern f a b) ≠ 3 ∧ patternCount (pairPattern f a b) ≠ 4 ∧
        (patternCount (pairPattern f a b) = 1 ↔ a ≠ b) := by
    unfold IsSurfacePattern patternCount pairPattern
    decide
  have hlocal : ∀ q, IsSurfacePattern (pattern (s.strip i) q) ∧
      cornerCount (s.strip i) q ≠ 3 ∧ cornerCount (s.strip i) q ≠ 4 := fun q => by
    simp only [cornerCount_eq_patternCount]
    rcases s.crossing_cases q with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨p, hp, h0, rfl⟩
    · rw [s.pattern_strip_extra hi0 hi]
      decide
    · rw [s.pattern_strip_old hi hk]
      exact ⟨(key _ _ _).1, (key _ _ _).2.1, (key _ _ _).2.2.1⟩
    · rw [s.pattern_strip_copy hi hk]
      exact ⟨(key _ _ _).1, (key _ _ _).2.1, (key _ _ _).2.2.1⟩
    · rw [s.pattern_strip_off hi hp h0]
      decide
  have hxk : ∀ {k}, k < n → (s.pt (k + 1) ∈ x ↔ k + 1 = i) := fun {k} hk =>
    ⟨fun h => s.eq_of_pt_mem hx (by omega) hk hi0 hi h hix, fun e => e ▸ hix⟩
  have hdisc : IsEmbeddedDisc s.twistEdge (s.strip i) := by
    rw [isEmbeddedDisc_iff s.twistEdge_twistEdge hclosed, s.card_image_faceOf_strip hi,
      s.sum_eulerWeight_strip hi0 hi]
    exact ⟨by ring, fun q => (hlocal q).1, s.isFacewiseConnected_strip hi0 hi⟩
  have hextra : cornerCount (s.strip i) (old n p₀) = 1 := by
    rw [cornerCount_eq_patternCount, s.pattern_strip_extra hi0 hi]
    rfl
  refine ⟨fun q hq => ?_, fun q _ => (hlocal q).2.1, fun q _ => (hlocal q).2.2, hdisc, ?_, ?_⟩
  · have hv : ∀ j, (if (q, j) ∈ s.strip i then (1 : ℤ) else 0) =
        if pattern (s.strip i) q j then 1 else 0 := fun j => by simp [pattern]
    rw [hv, hv, hv, hv]
    have halt : ∀ f : ZMod 4, (f = 0 ∨ f = 2) → ∀ a b : Bool,
        (if pairPattern f a b 1 then (1 : ℤ) else 0) + (if pairPattern f a b 3 then 1 else 0) -
          (if pairPattern f a b 0 then 1 else 0) - (if pairPattern f a b 2 then 1 else 0) =
        (if b then 1 else 0) - if a then 1 else 0 := by
      unfold pairPattern
      decide
    rcases s.crossing_cases q with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨p, hp, h0, rfl⟩
    · exact absurd rfl hq
    · rw [(s.pt_mem_image_iff (x := x) (north := false) (by omega) hk).1.trans (and_iff_right rfl)
        |> fun h => if_congr h rfl rfl]
      rw [if_neg (c := old n (s.pt (k + 1)) ∈ x.image (s.mainCrossing true)) fun h => by
        simpa using ((s.pt_mem_image_iff (x := x) (north := true) (by omega) hk).1.1 h).1,
        s.pattern_strip_old hi hk, if_congr (hxk hk) rfl rfl]
      rw [halt _ (s.dir_eq (k + 1) hk)]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    · rw [if_neg (c := s.copy (k + 1) ∈ x.image (s.mainCrossing false)) fun h => by
        simpa using ((s.pt_mem_image_iff (x := x) (north := false) (by omega) hk).2.1 h).1,
        if_congr (((s.pt_mem_image_iff (x := x) (north := true) (by omega) hk).2.trans
          (and_iff_right rfl)).trans (hxk hk)) rfl rfl, s.pattern_strip_copy hi hk]
      rw [halt _ ((s.dir_eq (k + 1) hk).symm.imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl)]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    · have e : ∀ north, s.mainCrossing north p = old n p := fun north => by
        simp [s.mainCrossing_eq, h0]
      rw [← e false, if_congr s.mem_image_mainCrossing_iff rfl rfl, e false, ← e true,
        if_congr s.mem_image_mainCrossing_iff rfl rfl, e true, s.pattern_strip_off hi hp h0]
      simp
  · have := congrFun (s.pattern_strip_extra hi0 hi) 0
    simp only [pattern, decide_eq_decide] at this
    simp [this]
    decide
  · rw [if_neg (by omega)]
    refine Finset.card_eq_two.2 ⟨old n (s.pt i), s.copy i, (s.copy_ne_old hi0 hi _).symm, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, cornerCount_eq_patternCount]
    constructor
    · rintro ⟨hq, hone⟩
      rcases s.crossing_cases q with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨p, hp, h0, rfl⟩
      · exact absurd rfl hq
      · rw [s.pattern_strip_old hi hk, (key _ _ _).2.2.2] at hone
        have : k + 1 = i := by by_contra hne; exact hone (decide_eq_decide.2 (by omega))
        exact .inl (this ▸ rfl)
      · rw [s.pattern_strip_copy hi hk, (key _ _ _).2.2.2] at hone
        have : k + 1 = i := by by_contra hne; exact hone (decide_eq_decide.2 (by omega))
        exact .inr (this ▸ rfl)
      · rw [s.pattern_strip_off hi hp h0] at hone
        exact absurd hone (by decide)
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rintro (rfl | rfl)
      · refine ⟨fun e => s.pt_ne hi0 hi (old_injective n e), ?_⟩
        rw [s.pattern_strip_old hi (by omega), (key _ _ _).2.2.2]
        simp
      · refine ⟨s.copy_ne_old hi0 hi p₀, ?_⟩
        rw [s.pattern_strip_copy hi (by omega), (key _ _ _).2.2.2]
        simp

/-! ### Small faces -/

theorem twistSet_empty_eq_image {f : Finset (Fin m × ZMod 4)}
    (hf : ∀ d, faceNext edge d ∈ f ↔ d ∈ f) (h2 : (p₀, 2) ∉ f) :
    s.twistSet f ∅ = (f.erase (p₀, 3)).image s.cornerImage := by
  ext d
  rw [Finset.mem_image]
  constructor
  · intro hd
    rcases s.kind_cases d with ⟨e, he, hd'⟩ | ⟨k, hk, he, -⟩
    · refine ⟨e, Finset.mem_erase.2 ⟨?_, (s.mem_twistSet_of_kind_eq_inl he).1 hd⟩, hd'⟩
      rintro rfl
      rw [← hd', s.cornerImage_three] at he
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [s.copy_zero, s.fwd_zero, s.kind_three] at he
        exact Sum.inr_ne_inl he
      · rw [s.fwd_of_pos hn, s.kind_copy_of_ne hn le_rfl (self_ne_add _ (by decide))
          (self_ne_add _ (by decide))] at he
        exact s.pt_ne_extra hn le_rfl _ _ (Sum.inl_injective he)
    · rw [s.mem_twistSet_of_kind_eq_inr he] at hd
      split_ifs at hd <;> simp_all
  · rintro ⟨e, he, rfl⟩
    exact (s.cornerImage_mem_twistSet hf e).2 (Finset.mem_erase.1 he).2

theorem cornerImage_fst_eq_extra_iff {e : Fin m × ZMod 4} (h3 : e ≠ (p₀, 3)) :
    (s.cornerImage e).1 = old n p₀ ↔ e.1 = p₀ := by
  by_cases h2 : e = (p₀, 2)
  · simp [h2, s.cornerImage_two]
  rw [cornerImage, if_neg h2, if_neg h3]
  split_ifs with h
  · rcases s.pos_eq_zero_or e.1 with h0 | ⟨h1, h1', e'⟩
    · omega
    · exact iff_of_false (s.copy_ne_old h1 h1' p₀) (e' ▸ s.pt_ne h1 h1')
  · simp

/-- **The twisted code has small faces.** -/
theorem hasSmallFaces_twist (h2P : (p₀, 2) ∈ P) (hsmall : HasSmallFaces p₀ edge P) :
    HasSmallFaces (old n p₀) s.twistEdge s.twistBase := by
  intro d hd
  rcases s.kind_cases d with ⟨e, he, rfl⟩ | ⟨k, hk, he, -⟩
  · rw [twistBase, s.mem_twistSet_of_kind_eq_inl he] at hd
    have h0 := hsmall e hd
    have hf := faceNext_mem_faceOf s.edge_edge e
    have h2 : (p₀, 2) ∉ faceOf edge e := fun h =>
      hd (faceOf_subset s.edge_edge s.faceNext_mem_iff h2P
        ((mem_faceOf_comm s.edge_edge).1 h))
    set f := faceOf edge e
    rw [s.faceOf_cornerImage, s.twistSet_empty_eq_image hf h2]
    have hinj : Set.InjOn s.cornerImage ↑(f.erase (p₀, 3)) := fun a ha b hb e' => by
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha hb
      have := congrArg s.kind e'
      rw [s.kind_cornerImage (fun h => h2 (h ▸ ha.1)) ha.2,
        s.kind_cornerImage (fun h => h2 (h ▸ hb.1)) hb.2] at this
      exact Sum.inl_injective this
    have hfilter : (((f.erase (p₀, 3)).image s.cornerImage).filter fun q => q.1 = old n p₀).card =
        ((f.erase (p₀, 3)).filter fun q => q.1 = p₀).card := by
      rw [Finset.filter_image, Finset.card_image_of_injOn
        (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
      refine congrArg Finset.card (Finset.filter_congr fun q hq => ?_)
      exact s.cornerImage_fst_eq_extra_iff (Finset.mem_erase.1 hq).1
    have hmem : old n p₀ ∈ ((f.erase (p₀, 3)).image s.cornerImage).image Prod.fst ↔
        p₀ ∈ (f.erase (p₀, 3)).image Prod.fst := by
      simp only [Finset.mem_image, exists_exists_and_eq_and]
      exact exists_congr fun q => and_congr_right fun hq =>
        s.cornerImage_fst_eq_extra_iff (Finset.mem_erase.1 hq).1
    rw [if_congr hmem rfl rfl, Finset.card_image_of_injOn hinj, hfilter]
    by_cases h3 : (p₀, 3) ∈ f
    · rw [if_pos (Finset.mem_image.2 ⟨_, h3, rfl⟩)] at h0
      rw [if_neg, Finset.card_erase_of_mem h3, h0.1]
      · exact Or.inl rfl
      · intro h
        obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 h
        obtain ⟨hne, hqf⟩ := Finset.mem_erase.1 hq
        exact hne (Finset.card_le_one.1 h0.2.le q (Finset.mem_filter.2 ⟨hqf, hq'⟩) _
          (Finset.mem_filter.2 ⟨h3, rfl⟩))
    · rw [Finset.erase_eq_of_notMem h3]
      exact h0
  · rcases hk.eq_or_lt with rfl | hk
    · exact absurd ((s.mem_twistSet_of_kind_eq_inr he).2 (by simpa using h2P)) hd
    rw [s.faceOf_cell hk he]
    have hcell : s.twistSet ∅ {k} = {(old n (s.pt k), s.dir k),
        (old n (s.pt (k + 1)), s.dir (k + 1) + 1), (s.copy (k + 1), s.dir (k + 1) + 2),
        (s.copy k, s.fwd k - 1)} := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hq
        rcases s.kind_cases q with ⟨e, hq', -⟩ | ⟨a, ha, hq', hd'⟩
        · simp [s.mem_twistSet_of_kind_eq_inl hq'] at hq
        rw [s.mem_twistSet_of_kind_eq_inr hq'] at hq
        split_ifs at hq with han
        · obtain rfl := Finset.mem_singleton.1 hq
          tauto
        · simp at hq
      · rintro (rfl | rfl | rfl | rfl)
        · simp [s.mem_twistSet_of_kind_eq_inr (s.kind_dir hk.le), hk]
        · simp [s.mem_twistSet_of_kind_eq_inr (s.kind_left hk.le), hk]
        · simp [s.mem_twistSet_of_kind_eq_inr (s.kind_copy_two hk), hk]
        · simp [s.mem_twistSet_of_kind_eq_inr (s.kind_fwd hk.le), hk]
    rw [hcell]
    have hb : s.copy (k + 1) ≠ old n p₀ := s.copy_ne_old (by omega) hk _
    have hc : old n (s.pt (k + 1)) ≠ old n p₀ := fun e =>
      s.pt_ne (by omega) hk (old_injective n e)
    have hbc : s.copy (k + 1) ≠ old n (s.pt (k + 1)) := s.copy_ne_old (by omega) hk _
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [s.pt_zero, s.dir_zero, s.copy_zero, s.fwd_zero, show (3 : ZMod 4) - 1 = 2 from rfl,
        if_pos (by simp)]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_mem (by simp)]
        exact Finset.card_eq_three.2 ⟨_, _, _, by simp [hbc.symm], by simp [hc], by simp [hb],
          rfl⟩
      · rw [Finset.card_eq_one]
        refine ⟨(old n p₀, 2), ?_⟩
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h, h'⟩ => by rcases h with rfl | rfl | rfl | rfl <;> simp_all,
          fun h => by subst h; simp⟩
    · have ha : old n (s.pt k) ≠ old n p₀ := fun e => s.pt_ne hk0 hk.le (old_injective n e)
      have hd' : s.copy k ≠ old n p₀ := s.copy_ne_old hk0 hk.le _
      have hneq : s.pt k ≠ s.pt (k + 1) := fun e => by
        have := s.pt_injOn (Set.mem_Iic.2 hk.le) (Set.mem_Iic.2 hk) e
        omega
      have hneq' : s.copy k ≠ s.copy (k + 1) := fun e => by
        have := s.copy_injOn ⟨hk0, hk.le⟩ ⟨by omega, hk⟩ e
        omega
      rw [if_neg (by simp [ha.symm, hb.symm, hc.symm, hd'.symm])]
      refine .inr ?_
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun e => hneq'.symm (congrArg Prod.fst e)
      · simp [(hbc).symm, (s.copy_ne_old hk0 hk.le (s.pt (k + 1))).symm]
      · simp [hneq, (s.copy_ne_old (by omega : 1 ≤ k + 1) hk (s.pt k)).symm,
          (s.copy_ne_old hk0 hk.le (s.pt k)).symm]

end TwistSite

end BorderedFloer.GeometricTwist
