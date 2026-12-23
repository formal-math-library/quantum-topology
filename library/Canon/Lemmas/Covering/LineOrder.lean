/-
Homotopic curves cross the lines over a family of disjoint simple loops in the same order.
-/
import Canon.Lemmas.Covering.LineCrossing
import Canon.Lemmas.Covering.WallFamily

/-!
# The order in which homotopic curves cross the lines over a family of loops

Let `p : E → X` be the quotient covering map of a group action on a simply connected space, and
let `c i` be disjoint simple loops of the Hausdorff space `X`, each with a collar coordinate.
The lines over the loops (`Separation.lines`) are pairwise disjoint walls of `E`, and each has a
side function.

A closed curve of `X` which crosses the loops transversally, so that consecutive crossings are
on different loops, lifts to a line of `E` which crosses every line over the loops at most once
(otherwise it would meet one line at two consecutive crossings).  The main result,
`IsQuotientCoveringMap.exists_int_forall_mem_line_of_periodic_homotopy`, says that the lifts of
two such curves which are joined by the lift of a free homotopy cross the same lines, in the
same order and in the same directions, and have the same number of crossings in a period.

* `IsCoveringMap.eq_of_mem_lines_of_inter_nonempty_of_family`: two lines over loops of the
  family which meet are equal, and lie over the same loop.
-/

open Set Filter Topology Pointwise Separation

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {J : Type*} {c : J → ℝ → X} {s : J → X → ℝ}

omit [TopologicalSpace X] in
/-- A point lies on at most one of the curves of a family of disjoint simple loops. -/
private theorem index_eq (hinj : ∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k)
    {x : X} {i i' : J} (h : x ∈ range (c i)) (h' : x ∈ range (c i')) : i = i' := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨t', ht'⟩ := h'
  exact (hinj i' i t' t ht').1.symm

/-- Two lines over curves of a family of disjoint simple loops which meet are equal, and they
are lines over the same curve. -/
theorem eq_of_mem_lines_of_inter_nonempty_of_family (hp : IsCoveringMap p)
    (hper : ∀ i t, c i (t + 1) = c i t)
    (hinj : ∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k) {i i' : J}
    {L L' : Set E} (hL : L ∈ lines p (c i)) (hL' : L' ∈ lines p (c i'))
    (h : (L ∩ L').Nonempty) : i = i' ∧ L = L' := by
  obtain ⟨e, he, he'⟩ := h
  obtain rfl := index_eq hinj (apply_mem_range_of_mem_lines hL he)
    (apply_mem_range_of_mem_lines hL' he')
  exact ⟨rfl, hp.eq_of_mem_lines_of_inter_nonempty (hper i) (fun t t' h => (hinj i i t t' h).2)
    hL hL' ⟨e, he, he'⟩⟩

/-- Side functions `f L` of all the lines `L` over the curves `c i` of a family, with
neighbourhoods `N L` of the lines in which `f L` is the sign of the collar coordinate `s i`. -/
private def IsSideFamily (p : E → X) (c : J → ℝ → X) (s : J → X → ℝ) (f : Set E → E → ℤˣ)
    (N : Set E → Set E) : Prop :=
  ∀ i, ∀ L ∈ lines p (c i), (∀ x ∉ L, ∀ᶠ y in 𝓝 x, f L y = f L x) ∧ IsOpen (N L) ∧ L ⊆ N L ∧
    (∀ x ∈ N L, s i (p x) = 0 ↔ x ∈ L) ∧ (∀ x ∈ N L, 0 < s i (p x) → f L x = 1) ∧
    ∀ x ∈ N L, s i (p x) < 0 → f L x = -1

/-- The lines over the curves of a family of disjoint simple loops with collar coordinates have
side functions. -/
private theorem exists_isSideFamily [T2Space X] (hp : IsCoveringMap p) [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (hc : ∀ i, Continuous (c i))
    (hper : ∀ i t, c i (t + 1) = c i t)
    (hinj : ∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k)
    {W : J → Set X} (hW : ∀ i, IsOpen (W i)) (hcW : ∀ i, range (c i) ⊆ W i)
    (hs : ∀ i, ContinuousOn (s i) (W i)) (hs0 : ∀ i, ∀ x ∈ W i, s i x = 0 ↔ x ∈ range (c i)) :
    ∃ (f : Set E → E → ℤˣ) (N : Set E → Set E), IsSideFamily p c s f N := by
  have key : ∀ L : Set E, ∃ (f : E → ℤˣ) (N : Set E), ∀ i, L ∈ lines p (c i) →
      (∀ x ∉ L, ∀ᶠ y in 𝓝 x, f y = f x) ∧ IsOpen N ∧ L ⊆ N ∧
      (∀ x ∈ N, s i (p x) = 0 ↔ x ∈ L) ∧ (∀ x ∈ N, 0 < s i (p x) → f x = 1) ∧
      ∀ x ∈ N, s i (p x) < 0 → f x = -1 := by
    intro L
    by_cases h : ∃ i, L ∈ lines p (c i)
    · obtain ⟨i₀, hi₀⟩ := h
      obtain ⟨f, N, hNo, hLN, -, hzero, hf, hfpos, hfneg⟩ :=
        hp.exists_side_function_of_mem_lines (hc i₀) (hper i₀)
          (fun t t' h => (hinj i₀ i₀ t t' h).2) (hW i₀) (hcW i₀) (hs i₀) (hs0 i₀) hi₀
      refine ⟨f, N, fun i hi => ?_⟩
      obtain rfl := (hp.eq_of_mem_lines_of_inter_nonempty_of_family hper hinj hi hi₀
        (by rw [inter_self]; exact nonempty_of_mem_lines hi)).1
      exact ⟨hf, hNo, hLN, hzero, hfpos, hfneg⟩
    · exact ⟨fun _ => 1, ∅, fun i hi => absurd ⟨i, hi⟩ h⟩
  choose f N hfN using key
  exact ⟨f, N, fun i L hL => hfN L i hL⟩

/-- The line `K` of the covering space meets the lines over the curves `c i` exactly at the
times `t k`, `k : ℤ`, at the time `t k` on a line over `c (j k)`, where it passes from the
negative to the positive side of the collar coordinate `s (j k)` if `ε k` is true and from the
positive to the negative side otherwise; consecutive crossings are on different curves. -/
private structure IsCrossingSeq (p : E → X) (c : J → ℝ → X) (s : J → X → ℝ) (K : ℝ → E)
    (t : ℤ → ℝ) (j : ℤ → J) (ε : ℤ → Bool) : Prop where
  continuous : Continuous K
  strictMono : StrictMono t
  mem_iff : ∀ x, p (K x) ∈ ⋃ i, range (c i) ↔ x ∈ range t
  mem : ∀ k, p (K (t k)) ∈ range (c (j k))
  left : ∀ k, ∀ᶠ x in 𝓝[<] (t k), (0 < s (j k) (p (K x)) ↔ ε k = false)
  right : ∀ k, ∀ᶠ x in 𝓝[>] (t k), (0 < s (j k) (p (K x)) ↔ ε k = true)
  ne : ∀ k, j (k + 1) ≠ j k

namespace IsCrossingSeq

variable {K : ℝ → E} {t : ℤ → ℝ} {j : ℤ → J} {ε : ℤ → Bool} {f : Set E → E → ℤˣ}
  {N : Set E → Set E}

omit [TopologicalSpace X] in
/-- A line of a crossing sequence meets a line over one of the curves only at a crossing
time. -/
private theorem exists_eq_of_mem (h : IsCrossingSeq p c s K t j ε) {i : J} {L : Set E}
    (hL : L ∈ lines p (c i)) {x : ℝ} (hx : K x ∈ L) : ∃ l, x = t l := by
  obtain ⟨l, hl⟩ := (h.mem_iff x).1 (mem_iUnion.2 ⟨i, apply_mem_range_of_mem_lines hL hx⟩)
  exact ⟨l, hl.symm⟩

omit [TopologicalSpace X] in
/-- Between two consecutive crossing times a line of a crossing sequence meets no line over
the curves. -/
private theorem notMem_of_mem_Ioo (h : IsCrossingSeq p c s K t j ε) {i : J} {L : Set E}
    (hL : L ∈ lines p (c i)) {k : ℤ} {x : ℝ} (hx : x ∈ Ioo (t k) (t (k + 1))) : K x ∉ L := by
  intro hxL
  obtain ⟨l, rfl⟩ := h.exists_eq_of_mem hL hxL
  have h1 := h.strictMono.lt_iff_lt.1 hx.1
  have h2 := h.strictMono.lt_iff_lt.1 hx.2
  omega

omit [TopologicalSpace X] in
/-- Just before a crossing time the side function of the line which is crossed has the value
given by the direction of the crossing. -/
private theorem eventually_left_eq (h : IsCrossingSeq p c s K t j ε)
    (hside : IsSideFamily p c s f N) {k : ℤ} {L : Set E} (hL : L ∈ lines p (c (j k)))
    (hK : K (t k) ∈ L) : ∀ᶠ x in 𝓝[<] (t k), f L (K x) = if ε k then -1 else 1 := by
  obtain ⟨-, hNo, hLN, hzero, hfpos, hfneg⟩ := hside _ L hL
  have hN : ∀ᶠ x in 𝓝 (t k), K x ∈ N L := h.continuous.continuousAt (hNo.mem_nhds (hLN hK))
  have hIoo : Ioo (t (k - 1)) (t k) ∈ 𝓝[<] (t k) :=
    Ioo_mem_nhdsLT (h.strictMono (by omega))
  filter_upwards [hN.filter_mono nhdsWithin_le_nhds, h.left k, hIoo] with x hxN hx hxI
  have hnot : K x ∉ L := by
    have := h.notMem_of_mem_Ioo hL (k := k - 1) (x := x) (by simpa using hxI)
    exact this
  have hne0 : s (j k) (p (K x)) ≠ 0 := fun h0 => hnot ((hzero _ hxN).1 h0)
  cases hε : ε k
  · simpa using hfpos _ hxN (hx.2 hε)
  · have hnpos : ¬ 0 < s (j k) (p (K x)) := fun hpos => by simpa [hε] using hx.1 hpos
    simpa using hfneg _ hxN (lt_of_le_of_ne (not_lt.1 hnpos) hne0)

omit [TopologicalSpace X] in
/-- Just after a crossing time the side function of the line which is crossed has the value
given by the direction of the crossing. -/
private theorem eventually_right_eq (h : IsCrossingSeq p c s K t j ε)
    (hside : IsSideFamily p c s f N) {k : ℤ} {L : Set E} (hL : L ∈ lines p (c (j k)))
    (hK : K (t k) ∈ L) : ∀ᶠ x in 𝓝[>] (t k), f L (K x) = if ε k then 1 else -1 := by
  obtain ⟨-, hNo, hLN, hzero, hfpos, hfneg⟩ := hside _ L hL
  have hN : ∀ᶠ x in 𝓝 (t k), K x ∈ N L := h.continuous.continuousAt (hNo.mem_nhds (hLN hK))
  have hIoo : Ioo (t k) (t (k + 1)) ∈ 𝓝[>] (t k) :=
    Ioo_mem_nhdsGT (h.strictMono (by omega))
  filter_upwards [hN.filter_mono nhdsWithin_le_nhds, h.right k, hIoo] with x hxN hx hxI
  have hnot : K x ∉ L := h.notMem_of_mem_Ioo hL hxI
  have hne0 : s (j k) (p (K x)) ≠ 0 := fun h0 => hnot ((hzero _ hxN).1 h0)
  cases hε : ε k
  · have hnpos : ¬ 0 < s (j k) (p (K x)) := fun hpos => by simpa [hε] using hx.1 hpos
    simpa using hfneg _ hxN (lt_of_le_of_ne (not_lt.1 hnpos) hne0)
  · simpa using hfpos _ hxN (hx.2 hε)

/-- **A line of a crossing sequence meets no line twice**: the lines on which it is at two
different crossing times are different.  Otherwise it would be on one line at two consecutive
crossing times, and these are on different curves. -/
private theorem ne_of_lt (hp : IsCoveringMap p) (hper : ∀ i t, c i (t + 1) = c i t)
    (hinj : ∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k)
    (h : IsCrossingSeq p c s K t j ε) (hside : IsSideFamily p c s f N) {Λ : ℤ → Set E}
    (hΛ : ∀ k, Λ k ∈ lines p (c (j k))) (hKΛ : ∀ k, K (t k) ∈ Λ k) {a b : ℤ} (hab : a < b) :
    Λ a ≠ Λ b := by
  intro heq
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hab.le)
  have hn0 : 0 < n := by omega
  have hbn : b = a + n := by omega
  -- the walls are all the lines over the curves
  let ι := {L : Set E // ∃ i, L ∈ lines p (c i)}
  have hd : Pairwise (Function.onFun Disjoint fun L : ι => L.1) := by
    intro L₁ L₂ hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨i₁, h₁⟩ := L₁.2
    obtain ⟨i₂, h₂⟩ := L₂.2
    exact hne (Subtype.ext (hp.eq_of_mem_lines_of_inter_nonempty_of_family hper hinj h₁ h₂
      (nonempty_iff_ne_empty.2 hne')).2)
  have htN : StrictMono fun k : ℕ => t (a + k) := fun k k' hk =>
    h.strictMono (by simpa using hk)
  obtain ⟨k, -, hkn, hk⟩ := exists_succ_eq_of_eq (L := fun L : ι => L.1)
    (f := fun L : ι => f L.1) (K := K) (n := n) (t := fun k : ℕ => t (a + k))
    (j := fun k : ℕ => (⟨Λ (a + k), j (a + k), hΛ _⟩ : ι))
    (fun L => (isPathConnected_of_mem_lines L.2.choose_spec).isConnected.isPreconnected) hd
    (fun L => (hside _ L.1 L.2.choose_spec).1) htN h.continuous.continuousOn
    (fun k _ => hKΛ _)
    (by
      rintro x hx L hxL
      obtain ⟨i, hi⟩ := L.2
      obtain ⟨l, rfl⟩ := h.exists_eq_of_mem hi hxL
      have h1 := h.strictMono.le_iff_le.1 hx.1
      have h2 := h.strictMono.le_iff_le.1 hx.2
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l - a by simpa using h1)
      refine ⟨k, ?_, ?_⟩
      · have : l ≤ a + n := by simpa using h2
        omega
      · have : l = a + k := by omega
        rw [this])
    (by
      intro k hk0 hkn
      have e1 : a + ((k - 1 : ℕ) : ℤ) = a + k - 1 := by
        rw [Nat.cast_sub hk0]; push_cast; ring
      have e2 : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by push_cast; ring
      obtain ⟨x, hx, hxI⟩ := ((h.eventually_left_eq hside (hΛ (a + k)) (hKΛ (a + k))).and
        (Ioo_mem_nhdsLT (h.strictMono (show a + k - 1 < a + k by omega)))).exists
      obtain ⟨x', hx', hxI'⟩ := ((h.eventually_right_eq hside (hΛ (a + k)) (hKΛ (a + k))).and
        (Ioo_mem_nhdsGT (h.strictMono (show a + k < a + k + 1 by omega)))).exists
      refine ⟨x, ?_, x', ?_, ?_⟩
      · rw [e1]
        exact hxI
      · rw [e2]
        exact hxI'
      change f (Λ (a + k)) (K x) ≠ f (Λ (a + k)) (K x')
      rw [hx, hx']
      cases ε (a + k) <;> decide)
    hn0 le_rfl (Subtype.ext (by simpa [hbn] using heq))
  -- two consecutive crossings on one line are on one curve
  have hk' : Λ (a + k) = Λ (a + (k + 1 : ℕ)) := congrArg Subtype.val hk
  have e : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by push_cast; ring
  rw [e] at hk'
  have hmem : K (t (a + k + 1)) ∈ Λ (a + k) := hk' ▸ hKΛ (a + k + 1)
  exact h.ne (a + k) (index_eq hinj (h.mem (a + k + 1))
    (apply_mem_range_of_mem_lines (hΛ (a + k)) hmem))

/-- A line of a crossing sequence meets the line on which it is at a crossing time only at
this time. -/
private theorem eq_of_mem (hp : IsCoveringMap p) (hper : ∀ i t, c i (t + 1) = c i t)
    (hinj : ∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k)
    (h : IsCrossingSeq p c s K t j ε) (hside : IsSideFamily p c s f N) {Λ : ℤ → Set E}
    (hΛ : ∀ k, Λ k ∈ lines p (c (j k))) (hKΛ : ∀ k, K (t k) ∈ Λ k) {k : ℤ} {x : ℝ}
    (hx : K x ∈ Λ k) : x = t k := by
  obtain ⟨l, rfl⟩ := h.exists_eq_of_mem (hΛ k) hx
  have hΛeq : Λ l = Λ k :=
    (hp.eq_of_mem_lines_of_inter_nonempty_of_family hper hinj (hΛ l) (hΛ k)
      ⟨_, hKΛ l, hx⟩).2
  rcases lt_trichotomy l k with hlt | rfl | hgt
  · exact absurd hΛeq (ne_of_lt hp hper hinj h hside hΛ hKΛ hlt)
  · rfl
  · exact absurd hΛeq.symm (ne_of_lt hp hper hinj h hside hΛ hKΛ hgt)

/-- Before a crossing time the side function of the line which is crossed has the value given
by the direction of the crossing. -/
private theorem apply_eq_of_lt (hp : IsCoveringMap p) (hper : ∀ i t, c i (t + 1) = c i t)
    (hinj : ∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k)
    (h : IsCrossingSeq p c s K t j ε) (hside : IsSideFamily p c s f N) {Λ : ℤ → Set E}
    (hΛ : ∀ k, Λ k ∈ lines p (c (j k))) (hKΛ : ∀ k, K (t k) ∈ Λ k) {k : ℤ} {x : ℝ}
    (hx : x < t k) : f (Λ k) (K x) = if ε k then -1 else 1 := by
  obtain ⟨y, hy, hyx, hyt⟩ := ((h.eventually_left_eq hside (hΛ k) (hKΛ k)).and
    (Ioo_mem_nhdsLT hx)).exists
  rw [← hy]
  exact eq_of_continuousOn_of_notMem (hside _ _ (hΛ k)).1 hyx.le h.continuous.continuousOn
    fun r hr hrL => absurd (eq_of_mem hp hper hinj h hside hΛ hKΛ hrL)
      (lt_of_le_of_lt hr.2 hyt).ne

/-- After a crossing time the side function of the line which is crossed has the value given
by the direction of the crossing. -/
private theorem apply_eq_of_gt (hp : IsCoveringMap p) (hper : ∀ i t, c i (t + 1) = c i t)
    (hinj : ∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k)
    (h : IsCrossingSeq p c s K t j ε) (hside : IsSideFamily p c s f N) {Λ : ℤ → Set E}
    (hΛ : ∀ k, Λ k ∈ lines p (c (j k))) (hKΛ : ∀ k, K (t k) ∈ Λ k) {k : ℤ} {x : ℝ}
    (hx : t k < x) : f (Λ k) (K x) = if ε k then 1 else -1 := by
  obtain ⟨y, hy, hty, hyx⟩ := ((h.eventually_right_eq hside (hΛ k) (hKΛ k)).and
    (Ioo_mem_nhdsGT hx)).exists
  rw [← hy]
  exact (eq_of_continuousOn_of_notMem (hside _ _ (hΛ k)).1 hyx.le h.continuous.continuousOn
    fun r hr hrL => absurd (eq_of_mem hp hper hinj h hside hΛ hKΛ hrL)
      (lt_of_lt_of_le hty hr.1).ne').symm

end IsCrossingSeq

end IsCoveringMap

namespace IsQuotientCoveringMap

open IsCoveringMap IsCoveringMap.IsCrossingSeq

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} {J : Type*} {c : J → ℝ → X} {s : J → X → ℝ}

/-- Let `H'` be a homotopy of lines which is periodic under an element of the group, between
two lines with crossing sequences.  Every line which the first line crosses is crossed by the
second line, on the same curve and in the same direction. -/
private theorem exists_crossing_of_periodic_homotopy [T2Space X]
    (hp : IsQuotientCoveringMap p G) (hc : ∀ i, Continuous (c i))
    (hper : ∀ i t, c i (t + 1) = c i t)
    (hinj : ∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k)
    {f : Set E → E → ℤˣ} {N : Set E → Set E} (hside : IsSideFamily p c s f N)
    {H' : ℝ × ℝ → E} (hH' : Continuous H') (g : G) (hg : ∀ u t, H' (u, t + 1) = g • H' (u, t))
    {t t' : ℤ → ℝ} {j j' : ℤ → J} {ε ε' : ℤ → Bool}
    (h : IsCrossingSeq p c s (fun x => H' (0, x)) t j ε)
    (h' : IsCrossingSeq p c s (fun x => H' (1, x)) t' j' ε') {Λ Λ' : ℤ → Set E}
    (hΛ : ∀ k, Λ k ∈ lines p (c (j k))) (hKΛ : ∀ k, H' (0, t k) ∈ Λ k)
    (hΛ' : ∀ k, Λ' k ∈ lines p (c (j' k))) (hKΛ' : ∀ k, H' (1, t' k) ∈ Λ' k) (k : ℤ) :
    ∃ l, Λ' l = Λ k ∧ j' l = j k ∧ ε' l = ε k := by
  have cov := hp.isCoveringMap
  have ha : f (Λ k) (H' (0, t k - 1)) = if ε k then -1 else 1 :=
    apply_eq_of_lt cov hper hinj h hside hΛ hKΛ (sub_one_lt (t k))
  have hb : f (Λ k) (H' (0, t k + 1)) = if ε k then 1 else -1 :=
    apply_eq_of_gt cov hper hinj h hside hΛ hKΛ (lt_add_one (t k))
  obtain ⟨⟨τ, hτ⟩, hbot, -⟩ := exists_mem_of_periodic_homotopy g (hside _ _ (hΛ k)).1
    hH'.continuousOn hg (𝓛 := lines p (c (j k))) (fun n => hp.smul_mem_lines (g ^ n) (hΛ k))
    (fun Q hQ => cov.finite_setOf_mem_lines_inter_nonempty (hc _) (hper _)
      (fun t t' h => (hinj _ _ t t' h).2) hQ)
    (a := t k - 1) (b := t k + 1)
    (fun x hx hmem => absurd (eq_of_mem cov hper hinj h hside hΛ hKΛ hmem)
      (lt_of_le_of_lt hx (sub_one_lt (t k))).ne)
    (fun x hx hmem => absurd (eq_of_mem cov hper hinj h hside hΛ hKΛ hmem)
      (lt_of_lt_of_le (lt_add_one (t k)) hx).ne')
    (by rw [ha, hb]; cases ε k <;> decide)
  obtain ⟨l, rfl⟩ := h'.exists_eq_of_mem (hΛ k) hτ
  obtain ⟨hjl, hΛl⟩ := cov.eq_of_mem_lines_of_inter_nonempty_of_family hper hinj (hΛ' l)
    (hΛ k) ⟨_, hKΛ' l, hτ⟩
  refine ⟨l, hΛl, hjl, ?_⟩
  obtain ⟨x, hx1, hx2⟩ := (hbot.and (eventually_lt_atBot (t' l))).exists
  have h1 := apply_eq_of_lt cov hper hinj h' hside hΛ' hKΛ' hx2
  rw [hΛl, hx1, ha] at h1
  cases hε : ε k <;> cases hε' : ε' l <;> simp [hε, hε'] at h1 ⊢

/-- **Homotopic curves cross the same lines in the same order.**  Let `p : E → X` be the
quotient covering map of a group action on a simply connected space, and let `c i` be disjoint
simple loops of the Hausdorff space `X` with collar coordinates `s i`.  Let `H'` be a homotopy
of lines in `E` which is periodic under an element `g` of the group (the lift of a free
homotopy of closed curves of `X`).  Suppose that the line `H' (0, ·)` lies over the loops
exactly at the times `t k`, `k : ℤ`, with `m` of them in every period, that at the time `t k` it
crosses the loop `c (j k)`, from the negative to the positive side of the collar if `ε k` is
true and from the positive to the negative side otherwise, and that consecutive crossings are
on different loops; and suppose the same of the line `H' (1, ·)` with `t'`, `m'`, `j'`, `ε'`.
Then `m' = m`, and there is an integer `k₀` such that for every `k` the `k`-th crossing of the
first line and the `(k + k₀)`-th crossing of the second line are on one line over the loop
`c (j k)`, in the same direction. -/
theorem exists_int_forall_mem_line_of_periodic_homotopy [T2Space X]
    (hp : IsQuotientCoveringMap p G) [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hc : ∀ i, Continuous (c i)) (hper : ∀ i t, c i (t + 1) = c i t)
    (hinj : ∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k)
    {W : J → Set X} (hW : ∀ i, IsOpen (W i)) (hcW : ∀ i, range (c i) ⊆ W i)
    (hs : ∀ i, ContinuousOn (s i) (W i)) (hs0 : ∀ i, ∀ x ∈ W i, s i x = 0 ↔ x ∈ range (c i))
    {H' : ℝ × ℝ → E} (hH' : Continuous H') (g : G) (hg : ∀ u t, H' (u, t + 1) = g • H' (u, t))
    {m m' : ℕ} {t t' : ℤ → ℝ} {j j' : ℤ → J} {ε ε' : ℤ → Bool}
    (ht : StrictMono t) (htm : ∀ k, t (k + m) = t k + 1)
    (hmem_iff : ∀ x, p (H' (0, x)) ∈ ⋃ i, range (c i) ↔ x ∈ range t)
    (hmem : ∀ k, p (H' (0, t k)) ∈ range (c (j k)))
    (hleft : ∀ k, ∀ᶠ x in 𝓝[<] (t k), (0 < s (j k) (p (H' (0, x))) ↔ ε k = false))
    (hright : ∀ k, ∀ᶠ x in 𝓝[>] (t k), (0 < s (j k) (p (H' (0, x))) ↔ ε k = true))
    (hne : ∀ k, j (k + 1) ≠ j k)
    (ht' : StrictMono t') (ht'm : ∀ k, t' (k + m') = t' k + 1)
    (hmem_iff' : ∀ x, p (H' (1, x)) ∈ ⋃ i, range (c i) ↔ x ∈ range t')
    (hmem' : ∀ k, p (H' (1, t' k)) ∈ range (c (j' k)))
    (hleft' : ∀ k, ∀ᶠ x in 𝓝[<] (t' k), (0 < s (j' k) (p (H' (1, x))) ↔ ε' k = false))
    (hright' : ∀ k, ∀ᶠ x in 𝓝[>] (t' k), (0 < s (j' k) (p (H' (1, x))) ↔ ε' k = true))
    (hne' : ∀ k, j' (k + 1) ≠ j' k) :
    m' = m ∧ ∃ k₀ : ℤ, ∀ k, j' (k + k₀) = j k ∧ ε' (k + k₀) = ε k ∧
      ∃ L ∈ lines p (c (j k)), H' (0, t k) ∈ L ∧ H' (1, t' (k + k₀)) ∈ L := by
  have cov := hp.isCoveringMap
  obtain ⟨f, N, hside⟩ := cov.exists_isSideFamily hc hper hinj hW hcW hs hs0
  have h : IsCrossingSeq p c s (fun x => H' (0, x)) t j ε :=
    ⟨hH'.comp (Continuous.prodMk_right 0), ht, hmem_iff, hmem, hleft, hright, hne⟩
  have h' : IsCrossingSeq p c s (fun x => H' (1, x)) t' j' ε' :=
    ⟨hH'.comp (Continuous.prodMk_right 1), ht', hmem_iff', hmem', hleft', hright', hne'⟩
  choose Λ hΛ hKΛ using fun k =>
    cov.exists_mem_lines_of_apply_mem_range (hc (j k)) (hmem k)
  choose Λ' hΛ' hKΛ' using fun k =>
    cov.exists_mem_lines_of_apply_mem_range (hc (j' k)) (hmem' k)
  -- every line crossed by the first line is crossed by the second, and conversely
  have hfwd := exists_crossing_of_periodic_homotopy hp hc hper hinj hside hH' g hg h h' hΛ hKΛ
    hΛ' hKΛ'
  have hbwd := exists_crossing_of_periodic_homotopy hp hc hper hinj hside
    (H' := fun q : ℝ × ℝ => H' (1 - q.1, q.2)) (by fun_prop) g (fun u x => hg (1 - u) x)
    (t := t') (t' := t) (j := j') (j' := j) (ε := ε') (ε' := ε) (by simpa using h')
    (by simpa using h) hΛ' (fun k => by simpa using hKΛ' k) hΛ (fun k => by simpa using hKΛ k)
  choose σ hσΛ hσj hσε using hfwd
  have hΛ'inj : ∀ l l', Λ' l = Λ' l' → l = l' := by
    intro l l' hll
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact IsCrossingSeq.ne_of_lt cov hper hinj h' hside hΛ' hKΛ' hlt hll
    · exact IsCrossingSeq.ne_of_lt cov hper hinj h' hside hΛ' hKΛ' hgt hll.symm
  have hσsurj : ∀ l, ∃ k, σ k = l := by
    intro l
    obtain ⟨k, hk, -, -⟩ := hbwd l
    exact ⟨k, hΛ'inj _ _ ((hσΛ k).trans hk)⟩
  -- the order of the crossings is the same
  have hσmono : StrictMono σ := by
    intro k k₂ hk
    have hne : Λ k ≠ Λ k₂ := IsCrossingSeq.ne_of_lt cov hper hinj h hside hΛ hKΛ hk
    have hdisj : Disjoint (Λ k) (Λ k₂) := by
      rw [disjoint_iff_inter_eq_empty]
      by_contra hne'
      exact hne (cov.eq_of_mem_lines_of_inter_nonempty_of_family hper hinj (hΛ k) (hΛ k₂)
        (nonempty_iff_ne_empty.2 hne')).2
    have hv : f (Λ k₂) (H' (0, t k)) = if ε k₂ then -1 else 1 :=
      apply_eq_of_lt cov hper hinj h hside hΛ hKΛ (ht hk)
    have hconst : f (Λ k₂) (H' (1, t' (σ k))) = f (Λ k₂) (H' (0, t k)) :=
      eq_of_isPreconnected_of_disjoint (hside _ _ (hΛ k₂)).1
        (isPathConnected_of_mem_lines (hΛ k)).isConnected.isPreconnected hdisj
        (by rw [← hσΛ k]; exact hKΛ' (σ k)) (hKΛ k)
    by_contra hnot
    rcases (not_lt.1 hnot).eq_or_lt with heq | hlt
    · exact hne (by rw [← hσΛ k, ← hσΛ k₂, heq])
    · have hafter := apply_eq_of_gt cov hper hinj h' hside hΛ' hKΛ' (ht' hlt)
      rw [hσΛ k₂, hσε k₂, hconst, hv] at hafter
      cases hε : ε k₂ <;> simp [hε] at hafter
  have hσsucc : ∀ k, σ (k + 1) = σ k + 1 := by
    intro k
    have h1 : σ k < σ (k + 1) := hσmono (by omega)
    by_contra hne
    obtain ⟨k', hk'⟩ := hσsurj (σ k + 1)
    have h2 := hσmono.lt_iff_lt.1 (show σ k < σ k' by omega)
    have h3 := hσmono.lt_iff_lt.1 (show σ k' < σ (k + 1) by omega)
    omega
  have hσ : ∀ k, σ k = k + σ 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [hσsucc, ih]; ring
    | pred i ih =>
      have := hσsucc (-i - 1)
      rw [sub_add_cancel, ih] at this
      omega
  -- the numbers of crossings in a period are the same
  have hm : m' = m := by
    have e1 : Λ (0 + m) = g • Λ 0 := by
      refine (cov.eq_of_mem_lines_of_inter_nonempty_of_family hper hinj (hΛ _)
        (hp.smul_mem_lines g (hΛ 0)) ⟨H' (0, t (0 + m)), hKΛ _, ?_⟩).2
      rw [htm, hg]
      exact smul_mem_smul_set (hKΛ 0)
    have e2 : Λ' (σ 0 + m') = g • Λ' (σ 0) := by
      refine (cov.eq_of_mem_lines_of_inter_nonempty_of_family hper hinj (hΛ' _)
        (hp.smul_mem_lines g (hΛ' (σ 0))) ⟨H' (1, t' (σ 0 + m')), hKΛ' _, ?_⟩).2
      rw [ht'm, hg]
      exact smul_mem_smul_set (hKΛ' (σ 0))
    have e3 : Λ' (σ 0 + m') = Λ' (σ (0 + m)) := by rw [e2, hσΛ 0, ← e1, hσΛ]
    have e4 := hΛ'inj _ _ e3
    rw [hσ (0 + m)] at e4
    omega
  refine ⟨hm, σ 0, fun k => ?_⟩
  rw [← hσ k]
  exact ⟨hσj k, hσε k, Λ k, hΛ k, hKΛ k, hσΛ k ▸ hKΛ' (σ k)⟩

end IsQuotientCoveringMap
