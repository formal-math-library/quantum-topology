import Canon.Skein.Spider.TemperleyLieb

/-!
# The arcs of a Temperley–Lieb composite

The composite of two crossingless matchings is a power of the loop value times one crossingless
matching. This file says which points that matching joins: the ends of the strands that are seen
when the two matchings are drawn side by side and the stitched points are identified.
-/

open Spider Spider.CrossinglessMatching

namespace ComplementaryLemmas.ClaspedBasis

variable {n n' k : ℕ}

/-- The boundary points `u` and `v` are the two ends of an arc of the matching `m`. -/
def Joins (m : CrossinglessMatching n) (u v : ℕ) : Prop :=
  ∃ hu : u < n, (m.partner ⟨u, hu⟩ : ℕ) = v

/-- Every point is joined to its partner. -/
theorem joins_partner (m : CrossinglessMatching n) (i : Fin n) : Joins m i (m.partner i) :=
  ⟨i.isLt, rfl⟩

/-- The first end of an arc is a boundary point. -/
theorem Joins.lt_left {m : CrossinglessMatching n} {u v : ℕ} (h : Joins m u v) : u < n := h.1

/-- An arc may be read from either end. -/
theorem Joins.symm {m : CrossinglessMatching n} {u v : ℕ} (h : Joins m u v) : Joins m v u := by
  obtain ⟨hu, rfl⟩ := h
  exact ⟨(m.partner _).isLt, congrArg Fin.val (m.involutive ⟨u, hu⟩)⟩

/-- The second end of an arc is a boundary point. -/
theorem Joins.lt_right {m : CrossinglessMatching n} {u v : ℕ} (h : Joins m u v) : v < n :=
  h.symm.1

/-- A point lies on one arc only. -/
theorem Joins.unique {m : CrossinglessMatching n} {u v w : ℕ} (h : Joins m u v)
    (h' : Joins m u w) : v = w :=
  h.2.symm.trans h'.2

/-- The two ends of an arc are different. -/
theorem Joins.ne {m : CrossinglessMatching n} {u v : ℕ} (h : Joins m u v) : u ≠ v := by
  obtain ⟨hu, rfl⟩ := h
  exact fun e => m.ne_self ⟨u, hu⟩ (Fin.ext e.symm)

/-- Two matchings with the same arcs are equal. -/
theorem ext_joins {m m' : CrossinglessMatching n} (h : ∀ u v, Joins m u v → Joins m' u v) :
    m = m' :=
  CrossinglessMatching.ext (funext fun i =>
    Fin.ext ((joins_partner m' i).unique (h _ _ (joins_partner m i))).symm)

/-- Reading the number of points in another form does not change the arcs. -/
theorem joins_cast (h : n = n') (m : CrossinglessMatching n) (u v : ℕ) :
    Joins (m.cast h) u v ↔ Joins m u v := by
  subst h; rfl

/-- Rotation moves both ends of an arc. -/
theorem Joins.rotate_iterate {m : CrossinglessMatching n} {u v : ℕ} (h : Joins m u v) (r : ℕ) :
    Joins (rotate^[r] m) ((u + r) % n) ((v + r) % n) := by
  induction r with
  | zero =>
    rwa [add_zero, add_zero, Nat.mod_eq_of_lt h.lt_left, Nat.mod_eq_of_lt h.lt_right]
  | succ r ih =>
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) h.lt_left
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hval (i : Fin (n + 1)) : (finRotate (n + 1) i : ℕ) = ((i : ℕ) + 1) % (n + 1) := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [Function.iterate_succ_apply']
    obtain ⟨hu, hv⟩ := ih
    refine ⟨Nat.mod_lt _ hn, ?_⟩
    have e : (⟨(u + (r + 1)) % (n + 1), Nat.mod_lt _ hn⟩ : Fin (n + 1)) =
        finRotate (n + 1) ⟨(u + r) % (n + 1), hu⟩ :=
      Fin.ext (by rw [hval, Nat.mod_add_mod, add_assoc])
    have h' (x : CrossinglessMatching (n + 1)) (i : Fin (n + 1)) :
        x.rotate.partner (finRotate (n + 1) i) = finRotate (n + 1) (x.partner i) := by
      simp only [CrossinglessMatching.rotate, Function.comp_apply, Equiv.symm_apply_apply]
    rw [e, h', hval, hv, Nat.mod_add_mod, add_assoc]

/-- The arcs of the first matching are arcs of the two matchings side by side. -/
theorem Joins.join_left {a b : ℕ} {m₁ : CrossinglessMatching a} {u v : ℕ} (h : Joins m₁ u v)
    (m₂ : CrossinglessMatching b) : Joins (m₁.join m₂) u v := by
  obtain ⟨hu, rfl⟩ := h
  refine ⟨by omega, ?_⟩
  rw [show (⟨u, by omega⟩ : Fin (a + b)) = Fin.castAdd b ⟨u, hu⟩ from rfl]
  simp only [CrossinglessMatching.join, Fin.addCases_left, Fin.val_castAdd]

/-- The arcs of the second matching are, moved, arcs of the two matchings side by side. -/
theorem Joins.join_right {a b : ℕ} {m₂ : CrossinglessMatching b} {u v : ℕ} (h : Joins m₂ u v)
    (m₁ : CrossinglessMatching a) : Joins (m₁.join m₂) (a + u) (a + v) := by
  obtain ⟨hu, rfl⟩ := h
  refine ⟨by omega, ?_⟩
  rw [show (⟨a + u, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨u, hu⟩ from rfl]
  simp only [CrossinglessMatching.join, Fin.addCases_right, Fin.val_natAdd]

/-- Joining the points `0` and `1` keeps the arcs that end elsewhere. -/
theorem Joins.capMatching {m : CrossinglessMatching (k + 2)} {u v : ℕ}
    (h : Joins m (u + 2) (v + 2)) : Joins m.capMatching u v := by
  obtain ⟨hu, hv⟩ := h
  refine ⟨by omega, ?_⟩
  have e : (Fin.addNat ⟨u, by omega⟩ 2 : Fin (k + 2)) = ⟨u + 2, hu⟩ := rfl
  simp only [CrossinglessMatching.capMatching, capEnd, e]
  rw [if_neg, if_neg, hv, Nat.add_sub_cancel]
  · exact fun h => by have := congrArg Fin.val h; rw [hv, Fin.val_one] at this; omega
  · exact fun h => by have := congrArg Fin.val h; rw [hv, Fin.val_zero] at this; omega

/-- Joining the points `0` and `1` makes one arc of an arc to `0` and an arc from `1`. -/
theorem Joins.capMatching_zero_one {m : CrossinglessMatching (k + 2)} {u v : ℕ}
    (h : Joins m (u + 2) 0) (h' : Joins m 1 (v + 2)) : Joins m.capMatching u v := by
  obtain ⟨hu, hv⟩ := h
  obtain ⟨h1, hv'⟩ := h'
  refine ⟨by omega, ?_⟩
  have e : (Fin.addNat ⟨u, by omega⟩ 2 : Fin (k + 2)) = ⟨u + 2, hu⟩ := rfl
  simp only [CrossinglessMatching.capMatching, capEnd, e]
  rw [if_pos (Fin.ext (by rw [hv, Fin.val_zero])),
    show (1 : Fin (k + 2)) = ⟨1, h1⟩ from Fin.ext (Fin.val_one _), hv', Nat.add_sub_cancel]

/-- Joining the points `0` and `1` makes one arc of an arc to `1` and an arc from `0`. -/
theorem Joins.capMatching_one_zero {m : CrossinglessMatching (k + 2)} {u v : ℕ}
    (h : Joins m (u + 2) 1) (h' : Joins m 0 (v + 2)) : Joins m.capMatching u v :=
  (h'.symm.capMatching_zero_one h.symm).symm

/-- An arc between two points of an interval contains an arc between two neighbouring points. -/
theorem Joins.exists_neighbours {n : ℕ} {m : CrossinglessMatching n} {u v : ℕ}
    (h : Joins m u v) (huv : u < v) : ∃ i, u ≤ i ∧ i + 1 ≤ v ∧ Joins m i (i + 1) := by
  induction hd : v - u using Nat.strong_induction_on generalizing u v with
  | _ d ih =>
    subst hd
    by_cases h1 : v = u + 1
    · exact ⟨u, le_rfl, h1.ge, h1 ▸ h⟩
    have hu := h.lt_left
    have hv := h.lt_right
    have hp := joins_partner m ⟨u + 1, by omega⟩
    generalize (m.partner ⟨u + 1, by omega⟩ : ℕ) = w at hp
    dsimp only at hp
    have cross {a b c d : ℕ} (h : Joins m a c) (h' : Joins m b d) : ¬ (a < b ∧ b < c ∧ c < d) := by
      obtain ⟨ha, rfl⟩ := h
      obtain ⟨hb, rfl⟩ := h'
      exact m.noncrossing ⟨a, ha⟩ ⟨b, hb⟩
    have c1 := cross h hp
    have c2 := cross hp.symm h
    have hw : w ≠ u := fun e => h1 ((e ▸ hp.symm : Joins m u (u + 1)).unique h).symm
    have hw' : w ≠ v := fun e => by have := (e ▸ hp.symm : Joins m v (u + 1)).unique h.symm; omega
    have := hp.ne
    obtain ⟨i, hi, hi', hm⟩ := ih (w - (u + 1)) (by omega) hp (by omega) rfl
    exact ⟨i, by omega, by omega, hm⟩

/-- A matching of `s + t` points with `t < s` joins two of the first `s` points. -/
theorem exists_joins_of_lt {s t : ℕ} (hlt : t < s) (m : CrossinglessMatching (s + t)) :
    ∃ u v, Joins m u v ∧ u < s ∧ v < s := by
  by_contra! h
  have hs (u : Fin s) : s ≤ (m.partner (u.castAdd t) : ℕ) :=
    h u _ (joins_partner m (u.castAdd t)) u.isLt
  obtain ⟨u, v, huv, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u : Fin s => (⟨(m.partner (u.castAdd t) : ℕ) - s, by have := hs u; omega⟩ : Fin t))
    (by simpa only [Fintype.card_fin] using hlt)
  have hu := hs u
  have hv := hs v
  rw [Fin.mk.injEq] at e
  exact huv (Fin.castAdd_injective s t (m.involutive.injective (Fin.ext (by omega))))

/-- Rotation takes a basis web to a basis web. -/
theorem rotateLin_single (R : Type*) [CommRing R] (r : ℕ) (m : CrossinglessMatching n) :
    rotateLin R n r (Finsupp.single m 1) = Finsupp.single (rotate^[r] m) 1 := by
  rw [rotateLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The number that the point `u` has once the points `j` and `j + 1` are removed. -/
def renumber (j u : ℕ) : ℕ := if u < j then u else u - 2

/-- A cup at the points `i` and `i + 1` between straight strands: a matching of `p + 2` points
above and `p` points below. -/
theorem exists_cup {p i : ℕ} (hi : i ≤ p) :
    ∃ y : CrossinglessMatching (p + 2 + p), Joins y i (i + 1) ∧
      ∀ u < p + 2, u ≠ i → u ≠ i + 1 → Joins y u (p + 2 + (p - 1 - renumber i u)) := by
  let f : Fin (p + 2 + p) → Fin (p + 2 + p) := fun u =>
    if (u : ℕ) = i then ⟨i + 1, by omega⟩ else if (u : ℕ) = i + 1 then ⟨i, by omega⟩
    else if h : i + 2 ≤ (u : ℕ) ∧ (u : ℕ) + i ≤ 2 * p + 1 then ⟨2 * p + 3 - u, by omega⟩
    else ⟨2 * p + 1 - u, by omega⟩
  have hf (u : Fin (p + 2 + p)) : (f u : ℕ) = if (u : ℕ) = i then i + 1 else
      if (u : ℕ) = i + 1 then i else if i + 2 ≤ (u : ℕ) ∧ (u : ℕ) + i ≤ 2 * p + 1 then
      2 * p + 3 - u else 2 * p + 1 - u := by
    simp only [f]; split_ifs <;> rfl
  refine ⟨⟨f, fun u => Fin.ext ?_, fun u h => ?_, fun u v h => ?_⟩, ⟨by omega, ?_⟩,
    fun u hu h h' => ⟨by omega, ?_⟩⟩
  · have := u.isLt
    rw [hf, hf]; split_ifs <;> omega
  · have := hf u
    rw [h] at this
    split_ifs at this <;> omega
  · have hu := hf u
    have hv := hf v
    simp only [Fin.lt_def] at h
    rw [hu, hv] at h
    have := u.isLt
    have := v.isLt
    split_ifs at h <;> omega
  · rw [hf, if_pos rfl]
  · rw [hf, renumber]
    dsimp only
    split_ifs <;> omega

/-- Joining the neighbouring points `j` and `j + 1` of a matching gives a power of the loop value
times a matching. No loop arises when the two points were not joined before. Arcs that end
elsewhere are kept, and two arcs that end at the two points become one. -/
theorem exists_capAt (R : Type*) [CommRing R] {N j : ℕ} (hj : j ≤ N)
    (m : CrossinglessMatching (N + 2)) :
    ∃ (e : ℕ) (m' : CrossinglessMatching N),
      (∀ δ : R, capAt R δ N j (Finsupp.single m 1) = δ ^ e • Finsupp.single m' 1) ∧
      (¬ Joins m j (j + 1) → e = 0) ∧
      (∀ u v, Joins m u v → u ≠ j → u ≠ j + 1 → v ≠ j → v ≠ j + 1 →
        Joins m' (renumber j u) (renumber j v)) ∧
      ∀ u v a, Joins m u a → Joins m (2 * j + 1 - a) v → a = j ∨ a = j + 1 →
        u ≠ j → u ≠ j + 1 → v ≠ j → v ≠ j + 1 → Joins m' (renumber j u) (renumber j v) := by
  have turn (u : ℕ) (hu : u < N + 2) (h0 : u ≠ j) (h1 : u ≠ j + 1) :
      ∃ t, (u + (N + 2 - j)) % (N + 2) = t + 2 ∧ (t + j) % N = renumber j u := by
    rw [renumber]
    split_ifs with h
    · refine ⟨u + (N - j), ?_, ?_⟩
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show u + (N - j) + j = u + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · refine ⟨u - j - 2, ?_, ?_⟩
      · rw [show u + (N + 2 - j) = u - j + (N + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show u - j - 2 + j = u - 2 by omega, Nat.mod_eq_of_lt (by omega)]
  have h0 : (j + (N + 2 - j)) % (N + 2) = 0 := by
    rw [show j + (N + 2 - j) = N + 2 by omega, Nat.mod_self]
  have h1 : (j + 1 + (N + 2 - j)) % (N + 2) = 1 := by
    rw [show j + 1 + (N + 2 - j) = 1 + (N + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨if (rotate^[N + 2 - j] m).partner 0 = 1 then 1 else 0,
    rotate^[j] (rotate^[N + 2 - j] m).capMatching, fun δ => ?_, fun h => ?_,
    fun u v h hu hu' hv hv' => ?_, fun u v a h h' ha hu hu' hv hv' => ?_⟩
  · rw [capAt, LinearMap.comp_apply, LinearMap.comp_apply, rotateLin_single, capFront,
      Finsupp.linearCombination_single, one_smul, map_smul, rotateLin_single]
    split_ifs
    · rw [pow_one]
    · rw [pow_zero]
  · refine if_neg fun e => h ?_
    have hm := joins_partner m ⟨j, by omega⟩
    have hr := hm.rotate_iterate (N + 2 - j)
    rw [h0] at hr
    have hp := hr.unique ⟨by omega, by rw [show (⟨0, by omega⟩ : Fin (N + 2)) = 0 from rfl, e]⟩
    rw [Fin.val_one] at hp
    have hlt := hm.lt_right
    have hne := hm.ne
    dsimp only at hlt hne hm
    by_cases h' : (m.partner ⟨j, by omega⟩ : ℕ) = j + 1
    · rwa [h'] at hm
    · obtain ⟨t, ht, -⟩ := turn _ hlt hne.symm h'
      omega
  · obtain ⟨s, hs, hs'⟩ := turn u h.lt_left hu hu'
    obtain ⟨t, ht, ht'⟩ := turn v h.lt_right hv hv'
    have hr := h.rotate_iterate (N + 2 - j)
    rw [hs, ht] at hr
    rw [← hs', ← ht']
    exact hr.capMatching.rotate_iterate j
  · obtain ⟨s, hs, hs'⟩ := turn u h.lt_left hu hu'
    obtain ⟨t, ht, ht'⟩ := turn v h'.lt_right hv hv'
    have hr := h.rotate_iterate (N + 2 - j)
    have hr' := h'.rotate_iterate (N + 2 - j)
    rw [hs] at hr
    rw [ht] at hr'
    rw [← hs', ← ht']
    refine Joins.rotate_iterate ?_ j
    rcases ha with rfl | rfl
    · rw [h0] at hr
      rw [show 2 * a + 1 - a = a + 1 by omega, h1] at hr'
      exact hr.capMatching_zero_one hr'
    · rw [h1] at hr
      rw [show 2 * j + 1 - (j + 1) = j by omega, h0] at hr'
      exact hr.capMatching_one_zero hr'

/-- The strand that starts at the point `u` of a matching whose first `2 * k` points are stitched
in pairs, `q` to `2 * k - 1 - q`, ends at `v`: it runs along the arc at `u`, and whenever it meets a
stitched point it goes on from the point stitched to that one. -/
inductive Strand (k : ℕ) (m : CrossinglessMatching n) : ℕ → ℕ → Prop
  /-- The arc ends at a point that is not stitched. -/
  | last {u v : ℕ} : Joins m u v → 2 * k ≤ v → Strand k m u v
  /-- The arc ends at a stitched point. -/
  | pass {u q v : ℕ} : Joins m u q → q < 2 * k → Strand k m (2 * k - 1 - q) v → Strand k m u v

/-- Stitching `k` pairs of points of a matching gives a power of the loop value times the matching
whose arcs are the strands. There is no loop when none of the first `k` points is joined to a
stitched point. -/
theorem exists_stitchLin (R : Type*) [CommRing R] (k : ℕ) {p : ℕ}
    (m : CrossinglessMatching (k + k + p)) :
    ∃ (e : ℕ) (m' : CrossinglessMatching p),
      (∀ δ : R, stitchLin R δ k p (Finsupp.single m 1) = δ ^ e • Finsupp.single m' 1) ∧
      ((∀ q < k, ∀ v, Joins m q v → 2 * k ≤ v) → e = 0) ∧
      ∀ u v, Strand k m (2 * k + u) (2 * k + v) → Joins m' u v := by
  induction k with
  | zero =>
    refine ⟨0, m.cast (by omega), fun δ => ?_, fun _ => rfl, fun u v h => ?_⟩
    · rw [stitchLin, castLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, pow_zero,
        one_smul]
    · rw [joins_cast]
      cases h with
      | last h _ => simpa only [mul_zero, zero_add] using h
      | pass _ h _ => exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    have hk : k + 1 + (k + 1) + p = k + k + p + 2 := by omega
    obtain ⟨e₁, m₁, h₁, he₁, hm₁, hm₁'⟩ := exists_capAt R (show k ≤ k + k + p by omega) (m.cast hk)
    obtain ⟨e₂, m₂, h₂, he₂, hm₂⟩ := ih m₁
    simp only [joins_cast] at he₁ hm₁ hm₁'
    refine ⟨e₁ + e₂, m₂, fun δ => ?_, fun h => ?_, fun u v h => ?_⟩
    · rw [stitchLin, LinearMap.comp_apply, LinearMap.comp_apply, castLin,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, h₁, map_smul, h₂, smul_smul, pow_add]
    · rw [he₁ fun hj => by have := h k (by omega) _ hj; omega, he₂ fun q hq v hv => ?_]
      have hp := joins_partner (m.cast hk) ⟨q, by omega⟩
      rw [joins_cast] at hp
      have hq' := h q (by omega) _ hp
      have := hm₁ _ _ hp (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega)
      rw [renumber, renumber, if_pos (by dsimp only; omega), if_neg (by omega)] at this
      have := this.unique hv
      omega
    · have key (a b : ℕ) (h : Strand (k + 1) m a b) :
          (a ≠ k → a ≠ k + 1 → Strand k m₁ (renumber k a) (b - 2)) ∧
            (a = k ∨ a = k + 1 → ∀ c, Joins m c (2 * k + 1 - a) → c ≠ k → c ≠ k + 1 →
              Strand k m₁ (renumber k c) (b - 2)) := by
        induction h with
        | @last a b hab hb =>
          have hb' : renumber k b = b - 2 := if_neg (by omega)
          refine ⟨fun h h' => ?_, fun ha c hc h h' => ?_⟩ <;> rw [← hb']
          · exact .last (hm₁ _ _ hab h h' (by omega) (by omega)) (by omega)
          · exact .last (hm₁' c b (2 * k + 1 - a) hc (by
              rwa [show 2 * k + 1 - (2 * k + 1 - a) = a by omega]) (by omega) h h' (by omega)
              (by omega)) (by omega)
        | @pass a q b haq hq _ ih =>
          by_cases hq' : q = k ∨ q = k + 1
          · refine ⟨fun h h' => ih.2 (by omega) a ?_ h h', fun ha c hc h h' => ?_⟩
            · rwa [show 2 * k + 1 - (2 * (k + 1) - 1 - q) = q by omega]
            · have := haq.ne
              rw [show 2 * k + 1 - a = q by omega] at hc
              have := hc.symm.unique haq.symm
              omega
          · push Not at hq'
            have e : renumber k (2 * (k + 1) - 1 - q) = 2 * k - 1 - renumber k q := by
              rw [renumber, renumber]; split_ifs <;> omega
            have hlt : renumber k q < 2 * k := by rw [renumber]; split_ifs <;> omega
            have hs := ih.1 (by omega) (by omega)
            rw [e] at hs
            refine ⟨fun h h' => .pass (hm₁ _ _ haq h h' hq'.1 hq'.2) hlt hs,
              fun ha c hc h h' => .pass (hm₁' c q (2 * k + 1 - a) hc (by
                rwa [show 2 * k + 1 - (2 * k + 1 - a) = a by omega]) (by omega) h h' hq'.1 hq'.2)
                hlt hs⟩
      have := (key _ _ h).1 (by omega) (by omega)
      rw [renumber, if_neg (by omega)] at this
      exact hm₂ u v (by convert this using 1 <;> omega)

end ComplementaryLemmas.ClaspedBasis
