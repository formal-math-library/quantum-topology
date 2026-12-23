/-
The positive domains of index one of a nice diagram, on darts.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Concave
import Canon.Lemmas.FloerAnalysis.NICE.DoubleCover

/-!
# The positive domains of index one of a nice diagram

A domain from `x` to `y` is a function on corners, constant on regions, that is balanced except at
the vertices in exactly one of `x` and `y`, where it has defect one.  In a nice diagram four times
its index is the sum of its values on the bigon corners and at the vertices of `x` and of `y`.
This file proves the classification that Sarkar and Wang draw from the index formula: a
non-negative domain with this sum equal to four is an embedded rectangle, or an embedded bigon.

## Main statements

* `FloerAnalysis.DartMap.IsNiceDomain.two_le_indexSum`: a non-zero domain has sum at least two.
* `FloerAnalysis.DartMap.IsNiceDomain.rectangle_or_bigon`: the classification.
-/

namespace FloerAnalysis

namespace DartMap

variable {H : Type*}

/-- A non-negative domain from `x` to `y` of a nice diagram, on darts: it vanishes on the marked
regions `P`, the others are squares or bigons, a function with no jump along one family that
vanishes on `P` is zero, and `x`, `y` have one vertex on every circle. -/
structure IsNiceDomain (M : DartMap H) (P x y : H → Prop) (D : H → ℤ) : Prop where
  /-- The domain is constant on regions. -/
  faceConstant : M.IsFaceConstant D
  /-- The domain is non-negative. -/
  nonneg : ∀ h, 0 ≤ D h
  /-- The domain vanishes on marked regions. -/
  zero_of_marked : ∀ h, P h → D h = 0
  /-- The regions that are not marked are squares or bigons. -/
  nice : ∀ h, ¬ P h → M.IsSquareAt h ∨ M.next (M.next h) = h
  /-- Jumps along one family alone force zero. -/
  eq_zero_of_no_jump : ∀ (e : Bool) (f : H → ℤ), M.IsFaceConstant f →
    (∀ h, P h → f h = 0) →
    (∀ h, M.colour h = e → f (M.flip h) = f h) → f = 0
  /-- The first generator is a set of vertices. -/
  fst_rot : ∀ h, x (M.rot h) ↔ x h
  /-- The second generator is a set of vertices. -/
  snd_rot : ∀ h, y (M.rot h) ↔ y h
  /-- The first generator meets every circle. -/
  fst_line : ∀ h, ∃ m : ℕ, x (M.east^[m] h)
  /-- The second generator meets every circle. -/
  snd_line : ∀ h, ∃ m : ℕ, y (M.east^[m] h)
  /-- The first generator meets every circle once. -/
  fst_unique : ∀ (h : H) (m : ℕ), x h → x (M.east^[m] h) → M.AtVertex h (M.east^[m] h)
  /-- The second generator meets every circle once. -/
  snd_unique : ∀ (h : H) (m : ℕ), y h → y (M.east^[m] h) → M.AtVertex h (M.east^[m] h)
  /-- Common vertices and vertices in neither generator are no corners of the domain. -/
  balanced : ∀ h, (x h ↔ y h) → M.Balanced D h
  /-- The domain has defect one at the vertices of exactly one generator. -/
  defect : ∀ h, ¬ (x h ↔ y h) →
    D h + D (M.rot (M.rot h)) - D (M.rot h) - D (M.rot (M.rot (M.rot h))) = 1 ∨
    D h + D (M.rot (M.rot h)) - D (M.rot h) - D (M.rot (M.rot (M.rot h))) = -1

open Classical in
/-- Four times the index of a domain of a nice diagram. -/
noncomputable def indexSum [Fintype H] (M : DartMap H) (x y : H → Prop) (D : H → ℤ) : ℤ :=
  (∑ h with M.next (M.next h) = h, D h) + (∑ h with x h, D h) + ∑ h with y h, D h

/-- The sum of the four coefficients at the vertex of a dart. -/
def vertexSum (M : DartMap H) (D : H → ℤ) (v : H) : ℤ :=
  D v + D (M.rot v) + D (M.rot (M.rot v)) + D (M.rot (M.rot (M.rot v)))

variable {M : DartMap H} {P x y : H → Prop} {D : H → ℤ}

/-- A circle never comes back to one of its darts turned by a half turn. -/
theorem east_iterate_ne_rot_rot : ∀ (m : ℕ) (h : H), M.east^[m] h ≠ M.rot (M.rot h) := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero => exact fun h e => M.rot_rot_ne h e.symm
  | one =>
    intro h e
    exact M.flip_ne h (M.rot.injective (M.rot.injective e))
  | more m ih _ =>
    intro h e
    rw [Function.iterate_succ_apply', east_apply] at e
    have e' := congrArg M.flip (M.rot.injective (M.rot.injective e))
    rw [M.flip_flip, Function.iterate_succ_apply] at e'
    refine ih (M.east h) ?_
    rw [e', east_apply, M.rot_four]

/-- The jump across a circle is constant between corners of the domain. -/
theorem jump_iterate (hD : M.IsFaceConstant D) (h : H) : ∀ (m : ℕ),
    (∀ l, 0 < l → l ≤ m → M.Balanced D (M.east^[l] h)) →
    D (M.east^[m] h) - D (M.rot (M.rot (M.rot (M.east^[m] h)))) =
      D h - D (M.rot (M.rot (M.rot h)))
  | 0, _ => rfl
  | m + 1, hb => by
    have hb' := hb (m + 1) m.succ_pos le_rfl
    have ih := jump_iterate hD h m fun l h1 h2 => hb l h1 (h2.trans m.le_succ)
    rw [Balanced, Function.iterate_succ_apply', apply_rot_east hD, apply_rot_rot_east hD] at hb'
    rw [Function.iterate_succ_apply']
    omega

/-- If the corners of the domain on a circle lie at one vertex and some vertex of the circle has
four equal neighbours, the circle has no jump. -/
theorem jump_eq_zero [Finite H] (hD : M.IsFaceConstant D) {v : H}
    (hv : D v = 0 ∧ D (M.rot v) = 0 ∧ D (M.rot (M.rot v)) = 0 ∧
      D (M.rot (M.rot (M.rot v))) = 0)
    (hone : ∀ a b : ℕ, ¬ M.Balanced D (M.east^[a] v) → ¬ M.Balanced D (M.east^[b] v) →
      M.AtVertex (M.east^[a] v) (M.east^[b] v)) (i : ℕ) :
    D (M.east^[i] v) - D (M.rot (M.rot (M.rot (M.east^[i] v)))) = 0 := by
  classical
  have hex : ∃ p, 0 < p ∧ M.east^[p] v = v := ⟨orderOf M.east, orderOf_pos _, by
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
  obtain ⟨p, ⟨hp0, hp⟩, hmin⟩ : ∃ p, (0 < p ∧ M.east^[p] v = v) ∧
      ∀ q < p, ¬ (0 < q ∧ M.east^[q] v = v) :=
    ⟨_, Nat.find_spec hex, fun q hq => Nat.find_min hex hq⟩
  have hper : ∀ q, M.east^[q % p] v = M.east^[q] v := fun q => by
    conv_rhs => rw [← Nat.mod_add_div q p, Function.iterate_add_apply, Function.iterate_mul]
    rw [Function.iterate_fixed hp]
  rw [← hper i]
  have hi : i % p < p := Nat.mod_lt _ hp0
  generalize i % p = k at hi ⊢
  by_contra hk
  obtain ⟨a, ha0, hak, hba⟩ : ∃ a, 0 < a ∧ a ≤ k ∧ ¬ M.Balanced D (M.east^[a] v) := by
    by_contra hno
    apply hk
    rw [jump_iterate hD v k fun l h1 h2 => ?_, hv.1, hv.2.2.2, sub_zero]
    by_contra hb
    exact hno ⟨l, h1, h2, hb⟩
  obtain ⟨b, hbk, hbp, hbb⟩ : ∃ b, k < b ∧ b ≤ p ∧ ¬ M.Balanced D (M.east^[b] v) := by
    by_contra hno
    apply hk
    have e := jump_iterate hD (M.east^[k] v) (p - k) fun l h1 h2 => by
      by_contra hb
      rw [← Function.iterate_add_apply] at hb
      exact hno ⟨l + k, by omega, by omega, hb⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, hp, hv.1, hv.2.2.2,
      sub_zero] at e
    exact e.symm
  rcases lt_or_eq_of_le hbp with hbp | rfl
  · have e : M.east^[b] v = M.east^[b - a] (M.east^[a] v) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    have hcol : ∀ q, M.colour (M.east^[q] v) = M.colour v := fun q => by
      induction q with
      | zero => rfl
      | succ q ih => rw [Function.iterate_succ_apply', colour_east, ih]
    rcases hone a b hba hbb with f | f | f | f
    · refine hmin (b - a) (by omega) ⟨by omega, ?_⟩
      apply M.east.injective.iterate a
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, f]
    · have := congrArg M.colour f; simp [colour_rot, hcol] at this
    · exact east_iterate_ne_rot_rot (b - a) (M.east^[a] v) (e ▸ f)
    · have := congrArg M.colour f; simp [colour_rot, hcol] at this
  · rw [hp] at hbb
    exact hbb (by rw [Balanced, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2])

open Classical in
/-- The coefficients at one vertex of a set of vertices are part of its sum. -/
theorem vertexSum_le [Fintype H] (hnn : ∀ h, 0 ≤ D h) {Q : H → Prop}
    (hQ : ∀ h, Q (M.rot h) ↔ Q h) {v : H} (hv : Q v) :
    vertexSum M D v + (∑ h with Q h ∧ ¬ M.AtVertex v h, D h) ≤ ∑ h with Q h, D h := by
  rw [← Finset.sum_filter_add_sum_filter_not ({h | Q h} : Finset H) (M.AtVertex v),
    Finset.filter_filter, Finset.filter_filter]
  refine add_le_add ?_ le_rfl
  have n1 := M.rot_ne v
  have n2 := M.rot_rot_ne v
  have n3 : M.rot (M.rot (M.rot v)) ≠ v := fun e => by
    have := congrArg M.colour e; simp [colour_rot] at this
  have hsub : ({v, M.rot v, M.rot (M.rot v), M.rot (M.rot (M.rot v))} : Finset H) ⊆
      ({h | Q h ∧ M.AtVertex v h} : Finset H) := fun q hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    have hat : M.AtVertex v q := hq
    simp [(hat.iff hQ).2 hv, hat]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnn i)
  rw [Finset.sum_insert (by
      simp [n1.symm, n2.symm, n3.symm]), Finset.sum_insert (by
      simp [(M.rot_ne (M.rot v)).symm, (M.rot_rot_ne (M.rot v)).symm]),
    Finset.sum_pair (M.rot_ne (M.rot (M.rot v))).symm]
  simp only [vertexSum]
  ring

open Classical in
/-- The coefficients at two vertices of a set of vertices are part of its sum. -/
theorem vertexSum_add_le [Fintype H] (hnn : ∀ h, 0 ≤ D h) {Q : H → Prop}
    (hQ : ∀ h, Q (M.rot h) ↔ Q h) {v u : H} (hv : Q v) (hu : Q u) (hne : ¬ M.AtVertex v u) :
    vertexSum M D v + vertexSum M D u +
      (∑ h with (Q h ∧ ¬ M.AtVertex v h) ∧ ¬ M.AtVertex u h, D h) ≤
        ∑ h with Q h, D h := by
  have hQ' : ∀ h, (Q (M.rot h) ∧ ¬ M.AtVertex v (M.rot h)) ↔ (Q h ∧ ¬ M.AtVertex v h) :=
    fun h => and_congr (hQ h) (not_congr ⟨fun e => by
      have := e.rot.rot.rot; rwa [M.rot_four] at this, AtVertex.rot⟩)
  have h1 := vertexSum_le (M := M) hnn hQ hv
  have h2 : vertexSum M D u +
      (∑ h with (Q h ∧ ¬ M.AtVertex v h) ∧ ¬ M.AtVertex u h, D h) ≤
      ∑ h with Q h ∧ ¬ M.AtVertex v h, D h := by
    convert vertexSum_le (M := M) (Q := fun h => Q h ∧ ¬ M.AtVertex v h) hnn hQ' (v := u)
      ⟨hu, hne⟩
  linarith

namespace IsNiceDomain

variable (hN : IsNiceDomain M P x y D)
include hN

/-- The vertices in exactly one generator form a set of vertices. -/
theorem corner_rot (h : H) : ¬ (x (M.rot h) ↔ y (M.rot h)) ↔ ¬ (x h ↔ y h) := by
  rw [hN.fst_rot, hN.snd_rot]

/-- At a corner of the domain the coefficients have odd, hence positive, sum. -/
theorem one_le_vertexSum {h : H} (hh : ¬ (x h ↔ y h)) : 1 ≤ vertexSum M D h := by
  have := hN.defect h hh
  have := hN.nonneg h
  have := hN.nonneg (M.rot h)
  have := hN.nonneg (M.rot (M.rot h))
  have := hN.nonneg (M.rot (M.rot (M.rot h)))
  simp only [vertexSum]
  omega

/-- An unbalanced vertex is in exactly one generator. -/
theorem corner_of_not_balanced {h : H} (hh : ¬ M.Balanced D h) : ¬ (x h ↔ y h) :=
  fun e => hh (hN.balanced h e)

/-- A non-zero domain jumps along both families. -/
theorem exists_jump (hne : D ≠ 0) (e : Bool) :
    ∃ h, M.colour h = e ∧ D h - D (M.rot (M.rot (M.rot h))) ≠ 0 := by
  by_contra hno
  refine hne (hN.eq_zero_of_no_jump e D hN.faceConstant hN.zero_of_marked fun h hh => ?_)
  by_contra hj
  refine hno ⟨h, hh, fun h0 => hj ?_⟩
  rw [← hN.faceConstant (M.flip h), next_apply, M.flip_flip]
  omega

/-- The points of both generators on a circle with a jump touch the domain. -/
theorem vertexSum_pos_of_jump [Finite H] {h : H}
    (hj : D h - D (M.rot (M.rot (M.rot h))) ≠ 0) {m : ℕ}
    (hm : x (M.east^[m] h) ∨ y (M.east^[m] h)) : 0 < vertexSum M D (M.east^[m] h) := by
  generalize hv : M.east^[m] h = v at hm ⊢
  by_contra hle
  have n0 := hN.nonneg v
  have n1 := hN.nonneg (M.rot v)
  have n2 := hN.nonneg (M.rot (M.rot v))
  have n3 := hN.nonneg (M.rot (M.rot (M.rot v)))
  simp only [vertexSum] at hle
  have hz : D v = 0 ∧ D (M.rot v) = 0 ∧ D (M.rot (M.rot v)) = 0 ∧
      D (M.rot (M.rot (M.rot v))) = 0 := by omega
  have hxy : x v ∧ y v := by
    by_contra hc
    have h1 := hN.one_le_vertexSum (h := v) (by tauto)
    simp only [vertexSum] at h1
    omega
  have hone : ∀ a b : ℕ, ¬ M.Balanced D (M.east^[a] v) → ¬ M.Balanced D (M.east^[b] v) →
      M.AtVertex (M.east^[a] v) (M.east^[b] v) := by
    intro a b ha hb
    exfalso
    have hca := hN.corner_of_not_balanced ha
    by_cases hxa : x (M.east^[a] v)
    · have hat := hN.fst_unique v a hxy.1 hxa
      exact hca (iff_of_true hxa ((hat.iff hN.snd_rot).2 hxy.2))
    · have hya : y (M.east^[a] v) := by tauto
      have hat := hN.snd_unique v a hxy.2 hya
      exact hca (iff_of_true ((hat.iff hN.fst_rot).2 hxy.1) hya)
  obtain ⟨i, hi⟩ : ∃ i, M.east^[i] v = h := by
    refine ⟨orderOf M.east * (m + 1) - m, ?_⟩
    rw [← hv, ← Function.iterate_add_apply, Nat.sub_add_cancel ?_]
    · rw [← Equiv.Perm.coe_pow, pow_mul, pow_orderOf_eq_one, one_pow]; rfl
    · have := Nat.le_mul_of_pos_left (m + 1) (orderOf_pos M.east); omega
  have := jump_eq_zero hN.faceConstant hz hone i
  rw [hi] at this
  exact hj this

open Classical in
/-- A non-zero non-negative domain of a nice diagram has index at least one half. -/
theorem two_le_indexSum [Fintype H] (hne : D ≠ 0) : 2 ≤ indexSum M x y D := by
  obtain ⟨h, -, hj⟩ := hN.exists_jump hne true
  obtain ⟨m, hm⟩ := hN.fst_line h
  obtain ⟨l, hl⟩ := hN.snd_line h
  have h1 := hN.vertexSum_pos_of_jump hj (Or.inl hm)
  have h2 := hN.vertexSum_pos_of_jump hj (Or.inr hl)
  have h3 := vertexSum_le (M := M) hN.nonneg hN.fst_rot hm
  have h4 := vertexSum_le (M := M) hN.nonneg hN.snd_rot hl
  have h5 : 0 ≤ ∑ q with M.next (M.next q) = q, D q :=
    Finset.sum_nonneg fun i _ => hN.nonneg i
  have h6 : 0 ≤ ∑ q with x q ∧ ¬ M.AtVertex (M.east^[m] h) q, D q :=
    Finset.sum_nonneg fun i _ => hN.nonneg i
  have h7 : 0 ≤ ∑ q with y q ∧ ¬ M.AtVertex (M.east^[l] h) q, D q :=
    Finset.sum_nonneg fun i _ => hN.nonneg i
  simp only [indexSum]
  omega

open Classical in
/-- With four units of index, the domain vanishes around the common points of the generators. -/
theorem apply_eq_zero_of_both [Fintype H] (h4 : indexSum M x y D = 4) {v : H} (hx : x v)
    (hy : y v) : D v = 0 := by
  by_contra hv
  have n0 := hN.nonneg v
  have n1 := hN.nonneg (M.rot v)
  have n2 := hN.nonneg (M.rot (M.rot v))
  have n3 := hN.nonneg (M.rot (M.rot (M.rot v)))
  have hbal := hN.balanced v (iff_of_true hx hy)
  rw [Balanced] at hbal
  have h1 := vertexSum_le (M := M) hN.nonneg hN.fst_rot hx
  have h2 := vertexSum_le (M := M) hN.nonneg hN.snd_rot hy
  have h3 : 0 ≤ ∑ q with M.next (M.next q) = q, D q :=
    Finset.sum_nonneg fun i _ => hN.nonneg i
  have h5 : 0 ≤ ∑ q with x q ∧ ¬ M.AtVertex v q, D q :=
    Finset.sum_nonneg fun i _ => hN.nonneg i
  have h6 : 0 ≤ ∑ q with y q ∧ ¬ M.AtVertex v q, D q :=
    Finset.sum_nonneg fun i _ => hN.nonneg i
  simp only [indexSum] at h4
  simp only [vertexSum] at h1 h2
  have hxz : ∑ q with x q ∧ ¬ M.AtVertex v q, D q = 0 := by omega
  have hyz : ∑ q with y q ∧ ¬ M.AtVertex v q, D q = 0 := by omega
  have hsum : D v + D (M.rot (M.rot v)) = 1 ∧
      D (M.rot v) + D (M.rot (M.rot (M.rot v))) = 1 := by omega
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hN.nonneg i] at hxz hyz
  -- every vertex of a generator that touches the domain is this one
  have only : ∀ q, (x q ∨ y q) → 0 < vertexSum M D q → M.AtVertex v q := by
    intro q hq hpos
    by_contra hno
    have hzero : ∀ r, M.AtVertex q r → D r = 0 := fun r hr => by
      have hno' : ¬ M.AtVertex v r := fun e => hno (e.trans hr.symm)
      rcases hq with hq | hq
      · exact hxz r (by simp [(hr.iff hN.fst_rot).2 hq, hno'])
      · exact hyz r (by simp [(hr.iff hN.snd_rot).2 hq, hno'])
    have r := M.atVertex_refl q
    simp only [vertexSum, hzero _ r, hzero _ r.rot, hzero _ r.rot.rot,
      hzero _ r.rot.rot.rot] at hpos
    omega
  have hne : D ≠ 0 := fun e => hv (congrFun e v)
  have key : ∀ e, ∃ k, M.colour k = e ∧ M.AtVertex v k ∧
      D k - D (M.rot (M.rot (M.rot k))) ≠ 0 := by
    intro e
    obtain ⟨h, hc, hj⟩ := hN.exists_jump hne e
    obtain ⟨m, hm⟩ := hN.fst_line h
    refine ⟨M.east^[m] h, ?_, only _ (Or.inl hm) (hN.vertexSum_pos_of_jump hj (Or.inl hm)), ?_⟩
    · rw [← hc]
      clear hm
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', colour_east, ih]
    · rw [jump_iterate hN.faceConstant h m fun l _ _ => ?_]
      · exact hj
      by_contra hb
      have hc' := hN.corner_of_not_balanced hb
      have hat := only (M.east^[l] h) (by tauto) (by linarith [hN.one_le_vertexSum hc'])
      exact hc' (iff_of_true ((hat.iff hN.fst_rot).2 hx) ((hat.iff hN.snd_rot).2 hy))
  obtain ⟨k, hk, hkv, hkj⟩ := key (M.colour v)
  obtain ⟨k', hk', hkv', hkj'⟩ := key (!M.colour v)
  rcases hkv with rfl | rfl | rfl | rfl <;> simp [colour_rot] at hk <;>
    rcases hkv' with rfl | rfl | rfl | rfl <;> simp [colour_rot] at hk' <;>
    simp only [M.rot_four] at hkj hkj' <;> omega

open Classical in
/-- The corners and the bigons share the four units of index. -/
theorem corner_sum [Fintype H] (h4 : indexSum M x y D = 4) :
    (∑ h with M.next (M.next h) = h, D h) + ∑ h with ¬ (x h ↔ y h), D h = 4 := by
  rw [← h4, indexSum, add_assoc]
  congr 1
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hx : x q <;> by_cases hy : y q <;> simp [hx, hy]
  rw [hN.apply_eq_zero_of_both h4 hx hy]
  rfl

open Classical in
/-- **The classification of Sarkar and Wang.**  A non-negative domain of index one of a nice
diagram is the indicator of a rectangle of squares with corners at the points in exactly one
generator, or it is such a rectangle of a double cover branched in a bigon, taken modulo the half
turn, with two such corners. -/
theorem rectangle_or_bigon [Fintype H] (h4 : indexSum M x y D = 4) :
    (∀ k, x k → y k → D k = 0) ∧
    ((∃ h L n, ¬ (x h ↔ y h) ∧ M.IsTip D h ∧ Rectangle M h L n ∧
        D = M.indicator h L n ∧
        (∀ k, ¬ (x k ↔ y k) ↔ ∃ a b, (a = 0 ∨ a = L) ∧ (b = 0 ∨ b = n) ∧
          M.AtVertex (M.pos h a b) k) ∧
        M.IsTip D (M.rot (M.pos h L 0)) ∧ M.IsTip D (M.rot (M.rot (M.pos h L n))) ∧
        M.IsTip D (M.rot (M.rot (M.rot (M.pos h 0 n))))) ∨
      (∃ h, ¬ (x h ↔ y h) ∧ M.IsTip D h ∧
        ∃ (c : H → ZMod 2) (hc : ∀ k, c (M.flip k) = c k) (L n : ℕ),
          Rectangle (M.doubleCover c hc) (h, 0) L n ∧
          (∀ a : H × ZMod 2, D a.1 = (M.doubleCover c hc).indicator (h, 0) L n a) ∧
          (∀ j ≤ L, ∀ s ≤ n, (M.doubleCover c hc).pos (h, 1) j s =
            (M.doubleCover c hc).rot ((M.doubleCover c hc).rot
              ((M.doubleCover c hc).pos (h, 0) (L - j) (n - s)))) ∧
          (∀ k, ¬ (x k ↔ y k) ↔ M.AtVertex h k ∨ M.AtVertex (M.pos h L 0) k) ∧
          ¬ M.AtVertex h (M.pos h L 0) ∧
          M.IsTip D (M.rot (M.pos h L 0)))) := by
  refine ⟨fun k hx hy => hN.apply_eq_zero_of_both h4 hx hy, ?_⟩
  have htotal := hN.corner_sum h4
  have hne : D ≠ 0 := fun e => by
    rw [indexSum, e] at h4
    simp at h4
  have hCrot := hN.corner_rot
  have hbig0 : 0 ≤ ∑ h with M.next (M.next h) = h, D h :=
    Finset.sum_nonneg fun i _ => hN.nonneg i
  -- a corner has a second corner on a circle through it
  have partner : ∀ v, ¬ (x v ↔ y v) → ∃ u, ¬ (x u ↔ y u) ∧ ¬ M.AtVertex v u := by
    intro v hv
    by_cases hxv : x v
    · obtain ⟨m, hm⟩ := hN.snd_line v
      refine ⟨M.east^[m] v, fun e => ?_, fun e => hv (iff_of_true hxv ?_)⟩
      · exact hv (iff_of_true hxv (((hN.fst_unique v m hxv (e.2 hm)).iff hN.snd_rot).1 hm))
      · exact (e.iff hN.snd_rot).1 hm
    · have hyv : y v := by tauto
      obtain ⟨m, hm⟩ := hN.fst_line v
      refine ⟨M.east^[m] v, fun e => ?_, fun e => hxv ?_⟩
      · exact hxv (((hN.snd_unique v m hyv (e.1 hm)).iff hN.fst_rot).1 hm)
      · exact (e.iff hN.fst_rot).1 hm
  have hsquare : ∀ k, 0 < D k → (M.next (M.next k) = k → False) → M.IsSquareAt k :=
    fun k hk hnb => (hN.nice k fun hP => by
      rw [hN.zero_of_marked k hP] at hk; omega).resolve_right hnb
  by_cases hthree : ∃ v, ¬ (x v ↔ y v) ∧ 2 ≤ vertexSum M D v
  · exfalso
    obtain ⟨v, hv, hv3⟩ := hthree
    obtain ⟨u, hu, hvu⟩ := partner v hv
    have hle : vertexSum M D v + vertexSum M D u +
        (∑ k with (¬ (x k ↔ y k) ∧ ¬ M.AtVertex v k) ∧ ¬ M.AtVertex u k, D k) ≤
          ∑ k with ¬ (x k ↔ y k), D k := by
      convert vertexSum_add_le (M := M) (Q := fun h => ¬ (x h ↔ y h)) hN.nonneg hCrot hv hu hvu
    have hrest : 0 ≤
        ∑ h with (¬ (x h ↔ y h) ∧ ¬ M.AtVertex v h) ∧ ¬ M.AtVertex u h, D h :=
      Finset.sum_nonneg fun i _ => hN.nonneg i
    have hu1 := hN.one_le_vertexSum hu
    have hdv := hN.defect v hv
    simp only [vertexSum] at hv3 hle hu1
    have hbig : ∑ h with M.next (M.next h) = h, D h = 0 := by omega
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hN.nonneg i] at hbig
    have hrest0 :
        ∑ h with (¬ (x h ↔ y h) ∧ ¬ M.AtVertex v h) ∧ ¬ M.AtVertex u h, D h = 0 := by
      omega
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hN.nonneg i] at hrest0
    have hus : vertexSum M D u = 1 := by simp only [vertexSum]; omega
    obtain ⟨q, hqu, hq⟩ : ∃ q, M.AtVertex u q ∧ M.IsTip D q := by
      have h0 := hN.nonneg u
      have h1 := hN.nonneg (M.rot u)
      have h2 := hN.nonneg (M.rot (M.rot u))
      have h3 := hN.nonneg (M.rot (M.rot (M.rot u)))
      simp only [vertexSum] at hus
      have r := M.atVertex_refl u
      rcases (by omega : D u = 1 ∨ D (M.rot u) = 1 ∨ D (M.rot (M.rot u)) = 1 ∨
        D (M.rot (M.rot (M.rot u))) = 1) with e | e | e | e
      exacts [⟨_, r, by refine ⟨e, ?_, ?_, ?_⟩ <;> omega⟩,
        ⟨_, r.rot, by refine ⟨e, ?_, ?_, ?_⟩ <;> (try simp only [M.rot_four]) <;> omega⟩,
        ⟨_, r.rot.rot,
          by refine ⟨e, ?_, ?_, ?_⟩ <;> (try simp only [M.rot_four]) <;> omega⟩,
        ⟨_, r.rot.rot.rot,
          by refine ⟨e, ?_, ?_, ?_⟩ <;> (try simp only [M.rot_four]) <;> omega⟩]
    refine not_convex_concave hN.faceConstant hN.nonneg
      (fun k hk => hsquare k hk fun hb => by rw [hbig k (by simp [hb])] at hk; omega) hq
      (by omega) hdv fun k hkq hkv => ?_
    by_contra hb
    have hck := hN.corner_of_not_balanced hb
    have hk1 := hN.one_le_vertexSum hck
    have nq : ¬ M.AtVertex u k := fun e => by
      rcases hqu.symm.trans e with e | e | e | e
      exacts [hkq.1 e, hkq.2.1 e, hkq.2.2.1 e, hkq.2.2.2 e]
    have nv : ¬ M.AtVertex v k := fun e => by
      rcases e with e | e | e | e
      exacts [hkv.1 e, hkv.2.1 e, hkv.2.2.1 e, hkv.2.2.2 e]
    have hz : ∀ r, M.AtVertex k r → D r = 0 := fun r hr => hrest0 r (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨fun e => hck ((hr.iff (P := fun h => x h ↔ y h)
        fun h => by rw [hN.fst_rot, hN.snd_rot]).1 e), fun e => nv (e.trans hr.symm)⟩,
        fun e => nq (e.trans hr.symm)⟩)
    have r := M.atVertex_refl k
    simp only [vertexSum, hz _ r, hz _ r.rot, hz _ r.rot.rot, hz _ r.rot.rot.rot] at hk1
    omega
  · have hone : ∀ v, ¬ (x v ↔ y v) → vertexSum M D v = 1 := fun v hv => by
      have := hN.one_le_vertexSum hv
      by_contra hne1
      exact hthree ⟨v, hv, by omega⟩
    have htip : ∀ v, ¬ (x v ↔ y v) → M.IsTip D v ∨ M.IsTip D (M.rot v) ∨
        M.IsTip D (M.rot (M.rot v)) ∨ M.IsTip D (M.rot (M.rot (M.rot v))) := fun v hv => by
      have h0 := hN.nonneg v
      have h1 := hN.nonneg (M.rot v)
      have h2 := hN.nonneg (M.rot (M.rot v))
      have h3 := hN.nonneg (M.rot (M.rot (M.rot v)))
      have hs := hone v hv
      simp only [vertexSum] at hs
      rcases (by omega : D v = 1 ∨ D (M.rot v) = 1 ∨ D (M.rot (M.rot v)) = 1 ∨
        D (M.rot (M.rot (M.rot v))) = 1) with e | e | e | e
      · left; refine ⟨e, ?_, ?_, ?_⟩ <;> omega
      · right; left; refine ⟨e, ?_, ?_, ?_⟩ <;> (try simp only [M.rot_four]) <;> omega
      · right; right; left; refine ⟨e, ?_, ?_, ?_⟩ <;> (try simp only [M.rot_four]) <;> omega
      · right; right; right; refine ⟨e, ?_, ?_, ?_⟩ <;> (try simp only [M.rot_four]) <;> omega
    have hline : ∀ k, ∃ m : ℕ, ¬ (x (M.east^[m] k) ↔ y (M.east^[m] k)) ∨
        (D (M.east^[m] k) = 0 ∧ D (M.rot (M.east^[m] k)) = 0 ∧
        D (M.rot (M.rot (M.east^[m] k))) = 0 ∧
        D (M.rot (M.rot (M.rot (M.east^[m] k)))) = 0) := fun k => by
      obtain ⟨m, hm⟩ := hN.fst_line k
      refine ⟨m, ?_⟩
      by_cases hy : y (M.east^[m] k)
      · have hz : ∀ r, M.AtVertex (M.east^[m] k) r → D r = 0 := fun r hr =>
          hN.apply_eq_zero_of_both h4 ((hr.iff hN.fst_rot).2 hm) ((hr.iff hN.snd_rot).2 hy)
        have r := M.atVertex_refl (M.east^[m] k)
        exact Or.inr ⟨hz _ r, hz _ r.rot, hz _ r.rot.rot, hz _ r.rot.rot.rot⟩
      · exact Or.inl fun e => hy (e.1 hm)
    obtain ⟨h, hC, ht⟩ : ∃ h, ¬ (x h ↔ y h) ∧ M.IsTip D h := by
      obtain ⟨k, -, hj⟩ := hN.exists_jump hne true
      obtain ⟨m, hm⟩ := hN.fst_line k
      have hpos := hN.vertexSum_pos_of_jump hj (Or.inl hm)
      have hc : ¬ (x (M.east^[m] k) ↔ y (M.east^[m] k)) := fun e => by
        have hz : ∀ r, M.AtVertex (M.east^[m] k) r → D r = 0 := fun r hr =>
          hN.apply_eq_zero_of_both h4 ((hr.iff hN.fst_rot).2 hm)
            ((hr.iff hN.snd_rot).2 (e.1 hm))
        have r := M.atVertex_refl (M.east^[m] k)
        simp only [vertexSum, hz _ r, hz _ r.rot, hz _ r.rot.rot, hz _ r.rot.rot.rot] at hpos
        omega
      rcases htip _ hc with e | e | e | e
      exacts [⟨_, hc, e⟩, ⟨_, (hCrot _).2 hc, e⟩, ⟨_, (hCrot _).2 ((hCrot _).2 hc), e⟩,
        ⟨_, (hCrot _).2 ((hCrot _).2 ((hCrot _).2 hc)), e⟩]
    have hbal : ∀ k, ¬ ¬ (x k ↔ y k) → M.Balanced D k := fun k hk =>
      hN.balanced k (not_not.1 hk)
    by_cases hb : ∃ b, M.next (M.next b) = b ∧ 0 < D b
    · right
      obtain ⟨b, hb, hb0⟩ := hb
      have hnb : b ≠ M.next b := fun e => by
        have := congrArg M.colour e; simp [colour_next] at this
      obtain ⟨u, hu, hhu⟩ := partner h hC
      have hle : vertexSum M D h + vertexSum M D u +
          (∑ k with (¬ (x k ↔ y k) ∧ ¬ M.AtVertex h k) ∧ ¬ M.AtVertex u k, D k) ≤
            ∑ k with ¬ (x k ↔ y k), D k := by
        convert vertexSum_add_le (M := M) (Q := fun h => ¬ (x h ↔ y h)) hN.nonneg hCrot hC hu hhu
      have hrest : 0 ≤
          ∑ k with (¬ (x k ↔ y k) ∧ ¬ M.AtVertex h k) ∧ ¬ M.AtVertex u k, D k :=
        Finset.sum_nonneg fun i _ => hN.nonneg i
      have hbsub : ({b, M.next b} : Finset H) ⊆ ({k | M.next (M.next k) = k} : Finset H) :=
        fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> simp [hb]
      have hsum2 : ∑ k ∈ ({b, M.next b} : Finset H), D k = 2 * D b := by
        rw [Finset.sum_pair hnb, hN.faceConstant b]; ring
      have hble : 2 * D b ≤ ∑ k with M.next (M.next k) = k, D k := by
        rw [← hsum2]
        exact Finset.sum_le_sum_of_subset_of_nonneg hbsub fun i _ _ => hN.nonneg i
      rw [hone h hC, hone u hu] at hle
      have hsq : ∀ k, 0 < D k → M.IsSquareAt k ∨ k = b ∨ k = M.next b := by
        intro k hk
        by_contra hno
        have hk2 : M.next (M.next k) = k :=
          by_contra fun hnot => hno (Or.inl (hsquare k hk hnot))
        have hkb : k ∉ ({b, M.next b} : Finset H) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact fun e => hno (Or.inr e)
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := D)
          (Finset.insert_subset (by simp [hk2]) hbsub : insert k {b, M.next b} ⊆
            ({k | M.next (M.next k) = k} : Finset H)) fun i _ _ => hN.nonneg i
        rw [Finset.sum_insert hkb, hsum2] at this
        omega
      refine ⟨h, hC, ht, eq_bigon hN.faceConstant hN.nonneg hb hb0 hsq hCrot hbal
        (fun v hv => ?_) hline
        (by convert (show ∑ k with ¬ (x k ↔ y k), D k ≤ 2 by omega)) hC ht⟩
      have r := M.atVertex_refl v
      rcases htip v hv with e | e | e | e
      exacts [⟨_, r, e⟩, ⟨_, r.rot, e⟩, ⟨_, r.rot.rot, e⟩, ⟨_, r.rot.rot.rot, e⟩]
    · left
      have hS : IsSquareDomain M (fun k => ¬ (x k ↔ y k)) D :=
        ⟨hN.faceConstant, hN.nonneg,
          fun k hk => hsquare k hk fun e => hb ⟨k, e, hk⟩, hCrot, hbal, htip⟩
      obtain ⟨L, n, r1, r2, r3, r4, r5, r6⟩ := eq_indicator hS hline (by
        convert (show ∑ k with ¬ (x k ↔ y k), D k ≤ 4 by omega)) (h := h) hC ht
      exact ⟨h, L, n, hC, ht, r1, r2, r3, r4, r5, r6⟩

end IsNiceDomain

end DartMap

end FloerAnalysis
