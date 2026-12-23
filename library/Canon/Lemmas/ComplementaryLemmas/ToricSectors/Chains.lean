import Canon.Lemmas.ComplementaryLemmas.ToricSectors.Torus

/-!
# Chains with given charges on the torus

A chain of edges makes charges of one kind at its ends. Charges in a connected set of places are
the ends of a chain in the set, when there is an even number of them. So a chain whose charges lie
in two disjoint connected sets, an even number in each, is the sum of a chain in the first set, a
chain in the second and a chain without charges that patterns make up; the second set has to
contain a column and a row, for the homology of the torus.

## Main results

* `ComplementaryLemmas.ToricSectors.exists_near_far`: the decomposition of a chain.
* `ComplementaryLemmas.ToricSectors.joined_box`: a square is connected.
* `ComplementaryLemmas.ToricSectors.joined_meeting`: the outside of a ball is connected.
-/

open ToricCode

namespace ComplementaryLemmas.ToricSectors

variable {L : ℕ} {t : Bool}

/-- The charges of kind `t` that the edge makes lie in `H`. -/
def EndsIn (t : Bool) (H : Set (ZMod L × ZMod L)) (e : ZMod L × ZMod L × Fin 2) : Prop :=
  ∀ v, pattern L t v e ≠ 0 → v ∈ H

variable [NeZero L]

/-- Two places are joined in `H` when a chain of edges with ends in `H` makes charges there alone.
-/
def Joined (t : Bool) (H : Set (ZMod L × ZMod L)) (v w : ZMod L × ZMod L) : Prop :=
  ∃ b : ZMod L × ZMod L × Fin 2 → ZMod 2, (∀ e, b e ≠ 0 → EndsIn t H e) ∧
    ∀ u, pattern L t u ⬝ᵥ b = (Pi.single v 1 + Pi.single w 1 : ZMod L × ZMod L → ZMod 2) u

theorem Joined.refl (t : Bool) (H : Set (ZMod L × ZMod L)) (v : ZMod L × ZMod L) :
    Joined t H v v :=
  ⟨0, fun e h => absurd rfl h, fun v => by rw [dotProduct_zero, ZModModule.add_self]; rfl⟩

theorem Joined.symm {H : Set (ZMod L × ZMod L)} {v w : ZMod L × ZMod L} (h : Joined t H v w) :
    Joined t H w v := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, fun u => by rw [h, add_comm]⟩

omit [NeZero L] in
theorem ne_zero_or_of_add {b b' : ZMod L × ZMod L × Fin 2 → ZMod 2} {e : ZMod L × ZMod L × Fin 2}
    (h : (b + b') e ≠ 0) : b e ≠ 0 ∨ b' e ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (by rw [Pi.add_apply, hc.1, hc.2, add_zero])

theorem Joined.trans {H : Set (ZMod L × ZMod L)} {v w u : ZMod L × ZMod L} (h : Joined t H v w)
    (h' : Joined t H w u) : Joined t H v u := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨b', hb', h'⟩ := h'
  refine ⟨b + b', fun e he => (ne_zero_or_of_add he).elim (hb e) (hb' e), fun x => ?_⟩
  rw [dotProduct_add, h, h', ← Pi.add_apply, add_assoc, ← add_assoc (Pi.single w 1),
    ZModModule.add_self, zero_add]

/-- Neighbours in `H` are joined. -/
theorem joined_neighbour {H : Set (ZMod L × ZMod L)} {x y : ZMod L} (h : (x, y) ∈ H) :
    ((x + 1, y) ∈ H → Joined t H (x, y) (x + 1, y)) ∧
      ((x, y + 1) ∈ H → Joined t H (x, y) (x, y + 1)) := by
  have key {w : ZMod L × ZMod L} (hw : w ∈ H) (he : ∃ e, ∀ v, pattern L t v e =
      (Pi.single (x, y) 1 + Pi.single w 1 : _ → ZMod 2) v) : Joined t H (x, y) w := by
    obtain ⟨e, he⟩ := he
    refine ⟨Pi.single e 1, fun e' he' v hv => ?_, fun v => by rw [dotProduct_single_one, he]⟩
    obtain rfl : e' = e := by_contra fun hne => he' (Pi.single_eq_of_ne hne 1)
    rw [he] at hv
    by_contra hH
    have h1 : v ≠ (x, y) := fun h' => hH (h' ▸ h)
    have h2 : v ≠ w := fun h' => hH (h' ▸ hw)
    exact hv (by rw [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero])
  exact ⟨fun hw => key hw (exists_pattern_eq t x y).1, fun hw => key hw (exists_pattern_eq t x y).2⟩

/-- Charges at places that are all joined to `w` are the ends of a chain, up to a charge at `w`. -/
theorem exists_chain {H : Set (ZMod L × ZMod L)} {w : ZMod L × ZMod L}
    (β : ZMod L × ZMod L → ZMod 2) (h : ∀ v, β v ≠ 0 → Joined t H v w) :
    ∃ b : ZMod L × ZMod L × Fin 2 → ZMod 2, (∀ e, b e ≠ 0 → EndsIn t H e) ∧
      ∀ v, pattern L t v ⬝ᵥ b = β v + (Pi.single w (∑ v, β v) : ZMod L × ZMod L → ZMod 2) v := by
  choose! b hb hb' using h
  refine ⟨∑ s, β s • b s, fun e he => ?_, fun v => ?_⟩
  · rw [Finset.sum_apply] at he
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Pi.smul_apply, smul_eq_mul] at hs
    exact hb s (left_ne_zero_of_mul hs) e (right_ne_zero_of_mul hs)
  · have h1 : ∀ s, pattern L t v ⬝ᵥ (β s • b s) =
        β s * (Pi.single s 1 : ZMod L × ZMod L → ZMod 2) v +
          β s * (Pi.single w 1 : ZMod L × ZMod L → ZMod 2) v := fun s => by
      rw [dotProduct_smul, smul_eq_mul]
      by_cases h : β s = 0
      · rw [h, zero_mul, zero_mul, zero_mul, add_zero]
      · rw [hb' s h v, Pi.add_apply, mul_add]
    rw [dotProduct_sum, Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    congr 1
    · rw [Finset.sum_eq_single v]
      · rw [Pi.single_eq_same, mul_one]
      · exact fun s _ hs => by rw [Pi.single_eq_of_ne hs.symm, mul_zero]
      · exact fun h => absurd (Finset.mem_univ v) h
    · by_cases h : v = w
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]

/-- The charges of a chain add up to zero. -/
theorem sum_pattern_dotProduct (t : Bool) (b : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    ∑ v, pattern L t v ⬝ᵥ b = 0 := by
  have key (b : ZMod L × ZMod L × Fin 2 → ZMod 2) : ∑ v, pattern L false v ⬝ᵥ b = 0 := by
    have h := sum_starVec_eq_coboundary (L := L) fun _ => 1
    rw [Finset.filter_true_of_mem fun _ _ => rfl, coboundary_const] at h
    rw [← sum_dotProduct]
    exact (congrArg (· ⬝ᵥ b) h).trans (zero_dotProduct b)
  cases t
  · exact key b
  · rw [← key fun e => b (reflect e)]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun v => by
      rw [pattern_dotProduct_reflect]
      simp

/-- A chain without charges is made of patterns, up to a chain in the column `x₀` and the row
`y₀`. -/
theorem exists_loops {z : ZMod L × ZMod L × Fin 2 → ZMod 2} (hz : ∀ v, pattern L t v ⬝ᵥ z = 0)
    (x₀ y₀ : ZMod L) : ∃ (T : Finset (ZMod L × ZMod L)) (l : ZMod L × ZMod L × Fin 2 → ZMod 2),
      (∀ e, l e ≠ 0 → EndsIn t {v | v.1 = x₀ ∨ v.2 = y₀} e) ∧
        z = l + ∑ v ∈ T, pattern L (!t) v := by
  have key {z : ZMod L × ZMod L × Fin 2 → ZMod 2} (hz : IsCocycle z) (x₀ y₀ : ZMod L) :
      ∃ (T : Finset (ZMod L × ZMod L)) (l : ZMod L × ZMod L × Fin 2 → ZMod 2),
        (∀ e, l e ≠ 0 → EndsIn true {v | v.1 = x₀ ∨ v.2 = y₀} e) ∧
          z = l + ∑ v ∈ T, pattern L false v := by
    have hc := hz.add (isCocycle_classRep x₀ y₀ (rowSum z 0, colSum z 0))
    obtain ⟨f, hf⟩ := hc.exists_eq_coboundary
      (by rw [rowSum_add, rowSum_classRep]; exact ZModModule.add_self _)
      (by rw [colSum_add, colSum_classRep]; exact ZModModule.add_self _)
    refine ⟨Finset.univ.filter fun s => f s = 1, classRep x₀ y₀ (rowSum z 0, colSum z 0),
      fun e he v hv => ?_, ?_⟩
    · obtain ⟨x, y, d⟩ := e
      fin_cases d
      · left
        have hx : x = x₀ := by
          by_contra hne
          simp [classRep, loopH, loopV, hne] at he
        have hv' : faceVec L v (x, y, 0) ≠ 0 := hv
        rw [faceVec_apply_zero] at hv'
        by_contra hne
        rw [if_neg fun h => hne (by rw [← h, hx]), if_neg fun h => hne (by rw [← h, hx]),
          add_zero] at hv'
        exact hv' rfl
      · right
        have hy : y = y₀ := by
          by_contra hne
          simp [classRep, loopH, loopV, hne] at he
        have hv' : faceVec L v (x, y, 1) ≠ 0 := hv
        rw [faceVec_apply_one] at hv'
        by_contra hne
        rw [if_neg fun h => hne (by rw [← h, hy]), if_neg fun h => hne (by rw [← h, hy]),
          add_zero] at hv'
        exact hv' rfl
    · have h := sum_starVec_eq_coboundary f
      change ∑ s with f s = 1, pattern L false s = coboundary f at h
      rw [h, ← hf, add_comm z, ← add_assoc, ZModModule.add_self, zero_add]
  cases t
  · obtain ⟨T, l, hl, h⟩ := key (z := fun e => z (reflect e))
      ((isCocycle_iff_faceVec_dotProduct L _).mpr fun p =>
        (pattern_dotProduct_reflect true p z).trans (hz (-p))) (-x₀) (-y₀)
    refine ⟨T.map (Equiv.neg _).toEmbedding, fun e => l (reflect e), fun e he v hv => ?_,
      funext fun e => ?_⟩
    · have := hl _ he (-v) (by rw [pattern_reflect]; exact hv)
      simpa using this
    · have h' := congrFun h (reflect e)
      simp only [reflect_reflect] at h'
      rw [h', Pi.add_apply, Pi.add_apply, Finset.sum_map, Finset.sum_apply, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← pattern_reflect]
      simp
  · exact key ((isCocycle_iff_faceVec_dotProduct L z).mpr hz) x₀ y₀

open scoped Classical in
/-- A chain whose charges lie in two disjoint connected sets, an even number of them in the first,
is the sum of a chain in the first set, a chain in the second and patterns, when the second set
contains a column and a row. -/
theorem exists_near_far {G R : Set (ZMod L × ZMod L)} (hGR : Disjoint G R) {g r : ZMod L × ZMod L}
    {x₀ y₀ : ZMod L} (hG : ∀ v ∈ G, Joined t G v g) (hR : ∀ v ∈ R, Joined t R v r)
    (hxy : {v | v.1 = x₀ ∨ v.2 = y₀} ⊆ R)
    {b : ZMod L × ZMod L × Fin 2 → ZMod 2} (hb : ∀ v, pattern L t v ⬝ᵥ b ≠ 0 → v ∈ G ∪ R)
    (h0 : ∑ v with v ∈ G, pattern L t v ⬝ᵥ b = 0) :
    ∃ (b₁ b₂ : ZMod L × ZMod L × Fin 2 → ZMod 2) (T : Finset (ZMod L × ZMod L)),
      (∀ e, b₁ e ≠ 0 → EndsIn t G e) ∧ (∀ e, b₂ e ≠ 0 → EndsIn t R e) ∧
        b = b₁ + b₂ + ∑ v ∈ T, pattern L (!t) v := by
  have key {H : Set (ZMod L × ZMod L)} {w : ZMod L × ZMod L} (hH : ∀ v ∈ H, Joined t H v w)
      (h0 : ∑ v with v ∈ H, pattern L t v ⬝ᵥ b = 0) :
      ∃ b' : ZMod L × ZMod L × Fin 2 → ZMod 2, (∀ e, b' e ≠ 0 → EndsIn t H e) ∧
        ∀ v, pattern L t v ⬝ᵥ b' = if v ∈ H then pattern L t v ⬝ᵥ b else 0 := by
    obtain ⟨b', h1, h2⟩ := exists_chain (H := H) (w := w)
      (fun v => if v ∈ H then pattern L t v ⬝ᵥ b else 0)
      fun s hs => hH s (by_contra fun h => hs (if_neg h))
    refine ⟨b', h1, fun v => ?_⟩
    rw [h2, ← Finset.sum_filter, h0, Pi.single_zero, Pi.zero_apply, add_zero]
  have hsum : ∑ v with v ∈ R, pattern L t v ⬝ᵥ b = 0 := by
    have h1 := sum_pattern_dotProduct t b
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G), h0, zero_add] at h1
    rw [← h1]
    refine Finset.sum_subset (fun s hs => ?_) fun s hs hs' => ?_
    · simp only [Finset.mem_filter_univ] at hs ⊢
      exact fun h => Set.disjoint_left.mp hGR h hs
    · simp only [Finset.mem_filter_univ] at hs hs'
      exact by_contra fun h => (hb s h).elim hs hs'
  obtain ⟨b₁, h1, h1'⟩ := key hG h0
  obtain ⟨b₂, h2, h2'⟩ := key hR hsum
  obtain ⟨T, l, hl, hT⟩ := exists_loops (t := t) (z := b + b₁ + b₂) (fun s => by
    rw [dotProduct_add, dotProduct_add, h1', h2']
    by_cases hG' : s ∈ G
    · rw [if_pos hG', if_neg (Set.disjoint_left.mp hGR hG'), ZModModule.add_self, add_zero]
    · by_cases hR' : s ∈ R
      · rw [if_neg hG', if_pos hR', add_zero, ZModModule.add_self]
      · rw [if_neg hG', if_neg hR', add_zero, add_zero]
        exact by_contra fun h => (hb s h).elim hG' hR') x₀ y₀
  refine ⟨b₁, b₂ + l, T, h1, fun e he => (ne_zero_or_of_add he).elim (h2 e)
    fun h v hv => hxy (hl e h v hv), ?_⟩
  have h3 : b = (b + b₁ + b₂) + b₁ + b₂ := by
    have h4 (v : ZMod L × ZMod L × Fin 2 → ZMod 2) : v + v = 0 := ZModModule.add_self v
    calc b = b + (b₁ + b₁) + (b₂ + b₂) := by rw [h4, h4, add_zero, add_zero]
      _ = _ := by abel
  rw [hT] at h3
  rw [h3]
  abel

/-! ### Connected sets of places -/

/-- The places whose two offsets from `c` lie between `m` and `n`. -/
def box (c : ZMod L × ZMod L) (m n : ℤ) : Set (ZMod L × ZMod L) :=
  {v | ∃ i j : ℤ, (m ≤ i ∧ i ≤ n) ∧ (m ≤ j ∧ j ≤ n) ∧ v = (c.1 + i, c.2 + j)}

/-- Every place of a box is joined to the centre. -/
theorem joined_box (c : ZMod L × ZMod L) {m n : ℤ} (hm : m ≤ 0) (hn : 0 ≤ n)
    {v : ZMod L × ZMod L} (hv : v ∈ box c m n) : Joined t (box c m n) v c := by
  obtain ⟨i, j, hi, hj, rfl⟩ := hv
  have mem (i j : ℤ) (hi : m ≤ i ∧ i ≤ n) (hj : m ≤ j ∧ j ≤ n) :
      (c.1 + (i : ZMod L), c.2 + (j : ZMod L)) ∈ box c m n := ⟨i, j, hi, hj, rfl⟩
  have row (i : ℤ) (hi : m ≤ i ∧ i ≤ n) :
      Joined t (box c m n) (c.1 + i, c.2 + j) (c.1 + (0 : ℤ), c.2 + j) := by
    induction i using Int.induction_on with
    | zero => exact Joined.refl _ _ _
    | succ i ih =>
      have h1 := (joined_neighbour (t := t) (mem i j ⟨by omega, by omega⟩ hj)).1
      have h2 := mem (i + 1) j hi hj
      push_cast [← add_assoc] at h1 h2 ⊢
      exact (h1 h2).symm.trans (by simpa using ih ⟨by omega, by omega⟩)
    | pred i ih =>
      have h1 := (joined_neighbour (t := t) (mem (-i - 1) j hi hj)).1
      have h2 := mem (-i) j ⟨by omega, by omega⟩ hj
      push_cast at h1 h2 ⊢
      rw [add_assoc, sub_add_cancel] at h1
      exact (h1 h2).trans (by simpa using ih ⟨by omega, by omega⟩)
  have col (j : ℤ) (hj : m ≤ j ∧ j ≤ n) :
      Joined t (box c m n) (c.1 + (0 : ℤ), c.2 + j) (c.1 + (0 : ℤ), c.2 + (0 : ℤ)) := by
    induction j using Int.induction_on with
    | zero => exact Joined.refl _ _ _
    | succ j ih =>
      have h1 := (joined_neighbour (t := t) (mem 0 j ⟨hm, hn⟩ ⟨by omega, by omega⟩)).2
      have h2 := mem 0 (j + 1) ⟨hm, hn⟩ hj
      push_cast [← add_assoc] at h1 h2 ⊢
      exact (h1 h2).symm.trans (by simpa using ih ⟨by omega, by omega⟩)
    | pred j ih =>
      have h1 := (joined_neighbour (t := t) (mem 0 (-j - 1) ⟨hm, hn⟩ hj)).2
      have h2 := mem 0 (-j) ⟨hm, hn⟩ ⟨by omega, by omega⟩
      push_cast at h1 h2 ⊢
      rw [add_assoc, sub_add_cancel] at h1
      exact (h1 h2).trans (by simpa using ih ⟨by omega, by omega⟩)
  simpa using (row i hi).trans (col j hj)

/-- The places whose pattern has an edge that leaves a vertex of `R`. -/
def meeting (t : Bool) (R : Set (ZMod L × ZMod L)) : Set (ZMod L × ZMod L) :=
  {v | ∃ e, pattern L t v e ≠ 0 ∧ (e.1, e.2.1) ∈ R}

omit [NeZero L] in
/-- The pattern of a vertex of `R` has an edge that leaves it. -/
theorem subset_meeting (hL : 2 ≤ L) (t : Bool) (R : Set (ZMod L × ZMod L)) : R ⊆ meeting t R := by
  intro v hv
  refine ⟨(v.1, v.2, 0), ?_, hv⟩
  cases t
  · exact (starVec_apply_zero_eq_zero_iff L hL v v.1 v.2).not.mpr (by simp)
  · exact (faceVec_apply_zero_eq_zero_iff L hL v v.1 v.2).not.mpr (by simp)

/-- Any two places whose patterns meet the outside of a ball smaller than the torus are joined by a
chain whose ends are such places. -/
theorem joined_meeting {k : ℕ} (hL : 2 * k + 2 ≤ L) (c : ZMod L × ZMod L)
    {v w : ZMod L × ZMod L} (hv : v ∈ meeting t {u | k < steps u c})
    (hw : w ∈ meeting t {u | k < steps u c}) : Joined t (meeting t {u | k < steps u c}) v w := by
  set R : Set (ZMod L × ZMod L) := {u | k < steps u c}
  have hsub := subset_meeting (by omega) t R
  have heq {v w : ZMod L × ZMod L} (h : Joined t (meeting t R) v w) :
      {u | Joined t (meeting t R) v u} = {u | Joined t (meeting t R) w u} :=
    Set.ext fun u => ⟨h.symm.trans, h.trans⟩
  obtain ⟨t₀, h0⟩ := exists_eq_of_outside hL c (fun v => {w | Joined t (meeting t R) v w})
    fun x y h => ⟨fun h' => (heq ((joined_neighbour (hsub h)).1 (hsub h'))).symm,
      fun h' => (heq ((joined_neighbour (hsub h)).2 (hsub h'))).symm⟩
  have key (v) (hv : v ∈ meeting t R) : {u | Joined t (meeting t R) v u} = t₀ := by
    obtain ⟨e, he, hR⟩ := hv
    rw [← h0 _ hR]
    have hv : v ∈ meeting t R := ⟨e, he, hR⟩
    have hR' := hsub hR
    obtain ⟨i, j, hij, h⟩ := eq_or_of_pattern he
    rw [h] at hR' ⊢
    obtain ⟨x, y⟩ := v
    rcases hij with hij | hij | hij <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hij <;> cases t <;>
      simp only [cond_true, cond_false, add_zero, sub_zero] at hR' ⊢
    · exact heq (by simpa using ((joined_neighbour hR').1 (by simpa using hv)).symm)
    · exact heq ((joined_neighbour hv).1 hR')
    · exact heq (by simpa using ((joined_neighbour hR').2 (by simpa using hv)).symm)
    · exact heq ((joined_neighbour hv).2 hR')
  have : w ∈ {u | Joined t (meeting t R) v u} := by
    rw [key v hv, ← key w hw]
    exact Joined.refl _ _ w
  exact this

end ComplementaryLemmas.ToricSectors
