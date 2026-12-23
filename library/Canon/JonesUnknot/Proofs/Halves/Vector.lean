/-
The state sum of a disc of a knot diagram as a vector.
-/
import Canon.JonesUnknot.Proofs.Halves.Terms

/-!
# The vector of a disc

The state sum of a disc with at most eight places on its rim is a combination of the matchings of
these places without crossings: of 1, 2, 5 or 14 matchings.  A new crossing on the rim changes its
coefficients by a fixed linear map.

* `RefinedNotions.JonesUnknot.Disc.matchings`: the matchings.
* `RefinedNotions.JonesUnknot.Disc.HasVector`: the coefficients of the state sum.
* `RefinedNotions.JonesUnknot.Disc.HasVector.attach`: a new crossing.
* `RefinedNotions.JonesUnknot.Disc.HasVector.sumWith_eq`: the state sum from its coefficients.
-/

namespace RefinedNotions

namespace JonesUnknot

open EndMatching

namespace Disc

variable {X : Type*} [DecidableEq X] {r : ℕ} {κ : ℕ → ℕ} {A : Disc} {φ : ℕ → X} {M : X → X}
  {b : Bool}

variable {R : Type*} [CommRing R] {x : Rˣ} {v : List ℕ → R}

/-- The matchings without crossings of up to eight places on a circle, each as the list of the
partners of the places. -/
def matchingList : ℕ → List (List ℕ)
  | 0 => [[]]
  | 2 => [[1, 0]]
  | 4 => [[1, 0, 3, 2], [3, 2, 1, 0]]
  | 6 => [[1, 0, 3, 2, 5, 4], [1, 0, 5, 4, 3, 2], [3, 2, 1, 0, 5, 4], [5, 2, 1, 4, 3, 0],
      [5, 4, 3, 2, 1, 0]]
  | 8 => [[1, 0, 3, 2, 5, 4, 7, 6], [1, 0, 3, 2, 7, 6, 5, 4], [1, 0, 5, 4, 3, 2, 7, 6],
      [1, 0, 7, 4, 3, 6, 5, 2], [1, 0, 7, 6, 5, 4, 3, 2], [3, 2, 1, 0, 5, 4, 7, 6],
      [3, 2, 1, 0, 7, 6, 5, 4], [5, 2, 1, 4, 3, 0, 7, 6], [5, 4, 3, 2, 1, 0, 7, 6],
      [7, 2, 1, 4, 3, 6, 5, 0], [7, 2, 1, 6, 5, 4, 3, 0], [7, 4, 3, 2, 1, 6, 5, 0],
      [7, 6, 3, 2, 5, 4, 1, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
  | _ => []

/-- The set of the matchings without crossings of up to eight places on a circle. -/
def matchings (m : ℕ) : Finset (List ℕ) := (matchingList m).toFinset

/-- The places of the new rim after a smoothing `s` of a new crossing with the label `b`. -/
def attachedList (m r : ℕ) (b s : Bool) (κ : List ℕ) : List ℕ :=
  (List.range (m + 4 - 2 * r)).map (attached r b s fun i => κ.getD i 0)

/-- The number of circles that a smoothing `s` of a new crossing with the label `b` closes. -/
def attachedLoops (r : ℕ) (b s : Bool) (κ : List ℕ) : ℕ :=
  closed (extended r fun i => κ.getD i 0) (smoothed b s 0)

/-- The state sum of a disc as a vector: `v` gives its coefficients at the matchings of the places
of the rim. -/
def HasVector (A : Disc) (x : Rˣ) (v : List ℕ → R) : Prop :=
  ∀ ⦃X : Type⦄ [DecidableEq X] ⦃φ : ℕ → X⦄ ⦃M : X → X⦄ ⦃F : (X → X) → R⦄, A.HasArcs φ M →
    (∀ N N' : X → X, (∀ z, (∀ d < 4 * A.size, φ d ≠ z) → N z = N' z) → F N = F N') →
    totalWith (-(x : R) - ((x⁻¹ : Rˣ) : R)) F M (A.steps (x : R) φ) =
      ∑ κ ∈ matchings A.rim.length, v κ * F (rejoin M (A.outer φ M) fun i => κ.getD i 0)

/-- The vector of a disc with one more crossing, from that of the disc, with `m` places. -/
def attachVector (x : Rˣ) (m r : ℕ) (b : Bool) (v : List ℕ → R) (κ' : List ℕ) : R :=
  ∑ κ ∈ matchings m, v κ *
    ((if attachedList m r b false κ = κ' then
        (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ attachedLoops r b false κ else 0) +
      if attachedList m r b true κ = κ' then
        (x : R) * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ attachedLoops r b true κ else 0)

/-- There are no lists for other numbers of places. -/
theorem mem_of_mem_matchings : ∀ {m : ℕ} {κ : List ℕ}, κ ∈ matchings m → m ∈ [0, 2, 4, 6, 8]
  | 0, _, _ | 2, _, _ | 4, _, _ | 6, _, _ | 8, _, _ => by decide
  | 1, κ, h | 3, κ, h | 5, κ, h | 7, κ, h | _ + 9, κ, h => absurd h (Finset.notMem_empty κ)

/-- The lists are those of matchings. -/
theorem isFree_of_mem_matchings {m : ℕ} {κ : List ℕ} (h : κ ∈ matchings m) :
    IsFree {i | i < m} fun i => κ.getD i 0 := by
  have key : ∀ m ∈ [0, 2, 4, 6, 8], ∀ κ ∈ matchings m, ∀ i < m,
      κ.getD i 0 < m ∧ κ.getD i 0 ≠ i ∧ κ.getD (κ.getD i 0) 0 = i := by decide +kernel
  have hm := mem_of_mem_matchings h
  exact ⟨fun i hi => (key m hm κ h i hi).1, fun i hi => (key m hm κ h i hi).2.1,
    fun i hi => (key m hm κ h i hi).2.2⟩

/-- A new crossing leaves matchings without crossings. -/
theorem attachedList_mem {m r : ℕ} (hr : r < 4) (hm : m + 4 - 2 * r ≤ 8) (hrm : r ≤ m) {κ : List ℕ}
    (h : κ ∈ matchings m) (b s : Bool) : attachedList m r b s κ ∈ matchings (m + 4 - 2 * r) := by
  have key : ∀ m ∈ [0, 2, 4, 6, 8], ∀ r < 4, r ≤ m → m + 4 - 2 * r ≤ 8 → ∀ κ ∈ matchings m,
      ∀ b s : Bool, attachedList m r b s κ ∈ matchings (m + 4 - 2 * r) := by decide +kernel
  exact key m (mem_of_mem_matchings h) r hr hrm hm κ h b s

/-- The new places of the rim matter only. -/
theorem rejoin_congr {N : X → X} {l : List X} {κ' : ℕ → ℕ} (h : ∀ i < l.length, κ i = κ' i) :
    rejoin N l κ = rejoin N l κ' := by
  funext z
  unfold rejoin
  split_ifs with hz
  · rw [h _ (List.idxOf_lt_length_of_mem hz)]
  · rfl

/-- The coefficients at the matchings matter only. -/
theorem HasVector.congr {v' : List ℕ → R} (h : A.HasVector x v)
    (hv : ∀ κ ∈ matchings A.rim.length, v κ = v' κ) : A.HasVector x v' :=
  fun _ _ _ _ _ hM hF => (h hM hF).trans (Finset.sum_congr rfl fun κ hκ => by rw [hv κ hκ])

/-- Sums over the matchings. -/
theorem sum_matchings (m : ℕ) (f : List ℕ → R) :
    ∑ κ ∈ matchings m, f κ = ((matchingList m).map f).sum := by
  refine List.sum_toFinset f ?_
  by_cases hm : m ∈ [0, 2, 4, 6, 8]
  · revert m
    decide +kernel
  · rw [List.eq_nil_iff_forall_not_mem.2 fun κ h =>
      hm (mem_of_mem_matchings (List.mem_toFinset.2 h))]
    exact List.nodup_nil

/-- The coefficients of a disc as terms. -/
theorem HasVector.hasTerms (h : A.HasVector x v) : A.HasTerms x
    ((matchingList A.rim.length).map fun κ => (v κ, fun i => κ.getD i 0)) := by
  refine ⟨fun t ht => ?_, fun X _ φ M F hM hF => ?_⟩
  · obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 ht
    exact isFree_of_mem_matchings (List.mem_toFinset.2 hκ)
  · rw [h hM hF, sum_matchings, List.map_map]
    rfl

/-- The coefficients from the terms of a disc. -/
theorem HasTerms.hasVector {ts : List (R × (ℕ → ℕ))} (h : A.HasTerms x ts)
    (hts : ∀ t ∈ ts, (List.range A.rim.length).map t.2 ∈ matchings A.rim.length) :
    A.HasVector x fun κ =>
      (ts.map fun t => if (List.range A.rim.length).map t.2 = κ then t.1 else 0).sum := by
  intro X _ φ M F hM hF
  rw [h.2 hM hF]
  have hF' : ∀ t ∈ ts, F (rejoin M (A.outer φ M) t.2) = F (rejoin M (A.outer φ M) fun i =>
      ((List.range A.rim.length).map t.2).getD i 0) := fun t ht => by
    refine congrArg F (rejoin_congr fun i hi => ?_)
    have hi : i < A.rim.length := by simpa [outer] using hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  clear h
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
      fun t' ht' => hF' t' (List.mem_cons_of_mem _ ht'), hF' t (List.mem_cons_self ..)]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, if_pos (hts t (List.mem_cons_self ..))]

/-- **The vector of a disc with one more crossing.** -/
theorem HasVector.attach (h : A.HasVector x v) (hA : A.IsWellFormed) (hnd : A.rim.Nodup)
    (hr : r < 4) (hrm : r ≤ A.rim.length) (hm : A.rim.length + 4 - 2 * r ≤ 8) (b : Bool) :
    (A.attach r b).HasVector x (attachVector x A.rim.length r b v) := by
  have hlen := length_rim_attach_sub (A := A) (b := b) hr.le hrm
  have h1 := (h.hasTerms.attach hA hnd hr hrm b).hasVector fun t ht => by
    obtain ⟨t', ht', ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 ht'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rw [hlen]
    obtain rfl | rfl := ht <;> exact attachedList_mem hr hm hrm (List.mem_toFinset.2 hκ) b _
  refine h1.congr fun κ' _ => ?_
  rw [attachVector, sum_matchings, List.map_flatMap, List.flatMap_def, List.sum_flatten,
    List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun κ _ => ?_)
  simp [smoothedTerm, hlen, attachedList, attachedLoops, mul_add]

/-- The vector of a disc with a single crossing. -/
theorem hasVector_single (x : Rˣ) (b : Bool) :
    (single b).HasVector x (attachVector x 0 0 b fun _ => 1) := by
  refine HasVector.attach (A := ⟨0, [], [], []⟩) (r := 0) ?_ ⟨rfl, by simp, by simp⟩ List.nodup_nil
    (by decide) le_rfl (by decide) b
  intro X _ φ M F _ _
  have : rejoin M (outer ⟨0, [], [], []⟩ φ M) (fun i => ([] : List ℕ).getD i 0) = M := by
    funext z
    exact if_neg List.not_mem_nil
  show F M = ∑ κ ∈ {[]}, _
  rw [Finset.sum_singleton, this, one_mul]

/-- The matching of the places before the rim is turned by `p`. -/
def turnBack (m p : ℕ) (κ : List ℕ) : List ℕ :=
  (List.range m).map fun i => (κ.getD ((i + (m - p)) % m) 0 + p) % m

/-- Turning the rim back permutes the matchings without crossings. -/
theorem turnBack_mem {m p : ℕ} (hp : p < m) {κ : List ℕ} (h : κ ∈ matchings m) :
    turnBack m p κ ∈ matchings m ∧ turnBack m (m - p) (turnBack m p κ) = κ ∧
      turnBack m (m - p) κ ∈ matchings m ∧ turnBack m p (turnBack m (m - p) κ) = κ := by
  have key : ∀ m ∈ [0, 2, 4, 6, 8], ∀ p < m, ∀ κ ∈ matchings m,
      turnBack m p κ ∈ matchings m ∧ turnBack m (m - p) (turnBack m p κ) = κ ∧
        turnBack m (m - p) κ ∈ matchings m ∧ turnBack m p (turnBack m (m - p) κ) = κ := by
    decide +kernel
  exact key m (mem_of_mem_matchings h) p hp κ h

/-- **The vector of a disc whose rim is turned.** -/
theorem HasVector.rotate (h : A.HasVector x v) (hA : A.IsWellFormed) (hnd : A.rim.Nodup) {p : ℕ}
    (hp : p < A.rim.length) :
    (A.rotate p).HasVector x fun κ => v (turnBack A.rim.length p κ) := by
  set m := A.rim.length with hm
  have hlen : (A.rotate p).rim.length = m := List.length_rotate _ _
  have key : ∀ κ : List ℕ, (List.range m).map (turnedPartner m p fun i => κ.getD i 0) =
      turnBack m (m - p) κ := fun κ => by
    rw [turnBack, show m - (m - p) = p by omega]
    rfl
  refine ((h.hasTerms.rotate hA hnd hp).hasVector fun t ht => ?_).congr fun κ' hκ' => ?_
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 ht'
    rw [hlen, key]
    exact (turnBack_mem hp (List.mem_toFinset.2 hκ)).2.2.1
  · rw [hlen] at hκ' ⊢
    obtain ⟨h1, h2, -⟩ := turnBack_mem hp hκ'
    simp only [List.map_map, Function.comp_def, ← hm, key]
    refine (sum_matchings m fun κ => if turnBack m (m - p) κ = κ' then v κ else 0).symm.trans
      ((Finset.sum_eq_single_of_mem _ h1 fun κ hκ h3 => if_neg fun e => h3 ?_).trans (if_pos h2))
    rw [← e, (turnBack_mem hp hκ).2.2.2]

/-- The darts that the arcs and the rim of a code name. -/
def darts (A : Disc) : List ℕ := endsOf A.edges ++ A.rim

/-- The ends of the pairs of two lists side by side. -/
theorem perm_endsOf_zip {X : Type*} : ∀ {l l' : List X}, l.length = l'.length →
    (endsOf (l.zip l')).Perm (l ++ l')
  | [], [], _ => List.Perm.refl _
  | a :: l, a' :: l', h => by
    have ih := perm_endsOf_zip (l := l) (l' := l') (by simpa using h)
    show (a :: a' :: endsOf (l.zip l')).Perm _
    exact ((ih.cons a').trans List.perm_middle.symm).cons a

/-- A disc with one more crossing names four more darts. -/
theorem perm_darts_attach (hr : r ≤ 4) (hrm : r ≤ A.rim.length) :
    (A.attach r b).darts.Perm (A.darts ++ List.range' (4 * A.size) 4) := by
  have h1 : (endsOf (A.attach r b).edges).Perm
      (endsOf A.edges ++ (A.rim.take r ++ List.range' (4 * A.size) r)) := by
    show (endsOf (A.edges ++ _)).Perm _
    rw [endsOf, List.flatMap_append]
    refine List.Perm.append_left _ ((perm_endsOf_zip ?_).trans
      ((List.reverse_perm _).append_left _))
    simpa using hrm
  have h2 : List.range' (4 * A.size) 4 =
      List.range' (4 * A.size) r ++ List.range' (4 * A.size + r) (4 - r) := by
    rw [List.range'_append_1, Nat.add_sub_cancel' hr]
  refine (h1.append_right _).trans ?_
  show (_ ++ (List.range' (4 * A.size + r) (4 - r) ++ A.rim.drop r)).Perm _
  rw [h2, darts]
  conv_rhs => rw [← List.take_append_drop r A.rim]
  simp only [List.append_assoc]
  refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
  rw [← List.append_assoc]
  exact List.perm_append_comm

/-- The codes that arise by adding crossings name each dart once. -/
theorem IsGrown.nodup_darts {m : ℕ} (h : IsGrown m A) : A.darts.Nodup := by
  induction h with
  | single b => decide +revert
  | @rotate A h p ih => exact ((List.rotate_perm _ _).append_left _).nodup_iff.2 ih
  | @attach A h r h0 h4 hr b hm ih =>
    have hA := h.isWellFormed
    refine (perm_darts_attach h4.le hr.le).nodup_iff.2
      (List.nodup_append.2 ⟨ih, List.nodup_range', fun d hd d' hd' e => ?_⟩)
    have h1 : d < 4 * A.size := by
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨e, he, hd⟩ := List.mem_flatMap.1 hd
        have := hA.edge_lt e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      · exact hA.rim_lt d hd
    have := List.mem_range'_1.1 hd'
    omega
/-- The codes that arise by adding crossings name each dart once on the rim. -/
theorem IsGrown.nodup_rim {m : ℕ} (h : IsGrown m A) : A.rim.Nodup :=
  (List.nodup_append.1 h.nodup_darts).2.1

/-- Joining short arcs at their free ends. -/
theorem glueAll_inr (ps : List (ℕ × ℕ)) (hnd : (endsOf ps).Nodup) {N : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (hN : ∀ d ∈ endsOf ps, N (.inl d) = .inr d ∧ N (.inr d) = .inl d) :
    (∀ e ∈ ps, glueAll N (renamed .inr ps) (.inl e.1) = .inl e.2 ∧
        glueAll N (renamed .inr ps) (.inl e.2) = .inl e.1) ∧
      ∀ z, (∀ d ∈ endsOf ps, z ≠ .inl d) → glueAll N (renamed .inr ps) z = N z := by
  induction ps generalizing N with
  | nil => exact ⟨by simp, fun _ _ => rfl⟩
  | cons p r ih =>
    have hends : endsOf (p :: r) = p.1 :: p.2 :: endsOf r := rfl
    rw [hends] at hnd hN
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hne, h1⟩, h2, hr⟩ := hnd
    have e1 := hN p.1 (by simp)
    have e2 := hN p.2 (by simp)
    have hg : ∀ z, glue N (.inr p.1) (.inr p.2) z =
        if z = .inl p.1 then .inl p.2 else if z = .inl p.2 then .inl p.1 else N z := fun z => by
      rw [glue, e1.2, e2.2]
    obtain ⟨i1, i2⟩ := ih hr (N := glue N (.inr p.1) (.inr p.2)) fun d hd => by
      have hd1 : d ≠ p.1 := fun e => h1 (e ▸ hd)
      have hd2 : d ≠ p.2 := fun e => h2 (e ▸ hd)
      have := hN d (by simp [hd])
      simp [hg, hd1, hd2, this]
    refine ⟨fun e he => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · refine ⟨(i2 _ fun d hd e' => ?_).trans ?_, (i2 _ fun d hd e' => ?_).trans ?_⟩
        · exact h1 (Sum.inl_injective e' ▸ hd)
        · rw [hg, if_pos rfl]
        · exact h2 (Sum.inl_injective e' ▸ hd)
        · rw [hg, if_neg fun e' => hne (Sum.inl_injective e').symm, if_pos rfl]
      · exact i1 e he
    · rw [hends] at hz
      refine (i2 z fun d hd => hz d (by simp [hd])).trans ?_
      rw [hg, if_neg (hz _ (by simp)), if_neg (hz _ (by simp))]

/-- The arcs of a disc in its state sum. -/
theorem hasArcs_arcs (h : A.darts.Nodup) :
    A.HasArcs .inl A.arcs ∧ A.outer .inl A.arcs = A.rim.map .inr := by
  obtain ⟨h1, -, h3⟩ := List.nodup_append.1 h
  obtain ⟨e1, e2⟩ := glueAll_inr A.edges h1 (N := Sum.swap) fun d _ => ⟨rfl, rfl⟩
  have hrim : ∀ d ∈ A.rim, A.arcs (.inl d) = .inr d := fun d hd =>
    e2 _ fun d' hd' e => h3 d' hd' d hd (Sum.inl_injective e).symm
  refine ⟨⟨fun d _ d' _ e => Sum.inl_injective e, fun e he => e1 e he, fun d hd => ?_⟩,
    List.map_congr_left hrim⟩
  rw [hrim d hd]
  exact ⟨fun _ _ => Sum.inr_ne_inl, e2 _ fun _ _ => Sum.inr_ne_inl⟩

/-- **The state sum of a disc from its vector.** -/
theorem HasVector.sumWith_eq (h : A.HasVector x v) (hd : A.darts.Nodup)
    {F : (ℕ ⊕ ℕ → ℕ ⊕ ℕ) → R} (hF : ∀ N N' : ℕ ⊕ ℕ → ℕ ⊕ ℕ,
      (∀ z, (∀ d < 4 * A.size, .inl d ≠ z) → N z = N' z) → F N = F N') :
    A.sumWith x F = ∑ κ ∈ matchings A.rim.length,
      v κ * F (rejoin A.arcs (A.rim.map .inr) fun i => κ.getD i 0) := by
  obtain ⟨h1, h2⟩ := hasArcs_arcs hd
  rw [sumWith, h h1 hF, h2]

end Disc

end JonesUnknot

end RefinedNotions
