/-
A disc of a knot diagram with a new crossing, after its own crossings are smoothed.
-/
import Canon.JonesUnknot.Proofs.Halves.StateSum
import Mathlib.Data.List.GetD

/-!
# A new crossing on the rim of a smoothed disc

When the crossings of a disc are smoothed, its arcs join the places of the rim in pairs.  A new
crossing on the rim, smoothed as well, leaves such a matching of the places of the new rim.  This
matching is found with labels for the four darts of the crossing and the places of the new rim.

* `RefinedNotions.JonesUnknot.attached`: the matching of the places of the new rim.
* `RefinedNotions.JonesUnknot.Disc.rejoin_attach`: the smoothed crossing in a diagram with this disc.
-/

namespace RefinedNotions

namespace JonesUnknot

open EndMatching

variable {X : Type*} [DecidableEq X]

/-- The matching `M`, in which the ends in the list `l` are matched anew: the partner of the end at
the place `i` is at the place `κ i`. -/
def rejoin (M : X → X) (l : List X) (κ : ℕ → ℕ) (z : X) : X :=
  if z ∈ l then l.getD (κ (l.idxOf z)) z else M z

/-- The new partner of an end in the list. -/
theorem rejoin_getElem {M : X → X} {l : List X} {κ : ℕ → ℕ} (hl : l.Nodup) {i : ℕ}
    (hi : i < l.length) (hj : κ i < l.length) : rejoin M l κ l[i] = l[κ i] := by
  rw [rejoin, if_pos (List.getElem_mem hi), hl.idxOf_getElem i hi, List.getD_eq_getElem _ _ hj]

/-- The other ends keep their partners. -/
theorem rejoin_of_notMem {M : X → X} {l : List X} {κ : ℕ → ℕ} {z : X} (hz : z ∉ l) :
    rejoin M l κ z = M z := if_neg hz

/-- The label of a place of the rim, when its first `r` places are at the darts `r - 1`, …, `0` of a
new crossing; these have the labels `0` to `3`, and the places of the new rim those from `4` on. -/
def rimLabel (r i : ℕ) : ℕ := if i < r then r - 1 - i else i + 8 - 2 * r

/-- The ends at a new crossing and on the new rim, before the crossing is smoothed. -/
def extended (r : ℕ) (κ : ℕ → ℕ) (z : ℕ) : ℕ :=
  if z < r then rimLabel r (κ (r - 1 - z))
  else if z < 4 then z + 4 - r
  else if z < 8 - r then z + r - 4
  else rimLabel r (κ (z + 2 * r - 8))

variable {r m : ℕ} {κ : ℕ → ℕ}

/-- The partner of a place of the old rim. -/
theorem extended_rimLabel (hr : r ≤ 4) (i : ℕ) :
    extended r κ (rimLabel r i) = rimLabel r (κ i) := by
  unfold extended
  by_cases hi : i < r
  · have : rimLabel r i = r - 1 - i := if_pos hi
    rw [this, if_pos (by omega), show r - 1 - (r - 1 - i) = i by omega]
  · have : rimLabel r i = i + 8 - 2 * r := if_neg hi
    rw [this, if_neg (by omega), if_neg (by omega), if_neg (by lia),
      show i + 8 - 2 * r + 2 * r - 8 = i by omega]

/-- The labels are those of the old rim, the other darts of the crossing, and their places on the
new rim. -/
theorem label_cases (hr : r ≤ 4) (hm : r ≤ m) {z : ℕ} (hz : z < m + 8 - 2 * r) :
    (∃ i < m, rimLabel r i = z) ∨ (r ≤ z ∧ z < 4 ∧ extended r κ z = z + 4 - r) ∨
      4 ≤ z ∧ z < 8 - r ∧ extended r κ z = z + r - 4 := by
  by_cases h1 : z < r
  · exact .inl ⟨r - 1 - z, by omega, (if_pos (by omega)).trans (by lia)⟩
  by_cases h2 : z < 4
  · exact .inr (.inl ⟨by omega, h2, by rw [extended, if_neg h1, if_pos h2]⟩)
  by_cases h3 : z < 8 - r
  · exact .inr (.inr ⟨by omega, h3, by rw [extended, if_neg h1, if_neg h2, if_pos h3]⟩)
  · exact .inl ⟨z + 2 * r - 8, by omega, (if_neg (by lia)).trans (by lia)⟩

/-- The labels of the places of the rim. -/
theorem rimLabel_lt (hr : r ≤ 4) (hm : r ≤ m) {i : ℕ} (hi : i < m) :
    rimLabel r i < m + 8 - 2 * r := by
  unfold rimLabel
  split_ifs <;> omega

/-- Different places of the rim have different labels. -/
theorem rimLabel_injective (hr : r ≤ 4) : Function.Injective (rimLabel r) := fun i j h => by
  unfold rimLabel at h
  split_ifs at h <;> omega

/-- All labels are matched. -/
theorem isFree_extended (h : IsFree {i | i < m} κ) (hr : r ≤ 4) (hm : r ≤ m) :
    IsFree {z | z < m + 8 - 2 * r} (extended r κ) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;>
    obtain ⟨i, hi, rfl⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ := label_cases (κ := κ) hr hm hz
  · rw [extended_rimLabel hr]
    exact rimLabel_lt hr hm (h.mem i hi)
  · rw [e, Set.mem_ofPred_eq]
    omega
  · rw [e, Set.mem_ofPred_eq]
    omega
  · rw [extended_rimLabel hr]
    exact fun e => h.ne i hi (rimLabel_injective hr e)
  · lia
  · lia
  · rw [extended_rimLabel hr, extended_rimLabel hr, h.inv i hi]
  · rw [e, extended, if_neg (by omega), if_neg (by lia), if_pos (by omega)]
    omega
  · rw [e, extended, if_neg (by lia), if_pos (by omega)]
    lia

/-- The places of the new rim after the crossing is smoothed. -/
def attached (r : ℕ) (b s : Bool) (κ : ℕ → ℕ) (i : ℕ) : ℕ :=
  glueAll (extended r κ) (Disc.smoothed b s 0) (i + 4) - 4

namespace Disc

/-- The matching `M` has the arcs of the disc `A`, whose darts have the names `φ`, and the arcs on
the rim of `A` lead out of the disc. -/
structure HasArcs (A : Disc) (φ : ℕ → X) (M : X → X) : Prop where
  /-- Different darts have different names. -/
  injOn : ∀ d < 4 * A.size, ∀ d' < 4 * A.size, φ d = φ d' → d = d'
  /-- The arcs of the disc join its darts. -/
  edge : ∀ e ∈ A.edges, M (φ e.1) = φ e.2 ∧ M (φ e.2) = φ e.1
  /-- The arcs on the rim lead out of the disc. -/
  rim : ∀ d ∈ A.rim, (∀ d' < 4 * A.size, M (φ d) ≠ φ d') ∧ M (M (φ d)) = φ d

/-- The ends outside the disc of the arcs on its rim. -/
def outer (A : Disc) (φ : ℕ → X) (M : X → X) : List X := A.rim.map fun d => M (φ d)

variable {A : Disc} {φ : ℕ → X} {M : X → X} {b t s : Bool}

/-- The rim of a disc with one more crossing names different darts. -/
theorem nodup_rim_attach (hA : A.IsWellFormed) (hnd : A.rim.Nodup) : (A.attach r b).rim.Nodup := by
  refine List.nodup_append.2 ⟨List.nodup_range', (List.drop_sublist _ _).nodup hnd, ?_⟩
  intro d hd d' hd' e
  have h1 := hA.rim_lt d' (List.mem_of_mem_drop hd')
  rw [List.mem_range'] at hd
  lia

omit [DecidableEq X] in
/-- The new arcs of a disc with one more crossing. -/
theorem HasArcs.attach_apply (h : (A.attach r b).HasArcs φ M) (hr : r ≤ A.rim.length) {i : ℕ}
    (hi : i < r) : M (φ (A.rim.getD i 0)) = φ (4 * A.size + (r - 1 - i)) ∧
      M (φ (4 * A.size + (r - 1 - i))) = φ (A.rim.getD i 0) := by
  refine h.edge (A.rim.getD i 0, 4 * A.size + (r - 1 - i)) (List.mem_append_right _ ?_)
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp; lia, ?_⟩
  rw [List.getElem_zip]
  refine Prod.ext ?_ ?_
  · rw [List.getD_eq_getElem _ _ (hi.trans_le hr), List.getElem_take]
  · simp

omit [DecidableEq X] in
/-- A disc is read in a matching as a part of a larger one. -/
theorem HasArcs.of_attach (h : (A.attach r b).HasArcs φ M) (hr4 : r ≤ 4)
    (hr : r ≤ A.rim.length) : A.HasArcs φ M := by
  have hsize : 4 * (A.attach r b).size = 4 * A.size + 4 := rfl
  refine ⟨fun d hd d' hd' => h.injOn d (by omega) d' (by lia), fun e he =>
    h.edge e (List.mem_append_left _ he), fun d hd => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
  rcases Nat.lt_or_ge i r with hir | hir
  · obtain ⟨h1, h2⟩ := h.attach_apply hr hir
    rw [List.getD_eq_getElem _ _ hi] at h1 h2
    refine ⟨fun d' hd' e => ?_, by rw [h1, h2]⟩
    have := h.injOn _ (by omega) _ (by omega) (h1.symm.trans e)
    lia
  · obtain ⟨h1, h2⟩ := h.rim A.rim[i] (List.mem_append_right _
      (List.mem_iff_getElem.2 ⟨i - r, by simp; omega, by simp [Nat.add_sub_cancel' hir]⟩))
    exact ⟨fun d' hd' => h1 d' (by omega), h2⟩

omit [DecidableEq X] in
/-- The arcs on the rim lead to different ends. -/
theorem HasArcs.nodup_outer (h : A.HasArcs φ M) (hA : A.IsWellFormed) (hnd : A.rim.Nodup) :
    (A.outer φ M).Nodup := by
  refine List.Nodup.map_on (fun d hd d' hd' e => ?_) hnd
  have e := congrArg M e
  rw [(h.rim d hd).2, (h.rim d' hd').2] at e
  exact h.injOn d (hA.rim_lt d hd) d' (hA.rim_lt d' hd') e

/-- The ends at a new crossing and outside it, by their labels. -/
def labelled (A : Disc) (r : ℕ) (φ : ℕ → X) (M : X → X) (z : ℕ) : X :=
  if z < 4 then φ (4 * A.size + z) else M (φ ((A.attach r true).rim.getD (z - 4) 0))

/-- The new crossing on the new rim. -/
theorem getD_rim_attach_of_lt {i : ℕ} (hi : i < 4 - r) :
    (A.attach r b).rim.getD i 0 = 4 * A.size + r + i := by
  show (List.range' (4 * A.size + r) (4 - r) ++ A.rim.drop r).getD i 0 = _
  rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_range', one_mul]

/-- The old arcs on the new rim. -/
theorem getD_rim_attach_of_le {i : ℕ} (hr : r ≤ 4) (hi : 4 - r ≤ i) :
    (A.attach r b).rim.getD i 0 = A.rim.getD (i + 2 * r - 4) 0 := by
  show (List.range' (4 * A.size + r) (4 - r) ++ A.rim.drop r).getD i 0 = _
  rw [List.getD_append_right _ _ _ _ (by simpa using hi), List.length_range',
    List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]
  congr 2
  lia

/-- The number of places on the new rim. -/
theorem length_rim_attach_sub (hr4 : r ≤ 4) (hr : r ≤ A.rim.length) :
    (A.attach r b).rim.length = A.rim.length + 4 - 2 * r := by
  show (List.range' (4 * A.size + r) (4 - r) ++ A.rim.drop r).length = _
  rw [List.length_append, List.length_range', List.length_drop]
  lia

omit [DecidableEq X] in
/-- The ends outside the disc have the labels of their places. -/
theorem labelled_rimLabel (h : (A.attach r b).HasArcs φ M) (hr4 : r ≤ 4) (hr : r ≤ A.rim.length)
    (i : ℕ) : A.labelled r φ M (rimLabel r i) = M (φ (A.rim.getD i 0)) := by
  unfold labelled rimLabel
  by_cases hi : i < r
  · rw [if_pos hi, if_pos (by lia), (h.attach_apply hr hi).1]
  · rw [if_neg hi, if_neg (by omega), getD_rim_attach_of_le hr4 (by omega)]
    congr 3
    lia

omit [DecidableEq X] in
/-- Different labels stand for different ends. -/
theorem labelled_injOn (hA : A.IsWellFormed) (hnd : A.rim.Nodup)
    (h : (A.attach r b).HasArcs φ M) (hr4 : r ≤ 4) (hr : r ≤ A.rim.length) :
    Set.InjOn (A.labelled r φ M) {z | z < A.rim.length + 8 - 2 * r} := by
  have hcode := hA.attach hr4 true
  have hlen := length_rim_attach_sub (A := A) (b := true) hr4 hr
  have hmem : ∀ z, 4 ≤ z → z < A.rim.length + 8 - 2 * r →
      (A.attach r true).rim.getD (z - 4) 0 ∈ (A.attach r true).rim := fun z h4 hz => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hne : ∀ z < 4, ∀ z', 4 ≤ z' → z' < A.rim.length + 8 - 2 * r →
      A.labelled r φ M z ≠ A.labelled r φ M z' := fun z hz z' h4 hz' e => by
    rw [labelled, labelled, if_pos hz, if_neg (by lia)] at e
    exact (h.rim _ (hmem z' h4 hz')).1 (4 * A.size + z) (show _ < 4 * (A.size + 1) by omega) e.symm
  intro z hz z' hz' e
  rcases Nat.lt_or_ge z 4 with h4 | h4 <;> rcases Nat.lt_or_ge z' 4 with h4' | h4'
  · rw [labelled, labelled, if_pos h4, if_pos h4'] at e
    have := h.injOn _ (show _ < 4 * (A.size + 1) by omega) _ (show _ < 4 * (A.size + 1) by lia) e
    lia
  · exact (hne z h4 z' h4' hz' e).elim
  · exact (hne z' h4' z h4 hz e.symm).elim
  · rw [labelled, labelled, if_neg (by lia), if_neg (by lia)] at e
    have h1 := hmem z h4 hz
    have h2 := hmem z' h4' hz'
    have e := congrArg M e
    rw [(h.rim _ h1).2, (h.rim _ h2).2] at e
    have e := h.injOn _ (hcode.rim_lt _ h1) _ (hcode.rim_lt _ h2) e
    rw [List.getD_eq_getElem _ _ (by rw [Set.mem_ofPred_eq] at hz; lia),
      List.getD_eq_getElem _ _ (by rw [Set.mem_ofPred_eq] at hz'; omega),
      (nodup_rim_attach hA hnd).getElem_inj_iff] at e
    lia

/-- The pairs of a smoothing are made of the four darts of the crossing. -/
theorem perm_endsOf_smoothed (b s : Bool) : (endsOf (smoothed b s 0)).Perm [0, 1, 2, 3] := by
  cases b <;> cases s <;> decide

/-- The darts that a smoothing joins. -/
theorem mem_endsOf_smoothed {b s : Bool} {z : ℕ} : z ∈ endsOf (smoothed b s 0) ↔ z < 4 := by
  rw [(perm_endsOf_smoothed b s).mem_iff]
  simp
  lia

/-- The places of the new rim are matched. -/
theorem isFree_attached {m : ℕ} (h : IsFree {i | i < m} κ) (hr4 : r ≤ 4) (hr : r ≤ m) :
    IsFree {i | i < m + 4 - 2 * r} (attached r t s κ) ∧ ∀ i < m + 4 - 2 * r,
      glueAll (extended r κ) (smoothed t s 0) (i + 4) = attached r t s κ i + 4 := by
  have hg := (isFree_extended h hr4 hr).glueAll (smoothed t s 0)
    ((perm_endsOf_smoothed t s).nodup_iff.2 (by decide)) fun z hz => by
      rw [mem_endsOf_smoothed] at hz
      rw [Set.mem_ofPred_eq]
      omega
  have hmem : ∀ i < m + 4 - 2 * r, i + 4 ∈ {z | z < m + 8 - 2 * r} \
      {x | x ∈ endsOf (smoothed t s 0)} := fun i hi => by
    rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_endsOf_smoothed]
    omega
  have key : ∀ i < m + 4 - 2 * r, attached r t s κ i < m + 4 - 2 * r ∧
      glueAll (extended r κ) (smoothed t s 0) (i + 4) = attached r t s κ i + 4 := fun i hi => by
    have := hg.mem _ (hmem i hi)
    rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_endsOf_smoothed] at this
    unfold attached
    omega
  refine ⟨⟨fun i hi => (key i hi).1, fun i hi e => ?_, fun i hi => ?_⟩, fun i hi => (key i hi).2⟩
  · exact hg.ne _ (hmem i hi) (by rw [(key i hi).2, e])
  · have h1 := hg.inv _ (hmem i hi)
    rw [(key i hi).2, (key _ (key i hi).1).2] at h1
    lia

/-- **A new crossing on the rim of a disc whose places are matched.** -/
theorem rejoin_attach (hA : A.IsWellFormed) (hnd : A.rim.Nodup)
    (h : (A.attach r b).HasArcs φ M) (hr4 : r ≤ 4) (hr : r ≤ A.rim.length)
    (hκ : IsFree {i | i < A.rim.length} κ) :
    closed (rejoin M (A.outer φ M) κ) (renamed φ (smoothed t s A.size)) =
        closed (extended r κ) (smoothed t s 0) ∧
      ∀ z, (∀ d < 4 * (A.attach r b).size, φ d ≠ z) →
        glueAll (rejoin M (A.outer φ M) κ) (renamed φ (smoothed t s A.size)) z =
          rejoin M ((A.attach r b).outer φ M) (attached r t s κ) z := by
  have hinj := labelled_injOn hA hnd h hr4 hr
  have hlen := length_rim_attach_sub (A := A) (b := b) hr4 hr
  have hfree := isFree_extended hκ hr4 hr
  have hA' := h.of_attach hr4 hr
  -- the old rim
  have hout : ∀ i (hi : i < (A.outer φ M).length),
      (A.outer φ M)[i] = A.labelled r φ M (rimLabel r i) := fun i hi => by
    have hi' : i < A.rim.length := by simpa [outer] using hi
    rw [labelled_rimLabel h hr4 hr, List.getD_eq_getElem _ _ hi']
    simp [outer]
  have hlen0 : (A.outer φ M).length = A.rim.length := by simp [outer]
  have hmid : ∀ z < A.rim.length + 8 - 2 * r, r ≤ z → z < 8 - r →
      A.labelled r φ M z ∉ A.outer φ M := fun z hz h1 h2 hmem => by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hmem
    rw [hout i hi] at e
    have e := hinj (rimLabel_lt hr4 hr (hlen0 ▸ hi)) hz e
    unfold rimLabel at e
    split_ifs at e <;> lia
  have hN : ∀ z < A.rim.length + 8 - 2 * r, rejoin M (A.outer φ M) κ (A.labelled r φ M z) =
      A.labelled r φ M (extended r κ z) := fun z hz => by
    obtain ⟨i, hi, rfl⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ := label_cases (κ := κ) hr4 hr hz
    · have hκi : κ i < A.rim.length := hκ.mem i hi
      rw [← hout i (by lia), rejoin_getElem (hA'.nodup_outer hA hnd) (by omega) (by lia), hout,
        extended_rimLabel hr4]
    · rw [rejoin_of_notMem (hmid z hz h1 (by lia)), e, labelled, labelled, if_pos h2,
        if_neg (by omega), getD_rim_attach_of_lt (by lia),
        show 4 * A.size + r + (z + 4 - r - 4) = 4 * A.size + z by lia]
    · rw [rejoin_of_notMem (hmid z hz (by lia) h2), e, labelled, labelled, if_neg (by lia),
        if_pos (by omega), (h.rim _ ?_).2, getD_rim_attach_of_lt (by lia),
        show 4 * A.size + r + (z - 4) = 4 * A.size + (z + r - 4) by lia]
      show (A.attach r b).rim.getD (z - 4) 0 ∈ (A.attach r b).rim
      rw [List.getD_eq_getElem _ _ (by lia)]
      exact List.getElem_mem _
  have hren : renamed (A.labelled r φ M) (smoothed t s 0) =
      renamed φ (smoothed t s A.size) := by
    cases t <;> cases s <;> rfl
  obtain ⟨g1, g2, g3⟩ := glueAll_renamed_on hinj hfree.mem hN (smoothed t s 0) fun z hz => by
    rw [mem_endsOf_smoothed] at hz
    rw [Set.mem_ofPred_eq]
    lia
  rw [hren] at g1 g2 g3
  -- the new rim
  have hnew : ∀ i (hi : i < ((A.attach r b).outer φ M).length),
      ((A.attach r b).outer φ M)[i] = A.labelled r φ M (i + 4) := fun i hi => by
    have hi' : i < (A.attach r b).rim.length := by simpa [outer] using hi
    rw [labelled, if_neg (by lia), Nat.add_sub_cancel]
    show _ = M (φ ((A.attach r b).rim.getD i 0))
    rw [List.getD_eq_getElem _ _ hi']
    simp [outer]
  have hlen1 : ((A.attach r b).outer φ M).length = A.rim.length + 4 - 2 * r := by
    rw [← hlen]
    simp [outer]
  obtain ⟨a1, a2⟩ := isFree_attached (t := t) (s := s) hκ hr4 hr
  refine ⟨g2, fun z hz => ?_⟩
  by_cases hmem : z ∈ (A.attach r b).outer φ M
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
    have hi' := a1.mem i (show i < _ by omega)
    rw [Set.mem_ofPred_eq] at hi'
    rw [rejoin_getElem ?_ hi (by lia), hnew, hnew,
      (g1 (i + 4) (show i + 4 < A.rim.length + 8 - 2 * r by omega)).2, a2 i (by omega)]
    refine List.nodup_iff_injective_get.2 fun j k e => Fin.ext ?_
    have e : ((A.attach r b).outer φ M)[j.1] = ((A.attach r b).outer φ M)[k.1] := e
    rw [hnew, hnew] at e
    have := hinj (show j.1 + 4 < A.rim.length + 8 - 2 * r by lia)
      (show k.1 + 4 < A.rim.length + 8 - 2 * r by omega) e
    lia
  · have hz' : z ∉ A.labelled r φ M '' {z | z < A.rim.length + 8 - 2 * r} := by
      rintro ⟨s, hs, rfl⟩
      rw [Set.mem_ofPred_eq] at hs
      by_cases h4 : s < 4
      · exact hz (4 * A.size + s) (show _ < 4 * (A.size + 1) by lia)
          (by rw [labelled, if_pos h4])
      · refine hmem ?_
        have := hnew (s - 4) (by omega)
        rw [Nat.sub_add_cancel (by lia)] at this
        rw [← this]
        exact List.getElem_mem _
    rw [g3 z hz', rejoin_of_notMem hmem, rejoin_of_notMem]
    intro hmem'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem'
    exact hz' ⟨_, rimLabel_lt hr4 hr (hlen0 ▸ hi), (hout i hi).symm⟩

end Disc

end JonesUnknot

end RefinedNotions
