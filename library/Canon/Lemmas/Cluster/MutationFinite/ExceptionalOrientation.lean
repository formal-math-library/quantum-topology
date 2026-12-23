import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The orientations of an exceptional diagram

All standard quivers of one exceptional type have the same exchange type.  An orientation is
brought to the representative by mutations along the free edges, each of which reverses one edge
by mutating once at every vertex on its outer side, and by interchanging the ends of double
edges.  That this works for each of the orientations is checked by the kernel.
-/

namespace Cluster.Quiv

open ExceptionalType

/-- The triangles of a diagram, the ends of the double edge first. -/
def triangles : ExceptionalType → List (ℕ × ℕ × ℕ)
  | .ellipticE₆ => [(0, 1, 2), (0, 1, 4), (0, 1, 6)]
  | .ellipticE₇ => [(0, 1, 2), (0, 1, 3), (0, 1, 6)]
  | .ellipticE₈ => [(0, 1, 2), (0, 1, 3), (0, 1, 5)]
  | .X₆ => [(1, 2, 0), (3, 4, 0)]
  | .X₇ => [(1, 2, 0), (3, 4, 0), (5, 6, 0)]
  | _ => []

/-- The pairs of joined vertices of a diagram, each once. -/
def pairs (t : ExceptionalType) : List (ℕ × ℕ) := t.edges.eraseReps

/-- The direction of a pair of joined vertices: `true` from the smaller to the larger. -/
def bitAt (t : ExceptionalType) (bs : List Bool) (p : ℕ × ℕ) : Bool :=
  bs.getD ((pairs t).idxOf p) false

/-- Whether the vertex is an end of the pair. -/
def atVertex (k : ℕ) (p : ℕ × ℕ) : Bool := p.1 == k || p.2 == k

/-- The directions after the reversal of the pairs at a vertex. -/
def flipAt (t : ExceptionalType) (bs : List Bool) (k : ℕ) : List Bool :=
  List.zipWith (fun p b => bif atVertex k p then !b else b) (pairs t) bs

/-- All pairs at the vertex point away from it. -/
def isSourceAt (t : ExceptionalType) (bs : List Bool) (k : ℕ) : Bool :=
  ((pairs t).zip bs).all fun x => !atVertex k x.1 || x.2 == (x.1.1 == k)

/-- The directions after successive reversals at sources, if all the vertices are sources in
turn. -/
def flipSources (t : ExceptionalType) : List ℕ → List Bool → Option (List Bool)
  | [], bs => some bs
  | k :: ks, bs =>
    bif isSourceAt t bs k && decide (k < t.rank) then flipSources t ks (flipAt t bs k) else none

/-- The entry at `i, j` of the orientation of a diagram with the given directions, one for each
pair of joined vertices; `true` points from the smaller vertex to the larger. -/
def orientEntry (t : ExceptionalType) (bs : List Bool) (i j : ℕ) : ℤ :=
  let m : ℤ := (t.edges.count (i, j) + t.edges.count (j, i) : ℕ)
  if i < j then bif bitAt t bs (i, j) then m else -m
  else bif bitAt t bs (j, i) then -m else m

/-- Whether the arrow between two joined vertices leaves the first. -/
def pointsTo (t : ExceptionalType) (bs : List Bool) (i j : ℕ) : Bool :=
  if i < j then bitAt t bs (i, j) else !bitAt t bs (j, i)

/-- Some triangle of the orientation is not an oriented cycle. -/
def hasTransitive (t : ExceptionalType) (bs : List Bool) : Bool :=
  (triangles t).any fun p =>
    !(pointsTo t bs p.1 p.2.1 == pointsTo t bs p.2.1 p.2.2 &&
      pointsTo t bs p.2.1 p.2.2 == pointsTo t bs p.2.2 p.1)

/-- The mutations that turn the free edges outwards: for each edge outside the triangles that
points inwards, from the outermost, the vertices on its outer side, the nearest first. -/
def flipSeq (t : ExceptionalType) (bs : List Bool) : List ℕ :=
  ((pairs t).reverse.filter fun p =>
      !bitAt t bs p &&
        !(triangles t).any fun q =>
          [q.1, q.2.1, q.2.2].contains p.1 && [q.1, q.2.1, q.2.2].contains p.2).flatMap fun p =>
    (pairs t).foldl (fun S e => bif S.contains e.1 then S ++ [e.2] else S) [p.2]

/-- The relabelling that interchanges the ends of the reversed double edges. -/
def flipPerm (t : ExceptionalType) (bs : List Bool) : List ℕ :=
  (List.range t.rank).map fun i =>
    ((pairs t).filter fun p =>
        t.edges.count p == 2 && !bitAt t bs p).foldl
      (fun x p => bif x == p.1 then p.2 else bif x == p.2 then p.1 else x) i

/-- The orientation is the representative after the relabelling `flipPerm`. -/
def isRelabelledRep (t : ExceptionalType) (bs : List Bool) : Bool :=
  decide ((flipPerm t bs).length = t.rank ∧ (flipPerm t bs).Nodup ∧
    (∀ s ∈ flipPerm t bs, s < t.rank) ∧
    subRows (tabulate t.rank (orientEntry t bs)) (flipPerm t bs) = repRows t)

/-- The orientation has a transitive triangle, or no free edge points inwards and it is the
representative relabelled, or mutations at sources turn all free edges outwards. -/
def orientCheck (t : ExceptionalType) (bs : List Bool) : Bool :=
  hasTransitive t bs ||
    match flipSeq t bs with
    | [] => isRelabelledRep t bs
    | k :: ks =>
      (flipSources t (k :: ks) bs).any fun bs' =>
        (flipSeq t bs').isEmpty && !hasTransitive t bs'

/-- A test on all lists of Booleans of length `n`. -/
def forallBits : ℕ → (List Bool → Bool) → Bool
  | 0, P => P []
  | n + 1, P => forallBits n fun l => P (true :: l) && P (false :: l)

/-- A successful test holds for every list of that length. -/
theorem forallBits_sound {n : ℕ} {P : List Bool → Bool} (h : forallBits n P = true)
    {bs : List Bool} (hbs : bs.length = n) : P bs = true := by
  induction n generalizing P bs with
  | zero => simpa [List.length_eq_zero_iff.1 hbs, forallBits] using h
  | succ n ih =>
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      have := ih (P := fun l => P (true :: l) && P (false :: l)) h (Nat.succ.inj hbs)
      simp only [Bool.and_eq_true] at this
      cases b
      · exact this.2
      · exact this.1

/-- Every orientation of every diagram passes the test. -/
theorem forallBits_orientCheck (t : ExceptionalType) :
    forallBits (pairs t).length (orientCheck t) = true := by
  cases t <;> decide +kernel

/-- The matrix of the orientation of a diagram with the given directions. -/
def orientMatrix (t : ExceptionalType) (bs : List Bool) : Matrix (Fin t.rank) (Fin t.rank) ℤ :=
  ofRows t.rank (tabulate t.rank (orientEntry t bs))

/-- The entries of the matrix of an orientation. -/
theorem orientMatrix_apply (t : ExceptionalType) (bs : List Bool) (i j : Fin t.rank) :
    orientMatrix t bs i j = orientEntry t bs i j :=
  entryAt_tabulate _ i.isLt j.isLt

/-- The pairs of a diagram are its edges, each edge runs from its smaller to its larger vertex,
and the three sides of each triangle are edges. -/
theorem pairs_triangles_spec (t : ExceptionalType) :
    (∀ p ∈ t.edges, p.1 < p.2 ∧ p ∈ pairs t) ∧
      ∀ q ∈ triangles t, q.1 < t.rank ∧ q.2.1 < t.rank ∧ q.2.2 < t.rank ∧
        0 < t.edges.count (q.1, q.2.1) + t.edges.count (q.2.1, q.1) ∧
        0 < t.edges.count (q.2.1, q.2.2) + t.edges.count (q.2.2, q.2.1) ∧
        0 < t.edges.count (q.1, q.2.2) + t.edges.count (q.2.2, q.1) := by
  cases t <;> decide +kernel

/-- Only pairs listed from the smaller to the larger vertex occur among the edges. -/
theorem count_edges_eq_zero (t : ExceptionalType) {a b : ℕ} (h : b ≤ a) :
    t.edges.count (a, b) = 0 :=
  List.count_eq_zero.2 fun hm => absurd ((pairs_triangles_spec t).1 _ hm).1 (not_lt.2 h)

/-- The value of an orientation at a pair from the smaller to the larger vertex. -/
theorem orientEntry_of_lt (t : ExceptionalType) (bs : List Bool) {i j : ℕ} (h : i < j) :
    orientEntry t bs i j =
      bif bitAt t bs (i, j) then (t.edges.count (i, j) : ℤ) else -(t.edges.count (i, j) : ℤ) := by
  simp [orientEntry, h, count_edges_eq_zero t h.le]

/-- An orientation is skew-symmetric. -/
theorem orientEntry_swap (t : ExceptionalType) (bs : List Bool) (i j : ℕ) :
    orientEntry t bs j i = -orientEntry t bs i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [orientEntry_of_lt t bs h]
    simp [orientEntry, h.not_gt, count_edges_eq_zero t h.le]
    cases bitAt t bs (i, j) <;> simp
  · simp [orientEntry, count_edges_eq_zero t le_rfl]
  · rw [orientEntry_of_lt t bs h]
    simp [orientEntry, h.not_gt, count_edges_eq_zero t h.le]
    cases bitAt t bs (j, i) <;> simp

/-- The arrow between joined vertices has the direction recorded for it. -/
theorem orientEntry_pos_iff (t : ExceptionalType) (bs : List Bool) {i j : ℕ}
    (h : 0 < t.edges.count (i, j) + t.edges.count (j, i)) :
    0 < orientEntry t bs i j ↔ pointsTo t bs i j = true := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [orientEntry_of_lt t bs hij, pointsTo, if_pos hij]
    have := count_edges_eq_zero t hij.le
    cases bitAt t bs (i, j) <;>
      simp only [cond_true, cond_false, Bool.false_eq_true, iff_true, iff_false] <;> omega
  · simp [count_edges_eq_zero t le_rfl] at h
  · rw [orientEntry_swap t bs j i, orientEntry_of_lt t bs hij, pointsTo, if_neg hij.not_gt]
    have := count_edges_eq_zero t hij.le
    cases bitAt t bs (j, i) <;>
      simp only [cond_true, cond_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        iff_true, iff_false] <;> omega

/-- The direction of a listed pair after a reversal. -/
theorem bitAt_flipAt {t : ExceptionalType} {bs : List Bool} (hl : bs.length = (pairs t).length)
    (k : ℕ) {p : ℕ × ℕ} (hp : p ∈ pairs t) :
    bitAt t (flipAt t bs k) p = bif atVertex k p then !bitAt t bs p else bitAt t bs p := by
  have h := List.idxOf_lt_length_of_mem hp
  have h' : (pairs t).idxOf p < bs.length := hl ▸ h
  simp only [bitAt]
  rw [List.getD_eq_getElem _ _ h', List.getD_eq_getElem _ _ (by simp [flipAt]; omega)]
  simp [flipAt, List.getElem_idxOf]

/-- At a source the recorded directions point away. -/
theorem bitAt_of_isSourceAt {t : ExceptionalType} {bs : List Bool}
    (hl : bs.length = (pairs t).length) {k : ℕ} (hk : isSourceAt t bs k = true) {p : ℕ × ℕ}
    (hp : p ∈ pairs t) (hkp : atVertex k p = true) : bitAt t bs p = (p.1 == k) := by
  have h := List.idxOf_lt_length_of_mem hp
  have h' : (pairs t).idxOf p < bs.length := hl ▸ h
  have hmem : (p, bitAt t bs p) ∈ (pairs t).zip bs := by
    rw [bitAt, List.getD_eq_getElem _ _ h', List.mem_iff_getElem]
    exact ⟨(pairs t).idxOf p, by simp; omega, by simp⟩
  simpa [hkp] using List.all_eq_true.1 hk _ hmem

/-- No arrow enters a source. -/
theorem orientEntry_source_nonneg {t : ExceptionalType} {bs : List Bool}
    (hl : bs.length = (pairs t).length) {k : ℕ} (hk : isSourceAt t bs k = true) (j : ℕ) :
    0 ≤ orientEntry t bs k j := by
  rcases lt_trichotomy k j with h | rfl | h
  · rw [orientEntry_of_lt t bs h]
    by_cases hm : (k, j) ∈ t.edges
    · rw [bitAt_of_isSourceAt hl hk ((pairs_triangles_spec t).1 _ hm).2 (by simp [atVertex])]
      simp
    · simp [List.count_eq_zero.2 hm]
  · simp [orientEntry, count_edges_eq_zero t le_rfl]
  · rw [orientEntry_swap t bs j k, orientEntry_of_lt t bs h]
    by_cases hm : (j, k) ∈ t.edges
    · rw [bitAt_of_isSourceAt hl hk ((pairs_triangles_spec t).1 _ hm).2 (by simp [atVertex])]
      simp [beq_eq_false_iff_ne.2 h.ne]
    · simp [List.count_eq_zero.2 hm]

/-- The entries after a reversal at a vertex. -/
theorem orientEntry_flipAt {t : ExceptionalType} {bs : List Bool}
    (hl : bs.length = (pairs t).length) (k i j : ℕ) :
    orientEntry t (flipAt t bs k) i j =
      if i = k ∨ j = k then -orientEntry t bs i j else orientEntry t bs i j := by
  wlog hij : i < j generalizing i j
  · rcases (not_lt.1 hij).eq_or_lt with rfl | h
    · simp [orientEntry, count_edges_eq_zero t le_rfl]
    · rw [orientEntry_swap t _ j i, this j i h, orientEntry_swap t bs i j]
      simp only [or_comm (a := i = k)]
      split <;> simp
  rw [orientEntry_of_lt t _ hij, orientEntry_of_lt t _ hij]
  by_cases hm : (i, j) ∈ t.edges
  · rw [bitAt_flipAt hl k ((pairs_triangles_spec t).1 _ hm).2]
    by_cases hk : i = k ∨ j = k
    · have : atVertex k (i, j) = true := by simpa [atVertex] using hk
      rw [this, if_pos hk]
      cases bitAt t bs (i, j) <;> simp
    · have : atVertex k (i, j) = false := by simpa [atVertex] using not_or.1 hk
      rw [this, if_neg hk, cond_false]
  · simp [List.count_eq_zero.2 hm]

/-- Mutation at a source of an orientation reverses the arrows there. -/
theorem matrixMutation_orientMatrix {t : ExceptionalType} {bs : List Bool}
    (hl : bs.length = (pairs t).length) {k : Fin t.rank} (hk : isSourceAt t bs k = true) :
    matrixMutation id (orientMatrix t bs) k = orientMatrix t (flipAt t bs k) := by
  ext i j
  rw [orientMatrix_apply, orientEntry_flipAt hl]
  by_cases h : i = k ∨ j = k
  · rw [matrixMutation_of_eq id _ k i j h, if_pos (h.imp (congrArg Fin.val) (congrArg Fin.val)),
      orientMatrix_apply]
  · rw [not_or] at h
    rw [matrixMutation_of_ne id _ k i j h.1 h.2, if_neg (by simpa [Fin.val_inj] using h)]
    simp only [id, orientMatrix_apply]
    have h1 := orientEntry_source_nonneg hl hk i
    have h2 := orientEntry_source_nonneg hl hk j
    rw [orientEntry_swap t bs k i, max_eq_right (neg_nonpos.2 h1), max_eq_right (neg_nonpos.2 h2)]
    ring

/-- Reversals at successive sources are mutations. -/
theorem reach_of_flipSources {t : ExceptionalType} : ∀ (ks : List ℕ) {bs bs' : List Bool},
    bs.length = (pairs t).length → flipSources t ks bs = some bs' →
      Reach (orientMatrix t bs) (orientMatrix t bs') ∧ bs'.length = (pairs t).length
  | [], bs, bs', hl, h => by
    obtain rfl : bs = bs' := Option.some.inj h
    exact ⟨Reach.refl _, hl⟩
  | k :: ks, bs, bs', hl, h => by
    cases hk : isSourceAt t bs k && decide (k < t.rank)
    · simp [flipSources, hk] at h
    · simp only [flipSources, hk, cond_true] at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨hr, hl'⟩ := reach_of_flipSources ks (by simp [flipAt, hl]) h
      refine ⟨(Reach.step (orientMatrix t bs) ⟨k, hk.2⟩).trans ?_, hl'⟩
      rw [matrixMutation_orientMatrix hl hk.1]
      exact hr

/-- A relabelled representative has the exchange type of the representative. -/
theorem sameExchangeType_of_isRelabelledRep {t : ExceptionalType} {bs : List Bool}
    (h : isRelabelledRep t bs = true) : SameExchangeType (orientMatrix t bs) (rep t) := by
  rw [isRelabelledRep, decide_eq_true_eq] at h
  obtain ⟨hlen, hnd, hlt, hsub⟩ := h
  let f : Fin t.rank ↪ Fin t.rank :=
    (finCongr hlen.symm).toEmbedding.trans (listEmb _ hnd hlt)
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 f.injective
  have hrep : Matrix.reindex (Equiv.ofBijective f hf).symm (Equiv.ofBijective f hf).symm
      (orientMatrix t bs) = rep t := by
    ext a b
    rw [rep, ofRows_apply, ← hsub]
    simp [f, orientMatrix, subRows, entryAt_tabulate, ofRows_apply, listEmb, hlen]
  exact hrep ▸ sameExchangeType_reindex _ _

/-- An orientation without transitive triangles has the exchange type of the representative. -/
theorem sameExchangeType_orientMatrix {t : ExceptionalType} {bs : List Bool}
    (hl : bs.length = (pairs t).length) (hnt : hasTransitive t bs = false) :
    SameExchangeType (orientMatrix t bs) (rep t) := by
  have final : ∀ cs : List Bool, cs.length = (pairs t).length → hasTransitive t cs = false →
      flipSeq t cs = [] → SameExchangeType (orientMatrix t cs) (rep t) := fun cs hcl hct hcs => by
    have h := forallBits_sound (forallBits_orientCheck t) hcl
    rw [orientCheck, hct, hcs, Bool.false_or] at h
    exact sameExchangeType_of_isRelabelledRep h
  have h := forallBits_sound (forallBits_orientCheck t) hl
  rw [orientCheck, hnt, Bool.false_or] at h
  match hseq : flipSeq t bs with
  | [] => exact final bs hl hnt hseq
  | k :: ks =>
    simp only [hseq, Option.any_eq_true, Bool.and_eq_true, List.isEmpty_iff,
      Bool.not_eq_true'] at h
    obtain ⟨bs', hbs', hcs, hct⟩ := h
    obtain ⟨hr, hl'⟩ := reach_of_flipSources _ hl hbs'
    exact SameExchangeType.trans ⟨Equiv.refl _, by simpa [Reach] using hr⟩
      (final bs' hl' hct hcs)

/-- A standard quiver of a type has the exchange type of the representative. -/
theorem sameExchangeType_rep {V : Type*} [DecidableEq V] {t : ExceptionalType}
    {B : Matrix V V ℤ} (hB : IsExceptionalQuiver t B) : SameExchangeType B (rep t) := by
  obtain ⟨e, he, htri⟩ := hB
  set bs := (pairs t).map fun p =>
    if h : p.1 < t.rank ∧ p.2 < t.rank then
      decide (0 < B (e.symm ⟨p.1, h.1⟩) (e.symm ⟨p.2, h.2⟩))
    else false with hbs
  have hl : bs.length = (pairs t).length := by simp [hbs]
  have hlo : ∀ i j : Fin t.rank, i < j →
      B (e.symm i) (e.symm j) = orientEntry t bs i j := fun i j hij => by
    have ha : |B (e.symm i) (e.symm j)| = (t.edges.count ((i : ℕ), (j : ℕ)) : ℤ) := by
      simpa [ExceptionalType.graph, count_edges_eq_zero t (Fin.le_def.1 hij.le)] using
        (he (e.symm i) (e.symm j)).2
    rw [orientEntry_of_lt t bs (Fin.lt_def.1 hij)]
    by_cases hm : ((i : ℕ), (j : ℕ)) ∈ t.edges
    · have hp := ((pairs_triangles_spec t).1 _ hm).2
      have hb : bitAt t bs ((i : ℕ), (j : ℕ)) = decide (0 < B (e.symm i) (e.symm j)) := by
        have hlt := List.idxOf_lt_length_of_mem hp
        rw [bitAt, List.getD_eq_getElem _ _ (hl ▸ hlt)]
        simp [hbs, List.getElem_idxOf]
      rw [hb]
      by_cases hpos : 0 < B (e.symm i) (e.symm j)
      · rw [decide_eq_true hpos, cond_true, ← ha, abs_of_pos hpos]
      · rw [decide_eq_false hpos, cond_false, ← ha, abs_of_nonpos (not_lt.1 hpos), neg_neg]
    · simpa [List.count_eq_zero.2 hm] using ha
  have hent : Matrix.reindex e e B = orientMatrix t bs := by
    ext i j
    rw [orientMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlo i j h
    · have := (he (e.symm i) (e.symm i)).1
      have := orientEntry_swap t bs i i
      omega
    · rw [(he (e.symm j) (e.symm i)).1, hlo j i h, orientEntry_swap t bs j i]
  have hval : ∀ i j : Fin t.rank, orientEntry t bs i j = B (e.symm i) (e.symm j) := fun i j => by
    rw [← orientMatrix_apply, ← hent]
    simp
  have hnt : hasTransitive t bs = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [hasTransitive, List.any_eq_true] at h
    obtain ⟨⟨a, b, c⟩, hp, hbad⟩ := h
    obtain ⟨ha, hb, hc, hab, hbc, hac⟩ := (pairs_triangles_spec t).2 _ hp
    simp only at ha hb hc hab hbc hac hbad
    have hne : ∀ x y z : Fin t.rank, 0 < t.edges.count ((x : ℕ), (y : ℕ)) +
        t.edges.count ((y : ℕ), (x : ℕ)) → 0 < t.edges.count ((y : ℕ), (z : ℕ)) +
        t.edges.count ((z : ℕ), (y : ℕ)) → 0 < t.edges.count ((x : ℕ), (z : ℕ)) +
        t.edges.count ((z : ℕ), (x : ℕ)) → pointsTo t bs x y = true → pointsTo t bs y z = true →
        pointsTo t bs x z ≠ true := fun x y z h1 h2 h3 e1 e2 e3 => by
      rw [← orientEntry_pos_iff t bs h1, hval] at e1
      rw [← orientEntry_pos_iff t bs h2, hval] at e2
      rw [← orientEntry_pos_iff t bs h3, hval] at e3
      exact htri _ _ _ e1 e2 e3
    have hsw : ∀ x y : ℕ, 0 < t.edges.count (x, y) + t.edges.count (y, x) →
        pointsTo t bs y x = !pointsTo t bs x y := fun x y hxy => by
      rcases lt_trichotomy x y with h | rfl | h
      · simp [pointsTo, h, h.not_gt]
      · simp [count_edges_eq_zero t le_rfl] at hxy
      · simp [pointsTo, h, h.not_gt]
    have n1 := hne ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc hac
    have n2 := hne ⟨a, ha⟩ ⟨c, hc⟩ ⟨b, hb⟩ hac (by simp only; omega) hab
    have n3 := hne ⟨b, hb⟩ ⟨a, ha⟩ ⟨c, hc⟩ (by simp only; omega) hac hbc
    have n4 := hne ⟨b, hb⟩ ⟨c, hc⟩ ⟨a, ha⟩ hbc (by simp only; omega) (by simp only; omega)
    have n5 := hne ⟨c, hc⟩ ⟨a, ha⟩ ⟨b, hb⟩ (by simp only; omega) hab (by simp only; omega)
    have n6 := hne ⟨c, hc⟩ ⟨b, hb⟩ ⟨a, ha⟩ (by simp only; omega) (by simp only; omega) (by simp only; omega)
    simp only [hsw a b hab, hsw b c hbc, hsw a c hac] at n1 n2 n3 n4 n5 n6 hbad
    revert n1 n2 n3 n4 n5 n6 hbad
    cases pointsTo t bs a b <;> cases pointsTo t bs b c <;> cases pointsTo t bs a c <;> simp
  exact (sameExchangeType_reindex e B).trans (hent ▸ sameExchangeType_orientMatrix hl hnt)

/-- All standard quivers of one exceptional type have the same exchange type, whatever the
directions of their edges. -/
theorem sameExchangeType_of_isExceptionalQuiver {V W : Type*} [DecidableEq V] [DecidableEq W]
    {t : ExceptionalType} {B : Matrix V V ℤ} {B' : Matrix W W ℤ}
    (hB : IsExceptionalQuiver t B) (hB' : IsExceptionalQuiver t B') : SameExchangeType B B' :=
  (sameExchangeType_rep hB).trans (sameExchangeType_rep hB').symm

end Cluster.Quiv
