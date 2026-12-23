import Canon.Lemmas.Cluster.MutationFinite.Exceptional
import Canon.Lemmas.Cluster.MutationFinite.KernelRows
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.GetD

/-!
# A checker for one-vertex extensions

A certificate that every extension of a matrix by one vertex, with entries of absolute value at
most two, either reaches an entry of absolute value above two or contains a representative of a
given list of exceptional types in its mutation class.  The entries of the new vertex are chosen
one after another, so that whole branches are excluded by an entry that is already too large on
the chosen vertices.
-/

namespace Cluster.Quiv

/-- A certificate for the extensions with a given initial segment of the new row. -/
inductive ExtTree : Type
  /-- The new row is zero. -/
  | zero
  /-- The mutations at the listed positions of the selected vertices make the entry at the two
  positions too large. -/
  | big (sel seq : List ℕ) (i j : ℕ)
  /-- The listed mutations give a matrix containing the representative of the type on the listed
  vertices. -/
  | next (t : ExceptionalType) (seq σ : List ℕ)
  /-- A certificate for each of the five values of the next entry, from `-2` to `2`. -/
  | branch (a b c d e : ExtTree)

/-- The matrix of size `n + 1` that extends the rows `N` by a last vertex with row `w`, padded by
zeros. -/
def extRows (N : List (List ℤ)) (n : ℕ) (w : List ℤ) : List (List ℤ) :=
  tabulate (n + 1) fun i j =>
    if i < n then (if j < n then entryAt N i j else -w.getD i 0)
    else if j < n then w.getD j 0 else 0

/-- The rows of the principal submatrix on the listed indices. -/
def subRows (M : List (List ℤ)) (sel : List ℕ) : List (List ℤ) :=
  tabulate sel.length fun a b => entryAt M (sel.getD a 0) (sel.getD b 0)

/-- An entry of the extended rows, by the recursors that the kernel evaluates quickly. -/
noncomputable def extEntry (N : List (List ℤ)) (n : ℕ) (w : List ℤ) (i j : ℕ) : ℤ :=
  bif Nat.blt i n then (bif Nat.blt j n then rowEntry (rowAt N i) j else negEntry (rowEntry w i))
  else bif Nat.blt j n then rowEntry w j else 0

/-- The principal submatrix of the extended rows on the listed indices. -/
noncomputable def subExtRows (N : List (List ℤ)) (n : ℕ) (w : List ℤ) (sel : List ℕ) :
    List (List ℤ) :=
  sel.map fun i => sel.map fun j => extEntry N n w i j

/-- Whether the certificate is correct for the extensions of the evaluated rows `N` whose new row
begins with the evaluated row `w`, with the allowed types in `S`. -/
noncomputable def ExtTree.checkFrom (N : List (List ℤ)) (n : ℕ) (S : List ExceptionalType) :
    ExtTree → List ℤ → Bool
  | .zero, w => decide (w.length = n ∧ ∀ x ∈ w, x = 0)
  | .big sel seq i j, w =>
    decide ((∀ s ∈ sel, s = n ∨ (s < w.length ∧ s < n)) ∧ sel.Nodup ∧
      (∀ k ∈ seq, k < sel.length) ∧ i < sel.length ∧ j < sel.length) &&
    forceRows (subExtRows N n w sel) fun M =>
      Nat.ble 3 (rowEntry (rowAt (mutRowsList seq M) i) j).natAbs
  | .next t seq σ, w =>
    decide (w.length = n ∧ t ∈ S ∧ σ.length = t.rank ∧ σ.Nodup ∧ (∀ s ∈ σ, s < n + 1) ∧
      ∀ k ∈ seq, k < n + 1) &&
    forceRows (extRows N n w) fun M => decide (subRows (mutRowsList seq M) σ = repRows t)
  | .branch a b c d e, w =>
    decide (w.length < n) && forceRow (w ++ [-2]) (a.checkFrom N n S) &&
      forceRow (w ++ [-1]) (b.checkFrom N n S) && forceRow (w ++ [0]) (c.checkFrom N n S) &&
      forceRow (w ++ [1]) (d.checkFrom N n S) && forceRow (w ++ [2]) (e.checkFrom N n S)

/-- Whether the certificate is correct for the extensions of `N` whose new row begins with `w`,
with the allowed types in `S`: the rows are evaluated before they are used. -/
noncomputable def ExtTree.check (N : List (List ℤ)) (n : ℕ) (S : List ExceptionalType)
    (T : ExtTree) (w : List ℤ) : Bool :=
  forceRows N fun N => forceRow w (T.checkFrom N n S)

/-- The submatrix of the extended rows by recursors is that submatrix. -/
theorem subExtRows_eq (N : List (List ℤ)) (n : ℕ) (w : List ℤ) (sel : List ℕ)
    (h : ∀ s ∈ sel, s < n + 1) : subExtRows N n w sel = subRows (extRows N n w) sel := by
  have key : ∀ i < n + 1, ∀ j < n + 1, extEntry N n w i j = entryAt (extRows N n w) i j := by
    intro i hi j hj
    rw [extRows, entryAt_tabulate _ hi hj]
    have hb : ∀ x, Nat.blt x n = decide (x < n) := fun x => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
    simp only [extEntry, hb, negEntry_eq, rowEntry_eq, rowAt_eq, entryAt, Bool.cond_decide]
  refine List.ext_getElem (by simp [subExtRows, subRows, tabulate]) fun a ha _ => ?_
  refine List.ext_getElem (by simp [subExtRows, subRows, tabulate]) fun b hb _ => ?_
  have ha' : a < sel.length := by simpa [subExtRows] using ha
  have hb' : b < sel.length := by simpa [subExtRows] using hb
  simp [subExtRows, subRows, tabulate, ha', hb',
    key _ (h _ (List.getElem_mem ha')) _ (h _ (List.getElem_mem hb'))]

/-- A branch is correct when the next place is free and each of its five parts is correct. -/
theorem ExtTree.check_branch {N : List (List ℤ)} {n : ℕ} {S : List ExceptionalType}
    {a b c d e : ExtTree} {w : List ℤ} (hw : w.length < n)
    (ha : a.check N n S (w ++ [-2]) = true) (hb : b.check N n S (w ++ [-1]) = true)
    (hc : c.check N n S (w ++ [0]) = true) (hd : d.check N n S (w ++ [1]) = true)
    (he : e.check N n S (w ++ [2]) = true) :
    (ExtTree.branch a b c d e).check N n S w = true := by
  simp only [ExtTree.check, forceRows_eq, forceRow_eq] at ha hb hc hd he ⊢
  simp [ExtTree.checkFrom, forceRow_eq, hw, ha, hb, hc, hd, he]

section

variable {V : Type*} {n : ℕ} {N : List (List ℤ)} {A : Matrix V V ℤ} {f : Fin n ↪ V} {v : V}

/-- The embedding of the extended index set that sends the last index to the new vertex. -/
def extEmb (f : Fin n ↪ V) (v : V) (hv : ∀ i, f i ≠ v) : Fin (n + 1) ↪ V where
  toFun := Fin.snoc f v
  inj' := Fin.snoc_injective_iff.2 ⟨f.injective, fun ⟨i, hi⟩ => hv i hi⟩

/-- The entries of the extended rows are those of the matrix wherever the new row is known. -/
theorem entryAt_extRows (hs : Skew A) (hA : A.submatrix f f = ofRows n N) (hv : ∀ i, f i ≠ v)
    (w : List ℤ) (hw : ∀ i : Fin n, (i : ℕ) < w.length → A v (f i) = w.getD i 0)
    (x y : Fin (n + 1)) (hx : (x : ℕ) = n ∨ (x : ℕ) < w.length)
    (hy : (y : ℕ) = n ∨ (y : ℕ) < w.length) :
    entryAt (extRows N n w) x y = A (extEmb f v hv x) (extEmb f v hv y) := by
  rw [extRows, entryAt_tabulate _ x.isLt y.isLt]
  induction x using Fin.lastCases with
  | last =>
    induction y using Fin.lastCases with
    | last => simp [extEmb, hs.diag v]
    | cast j =>
      have hj : (j : ℕ) < w.length := by
        rcases hy with h | h
        · exact absurd h (by simp; omega)
        · simpa using h
      simp [extEmb, hw j hj]
  | cast i =>
    induction y using Fin.lastCases with
    | last =>
      have hi : (i : ℕ) < w.length := by
        rcases hx with h | h
        · exact absurd h (by simp; omega)
        · simpa using h
      simp [extEmb, hs v (f i), hw i hi]
    | cast j =>
      have := congrFun (congrFun hA i) j
      rw [Matrix.submatrix_apply, ofRows_apply] at this
      simp [extEmb, this]

/-- The injection given by a list of distinct indices below `m`. -/
def listEmb {m : ℕ} (sel : List ℕ) (hnd : sel.Nodup) (h : ∀ s ∈ sel, s < m) :
    Fin sel.length ↪ Fin m where
  toFun a := ⟨sel.get a, h _ (List.get_mem sel a)⟩
  inj' _ _ hab := hnd.injective_get (congrArg Fin.val hab)

/-- The rows of a selected principal submatrix give that submatrix. -/
theorem ofRows_subRows {m : ℕ} (M : List (List ℤ)) (sel : List ℕ) (hnd : sel.Nodup)
    (h : ∀ s ∈ sel, s < m) :
    ofRows sel.length (subRows M sel) =
      (ofRows m M).submatrix (listEmb sel hnd h) (listEmb sel hnd h) := by
  ext a b
  simp [ofRows_apply, subRows, entryAt_tabulate, listEmb]

variable [DecidableEq V]

/-- A correct certificate is sound. -/
theorem ExtTree.exists_contains (hs : Skew A) (hb : BoundedTwo A)
    (hA : A.submatrix f f = ofRows n N) (hv : ∀ i, f i ≠ v) (hne : ∃ i, A v (f i) ≠ 0)
    (S : List ExceptionalType) (T : ExtTree) (w : List ℤ) (hwn : w.length ≤ n)
    (hw : ∀ i : Fin n, (i : ℕ) < w.length → A v (f i) = w.getD i 0)
    (hT : T.check N n S w = true) : ∃ t ∈ S, Contains A (rep t) := by
  rw [check, forceRows_eq, forceRow_eq] at hT
  induction T generalizing w with
  | zero =>
    simp only [checkFrom, decide_eq_true_eq] at hT
    obtain ⟨i, hi⟩ := hne
    have hlt : (i : ℕ) < w.length := hT.1 ▸ i.isLt
    refine absurd ?_ hi
    rw [hw i hlt, List.getD_eq_getElem _ _ hlt]
    exact hT.2 _ (List.getElem_mem hlt)
  | big sel seq i j =>
    simp only [checkFrom, forceRows_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at hT
    obtain ⟨⟨hsel, hnd, hseq, hi, hj⟩, h3⟩ := hT
    have hlt : ∀ s ∈ sel, s < n + 1 := fun s hs' => by
      rcases hsel s hs' with h | h <;> omega
    rw [subExtRows_eq N n w sel hlt,
      mutRowsList_eq_mutateRowsList (M := subRows (extRows N n w) sel)
        (isSquareRows_tabulate _ _) seq hseq,
      rowAt_eq, rowEntry_eq, ← entryAt] at h3
    set g := (listEmb sel hnd hlt).trans (extEmb f v hv)
    have hsub : ofRows sel.length (subRows (extRows N n w) sel) = A.submatrix g g := by
      rw [ofRows_subRows _ _ hnd hlt]
      ext a b
      exact entryAt_extRows hs hA hv w hw _ _
        ((hsel _ (List.get_mem sel a)).imp id And.left) ((hsel _ (List.get_mem sel b)).imp id And.left)
    have hr := reach_ofRows_mutateRowsList (subRows (extRows N n w) sel) seq hseq
    rw [hsub] at hr
    have hle := (hb.submatrix g) _ hr ⟨i, hi⟩ ⟨j, hj⟩
    rw [ofRows_apply] at hle
    have := abs_le.1 hle
    simp only at this
    omega
  | next t seq σ =>
    simp only [checkFrom, forceRows_eq, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨hwl, htS, hσl, hnd, hlt, hseq⟩, hσ⟩ := hT
    rw [mutRowsList_eq_mutateRowsList (M := extRows N n w) (isSquareRows_tabulate _ _) seq hseq] at hσ
    refine ⟨t, htS, ?_⟩
    have hsub : ofRows (n + 1) (extRows N n w) =
        A.submatrix (extEmb f v hv) (extEmb f v hv) := by
      ext a b
      exact entryAt_extRows hs hA hv w hw a b (by omega) (by omega)
    have hr := reach_ofRows_mutateRowsList (extRows N n w) seq hseq
    rw [hsub] at hr
    refine Contains.of_submatrix (extEmb f v hv)
      ⟨_, (finCongr hσl.symm).toEmbedding.trans (listEmb σ hnd hlt), hr, ?_⟩
    ext a b
    rw [rep, ofRows_apply, ← hσ]
    simp [subRows, entryAt_tabulate, ofRows_apply, listEmb, hσl]
  | branch a b c d e iha ihb ihc ihd ihe =>
    simp only [checkFrom, forceRow_eq, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨⟨⟨⟨hlen, ha⟩, hb'⟩, hc⟩, hd⟩, he⟩ := hT
    have hx := abs_le.1 (hb A (Reach.refl A) v (f ⟨w.length, hlen⟩))
    have key : ∀ x : ℤ, A v (f ⟨w.length, hlen⟩) = x → ∀ i : Fin n,
        (i : ℕ) < (w ++ [x]).length → A v (f i) = (w ++ [x]).getD i 0 := by
      intro x hx i hi
      rcases Nat.lt_or_ge i w.length with h | h
      · rw [List.getD_append _ _ _ _ h]
        exact hw i h
      · have hi' : i = ⟨w.length, hlen⟩ := by
          ext
          simp at hi ⊢
          omega
        subst hi'
        simp [hx]
    have hlen' : ∀ x : ℤ, (w ++ [x]).length ≤ n := fun x => by simp; omega
    generalize hy : A v (f ⟨w.length, hlen⟩) = y at hx
    rcases hx with ⟨h1, h2⟩
    interval_cases y
    · exact iha _ (hlen' _) (key _ hy) ha
    · exact ihb _ (hlen' _) (key _ hy) hb'
    · exact ihc _ (hlen' _) (key _ hy) hc
    · exact ihd _ (hlen' _) (key _ hy) hd
    · exact ihe _ (hlen' _) (key _ hy) he

end

end Cluster.Quiv
