/-
An operation followed by the pairing is one disc without outgoing intervals.
-/
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.SplitJoin

/-!
# An operation followed by the pairing

The disc of an operation feeding the pairing with the interval that closes its path is, up to a
sign, the disc of the closed path, all of whose intervals are incoming; turning it gives the same
for the path that begins one object later.

* `closedDisc`, `closedJoinHom`: the disc of a closed path and the composite.
* `closedJoinHom_hom`, `closedDisc_rotate`: their comparison, and the rotation.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory CellList

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The interval that closes a path. -/
def closing (P : List L) (hP : P ≠ []) : L × L := (P.getLast hP, P.head hP)

/-- The disc of a closed path, all intervals incoming. -/
def closedDisc (P : List L) (hP : P ≠ []) :
    CellList (openBoundary (arcs P ++ [closing P hP])) (openBoundary []) :=
  .disc ((P.rotate 1).zipIdx.map fun p => (p.2, some p.1)) ::
    (List.finRange (openBoundary (arcs P ++ [closing P hP])).numOpen).map fun k =>
      .openIn k k.val

/-- The operation on a path feeding the pairing. -/
def closedJoinHom (P : List L) (hP : 3 ≤ P.length) :
    (openObject (arcs P ++ [closing P (List.ne_nil_of_length_pos (by omega))]) : Open K d L) ⟶
      openObject [] :=
  joinHom (.mult P hP) (.pairing (P.head (List.ne_nil_of_length_pos (by omega)))
    (P.getLast (List.ne_nil_of_length_pos (by omega)))) []
    [closing P (List.ne_nil_of_length_pos (by omega))] rfl

/-- **The composite is the disc of the closed path.** -/
theorem closedJoinHom_hom (P : List L) (hP : 3 ≤ P.length) :
    (closedJoinHom P hP :
      (openObject (arcs P ++ [closing P (List.ne_nil_of_length_pos (by omega))]) : Open K d L) ⟶
        _).hom = (((d * ((P.length : ℤ) - 1)).negOnePow : ℤ) : K) •
      chainClass K d (closedDisc P (List.ne_nil_of_length_pos (by omega))) := by
  have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  set n := (arcs P).length with hn
  have hlen : P.length = n + 1 := by rw [hn, length_arcs]; omega
  set α := arcs P ++ [closing P hne]
  let H : CellItem L (Fin (openBoundary ([] : List (L × L))).numClosed)
      (Fin (openBoundary α).numClosed) (Fin (openBoundary α).numOpen)
      (Fin (openBoundary ([] : List (L × L))).numOpen) :=
    .disc [(1, some (P.getLast hne)), (3, some (P.head hne))]
  let G : CellItem L (Fin (openBoundary ([] : List (L × L))).numClosed)
      (Fin (openBoundary α).numClosed) (Fin (openBoundary α).numOpen)
      (Fin (openBoundary ([] : List (L × L))).numOpen) :=
    .disc ((P.rotate 1).zipIdx.map fun p => (4 * p.2 + 2, some p.1))
  let I : CellList (openBoundary α) (openBoundary []) :=
    (List.finRange (openBoundary α).numOpen).map fun k =>
      .openIn k (if k.val < n then 4 * k.val + 2 else 2 * (k.val - n + 1) + 1)
  obtain ⟨hj, hs⟩ := joinHom_hom (K := K) (d := d) (Disc.mult P hP)
    (.pairing (P.head hne) (P.getLast hne)) [] [closing P hne] rfl
  have hl : (joinCell (Disc.mult P hP) (.pairing (P.head hne) (P.getLast hne)) []
      [closing P hne] : CellList (openBoundary α) (openBoundary [])) =
      H :: G :: CellItem.edge 1 (4 * n + 2) :: I := by
    show H :: G :: CellItem.edge (2 * (0 + 0) + 1) (4 * (n + 0) + 2) ::
      ((List.finRange (openBoundary α).numOpen).map fun k =>
        CellItem.openIn k (joinSlot (Disc.mult P hP) [] k.val)) = _
    simp only [I, joinSlot, List.length_nil, Nat.not_lt_zero, if_false, Nat.zero_add, Nat.sub_zero,
      Nat.add_zero, Nat.mul_zero, show (Disc.mult P hP).source.length = n from rfl,
      show (Disc.mult P hP).target.length = 1 from rfl]
  have hdG : G.degree d = (P.length : ℤ) - 3 + d := by
    show ((((P.rotate 1).zipIdx.map fun p => ((4 * p.2 + 2, some p.1) : ℕ × Option L)).length - 3 :
      ℕ) : ℤ) + d * 1 = _
    simp [Nat.cast_sub hP]
  have hdH : H.degree d = d := by
    show (0 : ℤ) + d * 1 = d
    ring
  -- the disc of the pairing meets the reversed edge
  have h₁ : IsNodal ([G, H] ++ CellItem.edge 1 (4 * n + 2) :: I) :=
    (hl ▸ hs).of_perm (List.Perm.swap _ _ _)
  have h₂ : IsNodal ([G] ++ H :: CellItem.edge (4 * n + 2) 1 :: I) := h₁.reverse
  have rel := CellRelation.absorbBivalent (d := d) [G] I 1 3 (4 * n + 2)
    (some (P.getLast hne)) (some (P.head hne)) (by omega)
  have hmap : ([G] ++ I).map (CellItem.mapEnds fun x => if x = 3 then 4 * n + 2 else x) =
      (closedDisc P hne).map (CellItem.mapSlots fun i => 4 * i + 2) := by
    show _ :: List.map _ I = _ :: List.map _ _
    refine congrArg₂ List.cons ?_ ?_
    · simp [G, CellItem.mapEnds, CellItem.mapSlots, Prod.map, Function.comp_def]
    · simp only [I, List.map_map]
      refine List.map_congr_left fun k _ => ?_
      have hk : k.val < n + 1 := by
        have h := k.isLt
        change k.val < (arcs P ++ [closing P hne]).length at h
        simpa [← hn] using h
      simp only [Function.comp_apply, CellItem.mapEnds, CellItem.mapSlots, CellItem.openIn.injEq,
        true_and]
      grind
  refine (hj.trans (congrArg (chainClass K d) hl)).trans ?_
  refine (chainClass_exchange (K := K) (d := d) [] (CellItem.edge 1 (4 * n + 2) :: I) H G).trans ?_
  refine (congrArg (fun z => (((H.degree d * G.degree d).negOnePow : ℤ) : K) • z)
    ((chainClass_reverse (K := K) (d := d) [G, H] I 1 (4 * n + 2)).trans
      (congrArg (fun z => ((d.negOnePow : ℤ) : K) • z)
        ((chainClass_eq_of_relation K d h₂ rel).trans
          ((congrArg (fun z => ((1 : ℤ) : K) • z)
            ((congrArg (chainClass K d) hmap).trans (chainClass_map_mapSlots_injective _
              fun i j (h : 4 * i + 2 = 4 * j + 2) => by omega))).trans
            (by rw [Int.cast_one, chains_one_smul])))))).trans ?_
  refine (chains_smul_smul _ _ _).trans (congrArg (· • _) ?_)
  rw [hdH, hdG, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  refine congrArg Int.cast (congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ?_))
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self d
  exact ⟨m - d, by linear_combination hm⟩

/-- The first interval of a closed path moved to the end. -/
abbrev rotation (a c : L) (P : List L) :
    IntervalPerm (arcs (a :: c :: P) ++ [closing (a :: c :: P) (List.cons_ne_nil _ _)])
      (arcs ((c :: P) ++ [a]) ++ [closing ((c :: P) ++ [a]) (by simp)]) :=
  IntervalFunctor.rotateFirst a c P []

/-- Where the rotation sends an interval. -/
theorem pos_rotateFirst (a c : L) (P : List L) (α : List (L × L))
    (i : Fin ((α ++ arcs (a :: c :: P)) ++
      [((a :: c :: P).getLast (List.cons_ne_nil _ _), a)]).length) :
    (IntervalFunctor.rotateFirst a c P α).pos i =
      if i.val < α.length then i.val else if i.val = α.length then α.length + P.length + 1
        else i.val - 1 := by
  refine (IntervalPerm.pos_swapLast α [(a, c)]
    (arcs (c :: P) ++ [((c :: P).getLast (List.cons_ne_nil _ _), a)]) ⟨i.val, ?_⟩).trans ?_
  · simp only [List.length_append, length_arcs, List.length_cons, List.length_nil]
    grind

/-- Turning a closed path by one place. -/
theorem closedDisc_rotate (a c : L) (P : List L) (hP : P ≠ []) :
    chainClass K d (closedDisc (a :: c :: P) (List.cons_ne_nil _ _)) =
      ((((P.length : ℤ) + 1).negOnePow : ℤ) : K) •
        chainClass K d ((closedDisc ((c :: P) ++ [a]) (by simp)).reindex
          (rotation a c P).boundaryIso.symm (BoundaryIso.refl _)) := by
  set Q := a :: c :: P with hQ
  set α := arcs Q ++ [closing Q (List.cons_ne_nil _ _)] with hα
  set m := Q.length with hm
  let u : List (ℕ × Option L) := (Q.rotate 1).zipIdx.map fun p => (p.2, some p.1)
  let ins : (ℕ → ℕ) → CellList (openBoundary α) (openBoundary []) := fun f =>
    (List.finRange (openBoundary α).numOpen).map fun k => .openIn k (f k.val)
  let σ : ℕ → ℕ := fun i => if i = 0 then m - 1 else if i < m then i - 1 else i
  have hσ : Function.Injective σ := fun i j h => by
    simp only [σ, hm, hQ, List.length_cons] at h ⊢
    split_ifs at h <;> omega
  have hu : u = u.headI :: u.tail := by
    simp [u, hQ]
  have hword : (u.tail ++ [u.headI]).map (Prod.map σ id) =
      ((((c :: P) ++ [a]).rotate 1).zipIdx.map fun p => ((p.2, some p.1) : ℕ × Option L)) := by
    refine List.ext_getElem (by simp [u, hQ]) fun i h₁ h₂ => ?_
    simp [u, σ, hm, hQ, List.getElem_append] at h₁ h₂ ⊢
    grind
  refine ((congrArg (fun z => chainClass K d (CellItem.disc z :: ins id)) hu).trans
    (chainClass_rotate (K := K) (d := d) [] (ins id) u.headI u.tail)).trans ?_
  rw [← hu, CellItem.rotationSign,
    show u.length - 3 = P.length - 1 by simp [u, hQ]]
  have hσρ : ∀ k : Fin (openBoundary α).numOpen,
      ((rotation a c P).boundaryIso.intervals k).val = σ k.val := fun k => by
    refine (pos_rotateFirst a c P [] k).trans ?_
    have h : k.val < α.length := k.isLt
    simp only [hα, List.length_append, length_arcs, hQ, List.length_cons, List.length_nil] at h
    simp only [σ, hm, hQ, List.length_cons, List.length_nil]
    grind
  refine congrArg₂ (fun (e : K) z => e • z) ?_ ?_
  · have h1 := List.length_pos_iff.2 hP
    refine congrArg Int.cast (congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ⟨-1, ?_⟩))
    rw [Nat.cast_sub h1]
    push_cast
    ring
  refine (chainClass_map_mapSlots_injective _ hσ).symm.trans ?_
  refine Eq.trans (congrArg (chainClass K d) (show _ = [CellItem.disc
      ((((c :: P) ++ [a]).rotate 1).zipIdx.map fun p => ((p.2, some p.1) : ℕ × Option L))] ++
        ins σ from ?_)) ?_
  · simp only [List.nil_append, List.map_cons, List.singleton_append, CellItem.mapSlots, hword,
      ins, List.map_map]
    rfl
  refine Eq.trans (chainClass_perm_openIn _ (fun k => σ k.val)
    (S' := (List.finRange (openBoundary (arcs ((c :: P) ++ [a]) ++
      [closing ((c :: P) ++ [a]) (by simp)])).numOpen).map
        (rotation a c P).boundaryIso.intervals.symm)
    ((List.perm_ext_iff_of_nodup (List.nodup_finRange _)
      ((List.nodup_finRange _).map
        (rotation a c P).boundaryIso.intervals.symm.injective)).2 fun k => ?_)) ?_
  · simp only [List.mem_finRange, true_iff, List.mem_map]
    exact ⟨_, trivial, Equiv.symm_apply_apply _ k⟩
  · simp only [CellList.reindex, closedDisc, List.map_cons, List.map_map, List.singleton_append]
    refine congrArg (chainClass K d) (congrArg₂ List.cons ?_ (List.map_congr_left fun k _ => ?_))
    · simp [CellItem.transport]
    · simp only [Function.comp_apply, CellItem.transport, CellItem.openIn.injEq]
      refine ⟨rfl, ?_⟩
      rw [← hσρ, Equiv.apply_symm_apply]
      rfl

end ChainFactorization.TheoryCalabiYau
