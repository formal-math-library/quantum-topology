import Canon.Lemmas.ChainFactorization.Cellular.RelabellingSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.Coherence
import Mathlib.Data.Fintype.EquivFin

/-!
# Cells of identifications of boundaries

An identification of boundaries gives a cell of thin strips and thin annuli.  Its chain does not
depend on the names of its slots, it is a cycle of degree `0`, and these cells are closed under
disjoint union.

## Main statements

* `ChainFactorization.CellList.chainClass_disjointUnion_relabelling`: a union of such cells is the
  cell of the union of the identifications.
* `ChainFactorization.CellList.boundaryTerms_relabelling`: such a cell has no degeneration.
-/

universe w u

namespace ChainFactorization

/-- A bijection between finitely many slots extends to a permutation of all slots. -/
theorem exists_perm_of_injective : ∀ {n : ℕ} (f g : Fin n → ℕ), Function.Injective f →
    Function.Injective g → ∃ σ : Equiv.Perm ℕ, ∀ i, σ (f i) = g i
  | 0, _, _, _, _ => ⟨1, fun i => i.elim0⟩
  | n + 1, f, g, hf, hg => by
    obtain ⟨σ, hσ⟩ := exists_perm_of_injective (f ∘ Fin.succ) (g ∘ Fin.succ)
      (hf.comp (Fin.succ_injective n)) (hg.comp (Fin.succ_injective n))
    refine ⟨Equiv.swap (σ (f 0)) (g 0) * σ, fun i => ?_⟩
    rw [Equiv.Perm.mul_apply]
    induction i using Fin.cases with
    | zero => exact Equiv.swap_apply_left _ _
    | succ i =>
      have h := hσ i
      simp only [Function.comp_apply] at h
      refine (Equiv.swap_apply_of_ne_of_ne ?_ ?_).trans h
      · exact σ.injective.ne (hf.ne (Fin.succ_ne_zero i))
      · rw [h]
        exact hg.ne (Fin.succ_ne_zero i)

namespace CellList

variable {L : Type u} {α β γ α' β' : OpenClosedBoundary L}

/-- A strip at each open and a thin annulus at each closed boundary, on the given slots. -/
def symmetryList (e : BoundaryIso α β) (p q : Fin α.numOpen → ℕ) (g : Fin α.numClosed → ℕ) :
    CellList α β :=
  (List.finRange α.numOpen).flatMap (fun o =>
    [.disc [(p o, some (α.tgt o)), (q o, some (α.src o))],
      .openOut (e.intervals o) (q o), .openIn o (p o)]) ++
  (List.finRange α.numClosed).flatMap (fun c =>
    [.annulus (e.closed c) [(g c, none)], .closedIn c (g c)])

theorem relabelling_eq_symmetryList (e : BoundaryIso α β) :
    relabelling α β e.closed e.intervals =
      symmetryList e (fun o => 2 * (2 * o.val)) (fun o => 2 * (2 * o.val + 1))
        (fun c => 2 * c.val + 1) :=
  rfl

variable (e : BoundaryIso α β) (p q : Fin α.numOpen → ℕ) (g : Fin α.numClosed → ℕ)

theorem map_mapSlots_symmetryList (σ : ℕ → ℕ) :
    (symmetryList e p q g).map (CellItem.mapSlots σ) = symmetryList e (σ ∘ p) (σ ∘ q) (σ ∘ g) := by
  simp [symmetryList, List.map_flatMap, CellItem.mapSlots]

theorem reindex_symmetryList (f : BoundaryIso β γ) :
    (symmetryList e p q g).reindex (BoundaryIso.refl α) f = symmetryList (e.trans f) p q g := by
  simp [symmetryList, reindex, List.map_flatMap, CellItem.transport, BoundaryIso.refl,
    BoundaryIso.trans]

/-- The cell of a symmetry has no boundary. -/
theorem boundaryTerms_symmetryList (d : ℤ) : boundaryTerms d (symmetryList e p q g) = [] := by
  have h : ∀ l : List (CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)), (∀ x ∈ l, x.splitTerms d = []) → splitList d l = [] := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      intro hl
      simp [splitList, hl x List.mem_cons_self, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  refine h _ fun x hx => ?_
  simp only [symmetryList, List.map_append, List.map_flatMap, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨o, -, y, hy | hy | hy, rfl⟩ | ⟨c, -, y, hy | hy, rfl⟩ <;> subst hy <;>
    simp [CellItem.mapSlots, CellItem.splitTerms, cuts, List.range_succ]

/-- An identification cell has no degeneration. -/
theorem boundaryTerms_relabelling (d : ℤ) :
    boundaryTerms d (relabelling α β e.closed e.intervals) = [] :=
  boundaryTerms_symmetryList e _ _ _ d

variable {K : Type w} [CommRing K] {d : ℤ}

/-- The chain of an identification cell does not depend on the names of its slots. -/
theorem chainClass_symmetryList (h : Function.Injective (Sum.elim p (Sum.elim q g))) :
    chainClass K d (symmetryList e p q g) =
      chainClass K d (relabelling α β e.closed e.intervals) := by
  have h' : Function.Injective (Sum.elim (fun o : Fin α.numOpen => 2 * (2 * o.val))
      (Sum.elim (fun o : Fin α.numOpen => 2 * (2 * o.val + 1))
        (fun c : Fin α.numClosed => 2 * c.val + 1))) := by
    rintro (a | a | a) (b | b | b) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab <;>
      simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] <;> omega
  let ι := Fin α.numOpen ⊕ Fin α.numOpen ⊕ Fin α.numClosed
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective _ _ (h.comp (Fintype.equivFin ι).symm.injective)
    (h'.comp (Fintype.equivFin ι).symm.injective)
  have hσ' : ∀ x : ι, σ (Sum.elim p (Sum.elim q g) x) = Sum.elim _ (Sum.elim _ _) x := fun x => by
    simpa using hσ (Fintype.equivFin ι x)
  rw [← chainClass_map_mapSlots σ, map_mapSlots_symmetryList, relabelling_eq_symmetryList]
  refine congrArg _ (congrArg₂ (· ++ ·) ?_ ?_)
  · refine congrArg₂ List.flatMap (funext fun o => ?_) rfl
    simp only [Function.comp_apply]
    rw [show σ (p o) = 2 * (2 * o.val) from hσ' (.inl o),
      show σ (q o) = 2 * (2 * o.val + 1) from hσ' (.inr (.inl o))]
  · refine congrArg₂ List.flatMap (funext fun c => ?_) rfl
    simp only [Function.comp_apply]
    rw [show σ (g c) = 2 * c.val + 1 from hσ' (.inr (.inr c))]

/-- The composite of identifications, as a relabelled cell. -/
theorem chainClass_reindex_relabelling (f : BoundaryIso β γ) :
    chainClass K d ((relabelling α β e.closed e.intervals).reindex (BoundaryIso.refl α) f) =
      chainClass K d (relabelling α γ (e.trans f).closed (e.trans f).intervals) := by
  rw [relabelling_eq_symmetryList, reindex_symmetryList, relabelling_eq_symmetryList]

/-- Listing the first and then the second summand lists a union. -/
theorem flatMap_finRange_add {X : Type*} {n m : ℕ} (F : Fin (n + m) → List X) :
    (List.finRange (n + m)).flatMap F =
      (List.finRange n).flatMap (fun i => F (Fin.castAdd m i)) ++
        (List.finRange m).flatMap fun i => F (Fin.natAdd n i) := by
  simp only [List.finRange, List.ofFn_add, List.flatMap_append]
  congr 1 <;> simp [List.flatMap_def, List.map_ofFn, Function.comp_def]
  rfl

/-- Blocks of degree zero make a list of degree zero. -/
theorem degree_flatMap_eq_zero {A : Type*} (f : A → CellList α β) (d : ℤ)
    (h : ∀ a, (f a).degree d = 0) : ∀ l : List A, CellList.degree (l.flatMap f) d = 0
  | [] => rfl
  | a :: l => by
    have ih := degree_flatMap_eq_zero f d h l
    have ha := h a
    simp only [degree] at ih ha ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ha, ih, add_zero]

/-- A union of identification cells is the cell of the union of the identifications. -/
theorem chainClass_disjointUnion_relabelling (e' : BoundaryIso α' β') :
    chainClass K d ((relabelling α β e.closed e.intervals).disjointUnion
        (relabelling α' β' e'.closed e'.intervals)) =
      chainClass K d (relabelling (α.union α') (β.union β') (e.union e').closed
        (e.union e').intervals) := by
  let P : Fin (α.numOpen + α'.numOpen) → ℕ :=
    Fin.addCases (fun o => 2 * (2 * (2 * o.val))) (fun o => 2 * (2 * (2 * o.val)) + 1)
  let Q : Fin (α.numOpen + α'.numOpen) → ℕ :=
    Fin.addCases (fun o => 2 * (2 * (2 * o.val + 1))) (fun o => 2 * (2 * (2 * o.val + 1)) + 1)
  let G : Fin (α.numClosed + α'.numClosed) → ℕ :=
    Fin.addCases (fun c => 2 * (2 * c.val + 1)) (fun c => 2 * (2 * c.val + 1) + 1)
  have hinj : Function.Injective (Sum.elim P (Sum.elim Q G)) := by
    rintro (a | a | a) (b | b | b) hab <;>
      simp only [Sum.elim_inl, Sum.elim_inr, P, Q, G] at hab <;>
      induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right] at hab <;>
      simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_castAdd,
        Fin.val_natAdd] <;> omega
  refine Eq.trans ?_ (chainClass_symmetryList (K := K) (d := d) (e.union e') P Q G hinj)
  let stripsL : CellList (α.union α') (β.union β') := ((List.finRange α.numOpen).flatMap fun o =>
    [.disc [(2 * (2 * o.val), some (α.tgt o)), (2 * (2 * o.val + 1), some (α.src o))],
      .openOut (e.intervals o) (2 * (2 * o.val + 1)), .openIn o (2 * (2 * o.val))]).map
        (leftItem α β α' β')
  let annuliL : CellList (α.union α') (β.union β') := ((List.finRange α.numClosed).flatMap
    fun c => [.annulus (e.closed c) [(2 * c.val + 1, none)], .closedIn c (2 * c.val + 1)]).map
        (leftItem α β α' β')
  let stripsR : CellList (α.union α') (β.union β') := ((List.finRange α'.numOpen).flatMap fun o =>
    [.disc [(2 * (2 * o.val), some (α'.tgt o)), (2 * (2 * o.val + 1), some (α'.src o))],
      .openOut (e'.intervals o) (2 * (2 * o.val + 1)), .openIn o (2 * (2 * o.val))]).map
        (rightItem α β α' β')
  let annuliR : CellList (α.union α') (β.union β') := ((List.finRange α'.numClosed).flatMap
    fun c => [.annulus (e'.closed c) [(2 * c.val + 1, none)], .closedIn c (2 * c.val + 1)]).map
        (rightItem α β α' β')
  have hu : (relabelling α β e.closed e.intervals).disjointUnion
      (relabelling α' β' e'.closed e'.intervals) =
      stripsL ++ (annuliL ++ (stripsR ++ annuliR)) := by
    simp only [disjointUnion_eq, relabelling, List.map_append, List.append_assoc, stripsL, annuliL,
      stripsR, annuliR]
  have hdeg : CellList.degree stripsR d = 0 := by
    simp only [stripsR, List.map_flatMap]
    refine degree_flatMap_eq_zero _ d (fun o => ?_) _
    simp only [degree, List.map_cons, List.map_nil, degree_rightItem]
    simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
  have key := chainClass_append_comm (K := K) (d := d) stripsL annuliL (stripsR ++ annuliR)
  have key' := chainClass_append_comm (K := K) (d := d) (stripsL ++ stripsR) annuliR annuliL
  have hA : CellList.degree annuliL d = 0 := by
    simp only [annuliL, List.map_flatMap]
    refine degree_flatMap_eq_zero _ d (fun o => ?_) _
    simp only [degree, List.map_cons, List.map_nil, degree_leftItem]
    simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
  simp only [hA, mul_zero, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one,
    chains_one_smul, List.append_assoc] at key key'
  rw [hu, key, key']
  refine congrArg _ ?_
  simp only [symmetryList, stripsL, stripsR, annuliL, annuliR]
  erw [flatMap_finRange_add, flatMap_finRange_add]
  simp only [← List.append_assoc]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_ <;>
  · rw [List.map_flatMap]
    refine congrArg₂ List.flatMap (funext fun o => ?_) rfl
    simp [leftItem, rightItem, CellItem.transport, P, Q, G, OpenClosedBoundary.union]
    first
      | exact (BoundaryIso.union_intervals_castAdd e e' o).symm
      | exact (BoundaryIso.union_intervals_natAdd e e' o).symm
      | exact (BoundaryIso.union_closed_castAdd e e' o).symm
      | exact (BoundaryIso.union_closed_natAdd e e' o).symm

end CellList

end ChainFactorization
