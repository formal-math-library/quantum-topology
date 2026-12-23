/-
Wiring diagrams seen in a mirror.
-/
import Canon.Lemmas.BarNatan.Bend.Circles
import Canon.Lemmas.BarNatan.PlanarRadial
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.Diagram.TurnOver

/-!
# Wiring diagrams seen in a mirror

Planarity of a wiring diagram is seen in a mirror, and two holes whose marked points run against one
another can be joined in the plane.
-/

open CombinatorialMapB Diagram

namespace BarNatan

namespace ArcDiagram

section Transport

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {ks : ι → ℕ}
  {ks' : ι' → ℕ} {k k' : ℕ} {D : ArcDiagram ι ks k} {D' : ArcDiagram ι' ks' k'}

/-- **Planarity is seen in a mirror**: a bijection of the marked points that carries arcs to arcs
and the steps along the circles to the steps back carries planar diagrams to planar diagrams. -/
theorem IsDrawable.of_reversing (h : D.IsDrawable) (e : ArcEnd ι ks k ≃ ArcEnd ι' ks' k')
    (hp : ∀ x, D'.pair (e x) = e (D.pair x))
    (hr : ∀ x, rotPerm ι' ks' k' (e (rotPerm ι ks k x)) = e x) : D'.IsDrawable := by
  have hr' : ∀ x, (rotPerm ι' ks' k')⁻¹ (e x) = e (rotPerm ι ks k x) := fun x => by
    rw [Equiv.Perm.inv_eq_iff_eq, hr]
  have h1 : numCycles (rotPerm ι' ks' k') = numCycles (rotPerm ι ks k) := by
    rw [← numCycles_inv, numCycles_eq_of_conj e _ _ hr']
  have h2 : numCycles D'.pairPerm = numCycles D.pairPerm := (numCycles_eq_of_conj e _ _ hp).symm
  have h3 : D'.numFaces = D.numFaces := by
    unfold numFaces
    rw [← numCycles_inv (rotPerm ι ks k * D.pairPerm)]
    refine (numCycles_eq_of_conj (D.pairPerm.trans e) _ _ fun x => ?_).symm
    obtain ⟨x, rfl⟩ := (rotPerm ι ks k * D.pairPerm).surjective x
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    change rotPerm ι' ks' k' (D'.pair (e (D.pair (rotPerm ι ks k (D.pair x))))) = e (D.pair x)
    rw [hp, D.pair_pair, hr]
  have h4 : D'.numPieces = D.numPieces := by
    rw [numPieces_eq_numOrbits, numPieces_eq_numOrbits, ← numOrbits_image_permCongr e,
      Set.image_pair]
    have h5 : e.permCongr (rotPerm ι ks k) = (rotPerm ι' ks' k')⁻¹ := Equiv.ext fun x => by
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hr']
    have h6 : e.permCongr D.pairPerm = D'.pairPerm := Equiv.ext fun x => by
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      exact (hp x).symm
    rw [h5, h6]
    refine numOrbits_congr (le_antisymm ?_ ?_) <;> rw [Subgroup.closure_le] <;>
      rintro g (rfl | rfl)
    · exact inv_mem_iff.1 (Subgroup.subset_closure (Set.mem_insert (rotPerm ι' ks' k')⁻¹ _))
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    · exact inv_mem (Subgroup.subset_closure (Set.mem_insert _ _))
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  unfold IsDrawable at h ⊢
  rw [h1, h2, h3, h4]
  exact h

end Transport

/-- Going round a circle and back in the reversed numbering. -/
theorem finRotate_rev_finRotate {k : ℕ} (q : Fin k) :
    finRotate k (finRotate k q).rev = q.rev := by
  obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_add_one_of_ne_zero (Fin.pos q).ne'
  rw [finRotate_apply, finRotate_apply, ← Fin.last_sub, ← Fin.last_sub, ← sub_sub,
    sub_add_cancel]

/-- **Two holes joined by parallel arcs** can be drawn in the disk: the marked points of one hole
are joined, in their order, to those of the other in the reversed order. -/
theorem isDrawable_joining {ks : Fin 2 → ℕ} (ρ : Fin (ks 0) ≃ Fin (ks 1))
    (hρ : ∀ q, finRotate _ (ρ (finRotate _ q)) = ρ q) : (joining ρ).IsDrawable := by
  let e : ArcEnd (Fin 1) (fun _ => ks 0) (ks 0) ≃ ArcEnd (Fin 2) ks 0 :=
    { toFun := Sum.elim (fun q => Sum.inr ⟨1, ρ q.rev⟩) fun y => Sum.inr ⟨0, y.2.rev⟩
      invFun := fun x => match x with
        | Sum.inl q => q.elim0
        | Sum.inr ⟨0, p⟩ => Sum.inr ⟨0, p.rev⟩
        | Sum.inr ⟨1, p⟩ => Sum.inl (ρ.symm p).rev
      left_inv := by
        rintro (q | ⟨i, p⟩)
        · simp
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          simp
      right_inv := by
        rintro (q | ⟨i, p⟩)
        · exact q.elim0
        · fin_cases i <;> simp }
  refine (isDrawable_radial (ks 0)).of_reversing e ?_ ?_
  · rintro (q | ⟨i, p⟩)
    · exact congrArg (fun p => (Sum.inr ⟨0, p⟩ : ArcEnd (Fin 2) ks 0)) (ρ.symm_apply_apply _)
    · rfl
  · rintro (q | ⟨i, p⟩)
    · obtain ⟨q, rfl⟩ := (finRotate (ks 0)).surjective q
      refine congrArg (fun p => (Sum.inr ⟨1, p⟩ : ArcEnd (Fin 2) ks 0)) ?_
      change finRotate _ (ρ ((finRotate _).symm (finRotate _ q)).rev) = ρ (finRotate _ q).rev
      rw [Equiv.symm_apply_apply, ← finRotate_rev_finRotate q, hρ]
    · exact congrArg (fun p => (Sum.inr ⟨0, p⟩ : ArcEnd (Fin 2) ks 0)) (finRotate_rev_finRotate p)

section Renumber

variable {ι : Type} {ks ks' : ι → ℕ} {k k' : ℕ} (ρ : Fin k ≃ Fin k')
  (r : ∀ i, Fin (ks i) ≃ Fin (ks' i)) (D : ArcDiagram ι ks k)

/-- A wiring diagram with its marked points renumbered. -/
def renumber : ArcDiagram ι ks' k' where
  pair x := renumberEnd ρ r (D.pair ((renumberEnd ρ r).symm x))
  pair_pair x := by rw [Equiv.symm_apply_apply, D.pair_pair, Equiv.apply_symm_apply]
  pair_ne x h := D.pair_ne _ ((Equiv.eq_symm_apply _).2 h)
  loops := D.loops

/-- The renumbering carries arcs to arcs. -/
theorem renumber_pair (x : ArcEnd ι ks k) :
    (D.renumber ρ r).pair (renumberEnd ρ r x) = renumberEnd ρ r (D.pair x) := by
  change renumberEnd ρ r (D.pair ((renumberEnd ρ r).symm (renumberEnd ρ r x))) = _
  rw [Equiv.symm_apply_apply]

variable {ρ r D} [Fintype ι] [DecidableEq ι]

/-- A planar wiring diagram whose marked points are numbered in the reversed order on every
circle is planar. -/
theorem IsDrawable.renumber (hD : D.IsDrawable) (hρ : ∀ q, finRotate _ (ρ (finRotate _ q)) = ρ q)
    (hr : ∀ i p, finRotate _ (r i (finRotate _ p)) = r i p) : (D.renumber ρ r).IsDrawable := by
  refine hD.of_reversing (renumberEnd ρ r) (D.renumber_pair ρ r) ?_
  rintro (q | ⟨i, p⟩)
  · obtain ⟨q, rfl⟩ := (finRotate k).surjective q
    refine congrArg (Sum.inl : Fin k' → ArcEnd ι ks' k') ?_
    change (finRotate k').symm (ρ ((finRotate k).symm (finRotate k q))) = ρ (finRotate k q)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq, hρ]
  · exact congrArg (fun p => (Sum.inr ⟨i, p⟩ : ArcEnd ι ks' k')) (hr i p)

end Renumber

end ArcDiagram

end BarNatan
