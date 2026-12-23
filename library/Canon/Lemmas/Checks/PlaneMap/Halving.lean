import Canon.Lemmas.Checks.PlaneMap.Growth
import Canon.Lemmas.Graph.PlaneFrontier

/-!
# Halved edges and a frame

Every edge of a combinatorial map is cut in two by a new vertex, so that there are no loops, and a
loop is put around the whole map at one of its vertices.  The new map has genus zero if the old one
has.

## Main definitions and results

* `Checks.PlaneMap.halvedTurn`: the turn of the map with halved edges.
* `Checks.PlaneMap.framedTurn`: the turn after the frame is added.
* `Checks.PlaneMap.isGenusZero_framedTurn`: the genus stays zero.
-/

open Set Equiv CombinatorialMapB

namespace Checks.PlaneMap

variable {D : Type*} {σ α : Perm D}

/-- The turn of the map with halved edges.  The dart `(d, false)` is the first half of the dart `d`,
and `(d, true)` runs back from the middle of the edge. -/
def halvedTurn (σ α : Perm D) : Perm (D × Bool) :=
  prodCongrLeft fun c => bif c then α else σ

/-- The turn about an old vertex. -/
@[simp]
theorem halvedTurn_false (d : D) : halvedTurn σ α (d, false) = (σ d, false) := rfl

/-- The turn about the middle of an edge. -/
@[simp]
theorem halvedTurn_true (d : D) : halvedTurn σ α (d, true) = (α d, true) := rfl

/-- Halving the edges keeps the potentials of a map. -/
theorem hasPotentials_halvedTurn [Fintype D] [DecidableEq D] (hα : ∀ d, α (α d) = d)
    (h : HasPotentials σ α) : HasPotentials (halvedTurn σ α) (edgeFlip D) := by
  intro z hz hu
  have hz' : ∀ d, z (d, true) = -z (d, false) := fun d => hz (d, false)
  have h1 : ∀ d, z (α d, false) = -z (d, false) := by
    intro d
    have h2 := hu (fun x => (if x = (d, true) then 1 else 0) + if x = (α d, true) then 1 else 0)
      (fun x => by
        obtain ⟨e, _ | _⟩ := x
        · simp
        · have h3 : α e = d ↔ e = α d := ⟨fun h => by rw [← h, hα], fun h => by rw [h, hα]⟩
          simp only [halvedTurn_true, Prod.mk.injEq, and_true, α.injective.eq_iff, h3]
          exact add_comm _ _)
    simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hz'] at h2
    linarith
  obtain ⟨g, hg, hzg⟩ := h (fun d => z (d, false)) h1 fun u hu' => by
    have h2 := hu (fun x => if x.2 then 0 else u x.1) (fun x => by
      obtain ⟨d, _ | _⟩ := x <;> simp [hu'])
    rw [Fintype.sum_prod_type] at h2
    simpa using h2
  refine ⟨fun x => if x.2 then g (α x.1) else g x.1, fun x => ?_, fun x => ?_⟩
  · obtain ⟨d, _ | _⟩ := x
    · simp [edgeFlip_apply, hα]
    · have h2 := hg (α d)
      rw [hα] at h2
      simp [edgeFlip_apply, h2]
  · obtain ⟨d, _ | _⟩ := x
    · simp [edgeFlip_apply, hzg d]
    · simp [edgeFlip_apply, hz', hzg d]

/-- The turn after a loop is put around the map at the vertex of the dart `d₀`. -/
def framedTurn [DecidableEq D] (σ α : Perm D) (d₀ : D) : Perm (D × Bool ⊕ Bool) :=
  Equiv.sumCongr (halvedTurn σ α) 1 * swap (Sum.inl (d₀, false)) (Sum.inr false) *
    swap (Sum.inr false) (Sum.inr true)

/-- The flip of the edges after the frame is added. -/
abbrev framedFlip (D : Type*) : Perm (D × Bool ⊕ Bool) :=
  Equiv.sumCongr (edgeFlip D) boolNot

/-- The new flip is an involution. -/
theorem framedFlip_framedFlip (x : D × Bool ⊕ Bool) : framedFlip D (framedFlip D x) = x := by
  rcases x with ⟨d, b⟩ | b <;> simp [framedFlip]

/-- The new flip has no fixed points. -/
theorem framedFlip_ne (x : D × Bool ⊕ Bool) : framedFlip D x ≠ x := by
  rcases x with ⟨d, b⟩ | b <;> simp [framedFlip]

section Framed

variable [DecidableEq D] {d₀ : D}

/-- The two ends of the frame follow each other. -/
theorem framedTurn_inr_false : framedTurn σ α d₀ (Sum.inr false) = Sum.inr true := by
  simp [framedTurn, swap_apply_of_ne_of_ne]

/-- The frame is followed by the dart that came after `d₀`. -/
theorem framedTurn_inr_true : framedTurn σ α d₀ (Sum.inr true) = Sum.inl (σ d₀, false) := by
  simp [framedTurn]

/-- The frame comes after the dart `d₀`. -/
theorem framedTurn_inl_self : framedTurn σ α d₀ (Sum.inl (d₀, false)) = Sum.inr false := by
  simp [framedTurn, swap_apply_of_ne_of_ne]

/-- The turn about the middle of an edge does not change. -/
theorem framedTurn_inl_true (d : D) :
    framedTurn σ α d₀ (Sum.inl (d, true)) = Sum.inl (α d, true) := by
  simp [framedTurn, swap_apply_of_ne_of_ne]

/-- The other darts are followed by the same darts as before. -/
theorem framedTurn_inl_false {d : D} (hd : d ≠ d₀) :
    framedTurn σ α d₀ (Sum.inl (d, false)) = Sum.inl (σ d, false) := by
  simp [framedTurn, swap_apply_of_ne_of_ne, hd]

/-- The vertices of the old map are vertices of the new one. -/
theorem sameCycle_framedTurn [Finite D] (d e : D) :
    (framedTurn σ α d₀).SameCycle (Sum.inl (d, false)) (Sum.inl (e, false)) ↔ σ.SameCycle d e := by
  refine (sameCycle_iff_of_firstReturn (framedTurn σ α d₀) σ (fun d => Sum.inl (d, false))
    (fun d e h => by simpa using h) (fun d => ?_) d e).symm
  rcases eq_or_ne d d₀ with rfl | hd
  · refine ⟨2, ?_, fun m hm => ?_⟩
    · simp [framedTurn_inl_self, framedTurn_inr_false, framedTurn_inr_true]
    · have hm' : m = 0 ∨ m = 1 := by omega
      rcases hm' with rfl | rfl
      · simp [framedTurn_inl_self]
      · simp [framedTurn_inl_self, framedTurn_inr_false]
  · exact ⟨0, by simp [framedTurn_inl_false hd], fun m hm => absurd hm (Nat.not_lt_zero m)⟩

/-- Only the two halves of an edge end in its middle. -/
theorem eq_of_sameCycle_framedTurn [Finite D] (hα : ∀ d, α (α d) = d) {d : D} {x : D × Bool ⊕ Bool}
    (h : (framedTurn σ α d₀).SameCycle (Sum.inl (d, true)) x) :
    x = Sum.inl (d, true) ∨ x = Sum.inl (α d, true) := by
  have h1 := sameCycle_setoid_le_ker (c := framedTurn σ α d₀)
    (P := fun x => x = Sum.inl (d, true) ∨ x = Sum.inl (α d, true)) (fun x => ?_) h
  · exact (Setoid.ker_def.1 h1).mp (Or.inl rfl)
  · rcases x with ⟨e, _ | _⟩ | _ | _
    · rcases eq_or_ne e d₀ with rfl | he
      · simp [framedTurn_inl_self]
      · simp [framedTurn_inl_false he]
    · have h3 : α e = d ↔ e = α d := ⟨fun h => by rw [← h, hα], fun h => by rw [h, hα]⟩
      simp only [framedTurn_inl_true, Sum.inl.injEq, Prod.mk.injEq, and_true,
        α.injective.eq_iff, h3]
      exact or_comm
    · simp [framedTurn_inr_false]
    · simp [framedTurn_inr_true]

/-- The frame is the only loop of the new map. -/
theorem eq_of_sameCycle_framedFlip [Finite D] {x : D × Bool ⊕ Bool}
    (h : (framedTurn σ α d₀).SameCycle x (framedFlip D x)) :
    x = Sum.inr true ∨ x = framedFlip D (Sum.inr true) := by
  have h1 := sameCycle_setoid_le_ker (c := framedTurn σ α d₀)
    (P := fun x => ∃ d : D, x = Sum.inl (d, true)) (fun x => ?_) h
  · rcases x with ⟨d, _ | _⟩ | _ | _
    · simp [Setoid.ker_def] at h1
    · simp [Setoid.ker_def] at h1
    · exact Or.inr (by simp)
    · exact Or.inl rfl
  · rcases x with ⟨d, _ | _⟩ | _ | _
    · rcases eq_or_ne d d₀ with rfl | hd
      · simp [framedTurn_inl_self]
      · simp [framedTurn_inl_false hd]
    · simp [framedTurn_inl_true]
    · simp [framedTurn_inr_false]
    · simp [framedTurn_inr_true]

/-- The new map is connected if the old one is. -/
theorem framed_rel [Finite D]
    (h : ∀ d, (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) d d₀) (x : D × Bool ⊕ Bool) :
    (Perm.SameCycle.setoid (framedTurn σ α d₀) ⊔ Perm.SameCycle.setoid (framedFlip D)) x
      (Sum.inr true) := by
  set R := Perm.SameCycle.setoid (framedTurn σ α d₀) ⊔ Perm.SameCycle.setoid (framedFlip D) with hR
  have h1 : ∀ x y, (framedTurn σ α d₀).SameCycle x y → R x y := fun x y hxy =>
    (le_sup_left : Perm.SameCycle.setoid (framedTurn σ α d₀) ≤ R) hxy
  have h2 : ∀ d, R (Sum.inl (d, false)) (Sum.inl (d, true)) := fun d =>
    sup_rel_apply_right _ (framedFlip D) (Sum.inl (d, false))
  have h3 : Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α ≤
      R.comap fun d => Sum.inl (d, false) := by
    refine sup_le (fun d e hde => h1 _ _ ((sameCycle_framedTurn d e).2 hde)) ?_
    refine fun d e hde => Perm.SameCycle.rel_of_forall_rel_apply
      (r := fun d e => R (Sum.inl (d, false)) (Sum.inl (e, false)))
      ⟨fun _ => R.refl _, R.symm, R.trans⟩ (fun d => ?_) hde
    refine R.trans (h2 d) (R.trans (h1 _ (Sum.inl (α d, true)) ⟨1, ?_⟩) (R.symm (h2 (α d))))
    rw [zpow_one, framedTurn_inl_true]
  have h4 : R (Sum.inr false) (Sum.inr true) := h1 _ _ ⟨1, by rw [zpow_one, framedTurn_inr_false]⟩
  have h5 : ∀ d, R (Sum.inl (d, false)) (Sum.inr true) := fun d =>
    R.trans (h3 (h d)) (R.trans (h1 _ _ ⟨1, by rw [zpow_one, framedTurn_inl_self]⟩) h4)
  rcases x with ⟨d, _ | _⟩ | _ | _
  · exact h5 d
  · exact R.trans (R.symm (h2 d)) (h5 d)
  · exact h4
  · exact R.refl _

/-- The new map has genus zero if the old one has. -/
theorem isGenusZero_framedTurn [Finite D] (hα : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d)
    (h : IsGenusZero σ α) : IsGenusZero (framedTurn σ α d₀) (framedFlip D) := by
  cases nonempty_fintype D
  have h1 : HasPotentials (1 : Perm Bool) boolNot := fun z _ hu => by
    refine ⟨0, fun _ => rfl, fun c => ?_⟩
    have h2 := hu (fun b => if b = c then 1 else 0) fun _ => rfl
    simpa using h2
  have h2 := (hasPotentials_halvedTurn hα
    (hasPotentials_of_euler σ α hα hne ((isGenusZero_iff_euler _ _ hα hne).1 h))).sumCongr h1
  have h3 : IsGenusZero (Equiv.sumCongr (halvedTurn σ α) 1) (framedFlip D) := by
    rw [isGenusZero_iff_euler _ _ framedFlip_framedFlip framedFlip_ne,
      ← hasFacePotentials_iff_euler _ _ framedFlip_framedFlip framedFlip_ne,
      ← hasPotentials_iff_hasFacePotentials]
    exact h2
  have h4 := h3.mul_swap_left_of_not_rel framedFlip_framedFlip (x := Sum.inl (d₀, false))
    (y := Sum.inr false) fun h4 => by
      simpa using sup_rel_iff_of_closed (P := fun x => x.isLeft) (by rintro (x | x) <;> simp)
        (by rintro (x | x) <;> simp) h4
  refine h4.mul_swap_left_of_sameCycle_face framedFlip_framedFlip (fun h5 => ?_) ?_
  · have h6 : (Equiv.sumCongr (halvedTurn σ α) 1 * swap (Sum.inl (d₀, false)) (Sum.inr false) :
        Perm (D × Bool ⊕ Bool)) (Sum.inr true) = Sum.inr true := by simp [swap_apply_of_ne_of_ne]
    simpa using h5.symm.eq_of_left h6
  · exact Perm.SameCycle.symm ⟨1, by simp [swap_apply_of_ne_of_ne]⟩

end Framed

end Checks.PlaneMap
