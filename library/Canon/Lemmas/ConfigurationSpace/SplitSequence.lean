import Canon.Lemmas.ConfigurationSpace.PuncturedPlaneFree
import Canon.Lemmas.ConfigurationSpace.StandardLoops

/-!
# Forgetting the last point of `1, …, n + 1`

At the configurations `1, …, n + 1` the kernel of forgetting the last point, on fundamental
groups, is the fundamental group of the plane without `1, …, n`, a free group of rank `n`.

## Main results

* `ConfigurationSpace.fibreLoops_injective`, `ConfigurationSpace.ker_eraseLast`: the kernel.
* `ConfigurationSpace.exists_fibre_mulEquiv_freeGroup`: the kernel is free of rank `n`.
-/

open scoped unitInterval

namespace ConfigurationSpace

variable {n : ℕ}

/-- The first points of `1, …, n + 1`. -/
theorem initMap_natTuple (n : ℕ) : initMap n (natTuple (n + 1)) = natTuple n :=
  rfl

/-- The point `n + 1` of the fibre over `1, …, n`. -/
def lastPoint (n : ℕ) : Fibre (natTuple n) :=
  ⟨(n : ℂ) + 1, fun k h => k.isLt.ne' (Nat.cast_injective (add_right_cancel h))⟩

/-- The point `n + 1` makes `1, …, n` into `1, …, n + 1`. -/
theorem insertLast_lastPoint (n : ℕ) :
    insertLast (natTuple n) (lastPoint n) = natTuple (n + 1) := by
  refine Subtype.ext (funext fun k => ?_)
  induction k using Fin.lastCases with
  | last => exact Fin.snoc_last (α := fun _ => ℂ) _ _
  | cast k => exact Fin.snoc_castSucc (α := fun _ => ℂ) _ _ _

/-- Forgetting the last point, on fundamental groups. -/
noncomputable def eraseLast (n : ℕ) : FundamentalGroup (Tuples (n + 1)) (natTuple (n + 1)) →*
    FundamentalGroup (Tuples n) (natTuple n) :=
  FundamentalGroup.mapOfEq (initMap n) (initMap_natTuple n)

/-- The loops of the last point, on fundamental groups. -/
noncomputable def fibreLoops (n : ℕ) : FundamentalGroup (Fibre (natTuple n)) (lastPoint n) →*
    FundamentalGroup (Tuples (n + 1)) (natTuple (n + 1)) :=
  FundamentalGroup.mapOfEq (insertLast (natTuple n)) (insertLast_lastPoint n)

/-- A group homomorphism induced by a map with a given value at the base point is the one induced
at that value, up to the identification of the values. -/
theorem mapOfEq_eq_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) : FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext p
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- The loops of the last point inject. -/
theorem fibreLoops_injective (n : ℕ) : Function.Injective (fibreLoops n) := by
  have h := map_insertLast_injective (natTuple n) (lastPoint n)
  rw [← mapOfEq_eq_map] at h
  have key : ∀ {y : Tuples (n + 1)} (e : insertLast (natTuple n) (lastPoint n) = y),
      Function.Injective (FundamentalGroup.mapOfEq (insertLast (natTuple n)) e) := by
    rintro y rfl
    exact h
  exact key (insertLast_lastPoint n)

/-- The kernel of forgetting the last point consists of the loops of the last point. -/
theorem ker_eraseLast (n : ℕ) : (eraseLast n).ker = (fibreLoops n).range := by
  refine le_antisymm (fun p hp => ?_) ?_
  · have key : ∀ {y : Tuples (n + 1)} (e : insertLast (natTuple n) (lastPoint n) = y) {z : Tuples n}
        (e' : initMap n y = z) (p : FundamentalGroup (Tuples (n + 1)) y),
        FundamentalGroup.mapOfEq (initMap n) e' p = 1 →
          p ∈ (FundamentalGroup.mapOfEq (insertLast (natTuple n)) e).range := by
      rintro y rfl z rfl p hp
      rw [mapOfEq_eq_map] at hp ⊢
      exact mem_range_of_map_init_eq_one _ _ p hp
    exact key (insertLast_lastPoint n) (initMap_natTuple n) p hp
  · rintro _ ⟨p, rfl⟩
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      refine (congrArg (eraseLast n) (FundamentalGroup.mapOfEq_apply _ _ _)).trans
        ((FundamentalGroup.mapOfEq_apply _ _ _).trans ?_)
      refine Eq.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_)))
        (Path.Homotopic.Quotient.mk_refl (natTuple n))
      exact initMap_insertLast _ (γ t)

/-- The fibre over `1, …, n` is the plane without `0, …, n - 1`, moved by one. -/
noncomputable def fibreHomeomorph (n : ℕ) : Fibre (natTuple n) ≃ₜ PuncturedPlane.Points n where
  toFun w := ⟨w.1 - 1, fun k hk h => w.2 ⟨k, hk⟩ (eq_add_of_sub_eq h)⟩
  invFun z := ⟨z.1 + 1, fun k h => z.2 k k.isLt (add_right_cancel h)⟩
  left_inv _ := Subtype.ext (sub_add_cancel _ _)
  right_inv _ := Subtype.ext (add_sub_cancel_right _ _)
  continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.add continuous_const).subtype_mk _

/-- The fundamental group of the plane without `1, …, n` at `n + 1` is free of rank `n`. -/
theorem exists_fibre_mulEquiv_freeGroup (n : ℕ) :
    Nonempty (FundamentalGroup (Fibre (natTuple n)) (lastPoint n) ≃* FreeGroup (Fin n)) := by
  obtain ⟨e⟩ := PuncturedPlane.exists_mulEquiv_freeGroup (fibreHomeomorph n (lastPoint n))
    (le_of_eq (by simp [fibreHomeomorph, lastPoint]))
  exact ⟨(MulEquiv.ofBijective _
    ((fibreHomeomorph n).bijective_mapOfEq (rfl : fibreHomeomorph n (lastPoint n) = _))).trans e⟩

end ConfigurationSpace
