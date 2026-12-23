/-
The group `P_∞` as the union of the pure braid groups on an odd number of strands.
-/
import Canon.Lemmas.Braid.ShortCircuitLevel

/-!
# The union of the pure braid groups

## Main result

* `Braid.InfinitePureBraidGroup.exists_mulEquiv_iff`: a group is `P_∞` if and only if it is the
  union of the pure braid groups on `1, 3, 5, …` strands.
-/

namespace Braid.InfinitePureBraidGroup

/-- The pure braid groups inject into `P_∞`. -/
theorem injective_of (k : ℕ) : Function.Injective (of k) :=
  DirectLimit.mk_injective (F := fun k : ℕ => ↥(PureBraidGroup (2 * k + 1)))
    (fun _ _ h => stabiliseLE h) (fun _ _ h => injective_stabiliseLE h) k

/-- Every element of `P_∞` comes from a pure braid on an odd number of strands. -/
theorem exists_of_eq (x : InfinitePureBraidGroup) : ∃ k y, of k y = x := by
  obtain ⟨k, y, h⟩ := DirectLimit.exists_eq_mk
    (F := fun k : ℕ => ↥(PureBraidGroup (2 * k + 1))) (fun _ _ h => stabiliseLE h) x
  exact ⟨k, y, h.symm⟩

/-- **`P_∞` is the union of the pure braid groups on `2k + 1` strands.**  Homomorphisms from them
to a group `G` are the inclusions for an isomorphism from `P_∞` to `G` if and only if they are
injective, agree with adding two straight strands, and have images that cover `G`. -/
theorem exists_mulEquiv_iff {G : Type*} [Group G] (f : ∀ k, ↥(PureBraidGroup (2 * k + 1)) →* G) :
    (∃ e : InfinitePureBraidGroup ≃* G, ∀ k x, e (of k x) = f k x) ↔
      (∀ k, Function.Injective (f k)) ∧ (∀ k x, f (k + 1) (stabilise k x) = f k x) ∧
        ∀ g, ∃ k x, f k x = g := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨fun k x y h => injective_of k (e.injective ?_), fun k x => ?_, fun g => ?_⟩
    · rw [he, he, h]
    · rw [← he, ← he, ← of_apply_stabiliseLE (Nat.le_succ k), stabiliseLE_step le_rfl,
        stabiliseLE_self]
    · obtain ⟨k, x, h⟩ := exists_of_eq (e.symm g)
      exact ⟨k, x, by rw [← he, h, e.apply_symm_apply]⟩
  · rintro ⟨hinj, hs, hsurj⟩
    have hc : ∀ i j (h : i ≤ j) x, f i x = f j (stabiliseLE h x) := fun i j h x => by
      induction j, h using Nat.le_induction with
      | base => rw [stabiliseLE_self]
      | succ j h ih => rw [stabiliseLE_step h, hs, ih]
    let F : InfinitePureBraidGroup → G := DirectLimit.lift _ (fun i x => f i x) hc
    have hF : ∀ k x, F (of k x) = f k x := fun _ _ => rfl
    have hm : ∀ x y, F (x * y) = F x * F y := fun x y => by
      obtain ⟨i, a, rfl⟩ := exists_of_eq x
      obtain ⟨j, b, rfl⟩ := exists_of_eq y
      rw [← of_apply_stabiliseLE (le_max_left i j), ← of_apply_stabiliseLE (le_max_right i j),
        ← map_mul, hF, hF, hF, map_mul]
    refine ⟨MulEquiv.ofBijective (MonoidHom.mk' F hm)
      ⟨DirectLimit.lift_injective _ _ hc hinj, fun g => ?_⟩, hF⟩
    obtain ⟨k, x, h⟩ := hsurj g
    exact ⟨of k x, h⟩

end Braid.InfinitePureBraidGroup
