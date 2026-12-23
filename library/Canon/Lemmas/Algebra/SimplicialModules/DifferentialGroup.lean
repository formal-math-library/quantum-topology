import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Exactness of abelian groups with a differential

An abelian group with an endomorphism of square zero is exact when every cycle is a boundary.
Exactness passes to an extension and to an exhaustively filtered group.

## Main results

* `SimplicialDifferential.exact_middle`: the middle term of a short exact sequence of groups
  with differentials is exact when the outer two are.
* `SimplicialDifferential.exact_of_filtration`: a group with an exhaustive filtration whose
  steps can be cleaned is exact.
-/

namespace SimplicialDifferential

variable {G G₁ G₃ : Type*} [AddCommGroup G] [AddCommGroup G₁] [AddCommGroup G₃]

/-- A differential of square zero is exact when each of its cycles is a boundary. -/
theorem exact_of_forall_cycle (D : G →+ G) (hD : ∀ x, D (D x) = 0)
    (h : ∀ x, D x = 0 → ∃ y, D y = x) : Function.Exact D D :=
  fun x => ⟨fun hx => h x hx, fun ⟨y, hy⟩ => hy ▸ hD y⟩

/-- The middle term of a short exact sequence of groups with differentials is exact when the
outer two are. -/
theorem exact_middle {D₁ : G₁ →+ G₁} {D : G →+ G} {D₃ : G₃ →+ G₃} (f : G₁ →+ G) (g : G →+ G₃)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (h₁ : ∀ a, f (D₁ a) = D (f a)) (h₃ : ∀ x, g (D x) = D₃ (g x))
    (he₁ : Function.Exact D₁ D₁) (he₃ : Function.Exact D₃ D₃) (hD : ∀ x, D (D x) = 0) :
    Function.Exact D D := by
  refine exact_of_forall_cycle D hD fun x hx => ?_
  obtain ⟨w, hw⟩ := (he₃ (g x)).1 (by rw [← h₃, hx, map_zero])
  obtain ⟨u, rfl⟩ := hg w
  obtain ⟨a, ha⟩ := (hfg (x - D u)).1 (by rw [map_sub, h₃, hw, sub_self])
  obtain ⟨b, rfl⟩ := (he₁ a).1 (hf (by rw [h₁, ha, map_sub, hx, hD, map_zero, sub_zero]))
  exact ⟨u + f b, by rw [map_add, ← h₁, ha, add_sub_cancel]⟩

/-- A group with an exhaustive filtration starting at zero is exact when each cycle of a step
differs by a boundary from an element of the step before. -/
theorem exact_of_filtration (D : G →+ G) (F : ℕ → AddSubgroup G) (h₀ : F 0 = ⊥)
    (hex : ∀ x, ∃ n, x ∈ F n) (hD : ∀ x, D (D x) = 0)
    (hstep : ∀ n x, x ∈ F (n + 1) → D x = 0 → ∃ y, x - D y ∈ F n) : Function.Exact D D := by
  refine exact_of_forall_cycle D hD fun x hx => ?_
  obtain ⟨n, hn⟩ := hex x
  induction n generalizing x with
  | zero =>
    rw [h₀, AddSubgroup.mem_bot] at hn
    exact ⟨0, by rw [hn, map_zero]⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := hstep n x hn hx
    obtain ⟨z, hz⟩ := ih _ (by rw [map_sub, hx, hD, sub_zero]) hy
    exact ⟨y + z, by rw [map_add, hz, add_sub_cancel]⟩

end SimplicialDifferential
