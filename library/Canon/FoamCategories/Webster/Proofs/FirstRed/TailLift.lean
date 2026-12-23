import Canon.FoamCategories.Webster.Proofs.FirstRed.Projection

/-!
# Every block comes from the diagrams after its first red strand

A triple that begins with a black strand is violated, so in `T^λ` every diagram has the first red
strand straight at the left and is a diagram of the labels after the first with this strand added.

## Main definitions

* `FloerLinks.Webster.tailLift`: the first red strand added at the left.

## Main statements

* `FloerLinks.Webster.tailLift_surjective`: this is onto.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal)
open scoped Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin (ℓ + 2) → I → ℕ} {ν : I →₀ ℕ}

variable (P lam ν) in
/-- A diagram of the labels after the first, behind the first red strand. -/
def tailLift : StendhalAlgebra P (lam ∘ Fin.succ) ν →ₐ[k] TensorProductAlgebra P lam ν :=
  StendhalAlgebra.lift (consGen (ofStendhal P lam ν))
    (consGen_rel fun w i l h => TensorProductAlgebra.e_eq_zero_of_isViolated P lam (w := w)
      ⟨i, l, h⟩)

/-- A triple goes to the one behind the red strand. -/
theorem tailLift_e (w : Triple ν (ℓ + 1)) :
    tailLift P lam ν (StendhalAlgebra.e P (lam ∘ Fin.succ) w) =
      ofStendhal P lam ν (StendhalAlgebra.e P lam (redCons w)) :=
  StendhalAlgebra.lift_mk _ _ _

/-- A dot moves one place to the right. -/
theorem tailLift_x (a : ℕ) :
    tailLift P lam ν (StendhalAlgebra.x P (lam ∘ Fin.succ) ν a) =
      ofStendhal P lam ν (StendhalAlgebra.x P lam ν (a + 1)) :=
  StendhalAlgebra.lift_mk _ _ _

/-- A crossing moves one place to the right. -/
theorem tailLift_tau (a : ℕ) :
    tailLift P lam ν (StendhalAlgebra.tau P (lam ∘ Fin.succ) ν a) =
      ofStendhal P lam ν (StendhalAlgebra.tau P lam ν (a + 1)) :=
  StendhalAlgebra.lift_mk _ _ _

/-- The dot on the first strand and the crossing at it vanish. -/
theorem ofStendhal_first_eq_zero (w : Triple ν (ℓ + 2)) :
    ofStendhal P lam ν (StendhalAlgebra.x P lam ν 0 * StendhalAlgebra.e P lam w) = 0 ∧
      ofStendhal P lam ν (StendhalAlgebra.tau P lam ν 0 * StendhalAlgebra.e P lam w) = 0 := by
  rcases eq_redCons_or w with ⟨w', rfl⟩ | ⟨i, l, h⟩
  · refine ⟨by rw [StendhalAlgebra.x_red P lam (a := 0) (l₁ := []) (l₂ := w'.1) (w := redCons w')
      rfl rfl, map_zero], ?_⟩
    rcases hw : w'.1 with _ | ⟨_ | i, l⟩
    · simpa [hw] using w'.length_eq
    · rw [StendhalAlgebra.tau_red P lam (a := 0) (l₁ := []) (w := redCons w') (l₂ := l)
        (by show none :: w'.1 = _; rw [hw]; rfl) rfl, map_zero]
    · rw [StendhalAlgebra.tau_mul_e, map_mul]
      refine mul_eq_zero_of_left (TensorProductAlgebra.e_eq_zero_of_isViolated P lam
        (w := (redCons w').swap 0) ⟨i, none :: l, ?_⟩) _
      show KLR.swapAt (none :: w'.1) 0 = _
      rw [hw]
      rfl
  · have h0 := TensorProductAlgebra.e_eq_zero_of_isViolated P lam (w := w) ⟨i, l, h⟩
    exact ⟨(map_mul _ _ _).trans (mul_eq_zero_of_right _ h0),
      (map_mul _ _ _).trans (mul_eq_zero_of_right _ h0)⟩

/-- **Every element of the block comes from the tail.** -/
theorem tailLift_surjective : Function.Surjective (tailLift P lam ν) := by
  intro y
  obtain ⟨r, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P lam y
  have hzero : ∀ s : StendhalAlgebra P lam ν, (∀ w : Triple ν (ℓ + 2),
      ofStendhal P lam ν (s * StendhalAlgebra.e P lam w) = 0) → ofStendhal P lam ν s = 0 :=
    fun s hs => by
      rw [← mul_one s, ← StendhalAlgebra.sum_e P lam, Finset.mul_sum, map_sum]
      exact Finset.sum_eq_zero fun w _ => hs w
  induction r using StendhalAlgebra.induction with
  | algebraMap c => exact ⟨algebraMap k _ c, by simp only [AlgHom.commutes]⟩
  | e w =>
    rcases eq_redCons_or w with ⟨w', rfl⟩ | ⟨i, l, h⟩
    · exact ⟨_, tailLift_e w'⟩
    · exact ⟨0, by
        rw [map_zero]
        exact (TensorProductAlgebra.e_eq_zero_of_isViolated P lam (w := w) ⟨i, l, h⟩).symm⟩
  | x a =>
    rcases a with _ | a
    · exact ⟨0, by rw [map_zero, hzero _ fun w => (ofStendhal_first_eq_zero w).1]⟩
    · exact ⟨_, tailLift_x a⟩
  | tau a =>
    rcases a with _ | a
    · exact ⟨0, by rw [map_zero, hzero _ fun w => (ofStendhal_first_eq_zero w).2]⟩
    · exact ⟨_, tailLift_tau a⟩
  | add a b ha hb =>
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := And.intro ha hb
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
  | mul a b ha hb =>
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := And.intro ha hb
    exact ⟨x * y, by rw [map_mul, map_mul, hx, hy]⟩

end FloerLinks.Webster

end
