import Canon.Lemmas.Braid.Basic

/-!
# Invariants of braid words that descend to the braid group

A function on words in the Artin generators and their inverses that is unchanged by a cyclic
rotation of the word and by the three elementary moves at the end of a word (cancellation of a
letter against its inverse, exchange of two far generators, the braid relation between two
neighbouring generators) takes the same value on any two words that represent the same braid.

This is the algebraic half of the statement that the closure of a braid does not depend on the
word chosen for it: the geometry only has to deal with the last two or three letters of a word
and with positive letters.

## Main results

* `Braid.BraidGroup.wordInvariant`: the criterion described above.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ} {X : Type*}

section Free

variable {α : Type*} (cl : List (α × Bool) → X)

/-- A function on words that is unchanged when the first letter is moved to the end is unchanged
by every cyclic rotation. -/
theorem wordInvariant_rotate (rot : ∀ x w, cl (x :: w) = cl (w ++ [x]))
    (u v : List (α × Bool)) : cl (u ++ v) = cl (v ++ u) := by
  induction u generalizing v with
  | nil => simp
  | cons x u ih =>
    have h1 : cl (x :: u ++ v) = cl ((u ++ v) ++ [x]) := rot x (u ++ v)
    have h2 : cl ((u ++ v) ++ [x]) = cl (u ++ (v ++ [x])) := by rw [List.append_assoc]
    have h3 : cl (u ++ (v ++ [x])) = cl ((v ++ [x]) ++ u) := ih (v ++ [x])
    have h4 : cl ((v ++ [x]) ++ u) = cl (v ++ x :: u) := by simp
    exact h1.trans (h2.trans (h3.trans h4))

/-- A function on words that is invariant under cyclic rotation and under cancellation of a
letter against its inverse at the end of a word is invariant under every one-step reduction. -/
theorem wordInvariant_step (rot : ∀ x w, cl (x :: w) = cl (w ++ [x]))
    (red : ∀ w x b, cl (w ++ [(x, b), (x, !b)]) = cl w) {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.Red.Step L₁ L₂) : cl L₁ = cl L₂ := by
  cases h with
  | @not u v x b =>
    have h1 : cl (u ++ (x, b) :: (x, !b) :: v) = cl (((x, b) :: (x, !b) :: v) ++ u) :=
      wordInvariant_rotate cl rot u _
    have h2 : cl (((x, b) :: (x, !b) :: v) ++ u) = cl ([(x, b), (x, !b)] ++ (v ++ u)) := by simp
    have h3 : cl ([(x, b), (x, !b)] ++ (v ++ u)) = cl ((v ++ u) ++ [(x, b), (x, !b)]) :=
      wordInvariant_rotate cl rot _ _
    have h4 : cl ((v ++ u) ++ [(x, b), (x, !b)]) = cl (v ++ u) := red _ x b
    have h5 : cl (v ++ u) = cl (u ++ v) := wordInvariant_rotate cl rot v u
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- The function induced on the free group by a function on words that is invariant under cyclic
rotation and under cancellation at the end of a word. -/
def wordInvariantLift (rot : ∀ x w, cl (x :: w) = cl (w ++ [x]))
    (red : ∀ w x b, cl (w ++ [(x, b), (x, !b)]) = cl w) : FreeGroup α → X :=
  Quot.lift cl fun _ _ h => wordInvariant_step cl rot red h

theorem wordInvariantLift_mk (rot : ∀ x w, cl (x :: w) = cl (w ++ [x]))
    (red : ∀ w x b, cl (w ++ [(x, b), (x, !b)]) = cl w) (w : List (α × Bool)) :
    wordInvariantLift cl rot red (FreeGroup.mk w) = cl w :=
  rfl

/-- The induced function on the free group takes the same value on `g * h` and on `h * g`. -/
theorem wordInvariantLift_mul_comm (rot : ∀ x w, cl (x :: w) = cl (w ++ [x]))
    (red : ∀ w x b, cl (w ++ [(x, b), (x, !b)]) = cl w) (g h : FreeGroup α) :
    wordInvariantLift cl rot red (g * h) = wordInvariantLift cl rot red (h * g) := by
  induction g using Quot.inductionOn with
  | _ u =>
    induction h using Quot.inductionOn with
    | _ v =>
      simp only [FreeGroup.quot_mk_eq_mk, FreeGroup.mul_mk, wordInvariantLift_mk]
      exact wordInvariant_rotate cl rot u v

/-- The elements of the free group that can be cancelled at the end of any word without changing
the value of the invariant form a subgroup. -/
def wordInvariantKernel (rot : ∀ x w, cl (x :: w) = cl (w ++ [x]))
    (red : ∀ w x b, cl (w ++ [(x, b), (x, !b)]) = cl w) : Subgroup (FreeGroup α) where
  carrier := {x | ∀ u, wordInvariantLift cl rot red (u * x) = wordInvariantLift cl rot red u}
  one_mem' := fun u => by rw [mul_one]
  mul_mem' := fun {x y} hx hy u => by
    rw [← mul_assoc, hy (u * x), hx u]
  inv_mem' := fun {x} hx u => by
    have h := hx (u * x⁻¹)
    rw [inv_mul_cancel_right] at h
    exact h.symm

/-- The subgroup of cancellable elements is normal, because the invariant is unchanged by cyclic
rotation. -/
theorem wordInvariantKernel_normal (rot : ∀ x w, cl (x :: w) = cl (w ++ [x]))
    (red : ∀ w x b, cl (w ++ [(x, b), (x, !b)]) = cl w) :
    (wordInvariantKernel cl rot red).Normal := by
  refine ⟨fun x hx g u => ?_⟩
  have h1 : wordInvariantLift cl rot red (u * (g * x * g⁻¹)) =
      wordInvariantLift cl rot red (g⁻¹ * (u * g * x)) := by
    rw [← wordInvariantLift_mul_comm cl rot red (u * g * x) g⁻¹]
    simp only [mul_assoc]
  have h2 : wordInvariantLift cl rot red (g⁻¹ * (u * g * x)) =
      wordInvariantLift cl rot red (g⁻¹ * u * g) := by
    have := hx (g⁻¹ * u * g)
    simpa only [mul_assoc] using this
  have h3 : wordInvariantLift cl rot red (g⁻¹ * u * g) = wordInvariantLift cl rot red u := by
    rw [mul_assoc, wordInvariantLift_mul_comm cl rot red g⁻¹ (u * g), mul_inv_cancel_right]
  exact h1.trans (h2.trans h3)

/-- If replacing `x` by `y` at the end of a word never changes the invariant, then `x * y⁻¹` can
be cancelled at the end of any word. -/
theorem mul_inv_mem_wordInvariantKernel (rot : ∀ x w, cl (x :: w) = cl (w ++ [x]))
    (red : ∀ w x b, cl (w ++ [(x, b), (x, !b)]) = cl w) {x y : FreeGroup α}
    (h : ∀ u, wordInvariantLift cl rot red (u * x) = wordInvariantLift cl rot red (u * y)) :
    x * y⁻¹ ∈ wordInvariantKernel cl rot red := by
  intro u
  have h1 : wordInvariantLift cl rot red (u * (x * y⁻¹)) =
      wordInvariantLift cl rot red (y⁻¹ * u * x) := by
    rw [← mul_assoc, wordInvariantLift_mul_comm cl rot red (u * x) y⁻¹, mul_assoc]
  have h2 : wordInvariantLift cl rot red (y⁻¹ * u * x) =
      wordInvariantLift cl rot red (y⁻¹ * u * y) := h (y⁻¹ * u)
  have h3 : wordInvariantLift cl rot red (y⁻¹ * u * y) = wordInvariantLift cl rot red u := by
    rw [mul_assoc, wordInvariantLift_mul_comm cl rot red y⁻¹ (u * y), mul_inv_cancel_right]
  exact h1.trans (h2.trans h3)

end Free

/-- **Invariants of braid words.** Let `cl` be a function on words in the Artin generators of
the braid group on `n` strands and their inverses. Suppose that `cl` is unchanged when the first
letter of a word is moved to its end, when a letter followed by its inverse is removed from the
end of a word, when two far generators at the end of a word are exchanged, and when the last
three letters `σ i σ j σ i` of a word, with `j = i + 1`, are replaced by `σ j σ i σ j`. Then `cl`
takes the same value on any two words that represent the same braid. -/
theorem wordInvariant (cl : List (Fin (n - 1) × Bool) → X)
    (rot : ∀ x w, cl (x :: w) = cl (w ++ [x]))
    (red : ∀ w i b, cl (w ++ [(i, b), (i, !b)]) = cl w)
    (comm : ∀ w (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
      cl (w ++ [(i, true), (j, true)]) = cl (w ++ [(j, true), (i, true)]))
    (braid : ∀ w (i j : Fin (n - 1)), i.val + 1 = j.val →
      cl (w ++ [(i, true), (j, true), (i, true)]) =
        cl (w ++ [(j, true), (i, true), (j, true)]))
    {w w' : List (Fin (n - 1) × Bool)}
    (h : mk n (FreeGroup.mk w) = mk n (FreeGroup.mk w')) : cl w = cl w' := by
  have hnormal := wordInvariantKernel_normal cl rot red
  have hrel : artinRelators n ⊆
      (wordInvariantKernel cl rot red : Set (FreeGroup (Fin (n - 1)))) := by
    rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · apply mul_inv_mem_wordInvariantKernel
      intro u
      induction u using Quot.inductionOn with
      | _ u =>
        have h1 : FreeGroup.mk u * (FreeGroup.of i * FreeGroup.of j) =
            FreeGroup.mk (u ++ [(i, true), (j, true)]) := by
          simp [FreeGroup.of, FreeGroup.mul_mk]
        have h2 : FreeGroup.mk u * (FreeGroup.of j * FreeGroup.of i) =
            FreeGroup.mk (u ++ [(j, true), (i, true)]) := by
          simp [FreeGroup.of, FreeGroup.mul_mk]
        simp only [FreeGroup.quot_mk_eq_mk]
        rw [h1, h2, wordInvariantLift_mk, wordInvariantLift_mk]
        exact comm u i j hij
    · apply mul_inv_mem_wordInvariantKernel
      intro u
      induction u using Quot.inductionOn with
      | _ u =>
        have h1 : FreeGroup.mk u * (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) =
            FreeGroup.mk (u ++ [(i, true), (j, true), (i, true)]) := by
          simp [FreeGroup.of, FreeGroup.mul_mk]
        have h2 : FreeGroup.mk u * (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j) =
            FreeGroup.mk (u ++ [(j, true), (i, true), (j, true)]) := by
          simp [FreeGroup.of, FreeGroup.mul_mk]
        simp only [FreeGroup.quot_mk_eq_mk]
        rw [h1, h2, wordInvariantLift_mk, wordInvariantLift_mk]
        exact braid u i j hij
  have hle : Subgroup.normalClosure (artinRelators n) ≤ wordInvariantKernel cl rot red :=
    Subgroup.normalClosure_le_normal hrel
  have hmem : (FreeGroup.mk w)⁻¹ * FreeGroup.mk w' ∈
      Subgroup.normalClosure (artinRelators n) := by
    rw [← PresentedGroup.mk_eq_one_iff]
    have h' : PresentedGroup.mk (artinRelators n) (FreeGroup.mk w) =
        PresentedGroup.mk (artinRelators n) (FreeGroup.mk w') := h
    rw [map_mul, map_inv, h', inv_mul_cancel]
  have hk := hle hmem (FreeGroup.mk w)
  rw [mul_inv_cancel_left, wordInvariantLift_mk, wordInvariantLift_mk] at hk
  exact hk.symm

end BraidGroup

end Braid
