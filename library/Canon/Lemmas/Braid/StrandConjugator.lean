/-
The conjugators of the generators under the automorphism of a braid word, letter by letter.
-/
import Canon.Lemmas.Braid.ArtinWord
import Canon.Lemmas.Braid.ConjugatorProduct
import Canon.Lemmas.Braid.Geometric

/-!
# Conjugators along the strands, built letter by letter

The automorphism of a braid word `w` sends `x_k` to a conjugate of `x_{σ k}`, `σ` the permutation
of the strands.  `Braid.strandConjugator w k` is the conjugator built letter by letter, without a
power of `x_{σ k}` added: a positive letter at `i` contributes `x_i` to the strand at `i`, a
negative letter `x_{i+1}⁻¹` to the strand at `i + 1`.

## Main results

* `Braid.artinWordEquiv_of_eq_strandConjugator`: it is a conjugator.
* `Braid.lift_artinWordEquiv_of_comm`: the automorphism read in a commutative group.
-/

namespace Braid

variable {n : ℕ}

/-- The conjugator of a generator under the automorphism of one letter. -/
def letterConjugator (a : Fin (n - 1) × Bool) (k : Fin n) : FreeGroup (Fin n) :=
  if a.2 then
    if k.val = a.1.val then FreeGroup.of k else 1
  else if k.val = a.1.val + 1 then (FreeGroup.of k)⁻¹ else 1

/-- A letter sends a generator to the conjugate of the generator of the slot it moves it to. -/
theorem artinLetterEquiv_of_eq_letterConjugator (a : Fin (n - 1) × Bool) (k : Fin n) :
    artinLetterEquiv a (FreeGroup.of k) =
      letterConjugator a k * FreeGroup.of (BraidGroup.adjSwap n a.1 k) *
        (letterConjugator a k)⁻¹ := by
  obtain ⟨i, s⟩ := a
  have hi := i.isLt
  let p : Fin n := ⟨i.val, by omega⟩
  let q : Fin n := ⟨i.val + 1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  have hswap : ∀ x : Fin n, BraidGroup.adjSwap n i x = Equiv.swap p q x := fun x => rfl
  rw [hswap]
  rcases eq_or_ne k p with rfl | hkp
  · cases s
    · simp [artinLetterEquiv_false, letterConjugator, p, q]
    · simp [artinLetterEquiv_true, letterConjugator, p, q]
  rcases eq_or_ne k q with rfl | hkq
  · cases s
    · simp [artinLetterEquiv_false, letterConjugator, p, q, hpq]
    · simp [artinLetterEquiv_true, letterConjugator, p, q, hpq]
  · have h1 : k.val ≠ i.val := fun h => hkp (Fin.ext h)
    have h2 : k.val ≠ i.val + 1 := fun h => hkq (Fin.ext h)
    cases s
    · rw [artinLetterEquiv_false, FreeGroup.artinInvHom_of_ne hkp hkq,
        Equiv.swap_apply_of_ne_of_ne hkp hkq]
      simp [letterConjugator, h2]
    · rw [artinLetterEquiv_true, FreeGroup.artinHom_of_ne hkp hkq,
        Equiv.swap_apply_of_ne_of_ne hkp hkq]
      simp [letterConjugator, h1]

/-- The conjugator of the generator `x_k` under the automorphism of a word. -/
def strandConjugator : List (Fin (n - 1) × Bool) → Fin n → FreeGroup (Fin n)
  | [], _ => 1
  | a :: w, k =>
    artinWordEquiv w (letterConjugator a k) * strandConjugator w (BraidGroup.adjSwap n a.1 k)

/-- The conjugator of the empty word is trivial. -/
@[simp]
theorem strandConjugator_nil (k : Fin n) :
    strandConjugator ([] : List (Fin (n - 1) × Bool)) k = 1 := rfl

/-- The conjugator of a word with one more letter at the front. -/
theorem strandConjugator_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (k : Fin n) :
    strandConjugator (a :: w) k =
      artinWordEquiv w (letterConjugator a k) *
        strandConjugator w (BraidGroup.adjSwap n a.1 k) := rfl

/-- The automorphism of a word sends `x_k` to the conjugate by `strandConjugator w k` of the
generator of the slot in which the strand from `k` ends. -/
theorem artinWordEquiv_of_eq_strandConjugator (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    artinWordEquiv w (FreeGroup.of k) =
      strandConjugator w k * FreeGroup.of (strandPerm w k) * (strandConjugator w k)⁻¹ := by
  induction w generalizing k with
  | nil => simp
  | cons a w ih =>
    rw [artinWordEquiv_cons, artinLetterEquiv_of_eq_letterConjugator, map_mul, map_mul, map_inv,
      ih, strandConjugator_cons, strandPerm_cons, Equiv.Perm.mul_apply]
    group

/-- Read in a commutative group, the automorphism of a word permutes the generators. -/
theorem lift_artinWordEquiv_of_comm {A : Type*} [CommGroup A] (χ : Fin n → A)
    (w : List (Fin (n - 1) × Bool)) (g : FreeGroup (Fin n)) :
    FreeGroup.lift χ (artinWordEquiv w g) = FreeGroup.lift (χ ∘ strandPerm w) g := by
  suffices h : (FreeGroup.lift χ).comp (artinWordEquiv w).toMonoidHom =
      FreeGroup.lift (χ ∘ strandPerm w) from DFunLike.congr_fun h g
  refine FreeGroup.ext_hom _ _ fun k => ?_
  change FreeGroup.lift χ (artinWordEquiv w (FreeGroup.of k)) = _
  rw [artinWordEquiv_of_eq_strandConjugator, map_mul, map_mul, map_inv, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of, mul_inv_cancel_comm]
  rfl

/-- Read in a group, the automorphism of a word permutes and conjugates the images of the
generators. -/
theorem lift_artinWordEquiv_eq_lift {G : Type*} [Group G] (ψ : Fin n → G)
    (w : List (Fin (n - 1) × Bool)) (g : FreeGroup (Fin n)) :
    FreeGroup.lift ψ (artinWordEquiv w g) =
      FreeGroup.lift (fun k => FreeGroup.lift ψ (artinWordEquiv w (FreeGroup.of k))) g := by
  suffices h : (FreeGroup.lift ψ).comp (artinWordEquiv w).toMonoidHom =
      FreeGroup.lift fun k => FreeGroup.lift ψ (artinWordEquiv w (FreeGroup.of k)) from
    DFunLike.congr_fun h g
  exact FreeGroup.ext_hom _ _ fun k => by simp

end Braid
