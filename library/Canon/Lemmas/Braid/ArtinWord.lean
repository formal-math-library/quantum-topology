/-
The automorphism of a free group attached to a braid word.
-/
import Canon.Lemmas.FreeGroup.Artin

/-!
# The Artin automorphism of a braid word

A braid word in the letters `0, …, n - 2` and their inverses acts on the free group on
`x_0, …, x_{n-1}`: the letter `i` acts by the Artin automorphism `x_i ↦ x_i x_{i+1} x_i⁻¹`,
`x_{i+1} ↦ x_i`, its inverse by the inverse automorphism, and the letters of a word act one
after the other, the first letter first.

## Main definitions

* `Braid.artinLetterEquiv a`: the automorphism of a letter.
* `Braid.artinWordEquiv w`: the automorphism of a word.
* `Braid.artinRelator w k`: the word `x_k⁻¹ * w(x_k)`; the group with the generators `x_k` and
  these relators is the group of the closed braid of `w`.
-/

namespace Braid

variable {n : ℕ}

/-- The automorphism of the free group on `x_0, …, x_{n-1}` attached to a letter `(i, b)`: for
`b = true` the Artin automorphism `x_i ↦ x_i x_{i+1} x_i⁻¹`, `x_{i+1} ↦ x_i`, and for
`b = false` its inverse `x_i ↦ x_{i+1}`, `x_{i+1} ↦ x_{i+1}⁻¹ x_i x_{i+1}`. -/
def artinLetterEquiv (a : Fin (n - 1) × Bool) : FreeGroup (Fin n) ≃* FreeGroup (Fin n) :=
  bif a.2 then
    FreeGroup.artinEquiv (⟨a.1.val, by have := a.1.isLt; omega⟩ : Fin n)
      ⟨a.1.val + 1, by have := a.1.isLt; omega⟩ (by simp [Fin.ext_iff])
  else
    (FreeGroup.artinEquiv (⟨a.1.val, by have := a.1.isLt; omega⟩ : Fin n)
      ⟨a.1.val + 1, by have := a.1.isLt; omega⟩ (by simp [Fin.ext_iff])).symm

/-- The automorphism of the free group on `x_0, …, x_{n-1}` attached to a word: the letters act
one after the other, the first letter first. -/
def artinWordEquiv : List (Fin (n - 1) × Bool) → FreeGroup (Fin n) ≃* FreeGroup (Fin n)
  | [] => MulEquiv.refl _
  | a :: w => (artinLetterEquiv a).trans (artinWordEquiv w)

/-- The word `x_k⁻¹ * w(x_k)` of the free group on `x_0, …, x_{n-1}`, for a braid word `w`
acting by `artinWordEquiv`. -/
def artinRelator (w : List (Fin (n - 1) × Bool)) (k : Fin n) : FreeGroup (Fin n) :=
  (FreeGroup.of k)⁻¹ * artinWordEquiv w (FreeGroup.of k)

/-- The empty word acts trivially. -/
@[simp]
theorem artinWordEquiv_nil (g : FreeGroup (Fin n)) :
    artinWordEquiv ([] : List (Fin (n - 1) × Bool)) g = g :=
  rfl

/-- The first letter of a word acts first. -/
@[simp]
theorem artinWordEquiv_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (g : FreeGroup (Fin n)) :
    artinWordEquiv (a :: w) g = artinWordEquiv w (artinLetterEquiv a g) :=
  rfl

/-- A positive letter acts by the Artin endomorphism of its two generators. -/
theorem artinLetterEquiv_true (i : Fin (n - 1)) (g : FreeGroup (Fin n)) :
    artinLetterEquiv (i, true) g =
      FreeGroup.artinHom (⟨i.val, by have := i.isLt; omega⟩ : Fin n)
        ⟨i.val + 1, by have := i.isLt; omega⟩ g :=
  rfl

/-- A negative letter acts by the inverse Artin endomorphism of its two generators. -/
theorem artinLetterEquiv_false (i : Fin (n - 1)) (g : FreeGroup (Fin n)) :
    artinLetterEquiv (i, false) g =
      FreeGroup.artinInvHom (⟨i.val, by have := i.isLt; omega⟩ : Fin n)
        ⟨i.val + 1, by have := i.isLt; omega⟩ g :=
  rfl

end Braid
