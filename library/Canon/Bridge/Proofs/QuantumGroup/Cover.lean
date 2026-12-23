/-
Root data with finitely many colours and independent simple roots over a base weight.
-/
import Canon.QuantumGroup.CartanDatum
import Canon.QuantumGroup.SignedSequence
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Root data with finitely many colours and independent simple roots over a base weight

For simple roots `α` and coroots `h` in an arbitrary abelian group of weights `X`, a finite set
`s` of colours and a weight `lam`, the lattice `(s →₀ ℤ) × ℤ` carries simple roots `(e_i, 0)`
and the coroots pulled back along `(ν, n) ↦ ∑ ν_i α_i + n lam`. Its simple roots are
independent and it is free of finite rank. A word in the colours of `s` leads from the base
`(0, 1)` to `(ν, 1)`, where `ν` counts its colours with signs, and the projection carries it to
the same word from `lam`. This reduces statements about arbitrary colours and weights to
finitely many colours and lattices free of finite rank.

## Main definitions

* `QuantumGroup.CartanDatum.restrict`: the Cartan datum on a subset of colours.
* `QuantumGroup.Cover.Lattice`, `QuantumGroup.Cover.root`, `QuantumGroup.Cover.coroot`,
  `QuantumGroup.Cover.proj`, `QuantumGroup.Cover.base`.
-/

noncomputable section

namespace QuantumGroup

variable {I : Type*} {X : Type*} [AddCommGroup X]

/-- The Cartan datum on a finite set of colours. -/
@[simps]
def CartanDatum.restrict (C : CartanDatum I) (s : Finset I) : CartanDatum s where
  cartan i j := C.cartan i j
  d i := C.d i
  cartan_diag i := C.cartan_diag i
  cartan_nonpos i j hij := C.cartan_nonpos i j fun e => hij (Subtype.ext e)
  d_pos i := C.d_pos i
  symm i j := C.symm i j

namespace Cover

variable (α : I → X) (h : I → X →+ ℤ) (s : Finset I) (lam : X)

/-- The lattice over the colours of `s` and one base weight. -/
abbrev Lattice : Type _ := (s →₀ ℤ) × ℤ

/-- The simple roots of the lattice. -/
def root (i : s) : Lattice s := (Finsupp.single i 1, 0)

/-- The base weight, which lies over `lam`. -/
def base : Lattice s := (0, 1)

/-- The projection to the weights. -/
def proj : Lattice s →+ X :=
  ((Finsupp.linearCombination ℤ fun i : s => α i).toAddMonoidHom).coprod
    (zmultiplesHom X lam)

/-- The simple coroots of the lattice, pulled back along the projection. -/
def coroot (i : s) : Lattice s →+ ℤ := (h i).comp (proj α s lam)

/-- The projection of a simple root is the simple root. -/
@[simp]
theorem proj_root (i : s) : proj α s lam (root s i) = α i := by
  simp [proj, root]

/-- The projection of the base is the base weight. -/
@[simp]
theorem proj_base : proj α s lam (base s) = lam := by
  simp [proj, base]

/-- The coroots pair with the roots as in `X`. -/
theorem coroot_root (C : CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (i j : s) :
    coroot α h s lam i (root s j) = (C.restrict s).cartan i j := by
  simp [coroot, hα]

/-- The weight of a signed sequence with divided powers projects to its weight. -/
theorem proj_wtDiv (w : List (ℤˣ × s × ℕ)) :
    proj α s lam (Udot.wtDiv (root s) w) =
      Udot.wtDiv α (w.map fun p => (p.1, ((p.2.1 : I), p.2.2))) := by
  simp [Udot.wtDiv, map_list_sum, Function.comp_def]

/-- A signed sequence with divided powers in the colours of a larger set is one of the
sequences of the restriction. -/
theorem exists_map_eq (w : List (ℤˣ × I × ℕ)) (hw : ∀ p ∈ w, p.2.1 ∈ s) :
    ∃ w' : List (ℤˣ × s × ℕ), (w'.map fun p => (p.1, ((p.2.1 : I), p.2.2))) = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons p w ih =>
    obtain ⟨w', hw'⟩ := ih fun q hq => hw q (List.mem_cons_of_mem _ hq)
    exact ⟨(p.1, ⟨p.2.1, hw p List.mem_cons_self⟩, p.2.2) :: w', by simp [hw']⟩

end Cover

end QuantumGroup
