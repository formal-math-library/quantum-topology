import Canon.GroupTheory.Coxeter.Basic
import Canon.GroupTheory.Coxeter.Examples
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SemidirectProduct

/-- The action of `C₂ = Multiplicative (ZMod 2)` on `C₈ = Multiplicative (ZMod 8)` in which the
generator acts by `x ↦ x³` (multiplication by the unit `3` of `ZMod 8`, which squares to `1`).
See more: Webb, *A course in finite group representation theory*, p. 265, prose, unnumbered.
Catalogue: rt-def-semidihedral-group. -/
def SemidihedralGroup16.action : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 8)) :=
  ((MulAutMultiplicative (G := ZMod 8)).symm.toMonoidHom.comp
    (DistribMulAction.toAddAut (ZMod 8)ˣ (ZMod 8))).comp
    (AddMonoidHom.toMultiplicativeLeft
      (ZMod.lift 2 ⟨zmultiplesHom _ (Additive.ofMul (ZMod.unitOfCoprime 3 (by decide))),
        by decide⟩))

/-- The semidihedral (quasidihedral) group `SD₁₆ = ⟨x, y | x⁸ = y² = 1, y x y⁻¹ = x³⟩` of
order 16, realised as the semidirect product `C₈ ⋊ C₂` for `SemidihedralGroup16.action`.
See more: Webb, *A course in finite group representation theory*, p. 265, prose, unnumbered.
Catalogue: rt-def-semidihedral-group. -/
abbrev SemidihedralGroup16 : Type :=
  Multiplicative (ZMod 8) ⋊[SemidihedralGroup16.action] Multiplicative (ZMod 2)

namespace SemidihedralGroup16

/-- The generator `x` of `SD₁₆`, of order 8.
See more: Webb, *A course in finite group representation theory*, p. 265, prose, unnumbered.
Catalogue: rt-def-semidihedral-group. -/
def x : SemidihedralGroup16 := SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- The generator `y` of `SD₁₆`, of order 2.
See more: Webb, *A course in finite group representation theory*, p. 265, prose, unnumbered.
Catalogue: rt-def-semidihedral-group. -/
def y : SemidihedralGroup16 := SemidirectProduct.inr (Multiplicative.ofAdd 1)

end SemidihedralGroup16

/-- The action of `C₃ = Multiplicative (ZMod 3)` on `C₇ = Multiplicative (ZMod 7)` in which the
generator acts by `x ↦ x²` (multiplication by the unit `2` of `ZMod 7`, of order 3).
See more: Webb, *A course in finite group representation theory*, pp. 265–266, prose, unnumbered.
Catalogue: rt-def-frobenius-group-order-21. -/
def FrobeniusGroup21.action : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) :=
  ((MulAutMultiplicative (G := ZMod 7)).symm.toMonoidHom.comp
    (DistribMulAction.toAddAut (ZMod 7)ˣ (ZMod 7))).comp
    (AddMonoidHom.toMultiplicativeLeft
      (ZMod.lift 3 ⟨zmultiplesHom _ (Additive.ofMul (ZMod.unitOfCoprime 2 (by decide))),
        by decide⟩))

/-- The Frobenius group `C₇ ⋊ C₃ = ⟨x, y | x⁷ = y³ = 1, y x y⁻¹ = x²⟩` of order 21, the
nonabelian group of order 21, realised as the semidirect product for `FrobeniusGroup21.action`.
See more: Webb, *A course in finite group representation theory*, pp. 265–266, prose, unnumbered.
Catalogue: rt-def-frobenius-group-order-21. -/
abbrev FrobeniusGroup21 : Type :=
  Multiplicative (ZMod 7) ⋊[FrobeniusGroup21.action] Multiplicative (ZMod 3)

namespace FrobeniusGroup21

/-- The generator `x` of `C₇ ⋊ C₃`, of order 7.
See more: Webb, *A course in finite group representation theory*, pp. 265–266, prose, unnumbered.
Catalogue: rt-def-frobenius-group-order-21. -/
def x : FrobeniusGroup21 := SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- The generator `y` of `C₇ ⋊ C₃`, of order 3.
See more: Webb, *A course in finite group representation theory*, pp. 265–266, prose, unnumbered.
Catalogue: rt-def-frobenius-group-order-21. -/
def y : FrobeniusGroup21 := SemidirectProduct.inr (Multiplicative.ofAdd 1)

end FrobeniusGroup21

namespace CoxeterMatrix

/-- The universal Coxeter matrix on `B`: `m_{ii} = 1` and `m_{ii'} = ∞` (stored as `0`) for
`i ≠ i'`, so that its Coxeter group `⟨s_i | s_i² = e⟩` has no braid relations; it is the free
product of copies of `ℤ/2` indexed by `B`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Example (D), §2.3, p. 6.
Catalogue: rt-def-universal-coxeter-group. -/
def universal (B : Type*) [DecidableEq B] : CoxeterMatrix B where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := Matrix.IsSymm.ext fun i j => by simp only [Matrix.of_apply, @eq_comm _ j i]
  diagonal := by simp
  off_diagonal := by
    intro i j h
    simp [h]

end CoxeterMatrix

/-- The universal Coxeter group of rank `n`, `Uₙ = ⟨s₁, …, sₙ | s₁² = ⋯ = sₙ² = e⟩`, the Coxeter
group of `CoxeterMatrix.universal (Fin n)`, with Coxeter system
`(CoxeterMatrix.universal (Fin n)).toCoxeterSystem`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Example (D), §2.3, p. 6.
Catalogue: rt-def-universal-coxeter-group. -/
abbrev UniversalCoxeterGroup (n : ℕ) : Type := (CoxeterMatrix.universal (Fin n)).Group

namespace CoxeterSystem

variable {W : Type*} [Group W] {M : CoxeterMatrix (Fin 2)} (cs : CoxeterSystem M W)

/-- In a rank-two Coxeter system `⟨s, r⟩` (`s = cs.simple 0`, `r = cs.simple 1`), the element
`s(i) = s r s ⋯` with `i` alternating factors starting with `s`: the product of the reverse of
Mathlib's `alternatingWord 1 0 i` (which ends in `0`). So `s(0) = e`, `s(1) = s`, `s(2) = sr`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Notation 3.3, p. 15.
Catalogue: rt-not-s-r-notation-dihedral-group-i2. -/
def alternatingS (i : ℕ) : W := cs.wordProd (alternatingWord 1 0 i).reverse

/-- In a rank-two Coxeter system `⟨s, r⟩` (`s = cs.simple 0`, `r = cs.simple 1`), the element
`r(i) = r s r ⋯` with `i` alternating factors starting with `r`. So `r(0) = e`, `r(1) = r`,
`r(2) = rs`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Notation 3.3, p. 15.
Catalogue: rt-not-s-r-notation-dihedral-group-i2. -/
def alternatingR (i : ℕ) : W := cs.wordProd (alternatingWord 0 1 i).reverse

end CoxeterSystem
