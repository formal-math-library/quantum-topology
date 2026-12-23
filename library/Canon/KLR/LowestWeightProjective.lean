/-
The projective module of a lowest weight next to its dual weight and its simple quotient, after
Webster, Knot invariants and higher representation theory, §7.1.
-/
import Canon.KLR.ParameterPolynomials
import Canon.KLR.StandardQuotient
import Canon.KLR.StendhalDividedIdempotent
import Canon.LinearAlgebra.RootSystem.ExtremalSequence
import Mathlib.RingTheory.Jacobson.Radical

/-!
# The module `P^(0, 2ρ∨(λ))_{i_λ}` and the simple module `L_λ`

Let `λ` be a dominant weight of a root pairing with a base, `w₀` a reduced word of the longest
element of the Weyl group and `λ* = -w₀ λ`. The sequence `i_λ` of divided powers of the word
gives a diagram with two red strands, `λ` and `λ*`, and all black strands between them.

## Main definitions

* `KLR.lowestWeightProjective`: the right module of this diagram over `T^(λ, λ*)`.
* `KLR.lowestWeightSimple`: its simple quotient `L_λ`, as the quotient by the intersection of
  the maximal submodules.
-/

universe u v

namespace KLR

variable {ι : Type u} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} (b : P.Base)

namespace lowestWeightProjective

/-- The list `w` of simple roots is a reduced word of the longest element `w₀` of the Weyl
group: the reflections of its letters, applied one after another, send every simple root to a
negative root, and there are as many letters as positive roots. -/
def IsLongestWord (w : List b.support) : Prop :=
  (∀ i : b.support, ¬ b.IsPos (w.foldl (fun j a => P.reflectionPerm a j) i)) ∧
    w.length = Nat.card {i : ι // b.IsPos i}

/-- The numbers `λ^i = ⟨λ, α_i^∨⟩` of a dominant weight, as natural numbers. -/
def coefficients (μ : X) (i : b.support) : ℕ :=
  (P.toLinearMap μ (P.coroot i)).toNat

/-- The weights `(λ, λ*)` on the red strands, `λ* = -w₀ λ`. -/
def redWeights (lam : X) (w : List b.support) : Fin 2 → b.support → ℕ :=
  ![coefficients b lam, coefficients b (-(w.foldl (fun μ a => P.reflection a μ) lam))]

/-- The sequence `i_λ` of divided powers of the word, its powers as natural numbers. -/
def blackSequence (lam : X) (w : List b.support) : List (b.support × ℕ) :=
  (b.extremalSequence w lam).map fun x => (x.1, x.2.toNat)

/-- The placement `(0, n)` of the two red strands: the `n` entries of the sequence stand
between them. -/
def placement (lam : X) (w : List b.support) :
    Fin 2 →o Fin ((blackSequence b lam w).length + 1) :=
  ⟨![0, Fin.last _], Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact Fin.zero_le _⟩

/-- The multiset of the labels of the black strands of `i_λ`. -/
noncomputable abbrev blackLabels (lam : X) (w : List b.support) : Multiset b.support :=
  ∑ j, KLRAlgebra.divContent
    (StendhalAlgebra.dividedIdem.block (blackSequence b lam w) (placement b lam w) j)

/-- The matrix `Q` is a choice of Webster's parameter polynomials for the Cartan datum of the
root pairing: the datum with Cartan matrix `c_ij = ⟨α_j, α_i^∨⟩` on the simple roots and some
symmetrizers, of which the algebra keeps only `Q`. -/
def IsParameterMatrix {k : Type v} [CommRing k]
    (Q : b.support → b.support → MvPolynomial (Fin 2) k) : Prop :=
  ∃ D : QuantumGroup.CartanDatum b.support,
    (∀ i j, D.cartan i j = P.pairing j i) ∧ IsParameterPolynomials D Q

end lowestWeightProjective

open lowestWeightProjective

variable {k : Type v} [CommRing k] (Q : b.support → b.support → MvPolynomial (Fin 2) k)

/-- The standard and projective module `S^(0, 2ρ∨(λ))_{i_λ} = P^(0, 2ρ∨(λ))_{i_λ}` over
`T^(λ, λ*)`, for a dominant weight `λ` and a reduced word `w` of the longest element `w₀`:
the right ideal `e T^(λ, λ*)`, where `e` is the image of Webster's idempotent of the sequence
`i_λ` of divided powers with both of the red strands outside it, `λ` on the left of all black
strands and `λ* = -w₀ λ` on their right.

See more: webster-knot-invariants-higher-rep p.71
See more: webster-knot-invariants-higher-rep p.70
See more: webster-knot-invariants-higher-rep p.71
Convention: given as the projective module of the equation S = P, not by applying a standardization functor; a right module is a submodule of the algebra over the opposite ring, in the block of the black labels of i_λ; the root pairing over ℤ with a base is the root datum, finite when a longest word is given, and `Q` is any choice of parameters for its Cartan matrix; the choice of the pairing of V_λ with V_{λ*} is not part of the module. -/
noncomputable def lowestWeightProjective (_hQ : IsParameterMatrix b Q) (lam : X)
    (_hlam : ∀ i : b.support, 0 ≤ P.toLinearMap lam (P.coroot i)) (w : List b.support)
    (_hw : IsLongestWord b w) :
    Submodule (TensorProductAlgebra Q (redWeights b lam w) (blackLabels b lam w))ᵐᵒᵖ
      (TensorProductAlgebra Q (redWeights b lam w) (blackLabels b lam w)) :=
  Submodule.span _ {TensorProductAlgebra.mk Q (redWeights b lam w)
    (StendhalAlgebra.dividedIdem Q (redWeights b lam w) (blackSequence b lam w)
      (placement b lam w))}

namespace lowestWeightSimple

/-- The intersection of the maximal submodules of `P^(0, 2ρ∨(λ))_{i_λ}`, the kernel of the map
onto `L_λ`. -/
noncomputable abbrev radical {k : Type v} [Field k]
    (Q : b.support → b.support → MvPolynomial (Fin 2) k) (hQ : IsParameterMatrix b Q) (lam : X)
    (hlam : ∀ i : b.support, 0 ≤ P.toLinearMap lam (P.coroot i)) (w : List b.support)
    (hw : IsLongestWord b w) :
    Submodule (TensorProductAlgebra Q (redWeights b lam w) (blackLabels b lam w))ᵐᵒᵖ
      ↥(lowestWeightProjective b Q hQ lam hlam w hw) :=
  Module.jacobson _ _

end lowestWeightSimple

/-- The simple module `L_λ` over `T^(λ, λ*)`: the module onto which `lowestWeightProjective`
surjects, given as its quotient by the intersection of its maximal submodules. Where there is
exactly one maximal submodule this quotient is simple and is, up to isomorphism, the only simple
quotient.

See more: webster-knot-invariants-higher-rep p.71
See more: webster-knot-invariants-higher-rep p.71
Convention: the quotient by the radical of the module, with no choice of a maximal submodule; that there is only one maximal submodule is the theorem of the source; modules are ungraded, so the grading shift of the simple module is not recorded. -/
def lowestWeightSimple {k : Type v} [Field k]
    (Q : b.support → b.support → MvPolynomial (Fin 2) k) (hQ : IsParameterMatrix b Q) (lam : X)
    (hlam : ∀ i : b.support, 0 ≤ P.toLinearMap lam (P.coroot i)) (w : List b.support)
    (hw : IsLongestWord b w) : Type _ :=
  ↥(lowestWeightProjective b Q hQ lam hlam w hw) ⧸
    lowestWeightSimple.radical b Q hQ lam hlam w hw

namespace lowestWeightSimple

variable {k : Type v} [Field k] (Q : b.support → b.support → MvPolynomial (Fin 2) k) (hQ : IsParameterMatrix b Q) (lam : X)
  (hlam : ∀ i : b.support, 0 ≤ P.toLinearMap lam (P.coroot i)) (w : List b.support)
  (hw : IsLongestWord b w)

/-- The additive group of the quotient `L_λ`. -/
noncomputable instance : AddCommGroup (lowestWeightSimple b Q hQ lam hlam w hw) :=
  inferInstanceAs (AddCommGroup (↥(lowestWeightProjective b Q hQ lam hlam w hw) ⧸
    radical b Q hQ lam hlam w hw))

/-- `L_λ` is a right module over `T^(λ, λ*)`. -/
noncomputable instance :
    Module (TensorProductAlgebra Q (redWeights b lam w) (blackLabels b lam w))ᵐᵒᵖ
      (lowestWeightSimple b Q hQ lam hlam w hw) :=
  inferInstanceAs (Module _ (↥(lowestWeightProjective b Q hQ lam hlam w hw) ⧸
    radical b Q hQ lam hlam w hw))

/-- The surjection of the projective module onto `L_λ`. -/
noncomputable def mk :
    ↥(lowestWeightProjective b Q hQ lam hlam w hw) →ₗ[
      (TensorProductAlgebra Q (redWeights b lam w) (blackLabels b lam w))ᵐᵒᵖ]
      lowestWeightSimple b Q hQ lam hlam w hw :=
  (radical b Q hQ lam hlam w hw).mkQ

end lowestWeightSimple

end KLR
