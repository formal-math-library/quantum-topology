/-
Coloured invariants of braids from the Weyl modules of a quantum group at a value of the parameter.
-/
import Canon.Tilting.WeylModule
import Canon.QuantumGroup.RestrictedBraiding
import Canon.YangBaxter.SiteOperator
import Canon.RootSystem.Form
import Canon.Braid.Perm
import Canon.Lemmas.Tilting.Ribbon.WeylLattice
import Mathlib.LinearAlgebra.Trace

/-!
# Coloured braid invariants at a value of the parameter

Let `C` be a Cartan datum, `ζ` a unit of a commutative ring `k` and `s` a unit that plays the
part of the `L`-th root of `ζ`, with `L` the denominator of the invariant form.  For a finite
family of modules `V j` of the restricted quantum group at `ζ` a braid acts on the tensor powers
of `W = ∏ j, V j`: the generators through the R-matrix followed by the exchange of the two
factors.  A word in the generators and their inverses gets the product of their operators, and the
quantum trace of a braid is the trace of the operator of any word for it composed, on the strand of
colour `j`, with the projection to `V j` and `K_{2ρ}`.  The coloured invariant takes the Weyl
modules of the weights of the strands, which are free of finite rank for dominant weights.

## Main definitions

* `Export.pairingExponent C x y`: the integer `L (x, y)`, for the form `(α_i, α_j) = d i * a i j`.
* `Export.IsBraidQuantumTrace C s a β colour x`: `x` is the quantum trace of the braid `β` in the
  modules `a`.
* `Export.IsColouredBraidInvariant C ζ s β colour x`: `x` is the coloured invariant of the
  braid `β`.
-/

open TensorProduct

namespace Export

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The integer `L (x, y)` for two weights in fundamental weight coordinates: `L` is the least
positive integer with `L (x, y)` integral on all weights, and the form is the one with
`(α_i, α_j) = d i * a i j`.  It is the exponent of `s` in the scalar `q^(x, y)` for `s^L = q`.

See more: sawin-roots-of-unity p.5
Convention: the form is not divided by the least symmetriser, so it is the normalised one when that is 1 and a multiple of it otherwise; for a datum of finite type the division by the determinant is exact; for a singular Cartan matrix the value is 0. -/
noncomputable def pairingExponent (x y : I → ℤ) : ℤ :=
  C.formDenominator * C.scaledWeightForm x y / C.index

namespace ColouredBraid

variable {k : Type*} [CommRing k] {ζ : kˣ} (s : kˣ) {J : Type*} {V : J → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  (a : ∀ j, RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V j))

/-- The endomorphism of `∏ j, V j` that is `A j` on the factor of `j`. -/
noncomputable def diagonal (A : ∀ j, Module.End k (V j)) : Module.End k (∀ j, V j) :=
  LinearMap.pi fun j => A j ∘ₗ LinearMap.proj j

/-- The crossing on two copies of `∏ j, V j`: the R-matrix along the word `w`, with the diagonal
factor `s ^ L (x, y)` on weights `x`, `y`, followed by the exchange of the factors. -/
noncomputable def crossing (w : List I) : Module.End k ((∀ j, V j) ⊗[k] (∀ j, V j)) :=
  let e := fun (i : I) (t : ℕ) => diagonal fun j =>
    a j (RestrictedUq.E (RootDatum.rootLattice C) k ζ i t)
  let f := fun (i : I) (t : ℕ) => diagonal fun j =>
    a j (RestrictedUq.F (RootDatum.rootLattice C) k ζ i t)
  let P := fun μ : I → ℤ => diagonal fun j => RestrictedUq.weightProj (a j) μ
  (TensorProduct.comm k (∀ j, V j) (∀ j, V j)).toLinearMap ∘ₗ
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := ∀ j, V j) (N := ∀ j, V j)
      (rMatrixFormula (fun x y => ((s ^ pairingExponent C x y : kˣ) : k))
        (fun i => ζ ^ C.d i) e f P e f P w)

open Classical in
/-- The projection of `∏ j, V j` to the factor of `j`, followed by the action of `K_{2ρ}`
there. -/
noncomputable def pivot (j : J) : Module.End k (∀ j, V j) :=
  LinearMap.single k V j ∘ₗ a j (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) ∘ₗ
    LinearMap.proj j

/-- The operator of one letter of a braid word on the `n`-th tensor power: `(i, true)` stands for
`σ i` and acts by the crossing on the factors `i`, `i + 1`, and `(i, false)` for its inverse,
which acts there by the inverse of the crossing (`0` when the crossing is not invertible). -/
noncomputable def letterOperator [Module.Free k (∀ j, V j)] [Module.Finite k (∀ j, V j)] {n : ℕ}
    (w : List I) : Fin (n - 1) × Bool → Module.End k (⨂[k]^n (∀ j, V j))
  | (i, true) => YangBaxter.adjacentSite k (∀ j, V j) n i (crossing C s a w)
  | (i, false) => YangBaxter.adjacentSite k (∀ j, V j) n i (Ring.inverse (crossing C s a w))

/-- The operator `τ` of a braid word: the product of the operators of its letters, so that the
operator of a concatenation is the product of the operators. -/
noncomputable def wordOperator [Module.Free k (∀ j, V j)] [Module.Finite k (∀ j, V j)] {n : ℕ}
    (w : List I) (L : List (Fin (n - 1) × Bool)) : Module.End k (⨂[k]^n (∀ j, V j)) :=
  (L.map (letterOperator C s a w)).prod

omit [DecidableEq I] in
/-- The product of finitely many Weyl modules of dominant weights of a datum of finite type is
free. -/
theorem free_weylModules {C : CartanDatum I} (hC : C.IsFiniteType)
    {k : Type*} [CommRing k] (ζ : kˣ) {J : Type*} [Finite J] {g : J → I → ℤ}
    (hg : ∀ j i, 0 ≤ g j i) : Module.Free k (∀ j, Tilting.WeylModule C k ζ (g j)) := by
  have : ∀ j, Module.Free k (Tilting.WeylModule C k ζ (g j)) := fun j => by
    let := specializationAlgebra k ζ
    have h : Module.Free (laurentSubalgebra ℤ ℚ) (Tilting.WeylModule.IntegralForm C (g j)) := by
      rw [show g j = fun i => ((g j i).toNat : ℤ) from
        funext fun i => (Int.toNat_of_nonneg (hg j i)).symm]
      exact Tilting.WeylModule.IntegralForm.free C _ hC
    exact inferInstanceAs (Module.Free k (k ⊗[laurentSubalgebra ℤ ℚ]
      Tilting.WeylModule.IntegralForm C (g j)))
  infer_instance

omit [DecidableEq I] in
/-- The product of finitely many Weyl modules of dominant weights of a datum of finite type is
finitely generated. -/
theorem finite_weylModules {C : CartanDatum I} (hC : C.IsFiniteType)
    {k : Type*} [CommRing k] (ζ : kˣ) {J : Type*} [Finite J] {g : J → I → ℤ}
    (hg : ∀ j i, 0 ≤ g j i) : Module.Finite k (∀ j, Tilting.WeylModule C k ζ (g j)) := by
  have : ∀ j, Module.Finite k (Tilting.WeylModule C k ζ (g j)) := fun j => by
    let := specializationAlgebra k ζ
    have h : Module.Finite (laurentSubalgebra ℤ ℚ) (Tilting.WeylModule.IntegralForm C (g j)) := by
      rw [show g j = fun i => ((g j i).toNat : ℤ) from
        funext fun i => (Int.toNat_of_nonneg (hg j i)).symm]
      exact Tilting.WeylModule.IntegralForm.finite C _ hC
    exact inferInstanceAs (Module.Finite k (k ⊗[laurentSubalgebra ℤ ℚ]
      Tilting.WeylModule.IntegralForm C (g j)))
  infer_instance

end ColouredBraid

open ColouredBraid in
/-- `IsBraidQuantumTrace C s a β colour x` says that `x` is the quantum trace of the braid `β`
whose strand `p` carries the module `V (colour p)`, the modules being given by a family `a` of
representations of the restricted quantum group at `ζ` with finite free product `W = ∏ j, V j`.

A braid word acts on the `n`-th tensor power of `W` by the operator `τ` with
`τ (σ i) = id ⊗ B ⊗ id`, `τ (σ i)⁻¹ = id ⊗ B⁻¹ ⊗ id` and `τ` of a product the product, where `B`
is the R-matrix along a reduced word of the longest element followed by the exchange of the
factors, with the diagonal factor `s ^ L (x, y)`, `s ^ L = ζ`, on weights `x`, `y`.  The scalar
`x` is the trace of `τ` of a word for `β` composed with the tensor product over the strands of the
projection to the module of the strand followed by `K_{2ρ}`, whatever the word and the reduced
word.  The colouring is constant on the cycles of the permutation of `β`, so this is the quantum
trace on the tensor product of the modules of the strands.

See more: garoufalidis-le-q-holonomic p.12
See more: sawin-roots-of-unity p.9
See more: garoufalidis-le-q-holonomic p.11
Convention: any finite type, not only `sl₂`; colours constant on cycles, as for the closure (else no value); `s ^ L = ζ`, `B` invertible required; `B`: R-matrix of `ΔE = E⊗K + 1⊗E`, then exchange; with this coproduct the braid meets `K_{2ρ}`, as in Sawin's `qtr`, on every strand; zero strands give 1. -/
def IsBraidQuantumTrace {k : Type*} [CommRing k] {ζ : kˣ} (s : kˣ) {J : Type*} {V : J → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] [Module.Free k (∀ j, V j)]
    [Module.Finite k (∀ j, V j)]
    (a : ∀ j, RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V j)) {n : ℕ}
    (β : Braid.BraidGroup n) (colour : Fin n → J) (x : k) : Prop :=
  s ^ C.formDenominator = ζ ∧ (∀ p, colour (Braid.BraidGroup.toPerm n β p) = colour p) ∧
  C.IsFiniteType ∧ ∀ w, C.IsLongestWord w →
    IsUnit (crossing C s a w) ∧
    ∀ L : List (Fin (n - 1) × Bool), Braid.BraidGroup.mk n (FreeGroup.mk L) = β →
      x = LinearMap.trace k (⨂[k]^n (∀ j, V j))
        (wordOperator C s a w L * PiTensorProduct.map fun p => pivot C a (colour p))

open ColouredBraid in
/-- `IsColouredBraidInvariant C ζ s β colour x` says that `x` is the Reshetikhin–Turaev invariant,
at the value `ζ` of the quantum parameter, of the closure of the braid `β` whose strand `p` is
coloured by the Weyl module of the dominant weight `colour p`: the unit `s` satisfies `s ^ L = ζ`,
the colouring is constant on the cycles of the permutation of the braid, and `x` is the quantum
trace of the braid in the Weyl modules at `ζ` of the weights that occur as colours.  These modules
are free of finite rank (`ColouredBraid.free_weylModules`, `ColouredBraid.finite_weylModules`).

See more: sawin-roots-of-unity p.9
See more: garoufalidis-le-q-holonomic p.12
Convention: a relation, empty unless the datum is of finite type, the colours are dominant and constant on components and `s ^ L = ζ` (`L` the denominator of the form); any finite type and commutative ring; the closure has the blackboard framing, as in `Export.IsBraidQuantumTrace`. -/
def IsColouredBraidInvariant {k : Type*} [CommRing k] (ζ s : kˣ) {n : ℕ}
    (β : Braid.BraidGroup n) (colour : Fin n → I → ℤ) (x : k) : Prop :=
  ∃ (hC : C.IsFiniteType) (hl : ∀ c : Set.range colour, ∀ i, 0 ≤ (c : I → ℤ) i),
    have := free_weylModules hC ζ hl
    have := finite_weylModules hC ζ hl
    IsBraidQuantumTrace C s (fun c : Set.range colour => Tilting.WeylModule.action C k ζ c)
      β (Set.rangeFactorization colour) x

end Export
