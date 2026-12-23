import Canon.Algebra.Lie.SLTwoTriple.Principal
import Mathlib.Data.Fintype.Parity
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

open LieAlgebra LieAlgebra.SpecialLinear

namespace Matrix.SpecialLinearGroup
variable {k : Type*} [Field k]

/-- The adjoint action `x ↦ g x g⁻¹` of `SL₂(k)` on `sl₂`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §B, unnumbered (standing setup).
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
def conjSl (g : SpecialLinearGroup (Fin 2) k) (x : sl (Fin 2) k) : sl (Fin 2) k :=
  ⟨(g : Matrix (Fin 2) (Fin 2) k) * x.1 * ((g⁻¹ : SpecialLinearGroup (Fin 2) k) : Matrix _ _ k),
    LinearMap.mem_ker.2 <| by rw [Matrix.traceLinearMap_apply, Matrix.trace_mul_cycle, ← coe_mul,
      inv_mul_cancel, coe_one, one_mul]; exact LinearMap.mem_ker.1 x.2⟩

/-- The diagonal cocharacter `t ↦ diag(t, t⁻¹)` of `SL₂(k)`, Mathlib's `diag2` as a hom.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §B, unnumbered (standing setup).
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
def diagCocharacter : kˣ →* SpecialLinearGroup (Fin 2) k where
  toFun t := diag2 (t : k) t.ne_zero
  map_one' := Subtype.ext <| by
    simp only [Units.val_one, diag2_coe', inv_one, coe_one, Matrix.one_fin_two]
  map_mul' s t := Subtype.ext <| by
    simp only [Units.val_mul, coe_mul, diag2_coe', Matrix.mul_fin_two, mul_inv, mul_zero,
      zero_mul, add_zero, zero_add]
end Matrix.SpecialLinearGroup

namespace LieAlgebra
variable (K : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- `x` is principal nilpotent: `ad x` nilpotent, `x ∈ [𝔤, 𝔤]`, `dim ker (ad x)` least possible.
See more: ginzburg-perverse-loop-group, §1.6, equations (1.6.1)-(1.6.2).
Catalogue: rt-con-principal-sl2-triple. -/
def IsPrincipalNilpotent (x : L) : Prop :=
  IsNilpotent (ad K L x) ∧ x ∈ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ∧
    ∀ y : L, Module.finrank K (ad K L x).ker ≤ Module.finrank K (ad K L y).ker

variable (L) in
/-- A principal `sl₂`-triple: a Lie algebra map `j : sl₂ → 𝔤` with `j(E₁₂)` principal nilpotent.
See more: ginzburg-perverse-loop-group, §1.6, equations (1.6.1)-(1.6.2).
Catalogue: rt-con-principal-sl2-triple. -/
structure PrincipalSl2Triple where
  /-- The map `j : sl₂ → 𝔤`. -/
  toLieHom : sl (Fin 2) K →ₗ⁅K⁆ L
  isPrincipalNilpotent : IsPrincipalNilpotent K (toLieHom (single 0 1 zero_ne_one 1))

namespace PrincipalSl2Triple
variable {K} (j : PrincipalSl2Triple K L)

/-- The principal nilpotent `n = j(e)` of a principal `sl₂`-triple.
See more: ginzburg-perverse-loop-group, §1.6, equations (1.6.1)-(1.6.2).
Catalogue: rt-con-principal-sl2-triple. -/
def nilpotent : L := j.toLieHom (single 0 1 zero_ne_one 1)

/-- The neutral element `h = j(diag(1, -1))` of a principal `sl₂`-triple.
See more: ginzburg-perverse-loop-group, §1.6, equations (1.6.1)-(1.6.2).
Catalogue: rt-con-principal-sl2-triple. -/
def neutral : L := j.toLieHom (singleSubSingle 0 1 1)

/-- The element `a_t = n + t^∨` for the choice of `t` with `t^∨ = h`: `a_t = n + h`.
See more: ginzburg-perverse-loop-group, §5.5, prose (p. 57).
Catalogue: rt-con-choice-t-h-making-cartan-subalgebra-g. -/
def regularElement : L := j.nilpotent + j.neutral

/-- `𝔞_t`, the centraliser of `a_t = n + h` for the choice `t^∨ = h` (a Cartan subalgebra).
See more: ginzburg-perverse-loop-group, §5.5, prose (p. 57).
Catalogue: rt-con-choice-t-h-making-cartan-subalgebra-g. -/
def cartan : LieSubalgebra K L := centralizer K {j.regularElement}

/-- A decomposition `𝔤 = ⊕ 𝔤_i` into irreducibles under the principal `sl₂` (the image of `j`),
with a highest weight vector `ǎ_i ≠ 0` (killed by `ad n`) in each `𝔤_i`.
See more: ginzburg-perverse-loop-group, §1.8, prose.
Catalogue: rt-con-decomposition-g-irreducible-sl2-submodules. -/
structure Decomposition (ι : Type*) [DecidableEq ι] where
  /-- The summands `𝔤_i`. -/
  summand : ι → LieSubmodule K j.toLieHom.range L
  isInternal : DirectSum.IsInternal fun i => (summand i).toSubmodule
  isIrreducible : ∀ i, LieModule.IsIrreducible K j.toLieHom.range (summand i)
  /-- The highest weight vectors `ǎ_i`. -/
  highestWeightVector : ι → L
  highestWeightVector_mem : ∀ i, highestWeightVector i ∈ summand i
  highestWeightVector_ne_zero : ∀ i, highestWeightVector i ≠ 0
  lie_nilpotent_highestWeightVector : ∀ i, ⁅j.nilpotent, highestWeightVector i⁆ = 0
end PrincipalSl2Triple

namespace Basis
variable {K} {ι : Type*} [Fintype ι] [DecidableEq ι] {H : LieSubalgebra K L}
  (b : Basis ι H)

/-- The principal grading: `𝔤_d = ker (ad ρ̌ - d) = ker (ad 2ρ̌ - 2d)`; `𝔟 = ⊕_{d ≥ 0} 𝔟_d`
(char 0: in char `p` the degrees `d` and `d + p` coincide).
See more: frenkel-gaitsgory-local-geometric-langlands, §1.3, unnumbered.
Catalogue: rt-con-principal-grading-b-negative-principal-nilpotent-p-1. -/
def principalGrading [CharZero K] (d : ℤ) : Submodule K L :=
  (ad K L b.twoRhoCheck).eigenspace (2 * d : K)

/-- `V_i^can`, the `ad p₁`-invariants in `𝔫_i = 𝔤_i`.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 114.
See more: frenkel-gaitsgory-local-geometric-langlands, §1.3, unnumbered.
Catalogue: rt-con-canonical-transversal-subspace-v-can-ad-p-1-invariants. -/
def canonicalTransversalComponent [CharZero K] (p : L) (i : ℤ) : Submodule K L :=
  LinearMap.ker (ad K L p) ⊓ b.principalGrading i

/-- `V^can = ⊕_{i > 0} V_i^can`, the `ad p₁`-invariants in `𝔫` (`V_i^can = 0` unless `i ∈ E`).
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 114.
See more: frenkel-gaitsgory-local-geometric-langlands, §1.3, unnumbered.
Catalogue: rt-con-canonical-transversal-subspace-v-can-ad-p-1-invariants. -/
def canonicalTransversal [CharZero K] (p : L) : Submodule K L :=
  ⨆ i : {i : ℤ // 0 < i}, b.canonicalTransversalComponent p i
end Basis

/-- `𝔫`, the Lie subalgebra spanned by the eigenspaces of `ad h₁` for negative eigenvalues
(char 0, so that no negative integer is `0` in `K`).
See more: ginzburg-perverse-loop-group, §5.2, prose.
Catalogue: rt-con-nilpotent-subalgebra-n-attached-h1. -/
def negEigenSubalgebra [CharZero K] (h : L) : LieSubalgebra K L :=
  LieSubalgebra.lieSpan K L (⋃ j : ℤ, ⋃ (_ : j < 0), ((ad K L h).eigenspace (j : K) : Set L))

variable {K} {ι : Type*} [Fintype ι]

/-- `P` (in the coordinates of `B`) is killed by `D_x`, `D_x X_k = (⁅x, ·⁆)_k`, for every `x`
(char 0: in char `p` every `X_k ^ p` is killed, and this is not `G`-invariance).
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-def-exponents-reductive-group. -/
def IsAdInvariantPolynomial [CharZero K] (B : Module.Basis ι K L) (P : MvPolynomial ι K) : Prop :=
  ∀ x : L, MvPolynomial.mkDerivation K
    (fun k => (∑ l, B.repr ⁅x, B l⁆ k • MvPolynomial.X l : MvPolynomial ι K)) P = 0

/-- `d` is the multiset of BZSV's exponents: the degrees of free homogeneous invariant generators
(char 0).
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-def-exponents-reductive-group. -/
def IsFundamentalDegrees [CharZero K] (B : Module.Basis ι K L) (d : Multiset ℕ) : Prop :=
  ∃ (r : ℕ) (deg : Fin r → ℕ) (P : Fin r → MvPolynomial ι K), (List.ofFn deg : Multiset ℕ) = d ∧
    (∀ i, (P i).IsHomogeneous (deg i)) ∧ (∀ i, IsAdInvariantPolynomial B (P i)) ∧
    AlgebraicIndependent K P ∧ ∀ Q, IsAdInvariantPolynomial B Q → Q ∈ Algebra.adjoin K (Set.range P)

/-- `φ : sl₂ → 𝔤` is even: `ad φ(diag(1, -1))` has only even weights, `𝔤 = ⊕_n ker (ad h - 2n)`
(char 0: in char `p` every element of `𝔽_p` is an even integer).
See more: ben-zvi-sakellaridis-venkatesh-relative, §14.9, unnumbered, prose.
Catalogue: rt-def-even-sl2. -/
def IsEvenSl2 [CharZero K] (φ : sl (Fin 2) K →ₗ⁅K⁆ L) : Prop :=
  ⨆ n : ℤ, (ad K L (φ (singleSubSingle 0 1 1))).eigenspace (2 * n : K) = ⊤

open Matrix.SpecialLinearGroup
/-- A homomorphism `ϕ : SL₂ → G` of algebraic groups over an infinite field `k`, with its
differential `dϕ : sl₂ → 𝔤`, given on the points: `G` stands for the group of points, `L = 𝔤` for its
Lie algebra and `Ad` for the adjoint action. The laws tie `dϕ` to `ϕ`: `Ad(ϕ g) (dϕ x) = dϕ (g x g⁻¹)`,
and `Ad ∘ ϕ` is polynomial on the two unipotent subgroups, with derivative `ad ∘ dϕ`, that is,
`Ad(ϕ(1 + t E₁₂)) = ∑ tⁿ Pₙ` for operators `Pₙ` of `𝔤`, almost all zero, with `P₁ = ad dϕ(E₁₂)`, and
likewise for `E₂₁`. In characteristic zero `Pₙ = (ad dϕ(E₁₂))ⁿ / n!`; in characteristic `p` the `Pₙ`
with `n ≥ p` are not determined by `dϕ`. The source takes `k` algebraically closed, `G` reductive and
the characteristic large; over a finite field the points would not determine the differential.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §B, unnumbered (standing setup).
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
structure Sl2Homomorphism (k G L : Type*) [Field k] [Infinite k] [Group G] [LieRing L]
    [LieAlgebra k L] (Ad : Representation k G L) where
  /-- The homomorphism `ϕ`. -/
  toMonoidHom : Matrix.SpecialLinearGroup (Fin 2) k →* G
  /-- The differential `dϕ`. -/
  diff : sl (Fin 2) k →ₗ⁅k⁆ L
  map_conj : ∀ g x, Ad (toMonoidHom g) (diff x) = diff (conjSl g x)
  /-- The derivative at `t = 0` of `Ad(ϕ(1 + t E₁₂))` is `ad dϕ(E₁₂)`. -/
  map_transvection_upper : ∃ P : Polynomial (Module.End k L),
    P.coeff 1 = ad k L (diff (single 0 1 zero_ne_one 1)) ∧
      ∀ t : k, Ad (toMonoidHom (transvection zero_ne_one t)) = P.sum fun n A => t ^ n • A
  /-- The derivative at `t = 0` of `Ad(ϕ(1 + t E₂₁))` is `ad dϕ(E₂₁)`. -/
  map_transvection_lower : ∃ P : Polynomial (Module.End k L),
    P.coeff 1 = ad k L (diff (single 1 0 one_ne_zero 1)) ∧
      ∀ t : k, Ad (toMonoidHom (transvection one_ne_zero t)) = P.sum fun n A => t ^ n • A

namespace Sl2Homomorphism
variable {k G L : Type*} [Field k] [Infinite k] [Group G] [LieRing L] [LieAlgebra k L]
  {Ad : Representation k G L} (ϕ : Sl2Homomorphism k G L Ad)

/-- `s = ϕ(diag(-1, -1))`, the image of `-1 ∈ SL₂(k)`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §B, unnumbered (standing setup).
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
def centralElement : G := ϕ.toMonoidHom (-1)

/-- `e = dϕ(E₁₂)`, the image of the standard upper-triangular nilpotent.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §B, unnumbered (standing setup).
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
def nilpotent : L := ϕ.diff (single 0 1 zero_ne_one 1)

/-- The cocharacter `φ(t) = ϕ(diag(t, t⁻¹))`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §B, unnumbered (standing setup).
Catalogue: rt-con-standing-data-appendix-b-sl2-homomorphism-associated-element. -/
def cocharacter : kˣ →* G := ϕ.toMonoidHom.comp diagCocharacter
end Sl2Homomorphism

end LieAlgebra
