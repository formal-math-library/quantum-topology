/-
The quasi-K-matrix of a quantum symmetric pair and the other factors of its universal K-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Braid
import Canon.Lemmas.QuantumGroup.KMatrix.Xi
import Canon.QuantumGroup.Grading
import Canon.QuantumGroup.LusztigOperator
import Canon.QuantumGroup.SymmetricPair
import Canon.QuantumGroup.Triangular

/-!
# The factors of the universal K-matrix

For the coideal subalgebra `B_{c,s}` of a quantum symmetric pair of finite type Balagović and Kolb
construct the universal K-matrix as a product `𝒦 = 𝔛 ξ T_{w_X}⁻¹ T_{w₀}⁻¹` in the completion `𝒰`
of the quantum group.  This file defines the factors.

## Main definitions

* `FurtherTheorems.QuasiKMatrix.lusztigElement C q w`: Lusztig's element `T_w` of `𝒰`.
* `FurtherTheorems.QuasiKMatrix.IsQuasiKMatrix`: the quasi-K-matrix `𝔛` of `B_{c,s}`.
* `FurtherTheorems.QuasiKMatrix.IsWeightScalar`: the factor `ξ`, a scalar on every weight space.
-/

universe u

namespace FurtherTheorems.QuasiKMatrix

open QuantumGroup QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]

section Generic

variable (q : kˣ) [Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

omit [DecidableEq I] in
variable {C q} in
/-- Lusztig's operator `T_i` on an object of `O_int` is the braid element of the quantum `sl₂` of
the index `i`. -/
theorem lusztigT_eq_braidOp (M : OIntRep C q) (i : I) :
    Uq.lusztigT q (RootDatum.rootLattice C) (RepModule M.ρ) i = braidOp M i := by
  have hM : FiniteDimensional k (RepModule M.ρ) := M.finiteDimensional
  have hM' : FiniteDimensional k M.V := M.finiteDimensional
  refine Uq.lusztigT_eq_braidElt hq.out (eq_top_iff.2 (M.iSup_weightSpace.symm.le.trans ?_)) i
    (isSl2WeightModule M i)
  exact iSup_le fun x => le_iSup
    (weightSpace q (RootDatum.rootLattice C) (RepModule M.ρ)) (C.weight x)

/-- Lusztig's operators `T_i` on the objects of `O_int` form an invertible element of `𝒰`. -/
noncomputable def lusztigUnit (i : I) : (completion C q)ˣ :=
  IsUnit.unit (a := (⟨fun M => Uq.lusztigT q (RootDatum.rootLattice C) (RepModule M.ρ) i,
    fun M N f hf => by
      have hM := M.finiteDimensional
      have hN := N.finiteDimensional
      have h := comp_wordOp hf [i]
      rw [wordOp_cons, wordOp_cons, wordOp_nil, wordOp_nil, mul_one, mul_one] at h
      rwa [← lusztigT_eq_braidOp, ← lusztigT_eq_braidOp] at h⟩ : completion C q))
    (isUnit_completion fun M => by
      have hM := M.finiteDimensional
      have h := isUnit_braidOp M i
      rwa [← lusztigT_eq_braidOp] at h)

/-- **Lusztig's element `T_w`** of the completion `𝒰` for a word `w = [i₁, …, i_r]`: on every object
of `O_int` it is the product `T_{i₁} ⋯ T_{i_r}` of Lusztig's operators `T_i = T''_{i,1}`. It is
invertible, and reduced words of one element of the Weyl group give the same `T_w`
(`FurtherTheorems.QuasiKMatrix.lusztigElement_eq_of_wordProd_eq`). With the condition
`a - b + c = λ(h_i)` that Balagović and Kolb print for `T_i` all terms of the sum would vanish on
some non-zero vector (`FurtherTheorems.QuasiKMatrix.exists_ne_zero_forall_literal`). Products along
words and Lusztig's formula for `T_i` determine these elements
(`FurtherTheorems.QuasiKMatrix.forall_eq_lusztigElement_iff`), and `T_i⁻¹` is given by the printed sum
(`FurtherTheorems.QuasiKMatrix.lusztigElement_singleton_inv_apply`).

See more: balagovic-kolb-universal-k-matrix p.15
Convention: an element of the Weyl group is given by a word, the source's `T_w` being that of a reduced one; the condition on the sum for `T_i` is `-a + b - c = λ(h_i)`, as in Lusztig, where the page prints `a - b + c`, and makes `T_i` inverse to the printed `T_i⁻¹`. -/
noncomputable def lusztigElement (w : List I) : (completion C q)ˣ :=
  (w.map (lusztigUnit C q)).prod

variable {C} {q} (X : Set I) (τ : Equiv.Perm I)
  (σ : {σ : I → k // C.IsTwistingCharacter X τ σ}) (c t : {i // i ∉ X} → k)

variable (q) in
/-- The generator `B_i = F_i + c_i X_i K_i⁻¹ + s_i K_i⁻¹` of `B_{c,s}`, for `i` outside `X`, as an
element of `𝒰`; here `X_i = -σ (τ i) T_{w_X}(E_(τ i))`, and `T_{w_X}(E_(τ i))` is the conjugate
of `E_(τ i)` by `T_{w_X}`. -/
noncomputable def coidealElement (i : {i // i ∉ X}) : completion C q :=
  let T := lusztigElement C q (C.longestWordOf X)
  ofUq C q (Uq.F k q _ i) -
    (c i * σ.1 (τ i)) • (T * ofUq C q (Uq.E k q _ (τ i)) * ↑T⁻¹ *
      ofUq C q (Uq.K k q _ (.single i (-1)))) +
    t i • ofUq C q (Uq.K k q _ (.single i (-1)))

variable (q) in
/-- The element `B̄_i = F_i - ρ_i T_{w_X}⁻¹(E_(τ i)) K_i + s_i K_i` of `𝒰`, for `i` outside `X`,
with `ρ_i = c_(τ i) σ i q ^ (-(α_i, Θ α_i))`. -/
noncomputable def coidealElementBar (i : {i // i ∉ X}) : completion C q :=
  let T := lusztigElement C q (C.longestWordOf X)
  ofUq C q (Uq.F k q _ i) -
    (c ⟨τ i, mt (σ.2.1.apply_mem_iff i).1 i.2⟩ * σ.1 i *
        ((q ^ (-(RootDatum.rootLattice C).pairing i (C.satakeTheta X τ (.single i 1))) : kˣ) : k)) •
      (↑T⁻¹ * ofUq C q (Uq.E k q _ (τ i)) * T * ofUq C q (Uq.K k q _ (.single i 1))) +
    t i • ofUq C q (Uq.K k q _ (.single i 1))

/-- An element `𝔛` of the completion `𝒰` is the **quasi-K-matrix** of the coideal subalgebra
`B_{c,s}` of a quantum symmetric pair:

* `𝔛 = ∑ 𝔛_μ` with `𝔛_μ` in `U⁺` of degree `μ` and `𝔛_0 = 1`: on a vector of an object of `O_int`
  only finitely many `𝔛_μ` do not vanish, and `𝔛` is their sum;
* `x̄ᴮ 𝔛 = 𝔛 x̄` for every `x` in `B_{c,s}`, where `x̄` is the bar involution of `U` and `x̄ᴮ` that of
  `B_{c,s}`; by `FurtherTheorems.QuasiKMatrix.isQuasiKMatrix_iff_forall_bar` it is enough to ask this
  of generators: `𝔛` commutes with `E_j` and `F_j` for `j` in `X` and with `K_β` for `Θ β = β`, and
  `B_i 𝔛 = 𝔛 B̄_i` for `i` outside `X`.

See more: balagovic-kolb-universal-k-matrix p.28
See more: balagovic-kolb-universal-k-matrix p.29
See more: balagovic-kolb-universal-k-matrix p.46
Convention: the law `x̄ᴮ 𝔛 = 𝔛 x̄` is stated on the generators of `B_{c,s}`; `B̄_i`, the image of `B_i` under the bar involution of `U`, is written out as on p.46, so that neither a bar involution of the field nor one of `B_{c,s}` is needed and the parameters need not satisfy the conditions for one. In full: the law `x̄ᴮ 𝔛 = 𝔛 x̄`, which passes to sums and products, is stated on the generators of `B_{c,s}`; `B̄_i` is the image of `B_i` under the bar involution of `U`, written out by the formula of p.46, so that no bar involution of the field or of `B_{c,s}` is needed and the parameters need not satisfy the conditions for one. -/
structure IsQuasiKMatrix (𝔛 : completion C q) : Prop where
  /-- `𝔛` is a sum of elements of `U⁺`, one of each degree, with `1` in degree `0`. -/
  exists_components : ∃ x : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C),
    x 0 = 1 ∧ (∀ μ, x μ ∈ Uq.posPart k q _ ∧ x μ ∈ Uq.gradedPart k q _ μ) ∧
      ∀ (M : OIntRep C q) (v : M.V), {μ | M.ρ (x μ) v ≠ 0}.Finite ∧
        𝔛.1 M v = ∑ᶠ μ, M.ρ (x μ) v
  /-- `E_j 𝔛 = 𝔛 E_j` for `j` in `X`. -/
  E_mul : ∀ j ∈ X, ofUq C q (Uq.E k q _ j) * 𝔛 = 𝔛 * ofUq C q (Uq.E k q _ j)
  /-- `F_j 𝔛 = 𝔛 F_j` for `j` in `X`. -/
  F_mul : ∀ j ∈ X, ofUq C q (Uq.F k q _ j) * 𝔛 = 𝔛 * ofUq C q (Uq.F k q _ j)
  /-- `K_β 𝔛 = 𝔛 K_β` for `Θ β = β`. -/
  K_mul : ∀ β, C.satakeTheta X τ β = β →
    ofUq C q (Uq.K k q _ β) * 𝔛 = 𝔛 * ofUq C q (Uq.K k q _ β)
  /-- `B_i 𝔛 = 𝔛 B̄_i` for `i` outside `X`. -/
  coidealElement_mul : ∀ i,
    coidealElement q X τ σ c t i * 𝔛 = 𝔛 * coidealElementBar q X τ σ c t i

end Generic

section Root

variable {C} {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  (X : Set I) (τ : Equiv.Perm I) (σ : {σ : I → k // C.IsTwistingCharacter X τ σ})
  (c : {i // i ∉ X} → k)

open Classical in
/-- An element `ξ` of the completion `𝒰` at `q = s ^ D`, with `D` the determinant of the Cartan
matrix, is a factor `ξ` of the universal K-matrix of `B_{c,s}`: it multiplies the vectors of weight
`λ` by

`ξ(λ) = γ(λ) q ^ (-(λ⁺, λ⁺) + ∑ (α̃_j, α̃_j) λ(ϖ_j^∨))`, with `2 λ⁺ = λ + Θ λ`, `2 α̃_j = α_j - Θ α_j`,

for a homomorphism `γ` from the weight lattice to the units of the field with `γ(α_i) = 1` for `i`
in `X` and `γ(α_i) = c_i σ (τ i)` for the other `i`.

By `FurtherTheorems.QuasiKMatrix.isWeightScalar_iff_forall` these are exactly the scalars with
`ξ(λ + μ) = ξ(λ) ξ(μ) q ^ (-(λ + Θ λ, μ))` and `ξ(α_i) = γ(α_i) q ^ (-(α_i, Θ α_i))`. Over an
algebraically closed field they exist (`FurtherTheorems.QuasiKMatrix.exists_isWeightScalar`), and each
of them gives a universal K-matrix (`FurtherTheorems.QuasiKMatrix.isUniversalKMatrix_of_factors`), so
that the choice of `γ` does not matter.

See more: balagovic-kolb-universal-k-matrix p.42
See more: balagovic-kolb-universal-k-matrix p.39
Convention: the source fixes one `γ`, here any is allowed; the exponent of `q` is `e(λ) / D` for an integer `e(λ)`, given by `4 e(λ)`, in which `D λ(ϖ_j^∨)` is the `j`-th coordinate of the adjugate of the Cartan matrix at `λ`. In full: the source defines `ξ` by an extension of `γ` to the weight lattice and a formula, and so does this, for every such extension. -/
def IsWeightScalar (ξ : completion C (s ^ C.index)) : Prop :=
  ∃ (γ : Multiplicative (I → ℤ) →* kˣ) (e : (I → ℤ) → ℤ),
    (∀ i, (γ (.ofAdd (C.simpleRoot i)) : k) = if h : i ∈ X then 1 else c ⟨i, h⟩ * σ.1 (τ i)) ∧
    (∀ x, 4 * e x = -C.scaledWeightForm
          (x + C.satakeThetaWeight τ (C.longestWordOf X) x)
          (x + C.satakeThetaWeight τ (C.longestWordOf X) x) +
        ∑ j, C.latticeForm (.single j 1 - C.satakeTheta X τ (.single j 1))
          (.single j 1 - C.satakeTheta X τ (.single j 1)) * (C.cartan.adjugate.mulVec x) j) ∧
    ∀ (M : OIntRep C (s ^ C.index)) (x : I → ℤ), ∀ v ∈ M.weightPiece x,
      ξ.1 M v = (γ (.ofAdd x) * s ^ e x) • v

end Root

end FurtherTheorems.QuasiKMatrix
