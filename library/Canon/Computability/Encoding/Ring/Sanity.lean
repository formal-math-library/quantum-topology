import Canon.Computability.Encoding.Ring
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

open Computability Complex

namespace Computability.Encoding.Ring.Sanity

/-- `char ℤ = 0`, `char ℤ/n = n`, `char (ℤ/n₁ × ℤ/n₂) = lcm(n₁, n₂)`. -/
theorem ringChar_oracle (n n₁ n₂ : ℕ) :
    ringChar ℤ = 0 ∧ ringChar (ZMod n) = n ∧ ringChar (ZMod n₁ × ZMod n₂) = Nat.lcm n₁ n₂ :=
  ⟨ringChar.eq ℤ 0, ZMod.ringChar_zmod_n n, ringChar.eq _ _⟩

/-- The additive group of `ℤ/nℤ` as the group `ZModPi [n]` of the code `[n]`: `x` goes to `x`
times the single standard generator. -/
@[simps]
def zmodCodeEquiv (n : ℕ) : ZMod n ≃+ ZModPi [n] where
  toFun x := (Pi.single ⟨0, by simp⟩ x : ZModPi [n])
  invFun f := f ⟨0, by simp⟩
  left_inv x := by simp
  right_inv f := by
    funext j
    fin_cases j
    simp
  map_add' x y := by simp [Pi.single_add]

/-- The code `([n], e₁e₁ = e₁)` presents `ℤ/nℤ`; for `n = 0` it presents `ℤ`. -/
theorem ringCode_presents_zmod (n : ℕ) :
    (⟨[n], fun _ _ _ => 1⟩ : RingCode).Presents (ZMod n) := by
  refine ⟨zmodCodeEquiv n, ?_⟩
  intro i j
  funext l
  fin_cases i; fin_cases j; fin_cases l
  simp [ZModPi.ofInts]

/-- `ℤ` is presented by the code `([0], e₁e₁ = e₁)` (a factor `d_i = 0` is a free factor `ℤ`). -/
theorem ringCode_presents_int : (⟨[0], fun _ _ _ => 1⟩ : RingCode).Presents ℤ :=
  ringCode_presents_zmod 0

/-- Non-instance: `ℤ/2` is not presented by the code `([2], e₁e₁ = 0)`, although its additive
group is the one the code describes. -/
theorem not_ringCode_presents_zmod_two_zero :
    ¬ (⟨[2], fun _ _ _ => 0⟩ : RingCode).Presents (ZMod 2) := by
  rintro ⟨φ, h⟩
  have h0 := h 0 0
  have hz : ZModPi.ofInts [2] (fun _ => (0 : ℤ)) = 0 := (ZModPi.ofInts [2]).map_zero
  rw [hz, map_eq_zero_iff φ φ.injective] at h0
  have hu : φ.symm (Pi.single 0 1) = 0 := by
    generalize φ.symm (Pi.single 0 1) = u at h0 ⊢
    revert u; decide
  rw [map_eq_zero_iff φ.symm φ.symm.injective] at hu
  have := congrFun hu 0
  simp at this

/-- Degenerate: the code with `d = []` (no generators) presents exactly the zero ring. -/
theorem ringCode_nil_presents_iff (mul : Fin 0 → Fin 0 → Fin 0 → ℤ) (A : Type*) [Ring A] :
    (⟨[], mul⟩ : RingCode).Presents A ↔ Subsingleton A := by
  have : Subsingleton (ZModPi []) := ⟨fun _ _ => funext fun i => i.elim0⟩
  constructor
  · rintro ⟨φ, -⟩
    exact φ.injective.subsingleton
  · intro _
    refine ⟨⟨⟨fun _ => 0, fun _ => 0, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩, fun i => i.elim0⟩

/-- The structure constants of `ℂ` over `ℝ` in the basis `(1, i)`: `i · i = -1`. -/
theorem algebraCode_presents_complex :
    (⟨2, ![![![1, 0], ![0, 1]], ![![0, 1], ![-1, 0]]]⟩ : AlgebraCode ℝ).Presents ℂ := by
  refine ⟨basisOneI, ?_⟩
  intro i j l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [Module.Basis.structureConstants, coe_basisOneI_repr, coe_basisOneI]

/-- Non-instance: a field `k` is not presented, as a `k`-algebra, by the one-dimensional code
with `e₁ e₁ = 0` (although it has dimension one). -/
theorem not_algebraCode_presents_self_zero (k : Type*) [Field k] :
    ¬ (⟨1, fun _ _ _ => 0⟩ : AlgebraCode k).Presents k := by
  rintro ⟨b, hb⟩
  have h : b.repr (b 0 * b 0) = 0 := by
    ext
    exact hb 0 0 0
  rw [LinearEquiv.map_eq_zero_iff, mul_self_eq_zero] at h
  exact b.ne_zero 0 h

/-- Degenerate: the algebra code with `n = 0` presents exactly the zero algebra. -/
theorem algebraCode_zero_presents_iff (k : Type*) [CommSemiring k]
    (table : Fin 0 → Fin 0 → Fin 0 → k) (A : Type*) [Semiring A] [Algebra k A] :
    (⟨0, table⟩ : AlgebraCode k).Presents A ↔ Subsingleton A := by
  constructor
  · rintro ⟨b, -⟩
    exact b.repr.injective.subsingleton
  · intro _
    exact ⟨Module.Basis.empty A, fun i => i.elim0⟩

/-- The prime field `𝔽_p` is presented by the code `(p, n = 1, a₁₁₁ = 1)`. -/
theorem finiteFieldCode_presents_zmod (p : ℕ) [Fact p.Prime] :
    (⟨p, ⟨1, fun _ _ _ => 1⟩⟩ : FiniteFieldCode).Presents (ZMod p) := by
  refine ⟨Module.Basis.singleton (Fin 1) (ZMod p), ?_⟩
  intro i j l
  simp [Module.Basis.structureConstants]

/-- Non-instance: `𝔽_p` is not presented by the code `(p, n = 1, a₁₁₁ = 0)`, although it has
`p¹` elements. -/
theorem not_finiteFieldCode_presents_zmod_zero (p : ℕ) [Fact p.Prime] :
    ¬ (⟨p, ⟨1, fun _ _ _ => 0⟩⟩ : FiniteFieldCode).Presents (ZMod p) :=
  not_algebraCode_presents_self_zero (ZMod p)

/-- Degenerate: a code that presents a field has `p` prime and `n ≥ 1`; in particular a code
with `p = 0` (`ZMod 0 = ℤ`), `p` composite or `n = 0` presents no field. -/
theorem prime_and_one_le_of_presents (c : FiniteFieldCode) (F : Type*) [Field F]
    [Algebra (ZMod c.p) F] (h : c.Presents F) : c.p.Prime ∧ 1 ≤ c.toAlgebraCode.n := by
  obtain ⟨p, n, table⟩ := c
  obtain ⟨b, -⟩ := h
  dsimp only at b ⊢
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (b.repr.injective (Subsingleton.elim _ _)) one_ne_zero
    · exact hn
  refine ⟨?_, hn⟩
  have hinj : Function.Injective (algebraMap (ZMod p) F) := by
    refine (injective_iff_map_eq_zero _).mpr fun r hr => ?_
    have h0 : r • b ⟨0, hn⟩ = 0 := by rw [Algebra.smul_def, hr, zero_mul]
    simpa using congrArg (fun x => b.repr x ⟨0, hn⟩) h0
  have := charP_of_injective_algebraMap hinj p
  refine (CharP.char_is_prime_or_zero F p).resolve_right ?_
  rintro rfl
  have : CharZero F := CharP.charP_to_charZero F
  obtain ⟨j, hj⟩ : ∃ j, b.repr 1 j ≠ 0 := by
    by_contra! hc
    exact one_ne_zero (b.repr.injective (Finsupp.ext fun j => by simpa using hc j))
  set x : ℤ := b.repr 1 j with hx
  have hN : ((x.natAbs + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h1 : (1 : F) = (x.natAbs + 1) • ((x.natAbs + 1 : ℕ) : F)⁻¹ := by
    rw [nsmul_eq_mul, mul_inv_cancel₀ hN]
  set y : ℤ := b.repr ((x.natAbs + 1 : ℕ) : F)⁻¹ j with hy
  have h2 : x = (x.natAbs + 1 : ℕ) * y := by
    rw [hx, hy]; conv_lhs => rw [h1]
    rw [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]; rfl
  have h3 := Int.natAbs_dvd_natAbs.mpr (Dvd.intro _ h2.symm)
  rw [Int.natAbs_natCast] at h3
  exact hj (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt h3 (Nat.lt_succ_self _)))

/-- Agreement: Mathlib's normal basis of a finite Galois extension is normal. -/
theorem normalBasis_isNormal (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] : (IsGalois.normalBasis K L).IsNormal :=
  fun σ => IsGalois.normalBasis_apply σ

/-- Degenerate: for the trivial extension `K / K` every basis indexed by `K ≃ₐ[K] K` (the
trivial group) is normal. -/
theorem isNormal_self (K : Type*) [Field K] (b : Module.Basis (K ≃ₐ[K] K) K K) : b.IsNormal :=
  fun σ => by rw [Subsingleton.elim σ 1]; rfl

/-- The automorphisms of `ℂ` over `ℝ`, listed as `(id, conj)`. -/
noncomputable def autComplexEquiv : Fin 2 ≃ (ℂ ≃ₐ[ℝ] ℂ) :=
  Equiv.ofBijective ![1, conjAe] <| by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · have := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ => σ I) hab
        norm_num [Complex.ext_iff] at this
      · have := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ => σ I) hab
        norm_num [Complex.ext_iff] at this
      · rfl
    · intro σ
      rcases real_algHom_eq_id_or_conj σ.toAlgHom with h | h
      · refine ⟨0, AlgEquiv.ext fun z => ?_⟩
        simpa using (congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h).symm
      · refine ⟨1, AlgEquiv.ext fun z => ?_⟩
        simpa using (congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h).symm

/-- Non-instance: the basis `(1, i)` of `ℂ` over `ℝ`, indexed by `(id, conj)`, is not normal:
`conj 1 = 1 ≠ i`. -/
theorem not_isNormal_basisOneI : ¬ (basisOneI.reindex autComplexEquiv).IsNormal := by
  intro h
  have h1 := h conjAe
  have e1 : autComplexEquiv.symm conjAe = 1 :=
    autComplexEquiv.symm_apply_eq.mpr rfl
  have e0 : autComplexEquiv.symm 1 = 0 :=
    autComplexEquiv.symm_apply_eq.mpr rfl
  simp only [Module.Basis.reindex_apply, e1, e0, coe_basisOneI] at h1
  simp [Complex.ext_iff] at h1

namespace PrepWitness

open Polynomial

/-- The polynomial `X² + X + 1` over `𝔽₂`. -/
noncomputable def f4Poly : (ZMod 2)[X] := X ^ 2 + X + 1

/-- `X² + X + 1` is monic. -/
theorem f4Poly_monic : f4Poly.Monic := by
  unfold f4Poly; monicity!

/-- `X² + X + 1` has degree `2`. -/
theorem f4Poly_natDegree : f4Poly.natDegree = 2 := by
  unfold f4Poly; compute_degree!

/-- `X² + X + 1` is irreducible over `𝔽₂`: it has no root in `𝔽₂`. -/
theorem f4Poly_irreducible : Irreducible f4Poly := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [f4Poly_natDegree]) ?_
  intro x
  rw [IsRoot.def]
  simp only [f4Poly, eval_add, eval_pow, eval_X, eval_one]
  revert x
  decide

/-- Irreducibility of `X² + X + 1`, so that `AdjoinRoot f4Poly` is a field. -/
instance fact_f4Poly_irreducible : Fact (Irreducible f4Poly) := ⟨f4Poly_irreducible⟩

/-- `𝔽₄ = 𝔽₂[α]/(α² + α + 1)`. -/
abbrev F4 : Type := AdjoinRoot f4Poly

/-- The basis `(1, α)` of `𝔽₄` over `𝔽₂`. -/
noncomputable def f4Basis : Module.Basis (Fin 2) (ZMod 2) F4 :=
  (AdjoinRoot.powerBasis' f4Poly_monic).basis.reindex (finCongr f4Poly_natDegree)

/-- The `i`-th basis vector of `f4Basis` is `α ^ i`. -/
theorem f4Basis_apply (i : Fin 2) : f4Basis i = AdjoinRoot.root f4Poly ^ (i : ℕ) := by
  simp [f4Basis]
  rfl

/-- `𝔽₄` has characteristic `2`. -/
theorem f4_two_eq_zero : (2 : F4) = 0 := by
  calc (2 : F4) = algebraMap (ZMod 2) F4 2 := (map_ofNat _ 2).symm
    _ = algebraMap (ZMod 2) F4 0 := congrArg _ (by decide)
    _ = 0 := map_zero _

/-- `α² = α + 1` in `𝔽₄`. -/
theorem f4_root_sq : AdjoinRoot.root f4Poly ^ 2 = AdjoinRoot.root f4Poly + 1 := by
  generalize hr : AdjoinRoot.root f4Poly = r
  have h : aeval r (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := by
    rw [← hr]
    exact (AdjoinRoot.aeval_eq f4Poly).trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, aeval_X, map_one] at h
  linear_combination h - (r + 1) * f4_two_eq_zero

/-- `α · α = α + 1` in `𝔽₄`. -/
theorem f4_root_mul_self : AdjoinRoot.root f4Poly * AdjoinRoot.root f4Poly =
    AdjoinRoot.root f4Poly + 1 := by
  rw [← sq, f4_root_sq]

/-- `α ≠ 0` in `𝔽₄` (else `0 = 0 + 1`). -/
theorem f4_root_ne_zero : AdjoinRoot.root f4Poly ≠ 0 := by
  intro h
  have := f4_root_sq
  rw [h] at this
  simp at this

/-- The unit `α` of `𝔽₄`. -/
noncomputable def f4RootUnit : F4ˣ := Units.mk0 (AdjoinRoot.root f4Poly) f4_root_ne_zero

/-- The normal basis `(α, α²) = (α, α + 1)` of `𝔽₄` over `𝔽₂`: the basis `(1, α)` times `α`. -/
noncomputable def f4NormalBasis : Module.Basis (Fin 2) (ZMod 2) F4 :=
  f4Basis.map (f4RootUnit.mulLeftLinearEquiv (ZMod 2) F4)

/-- The `i`-th vector of `f4NormalBasis` is `α · α ^ i`. -/
theorem f4NormalBasis_apply (i : Fin 2) :
    f4NormalBasis i = AdjoinRoot.root f4Poly * AdjoinRoot.root f4Poly ^ (i : ℕ) := by
  simp [f4NormalBasis, f4Basis_apply, f4RootUnit]

end PrepWitness

namespace PrepWitness

open Polynomial

/-- The additive group of `ℤ[i]` as `ZModPi [0, 0] = ℤ²`, by real and imaginary part. -/
def gaussianIntEquiv : GaussianInt ≃+ ZModPi [0, 0] where
  toFun z := ZModPi.ofInts [0, 0] ![z.re, z.im]
  invFun f := ⟨f 0, f 1⟩
  left_inv z := by
    simp only [ZModPi.ofInts, AddMonoidHom.mk'_apply]
    rfl
  right_inv f := by
    funext j
    fin_cases j <;> rfl
  map_add' x y := by
    rw [← map_add]
    congr 1
    funext j
    fin_cases j <;> simp

end PrepWitness

open PrepWitness

/-- Witness: the ring code of the Gaussian integers `ℤ[i]` on the additive basis `(1, i)`:
`d = (0, 0)` and `1 · 1 = 1`, `1 · i = i · 1 = i`, `i · i = -1`.
Catalogue: nt-con-encoding-of-a-ring. -/
def gaussianIntCode_prepWitness : RingCode :=
  ⟨[0, 0], ![![![1, 0], ![0, 1]], ![![0, 1], ![-1, 0]]]⟩

/-- `gaussianIntCode_prepWitness` presents `ℤ[i]`. Catalogue: nt-con-encoding-of-a-ring. -/
theorem gaussianIntCode_prepWitness_presents :
    gaussianIntCode_prepWitness.Presents GaussianInt := by
  refine ⟨gaussianIntEquiv, ?_⟩
  intro i j
  funext l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [gaussianIntCode_prepWitness, gaussianIntEquiv, ZModPi.ofInts] <;> rfl

/-- Witness: the algebra code of `ℂ` over `ℝ` on the basis `(1, i)`: `i · i = -1`.
Catalogue: nt-con-encoding-of-a-ring. -/
def complexCode_prepWitness : AlgebraCode ℝ :=
  ⟨2, ![![![1, 0], ![0, 1]], ![![0, 1], ![-1, 0]]]⟩

/-- `complexCode_prepWitness` presents `ℂ` as an `ℝ`-algebra.
Catalogue: nt-con-encoding-of-a-ring. -/
theorem complexCode_prepWitness_presents : complexCode_prepWitness.Presents ℂ :=
  algebraCode_presents_complex

/-- Witness: the finite field code of `𝔽₄` on the basis `(1, α)`, `α² = α + 1`: `p = 2`,
`n = 2`. Catalogue: nt-con-encoding-of-a-finite-field. -/
@[reducible] def f4Code_prepWitness : FiniteFieldCode :=
  ⟨2, ⟨2, ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 1]]]⟩⟩

/-- `f4Code_prepWitness` presents `𝔽₄`. Catalogue: nt-con-encoding-of-a-finite-field. -/
theorem f4Code_prepWitness_presents : f4Code_prepWitness.Presents F4 := by
  have key : ∀ i j, f4Basis i * f4Basis j =
      ∑ l, f4Code_prepWitness.toAlgebraCode.table i j l • f4Basis l := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f4Basis_apply, Fin.sum_univ_two, f4_root_mul_self, add_comm]
  refine ⟨f4Basis, fun i j l => ?_⟩
  rw [Module.Basis.structureConstants, key, Module.Basis.repr_sum_self]

/-- The finite field code of `𝔽₄` on the normal basis `(α, α²) = (α, α + 1)`:
`α · α = α + 1`, `α (α + 1) = 1 = α + (α + 1)`, `(α + 1)² = α`. -/
@[reducible] def f4NormalCode : FiniteFieldCode :=
  ⟨2, ⟨2, ![![![0, 1], ![1, 1]], ![![1, 1], ![1, 0]]]⟩⟩

open PrepWitness in
/-- `𝔽₄` is presented by its code on the normal basis `(α, α + 1)`, a basis that does not
contain `1` (`e₁ e₁ = e₂ ≠ e₁` and `e₂ e₂ = e₁ ≠ e₂`). Catches a `Presents` that asks the basis
`e_1, …, e_n` to contain the unit element, which the source does not impose.
Catalogue: nt-con-encoding-of-a-finite-field. -/
theorem finiteFieldCode_presents_f4_normalBasis : f4NormalCode.Presents F4 := by
  have key : ∀ i j, f4NormalBasis i * f4NormalBasis j =
      ∑ l, f4NormalCode.toAlgebraCode.table i j l • f4NormalBasis l := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f4NormalBasis_apply, Fin.sum_univ_two] <;>
      first
      | linear_combination AdjoinRoot.root f4Poly * f4_root_sq
      | linear_combination (AdjoinRoot.root f4Poly ^ 2 + AdjoinRoot.root f4Poly + 2) *
          f4_root_sq + (AdjoinRoot.root f4Poly + 1) * f4_two_eq_zero
  refine ⟨f4NormalBasis, fun i j l => ?_⟩
  rw [Module.Basis.structureConstants, key, Module.Basis.repr_sum_self]

/-- Agreement (`ringChar`): the characteristic of a commutative ring `A` is the nonnegative
integer generating the kernel of the ring homomorphism `ℤ → A`.
Catalogue: nt-def-characteristic-of-a-ring. -/
theorem ringChar_agreement (A : Type*) [CommRing A] :
    RingHom.ker (Int.castRingHom A) = Ideal.span {((ringChar A : ℕ) : ℤ)} := by
  ext n
  simp only [RingHom.mem_ker, Int.coe_castRingHom, Ideal.mem_span_singleton]
  exact CharP.intCast_eq_zero_iff A (ringChar A) n

/-- Agreement (`Submodule.colon`): the ideal quotient `I : J` is `{x ∈ A : xJ ⊆ I}`.
Catalogue: nt-def-colon-ideal. -/
theorem colon_agreement (A : Type*) [CommRing A] (I J : Ideal A) :
    (I.colon (J : Set A) : Set A) = {x | ∀ y ∈ J, x * y ∈ I} := by
  ext x
  exact Submodule.mem_colon

/-- Agreement (`IsLocalRing`): a commutative ring is local iff it has exactly one maximal
ideal. Catalogue: nt-def-local-ring. -/
theorem isLocalRing_agreement (A : Type*) [CommRing A] :
    IsLocalRing A ↔ ∃! m : Ideal A, m.IsMaximal :=
  ⟨fun _ => IsLocalRing.maximal_ideal_unique A, IsLocalRing.of_unique_max_ideal⟩

/-- Agreement (`IntermediateField.adjoin`): `α` is a primitive element of `E / F`, i.e.
`F(α) = E` with `F(α)` the smallest subfield containing `F` and `α`, iff every intermediate
field containing `α` is all of `E`. Catalogue: nt-def-primitive-element. -/
theorem primitiveElement_adjoin_agreement (F E : Type*) [Field F] [Field E] [Algebra F E]
    (α : E) : IntermediateField.adjoin F {α} = ⊤ ↔
      ∀ K : IntermediateField F E, α ∈ K → K = ⊤ := by
  constructor
  · intro h K hK
    rw [eq_top_iff, ← h]
    exact IntermediateField.adjoin_simple_le_iff.mpr hK
  · intro h
    exact h _ (IntermediateField.mem_adjoin_simple_self F α)

/-- Agreement (`IsPrincipalIdealRing`): every ideal is generated by one element.
Catalogue: nt-def-principal-ideal-ring. -/
theorem isPrincipalIdealRing_agreement (A : Type*) [CommRing A] :
    IsPrincipalIdealRing A ↔ ∀ I : Ideal A, ∃ a : A, I = Ideal.span {a} :=
  ⟨fun _ I => Submodule.IsPrincipal.principal I, fun h => ⟨fun I => ⟨h I⟩⟩⟩

universe u in
/-- Agreement (`Algebra.Etale`, `Module.Finite`): a finite étale algebra over a field `K` is
the same as a `K`-algebra isomorphic to a finite product of fields, each finite and separable
over `K`.
Catalogue: nt-def-tale-algebra. -/
theorem etale_agreement (K : Type*) [Field K] (A : Type u) [CommRing A] [Algebra K A] :
    (Algebra.Etale K A ∧ Module.Finite K A) ↔
      ∃ (I : Type u) (_ : Finite I) (Ai : I → Type u) (_ : ∀ i, Field (Ai i))
        (_ : ∀ i, Algebra K (Ai i)) (_ : A ≃ₐ[K] Π i, Ai i),
        ∀ i, Module.Finite K (Ai i) ∧ Algebra.IsSeparable K (Ai i) := by
  refine ⟨fun h => (Algebra.Etale.iff_exists_algEquiv_prod K A).mp h.1, fun h => ?_⟩
  have := (Algebra.Etale.iff_exists_algEquiv_prod K A).mpr h
  exact ⟨this, Algebra.FormallyUnramified.finite_of_free K A⟩

end Computability.Encoding.Ring.Sanity
