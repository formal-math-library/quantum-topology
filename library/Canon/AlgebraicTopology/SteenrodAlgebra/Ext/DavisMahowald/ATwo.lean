import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Canon.RingTheory.HopfAlgebra.Comodule.Cotensor
import Canon.AlgebraicTopology.SteenrodAlgebra.Subalgebra.Profile

noncomputable section

open MvPolynomial TensorProduct

namespace SteenrodAlgebra.DavisMahowald

/-- `R_* = 𝔽₂[x₄, x₆, x₇]`: the variables `0, 1, 2` are `x₄, x₆, x₇`, each of cohomological
degree 1.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.1.
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
abbrev RStar : Type := MvPolynomial (Fin 3) (ZMod 2)

/-- The internal degrees `|x₄| = 4`, `|x₆| = 6`, `|x₇| = 7`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.1.
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
def internalDegree : Fin 3 → ℕ := ![4, 6, 7]

/-- `R^σ = 𝔽₂{x₄ⁱx₆ʲx₇ᵏ | i + j + k = σ}`, the homogeneous polynomials of cohomological degree `σ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.1.
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
abbrev piece (σ : ℕ) : Submodule (ZMod 2) RStar := homogeneousSubmodule (Fin 3) (ZMod 2) σ

/-- The part of `R^σ` in internal degree `t`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.1.
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
def bidegreePiece (σ t : ℕ) : Submodule (ZMod 2) RStar :=
  piece σ ⊓ weightedHomogeneousSubmodule (ZMod 2) internalDegree t

/-- The exterior generators `ξ₁⁴, ξ̄₂², ξ̄₃` of `(A(2)//A(1))_* ⊂ A(2)_*`, indexed like
`x₄, x₆, x₇`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.1.
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
def aTwoKoszulGenerator : Fin 3 → DualTwo.FiniteDual 2 :=
  ![Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xi 1 ^ 4),
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xiBar 2 ^ 2),
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xiBar 3)]

/-- The `A(2)_*`-coaction `ν : R_* → A(2)_* ⊗ R_*`, the algebra map with `ν(x₄) = 1 ⊗ x₄`,
`ν(x₆) = 1 ⊗ x₆ + ξ₁² ⊗ x₄`, `ν(x₇) = 1 ⊗ x₇ + ξ₁ ⊗ x₆ + ξ̄₂ ⊗ x₄`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.1.
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
def coactTwo : RStar →ₐ[ZMod 2] DualTwo.FiniteDual 2 ⊗[ZMod 2] RStar :=
  aeval ![(1 : DualTwo.FiniteDual 2) ⊗ₜ[ZMod 2] (X 0 : RStar),
    1 ⊗ₜ (X 1 : RStar) + Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xi 1 ^ 2) ⊗ₜ X 0,
    1 ⊗ₜ (X 2 : RStar) + Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xi 1) ⊗ₜ X 1 +
      Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xiBar 2) ⊗ₜ X 0]

/-- `E(ξ₁⁴, ξ̄₂², ξ̄₃) ⊗ R_*`, the exterior algebra over `R_*` on `e₀, e₁, e₂`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.1.
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
abbrev ATwoKoszulAlgebra : Type := ExteriorAlgebra RStar (Fin 3 → RStar)

/-- The form `eᵢ ↦ (x₄, x₆, x₇)ᵢ` that `δ` contracts with.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.1.
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
def koszulForm : Module.Dual RStar (Fin 3 → RStar) :=
  ∑ i : Fin 3, (X i : RStar) • (LinearMap.proj i : (Fin 3 → RStar) →ₗ[RStar] RStar)

/-- The differential `δ` on `E(ξ₁⁴, ξ̄₂², ξ̄₃) ⊗ R_*`: `δ(ξ₁⁴) = x₄`, `δ(ξ̄₂²) = x₆`, `δ(ξ̄₃) = x₇`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.1.
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
def aTwoKoszulDifferential : ATwoKoszulAlgebra →ₗ[RStar] ATwoKoszulAlgebra :=
  CliffordAlgebra.contractLeft koszulForm

section Inclusion

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The `R_*`-algebra map `E(ξ₁⁴, ξ̄₂², ξ̄₃) ⊗ R_* → A(2)_* ⊗ R_*`,
`eᵢ ↦ aTwoKoszulGenerator i ⊗ 1`, through which `E` is the subalgebra `(A(2)//A(1))_*` of
`A(2)_*` (the generators square to zero).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.1.
Catalogue: ht-def-the-a-2-comodule-algebra-r-f2-x4-x6-x7-with-differential. -/
def aTwoKoszulInclusion : ATwoKoszulAlgebra →ₐ[RStar] DualTwo.FiniteDual 2 ⊗[ZMod 2] RStar :=
  ExteriorAlgebra.lift RStar
    ⟨{ toFun := fun v => ∑ i, aTwoKoszulGenerator i ⊗ₜ[ZMod 2] v i
       map_add' := fun v w => by
         simp only [Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
       map_smul' := fun r v => by
         rw [RingHom.id_apply, Algebra.smul_def (A := DualTwo.FiniteDual 2 ⊗[ZMod 2] RStar),
           Algebra.TensorProduct.right_algebraMap_apply,
           Finset.mul_sum (R := DualTwo.FiniteDual 2 ⊗[ZMod 2] RStar)]
         refine Finset.sum_congr rfl fun i _ => ?_
         rw [Pi.smul_apply, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] },
     fun v => by
      show (∑ i, aTwoKoszulGenerator i ⊗ₜ[ZMod 2] v i) * (∑ i, aTwoKoszulGenerator i ⊗ₜ v i) = 0
      have h₀ : Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xi 1 ^ 4) *
          Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xi 1 ^ 4) = 0 := by
        rw [← map_mul, ← pow_add, Ideal.Quotient.eq_zero_iff_mem]
        refine Ideal.subset_span ⟨1, ?_⟩
        have hz : DualTwo.xiBar 0 = 1 := by rw [DualTwo.xiBar]
        show DualTwo.xiBar 1 ^ 8 = DualTwo.xi 1 ^ 8
        rw [DualTwo.xiBar]
        simp only [Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, zero_add,
          Fin.val_eq_zero, tsub_zero, pow_zero, pow_one, hz, mul_one, Finset.sum_const,
          Finset.card_singleton, one_smul]
        exact Even.neg_pow (by decide) _
      have h₁ : Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xiBar 2 ^ 2) *
          Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xiBar 2 ^ 2) = 0 := by
        rw [← map_mul, ← pow_add, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨2, by
          simp only [PNat.val_ofNat, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow]⟩
      have h₂ : Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xiBar 3) *
          Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xiBar 3) = 0 := by
        rw [← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨3, by
          simp only [PNat.val_ofNat, Nat.reduceAdd, Nat.reduceSub, pow_one]⟩
      have hsq (i : Fin 3) : aTwoKoszulGenerator i * aTwoKoszulGenerator i = 0 := by
        fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
      rw [Finset.sum_mul_sum (R := DualTwo.FiniteDual 2 ⊗[ZMod 2] RStar), ← Finset.sum_product']
      refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp h => hp ?_)
        (fun p _ => Finset.mem_univ _) (fun p _ => Prod.swap_swap p)
      · rw [Prod.fst_swap, Prod.snd_swap, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm (aTwoKoszulGenerator p.2),
          mul_comm (v p.2), ← two_smul (ZMod 2)]
        exact zero_smul _ _
      · obtain ⟨i, j⟩ := p
        obtain rfl : j = i := congrArg Prod.fst h
        rw [Algebra.TensorProduct.tmul_mul_tmul, hsq, TensorProduct.zero_tmul]⟩

end Inclusion

/-- The quotient Hopf algebra map `π : A(2)_* → A(1)_*`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (3.1).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
def aTwoToAOne : DualTwo.FiniteDual 2 →ₐ[ZMod 2] DualTwo.FiniteDual 1 :=
  Ideal.Quotient.factorₐ (ZMod 2) (Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    dsimp only
    obtain ⟨c, hc⟩ := pow_dvd_pow (DualTwo.xiBar i)
      (Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 + 2 - (i : ℕ) ≤ 2 + 2 - i))
    rw [hc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)))

/-- The `A(1)_*`-coaction `(π ⊗ 1) ∘ ν : R_* → A(1)_* ⊗ R_*`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (3.1).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
def coactOne : RStar →ₐ[ZMod 2] DualTwo.FiniteDual 1 ⊗[ZMod 2] RStar :=
  (Algebra.TensorProduct.map aTwoToAOne (AlgHom.id (ZMod 2) RStar)).comp coactTwo

/-- The ideal `(x₇⁴)` of `R_*`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.1, unnumbered, by definition
(p. 124).
Catalogue: ht-def-the-a-1-comodule-algebra-r-bar-r-x7-4. -/
def barIdeal : Ideal RStar := Ideal.span {X 2 ^ 4}

/-- `R̄_* = R_* ⊗_{𝔽₂[x₇⁴]} 𝔽₂ = 𝔽₂[x₄, x₆, x₇]/(x₇⁴)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.1, unnumbered, by definition
(p. 124).
Catalogue: ht-def-the-a-1-comodule-algebra-r-bar-r-x7-4. -/
abbrev RBar : Type := RStar ⧸ barIdeal

/-- `R̄^σ`, the image of `R^σ`; its `A(1)_*`-coaction is the one induced by `(π ⊗ 1) ∘ ν`:
`𝔽₂{x₄ⁱx₆ʲx₇ᵏ | i + j + k = σ, k ≤ 3}`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.1, unnumbered, by definition
(p. 124).
Catalogue: ht-def-the-a-1-comodule-algebra-r-bar-r-x7-4. -/
def barPiece (σ : ℕ) : Submodule (ZMod 2) RBar :=
  (piece σ).map (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap

/-- The projection of `R_*` onto monomials `x₄ⁱx₆ʲx₇ᵏ` with `k ≤ 3`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.2.
Catalogue: ht-def-the-section-s-r-bar-r-to-r-r-bar. -/
def truncate : RStar →ₗ[ZMod 2] RStar :=
  (basisMonomials (Fin 3) (ZMod 2)).constr (ZMod 2) fun m => if m 2 < 4 then monomial m 1 else 0

/-- The section `S : R̄_* → R_*`, `S(x₄ⁱx₆ʲx₇ᵏ) = x₄ⁱx₆ʲx₇ᵏ` for `0 ≤ k ≤ 3`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.2.
Catalogue: ht-def-the-section-s-r-bar-r-to-r-r-bar. -/
def sectionMap : RBar →ₗ[ZMod 2] RStar :=
  ((barIdeal.restrictScalars (ZMod 2)).liftQ truncate fun p hp => by
    rw [Submodule.restrictScalars_mem] at hp
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    clear hp
    rw [LinearMap.mem_ker]
    induction r using MvPolynomial.induction_on' with
    | monomial m c =>
      have h : monomial m c * X 2 ^ 4 =
          c • basisMonomials (Fin 3) (ZMod 2) (m + Finsupp.single 2 4) := by
        simp only [coe_basisMonomials, X_pow_eq_monomial, monomial_mul, mul_one, smul_monomial,
          smul_eq_mul]
      rw [h, map_smul, truncate, Module.Basis.constr_basis, if_neg (by
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega), smul_zero]
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv (ZMod 2) barIdeal).symm.toLinearMap

/-- The `A(1)_*`-coaction `R̄_* → A(1)_* ⊗ R̄_*`, `(1 ⊗ q) ∘ (π ⊗ 1) ∘ ν ∘ S`: the map induced by
`(π ⊗ 1) ∘ ν` on `R̄_* = R_*/(x₇⁴)`, defined through the section `S` (as `x₇⁴` is primitive modulo
`x₇⁴`, this is the descended coaction).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.1, unnumbered, by definition
(p. 124).
Catalogue: ht-def-the-a-1-comodule-algebra-r-bar-r-x7-4. -/
def coactBar : RBar →ₗ[ZMod 2] DualTwo.FiniteDual 1 ⊗[ZMod 2] RBar :=
  (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap.lTensor _ ∘ₗ coactOne.toLinearMap ∘ₗ
    sectionMap

/-- The projection `R_* → R^σ` onto the homogeneous component of degree `σ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Example 3.3, unnumbered (caption).
Catalogue: ht-def-spanier-whitehead-f2-linear-dual-module. -/
def pieceProj (σ : ℕ) : RStar →ₗ[ZMod 2] piece σ :=
  (homogeneousComponent σ).codRestrict (piece σ) (homogeneousComponent_isHomogeneous σ)

/-- `N^σ = Hom(R^σ, 𝔽₂)`, the `𝔽₂`-linear dual of `R^σ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Example 3.3, unnumbered (caption).
Catalogue: ht-def-spanier-whitehead-f2-linear-dual-module. -/
abbrev DualPiece (σ : ℕ) : Type := Module.Dual (ZMod 2) (piece σ)

/-- The action of `θ ∈ Hom(A(1)_*, 𝔽₂)` on `N^σ` dual to the coaction:
`(θf)(x) = Σ θ(aᵢ) f(xᵢ)` for `(π ⊗ 1)ν(x) = Σ aᵢ ⊗ xᵢ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Example 3.3, unnumbered (caption).
Catalogue: ht-def-spanier-whitehead-f2-linear-dual-module. -/
def dualSMul (σ : ℕ) (θ : Module.Dual (ZMod 2) (DualTwo.FiniteDual 1)) (f : DualPiece σ) :
    DualPiece σ :=
  (TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap ∘ₗ TensorProduct.map θ (f ∘ₗ pieceProj σ) ∘ₗ
    coactOne.toLinearMap ∘ₗ (piece σ).subtype

variable [Coalgebra (ZMod 2) (DualTwo.FiniteDual 1)]

/-- An `A(1)_*`-comodule structure on `V ⊆ M`, with an injective resolution, for the coalgebra
structure of `A(1)_*` induced from `A_*`, whose coaction on `j x ∈ V` is `(1 ⊗ j)(c x)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (3.1).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
structure AOneComodule {M N : Type} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N]
    [Module (ZMod 2) N] (V : Submodule (ZMod 2) M) (j : N →ₗ[ZMod 2] M)
    (c : N →ₗ[ZMod 2] DualTwo.FiniteDual 1 ⊗[ZMod 2] N) where
  /-- The coproduct of `A(1)_*` is induced by that of `A_*`. -/
  comul_mk : ∀ x, Coalgebra.comul (R := ZMod 2) (Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) x) =
    TensorProduct.map (Ideal.Quotient.mkₐ (ZMod 2) _).toLinearMap
      (Ideal.Quotient.mkₐ (ZMod 2) _).toLinearMap (DualTwo.comul x)
  /-- The counit of `A(1)_*` is induced by that of `A_*`. -/
  counit_mk : ∀ x, Coalgebra.counit (R := ZMod 2)
    (Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) x) = DualTwo.counit x
  /-- The comodule structure on `V`. -/
  comod : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) V
  /-- The coaction is induced by `c` along `j`. -/
  coact_eq : ∀ x (hx : j x ∈ V), V.subtype.lTensor _ (comod.coact ⟨j x, hx⟩) = j.lTensor _ (c x)
  /-- An injective resolution of `V`. -/
  resolution : comod.InjectiveResolution

/-- The unit `1 ∈ A(1)_*`, group-like, along which `𝔽₂` is a trivial comodule.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (3.1).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
def AOneComodule.unit {M N : Type} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N]
    [Module (ZMod 2) N] {V : Submodule (ZMod 2) M} {j : N →ₗ[ZMod 2] M}
    {c : N →ₗ[ZMod 2] DualTwo.FiniteDual 1 ⊗[ZMod 2] N} (D : AOneComodule V j c) :
    GroupLike (ZMod 2) (DualTwo.FiniteDual 1) :=
  ⟨1, ⟨by simpa only [map_one] using D.counit_mk 1, by
    simpa only [map_one, Algebra.TensorProduct.one_def, map_tmul, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk] using D.comul_mk 1⟩⟩

/-- The `E₁`-term `E₁^{σ,s} = Ext^{s-σ}_{A(1)_*}(𝔽₂, R^σ)` (zero for `s < σ`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (3.1).
Catalogue: ht-con-davis-mahowald-spectral-sequence-3. -/
def e1 (D : ∀ σ, AOneComodule (piece σ) LinearMap.id coactOne.toLinearMap) (σ s : ℕ) :
    ModuleCat (ZMod 2) :=
  if σ ≤ s then (LeftComodule.trivial (ZMod 2) (D σ).unit).Ext (D σ).resolution (s - σ)
  else ModuleCat.of (ZMod 2) PUnit.{1}

/-- `Ē₁^{σ,s} = Ext^{s-σ}_{A(1)_*}(𝔽₂, R̄^σ)` (zero for `s < σ`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.1, unnumbered (p. 125).
Catalogue: ht-def-the-trigraded-algebra-e1bar-and-the-extension-f2-x7-4-e1-e1b. -/
def e1Bar (D : ∀ σ, AOneComodule (barPiece σ) (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap
    coactOne.toLinearMap) (σ s : ℕ) :
    ModuleCat (ZMod 2) :=
  if σ ≤ s then (LeftComodule.trivial (ZMod 2) (D σ).unit).Ext (D σ).resolution (s - σ)
  else ModuleCat.of (ZMod 2) PUnit.{1}

end SteenrodAlgebra.DavisMahowald
