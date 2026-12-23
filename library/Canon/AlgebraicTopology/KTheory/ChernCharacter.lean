import Canon.Lemmas.ComplementaryLemmas.ExteriorPowers.Classes
import Canon.RingTheory.LambdaRing.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

universe u v

namespace CharacteristicClass

open MvPolynomial

variable {R : Type u} [CommRing R]

/-- The truncated sum of a power series over the Chern roots, `∑ᵢ f_{<K}(xᵢ)` with
`f_{<K} = ∑_{j<K} aⱼ tʲ`, a symmetric polynomial in `x₁, …, xₙ`.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose.
Catalogue: ht-con-additive-characteristic-class-f-associated-to-a-power-series. -/
noncomputable def rootSum (f : PowerSeries R) (n K : ℕ) : symmetricSubalgebra (Fin n) R :=
  ⟨∑ i, Polynomial.aeval (X i) (PowerSeries.trunc K f), fun e => by
    rw [map_sum]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [← Polynomial.aeval_algHom_apply, rename_X]⟩

/-- The truncated product of a power series over the Chern roots, `∏ᵢ f_{<K}(xᵢ)`, a
symmetric polynomial in `x₁, …, xₙ`.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose.
Catalogue: ht-con-multiplicative-characteristic-class-f-associated-to-a-power. -/
noncomputable def rootProd (f : PowerSeries R) (n K : ℕ) : symmetricSubalgebra (Fin n) R :=
  ⟨∏ i, Polynomial.aeval (X i) (PowerSeries.trunc K f), fun e => by
    rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun i => ?_
    rw [← Polynomial.aeval_algHom_apply, rename_X]⟩

/-- The power series in the Chern classes `c₁, …, cₙ` (variable `i` is `c_{i+1}`, of weight
`i + 1`) of a symmetric series in the Chern roots given by its truncations `S w`: the
coefficient of a monomial of weight `w` is read off the expression of `S w` in the elementary
symmetric polynomials. `S w` must agree with the series in degrees `≤ w`.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose.
Catalogue: ht-con-additive-characteristic-class-f-associated-to-a-power-series. -/
noncomputable def ofChernRoots {n : ℕ} (S : ℕ → symmetricSubalgebra (Fin n) R) :
    MvPowerSeries (Fin n) R :=
  fun m => coeff m ((esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm
    (S (Finsupp.weight (fun i : Fin n => (i : ℕ) + 1) m)))

/-- The additive characteristic class `f̂` of a power series `f = ∑ aᵢ tⁱ` on complex `n`-plane
bundles: the element of `H**(BU(n); R) = R⟦c₁, …, cₙ⟧` whose pullback to the flag bundle is
`∑ᵢ f(xᵢ)` for the Chern roots `xᵢ`; it equals `n a₀ + ∑_{k ≥ 1} aₖ sₖ(c₁, …, cₖ)` with `sₖ`
the Newton polynomials. For `n = 0` it is `0`. `f̂(E) ∈ H**(X; R)` is its pullback.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose.
Catalogue: ht-con-additive-characteristic-class-f-associated-to-a-power-series. -/
noncomputable def additive (f : PowerSeries R) (n : ℕ) : MvPowerSeries (Fin n) R :=
  ofChernRoots fun w => rootSum f n (w + 1)

/-- The multiplicative characteristic class `f̄` of a power series `f` on complex `n`-plane
bundles: the element of `H**(BU(n); R) = R⟦c₁, …, cₙ⟧` whose pullback to the flag bundle is
`∏ᵢ f(xᵢ)` for the Chern roots `xᵢ`. For `n = 0` it is `1`; `f = 1 + t` gives the total
Chern class `1 + c₁ + ⋯ + cₙ`.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose.
Catalogue: ht-con-multiplicative-characteristic-class-f-associated-to-a-power. -/
noncomputable def multiplicative (f : PowerSeries R) (n : ℕ) : MvPowerSeries (Fin n) R :=
  ofChernRoots fun w => rootProd f n (w + 1)

end CharacteristicClass

namespace KTheory

open Algebra PowerSeries

/-- Exterior powers on a commutative semiring `V` of bundle classes (`+` is `⊕`, `*` is `⊗`):
operations `λᵏ : V → V` with `λ⁰ ξ = 1`, `λ¹ ξ = ξ`,
`λᵏ (ξ ⊕ η) = ∑_{i+j=k} λⁱ ξ ⊗ λʲ η`, and `λᵏ L = 0` for `k ≥ 2` and a line bundle `L`. The line
bundles are the bundles with an inverse for the tensor product. The last law separates the exterior
powers from the symmetric ones, and the laws determine `λᵏ` on every sum of line bundles. The
exterior powers of complex vector bundles, formed fibre by fibre, satisfy the laws
(`ComplementaryLemmas.ExteriorPowers.ofBundles`).
See more: May, A concise course in algebraic topology, §5, unnumbered, prose.
Catalogue: ht-con-total-exterior-power-operation-on-k-x. -/
structure ExteriorPowers (V : Type u) [CommSemiring V] where
  /-- The exterior power `λᵏ ξ`. -/
  lam : ℕ → V → V
  /-- `λ⁰ ξ = 1`, the trivial line bundle. -/
  lam_zero (ξ : V) : lam 0 ξ = 1
  /-- `λ¹ ξ = ξ`. -/
  lam_one (ξ : V) : lam 1 ξ = ξ
  /-- `λᵏ (ξ ⊕ η) = ∑_{i+j=k} λⁱ ξ ⊗ λʲ η`. -/
  lam_add (k : ℕ) (ξ η : V) :
    lam k (ξ + η) = ∑ p ∈ Finset.antidiagonal k, lam p.1 ξ * lam p.2 η
  /-- `λᵏ L = 0` for a line bundle `L` and `k ≥ 2`. -/
  lam_line (L : Vˣ) (k : ℕ) (hk : 2 ≤ k) : lam k L = 0

variable {V : Type u} {K : Type v} [CommSemiring V] [CommRing K]

/-- `Λ` on bundle classes, `ξ ↦ 1 + λ¹(ξ) t + λ²(ξ) t² + ⋯`, a homomorphism from `(V, ⊕)` to
the multiplicative group `G = 1 + tK⟦t⟧` of power series with constant coefficient `1`
(`PowerSeries.Lambda K`, written additively).
See more: May, A concise course in algebraic topology, §5, unnumbered, prose.
Catalogue: ht-con-total-exterior-power-operation-on-k-x. -/
noncomputable def totalLambdaVect (E : ExteriorPowers V) (cls : V →+* K) :
    V →+ PowerSeries.Lambda K :=
  have h (ξ : V) : constantCoeff (mk fun k => cls (E.lam k ξ)) = 1 := by
    simp only [constantCoeff_mk, E.lam_zero, map_one]
  AddMonoidHom.mk' (fun ξ => Additive.ofMul ⟨((isUnit_iff_constantCoeff
    (φ := mk fun k => cls (E.lam k ξ))).2 (by rw [h]; exact isUnit_one)).unit, h ξ⟩)
    fun ξ η => by
      refine congrArg Additive.ofMul (Subtype.ext (Units.ext (PowerSeries.ext fun k => ?_)))
      simp only [toMul_ofMul, IsUnit.unit_spec, Subgroup.coe_mul, Units.val_mul, E.lam_add, map_sum,
        map_mul, coeff_mk, coeff_mul]

/-- The total exterior power operation `Λ : K(X) → G`, `G = 1 + tK(X)⟦t⟧`, the extension of `Λ`
on bundle classes along the group completion `cls : V → K`.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose.
Catalogue: ht-con-total-exterior-power-operation-on-k-x. -/
noncomputable def totalLambda (E : ExteriorPowers V) (cls : V →+* K)
    (hK : Function.Bijective (GrothendieckAddGroup.lift cls.toAddMonoidHom)) :
    K →+ PowerSeries.Lambda K :=
  (GrothendieckAddGroup.lift (totalLambdaVect E cls)).comp
    (AddEquiv.ofBijective _ hK).symm.toAddMonoidHom

/-- The operation `λᵏ : K(X) → K(X)`, the coefficient of `tᵏ` in `Λ(x)`.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose.
Catalogue: ht-con-total-exterior-power-operation-on-k-x. -/
noncomputable def lambdaOp (E : ExteriorPowers V) (cls : V →+* K)
    (hK : Function.Bijective (GrothendieckAddGroup.lift cls.toAddMonoidHom)) (k : ℕ) (x : K) :
    K :=
  coeff k ((totalLambda E cls hK x : K⟦X⟧ˣ) : K⟦X⟧)

end KTheory

namespace ComplementaryLemmas.ExteriorPowers

open Algebra Bundle KTheory

variable {X : Type} [TopologicalSpace X]

/-- The exterior powers of complex vector bundles, on classes of bundles: `λᵏ [ξ]` is the class of
the vector bundle whose fibres are the exterior powers `⋀ᵏ ξₓ` of the fibres of `ξ`.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose.
Catalogue: ht-con-total-exterior-power-operation-on-k-x. -/
noncomputable def power (k : ℕ) : Vect X → Vect X :=
  Quotient.map (powerBundle k) fun _ _ => isomorphic_powerBundle

variable (T : ComplexVectorBundle.TensorProductData X)

/-- The exterior powers of complex vector bundles satisfy the laws of `KTheory.ExteriorPowers`.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose.
Catalogue: ht-con-total-exterior-power-operation-on-k-x. -/
noncomputable def ofBundles :
    letI := T.vectCommSemiring
    KTheory.ExteriorPowers (Vect X) :=
  letI := T.vectCommSemiring
  { lam := power
    lam_zero := fun a => Quotient.inductionOn a fun ξ =>
      Quotient.sound (powerBundle_zero_isomorphic ξ)
    lam_one := fun a => Quotient.inductionOn a fun ξ =>
      Quotient.sound (powerBundle_one_isomorphic ξ)
    lam_add := fun k a b => Quotient.inductionOn₂ a b fun ξ η => mk_powerBundle_whitneySum T k ξ η
    lam_line := fun L k hk => by
      obtain ⟨a, b, hab, -⟩ := L
      induction a, b using Quotient.inductionOn₂ with | _ ξ η
      exact Quotient.sound (powerBundle_isomorphic_zero fun x =>
        (finrank_eq_one (Quotient.exact hab) x).trans_lt hk) }

/-- The total exterior power operation `Λ : K(X) → 1 + tK(X)⟦t⟧` of complex K-theory: the class of
a vector bundle `ξ` goes to `1 + [ξ] t + [⋀² ξ] t² + ⋯`.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose.
Catalogue: ht-con-total-exterior-power-operation-on-k-x. -/
noncomputable def totalPower :
    letI := T.commRing
    ComplexKTheory X →+ PowerSeries.Lambda (ComplexKTheory X) :=
  letI := T.vectCommSemiring
  letI := T.commRing
  have h : GrothendieckAddGroup.lift (GrothendieckAddGroup.ofRingHom (M := Vect X)).toAddMonoidHom =
      AddMonoidHom.id _ := (GrothendieckAddGroup.lift.symm_apply_eq.1 (by
    rw [GrothendieckAddGroup.lift_symm_apply]
    rfl)).symm
  totalLambda (ofBundles T) GrothendieckAddGroup.ofRingHom (h ▸ Function.bijective_id)

end ComplementaryLemmas.ExteriorPowers
