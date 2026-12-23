import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Mathlib.RingTheory.MvPowerSeries.Basic
/-!
# Polynomial and power series `E∞`-algebras

Monomials in an `E∞`-algebra, the polynomial algebras over an `E∞` ring space, and their
completions, the power series algebras.
-/

universe u

open scoped Topology Topology.Homotopy

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}}

/-- The monomials `m ↦ tᵐ` of `B`: a map of multiplicative `G`-spaces `ℤ≥0ⁿ → B`
(`G` acting on `ℤ≥0ⁿ` through addition), `t^(m₁ + ⋯ + mₖ) = ξ(g; t^m₁, …, t^mₖ)`, `t⁰ = 1`.
See more: Lurie, Elliptic Cohomology II, §1.4.1, unnumbered, opening paragraph.
Catalogue: ht-con-polynomial-e-algebra-r-t1-tn. -/
structure MonomialMap (B : EInfinityRingSpace P) (n : ℕ) where
  /-- The monomial `tᵐ`. -/
  mon : (Fin n →₀ ℕ) → B.carrier
  map_sum {k : ℕ} (g : P.mul.ops k) (m : Fin k → Fin n →₀ ℕ) :
    mon (∑ i, m i) = B.mulAct.act g (mon ∘ m)

/-- A *polynomial structure* on `ι : R → B` with monomials `tᵐ`: `⨁ₘ R → B`, `m ↦ tᵐ`, is an
equivalence of `R`-modules: `π₀R[t] → π₀B`, `tᵐ ↦ [tᵐ]`, is bijective and for `k ≥ 0`,
`⨁ₘ πₖ₊₁R → πₖ₊₁B`, `(m, [γ]) ↦ [ξ(c; tᵐ, ι ∘ γ)]`, is bijective.
See more: Lurie, Elliptic Cohomology II, §1.4.1, unnumbered, opening paragraph.
Catalogue: ht-con-polynomial-e-algebra-r-t1-tn. -/
structure Hom.PolynomialStructure {R B : EInfinityRingSpace P} (ι : Hom R B) {n : ℕ}
    (t : B.MonomialMap n) where
  /-- The ring `π₀R`. -/
  R₀ : R.Pi0Ring
  /-- The ring `π₀B`. -/
  S₀ : B.Pi0Ring
  /-- The ring map `(π₀R)[t₁, …, tₙ] → π₀B`. -/
  φ : MvPolynomial (Fin n) R₀.ring →+* S₀.ring
  φ_C (a : R.carrier) : S₀.equiv (φ (.C (R₀.equiv.symm (.mk a)))) = .mk (ι.toContinuousMap a)
  φ_monomial (m : Fin n →₀ ℕ) : S₀.equiv (φ (.monomial m 1)) = .mk (t.mon m)
  bijective : Function.Bijective φ
  /-- The `π₀R`-modules `πₖ₊₁R`. -/
  M (k : ℕ) : R.HomotopyModule R₀ k
  /-- The `π₀B`-modules `πₖ₊₁B`. -/
  N (k : ℕ) : B.HomotopyModule S₀ k
  /-- The map `⨁ₘ πₖ₊₁R → πₖ₊₁B`. -/
  ψ (k : ℕ) : ((Fin n →₀ ℕ) →₀ (M k).mod) →+ (N k).mod
  ψ_single (k : ℕ) (m : Fin n →₀ ℕ) (c : P.mul.ops 2) (γ : Ω^ (Fin (k + 1)) R.carrier R.zero)
    (γ' : Ω^ (Fin (k + 1)) B.carrier B.zero) :
    (∀ s, γ' s = B.mulAct.act c ![t.mon m, ι.toContinuousMap (γ s)]) →
      (N k).equiv (ψ k (.single m ((M k).equiv.symm ⟦γ⟧))) = ⟦γ'⟧
  bijective_ψ (k : ℕ) : Function.Bijective (ψ k)

/-- The *polynomial `E∞`-algebra* `R[t₁, …, tₙ] = C_*(ℤ≥0ⁿ; R)` over `R`, with its monomials; for
`R` discrete it is the polynomial ring, for `n = 0` it is `R`.
See more: Lurie, Elliptic Cohomology II, §1.4.1, unnumbered, opening paragraph.
Catalogue: ht-con-polynomial-e-algebra-r-t1-tn. -/
structure PolynomialAlgebra (R : EInfinityRingSpace P) (n : ℕ) where
  /-- The `E∞`-ring `R[t₁, …, tₙ]`. -/
  obj : EInfinityRingSpace P
  /-- The structure map `R → R[t₁, …, tₙ]`. -/
  unit : Hom R obj
  /-- The monomials `tᵐ`. -/
  t : obj.MonomialMap n
  isPolynomial : Nonempty (unit.PolynomialStructure t)

/-- The *power series `E∞`-algebra* `R[[t₁, …, tₙ]]`, the `(t₁, …, tₙ)`-completion of `R[t]`: an
`E∞`-algebra with an `E∞` map `R[t] → B` (monomials `tᵐ`) and `π_*B = (π_*R)[[t]]` through it, a
ring isomorphism `(π₀R)[[t]] ≅ π₀B` extending `tᵐ ↦ [tᵐ]` and `∏ₘ πₖ₊₁R ≅ πₖ₊₁B` extending
`(m, [γ]) ↦ [ξ(c; tᵐ, ι ∘ γ)]`, linear over `(π₀R)[t]` along the ring isomorphism (`tᵢ` shifts
the index, `π₀R` acts termwise), so `πₖ₊₁B` is `(t)`-adically complete and separated.
For `R` discrete it is the power series ring.
See more: Lurie, Elliptic Cohomology II, Construction 1.4.4.
Catalogue: ht-con-formal-power-series-ring. -/
structure PowerSeriesAlgebra (R : EInfinityRingSpace P) (n : ℕ) where
  /-- The `E∞`-ring `R[[t₁, …, tₙ]]`. -/
  obj : EInfinityRingSpace P
  /-- The structure map `R → R[[t₁, …, tₙ]]`. -/
  unit : Hom R obj
  /-- The monomials `tᵐ`, i.e. the map `R[t₁, …, tₙ] → R[[t₁, …, tₙ]]`. -/
  t : obj.MonomialMap n
  /-- The ring `π₀R`. -/
  R₀ : R.Pi0Ring
  /-- The ring `π₀R[[t]]`. -/
  S₀ : obj.Pi0Ring
  /-- The isomorphism `(π₀R)[[t₁, …, tₙ]] ≅ π₀R[[t₁, …, tₙ]]`. -/
  e : MvPowerSeries (Fin n) R₀.ring ≃+* S₀.ring
  e_C (a : R.carrier) :
    S₀.equiv (e (MvPowerSeries.C (R₀.equiv.symm (.mk a)))) = .mk (unit.toContinuousMap a)
  e_monomial (m : Fin n →₀ ℕ) : S₀.equiv (e (MvPowerSeries.monomial m 1)) = .mk (t.mon m)
  /-- The `π₀R`-modules `πₖ₊₁R`. -/
  M (k : ℕ) : R.HomotopyModule R₀ k
  /-- The `π₀R[[t]]`-modules `πₖ₊₁R[[t]]`. -/
  N (k : ℕ) : obj.HomotopyModule S₀ k
  /-- The isomorphism `∏ₘ πₖ₊₁R ≅ πₖ₊₁R[[t]]`. -/
  ψ (k : ℕ) : ((Fin n →₀ ℕ) → (M k).mod) ≃+ (N k).mod
  ψ_single (k : ℕ) (m : Fin n →₀ ℕ) (c : P.mul.ops 2) (γ : Ω^ (Fin (k + 1)) R.carrier R.zero)
    (γ' : Ω^ (Fin (k + 1)) obj.carrier obj.zero) :
    (∀ s, γ' s = obj.mulAct.act c ![t.mon m, unit.toContinuousMap (γ s)]) →
      (N k).equiv (ψ k (Pi.single m ((M k).equiv.symm ⟦γ⟧))) = ⟦γ'⟧
  /-- `ψ` is `tᵢ`-linear: the shift `x'` of `x` by `tᵢ` (`x' (m + eᵢ) = x m`, `x' m = 0` when
  `mᵢ = 0`) goes to `e(tᵢ) • ψ x`. -/
  ψ_X (k : ℕ) (i : Fin n) (x x' : (Fin n →₀ ℕ) → (M k).mod) :
    (∀ m, x' (m + .single i 1) = x m) → (∀ m, m i = 0 → x' m = 0) →
      ψ k x' = e (MvPowerSeries.X i) • ψ k x
  /-- `ψ` is `π₀R`-semilinear along `e ∘ C : π₀R → π₀R[[t]]`. -/
  ψ_C (k : ℕ) (a : R₀.ring) (x : (Fin n →₀ ℕ) → (M k).mod) :
    ψ k (a • x) = e (MvPowerSeries.C a) • ψ k x

end EInfinityRingSpace
