import Canon.AlgebraicGeometry.Spectral.Cospectrum
import Canon.AlgebraicTopology.EllipticCohomology.TMF
import Canon.Analysis.SpecialFunctions.Elliptic.Torus

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TensorProduct

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}

/-- A connective `R`-algebra `B` is `I`-nilpotent, `I ⊆ π₀R`: for every `a ∈ R` with `[a] ∈ I`
some power `ξ(c; b, …, b)`, `c ∈ G(n)`, of the image `b` of `a` in `B` is joined to `0`.
See more: Lurie, Elliptic Cohomology II, p. 77, unnumbered (inside the proof of Proposition 2.1.10).
Catalogue: ht-con-formal-spectrum-subfunctor-spf-a-of-spec-a. -/
def IsNilpotentAlgebra (Rπ : R.Pi0Ring) (I : Ideal Rπ.ring) (B : Under R) : Prop :=
  ∀ a : R.carrier, Rπ.equiv.symm (ZerothHomotopy.mk a) ∈ I → ∃ (n : ℕ) (c : P.mul.ops n),
    Joined (B.right.mulAct.act c fun _ => Hom.toContinuousMap B.hom a) B.right.zero

/-- The subfunctor `Spf(A) ⊆ Spec(A)` on `CAlg^cn_R`: `Spf(A)(B) = Map_{CAlg_R}(A, B)` if `B` is
`I`-nilpotent, and `Spf(A)(B) = ∅` otherwise.
See more: Lurie, Elliptic Cohomology II, p. 77, unnumbered (inside the proof of Proposition 2.1.10).
Catalogue: ht-con-formal-spectrum-subfunctor-spf-a-of-spec-a. -/
def formalSpectrumOfNilpotent (Rπ : R.Pi0Ring) (I : Ideal Rπ.ring) (A : Under R) :
    Under R ⥤ TopCat.{u} where
  obj B := TopCat.of {_p : (spec A).obj B // IsNilpotentAlgebra Rπ I B}
  map {B C} g := TopCat.ofHom ⟨fun p => ⟨((spec A).map g).hom p.1, fun a ha => by
      obtain ⟨n, c, h⟩ := p.2 a ha
      refine ⟨n, c, ?_⟩
      have hz : Hom.toContinuousMap g.right B.right.zero = C.right.zero :=
        (Hom.isHom_add g.right (default : P.add.ops 0) Fin.elim0).trans
          (congrArg (C.right.addAct.act (default : P.add.ops 0)) (funext fun i => i.elim0))
      have hw : Hom.toContinuousMap C.hom a =
          Hom.toContinuousMap g.right (Hom.toContinuousMap B.hom a) := by
        rw [← Under.w g]; rfl
      have h' := h.map (Hom.toContinuousMap g.right).continuous
      rw [Hom.isHom_mul g.right, hz] at h'
      rw [hw]; exact h'⟩,
    (((spec A).map g).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end EInfinityRingSpace

namespace AlgebraicGeometry.EllipticCurve.EllipticSpectrum

variable {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P} {X : EtaleSite.{u}}

/-- `E⁰(ℂP^∞)` as functions on the formal completion `Ĉ`, via `e`: `a` is
sent to `x ↦ φ_x(a)` on `Ĉ(S)`, `φ_x : E⁰(ℂP^∞) → S` the continuous map matched with `x`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.1, prose (p. 293).
Catalogue: ht-con-e-a-0-cp-as-the-ring-of-functions-on-the-formal-completion-o. -/
def formalFunctions (E : EllipticSpectrum P μ X) : E.A.H 0 P →+* ((S : CommRingCat.{u}) →
    (g : X.obj.R ⟶ S) → X.obj.E.formalGroup.obj (op (Over.mk (Spec.map g))) → S) :=
  RingHom.pi fun S => RingHom.pi fun g => RingHom.pi fun x => (E.formalIso S g x).1

end AlgebraicGeometry.EllipticCurve.EllipticSpectrum

namespace PeriodPair

variable (L : PeriodPair)

/-- The divisor `[k]^*(e) = Σ_{kz = 0} (z)` of the `k`-torsion points `(aω₁ + bω₂)/k`,
`0 ≤ a, b < |k|`, of `ℂ/Λ`, each with multiplicity one; `0` for `k = 0`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.1, prose (p. 294).
Catalogue: ht-con-correspondence-between-virtual-representations-of-u-1-and-di. -/
def torsionDivisor (k : ℤ) : L.Torus →₀ ℤ :=
  ∑ a : Fin k.natAbs, ∑ b : Fin k.natAbs,
    Finsupp.single (QuotientAddGroup.mk ((((a : ℕ) : ℂ) * L.ω₁ + ((b : ℕ) : ℂ) * L.ω₂) / (k : ℂ))) 1

/-- The additive correspondence `V ↦ (D, μ(V))` from virtual representations of `U(1)` to
divisors on `C`, with `E⁰(ℂP^∞)^V = H⁰(C; O_C(D) ⊗ (Ω¹)^{μ(V)})`: `Lᵏ ↦ (−[k]^*(e), 0)` for
`k ≠ 0`, and the trivial representation `↦ (0, 1)`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.1, prose (p. 294).
Catalogue: ht-con-correspondence-between-virtual-representations-of-u-1-and-di. -/
def virtualRepresentationDivisor : (ℤ →₀ ℤ) →+ (L.Torus →₀ ℤ) × ℤ :=
  Finsupp.liftAddHom fun k => zmultiplesHom _ (-L.torsionDivisor k, if k = 0 then 1 else 0)

/-- Virtual representations of `SU(2)`, by restriction to the maximal torus `U(1)`: the virtual
characters invariant under the Weyl group, `n_{−k} = n_k`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.1, prose (p. 294).
Catalogue: ht-con-correspondence-between-virtual-representations-of-su-2-and-e. -/
def su2VirtualCharacters : AddSubgroup (ℤ →₀ ℤ) where
  carrier := {V | ∀ k, V (-k) = V k}
  add_mem' ha hb k := by simp only [Finsupp.add_apply, ha k, hb k]
  zero_mem' _ := rfl
  neg_mem' ha k := by simp only [Finsupp.neg_apply, ha k]

/-- The correspondence for `SU(2)`: `V` goes to the divisor of its restriction to `U(1)`, of the
form `D + τ^*D` (`τ` the inversion), with the twist `μ(V)`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.1, prose (p. 294).
Catalogue: ht-con-correspondence-between-virtual-representations-of-su-2-and-e. -/
def su2VirtualRepresentationDivisor : su2VirtualCharacters →+ (L.Torus →₀ ℤ) × ℤ :=
  L.virtualRepresentationDivisor.comp su2VirtualCharacters.subtype

end PeriodPair

namespace LinearMap.BilinForm

variable {L : Type} [AddCommGroup L] [Module ℤ L]

/-- `V ∈ ℤ[L^*]`, a virtual representation of `U(1) ⊗ L`, has dimension `d` (`rank L = 2d`),
`c₁(V) = Σ n_χ χ = 0`, and `c₂(V)` the form: `Σ n_χ χ(x)χ(y) = B(x, y)`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3, unnumbered (p. 296).
Catalogue: ht-con-the-virtual-representation-v-of-u-1-l-encoding-the-quadratic. -/
structure IsThetaRepresentation (B : LinearMap.BilinForm ℤ L)
    (V : AddMonoidAlgebra ℤ (Module.Dual ℤ L)) : Prop where
  dim : 2 * V.coeff.sum (fun _ n => n) = (Module.finrank ℤ L : ℤ)
  c₁ : V.coeff.sum (fun χ n => n • χ) = 0
  c₂ (x y : L) : V.coeff.sum (fun χ n => n * (χ x * χ y)) = B x y

/-- Hopkins' `V = ℂ^d + ½ Σ_{i,j} a_{ij} (1 − L_i)(1 − L_j)`, `a_{ij} = B(bᵢ, bⱼ)`, `L_i` the
character dual to `bᵢ`: the half-sum is `Σ_{i<j} a_{ij}(…) + Σ_i (a_{ii}/2)(1 − L_i)²`.
This is Hopkins' `V` when `B` is symmetric with even diagonal and `ι` has even cardinality;
otherwise the divisions by 2 truncate and the value is junk.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3, unnumbered (p. 296).
Catalogue: ht-con-the-virtual-representation-v-of-u-1-l-encoding-the-quadratic. -/
def thetaRepresentation (B : LinearMap.BilinForm ℤ L) {ι : Type} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι ℤ L) : AddMonoidAlgebra ℤ (Module.Dual ℤ L) :=
  AddMonoidAlgebra.single 0 ((Fintype.card ι / 2 : ℕ) : ℤ) + ∑ i, ∑ j,
    (if i < j then B (b i) (b j) else if i = j then B (b i) (b i) / 2 else 0) •
      ((1 - AddMonoidAlgebra.of' ℤ _ (b.coord i)) * (1 - AddMonoidAlgebra.of' ℤ _ (b.coord j)))

end LinearMap.BilinForm
