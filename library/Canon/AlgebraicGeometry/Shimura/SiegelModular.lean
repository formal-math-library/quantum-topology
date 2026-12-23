import Canon.LinearAlgebra.SymplecticGroup.Similitude
import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Canon.AlgebraicGeometry.Shimura.Siegel
import Canon.AlgebraicGeometry.Shimura.Variety
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section

open CategoryTheory
open MonoidalCategory TensorProduct MonObj
open LinearMap (BilinForm GeneralLinearGroup)

local notation "𝔸f" =>
  IsDedekindDomain.FiniteAdeleRing ℤ ℚ

section RiemannForm

/-- A Riemann form for the complex torus `V/Λ`: an alternating form `E : Λ × Λ → ℤ` whose
`ℝ`-linear extension to `ℝ ⊗ Λ = V` satisfies `E(Ju, Jv) = E(u, v)` and `E(u, Ju) > 0` for `u ≠ 0`,
`J` multiplication by `i`; `E` is recorded by that extension, integral on `Λ`. `V` is
finite-dimensional and `Λ` a full lattice (`[DiscreteTopology Λ] [IsZLattice ℝ Λ]`).
See more: milne-intro-shimura-varieties, p. 72, prose, eq. (40).
See more: clay-harmonic-analysis-trace-formula, p. 319, prose.
Original citation: Milne (2008), Abelian Varieties, §2.
See more: Genestier–Ngô, Lectures on Shimura varieties, §4.1, Example after Definition 4.1.3;
Ribet–Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties, Definition 9.3.3.
Catalogue: nt-def-riemann-form. -/
structure RiemannForm
    {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (Λ : Submodule ℤ V)
    [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] where
  /-- The `ℝ`-linear extension `E : V × V → ℝ`. -/
  toBilin : BilinForm ℝ V
  /-- `E` is alternating. -/
  isAlt : toBilin.IsAlt
  /-- `E(Λ × Λ) ⊆ ℤ`. -/
  exists_intCast : ∀ u ∈ Λ, ∀ v ∈ Λ, ∃ k : ℤ, toBilin u v = k
  /-- `E(iu, iv) = E(u, v)` and `E(u, iu) > 0` for `u ≠ 0`: `i ∈ X⁺(E)`. -/
  mem_posComplexStructures :
    (Complex.I • LinearMap.id : V →ₗ[ℂ] V).restrictScalars ℝ
      ∈ toBilin.posComplexStructures

namespace RiemannForm

variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {Λ : Submodule ℤ V}
  [DiscreteTopology Λ]
  [IsZLattice ℝ Λ] (E : RiemannForm Λ)

/-- `E` is principal (a principal polarization): `Λ` is its own `E`-dual,
`{v | E(Λ, v) ⊆ ℤ} = Λ`, so `E : Λ → Hom(Λ, ℤ)` is bijective.
See more: milne-intro-shimura-varieties, p. 75, Aside.
Catalogue: nt-con-weil-pairing-4. -/
def IsPrincipal : Prop :=
  ∀ v : V, (∀ u ∈ Λ, ∃ k : ℤ, E.toBilin u v = k) → v ∈ Λ

variable (N : ℕ)

/-- The Weil pairing `e_N : (V/Λ)_N × (V/Λ)_N → ℤ/Nℤ`, `e_N(x, y) = N² E(x̃, ỹ) mod N` for lifts
`x̃, ỹ ∈ N⁻¹Λ`, on the subgroup `(V/Λ)_N = ker(N : V/Λ → V/Λ)`; it is bi-additive and alternating,
and perfect when `E` is principal.
See more: milne-intro-shimura-varieties, p. 75, Aside.
Catalogue: nt-con-weil-pairing-4. -/
def weilPairing
    (x y : (nsmulAddMonoidHom N :
      V ⧸ Λ.toAddSubgroup →+ V ⧸ Λ.toAddSubgroup).ker) :
    ZMod N :=
  (round ((N : ℝ) ^ 2 * E.toBilin x.1.out y.1.out) : ZMod N)

/-- The `μ_N`-valued Weil pairing `e_N^λ = exp(2πi e_N / N)`, for the choice `i = Complex.I`.
See more: milne-intro-shimura-varieties, p. 75, Aside.
Catalogue: nt-con-weil-pairing-4. -/
def weilPairingCircle [NeZero N]
    (x y : (nsmulAddMonoidHom N :
      V ⧸ Λ.toAddSubgroup →+ V ⧸ Λ.toAddSubgroup).ker) :
    Circle :=
  ZMod.toCircle (E.weilPairing N x y)

end RiemannForm

end RiemannForm

namespace AlgebraicGeometry

/-- The `n`-torsion subgroup `A(ℂ)_n = Ker(n : A(ℂ) → A(ℂ))` of a complex abelian variety, the
group `A(ℂ) = Hom_ℂ(Spec ℂ, A)` written multiplicatively.
See more: milne-intro-shimura-varieties, p. 74, prose.
Catalogue: nt-def-n-torsion-subgroup. -/
def complexTorsion
    (A : Over (Spec (CommRingCat.of ℂ)))
    [GrpObj A] [IsCommMonObj A]
    [IsAbelianVariety A] (n : ℕ) :
    Subgroup (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ A) :=
  (powMonoidHom n).ker

end AlgebraicGeometry

namespace SiegelModularVariety

/-- The Siegel modular variety `A_n = Γ(1)\X⁺` of degree `n`: `X⁺` the positive complex structures
on `ℝ^{2n}` for the split form `ψ` (Milne's sign), `Γ(1) = Sp_2n(ℤ)` (Mathlib's
`Matrix.symplecticGroup`, the same group for either sign) acting by `J ↦ γJγ⁻¹`.
See more: milne-intro-shimura-varieties, p. 75, Aside.
Catalogue: nt-con-siegel-modular-variety-2. -/
def ofDegree (n : ℕ) : Type :=
  Quot fun (J J' : (Matrix.splitSymplecticForm n ℝ).posComplexStructures) =>
    ∃ γ ∈ Matrix.symplecticGroup (Fin n) ℤ,
      (J' : Module.End ℝ _) *
          Matrix.toLin' ((Int.castRingHom ℝ).mapMatrix γ) =
        Matrix.toLin' ((Int.castRingHom ℝ).mapMatrix γ) *
          (J : Module.End ℝ _)

end SiegelModularVariety

namespace ShimuraDatum

variable {V : Type} [AddCommGroup V]
  [Module ℚ V]
  [FiniteDimensional ℚ V]
  (G : LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℚ V)
  (h : HodgeStructure ℚ V)

/-- `S/K` for `S = lim_K Sh_K(G,X)` (on `ℂ`-points, `InfiniteLevel`): the orbits of the right action
of `K` on `S`, `x ~ x · k`, `k ∈ K`; for `K` compact open it is `Sh_K(G,X)`.
See more: milne-intro-shimura-varieties, Remark 5.30.
See more: clay-harmonic-analysis-trace-formula, Remark 5.30.
Catalogue: nt-con-the-inverse-limit-shimura-variety-s-lim-k-sh-k-g-x. -/
def InfiniteLevel.levelQuotient
    (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) :
    Type :=
  Quot fun (x y : InfiniteLevel G h) =>
    ∃ c : G.points 𝔸f,
      (c : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)) ∈ K ∧
        y = InfiniteLevel.hecke c x

end ShimuraDatum
