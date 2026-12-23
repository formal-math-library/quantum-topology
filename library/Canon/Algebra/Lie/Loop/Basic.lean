import Canon.RingTheory.LaurentSeries.FormalDistribution
import Canon.Algebra.Lie.UniversalEnveloping
import Canon.Algebra.Lie.UniversalEnveloping.Filtration
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Module.Lattice
/-!
# Loop algebras

The formal loop algebra of a Lie algebra, its modes, currents and orders, the Iwahori subalgebra,
and orders of elements of the enveloping algebra.
-/

noncomputable section

open scoped TensorProduct

attribute [instance 1100] HahnSeries.instAlgebra

/-- The scalars `R` act on `R((t))` through `R[[t]]`: `(r • f) • g = r • (f • g)`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§11, unnumbered (p. 227, prose).
Catalogue: rt-def-order. -/
instance LaurentSeries.instIsScalarTowerPowerSeries {R : Type*} [CommRing R] :
    IsScalarTower R (PowerSeries R) (LaurentSeries R) :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := PowerSeries R) (A := LaurentSeries R) fun r => by
    simp only [HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      HahnSeries.C_apply, PowerSeries.algebraMap_eq, LaurentSeries.coe_algebraMap,
      HahnSeries.ofPowerSeries_C]

namespace LieAlgebra

variable (R : Type*) [CommRing R] (L : Type*) [LieRing L] [LieAlgebra R L]

/-- The formal loop algebra `𝔤((t)) = 𝔤 ⊗ R((t))`: the base change of the Lie algebra `𝔤` to the
formal Laurent series `R((t))`, with bracket `⁅f ⊗ x, g ⊗ y⁆ = fg ⊗ ⁅x, y⁆`.
See more: Frenkel, *Langlands correspondence for loop groups*, §A.5, prose, p. 385.
Catalogue: rt-def-formal-loop-algebra. -/
abbrev formalLoopAlgebra : Type _ := LaurentSeries R ⊗[R] L

namespace FormalLoopAlgebra

/-- `L₊𝔩 = 𝔩[[t]]`, the Lie subalgebra of `L𝔩 = 𝔩((t))` of series without negative powers of `t`:
the image of `𝔩 ⊗ R[[t]]` under `R[[t]] ⊂ R((t))`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6.3, p. 155, prose.
Catalogue: rt-not-notation-l-l-lie-subalgebra-l-t-loop-algebra-ll. -/
def positivePart : LieSubalgebra R (LaurentSeries R ⊗[R] L) :=
  (ExtendScalars.map (IsScalarTower.toAlgHom R (PowerSeries R) (LaurentSeries R))
    (LieHom.id : L →ₗ⁅R⁆ L)).range

variable {L}

/-- The mode `A_n = A ⊗ tⁿ ∈ 𝔤((t))` of an element `A ∈ 𝔤`, `n ∈ ℤ`.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.1.3, unnumbered, p. 35.
Catalogue: rt-not-field-current-attached-element-lie-algebra. -/
def mode (A : L) (n : ℤ) : LaurentSeries R ⊗[R] L := HahnSeries.single n (1 : R) ⊗ₜ A

/-- The current (generating series) `A(z) = ∑_{n ∈ ℤ} A_n z^{-n-1}` of `A ∈ 𝔤`, a formal series in
two-sided powers of `z` with coefficients in `𝔤((t))`: the coefficient of `z^m` is `A_{-m-1}`,
so `A_n = Res_{z=0} A(z) zⁿ dz`. Purely formal, no convergence.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.1.3, unnumbered, p. 35.
Catalogue: rt-not-field-current-attached-element-lie-algebra. -/
def current (A : L) : MvFormalDistribution (LaurentSeries R ⊗[R] L) Unit :=
  fun m => mode R A (-m () - 1)

variable {R}

/-- An order in `𝔤((t))`: an `R[[t]]`-lattice `M` (finitely generated over `R[[t]]` and spanning
`𝔤((t))` over `R((t))`, i.e. of maximal rank) closed under the Lie bracket.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§11, unnumbered (p. 227, prose).
Catalogue: rt-def-order. -/
structure IsOrder (M : Submodule (PowerSeries R) (LaurentSeries R ⊗[R] L)) : Prop where
  /-- `M` is an `R[[t]]`-lattice in `𝔤((t))`. -/
  isLattice : Submodule.IsLattice (LaurentSeries R) M
  /-- `M` is closed under the bracket of `𝔤((t))`. -/
  lie_mem {x y : LaurentSeries R ⊗[R] L} : x ∈ M → y ∈ M → ⁅x, y⁆ ∈ M

end FormalLoopAlgebra

end LieAlgebra

namespace LieSubalgebra

open LieAlgebra

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- The subalgebra `𝔟̃₊ = (𝔟₊ ⊗ 1) ⊕ (𝔤 ⊗ tR[[t]])` of `𝔤[[t]]` attached to `𝔟₊ ⊂ 𝔤`: the series
whose value at `t = 0` lies in `𝔟₊` (the preimage of `𝔟₊` under evaluation at `t = 0`).
See more: Frenkel, *Langlands correspondence for loop groups*, p. 223, prose.
Catalogue: rt-def-lie-subalgebra-ebp-g-t. -/
def iwahori (B : LieSubalgebra R L) : LieSubalgebra R (PowerSeries R ⊗[R] L) :=
  (ExtendScalars.map (AlgHom.id R R) B.incl).range.comap <|
    ExtendScalars.map
      (⟨PowerSeries.constantCoeff (R := R), fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, PowerSeries.algebraMap_eq, OneHom.toFun_eq_coe,
          MonoidHom.toOneHom_coe, MonoidHom.coe_coe, PowerSeries.constantCoeff_C,
          Algebra.algebraMap_self, RingHom.id_apply]⟩ : PowerSeries R →ₐ[R] R)
      (LieHom.id : L →ₗ⁅R⁆ L)

end LieSubalgebra

namespace UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- `P ∈ U(𝔤)` has (PBW) order `i` if `P ∈ U(𝔤)_i` and `P ∉ U(𝔤)_{i-1}`, where
`U(𝔤)_i = (R·1 + 𝔤)^i` is the Poincaré–Birkhoff–Witt filtration `standardFiltration R L i`
(spanned by products of at most `i` elements of `𝔤`) and `U(𝔤)_{-1} = 0`; so `0` has no order.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.1.1, unnumbered (following
Theorem 2.1.1), p. 32.
Catalogue: rt-def-pbw-filtration-degree. -/
def HasPBWOrder (P : UniversalEnvelopingAlgebra R L) (i : ℕ) : Prop :=
  P ≠ 0 ∧ P ∈ standardFiltration R L i ∧ ∀ j < i, P ∉ standardFiltration R L j

end UniversalEnvelopingAlgebra
