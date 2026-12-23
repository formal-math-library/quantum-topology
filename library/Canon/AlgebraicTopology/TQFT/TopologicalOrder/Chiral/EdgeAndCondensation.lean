import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Chiral
import Canon.TensorCat.BraidedEquivalence
import Canon.TensorCat.Condensable
import Canon.TensorCat.LocalModule.Braided


open Complex Filter Topology

noncomputable section

universe v u v₂ u₂ w

namespace CFT

attribute [local instance 100] LieRing.ofAssociativeRing

structure VirasoroPairRep (H : Type w) [AddCommGroup H] [Module ℂ H] where
  ρ : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ H
  c : ℂ
  cbar : ℂ
  exists_ne_zero : ∃ v : H, v ≠ 0
  central_left : ρ (VirasoroAlgebra.C, 0) = c • 1
  central_right : ρ (0, VirasoroAlgebra.C) = cbar • 1

def VirasoroPairRep.chiralCentralCharge {H : Type w} [AddCommGroup H] [Module ℂ H]
    (E : VirasoroPairRep H) : ℂ :=
  E.c - E.cbar

open CategoryTheory MonoidalCategory RibbonCategory

open Classical in
/-- A **bulk-edge correspondence** between the anyon theory `C` of a two-dimensional phase and a
conformal theory of its edge with the space of states `H`, on which two commuting Virasoro algebras
act by `E`, with the central charges `c` and `c̄`.

* An anyon `a` emerging on the edge is the insertion of a nonlocal field `φ_a(z) = ∑ φ_a(s) z^s`,
  with real exponents `s`. Distinct anyons have distinct fields. They are holomorphic primary
  fields, of the weights `(h_a, 0)`.
* `H` is the direct sum of a sector for each anyon. The Virasoro algebras preserve the sectors, and
  the eigenvalues of `L₀` in the sector of `b` lie in `h_b + ℤ`. The field `φ_a` has a component
  from the sector of `b` to that of `c` exactly when `c` occurs in the product `a ⊗ b`.
* The energy `L₀ + L̄₀` is diagonalizable, with eigenvalues that are real and at least `0`, and the
  sector of the unit object contains a vacuum: a nonzero state annihilated by `L_n` and `L̄_n` for
  all `n ≥ -1`.
* The rotation of an anyon in the bulk and at the edge agree, `θ_a = e^{2πi h_a}`, and the anyons
  determine the chiral central charge `c₋ = c - c̄` modulo `8`, by
  `𝒟⁻¹ ∑ d_a² θ_a = e^{2πi c₋ / 8}`. Here `𝒟` is the positive root of `∑ d_a²`, the right one for
  positive quantum dimensions, as in the source.

The source describes the correspondence in words. It deduces the last relation from the modular
invariance of the partition functions of the edge; here the relation is a condition, and no
partition function is formed. Of the braiding of the anyons, which is the monodromy of the
correlation functions of their fields, only the fusion channels and the spins appear; these two
determine the eigenvalues of the monodromy.

Convention: all fields of anyons are holomorphic, as for the source's phases with `ν > 0`; those with `ν < 0` are their mirror images. `C` is a ribbon category over `ℂ` whose unit object has scalar endomorphisms, where the source takes a unitary modular category. -/
structure BulkEdgeCorrespondence (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
    [IsAbsolutelySimple ℂ (𝟙_ C)] {H : Type w} [AddCommGroup H] [Module ℂ H]
    (E : VirasoroPairRep H) where
  /-- The coefficients `φ_a(s)` of the field of an anyon. -/
  field : SimpleClass C → ℝ → Module.End ℂ H
  /-- The conformal weight `h_a` of the field of an anyon. -/
  weight : SimpleClass C → ℝ
  /-- The states of the edge when the bulk has the charge of an anyon. -/
  sector : SimpleClass C → Submodule ℂ H
  /-- The vacuum. -/
  vacuum : H
  /-- The space of states is the direct sum of the sectors. -/
  isInternal_sector : DirectSum.IsInternal sector
  /-- The Virasoro algebras preserve the sectors. -/
  apply_mem_sector : ∀ b x, ∀ v ∈ sector b, E.ρ x v ∈ sector b
  /-- In the sector of `b` the eigenvalues of `L₀` lie in `h_b + ℤ`. -/
  eigenvalue_sector : ∀ b (v : H), v ∈ sector b → v ≠ 0 → ∀ μ : ℂ,
    E.ρ (VirasoroAlgebra.L 0, 0) v = μ • v → ∃ k : ℤ, μ = (weight b : ℂ) + k
  /-- The states with a definite energy `μ ≥ 0` span the space of states. -/
  iSup_eigenspace_energy : ⨆ μ : NNReal, Module.End.eigenspace
    (E.ρ (VirasoroAlgebra.L 0, VirasoroAlgebra.L 0)) ((μ : ℝ) : ℂ) = ⊤
  /-- The vacuum is not zero. -/
  vacuum_ne_zero : vacuum ≠ 0
  /-- The vacuum lies in the sector of the unit object. -/
  vacuum_mem_sector : vacuum ∈ sector SimpleClass.unit
  /-- All `L_n` and `L̄_n` with `n ≥ -1` annihilate the vacuum. -/
  apply_vacuum : ∀ n : ℤ, -1 ≤ n →
    E.ρ (VirasoroAlgebra.L n, 0) vacuum = 0 ∧ E.ρ (0, VirasoroAlgebra.L n) vacuum = 0
  /-- No field is zero. -/
  field_ne_zero : ∀ a, field a ≠ 0
  /-- Distinct anyons have distinct fields. -/
  field_injective : Function.Injective field
  /-- The field of `a` is primary of the holomorphic weight `h_a`:
  `[L_m, φ_a(z)] = (z^{m+1} ∂_z + h_a (m+1) z^m) φ_a(z)`. -/
  isPrimary : ∀ a (m : ℤ) (s : ℝ),
    E.ρ (VirasoroAlgebra.L m, 0) * field a s - field a s * E.ρ (VirasoroAlgebra.L m, 0) =
      ((s - m + weight a * (m + 1) : ℝ) : ℂ) • field a (s - m)
  /-- The fields are holomorphic: they commute with the second Virasoro algebra. -/
  holomorphic : ∀ a (m : ℤ) (s : ℝ), Commute (E.ρ (0, VirasoroAlgebra.L m)) (field a s)
  /-- The field of `a` leads from the sector of `b` to that of `c` exactly when `c` occurs in
  `a ⊗ b`. -/
  fusion_iff : ∀ a b c : SimpleClass C,
    (∃ s : ℝ, ∃ v ∈ sector b,
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap sector) isInternal_sector).symm
          (field a s v) c ≠ 0) ↔
      ∃ f : c.1.out ⟶ a.1.out ⊗ b.1.out, f ≠ 0
  /-- The topological spin of an anyon is `e^{2πi h_a}`. -/
  twist_eq : ∀ a, twistScalar a.1.out = exp (2 * Real.pi * I * weight a)
  /-- The chiral central charge and the anyons: `𝒟⁻¹ ∑ d_a² θ_a = e^{2πi c₋ / 8}`. -/
  gaussSum_eq : ∃ D : ℝ, 0 < D ∧ (D : ℂ) ^ 2 = globalDim C ∧
    gaussSum C = D * exp (2 * Real.pi * I * E.chiralCentralCharge / 8)

end CFT

namespace CategoryTheory

open MonoidalCategory Limits

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]

/-- A **condensation** of the anyon theory `C` that leads to the anyon theory `D`. An object `A` of
`C` that is a boson condenses and becomes the vacuum of the new phase. The excitations of the new
phase are carried by objects of `C` on which the condensate `A` acts, and those that `A` does not
confine are the anyons of `D`.

* The condensate is a condensable algebra `A` of `C`: commutative, separable, and connected, so that
  the new phase has a single vacuum.
* `D` is the category of the local modules over `A`, by a linear equivalence that respects the
  fusion of the anyons, which is the product `⊗_A` of the modules, and their braiding.

The functor `D ⥤ C` to the underlying objects, `AnyonCondensation.functor`, is a lax tensor functor.
The source gives no definition: it describes the condensation of pairs of fermions from two layers
of a phase, asks for a general characterization, and suggests the lax tensor functors from the new
theory to the old one. The algebra and its local modules make this suggestion precise.

See more: standard textbooks
Convention: `C` is a braided `ℂ`-linear category with coequalizers that the tensor product preserves, and `D` any braided `ℂ`-linear category, where the source has the unitary modular categories of two phases; their twists are not compared. -/
structure AnyonCondensation [BraidedCategory D] where
  /-- The condensate `A`, with its multiplication. -/
  condensate : CommMon C
  /-- The condensate is a condensable algebra. -/
  isCondensable : TensorCat.IsCondensable ℂ condensate.X
  /-- The local module over the condensate that an anyon of the new theory is. -/
  toLocalMod : D ⥤ TensorCat.LocalMod condensate.X
  /-- The functor to the local modules respects fusion and braiding. -/
  [braided : toLocalMod.Braided]
  /-- The functor to the local modules is a linear equivalence. -/
  isBraidedEquivalence : TensorCat.IsBraidedEquivalence ℂ toLocalMod

namespace AnyonCondensation

variable {C D} [BraidedCategory D]

instance (F : AnyonCondensation C D) : F.toLocalMod.Braided := F.braided

/-- The lax tensor functor of a condensation, from the new theory `D` to the old theory `C`: it
sends an anyon of `D` to the object of `C` underlying its local module, and the vacuum of `D` to the
condensate. -/
def functor (F : AnyonCondensation C D) : D ⥤ C :=
  F.toLocalMod ⋙ TensorCat.LocalMod.forget F.condensate.X

instance (F : AnyonCondensation C D) : F.functor.LaxMonoidal :=
  inferInstanceAs (F.toLocalMod ⋙ TensorCat.LocalMod.forget F.condensate.X).LaxMonoidal

end AnyonCondensation

end CategoryTheory
