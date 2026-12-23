/-
Müger's tube algebras of a spherical fusion category.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.CategoryTheory.Monoidal.CornerEnd
import Canon.Lemmas.TensorCat.CanonicalFrobenius.Loops
import Canon.TensorCat.SemisimpleSpherical
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# Tube algebras

Let `C` be a finite semisimple spherical category over a field `k` with non-zero dimension and
let `lam` be a square root of the dimension, or any non-zero scalar if there is no root in `k`.
In `A = C ⊠ Cᵒᵖ` the object `Q = ⊕ᵢ (Xᵢ, op Xᵢ)`, over representatives `Xᵢ` of the simple
objects, is a Frobenius algebra, normalised by `lam`.
It has a bicategory with a second object `B`, in which the 2-morphisms between `J Y J̄` and
`J Y' J̄` are the morphisms `Y ⊗ Q ⟶ Q ⊗ Y'`, composed by `FrobeniusObj.moritaComp`. The tube
algebras are the endomorphism algebras of `J Ŷ J̄` for the two one-sided sums of simples `Ŷ`.

* `TensorCat.TubeSetting k C Γ`: the representatives and the scalar `lam`.
* `TensorCat.TubeSetting.canonicalAlgebra`, and `canonicalFrobenius`, its Frobenius structure
  with the two laws that make it canonical.
* `TensorCat.TubeSetting.yHatL`, `yHatR`: the sums of `(Xᵢ, 𝟙)` and of `(𝟙, op Xᵢ)`.
* `TensorCat.TubeSetting.TubeAlgebra`, `TensorCat.TubeSetting.RightTubeAlgebra`: the left and
  the right tube algebra, with their algebra structures.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Opposite

attribute [local instance] CategoryTheory.Linear.opLinear
  TensorCat.BoxOp.monoidalPreadditive_op TensorCat.BoxOp.monoidalLinear_op
  CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.monoidalLinear_envelope

namespace TensorCat

/-- What the tube algebras of a semisimple spherical category `C` over `k` are built from: one
representative `X i` for each class of simple objects (objects whose endomorphisms are the
scalars), the one at `zero` being `𝟙`, and a non-zero scalar `lam`, which is a square root of the
dimension `∑ i, dim (X i) ^ 2` if the dimension has one in `k`. So the dimension is not zero.

See more: muger-subfactors-categories-ii p.17
Convention: only λ = √(dim C), which the algebras depend on, is data: roots of dᵢ, λ and bases are immaterial, as the source says; Γ's involution is fixed by duals; any field (λ is any unit if no root exists), non-strict, no direct sums asked; simple: End = scalars, losing no class over any field, as semisimplicity splits Homs through them. -/
structure TubeSetting (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (Γ : Type) [Fintype Γ] where
  /-- The category is semisimple spherical. -/
  isSemisimpleSpherical : IsSemisimpleSpherical k C
  /-- The representatives. -/
  X : Γ → C
  /-- The index of the unit object. -/
  zero : Γ
  /-- The representative at `zero` is the unit object. -/
  X_zero : X zero = 𝟙_ C
  /-- The representatives are simple. -/
  isSimpleObject (i : Γ) : IsSimpleObject k (X i)
  /-- Distinct representatives are not isomorphic. -/
  eq_of_iso (i j : Γ) : Nonempty (X i ≅ X j) → i = j
  /-- Every simple object is isomorphic to a representative. -/
  exists_iso (Y : C) : IsSimpleObject k Y → ∃ i, Nonempty (Y ≅ X i)
  /-- The scalar that normalises the canonical Frobenius algebra. -/
  lam : k
  /-- `lam` is a square root of the dimension of the category, if there is one. -/
  lam_sq : IsSquare (∑ i, PivotalCategoryB.scalarDim k (X i) ^ 2) →
    lam ^ 2 = ∑ i, PivotalCategoryB.scalarDim k (X i) ^ 2
  /-- `lam` is not zero, and hence neither is the dimension of the category. -/
  lam_ne_zero : lam ≠ 0

namespace TubeSetting

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {Γ : Type} [Fintype Γ] (T : TubeSetting k C Γ)

/-- The representatives split the category. -/
theorem isSplittingFamily : IsSplittingFamily k T.X :=
  T.isSemisimpleSpherical.isSplittingFamily T.isSimpleObject T.eq_of_iso T.exists_iso

/-- The quotient of the dimension by `lam` is not zero, and it is `lam` if the dimension is a
square. -/
theorem quotient_lam : T.lam⁻¹ * (∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2) ≠ 0 ∧
    (IsSquare (T.lam⁻¹ * (∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2) * T.lam) →
      T.lam⁻¹ * (∑ i, PivotalCategoryB.scalarDim k (T.X i) ^ 2) = T.lam) := by
  have h := T.lam_ne_zero
  refine ⟨mul_ne_zero (inv_ne_zero h) fun h0 => h ?_, fun hs => ?_⟩
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((T.lam_sq (h0 ▸ IsSquare.zero)).trans h0)
  · rw [mul_right_comm, inv_mul_cancel₀ h, one_mul] at hs
    rw [← T.lam_sq hs, sq, inv_mul_cancel_left₀ h]

/-- The object `Q = ⊕ᵢ (Xᵢ, op Xᵢ)` of `C ⊠ Cᵒᵖ`. -/
def canonicalAlgebra : DeligneProduct k C Cᵒᵖ :=
  ⟨Γ, fun i => (T.X i, op (T.X i))⟩

/-- The canonical Frobenius algebra on `Q`, with the laws that make it canonical and normalised:
`η ≫ ε` is the scalar `lam`, and `Δ ≫ μ` is a non-zero scalar `c`, which is `lam` too if `c lam`,
the dimension `∑ᵢ dᵢ²` of the category, is a square in `k`. With `Ω` the Casimir element of the
trace pairing and `d` the dimensions, the multiplication is `dᵢ dⱼ Ω` from the `(i, j)` member to
the `r` one, the comultiplication `lam⁻¹ d_r Ω` the other way, the unit `Ω` and the counit `lam Ω`.

See more: muger-subfactors-categories-ii p.17
See more: muger-subfactors-categories-ii p.18
Convention: these are the maps `v, v′, w, w′` of the source carried along the automorphism of `Q` that multiplies the member `i` by `(lam dᵢ)^(-1/2)`, an isomorphic Frobenius algebra in which only `lam` is left of the chosen roots; η, ε, Δ, μ stand for `v, v′, w, w′`. -/
def canonicalFrobenius : {F : FrobeniusObj T.canonicalAlgebra //
    F.one ≫ F.counit = T.lam • 𝟙 (𝟙_ (DeligneProduct k C Cᵒᵖ)) ∧
      ∃ c : k, F.comul ≫ F.mul = c • 𝟙 T.canonicalAlgebra ∧ c ≠ 0 ∧
        (IsSquare (c * T.lam) → c = T.lam)} where
  val :=
    { one := fun _ r => BoxOp.casimir T.isSemisimpleSpherical (𝟙_ C) (T.X r)
      mul := fun p r => (PivotalCategoryB.scalarDim k (T.X p.1) *
        PivotalCategoryB.scalarDim k (T.X p.2)) •
          BoxOp.casimir T.isSemisimpleSpherical (T.X p.1 ⊗ T.X p.2) (T.X r)
      one_mul := BoxOp.one_diagonalMul _ T.isSplittingFamily
      mul_one := BoxOp.diagonalMul_one _ T.isSplittingFamily
      mul_assoc := BoxOp.diagonalMul_assoc _ T.isSplittingFamily
      counit := fun r _ => T.lam • BoxOp.casimir T.isSemisimpleSpherical (T.X r) (𝟙_ C)
      comul := fun r p => (T.lam⁻¹ * PivotalCategoryB.scalarDim k (T.X r)) •
        BoxOp.casimir T.isSemisimpleSpherical (T.X r) (T.X p.1 ⊗ T.X p.2)
      counit_comul := BoxOp.diagonalComul_counit_left _ T.isSplittingFamily T.lam_ne_zero
      comul_counit := BoxOp.diagonalComul_counit_right _ T.isSplittingFamily T.lam_ne_zero
      comul_assoc := BoxOp.diagonalComul_assoc _ T.isSplittingFamily T.lam
      mul_comul := BoxOp.diagonalMul_diagonalComul_left _ T.isSplittingFamily T.lam
      mul_comul' := BoxOp.diagonalMul_diagonalComul_right _ T.isSplittingFamily T.lam }
  property := ⟨BoxOp.diagonalOne_diagonalCounit _ T.isSplittingFamily T.lam, _,
    BoxOp.diagonalComul_diagonalMul _ T.isSplittingFamily T.lam, T.quotient_lam⟩

/-- The Frobenius algebra `Q` of the tube algebras is the canonical one. -/
instance : FrobeniusObj T.canonicalAlgebra :=
  T.canonicalFrobenius.1

/-- The object `ŶL = ⊕ᵢ (Xᵢ, 𝟙)` of `C ⊠ Cᵒᵖ`. -/
def yHatL : DeligneProduct k C Cᵒᵖ :=
  ⟨Γ, fun i => (T.X i, op (𝟙_ C))⟩

/-- The object `ŶR = ⊕ᵢ (𝟙, op Xᵢ)` of `C ⊠ Cᵒᵖ`. -/
def yHatR : DeligneProduct k C Cᵒᵖ :=
  ⟨Γ, fun i => (𝟙_ C, op (T.X i))⟩

/-- The left tube algebra `Ξ_L`, the endomorphisms of `J ŶL J̄` in the bicategory of the pair
`(C ⊠ Cᵒᵖ, Q)`: the space of morphisms `ŶL ⊗ Q ⟶ Q ⊗ ŶL`, with vertical composition as
product, `f * g` applying `g` first, as a `k`-algebra.

See more: muger-subfactors-categories-ii p.30
See more: muger-subfactors-categories-ii p.30
Convention: simple means that the endomorphisms are the scalars, as in the source; direct sums in `C` are not asked for; `lam` is Müger's λ = √(dim C), a root that his algebraically closed field has, and any unit in a field without one, all with isomorphic algebras; the rescaling of `Q` in `canonicalFrobenius` leaves his product (5.2) as it is. -/
abbrev TubeAlgebra : AlgCat.{v} k :=
  AlgCat.of k (FrobeniusObj.CornerEnd T.canonicalAlgebra T.yHatL)

/-- The right tube algebra `Ξ_R`, the endomorphisms of `J ŶR J̄` in the bicategory of the pair
`(C ⊠ Cᵒᵖ, Q)`: the space of morphisms `ŶR ⊗ Q ⟶ Q ⊗ ŶR`, with vertical composition as
product, `f * g` applying `g` first, as a `k`-algebra.

See more: muger-subfactors-categories-ii p.30
See more: muger-subfactors-categories-ii p.30
Convention: as for the left tube algebra `TensorCat.TubeSetting.TubeAlgebra`. -/
abbrev RightTubeAlgebra : AlgCat.{v} k :=
  AlgCat.of k (FrobeniusObj.CornerEnd T.canonicalAlgebra T.yHatR)

end TubeSetting

end TensorCat
