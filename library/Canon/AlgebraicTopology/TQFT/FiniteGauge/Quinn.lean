import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Basic
import Canon.Geometry.Manifold.Bordism.Embedded.Topology
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Quinn.EulerChar
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Homeomorph.Lemmas

universe u

open CategoryTheory Set Bicategory Simplicial

noncomputable section

open AlgebraicTopology

namespace ClosedOrientedManifold

variable {n : ℕ}

/-- Quinn's TQFT on morphisms: the class of `W : Σ₀ → Σ₁` acts on `ℂ` by
`Q_α(W)(z) = e^{iα e(W, Σ₀)} z`, `e(W, Σ₀)` the relative Euler characteristic of `W` relative
to its incoming end (well defined: `χ` is invariant under homeomorphism).
See more: Juhász, Defining and classifying TQFTs via surgery, Example 1.12.
Catalogue: qt-con-quinn-s-finite-total-homotopy-tqft-euler-characteristic-tqft. -/
def CobordismClass.quinnMap (α : ℝ) {Y₀ Y₁ : ClosedOrientedManifold.{u} n} :
    CobordismClass Y₀ Y₁ → ℂ →ₗ[ℂ] ℂ :=
  Quot.lift (fun W => Complex.exp (α * relativeEulerChar (range W.inclIn) * Complex.I) •
      LinearMap.id) fun W W' ⟨φ, _, hin, _⟩ => by
    have key : ∀ (A B : Type u) [TopologicalSpace A] [TopologicalSpace B], (A ≃ₜ B) →
        eulerChar A = eulerChar B := by
      intro A B _ _ e
      refine finsum_congr fun k => ?_
      dsimp only
      rw [LinearEquiv.finrank_eq (((singularHomologyFunctor (ModuleCat.{u} ℚ) k).obj
        (ModuleCat.of ℚ (ULift.{u} ℚ))).mapIso
          (TopCat.isoOfHomeo (X := TopCat.of A) (Y := TopCat.of B) e)).toLinearEquiv]
    have h : φ.toHomeomorph '' range W.inclIn = range W'.inclIn := by
      rw [← range_comp, Diffeomorph.coe_toHomeomorph, hin]
    simp only [relativeEulerChar]
    rw [key _ _ φ.toHomeomorph, key _ _ ((φ.toHomeomorph.image _).trans (Homeomorph.setCongr h))]

/-- Quinn's TQFT `Q_α` (`α ∈ ℝ`), the Euler-characteristic TQFT: a TQFT `Q_α` over `ℂ` with
identifications `Q_α(Σ) ≅ ℂ` for every closed `Σ` under which a cobordism `W : Σ₀ → Σ₁` acts
by `Q_α(W)(z) = e^{iα e(W, Σ₀)} z`.
See more: Juhász, Defining and classifying TQFTs via surgery, Example 1.12.
Catalogue: qt-con-quinn-s-finite-total-homotopy-tqft-euler-characteristic-tqft. -/
structure QuinnTQFT (α : ℝ) {C : OrientedBordismCategory.{u} n} (S : DisjointUnionMonoidal C)
    extends TQFT ℂ S where
  /-- `Q_α(Σ) = ℂ`. -/
  iso : ∀ Y : S.Cob, toFunctor.obj Y ≅ ModuleCat.of ℂ ℂ
  /-- `Q_α(W)(z) = e^{iα e(W, Σ₀)} z`. -/
  map_eq : ∀ {Y₀ Y₁ : S.Cob} (f : Y₀ ⟶ Y₁),
    (iso Y₀).inv ≫ toFunctor.map f ≫ (iso Y₁).hom =
      ModuleCat.ofHom (CobordismClass.quinnMap α (Y₀ := Y₀) (Y₁ := Y₁) f)

end ClosedOrientedManifold

namespace SSet.BaseChange

attribute [local instance] SSet.homCategoryQCat

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] (D : BaseChange q)

/-- The norm map iterated to relative finite 2-groupoids: for `f` weakly 2-ambidextrous (its
diagonal `δ` 1-ambidextrous, as for `f` with finite 2-groupoid fibres when every relative finite
groupoid has invertible norm) with `f^* ⊣ f_*`, `Nm_f : f_! ⟶ f_*` is the image of
`ν_f : f^* f_! ⟶ id`, built from `μ_δ` at level 1, under `Map(f^* f_!, id) ≃ Map(f_!, f_*)`.
See more: Lurie, Higher Algebra, Remark 6.1.6.25.
Catalogue: qt-con-iterating-the-norm-map-construction-to-finite-2-groupoids. -/
noncomputable def iteratedNormMap {x y : X _⦋0⦌} (f : Edge x y) (hf : D.IsWeaklyNAmbidextrous 2 f)
    {fStar : fiberQCat q x ⟶ fiberQCat q y} (A : Bicategory.Adjunction (D.adj f).pull fStar) :
    (D.adj f).push ⟶ fStar :=
  A.homEquiv₂ ((D.counitAux ((2 : ℤ) + 1).toNat f).get hf.2) ≫ (λ_ fStar).hom

end SSet.BaseChange
