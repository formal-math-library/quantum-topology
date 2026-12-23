import Canon.DerivedGeometry.Prestack
import Canon.DerivedGeometry.SimplicialAlgebras
import Canon.InfinityCat.DifferentialGradedNerve
import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.UnderVertex.Basic
import Canon.CategoryTheory.Enriched.ChainComplexDG
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicTopology.DoldKan.Equivalence

/-!
# Cotangent spaces of prestacks at classical points

Let `σ` be a point of a prestack `Y` with values in an algebra `K`.  The deformations of `σ` over
the split square-zero extensions `K ⊕ M`, for simplicial `K`-modules `M`, form a simplicial set
over the nerve of the category of simplicial modules: the functor `M ↦ Y(K ⊕ M) ×_{Y(K)} {σ}`.
A cotangent space is a complex of modules that corepresents this functor.

## Main definitions

* `DerivedGeometry.squareZeroOfModule K`: the split square-zero extensions of `K`;
* `DerivedGeometry.Prestack.deformations K Y σ`: the deformations of `σ`, over simplicial modules;
* `DerivedGeometry.mapsFrom L`: the maps out of a complex `L`, over simplicial modules;
* `DerivedGeometry.Prestack.IsCotangentSpace K Y σ L`: `L` is the cotangent space of `Y` at `σ`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k)

/-- The right action on a module over a commutative algebra. -/
abbrev rightModule (M : ModuleCat.{u} K) : Module (K : Type u)ᵐᵒᵖ M :=
  Module.compHom M ((RingHom.id K).fromOpposite mul_comm)

attribute [local instance] rightModule

/-- The right action is the action. -/
theorem isCentralScalar_rightModule (M : ModuleCat.{u} K) : IsCentralScalar K M :=
  ⟨fun _ _ => rfl⟩

attribute [local instance] isCentralScalar_rightModule

/-- The square-zero extension by a module, as an algebra over `k` through `K`. -/
abbrev squareZeroAlgebra (M : ModuleCat.{u} K) : Algebra k (TrivSqZeroExt K M) :=
  ((TrivSqZeroExt.inlHom K M).comp (algebraMap k K)).toAlgebra

attribute [local instance] squareZeroAlgebra

/-- The square-zero extension of `K` by a module, as a `k`-algebra. -/
def squareZeroOfModule : ModuleCat.{u} K ⥤ CommAlgCat.{u} k where
  obj M := CommAlgCat.of k (TrivSqZeroExt K M)
  map {_ _} f := CommAlgCat.ofHom
    { (TrivSqZeroExt.map f.hom).toRingHom with
      commutes' := fun r => (TrivSqZeroExt.map f.hom).commutes (algebraMap k K r) }
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    DFunLike.congr_fun (TrivSqZeroExt.map_id (R' := K)) x)
  map_comp f g := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    DFunLike.congr_fun (TrivSqZeroExt.map_comp_map f.hom g.hom) x)

/-- The constant simplicial algebra. -/
abbrev constantSimplicialAlgebra : SimplicialObject (CommAlgCat.{u} k) :=
  (Functor.const SimplexCategoryᵒᵖ).obj K

/-- The augmentation of the square-zero extensions. -/
def squareZeroFst : squareZeroOfModule K ⟶ (Functor.const _).obj K where
  app M := CommAlgCat.ofHom
      { (TrivSqZeroExt.fstHom K K M).toRingHom with commutes' := fun _ => rfl }
  naturality _ _ _ := by
    ext x
    exact TrivSqZeroExt.fst_map _ x

/-- The augmentation `K ⊕ M ⟶ K`, natural in the simplicial module `M`. -/
def simplicialAugmentation :
    (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K) ⟶
      (Functor.const (SimplicialObject (ModuleCat.{u} K))).obj (constantSimplicialAlgebra K) where
  app M := Functor.whiskerLeft M (squareZeroFst K)
  naturality M N f := by
    apply NatTrans.ext
    funext d
    exact (squareZeroFst K).naturality (f.app d)

/-- The map that takes a simplicial module `M` to the edge `K ⊕ M ⟶ K` of animated algebras. -/
def augmentations :
    (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k) :=
  MonoidalClosed.curry ((β_ _ _).hom ≫ InfinityCat.nerveHomotopy (simplicialAugmentation K) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k)

/-- The natural numbers among the integers, as degrees of chain complexes. -/
def natDegrees : ComplexShape.Embedding (ComplexShape.down ℕ) (ComplexShape.down ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun n => (n : ℤ)) Int.ofNat_injective (fun m n => by
    simp only [ComplexShape.down_Rel]
    omega)

/-- The normalised chain complex of a simplicial module, in all integer degrees. -/
def normalisedChains : SimplicialObject (ModuleCat.{u} K) ⥤ ChainComplex (ModuleCat.{u} K) ℤ :=
  AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K) ⋙
    natDegrees.extendFunctor (ModuleCat.{u} K)

/-- The map from simplicial modules to the differential graded nerve of complexes. -/
def simplicialModulesToComplexes :
    (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) ⟶
      InfinityCat.dgNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ) :=
  nerveMap (normalisedChains K ⋙ EnrichedDGCategory.chainMapCycles (ModuleCat.{u} K)) ≫
    InfinityCat.nerveToDGNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)

variable {K}

/-- A complex, as a vertex of the differential graded nerve of complexes. -/
def complexVertex (L : ChainComplex (ModuleCat.{u} K) ℤ) :
    (InfinityCat.dgNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1}) _⦋0⦌ :=
  (InfinityCat.nerveToDGNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)).app _
    (ComposableArrows.mk₀ ((EnrichedDGCategory.chainMapCycles (ModuleCat.{u} K)).obj L))

/-- The maps out of the complex `L` into the normalised chains of simplicial modules: over a chain
of simplicial modules, the simplices of one dimension more that start at `L` and go on along their
normalised chains. -/
abbrev mapsFrom (L : ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1} :=
  Limits.pullback (InfinityCat.underVertex.forget (complexVertex L))
    (simplicialModulesToComplexes K)

/-- The simplicial module of a map out of `L`. -/
abbrev mapsFrom.proj (L : ChainComplex (ModuleCat.{u} K) ℤ) :
    mapsFrom L ⟶ nerve (SimplicialObject (ModuleCat.{u} K)) :=
  Limits.pullback.snd _ _

namespace Prestack

variable (Y : Prestack k) (σ : Y.points _⦋0⦌) (K)

/-- The deformations of `σ`: the edges of points of `Y` that lie over augmentations `K ⊕ M ⟶ K`
and end at `σ`. -/
def deformations :
    (Limits.pullback ((ihom (Δ[1] : SSet.{u + 1})).map Y.proj) (augmentations K) :
      SSet.{u + 1}).Subcomplex :=
  (Subcomplex.ofSimplex σ).preimage
    (Limits.pullback.fst _ _ ≫
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫
        (ihom.ev (Δ[1] : SSet.{u + 1})).app Y.points)

/-- The simplicial module of a deformation. -/
abbrev deformations.proj :
    (deformations K Y σ : SSet.{u + 1}) ⟶ nerve (SimplicialObject (ModuleCat.{u} K)) :=
  (deformations K Y σ).ι ≫ Limits.pullback.snd _ _

/-- The complex `L` of `K`-modules is the *cotangent space* of `Y` at the point `σ` over the
algebra `K`: it is a complex of projective modules, bounded below, and it corepresents
`M ↦ Y(K ⊕ M) ×_{Y(K)} {σ}` on connective modules. The ground ring `k` is any commutative ring,
where the source has a field of characteristic zero.

See more: arinkin-gaitsgory-singular-support p.130
Convention: S = Spec K is classical. L is a bounded below chain complex of projectives, so maps out in the dg nerve are derived; the bound k is existential. Connective objects are simplicial modules, not localised: both sides are left fibrations over them, equivalence over them is one of functors. -/
def IsCotangentSpace (L : ChainComplex (ModuleCat.{u} K) ℤ) : Prop :=
  Y.proj.app _ σ = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (constantSimplicialAlgebra K)) ∧
    (∀ i, Projective (L.X i)) ∧ (∃ n : ℤ, ∀ i < n, Limits.IsZero (L.X i)) ∧
      ∃ e : (deformations K Y σ : SSet.{u + 1}) ⟶ mapsFrom L,
        InfinityCat.IsEquivalenceOver (deformations.proj K Y σ) (mapsFrom.proj L) e

end Prestack

end DerivedGeometry

end
