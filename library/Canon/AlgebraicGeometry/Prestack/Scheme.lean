import Canon.AlgebraicGeometry.Prestack.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.RingTheory.RingHom.Flat

/-!
# Flat maps and stacks over a model of connective commutative algebras

Over a model of the connective commutative algebras over a field this file has the flat maps of
affine schemes, those of them that are flat and of finite presentation, smooth, étale or a disjoint
union of open embeddings, and the stacks for the étale topology.  The prestacks here have sets of
points.  Schemes, quasi-affine schemes and schematic maps are in
`Canon.AlgebraicGeometry.Prestack.SeparatedScheme`, and affine maps in
`Canon.DerivedGeometry.AffineMorphism`, over the derived prestacks with spaces of points.
-/

universe u

open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace AlgebraicGeometry.ConnectiveCommAlgebraModel

/-- The map `R' ⊗[R] N → N'` that a semilinear map `g : N → N'` induces. -/
def baseChangeMap {R R' N N' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [AddCommGroup N]
    [Module R N] [AddCommGroup N'] [Module R' N'] (g : N →+ N')
    (hg : ∀ (r : R) (x : N), g (r • x) = algebraMap R R' r • g x) : R' ⊗[R] N →+ N' :=
  letI : Module R N' := Module.compHom N' (algebraMap R R')
  (TensorProduct.lift (LinearMap.mk₂ R (fun (r' : R') (x : N) => r' • g x)
    (fun _ _ _ => add_smul _ _ _)
    (fun c r' x => by
      show (c • r') • g x = algebraMap R R' c • r' • g x
      rw [Algebra.smul_def, mul_smul])
    (fun r' x y => by simp only [map_add, smul_add])
    (fun c r' x => by
      show r' • g (c • x) = algebraMap R R' c • r' • g x
      rw [hg, smul_comm]))).toAddMonoidHom

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- A map of algebras `A → B` is *flat* if it is so on `H⁰` and the cohomology of `B` in each
negative degree is the base change of that of `A`. -/
def IsFlatHom {A B : M.Alg} (f : A ⟶ B) : Prop :=
  letI := (M.H0.map f).right.hom.toAlgebra
  (M.H0.map f).right.hom.Flat ∧
    ∀ i : ℕ, Function.Bijective (baseChangeMap (R := (M.H0.obj A).right)
      (R' := (M.H0.obj B).right) (M.cohomologyMap f (i + 1)) (M.cohomologyMap_smul f (i + 1)))

/-- The flat maps of affine schemes whose map of classical schemes has the property `P`. -/
def flatWithClassical (P : MorphismProperty Scheme.{u}) : MorphismProperty M.AffineScheme :=
  fun _ _ f => M.IsFlatHom f.unop ∧ P (Spec.map (M.H0.map f.unop).right)

/-- The maps that are flat and locally of finite presentation. -/
def ppf : MorphismProperty M.AffineScheme := M.flatWithClassical @LocallyOfFinitePresentation

/-- The smooth maps. -/
def smooth : MorphismProperty M.AffineScheme := M.flatWithClassical @Smooth

/-- The étale maps. -/
def etale : MorphismProperty M.AffineScheme := M.flatWithClassical @Etale

/-- The maps that are open embeddings on each part of some disjoint open cover of their source. -/
def zariski : MorphismProperty M.AffineScheme := M.flatWithClassical fun X _ g =>
  ∃ s : Set X.Opens, s.PairwiseDisjoint id ∧ sSup s = ⊤ ∧ ∀ U ∈ s, IsOpenImmersion (U.ι ≫ g)

/-- The étale maps `f i` are jointly surjective on the classical schemes. -/
def IsEtaleCovering {S : M.AffineScheme} {ι : Type u} {Si : ι → M.AffineScheme}
    (f : ∀ i, Si i ⟶ S) : Prop :=
  (∀ i, M.etale (f i)) ∧ ∀ x : Spec (M.H0.obj S.unop).right,
    ∃ i, x ∈ Set.range (Spec.map (M.H0.map (f i).unop).right).base

/-- The prestack `Y` is a sheaf for the étale coverings. -/
def IsStack (Y : M.Alg ⥤ Type u) : Prop :=
  ∀ (S : M.AffineScheme) (ι : Type u) (Si : ι → M.AffineScheme) (f : ∀ i, Si i ⟶ S),
    M.IsEtaleCovering f → Presieve.IsSheafFor (unopUnop M.Alg ⋙ Y) (Presieve.ofArrows Si f)

end AlgebraicGeometry.ConnectiveCommAlgebraModel
