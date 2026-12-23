import Canon.AlgebraicGeometry.Prestack.DeformationTheory.SplitExtension
import Canon.AlgebraicGeometry.Prestack.FormalCompletion
import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare
import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.CotangentSpace
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.FoundationalLemmas.Spectrification.FinalSquare
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# Deformation theory of prestacks

Let `Y` be a prestack over a commutative ring `k`, a functor from animated `k`-algebras to spaces,
and let `y` be a point of `Y` over an animated algebra `B`.  The deformations of `y` along the split
square-zero extensions `B ⊕ M`, for connective `B`-modules `M`, are the values of a functor to
spaces, given by its left fibration over the modules.  A cotangent space of `Y` at `y` corepresents
this functor.  `Y` has a cotangent complex when it has cotangent spaces that are compatible with
base change, and it is infinitesimally cohesive when its points over an arbitrary square-zero
extension `B ×_{B ⊕ I[1]} B` are the fibre product of its points over the three algebras.

Tangent complexes, quasi-smooth derived schemes and quasi-smooth stacks are the notions
`DerivedGeometry.Prestack.IsTangentComplex`, `DerivedGeometry.Prestack.IsQuasiSmooth` and
`DerivedGeometry.Prestack.IsQuasiSmoothStack`.

## Main definitions

* `ComplementaryLemmas.DeformationTheory.deformationsAt Y y`: the deformations of a point.
* `ComplementaryLemmas.DeformationTheory.HasCotangentComplex Y n`,
  `ComplementaryLemmas.DeformationTheory.HasProCotangentComplex Y n`: `(-n)`-connective cotangent and
  pro-cotangent complexes.
* `ComplementaryLemmas.DeformationTheory.SquareZeroExtension B`: square-zero extensions of an algebra.
* `ComplementaryLemmas.DeformationTheory.IsInfinitesimallyCohesive Y`.
* `ComplementaryLemmas.DeformationTheory.HasDeformationTheory Y n`,
  `ComplementaryLemmas.DeformationTheory.HasCorepresentableDeformationTheory Y n`.
* `ComplementaryLemmas.DeformationTheory.HasCotangentAmplitude Y n`: the cotangent spaces at the points
  with values in fields lie in cohomological degrees `-n` to `0`.
* `ComplementaryLemmas.DeformationTheory.loopSpace z`: the derived inertia `pt ×_Y pt` at a point `z`.
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

open Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed DerivedGeometry SSet

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-! ### Deformations of a point -/

/-- The deformations of the points of `Y` along split square-zero extensions: the edges of points
of `Y`, from a point over `B ⊕ M` to its image over `B`, that lie over the augmentation of a pair
`(B, M)`. -/
abbrev deformations : SSet.{u + 1} :=
  pullback ((ihom (Δ[1] : SSet.{u + 1})).map Y.proj) (augmentation k)

/-- The pair `(B, M)` of a deformation. -/
abbrev deformations.pair : deformations Y ⟶ animatedModules k :=
  pullback.snd _ _

/-- The point over `B` that is deformed. -/
abbrev deformations.point : deformations Y ⟶ Y.points :=
  pullback.fst _ _ ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 1)

/-- The deformed point lies over the algebra of the pair. -/
theorem deformations.point_proj :
    deformations.point Y ≫ Y.proj = deformations.pair Y ≫ animatedModules.toAlgebra k := by
  rw [← augmentation_target, ← pullback.condition_assoc, Category.assoc]
  exact congrArg (pullback.fst _ _ ≫ ·) (ihom_map_comp_lift_const_ev _ _).symm

/-- The deformations of the point `y` of `Y` over `B`: over a connective `B`-module `M` lies the
space `Y(B ⊕ M) ×_{Y(B)} {y}`, the fibre of a map of spaces.  With its projection
`deformationsAt.module` this is the left fibration of the functor
`M ↦ Y(B ⊕ M) ×_{Y(B)} {y}` to spaces.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §B.2.2, (B.1).
Catalogue: rt-con-deformation-functor-point-maps. -/
abbrev deformationsAt (y : Y.points _⦋0⦌) : SSet.{u + 1} :=
  InfinityCat.fibre (deformations.point Y) y

/-- The module of a deformation of `y`. -/
def deformationsAt.module (y : Y.points _⦋0⦌) :
    deformationsAt Y y ⟶ (modulesOver (Y.proj.app _ y) : SSet.{u + 1}) :=
  Subcomplex.lift ((InfinityCat.fibre (deformations.point Y) y).ι ≫ deformations.pair Y)
    (InfinityCat.range_le_fibre _ _ _ (by
      rw [Category.assoc, ← deformations.point_proj, ← Category.assoc, InfinityCat.fibre_ι_comp,
        const_comp]))

/-! ### Cotangent spaces -/

section

variable {C : SSet.{u + 1}}

/-- A functor to spaces on `C`, given by its left fibration `W`, is *corepresentable* if `W` has an
initial object: the object of `C` below it corepresents the functor. -/
def IsCorepresentable (W : Over C) : Prop :=
  ∃ v : W.left _⦋0⦌, InfinityCat.IsStronglyInitial v

/-- A functor to spaces on `C`, given by its left fibration `W`, is *pro-corepresentable* if it is
the colimit of the functors corepresented by the objects of a small cofiltered diagram `T`: the left
fibration `W` is freely generated by `T`.  The pro-object is `T`. -/
def IsProCorepresentable (W : Over C) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J)
    (T : nerve (AsSmall.{u + 1} J) ⟶ C) (η : Over.mk T ⟶ W), IsUniversalMapTo ⊤ η

variable (C) in
/-- `S` is an `n`-fold suspension functor `M ↦ M[n]` of `C`: the identity for `n = 0`, and otherwise
an `(n - 1)`-fold suspension functor followed by a suspension functor, which takes an object to the
last corner of a suspension square on it. -/
def IsIteratedSuspension (n : ℕ) (S : C ⟶ C) : Prop :=
  match n with
  | 0 => S = 𝟙 C
  | n + 1 => ∃ (S' : C ⟶ C) (s : C ⟶ (suspensionDiagrams C : SSet.{u + 1})),
      IsIteratedSuspension n S' ∧
        s ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0) = 𝟙 C ∧
          S = S' ≫ s ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1)

/-- The functor `W` is `M ↦ V(M[n])` for a functor `V` to spaces with the property `P`.  If `V` is
corepresented by `L`, then `W` is corepresented by `L[-n]` in the sense that
`W(M) = Map(L, M[n])`. -/
def IsDesuspension (P : Over C → Prop) (n : ℕ) (W : Over C) : Prop :=
  ∃ S, IsIteratedSuspension C n S ∧ ∃ V : Over C, leftFibrations V.hom ∧ P V ∧
    ∃ e : W.left ⟶ pullback V.hom S, InfinityCat.IsEquivalenceOver W.hom (pullback.snd V.hom S) e

end

/-- `Y` has *`(-n)`-connective cotangent spaces*: for each point `y` over an algebra `B` the functor
`M ↦ Y(B ⊕ M) ×_{Y(B)} {y}` on connective `B`-modules is corepresented by a `B`-module `T` that is
zero in cohomological degrees above `n`.  Such a `T` is given by the connective module `T[n]`, and
maps `T ⟶ M` by maps `T[n] ⟶ M[n]`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, Definition B.2.3.
Catalogue: rt-def-cotangent-complex. -/
def HasCotangentSpaces (n : ℕ) : Prop :=
  ∀ y : Y.points _⦋0⦌, IsDesuspension IsCorepresentable n (Over.mk (deformationsAt.module Y y))

/-- `Y` has *`(-n)`-connective pro-cotangent spaces*: as `HasCotangentSpaces`, with a pro-object `T`
of modules that are zero in cohomological degrees above `n`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, Definition B.2.3.
Catalogue: rt-def-cotangent-complex. -/
def HasProCotangentSpaces (n : ℕ) : Prop :=
  ∀ y : Y.points _⦋0⦌, IsDesuspension IsProCorepresentable n (Over.mk (deformationsAt.module Y y))

/-! ### Cotangent complexes -/

/-- `Y` takes the square `s` of animated algebras to a pullback square of spaces: its points over
the first algebra are the fibre product of its points over the three others. -/
def TakesToPullback (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k) : Prop :=
  IsLocalAlong (Over.homMk FoundationalLemmas.Spectrification.squareCospan.ι rfl :
    Over.mk (FoundationalLemmas.Spectrification.squareCospan.ι ≫ s) ⟶ Over.mk s) Y.obj

/-- The deformations of points of `Y` are *compatible with base change*.  Let `f : B ⟶ B'` be a map
of animated algebras, `M'` a connective `B'`-module and `M` the same module over `B`, given by a
Cartesian edge `(B, M) ⟶ (B', M')`.  Then `Y` takes the square of `B ⊕ M ⟶ B' ⊕ M'` over `f` to a
pullback: the deformations of a point `y` over `B` along `M` are those of its image `y'` over `B'`
along `M'`.  If the deformations of `y` and `y'` are corepresented by `T` and `T'`, this says that
the map `T' ⟶ f^* T` is an isomorphism, since maps `f^* T ⟶ M'` are maps `T ⟶ M`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §B.2.4, (B.2). -/
def HasBaseChange : Prop :=
  ∀ e : (animatedModules k) _⦋1⦌, IsCartesianEdge (animatedModules.toAlgebra k) e →
    TakesToPullback Y (uncurry (yonedaEquiv.symm e ≫ augmentation k))

/-- `Y` has a *`(-n)`-connective cotangent complex*: it has `(-n)`-connective cotangent spaces, and
they are compatible with base change.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, Definition B.2.5.
Catalogue: rt-def-cotangent-complex. -/
def HasCotangentComplex (n : ℕ) : Prop :=
  HasCotangentSpaces Y n ∧ HasBaseChange Y

/-- `Y` has a *`(-n)`-connective pro-cotangent complex*: it has `(-n)`-connective pro-cotangent
spaces, and they are compatible with base change.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, Definition B.2.5.
Catalogue: rt-def-cotangent-complex. -/
def HasProCotangentComplex (n : ℕ) : Prop :=
  HasProCotangentSpaces Y n ∧ HasBaseChange Y

/-! ### Square-zero extensions and deformation theory -/

/-- A *square-zero extension* of an animated algebra `B` by a connective `B`-module `I`: a map
`γ : B ⟶ B ⊕ I[1]` of algebras over `B`, which is the same as a map from the cotangent complex of
`B` to `I[1]`, and a pullback square of algebras

```
  B' ⟶ B
  ↓     ↓ γ
  B  ⟶ B ⊕ I[1]
```

whose lower map is the zero section.  The extension is the algebra `B'` with its map to `B`.  The
module `I` is given by `I[1]`, which is any connective module without components.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §B.2.8, (B.3).
Catalogue: rt-con-obstruction-map-general-square-zero-extensions. -/
structure SquareZeroExtension (B : (animatedAlgebras k) _⦋0⦌) where
  /-- The module `I[1]`. -/
  shiftedIdeal : (modulesOver B : SSet.{u + 1}) _⦋0⦌
  /-- `π₀` of the module `I[1]` is zero. -/
  subsingleton_components :
    Subsingleton ((animatedModules.components shiftedIdeal.1).obj (op ⟨⟨0⟩, 1⟩))
  /-- The triangle `B ⟶ B ⊕ I[1] ⟶ B` of `γ`. -/
  derivation : (animatedAlgebras k) _⦋2⦌
  /-- The second map of the triangle is the augmentation. -/
  derivation_augmentation : yonedaEquiv.symm ((animatedAlgebras k).δ 0 derivation) =
    homOfVertex ((augmentation k).app _ shiftedIdeal.1)
  /-- The composite of the triangle is the identity. -/
  derivation_comp : (animatedAlgebras k).δ 1 derivation = (animatedAlgebras k).σ 0 B
  /-- The pullback square. -/
  square : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k
  /-- Its right map is `γ`. -/
  square_derivation : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ square =
    yonedaEquiv.symm ((animatedAlgebras k).δ 2 derivation)
  /-- Its lower map is the zero section. -/
  square_zeroSection : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ square =
    homOfVertex ((zeroSection k).app _ shiftedIdeal.1)
  isPullbackSquare : IsPullbackSquare ((unitSquareTriangle 0 1).map square)
    ((unitSquareTriangle 1 0).map square)

/-- `Y` is *infinitesimally cohesive*: for every square-zero extension `B' = B ×_{B ⊕ I[1]} B` the
points of `Y` over `B'` are the fibre product of those over the three other algebras.  So a point
over `B'` is a point `y` over `B` with a path, among the deformations of `y` along `I[1]`, from the
one given by `γ` to the trivial one.  If `Y` has a cotangent space `T` at `y`, such a path is a null
homotopy of `T ⟶ T^*(B) ⟶ I[1]`, that is an extension of `T^*(B) ⟶ I[1]` to the cone of
`T ⟶ T^*(B)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, Definition B.2.9.
Catalogue: rt-def-infinitesimally-cohesive. -/
def IsInfinitesimallyCohesive : Prop :=
  ∀ (B : (animatedAlgebras k) _⦋0⦌) (E : SquareZeroExtension B), TakesToPullback Y E.square

/-- `Y` has a *`(-n)`-connective deformation theory*: it is convergent, has a `(-n)`-connective
pro-cotangent complex and is infinitesimally cohesive.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, Definition B.2.12.
Catalogue: rt-def-connective-deformation-theory. -/
def HasDeformationTheory (n : ℕ) : Prop :=
  Y.IsConvergent ∧ HasProCotangentComplex Y n ∧ IsInfinitesimallyCohesive Y

/-- `Y` has a *corepresentable `(-n)`-connective deformation theory*: it is convergent, has a
`(-n)`-connective cotangent complex and is infinitesimally cohesive.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, Definition B.2.12.
Catalogue: rt-def-connective-deformation-theory. -/
def HasCorepresentableDeformationTheory (n : ℕ) : Prop :=
  Y.IsConvergent ∧ HasCotangentComplex Y n ∧ IsInfinitesimallyCohesive Y

/-! ### Cotangent spaces at points with values in fields -/

/-- At every point of `Y` with values in a field `K` over `k` there is a cotangent space, and its
cohomology is zero outside the degrees `-n` to `0`.
See more: AGKRRV, The stack of local systems with restricted variation, §21.1.1. -/
def HasCotangentAmplitude (n : ℕ) : Prop :=
  ∀ K : CommAlgCat.{u} k, IsField K → ∀ σ : Y.points _⦋0⦌,
    Y.proj.app _ σ = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (constantSimplicialAlgebra K)) →
    ∃ L : ChainComplex (ModuleCat.{u} K) ℤ, Prestack.IsCotangentSpace K Y σ L ∧
      ∀ i : ℤ, i ∉ Set.Icc 0 (n : ℤ) → IsZero (L.homology i)

/-- `Y` is *quasi-quasi-smooth*: it has a smooth cover by a derived affine scheme whose cotangent
spaces lie in cohomological degrees `-2` to `0`.
See more: AGKRRV, The stack of local systems with restricted variation, §24.5.1, unnumbered.
Catalogue: rt-def-quasi-quasi-smooth-stack. -/
def IsQuasiQuasiSmooth : Prop :=
  ∃ y : Y.points _⦋0⦌, Prestack.IsSmoothAtlas Y (fun _ : PUnit.{u + 2} => y) ∧
    HasCotangentAmplitude (Prestack.Spec (Y.proj.app _ y)) 2

variable {Y}

/-- The derived loop space, or derived inertia group, `pt ×_Y pt` of `Y` at the point `z`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §13.2.1, unnumbered.
Catalogue: rt-def-derived-loop-space. -/
def loopSpace (z : Prestack.point k ⟶ Y) : Prestack k :=
  Prestack.fibreProduct z z

end ComplementaryLemmas.DeformationTheory

end

namespace AlgebraicGeometry

/-- The formal neighbourhood `(X ×_S ⋯ ×_S X)^` (`n` factors) of the diagonal copy of `X`: the
formal completion of the `n`-fold fibre product along the diagonal, as a prestack.
See more: Simpson, Moduli of representations of the fundamental group II, §8, unnumbered.
Catalogue: rt-con-formal-neighborhood-diagonal. -/
noncomputable def formalNeighborhoodDiagonal {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) :
    Subfunctor (AffineScheme.forgetToScheme.op ⋙
      yoneda.obj (widePullback S (fun _ : Fin n => X) fun _ => f)) :=
  AffineScheme.formalCompletion (Functor.whiskerLeft AffineScheme.forgetToScheme.op
    (yoneda.map (WidePullback.lift f (fun _ => 𝟙 X) fun _ => Category.id_comp f)))

/-- The projection `p_j : (X ×_S ⋯ ×_S X)^ → X` to the `j`-th factor.
See more: Simpson, Moduli of representations of the fundamental group II, §8, unnumbered.
Catalogue: rt-con-formal-neighborhood-diagonal. -/
noncomputable def formalNeighborhoodDiagonal.proj {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    (j : Fin n) : (formalNeighborhoodDiagonal f n).toFunctor ⟶
      AffineScheme.forgetToScheme.op ⋙ yoneda.obj X :=
  Subfunctor.ι _ ≫ Functor.whiskerLeft _ (yoneda.map (WidePullback.π (fun _ : Fin n => f) j))

end AlgebraicGeometry

/-- The grading placing `V` in cohomological degree `2`: degree `2m` is `V^m`, odd `0`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction, p. 7.
Catalogue: rt-def-differential-graded-algebras-sym-u. -/
def Submodule.doubledGrading {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (V : Submodule R A) (n : ℕ) : Submodule R A :=
  if Even n then V ^ (n / 2) else ⊥

/-- `Sym^[](ǧ)`: `Sym(ǧ)` with zero differential, `ǧ` in cohomological degree `2`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction, p. 7.
Catalogue: rt-def-differential-graded-algebras-sym-u. -/
def SymmetricAlgebra.dgGrading (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] (n : ℕ) :
    Submodule R (SymmetricAlgebra R L) :=
  (LinearMap.range (SymmetricAlgebra.ι R L)).doubledGrading n

/-- The relations of `U_ℏ(ǧ)` on `T(R ⊕ ǧ)`, `ℏ = (1, 0)`: `ℏ` central, `xy - yx = ℏ [x, y]`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction, p. 7.
Catalogue: rt-def-differential-graded-algebras-sym-u. -/
inductive UniversalEnvelopingAlgebra.AsymptoticRel (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] : TensorAlgebra R (R × L) → TensorAlgebra R (R × L) → Prop
  | central (x : L) : AsymptoticRel R L (TensorAlgebra.ι R (1, 0) * TensorAlgebra.ι R (0, x))
      (TensorAlgebra.ι R (0, x) * TensorAlgebra.ι R (1, 0))
  | bracket (x y : L) : AsymptoticRel R L (TensorAlgebra.ι R (0, x) * TensorAlgebra.ι R (0, y))
      (TensorAlgebra.ι R (0, y) * TensorAlgebra.ι R (0, x) +
        TensorAlgebra.ι R (1, 0) * TensorAlgebra.ι R (0, ⁅x, y⁆))

/-- `U_ℏ^[](ǧ)`: `U_ℏ(ǧ)` with zero differential, `ǧ` and `ℏ` in cohomological degree `2`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction, p. 7.
Catalogue: rt-def-differential-graded-algebras-sym-u. -/
def UniversalEnvelopingAlgebra.asymptoticDGGrading (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] (n : ℕ) : Submodule R (RingQuot (AsymptoticRel R L)) :=
  (LinearMap.range ((RingQuot.mkAlgHom R (AsymptoticRel R L)).toLinearMap ∘ₗ
    TensorAlgebra.ι R)).doubledGrading n
