import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.Geometry.Manifold.Analytic.Subanalytic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor


universe w v v₁ u₁ u

open CategoryTheory Limits Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Type w} [CommRing R]
  [HasWeakSheafify J (ModuleCat.{v} R)]

def IsLocallyConstantFinite (F : Sheaf J (ModuleCat.{v} R)) : Prop :=
  ∀ U : C, ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
    ∃ M : ModuleCat.{v} R, Module.Finite R M ∧
      Nonempty (F.over V ≅ ((constantSheaf J (ModuleCat.{v} R)).obj M).over V)

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
def IsEtaleInverseImage {Z : Scheme.{u}} (i : Z ⟶ X)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} R))
    (η : F.obj ⟶ (MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale : MorphismProperty
      Scheme.{u}) ⊤ i : X.Etale ⥤ Z.Etale).op ⋙ G.obj) : Prop :=
  ∀ H : Sheaf Z.smallEtaleTopology (ModuleCat.{u} R),
    Function.Bijective fun g : G ⟶ H => η ≫ Functor.whiskerLeft _ g.hom

variable (X) in
structure EtaleStratification where
  ι : Type
  finite : Finite ι
  stratum : ι → Scheme.{u}
  incl : ∀ t, stratum t ⟶ X
  isImmersion : ∀ t, IsImmersion (incl t)
  pairwise_disjoint : Pairwise fun s t => Disjoint (range (incl s)) (range (incl t))
  iUnion_eq : ⋃ t, range (incl t) = univ

def IsEtaleConstructible (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) : Prop :=
  ∃ S : EtaleStratification X, ∀ t,
    ∃ (G : Sheaf (S.stratum t).smallEtaleTopology (ModuleCat.{u} R)) (η : _),
      IsEtaleInverseImage (S.incl t) F G η ∧ G.IsLocallyConstantFinite

end AlgebraicGeometry.Scheme

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) (R : Type w) [CommRing R]

structure AdicSheaf (π : R) where
  level : ℕ → Sheaf J (ModuleCat.{w} R)
  transition : ∀ n, level (n + 1) ⟶ level n
  w : ∀ n, ObjectProperty.homMk (π ^ (n + 1) • 𝟙 (level (n + 1)).obj) ≫ transition n = 0
  isCokernel : ∀ n, IsColimit (CokernelCofork.ofπ (transition n) (w n))

variable {J R} {π : R}

def AdicSheaf.IsLisse [HasWeakSheafify J (ModuleCat.{w} R)] (F : AdicSheaf J R π) : Prop :=
  ∀ n, (F.level n).IsLocallyConstantFinite

def AdicSheaf.IsEtaleConstructible {X : AlgebraicGeometry.Scheme.{u}} {R : Type u} [CommRing R]
    {π : R} (F : AdicSheaf X.smallEtaleTopology R π) : Prop :=
  ∀ n, AlgebraicGeometry.Scheme.IsEtaleConstructible (F.level n)

end CategoryTheory

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]

variable {M} in
def IsWhitneyRegular (Xi Xj : Set M) : Prop :=
  ∀ y ∈ Xj, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Xi, ∀ y' ∈ Xj,
    x ∈ (extChartAt I y).source → y' ∈ (extChartAt I y).source →
    dist (extChartAt I y x) (extChartAt I y y) < δ →
    dist (extChartAt I y y') (extChartAt I y y) < δ → extChartAt I y x ≠ extChartAt I y y' →
    Metric.infDist
      (‖extChartAt I y x - extChartAt I y y'‖⁻¹ • (extChartAt I y x - extChartAt I y y'))
      (tangentConeAt ℝ (extChartAt I y '' ((extChartAt I y).source ∩ Xi))
        (extChartAt I y x)) < ε

structure WhitneyStratification where
  ι : Type u
  stratum : ι → Set M
  pairwise_disjoint : Pairwise fun i j => Disjoint (stratum i) (stratum j)
  iUnion_eq : ⋃ i, stratum i = univ
  locallyFinite : LocallyFinite stratum
  isSubanalytic : ∀ i, IsSubanalytic I (stratum i)
  isSubmanifold : ∀ i, ∀ x ∈ stratum i, ∃ U ∈ nhds (extChartAt I x x), ∃ (F : Type u)
    (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (g : E → F), ContDiffOn ℝ 1 g U ∧
    Function.Surjective (fderiv ℝ g (extChartAt I x x)) ∧
    extChartAt I x '' ((extChartAt I x).source ∩ stratum i) ∩ U =
      g ⁻¹' {g (extChartAt I x x)} ∩ U
  frontier : ∀ i j, (stratum j ∩ closure (stratum i)).Nonempty →
    stratum j ⊆ closure (stratum i)
  whitneyB : ∀ i j, IsWhitneyRegular I (stratum i) (stratum j)

variable {I M} in
def TopCat.Sheaf.IsWhitneyConstructible {k : Type u} [Field k]
    (F : (TopCat.of M).Sheaf (ModuleCat.{u} k)) : Prop :=
  ∃ S : WhitneyStratification I M, ∀ i, F.IsLocalSystemOn (S.stratum i)

namespace AlgebraicGeometry.Scheme

variable {Y : Scheme.{0}} (s : Y ⟶ Spec (.of ℂ)) (k : Type) [Field k]
  [HasDerivedCategory.{w} ((TopCat.of (ComplexPoints Y s)).Sheaf (ModuleCat.{0} k))]

def boundedConstructibleComplexes :
    ObjectProperty (DerivedCategory ((TopCat.of (ComplexPoints Y s)).Sheaf (ModuleCat.{0} k))) :=
  fun K => DerivedCategory.TStructure.t.bounded K ∧
    ∃ L, Nonempty (DerivedCategory.Q.obj L ≅ K) ∧ HasConstructibleCohomology s L

abbrev ConstructibleDerivedCategory :=
  (boundedConstructibleComplexes s k).FullSubcategory

variable {R : Type u} [CommRing R]

variable {X S : Scheme.{u}} (s : X ⟶ S) (R) in
/-- A pair `(T, L)` on the scheme `X` over `S`: a finite partition `T` of `X` into connected strata
that are smooth over `S`, the closure of each being a union of strata, and for every stratum a
finite family `L` of étale sheaves of `R`-modules which are locally constant of finite type and
simple among such sheaves. These are the data of BBD 6.1.8; a pair that also satisfies the condition
(c) of BBD 2.2.10 is an `EtaleConstructibilityDatum`. -/
structure EtaleConstructibilityPair extends EtaleStratification X where
  smooth : ∀ t, Smooth (incl t ≫ s)
  connected : ∀ t, ConnectedSpace (stratum t)
  frontier : ∀ t, ∃ U : Set ι, closure (range (incl t)) = ⋃ t' ∈ U, range (incl t')
  /-- The names of the sheaves of a stratum. -/
  L : ι → Type
  finite_L : ∀ t, Finite (L t)
  /-- The sheaves of a stratum. -/
  sheaf : ∀ t, L t → Sheaf (stratum t).smallEtaleTopology (ModuleCat.{u} R)
  isLocallyConstant : ∀ t l, (sheaf t l).IsLocallyConstantFinite
  simple : ∀ t l, Simple (C := ObjectProperty.FullSubcategory
    fun G : Sheaf (stratum t).smallEtaleTopology (ModuleCat.{u} R) => G.IsLocallyConstantFinite)
      ⟨sheaf t l, isLocallyConstant t l⟩

/-- A sheaf is `(T, L)`-constructible if its restriction to every stratum is locally constant and a
finite iterated extension of sheaves in `L` (BBD 2.2.10). -/
def EtaleConstructibilityPair.IsConstructible {X S : Scheme.{u}} {s : X ⟶ S}
    (T : EtaleConstructibilityPair R s) (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    Prop :=
  ∀ t, ∃ (G : Sheaf (T.stratum t).smallEtaleTopology (ModuleCat.{u} R)) (η : _),
    IsEtaleInverseImage (T.incl t) F G η ∧ G.IsLocallyConstantFinite ∧
      ObjectProperty.IsIteratedExtension (fun G' => ∃ l, Nonempty (G' ≅ T.sheaf t l)) G

set_option backward.isDefEq.respectTransparency.types false in
variable (R) in
/-- The direct image `j_* P` of a presheaf of `R`-modules on the small étale site of `Z`, whose
sections over `V` are those of `P` over `V ×_X Z`. -/
def etalePresheafDirectImage {Z X : Scheme.{u}} (j : Z ⟶ X) :
    (Z.Etaleᵒᵖ ⥤ ModuleCat.{u} R) ⥤ (X.Etaleᵒᵖ ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringLeft _ _ _).obj (MorphismProperty.Over.pullback
    (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) ⊤ j : X.Etale ⥤ Z.Etale).op

instance {Z X : Scheme.{u}} (j : Z ⟶ X) : (etalePresheafDirectImage R j).Additive where

variable (R) in
/-- The direct image `j_*` of étale sheaves of `R`-modules. The direct image presheaf of a sheaf is a
sheaf, so the sheafification changes nothing. -/
abbrev etaleModuleDirectImage {Z X : Scheme.{u}} (j : Z ⟶ X) :
    Sheaf Z.smallEtaleTopology (ModuleCat.{u} R) ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u} R) :=
  sheafToPresheaf _ _ ⋙ etalePresheafDirectImage R j ⋙ presheafToSheaf _ _

variable {X S : Scheme.{u}} (s : X ⟶ S) (R) in
/-- A pair `(T, L)` on `X` that satisfies the condition (c) of BBD 2.2.10: for the inclusion `j` of
a stratum and a sheaf `F` in `L` on it, the higher direct images `Rⁿ j_* F` are
`(T, L)`-constructible. -/
structure EtaleConstructibilityDatum extends EtaleConstructibilityPair R s where
  isConstructible_rightDerived (t : ι) (l : L t) (n : ℕ) :
    toEtaleConstructibilityPair.IsConstructible
      (((etaleModuleDirectImage R (incl t)).rightDerived n).obj (sheaf t l))

/-- The bounded complexes of étale sheaves of `R`-modules on `X` whose cohomology sheaves are
`(T, L)`-constructible: along every stratum they are locally constant and iterated extensions of the
sheaves that `L` names there.  For `R = ℤ/ℓ` and `X` of finite type over a field these are the
objects of `D^b_{T,L}(X, ℤ/ℓ)`.

See more: bbd-faisceaux-pervers p.71 -/
def stratifiedConstructibleComplexes {X S : Scheme.{u}} {s : X ⟶ S}
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))]
    (T : EtaleConstructibilityPair R s) :
    ObjectProperty (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))) :=
  fun K => DerivedCategory.TStructure.t.bounded K ∧
    ∀ i : ℤ, T.IsConstructible ((DerivedCategory.homologyFunctor _ i).obj K)

/-- The category `D^b_{T,L}(X, R)` of the bounded complexes of étale sheaves of `R`-modules with
`(T, L)`-constructible cohomology sheaves. -/
abbrev StratifiedConstructibleDerivedCategory {X S : Scheme.{u}} {s : X ⟶ S}
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))]
    (T : EtaleConstructibilityPair R s) :=
  (stratifiedConstructibleComplexes T).FullSubcategory

end AlgebraicGeometry.Scheme
