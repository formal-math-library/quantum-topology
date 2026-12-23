import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.DG.SingularityLocus
import Canon.DerivedGeometry.SmoothPoints
import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Coherent sheaves with prescribed singular support on a stack

The stack of singularities of a prestack `Y` is glued from the singularities of the affines smooth
over `Y`, and a support condition is a subset of it.  A quasi-coherent sheaf on `Y` is coherent with
that support when its restriction to each of these affines is.  The restrictions form a family of
infinity-categories over the affines smooth over `Y`; coCartesian sections of a fibrewise
Ind-completion of it are the ind-coherent sheaves with the prescribed support.

The affines smooth over `Y` are those of `smoothPoints`: all of them if `Y` is an Artin stack with
affine diagonal, which is the case that these definitions are made for.  If the diagonal is not
affine, the stack of singularities lacks points.

## Main definitions

* `DerivedGeometry.Prestack.Singularities Y`: the points of the stack of singularities.
* `DerivedGeometry.Prestack.SupportCondition Y`: the support conditions.
* `DerivedGeometry.Prestack.supportedCoherent Y N`: the coherent sheaves supported in `N`.
* `DerivedGeometry.Prestack.supportedModules Y N`: the family of coherent modules supported in
  `N` over the affines smooth over `Y`, with `supportedModulesProj Y N`.
* `DerivedGeometry.Prestack.supportedRestriction Y N`: restriction to that family.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The vertex `v` of the family of modules is a coherent module over `R` whose singular support
lies in `N`. -/
def IsCoherentWithSupport (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (N : Set (PrimeSpectrum (DG.SingularityRing R.1))) (v : (moduleFamily k) _⦋0⦌) : Prop :=
  haveI : Fact (IsSemifree (tupleOf v).alg.1) := ⟨(tupleOf v).alg.2⟩
  ∃ h : (tupleOf v).alg = R, ∀ a : Fin (tupleOf v).index.card,
    ((tupleOf v).obj a).toDGModule.IsCoherent ∧
      DG.singularSupport ((tupleOf v).obj a) ⊆ (h.symm ▸ N)

namespace Prestack

variable (Y : Prestack k)

/-- The singularities of the affine of a point `y` smooth over `Y`: the spectrum of its singularity
ring. -/
abbrev ChartSingularities (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : Type u :=
  PrimeSpectrum (DG.SingularityRing (algebraOf ((smoothPoints.algebra Y).app _ y)).1)

/-- Two points of the singularities of affines smooth over `Y` are *glued* if, along a smooth map
`Z' → Z` over `Y` between these affines, they are the images of one point of `Sing(Z)_{Z'}`: the
first under the projection to `Sing(Z)`, the second under the singular codifferential. -/
def IsGlued (a b : Σ y, ChartSingularities Y y) : Prop :=
  match a, b with
  | ⟨y, p⟩, ⟨y', q⟩ => ∃ (e : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ e.edge ∧ DG.LiesOver φ q p

/-- The points of the stack of singularities of `Y`, which is glued from the singularities of the
affines smooth over `Y`.

The affines used are those of `smoothPoints`, whose fibre products over `Y` with affines are affine.
Over an Artin stack with affine diagonal these are all affines smooth over it, as in the source.  If
the diagonal is not affine, points are missing: the two origins for the plane with doubled origin,
and all points for the classifying stack of an elliptic curve.

The steps of geometric Langlands do not depend on this: on the stacks there, these are the
singularities glued from all affines smooth over the stack
(`LanglandsSpectral.isFormedFromAllSmooth_localSystems`,
`LanglandsSpectral.isFormedFromAllSmooth_localSystems_parabolic`,
`DerivedGeometry.Prestack.isFormedFromAllSmooth_pathFibreProduct`). -/
def Singularities : Type (u + 1) :=
  Quot (IsGlued Y)

variable {Y} in
/-- The map to the singularities of `Y` from those of an affine smooth over `Y`. -/
def chartPoint (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (p : ChartSingularities Y y) :
    Singularities Y :=
  Quot.mk _ ⟨y, p⟩

/-- A *support condition* on a prestack `Y`: a subset of the stack of singularities of `Y`.  The
source has this stack for quasi-smooth Artin stacks over a field of characteristic zero.  Here it
has all its points if `Y` has affine diagonal.  If not, it lacks some or all of them, as
`Singularities` explains, and the support conditions are not those of the source.

See more: arinkin-gaitsgory-singular-support p.77
Convention: glued from the affines of `smoothPoints`: the source's for Artin stacks with affine diagonal alone. Any set of points is allowed, as in Ben-Zvi, Sakellaridis and Venkatesh, page 388; the source's are closed and conical (`IsConicalSupportCondition`). Y is any prestack, k any commutative ring. -/
@[ext]
structure SupportCondition where
  /-- The points of the subset. -/
  points : Set (Singularities Y)

namespace SupportCondition

variable {Y} {y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- The inverse image `N y` of a support condition `N` in the singularities of an affine smooth
over `Y`. -/
def onChart (N : SupportCondition Y) (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Set (ChartSingularities Y y) :=
  chartPoint y ⁻¹' N.points

instance : CoeFun (SupportCondition Y) fun _ => ∀ y, Set (ChartSingularities Y y) :=
  ⟨onChart⟩

instance : Top (SupportCondition Y) :=
  ⟨⟨Set.univ⟩⟩

/-- The union of the images of subsets of the singularities of the affines smooth over `Y`. -/
def ofCharts (S : ∀ y, Set (ChartSingularities Y y)) : SupportCondition Y :=
  ⟨⋃ y, chartPoint y '' S y⟩

/-- The subsets that a support condition cuts out on two affines correspond along smooth maps. -/
theorem mem_iff_of_liesOver (N : SupportCondition Y) (e : SSet.Edge y y')
    {φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1}
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ e.edge)
    {q : ChartSingularities Y y'} {p : ChartSingularities Y y} (h : DG.LiesOver φ q p) :
    q ∈ N y' ↔ p ∈ N y := by
  have hpq : chartPoint y p = chartPoint y' q := Quot.sound ⟨e, φ, hφ, h⟩
  exact iff_of_eq (congrArg (· ∈ N.points) hpq.symm)

/-- The subsets lie in those cut out by the union of their images. -/
theorem subset_ofCharts (S : ∀ y, Set (ChartSingularities Y y)) : S y ⊆ ofCharts S y :=
  fun p hp => Set.mem_iUnion.2 ⟨y, p, hp, rfl⟩

/-- Subsets that correspond along smooth maps are cut out by the union of their images. -/
theorem ofCharts_apply {S : ∀ y, Set (ChartSingularities Y y)}
    (hS : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ e.edge →
        ∀ q p, DG.LiesOver φ q p → (q ∈ S y' ↔ p ∈ S y))
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : ofCharts S y = S y := by
  let M : Singularities Y → Prop := Quot.lift (fun a => a.2 ∈ S a.1) (by
    rintro ⟨y, p⟩ ⟨y', q⟩ ⟨e, φ, hφ, h⟩
    exact propext (hS y y' e φ hφ q p h).symm)
  refine (subset_ofCharts S).antisymm' fun p hp => ?_
  obtain ⟨y', p', hp', h⟩ := Set.mem_iUnion.1 hp
  exact (congrArg M h).mp hp'

end SupportCondition

variable [Algebra ℚ k] (N : SupportCondition Y)

/-- Evaluation of quasi-coherent sheaves at dg points, in the family of modules. -/
noncomputable abbrev qcohEvaluation :
    (dgPoints Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k :=
  MonoidalClosed.uncurry ((QCoh Y).ι ≫ (QCohTensor Y).ι ≫ fst _ _)

/-- Evaluation lies over the algebras of the dg points and the set with one element. -/
theorem qcohEvaluation_proj :
    qcohEvaluation Y ≫ moduleFamilyProj k =
      lift (fst _ _ ≫ dgPoints.algebra Y) (SSet.const (InfinityCat.NFin.pt 1)) := by
  rw [qcohEvaluation, ← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc]
  have h : (QCohTensor Y).ι ≫ fst _ _ ≫
      (ihom (dgPoints Y : SSet.{u + 1})).map (moduleFamilyProj k) =
        qcohProj Y ≫ MonoidalClosed.curry (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) :=
    InfinityCat.coCartesianSectionsFamily_comp _ _
  have h' : (QCoh Y).ι ≫ qcohProj Y = SSet.const (InfinityCat.NFin.pt 1) :=
    InfinityCat.fibre_ι_comp _ _
  rw [h, reassoc_of% h', MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  ext : 1 <;> simp [SSet.comp_const]

/-- The value at a dg point of a quasi-coherent sheaf, as a vertex of the family of modules. -/
noncomputable def sectionValue (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) : (moduleFamily k) _⦋0⦌ :=
  (qcohEvaluation Y).app _ (y, F)

/-- The infinity-category `Coh_N(Y)` of coherent sheaves on `Y` with singular support in `N`: the
full subcategory of `QCoh(Y)` of the sheaves whose restriction to every affine smooth over `Y` is
coherent with singular support in `N` there.  Here `Y` is any prestack over any commutative
`ℚ`-algebra; in the source it is a quasi-smooth Artin stack over a field of characteristic zero. If
it has affine diagonal and `N` is closed and conical, this is the limit of the `Coh_N(S)` over all
affines `S` smooth over `Y`, as in the source
(`DerivedGeometry.Prestack.IsArtinStack.exists_isEquivalence_supportedCoherent`,
`DerivedGeometry.Prestack.IsArtinStack.mem_smoothPoints_iff`).

Convention: asked on the affines of `smoothPoints`; for affine diagonal these are all affines smooth over Y. As in the source bounds are asked on each; for a quasi-compact stack they are then uniform. Coherent sheaves are taken inside QCoh(Y), and N is any subset of the singularities, as in Ben-Zvi, Sakellaridis and Venkatesh, page 388.

The affines smooth over `Y` are those of `smoothPoints`, whose fibre products over `Y` with affines
are affine. These are all of them if `Y` has affine diagonal, as the stacks of local systems have
(`LanglandsSpectral.isArtinStack_localSystems`). If not, as for the classifying stack of an elliptic
curve, the condition is asked on fewer affines than in the source, or on empty ones alone, and then
sheaves pass that the source does not allow.

The steps of geometric Langlands do not depend on this: on the stacks there, these are the sheaves
whose restriction to all affines smooth over the stack is coherent with support in `N`
(`LanglandsSpectral.isFormedFromAllSmooth_localSystems`,
`LanglandsSpectral.isFormedFromAllSmooth_localSystems_parabolic`,
`DerivedGeometry.Prestack.isFormedFromAllSmooth_pathFibreProduct`).

See more: arinkin-gaitsgory-singular-support p.77 -/
noncomputable def supportedCoherent : (QCoh Y : SSet.{u + 1}).Subcomplex :=
  InfinityCat.fullSubcomplex (QCoh Y) {F | ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y)
      (sectionValue Y F y.1)}

/-- The family, over the affines `S` smooth over `Y` and the smooth maps between them, of the
infinity-categories `Coh_N(S)` of coherent modules with singular support in `N`: the coherent part
of the diagram of the `IndCoh_N(S)` that has the limit `IndCoh_N(Y)`.  On a quasi-smooth stack over
a field of characteristic zero, with `N` closed and conical, this is a coCartesian fibration over
the affines, its coCartesian edges are the pull-backs of modules, and, if the stack is an Artin
stack with affine diagonal, the coherent sheaves with support in `N` are its coCartesian sections
(`DerivedGeometry.Prestack.IsQuasiSmoothStack.isCoCartesianFibration_supportedModulesProj`,
`DerivedGeometry.Prestack.IsQuasiSmoothStack.exists_hoObj_iso_baseChange_of_supportedModulesProj`,
`DerivedGeometry.Prestack.IsArtinStack.exists_isEquivalence_supportedCoherent`).  Here `Y` is any
prestack over any commutative ring; in the source it is a quasi-smooth Artin stack over a field of
characteristic zero.

See more: arinkin-gaitsgory-singular-support p.77
Convention: this is the diagram alone, a functor of S given by its total space over the affines, and not its limit; its values are the coherent sheaves, of which the source's IndCoh_N(S) are the Ind-completions. -/
noncomputable def supportedModules : (modulesOverPoints Y : SSet.{u + 1}).Subcomplex :=
  (smoothPoints Y).preimage (modulesOverPoints.proj Y) ⊓
    InfinityCat.fullSubcomplex (modulesOverPoints Y)
      {z | ∃ hz : (modulesOverPoints.proj Y).app _ z ∈ (smoothPoints Y).obj (op ⦋0⦌),
        IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ ⟨_, hz⟩)) (N ⟨_, hz⟩)
          ((modulesOverPoints.module Y).app _ z)}

omit [Algebra ℚ k] in
/-- The supported family lies over the affines smooth over `Y`. -/
theorem range_supportedModules_le :
    Subcomplex.range ((supportedModules Y N).ι ≫ modulesOverPoints.proj Y) ≤ smoothPoints Y := by
  rintro d _ ⟨x, rfl⟩
  exact x.2.1

/-- The map of the family to the affines smooth over `Y`. On a quasi-smooth stack over a field of
characteristic zero, for closed and conical `N`, it is a coCartesian fibration whose coCartesian
edges are base changes of modules, so the family is the functor `S ↦ Coh_N(S)` of the source
(`DerivedGeometry.Prestack.IsQuasiSmoothStack.isCoCartesianFibration_supportedModulesProj`,
`DerivedGeometry.Prestack.IsQuasiSmoothStack.exists_hoObj_iso_baseChange_of_supportedModulesProj`).

See more: arinkin-gaitsgory-singular-support p.77
Convention: a functor of S is given by a family over the affines S, and this is its projection. Y is any prestack, k any commutative ring. -/
noncomputable abbrev supportedModulesProj :
    (supportedModules Y N : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}) :=
  Subcomplex.lift ((supportedModules Y N).ι ≫ modulesOverPoints.proj Y)
    (range_supportedModules_le Y N)

/-- Evaluation of sheaves at dg points gives modules over points. -/
theorem range_lift_qcohEvaluation_le :
    Subcomplex.range (lift (fst _ _) (qcohEvaluation Y)) ≤ modulesOverPoints Y := by
  rintro d _ ⟨x, rfl⟩
  have h₁ := congr_arg
    (fun φ : _ ⟶ DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} => (φ ≫ fst _ _).app d x)
    (qcohEvaluation_proj Y)
  simp only [moduleFamilyProj, Category.assoc, lift_fst] at h₁
  refine ⟨h₁.symm, ?_⟩
  exact InfinityCat.range_le_fibre (moduleFamilyToNFin k) _ (qcohEvaluation Y) (by
    rw [← lift_snd (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← moduleFamilyProj,
      reassoc_of% (qcohEvaluation_proj Y), lift_snd]) d ⟨x, rfl⟩

/-- Restriction of a coherent sheaf supported in `N` to the affines smooth over `Y`, as a map into
the family of coherent modules with support in `N`.

See more: arinkin-gaitsgory-singular-support p.77
Convention: restriction is taken on coherent sheaves, inside QCoh, and for all affines smooth over Y at once, as a map over them. As for the sheaves, Y is any prestack over any commutative ℚ-algebra. -/
noncomputable def supportedRestriction :
    (smoothPoints Y : SSet.{u + 1}) ⊗ (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (supportedModules Y N : SSet.{u + 1}) :=
  Subcomplex.lift
    (((smoothPoints Y).ι ⊗ₘ (supportedCoherent Y N).ι) ≫
      Subcomplex.lift (lift (fst _ _) (qcohEvaluation Y)) (range_lift_qcohEvaluation_le Y))
    (by
      refine le_inf ?_ (InfinityCat.range_le_fullSubcomplex _ fun z => ⟨z.1.2,
        (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 z.2.2 z.1⟩)
      rintro d _ ⟨x, rfl⟩
      exact x.1.2)

/-- Restriction lies over the affines smooth over `Y`. -/
theorem supportedRestriction_proj :
    supportedRestriction Y N ≫ supportedModulesProj Y N = fst _ _ := by
  rw [← cancel_mono (smoothPoints Y).ι, Category.assoc, Subcomplex.lift_ι]
  exact (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _))).trans
      (tensorHom_fst _ _)))

end Prestack

end DerivedGeometry
