/-
Sheaves of topological modules over supermanifolds with complex functions.
-/
import Canon.FurtherTheory.StolzTeichner.CSManifold
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.UniformConvergence

/-!
# Families of topological vector spaces

A family of topological vector spaces parametrised by a supermanifold `S` with complex functions is
a sheaf of complete locally convex `ℤ/2`-graded topological modules over the functions on `S`.

## Main definitions

* `FurtherTheory.CSManifold.functionsTopology`: the topology of the functions on an open set.
* `FurtherTheory.ModuleSheaf S`: families of topological vector spaces over `S`.
* `FurtherTheory.ModuleSheaf.BaseChange f V W`: maps of families over a morphism `f : T → S`, with
  `IsPullback`, the universal property of the pullback along `f`.
* `FurtherTheory.ModuleSheaf.Bilinear`: bilinear maps of families over `S`, with `IsTensor`, the
  universal property of the completed projective tensor product over the functions.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

namespace CSManifold

variable {S : CSManifold.{u}}

open Classical in
/-- The coefficient of a product of odd generators in a trivialised function, extended by zero. -/
def coefficient {p q : ℕ} (t : S.Trivialization p q) {U : Opens S.space}
    {V : Opens (EuclideanSpace ℝ (Fin p))} (hV : V ≤ t.image)
    (hU : Supermanifold.chartPreimage t.chart V ≤ U) (s : Finset (Fin q)) (a : S.functions U)
    (z : EuclideanSpace ℝ (Fin p)) : ℂ :=
  if hz : z ∈ V then (grassmannBasis q).repr ((t.triv V hV (S.restrict hU a)).1 ⟨z, hz⟩) s else 0

/-- The topology of the algebra of functions on an open set: uniform convergence on compact sets
of every derivative of every coefficient in every trivialisation.

See more: standard textbooks -/
@[instance_reducible]
def functionsTopology (S : CSManifold.{u}) (U : Opens S.space) :
    TopologicalSpace (S.functions U) :=
  ⨅ (t : S.Trivialization S.evenDim S.oddDim) (V : Opens (EuclideanSpace ℝ (Fin S.evenDim)))
    (hV : V ≤ t.image) (hU : Supermanifold.chartPreimage t.chart V ≤ U)
    (s : Finset (Fin S.oddDim)) (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin S.evenDim)))
    (_ : IsCompact K) (_ : K ⊆ V),
    TopologicalSpace.induced
      (fun a => UniformFun.ofFun fun z : K => iteratedFDeriv ℝ k (coefficient t hV hU s a) z.1)
      (inferInstanceAs (TopologicalSpace (UniformFun K
        (ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin S.evenDim)) ℂ))))

end CSManifold

/-- A family of topological vector spaces parametrised by a supermanifold `S` with complex
functions: a sheaf of complete, Hausdorff, locally convex, `ℤ/2`-graded topological modules over the
functions on `S`, the grading given by the grading involution.

See more: stolz-teichner-supersymmetric-field-theories p.49
See more: stolz-teichner-supersymmetric-field-theories p.33
Convention: the sections on a union carry the topology induced from those on the pieces, as in a sheaf of topological modules. -/
structure ModuleSheaf (S : CSManifold.{u}) : Type (u + 1) where
  /-- The sections on an open set. -/
  sections : Opens S.space → Type u
  [addCommGroup : ∀ U, AddCommGroup (sections U)]
  [module : ∀ U, Module (S.functions U) (sections U)]
  [complexModule : ∀ U, Module ℂ (sections U)]
  [isScalarTower : ∀ U, IsScalarTower ℂ (S.functions U) (sections U)]
  [uniformSpace : ∀ U, UniformSpace (sections U)]
  [isUniformAddGroup : ∀ U, IsUniformAddGroup (sections U)]
  [completeSpace : ∀ U, CompleteSpace (sections U)]
  [t2Space : ∀ U, T2Space (sections U)]
  [locallyConvexSpace : ∀ U, LocallyConvexSpace ℝ (sections U)]
  continuous_smul : ∀ U,
    @Continuous _ _ (@instTopologicalSpaceProd _ _ (S.functionsTopology U) inferInstance) _
      fun p : S.functions U × sections U => p.1 • p.2
  /-- The grading involution. -/
  parity : ∀ U, sections U →ₗ[ℂ] sections U
  parity_parity : ∀ U x, parity U (parity U x) = x
  parity_smul : ∀ U (a : S.functions U) x,
    parity U (a • x) = (S.functions U).parity a • parity U x
  continuous_parity : ∀ U, Continuous (parity U)
  /-- The restriction of sections. -/
  restrict : ∀ {U V : Opens S.space}, U ≤ V → sections V →ₗ[ℂ] sections U
  restrict_refl : ∀ (U : Opens S.space) x, restrict (le_refl U) x = x
  restrict_restrict : ∀ {U V W : Opens S.space} (h : U ≤ V) (h' : V ≤ W) x,
    restrict h (restrict h' x) = restrict (h.trans h') x
  restrict_smul : ∀ {U V : Opens S.space} (h : U ≤ V) (a : S.functions V) x,
    restrict h (a • x) = S.restrict h a • restrict h x
  restrict_parity : ∀ {U V : Opens S.space} (h : U ≤ V) x,
    restrict h (parity V x) = parity U (restrict h x)
  glue : ∀ {ι : Type u} (U : ι → Opens S.space) (x : ∀ i, sections (U i)),
    (∀ i j, restrict (inf_le_left : U i ⊓ U j ≤ U i) (x i) =
      restrict (inf_le_right : U i ⊓ U j ≤ U j) (x j)) →
      ∃! y : sections (iSup U), ∀ i, restrict (le_iSup U i) y = x i
  isInducing_restrict : ∀ {ι : Type u} (U : ι → Opens S.space),
    Topology.IsInducing fun (y : sections (iSup U)) i => restrict (le_iSup U i) y

namespace ModuleSheaf

variable {S T : CSManifold.{u}}

instance (V : ModuleSheaf S) (U : Opens S.space) : AddCommGroup (V.sections U) :=
  V.addCommGroup U

instance (V : ModuleSheaf S) (U : Opens S.space) : Module (S.functions U) (V.sections U) :=
  V.module U

instance (V : ModuleSheaf S) (U : Opens S.space) : Module ℂ (V.sections U) :=
  V.complexModule U

instance (V : ModuleSheaf S) (U : Opens S.space) : IsScalarTower ℂ (S.functions U) (V.sections U) :=
  V.isScalarTower U

instance (V : ModuleSheaf S) (U : Opens S.space) : UniformSpace (V.sections U) :=
  V.uniformSpace U

instance (V : ModuleSheaf S) (U : Opens S.space) : IsUniformAddGroup (V.sections U) :=
  V.isUniformAddGroup U

instance (V : ModuleSheaf S) (U : Opens S.space) : CompleteSpace (V.sections U) :=
  V.completeSpace U

instance (V : ModuleSheaf S) (U : Opens S.space) : T2Space (V.sections U) :=
  V.t2Space U

instance (V : ModuleSheaf S) (U : Opens S.space) : LocallyConvexSpace ℝ (V.sections U) :=
  V.locallyConvexSpace U

/-- A map of families over a morphism `f : S → T` of parameter supermanifolds, from a family `V`
over `S` to a family `W` over `T`: for every open set `U` of `T` a continuous map from the sections
of `V` on the preimage of `U` to those of `W` on `U`, linear over the functions on `U`, which act on
the sections of `V` by their pullbacks.  The maps are natural in `U` and respect the gradings.  The
maps of families over `S` are those over the identity.

See more: stolz-teichner-supersymmetric-field-theories p.33 -/
@[ext]
structure Hom (f : CSManifold.Hom S T) (V : ModuleSheaf S) (W : ModuleSheaf T) where
  /-- The map on sections. -/
  app : ∀ U, V.sections (Opens.comap f.toContinuousMap U) →+ W.sections U
  continuous : ∀ U, Continuous (app U)
  natural : ∀ {U U' : Opens T.space} (h : U ≤ U') x,
    app U (V.restrict (OrderHomClass.mono (Opens.comap f.toContinuousMap) h) x) =
      W.restrict h (app U' x)
  app_smul : ∀ U (a : T.functions U) x, app U (f.pullback U a • x) = a • app U x
  app_parity : ∀ U x, app U (V.parity _ x) = W.parity U (app U x)

/-- A map of families over a morphism `f : T → S` of parameter supermanifolds, from a family `V`
over `S` to a family `W` over `T`: continuous additive maps from the sections of `V` on `U` to those
of `W` on the preimage of `U`, natural in `U`, semilinear for the pullback of functions and
respecting the gradings.

See more: standard textbooks -/
@[ext]
structure BaseChange (f : CSManifold.Hom T S) (V : ModuleSheaf S) (W : ModuleSheaf T) where
  /-- The map on sections. -/
  app : ∀ U, V.sections U →+ W.sections (Opens.comap f.toContinuousMap U)
  continuous : ∀ U, Continuous (app U)
  natural : ∀ {U U' : Opens S.space} (h : U ≤ U') x,
    app U (V.restrict h x) =
      W.restrict (OrderHomClass.mono (Opens.comap f.toContinuousMap) h) (app U' x)
  app_smul : ∀ U (a : S.functions U) x, app U (a • x) = f.pullback U a • app U x
  app_parity : ∀ U x, app U (V.parity U x) = W.parity _ (app U x)

/-- A map `V → W` over `f : T → S` makes `W` the pullback of `V` along `f`: every map over `f` from
`V` to a family over `T` factors through it by exactly one map of families.

See more: standard textbooks -/
def BaseChange.IsPullback {f : CSManifold.Hom T S} {V : ModuleSheaf S} {W : ModuleSheaf T}
    (φ : BaseChange f V W) : Prop :=
  ∀ (W' : ModuleSheaf T) (ψ : BaseChange f V W'),
    ∃! L : Hom (.id T) W W', ∀ U x, L.app _ (φ.app U x) = ψ.app U x

/-- A continuous bilinear map of families over `S`, of even degree: linear over the functions in the
first argument, and in the second up to the sign of moving a function past the first argument.

See more: stolz-teichner-supersymmetric-field-theories p.33 -/
@[ext]
structure Bilinear (V V' W : ModuleSheaf S) where
  /-- The map on sections. -/
  app : ∀ U, V.sections U →ₗ[ℂ] V'.sections U →ₗ[ℂ] W.sections U
  continuous : ∀ U, Continuous fun p : V.sections U × V'.sections U => app U p.1 p.2
  natural : ∀ {U U' : Opens S.space} (h : U ≤ U') x y,
    app U (V.restrict h x) (V'.restrict h y) = W.restrict h (app U' x y)
  app_smul_left : ∀ U (a : S.functions U) x y, app U (a • x) y = a • app U x y
  app_smul_right_even : ∀ U (a : S.functions U) x y, (S.functions U).parity a = a →
    app U x (a • y) = a • app U x y
  app_smul_right_odd : ∀ U (a : S.functions U) x y, (S.functions U).parity a = -a →
    app U x (a • y) = a • app U (V.parity U x) y
  app_parity : ∀ U x y, W.parity U (app U x y) = app U (V.parity U x) (V'.parity U y)

/-- A bilinear map `V × V' → W` makes `W` the completed projective tensor product over the
functions: every such bilinear map factors through it by exactly one map of families.

See more: stolz-teichner-supersymmetric-field-theories p.33 -/
def Bilinear.IsTensor {V V' W : ModuleSheaf S} (m : Bilinear V V' W) : Prop :=
  ∀ (W' : ModuleSheaf S) (b : Bilinear V V' W'),
    ∃! L : Hom (.id S) W W', ∀ U x y, L.app U (m.app U x y) = b.app U x y

end ModuleSheaf

end FurtherTheory

end
