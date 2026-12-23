/-
Spatial refinements of dimension zero.
-/
import Canon.Lemmas.BoxMap.Induced
import Canon.Lemmas.Burnside.CoherentExists

/-!
# Spatial refinements of dimension zero

In dimension zero every box is the one point of `ℝ^0`, so a space of collections of little
boxes has at most one point, and it has a point exactly when the source map is injective.
Hence a diagram in the Burnside category whose correspondences have injective source maps has
a spatial refinement of dimension zero, with no condition on the dimension. The maps of such a
refinement send a point of the sphere of `u` other than the base point to the base point only
if no element of the correspondence has source `u`.

## Main results

* `Burnside.nonempty_spatialRefinement_zero`: existence of spatial refinements of dimension
  zero.
* `Burnside.SpatialRefinement.eq_base_of_map_eq_base_zero`: for surjective source maps, the
  maps of a refinement of dimension zero send only the base point to the base point.
-/

universe v₁ u₁ u

open CategoryTheory BoxMap

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}

/-- In dimension zero there is at most one collection of little boxes. -/
theorem subsingleton_config_zero {A : Type*} {X : Type*} (s : A → X) :
    Subsingleton (Config 0 s) :=
  ⟨fun _ _ => Config.ext' (funext fun _ => funext fun j => j.elim0)
    (funext fun _ => funext fun j => j.elim0)⟩

/-- In dimension zero a wedge of spheres is a discrete space. -/
theorem discreteTopology_wedge_zero (X : Type u) : DiscreteTopology (Wedge X 0) :=
  discreteTopology_iff_forall_isOpen.2 fun _ => isOpen_coinduced.2 (isOpen_discrete _)

/-- **Spatial refinements of dimension zero.** Let `C` be a category in which the sequences of
composable non-identity morphisms have bounded length, and let `F` be a strictly unitary lax
2-functor from `C` to the Burnside category that sends every morphism to a correspondence
with an injective source map. Then `F` has a spatial refinement of dimension zero. -/
theorem nonempty_spatialRefinement_zero {m : ℕ} (hC : ChainLengthLE C m)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u})
    (hF : ∀ {x y : C} (f : x ⟶ y), Function.Injective (F.map f.toLoc).source) :
    Nonempty (SpatialRefinement F 0) := by
  have hsub : ∀ {x y : C} (p : Quiver.Path x y),
      Subsingleton (Config 0 (F.map (composePath p).toLoc).source) :=
    fun p => subsingleton_config_zero _
  let E : BoxFamily F 0 m := fun _ _ p _ _ => Config.unit 0 _ (hF (composePath p))
  have hE : Coherent F 0 E :=
    ⟨fun _ _ _ _ => continuous_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ P _ _ _ _ => (hsub P).elim _ _, fun _ _ P _ _ _ _ => (hsub P).elim _ _⟩
  obtain ⟨R, -⟩ := exists_spatialRefinement_of_coherent hC hE
  exact ⟨R⟩

/-- In a spatial refinement of dimension zero, the map of a sequence of composable morphisms
whose correspondence has a surjective source map sends only the base point to the base
point. -/
theorem SpatialRefinement.eq_base_of_map_eq_base_zero (R : SpatialRefinement F 0) {x y : C}
    (p : Quiver.Path x y) (hs : Function.Surjective (F.map (composePath p).toLoc).source)
    (t : Fin (p.length - 1) → unitInterval) (a : Wedge (F.obj ⟨x⟩).carrier 0)
    (h : R.diagram.map p (t, a) = Wedge.base) : a = Wedge.base := by
  induction a using Wedge.ind with
  | hbase => rfl
  | hmk u q =>
    obtain ⟨α, rfl⟩ := hs u
    obtain ⟨q', hq'⟩ := exists_induced_eq_mk (F.map (composePath p).toLoc).source
      (F.map (composePath p).toLoc).target (R.boxes p t) α q
    obtain rfl : q' = q := funext fun j => j.elim0
    rw [R.map_eq p t, hq'] at h
    obtain ⟨j, -⟩ := (Wedge.mk_eq_base_iff _ _).1 h
    exact j.elim0

end Burnside
