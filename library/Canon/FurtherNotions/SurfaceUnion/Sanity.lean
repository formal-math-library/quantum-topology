/-
Tests for disjoint unions of extended surfaces with parametrised boundary.
-/
import Canon.Bordism.ParametrizedSurface.Sanity
import Canon.FurtherNotions.SurfaceUnion

/-!
# Tests for disjoint unions of extended surfaces with parametrised boundary

* The disjoint union of two surfaces consists of the two surfaces and has the boundary circles of
  both, with their parametrisations.  A class lies in its Lagrangian subspace exactly when its
  restrictions lie in the two given ones.
* Two annuli side by side have four boundary circles, as many as the sphere with four holes, but no
  morphism joins the two; `n` annuli have `2n` boundary circles.
* A torus with one hole beside an annulus has three boundary circles, and its Lagrangian subspace
  is read on the torus.
* The disjoint union of closed surfaces is that of closed extended surfaces.
-/

namespace FurtherNotions.SurfaceUnionSanity

open scoped Manifold
open AlgebraicTopology BordismB Metric Set ParametrizedSurface ParametrizedSurfaceSanity

variable (S T : ParametrizedSurface)

/-- The disjoint union consists of the two surfaces. -/
theorem body_surfaceSum : (surfaceSum S T).body =
    (Sum.inl '' S.body ∪ Sum.inr '' T.body : Set (S.surface.carrier ⊕ T.surface.carrier)) := by
  change (⋃ i : S.index ⊕ T.index,
    Sum.elim (fun i => Sum.inl ∘ S.disc i) (fun j => Sum.inr ∘ T.disc j) i '' ball 0 1)ᶜ = _
  ext (x | x) <;> simp [body]

/-- The boundary circles of both surfaces are kept, with their parametrisations. -/
theorem surfaceSum_disc (w : ℂ) :
    (∀ i, (surfaceSum S T).disc (.inl i) w = Sum.inl (S.disc i w)) ∧
      ∀ j, (surfaceSum S T).disc (.inr j) w = Sum.inr (T.disc j w) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The numbers of boundary circles are added. -/
theorem card_index_surfaceSum :
    Nat.card (surfaceSum S T).index = Nat.card S.index + Nat.card T.index :=
  Nat.card_sum

/-- The Lagrangian subspace consists of the classes whose restrictions lie in the two given ones. -/
theorem mem_lagrangian_surfaceSum
    (a : singularCohomologyB ℝ (S.surface.carrier ⊕ T.surface.carrier) ℝ 1) :
    a ∈ (surfaceSum S T).lagrangian ↔
      singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl a ∈ S.lagrangian ∧
        singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr a ∈ T.lagrangian :=
  Iff.rfl

/-- Closed surfaces, which have no boundary circles, have the disjoint union of closed extended
surfaces. -/
theorem surfaceSum_ofClosed (Y Z : ExtendedSurface) :
    (surfaceSum (ofClosed Y) (ofClosed Z)).toExtendedSurface = Y.sum Z ∧
      IsEmpty (surfaceSum (ofClosed Y) (ofClosed Z)).index :=
  ⟨rfl, inferInstanceAs (IsEmpty (Empty ⊕ Empty))⟩

/-- A surface is isomorphic to no disjoint union of two surfaces with points, if its capped surface
is connected. -/
theorem isEmpty_morphism_surfaceSum {U : ParametrizedSurface}
    [PreconnectedSpace U.surface.carrier] (x : S.surface.carrier) (y : T.surface.carrier) :
    IsEmpty (Morphism U (surfaceSum S T)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨h, -⟩ := Quot.exists_rep f.isotopyClass
  have hpre := isPreconnected_range h.1.continuous
  rw [h.1.surjective.range_eq] at hpre
  obtain ⟨z, hz⟩ := hpre.subset_left_of_subset_union isOpen_range_inl isOpen_range_inr
    isCompl_range_inl_range_inr.disjoint (fun x _ => by rcases x with x | x <;> simp)
    ⟨(Sum.inl x : (surfaceSum S T).surface.carrier), mem_univ _, mem_range_self _⟩
    (mem_univ (Sum.inr y : (surfaceSum S T).surface.carrier))
  exact Sum.inl_ne_inr hz

/-- Two annuli side by side have as many boundary circles as the sphere with four holes, but there
is no morphism from one to the other. -/
theorem two_annuli : Nat.card (surfaceSum (holes 2) (holes 2)).index = Nat.card (holes 4).index ∧
    IsEmpty (Morphism (holes 4) (surfaceSum (holes 2) (holes 2))) := by
  have : PreconnectedSpace (holes 4).surface.carrier :=
    ⟨StereoSphere.model.surjective.range_eq ▸ isPreconnected_range StereoSphere.model.continuous⟩
  exact ⟨by simp, isEmpty_morphism_surfaceSum _ _
    (StereoSphere.model OnePoint.infty) (StereoSphere.model OnePoint.infty)⟩

/-- The disjoint union of `n` annuli. -/
noncomputable def annuli : ℕ → ParametrizedSurface
  | 0 => ofClosed ExtendedSurface.empty
  | n + 1 => surfaceSum (annuli n) (holes 2)

/-- There are `2n` boundary circles on `n` annuli. -/
theorem card_index_annuli (n : ℕ) : Nat.card (annuli n).index = 2 * n := by
  induction n with
  | zero => exact Nat.card_eq_zero.2 (.inl (inferInstanceAs (IsEmpty Empty)))
  | succ n ih =>
    rw [annuli, card_index_surfaceSum, ih, mul_add, mul_one]
    exact congrArg _ (Nat.card_fin 2)

/-- A torus with one hole beside an annulus has three boundary circles, and a class lies in its
Lagrangian subspace exactly when its restriction to the torus lies in the given line. -/
theorem holed_torus_annulus (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) (hv : v ≠ 0) :
    Nat.card (surfaceSum (TorusPlug.holed v hv) (holes 2)).index = 3 ∧
      ∀ a, a ∈ (surfaceSum (TorusPlug.holed v hv) (holes 2)).lagrangian ↔
        singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl :
          C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ (holes 2).surface.carrier)) a ∈
          Submodule.span ℝ {v} := by
  have : Subsingleton (singularCohomologyB ℝ (holes 2).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  refine ⟨by simp, fun a => (mem_lagrangian_surfaceSum _ _ a).trans
    (and_iff_left ?_)⟩
  rw [Subsingleton.elim (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr a) 0]
  exact Submodule.zero_mem _

end FurtherNotions.SurfaceUnionSanity
