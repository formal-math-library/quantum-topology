/-
Tests for marked surfaces.
-/
import Canon.Bordism.MarkedSurface
import Canon.Bordism.IntegralLagrangian.Sanity
import Canon.Lemmas.Bordism.IntegralLagrangianTorus

/-!
# Tests for marked surfaces

* The example of the source: the torus `ℝ² / ℤ²` with one marked point, the ray of `∂/∂x` there,
  and the subgroup `ℤ·a` spanned by the class of the first circle, here the subgroup spanned by
  the dual class: the Poincaré duals of its classes form the subgroup `ℤ·a` of the first
  homology.
* Further examples: the sphere without marked points, the empty surface, and the disjoint union of
  two tori with a marked point on each.
* The marked points are a finite set, and they matter: on the torus, different sets of marked
  points give different marked surfaces.
* The tangent vectors are a family over the marked points: a marked surface without marked
  points has the empty family and no other.  They are rays, not lines: on the torus with one
  marked point two non-zero tangent vectors give the same marked surface exactly when one is a
  positive multiple of the other, so a vector and its opposite give different marked surfaces.
* The subgroup is Lagrangian component by component: it is the sum of its parts in the summands
  of the components, and on the torus it is neither zero nor everything.  In the disjoint union
  of two tori, a subgroup which is maximal among those on which the cup product pairing
  vanishes, but has trivial parts, is not the subgroup of a marked surface.  The Poincaré duals
  of the classes of the subgroup form a Lagrangian subspace of the first homology.
-/

namespace BordismB.MarkedSurfaceSanity

open AlgebraicTopology Manifold.FlatTorus
open scoped Manifold

section Example

/-- **The example of the source**: the torus `ℝ² / ℤ²` with one marked point, the image of the
origin, the ray of the first coordinate vector `∂/∂x` at this point, and the Lagrangian subgroup
`ℤ·a` spanned by the class of the first circle, given by the subgroup spanned by its dual class,
the second winding class. -/
noncomputable def torusOnePoint : MarkedSurface where
  surface := flatTorus
  points := ({(proj 0 : Manifold.FlatTorus 2)} : Finset (Manifold.FlatTorus 2))
  ray := fun _ => rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    single_zero_one_ne_zero
  lagrangian := Submodule.span ℤ {windingClassTwo ℤ}
  isIntegralLagrangian := isIntegralLagrangian_flatTorus_span_windingClassTwo

/-- The example has one marked point, the image of the origin of the plane. -/
theorem torusOnePoint_points :
    torusOnePoint.points = ({(proj 0 : Manifold.FlatTorus 2)} : Finset (Manifold.FlatTorus 2)) ∧
      torusOnePoint.points.card = 1 :=
  ⟨rfl, rfl⟩

/-- The tangent vector of the example is the ray of `∂/∂x`: the first coordinate vector of the
plane is carried by the differential of the projection `ℝ² → ℝ² / ℤ²` to the first coordinate
vector of the tangent space of the torus, whose ray is the ray of the example. -/
theorem torusOnePoint_ray (p : torusOnePoint.points) :
    mfderiv (𝓡 2) (𝓡 2) (proj : EuclideanSpace ℝ (Fin 2) → Manifold.FlatTorus 2) 0
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∧
      torusOnePoint.ray p = rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        single_zero_one_ne_zero := by
  refine ⟨?_, rfl⟩
  rw [mfderiv_proj]
  rfl

/-- The subgroup of the example is `ℤ·a`, for the first circle `a`: it is spanned by the second
winding class, which is dual to the first circle, the cup product pairing of a class `v` with it
being the period of `v` along the first circle. -/
theorem torusOnePoint_lagrangian
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hβ : flatTorus.IsCupPairing (p := 1) (q := 1) ℤ β) :
    torusOnePoint.lagrangian = Submodule.span ℤ {windingClassTwo ℤ} ∧
      ∀ v, β v (windingClassTwo ℤ) = periodOne ℤ v :=
  ⟨rfl, (IntegralLagrangianSanity.flatTorus_apply_dual_circles hβ).1⟩

/-- In the example, the Poincaré duals of the classes of the subgroup form the subgroup `ℤ·a`
of the first homology of the torus spanned by the class `a` of the first circle, which is a
Lagrangian subspace. -/
theorem torusOnePoint_dual :
    (∀ c, c ∈ Submodule.span ℤ {circleOne} ↔
      ∃ a ∈ torusOnePoint.lagrangian, flatTorus.IsPoincareDual (q := 1) (p := 1) a c) ∧
      flatTorus.IsHomologyLagrangian (Submodule.span ℤ {circleOne}) := by
  refine ⟨fun c => ?_, IntegralLagrangianSanity.isHomologyLagrangian_flatTorus_span_circle.1⟩
  rw [← map_dualEquiv_span_windingClassTwo]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, isPoincareDual_dualEquiv a⟩
  · rintro ⟨a, ha, hac⟩
    exact ⟨a, ha, (isPoincareDual_dualEquiv a).eq hac⟩

/-- An example without marked points: the sphere, with the empty family of tangent vectors and
the zero subgroup. -/
theorem exists_sphere :
    ∃ M : MarkedSurface, M.surface = ClosedOrientedManifold.sphere 2 ∧ M.points = ∅ ∧
      M.lagrangian = ⊥ :=
  ⟨⟨ClosedOrientedManifold.sphere 2, ∅, fun p => absurd p.2 (Finset.notMem_empty _), ⊥,
    (IntegralLagrangianSanity.isIntegralLagrangian_sphere ⊥).1⟩, rfl, rfl, rfl⟩

/-- The empty surface, with the zero subgroup, is a marked surface. -/
theorem exists_empty :
    ∃ M : MarkedSurface, M.surface = ClosedOrientedManifold.empty 2 ∧ M.points = ∅ ∧
      M.lagrangian = ⊥ := by
  have : Subsingleton (singularCohomologyB ℤ (ClosedOrientedManifold.empty 2).carrier ℤ 1) :=
    subsingleton_singularCohomology_of_subsingleton ℤ _ ℤ one_ne_zero
  exact ⟨⟨ClosedOrientedManifold.empty 2, ∅, fun p => absurd p.2 (Finset.notMem_empty _), ⊥,
    IntegralLagrangianSanity.isIntegralLagrangian_of_subsingleton ⊥⟩, rfl, rfl, rfl⟩

end Example

section Points

/-- **The marked points are a finite set.** -/
theorem finite_points (M : MarkedSurface) : (M.points : Set M.surface.carrier).Finite :=
  M.points.finite_toSet

/-- **The marked points matter**: on the torus, with a fixed tangent vector and a fixed subgroup,
two sets of marked points give the same marked surface exactly when they are equal. -/
theorem mk_flatTorus_points_eq_iff (P Q : Finset flatTorus.carrier)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    {L : Submodule ℤ (singularCohomologyB ℤ flatTorus.carrier ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L) :
    (⟨flatTorus, P, fun _ => rayOfNeZero ℝ v hv, L, hL⟩ : MarkedSurface) =
        ⟨flatTorus, Q, fun _ => rayOfNeZero ℝ v hv, L, hL⟩ ↔ P = Q := by
  constructor
  · intro h
    exact eq_of_heq (MarkedSurface.mk.inj h).2.1
  · rintro rfl
    rfl

/-- **No marked points, no tangent vectors**: a marked surface without marked points carries the
empty family of tangent vectors, so every family gives it back. -/
theorem eq_mk_of_points_eq_empty (M : MarkedSurface) (h : M.points = ∅)
    (V : ∀ p : M.points, Module.RaySpace (TangentSpace (𝓡 2) (p : M.surface.carrier))) :
    M = ⟨M.surface, M.points, V, M.lagrangian, M.isIntegralLagrangian⟩ := by
  obtain ⟨S, P, V₀, L, hL⟩ := M
  obtain rfl : P = ∅ := h
  have hV : V₀ = V := funext fun p => absurd p.2 (Finset.notMem_empty _)
  rw [hV]

end Points

section Rays

/-- **Rays, not lines and not vectors**: on the torus with one marked point, two non-zero
tangent vectors give the same marked surface exactly when they span the same ray, that is when
one is a positive multiple of the other. -/
theorem mk_flatTorus_ray_eq_iff (q : flatTorus.carrier) {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (hw : w ≠ 0) {L : Submodule ℤ (singularCohomologyB ℤ flatTorus.carrier ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L) :
    (⟨flatTorus, {q}, fun _ => rayOfNeZero ℝ v hv, L, hL⟩ : MarkedSurface) =
        ⟨flatTorus, {q}, fun _ => rayOfNeZero ℝ w hw, L, hL⟩ ↔ SameRay ℝ v w := by
  constructor
  · intro h
    have h2 := eq_of_heq (MarkedSurface.mk.inj h).2.2.1
    exact (ray_eq_iff hv hw).1 (congrFun h2 ⟨q, Finset.mem_singleton_self q⟩)
  · intro h
    exact congrArg (fun r => (⟨flatTorus, {q}, fun _ => r, L, hL⟩ : MarkedSurface))
      ((ray_eq_iff hv hw).2 h)

/-- A tangent vector and its positive multiples give the same marked surface, and a tangent
vector and its opposite give different ones. -/
theorem mk_flatTorus_ray_smul_neg (q : flatTorus.carrier) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) {L : Submodule ℤ (singularCohomologyB ℤ flatTorus.carrier ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L) :
    (⟨flatTorus, {q}, fun _ => rayOfNeZero ℝ v hv, L, hL⟩ : MarkedSurface) =
        ⟨flatTorus, {q}, fun _ => rayOfNeZero ℝ ((2 : ℝ) • v)
          (smul_ne_zero two_ne_zero hv), L, hL⟩ ∧
      (⟨flatTorus, {q}, fun _ => rayOfNeZero ℝ v hv, L, hL⟩ : MarkedSurface) ≠
        ⟨flatTorus, {q}, fun _ => rayOfNeZero ℝ (-v) (neg_ne_zero.2 hv), L, hL⟩ :=
  ⟨(mk_flatTorus_ray_eq_iff q hv (smul_ne_zero two_ne_zero hv) hL).2
      (SameRay.sameRay_pos_smul_right v two_pos),
    fun h => hv (eq_zero_of_sameRay_self_neg
      ((mk_flatTorus_ray_eq_iff q hv (neg_ne_zero.2 hv) hL).1 h))⟩

end Rays

section Lagrangian

/-- **Component by component**: the subgroup of a marked surface is the sum of its parts in the
summands of the connected components of the surface. -/
theorem lagrangian_eq_iSup (M : MarkedSurface) :
    M.lagrangian = ⨆ p, M.lagrangian ⊓ M.surface.componentClasses p := by
  obtain ⟨β, -, h, -⟩ := M.isIntegralLagrangian
  exact h

/-- **Component by component, not as a whole**: in the disjoint union of two tori, the subgroup
of the classes with the same first period and opposite second periods on the two tori is maximal
among the subgroups on which the cup product pairing vanishes, but no marked surface has it as
its subgroup: its parts in the summands of the two tori are zero. -/
theorem surface_lagrangian_ne_sum_flatTorus (M : MarkedSurface) :
    (⟨M.surface, M.lagrangian⟩ :
        Σ S : ClosedOrientedManifold 2, Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)) ≠
      ⟨flatTorus.sum flatTorus,
        LinearMap.ker
            (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.sumInl :
                C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) -
              periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.sumInr :
                C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2))) ⊓
          LinearMap.ker
            (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.sumInl :
                C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) +
              periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.sumInr :
                C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)))⟩ := by
  obtain ⟨S, P, V, L, hL⟩ := M
  intro h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  exact not_isIntegralLagrangian_sum_flatTorus_ker_inf_ker (eq_of_heq h2 ▸ hL)

/-- **Homology.**  The Poincaré duals of the classes of the subgroup of a marked surface form a
Lagrangian subspace of the first integral homology of the surface. -/
theorem exists_isHomologyLagrangian (M : MarkedSurface) :
    ∃ Λ : Submodule ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.surface.carrier)),
      M.surface.IsHomologyLagrangian Λ ∧
        ∀ c, c ∈ Λ ↔ ∃ a ∈ M.lagrangian, M.surface.IsPoincareDual (q := 1) (p := 1) a c :=
  ⟨M.lagrangian.map (M.surface.poincareDualMap (q := 1) (p := 1)),
    IntegralLagrangianSanity.isHomologyLagrangian_iff_exists_map.2
      ⟨_, M.isIntegralLagrangian, rfl⟩,
    fun c => (IntegralLagrangianSanity.exists_isPoincareDual_iff_mem_map _ c).symm⟩

/-- **The subgroup is Lagrangian**: on the torus it is neither zero nor the whole first
cohomology. -/
theorem lagrangian_ne_of_surface_eq_flatTorus (M : MarkedSurface) (h : M.surface = flatTorus) :
    M.lagrangian ≠ ⊥ ∧ M.lagrangian ≠ ⊤ := by
  obtain ⟨S, P, V, L, hL⟩ := M
  obtain rfl : S = flatTorus := h
  exact ⟨fun h0 => IntegralLagrangianSanity.not_isIntegralLagrangian_flatTorus.1 (h0 ▸ hL),
    fun h0 => IntegralLagrangianSanity.not_isIntegralLagrangian_flatTorus.2.1 (h0 ▸ hL)⟩

/-- On a connected surface the subgroup of a marked surface consists of the classes whose cup
product pairing with all of its classes vanishes: it is maximal isotropic. -/
theorem mem_lagrangian_iff (M : MarkedSurface) [PreconnectedSpace M.surface.carrier]
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.surface.carrier ℤ 1)}
    (hβ : M.surface.IsCupPairing (p := 1) (q := 1) ℤ β)
    (a : singularCohomologyB ℤ M.surface.carrier ℤ 1) :
    a ∈ M.lagrangian ↔ ∀ b ∈ M.lagrangian, β a b = 0 :=
  IntegralLagrangianSanity.IsCupLagrangian.mem_iff_of_preconnected M.isIntegralLagrangian
    hβ a

/-- An example with two components: the disjoint union of two tori with a marked point on
each, and the direct sum of the subgroups spanned by the class dual to the first circle of the
first torus and by the class dual to the second circle of the second torus. -/
theorem exists_sum_flatTorus :
    ∃ M : MarkedSurface, M.surface = flatTorus.sum flatTorus ∧ M.points.card = 2 :=
  ⟨⟨flatTorus.sum flatTorus,
    (Finset.cons (Sum.inl (proj 0))
      ({Sum.inr (proj 0)} : Finset (Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2))
      (fun h => Sum.inl_ne_inr (Finset.mem_singleton.1 h)) :
      Finset (Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)),
    fun _ => rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) single_zero_one_ne_zero, _,
    IntegralLagrangianSanity.isIntegralLagrangian_sum_flatTorus⟩, rfl, rfl⟩

end Lagrangian

end BordismB.MarkedSurfaceSanity
