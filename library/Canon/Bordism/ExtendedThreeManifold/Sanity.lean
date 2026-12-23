/-
Tests for extended 3-manifolds.
-/
import Canon.Bordism.ExtendedThreeManifold
import Canon.Bordism.Bend
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.CGP.UnitBall.Ball

/-!
# Tests for `Canon.Bordism.ExtendedThreeManifold`

The three pieces of data.  The 3-manifold of an extended 3-manifold is compact, its boundary is
the image of the boundary surface, which is embedded with the outward normal first, and it is
closed exactly when the boundary surface is empty; the subspace is maximal among the subspaces
on which the intersection form of the boundary surface vanishes; every integer is the integer
of an extended 3-manifold, negative integers included, and the integer is part of the data.

Examples.  The 3-sphere, with the empty boundary and any integer.  The 3-ball, with boundary the
sphere `S²`, the zero subspace and the integer `0`.  The cylinder `[0, 1] × S` over a closed
oriented surface `S`, whose boundary is `S` together with `S` with the opposite orientation,
with a Lagrangian subspace for each end and any integer; for `S` the sphere, and for `S` the
torus `ℝ² / ℤ²` with the lines spanned by two non-zero classes.

The subspace.  If the boundary surface is the sphere, as for the 3-ball, the subspace is zero;
if it is the torus together with the torus with the opposite orientation, the subspace is
neither zero nor the whole first cohomology; if the boundary is empty, the subspace is zero.

Extended bordisms.  The extended 3-manifolds are the extended bordisms from the empty extended
surface to an extended surface.
-/

namespace BordismB.ExtendedThreeManifoldSanity

open scoped Manifold ContDiff
open AlgebraicTopology Set

/-! ### The three pieces of data -/

/-- The 3-manifold of an extended 3-manifold is compact. -/
theorem compactSpace_manifold (X : ExtendedThreeManifold) : CompactSpace X.manifold.carrier :=
  inferInstance

/-- The boundary of the 3-manifold is the image of the boundary surface. -/
theorem boundary_manifold (X : ExtendedThreeManifold) :
    (𝓡∂ (2 + 1)).boundary X.manifold.carrier = range X.manifold.outEnd :=
  boundary_eq_range_outEnd X.manifold

/-- The boundary surface is embedded in the 3-manifold. -/
theorem injective_outEnd (X : ExtendedThreeManifold) : Function.Injective X.manifold.outEnd :=
  fun _ _ h => (Prod.ext_iff.1 (X.manifold.injective_outCollar h)).2

/-- The 3-manifold is closed exactly when the boundary surface is empty. -/
theorem boundary_manifold_eq_empty_iff (X : ExtendedThreeManifold) :
    (𝓡∂ (2 + 1)).boundary X.manifold.carrier = ∅ ↔ IsEmpty X.boundary.surface.carrier := by
  rw [boundary_manifold, range_eq_empty_iff]

/-- The boundary surface is the boundary of the 3-manifold oriented with the outward normal
first: its collar reverses the product orientation of `[0, ∞) × ∂M`, whose first factor points
into the 3-manifold. -/
theorem reverses_outCollar (X : ExtendedThreeManifold) :
    (halfLine.prod X.boundary.surface.orientation).Reverses X.manifold.orientation
      X.manifold.outCollar :=
  X.manifold.reverses_outCollar

/-- The subspace of an extended 3-manifold is maximal among the subspaces on which the
intersection form of the boundary surface vanishes. -/
theorem lagrangian_maximal (X : ExtendedThreeManifold) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X.boundary.surface.carrier ℝ 1),
      X.boundary.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
      (∀ a ∈ X.boundary.lagrangian, ∀ b ∈ X.boundary.lagrangian, β a b = 0) ∧
      ∀ L' : Submodule ℝ (singularCohomologyB ℝ X.boundary.surface.carrier ℝ 1),
        X.boundary.lagrangian ≤ L' → (∀ a ∈ L', ∀ b ∈ L', β a b = 0) →
          L' ≤ X.boundary.lagrangian :=
  X.boundary.isLagrangian

/-- The integer is part of the data: two extended 3-manifolds with the same 3-manifold and the
same subspace are equal only if their integers are equal. -/
theorem mk_eq_mk_iff (S : ExtendedSurface)
    (M : BordismB (ClosedOrientedManifold.empty 2) S.surface) (n n' : ℤ) :
    (⟨S, M, n⟩ : ExtendedThreeManifold) = ⟨S, M, n'⟩ ↔ n = n' :=
  ⟨fun h => congrArg ExtendedThreeManifold.weight h, fun h => by rw [h]⟩

/-! ### The 3-sphere -/

/-- The 3-sphere with any integer `n` is an extended 3-manifold: its 3-manifold is the unit
sphere of `ℝ⁴`, which is closed, its boundary is the empty extended surface, with the zero
subspace, and its integer is `n`. -/
theorem exists_threeSphere (n : ℤ) :
    ∃ X : ExtendedThreeManifold,
      X.boundary = ExtendedSurface.empty ∧ X.boundary.lagrangian = ⊥ ∧ X.weight = n ∧
      Nonempty (X.manifold.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      (𝓡∂ (2 + 1)).boundary X.manifold.carrier = ∅ :=
  ⟨⟨ExtendedSurface.empty, sphere 2, n⟩, rfl, rfl, rfl, ⟨Homeomorph.refl _⟩,
    (boundary_manifold_eq_empty_iff _).2
      (inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier))⟩

/-- Every integer is the integer of an extended 3-manifold. -/
theorem exists_weight_eq (n : ℤ) : ∃ X : ExtendedThreeManifold, X.weight = n :=
  ⟨⟨ExtendedSurface.empty, sphere 2, n⟩, rfl⟩

/-- The integer may be negative: there is an extended 3-manifold with the integer `-1`. -/
theorem exists_weight_eq_neg_one : ∃ X : ExtendedThreeManifold, X.weight = -1 :=
  exists_weight_eq (-1)

/-! ### The 3-ball -/

/-- The 3-ball `B³` with the zero subspace and the integer `0` is an extended 3-manifold: its
boundary surface is the sphere `S²`, its subspace is zero, its integer is `0`, and its
3-manifold is carried onto the closed unit ball of space by a smooth injective map which
preserves orientation and carries the boundary surface onto the unit sphere. -/
theorem exists_threeBall :
    ∃ X : ExtendedThreeManifold,
      X.boundary.surface = ClosedOrientedManifold.sphere 2 ∧ X.boundary.lagrangian = ⊥ ∧
      X.weight = 0 ∧
      ∃ ι : X.manifold.carrier → ℝ × ℝ × ℝ,
        ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι ∧ Function.Injective ι ∧
        range ι = {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} ∧
        X.manifold.orientation.Preserves
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) ι ∧
        range (ι ∘ X.manifold.outEnd) = {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1} := by
  obtain ⟨W, ι, -, ⟨h1, h2, h3, h4⟩, h5, -⟩ := CGP.UnitBall.exists_ballBordism
  refine ⟨⟨⟨_, ⊥, ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥⟩, W, 0⟩,
    rfl, rfl, rfl, ι, h1, h2, h3, h4, ?_⟩
  have h6 : ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
      ι (W.outEnd x) = (x.1 0, x.1 1, x.1 2) := fun x => by
    have h := h5 (Manifold.halfLineMk 0) (by simp [Manifold.halfLineMk]) x
    have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
    rw [h0] at h
    show ι (W.outCollar (Manifold.halfLineMk 0, x)) = _
    simpa using h
  have h7 : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    intro v
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    have hx : ‖(x.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simpa using x.2
    show (ι (W.outEnd x)).1 ^ 2 + (ι (W.outEnd x)).2.1 ^ 2 + (ι (W.outEnd x)).2.2 ^ 2 = 1
    rw [h6 x]
    exact (h7 _).1 hx
  · intro hp
    have hp' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp
    have hv : (!₂[p.1, p.2.1, p.2.2] : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_sphere_zero_iff_norm, h7]
      exact hp'
    exact ⟨show (ClosedOrientedManifold.sphere 2).carrier from ⟨_, hv⟩, (h6 _).trans rfl⟩

/-! ### Cylinders -/

section Cylinder

variable (S : ClosedOrientedManifold 2) {L L' : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
  (hL : S.IsLagrangianB L) (hL' : S.IsLagrangianB L') (n : ℤ)

/-- The cylinder `[0, 1] × S` over a closed oriented surface `S`, with a Lagrangian subspace `L`
for the end `{1} × S`, a Lagrangian subspace `L'` for the end `{0} × S` and an integer, is an
extended 3-manifold whose boundary surface is `S` together with `S` with the opposite
orientation: the first copy of `S` in the boundary surface is the end `{1} × S` and the second
one is the end `{0} × S`. -/
theorem cylinder_outEnd (x : S.carrier) :
    cylinderDiffeomorph S
        ((⟨⟨S.sum S.reverse, sumLagrangian L L', hL.sum hL'.reverse⟩, (BordismB.cylinder S).bendIn,
          n⟩ : ExtendedThreeManifold).manifold.outEnd (Sum.inl x)) = (⟨1, by simp⟩, x) ∧
      cylinderDiffeomorph S
        ((⟨⟨S.sum S.reverse, sumLagrangian L L', hL.sum hL'.reverse⟩, (BordismB.cylinder S).bendIn,
          n⟩ : ExtendedThreeManifold).manifold.outEnd (Sum.inr x)) = (⟨0, by simp⟩, x) :=
  ⟨cylinderDiffeomorph_outCollar_zero x, cylinderDiffeomorph_inCollar_zero x⟩

/-- The cylinder over a surface with a point has a non-empty boundary. -/
theorem cylinder_boundary_nonempty [Nonempty S.carrier] :
    ((𝓡∂ (2 + 1)).boundary (⟨⟨S.sum S.reverse, sumLagrangian L L', hL.sum hL'.reverse⟩,
      (BordismB.cylinder S).bendIn, n⟩ : ExtendedThreeManifold).manifold.carrier).Nonempty := by
  rw [boundary_manifold]
  exact ⟨_, ⟨Sum.inl (Classical.arbitrary S.carrier), rfl⟩⟩

end Cylinder

/-- The cylinder over the sphere `S²`: an extended 3-manifold whose boundary is two spheres,
with the zero subspace. -/
theorem exists_cylinder_sphere (n : ℤ) :
    ∃ X : ExtendedThreeManifold,
      X.boundary.surface =
        (ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2).reverse ∧
      X.boundary.lagrangian = ⊥ ∧ X.weight = n ∧
      Nonempty (X.manifold.carrier ≃ₜ
        Icc (0 : ℝ) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have h : (ClosedOrientedManifold.sphere 2).IsLagrangianB ⊥ :=
    ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥
  refine ⟨⟨⟨_, sumLagrangian ⊥ ⊥, h.sum h.reverse⟩,
    (BordismB.cylinder (ClosedOrientedManifold.sphere 2)).bendIn, n⟩, rfl, ?_, rfl,
    ⟨(cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)).toHomeomorph⟩⟩
  have h1 : Subsingleton
      (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have h2 : Subsingleton
      (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).reverse.carrier ℝ 1) := h1
  refine le_antisymm (fun a ha => (Submodule.mem_bot ℝ).2 ?_) bot_le
  exact singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ 1 a
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The lines of the first real cohomology of the torus `ℝ² / ℤ²` spanned by a non-zero class
are Lagrangian. -/
theorem isLagrangianB_flatTorus_span {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1}
    (hu : u ≠ 0) : flatTorus.IsLagrangianB (Submodule.span ℝ {u}) :=
  ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
    Manifold.FlatTorus.isLagrangian_periodForm_span_singleton hu⟩

/-- The cylinder over the torus `ℝ² / ℤ²`, with the lines spanned by two non-zero classes `u`
and `v` for its two ends: an extended 3-manifold whose boundary is two tori. -/
theorem exists_cylinder_flatTorus {u v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1}
    (hu : u ≠ 0) (hv : v ≠ 0) (n : ℤ) :
    ∃ X : ExtendedThreeManifold,
      X.boundary = ⟨flatTorus.sum flatTorus.reverse,
        sumLagrangian (Submodule.span ℝ {u}) (Submodule.span ℝ {v}),
        (isLagrangianB_flatTorus_span hu).sum (isLagrangianB_flatTorus_span hv).reverse⟩ ∧
      X.weight = n ∧
      Nonempty (X.manifold.carrier ≃ₜ Icc (0 : ℝ) 1 × Manifold.FlatTorus 2) :=
  ⟨⟨_, (BordismB.cylinder flatTorus).bendIn, n⟩, rfl, rfl,
    ⟨(cylinderDiffeomorph flatTorus).toHomeomorph⟩⟩

/-! ### The subspace -/

/-- If the boundary surface is the sphere `S²`, as for the 3-ball, the subspace is zero: the
first real cohomology of the sphere vanishes. -/
theorem lagrangian_eq_bot_of_surface_eq_sphere (X : ExtendedThreeManifold)
    (h : X.boundary.surface = ClosedOrientedManifold.sphere 2) : X.boundary.lagrangian = ⊥ := by
  obtain ⟨⟨S, L, hL⟩, M, n⟩ := X
  change S = _ at h
  subst h
  have : Subsingleton
      (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  exact le_antisymm (fun a _ => (Submodule.mem_bot ℝ).2 (Subsingleton.elim _ _)) bot_le

/-- If the 3-manifold is closed, the subspace is zero. -/
theorem lagrangian_eq_bot_of_isEmpty (X : ExtendedThreeManifold)
    [IsEmpty X.boundary.surface.carrier] : X.boundary.lagrangian = ⊥ := by
  have := isEmpty_singularSimplex (X := X.boundary.surface.carrier) 1
  have : Subsingleton (singularCohomologyB ℝ X.boundary.surface.carrier ℝ 1) := by
    unfold singularCohomologyB
    infer_instance
  exact le_antisymm (fun a _ => (Submodule.mem_bot ℝ).2 (Subsingleton.elim _ _)) bot_le

/-- If the boundary surface is the torus `ℝ² / ℤ²` together with the torus with the opposite
orientation, as for the cylinder over the torus, the subspace is neither zero nor the whole
first cohomology. -/
theorem lagrangian_ne_bot_and_ne_top_of_surface_eq_flatTorus_sum (X : ExtendedThreeManifold)
    (h : X.boundary.surface = flatTorus.sum flatTorus.reverse) :
    X.boundary.lagrangian ≠ ⊥ ∧ X.boundary.lagrangian ≠ ⊤ := by
  obtain ⟨⟨S, L, hL⟩, M, n⟩ := X
  change S = _ at h
  subst h
  change L ≠ ⊥ ∧ L ≠ ⊤
  obtain ⟨β, hβ, hiso, hmax⟩ := hL
  have hβ' := hβ.eq ((isIntersectionForm_flatTorus_periodForm ℝ).sum
    (isIntersectionForm_flatTorus_periodForm ℝ).reverse)
  subst hβ'
  obtain ⟨a, ha1, ha2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
    (X := Manifold.FlatTorus 2) (Y := Manifold.FlatTorus 2) ℝ ℝ 1
    (Manifold.FlatTorus.windingClassOne ℝ) 0
  obtain ⟨b, hb1, hb2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
    (X := Manifold.FlatTorus 2) (Y := Manifold.FlatTorus 2) ℝ ℝ 1
    (Manifold.FlatTorus.windingClassTwo ℝ) 0
  have key : ∀ x y : singularCohomologyB ℝ (Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) ℝ 1,
      singularCohomologyB.sumForm (Manifold.FlatTorus.periodForm ℝ)
          (-Manifold.FlatTorus.periodForm ℝ) x y =
        Manifold.FlatTorus.periodForm ℝ
            (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl x)
            (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl y) -
          Manifold.FlatTorus.periodForm ℝ
            (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr x)
            (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr y) := fun x y => by
    rw [singularCohomologyB.sumForm_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      sub_eq_add_neg]
  constructor
  · rintro rfl
    have h := hmax (Submodule.span ℝ {a}) bot_le (by
      intro x hx y hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine (key (r • a) (s • a)).trans ?_
      simp only [map_smul, ha1, ha2, LinearMap.smul_apply, Manifold.FlatTorus.periodForm_self,
        smul_zero, map_zero, sub_zero])
    have ha0 : a = 0 := (Submodule.mem_bot ℝ).1 (h (Submodule.mem_span_singleton_self a))
    rw [ha0, map_zero] at ha1
    exact Manifold.FlatTorus.windingClassOne_ne_zero ℝ ha1.symm
  · rintro rfl
    have h := (key a b).symm.trans (hiso a Submodule.mem_top b Submodule.mem_top)
    rw [ha1, ha2, hb1, hb2, Manifold.FlatTorus.periodForm_windingClassOne_windingClassTwo,
      map_zero, sub_zero] at h
    exact one_ne_zero h

/-! ### Extended bordisms -/

/-- The extended 3-manifolds are the extended bordisms from the empty extended surface to an
extended surface, their boundary: the 3-manifold is the bordism and the integer is the
weight. -/
theorem exists_equiv_sigma_extendedBordismB :
    ∃ e : ExtendedThreeManifold ≃ Σ S : ExtendedSurface, ExtendedBordismB ExtendedSurface.empty S,
      ∀ X : ExtendedThreeManifold, e X = ⟨X.boundary, X.manifold, X.weight⟩ :=
  ⟨⟨fun X => ⟨X.boundary, X.manifold, X.weight⟩, fun W => ⟨W.1, W.2.toBordismB, W.2.weight⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

end BordismB.ExtendedThreeManifoldSanity
