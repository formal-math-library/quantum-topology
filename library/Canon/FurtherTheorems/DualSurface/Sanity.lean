/-
Tests for properly embedded surfaces dual to a first cohomology class.
-/
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.Agreement
import Canon.Lemmas.CircleFibration.RegularFibre
import Canon.Lemmas.FurtherTheorems.DualSurface.ProjectionClass
import Canon.Lemmas.FurtherTheorems.DualSurface.Uniqueness
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold3.FibersOverCircle.Sanity
import Canon.Manifold3.ThurstonNormOfHom.Sanity
import Canon.FurtherTheorems.DualSurface
import Canon.TopManifold.Submanifold.Sanity

/-!
# Tests for `FurtherTheorems.DualSurface.IsProperDual`

* Duality: the inverse image of a regular value of a smooth map to the circle is dual to the class
  of the map as soon as it is a compact orientable surface; a compact orientable surface is dual to
  `φ` exactly when it is two-sided and `φ` counts the crossings of loops with it; a connected
  surface determines the class up to sign.
* Homology: in a compact oriented 3-manifold `N` a properly embedded compact orientable surface is
  dual to `φ` exactly when its class in `H₂(N, ∂N)` is the Poincaré–Lefschetz dual of `φ`.
* Position: a dual surface is compact with empty interior, and its boundary is its part on the
  boundary of the 3-manifold.
* Examples: the slices `{p} × F` of `S¹ × F`, among them a meridian disc of the solid torus and the
  closed surfaces `{p} × Σ_g`; `n` parallel slices for the `n`-th multiple of the class; a surface
  for each class of the three-torus.
* The Thurston norm of `φ` is the least complexity of the surfaces dual to `φ`.
* Non-examples: a point; a closed disc in a 3-manifold without boundary; the empty surface for a
  class that is not trivial; a slice of `S¹ × Σ_2` for twice the class of the projection; the plane
  `{p} × ℝ²` in `S¹ × ℝ²`.
-/

namespace FurtherTheorems.DualSurface.Sanity

open Manifold3 Manifold3.ThurstonNormOfHomSanity Surface
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] {x₀ : M} {φ : IntegralFirstCohomology M x₀} {S : Set M}

/-! ### Duality -/

/-- Property.  A compact orientable surface that is a fibre of a map to the circle in the class `φ`,
over a point near which the map is a product, is properly embedded, so dual to `φ`. -/
theorem isProperDual_iff_isDualSurface {c : ℕ} (hS : HasChiMinus S c) :
    IsProperDual φ S ↔ IsDualSurface φ S :=
  ⟨fun h => h.2.2, fun h => ⟨⟨c, hS⟩, isProperSubmanifold_of_isDualSurface h hS, h⟩⟩

/-- Property.  The inverse image of a regular value.  Let `g` be a smooth map from a compact
3-manifold with boundary to the circle that induces `φ`, and let the value `b` be regular for `g`
and for its restriction to the boundary.  If `g⁻¹(b)` is a compact orientable surface, it is dual to
`φ`. -/
theorem isProperDual_preimage_of_regular {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M}
    {φ : IntegralFirstCohomology M x₀} (g : C(M, Circle))
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    (hφ : ∀ γ : FundamentalGroup M x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ) (b : Circle)
    (hb : ∀ x, g x = b → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) g x X ≠ 0) {c : ℕ}
    (hc : HasChiMinus (g ⁻¹' {b}) c) : IsProperDual φ (g ⁻¹' {b}) := by
  obtain ⟨U, h, hU, hbU, hh⟩ := Circle.exists_homeomorph_prod_of_regular hg b hb
  exact (isProperDual_iff_isDualSurface hc).2 ⟨g, b, U, h, hU, hbU, rfl, hh, hφ⟩

/-- Link with intersection numbers.  In a Hausdorff space a compact orientable surface is dual to
`φ` exactly when it has a two-sided collar for which `φ` takes on every loop the algebraic number of
its crossings with the surface. -/
theorem isProperDual_iff_isDual [T2Space M] {c : ℕ} (hS : HasChiMinus S c) :
    IsProperDual φ S ↔ Checks.DualSurface.IsDual φ S :=
  (isProperDual_iff_isDualSurface hS).trans (Checks.DualSurface.isDualSurface_iff_isDual
    (isCompact_iff_compactSpace.2 hS.compactSpace) φ)

/-- Property.  The surfaces dual to `φ` and to `-φ` are the same. -/
theorem isProperDual_inv_iff : IsProperDual φ⁻¹ S ↔ IsProperDual φ S := by
  constructor
  · rintro ⟨⟨c, hc⟩, -, h⟩
    exact (isProperDual_iff_isDualSurface hc).2 ((isDualSurface_inv_iff φ S).1 h)
  · rintro ⟨⟨c, hc⟩, -, h⟩
    exact (isProperDual_iff_isDualSurface hc).2 (isDualSurface_inv h)

/-- Property.  A connected surface is dual to one class only, up to sign. -/
theorem eq_or_eq_inv_of_isProperDual {ψ : IntegralFirstCohomology M x₀} [ConnectedSpace S]
    (hφ : IsProperDual φ S) (hψ : IsProperDual ψ S) : ψ = φ ∨ ψ = φ⁻¹ := by
  obtain ⟨c, hc⟩ := hφ.1
  have := locallyConnectedSpace_of_hasChiMinus hc
  exact eq_or_eq_inv_of_isDualSurface hφ.2.2 hψ.2.2

/-- Property.  A dual surface is a compact subset with empty interior. -/
theorem isCompact_and_interior_eq_empty (h : IsProperDual φ S) : IsCompact S ∧ interior S = ∅ := by
  obtain ⟨c, hc⟩ := h.1
  exact ⟨isCompact_iff_compactSpace.2 hc.compactSpace, interior_eq_empty_of_isDualSurface h.2.2⟩

/-- Property.  The boundary of a dual surface is its part on the boundary of the 3-manifold. -/
theorem mem_boundary_iff (h : IsProperDual φ S) (x : S) :
    x ∈ TopManifold.boundary 2 S ↔ (x : M) ∈ TopManifold.boundary 3 M :=
  h.2.1.mem_boundary_subtype_iff x

/-! ### Examples -/

/-- Value.  The empty surface is dual to the trivial class and to no other. -/
theorem isProperDual_empty_iff (φ : IntegralFirstCohomology M x₀) : IsProperDual φ ∅ ↔ φ = 1 := by
  rw [isProperDual_iff_isDualSurface (ChiMinusSanity.hasChiMinus_empty_set M)]
  refine ⟨eq_one_of_isDualSurface_empty, ?_⟩
  rintro rfl
  exact isDualSurface_empty_one M x₀

/-- Example.  For a compact orientable surface `F` every slice `{p} × F` of `S¹ × F` is dual to the
class of the projection to the circle. -/
theorem isProperDual_slice {F : Type u} [TopologicalSpace F] {c : ℕ} (hF : HasChiMinus F c)
    (x₀ : Circle × F) (p : Circle) :
    IsProperDual ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
      {q : Circle × F | q.1 = p} :=
  (isProperDual_iff_isDualSurface (ChiMinusSanity.hasChiMinus_of_homeomorph (sliceHomeomorph F p)
    hF)).2 (isDualSurface_slice F x₀ p)

/-- Value.  If `F` is connected, the slice `{p} × F` of `S¹ × F` is dual to the class of the
projection to the circle and to its negative, and to no other class. -/
theorem isProperDual_slice_iff {F : Type u} [TopologicalSpace F] [ConnectedSpace F] {c : ℕ}
    (hF : HasChiMinus F c) (x₀ : Circle × F) (p : Circle)
    (φ : IntegralFirstCohomology (Circle × F) x₀) :
    IsProperDual φ {q : Circle × F | q.1 = p} ↔
      φ = (Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀) ∨
      φ = ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))⁻¹ := by
  have := (sliceHomeomorph F p).surjective.connectedSpace (sliceHomeomorph F p).continuous
  refine ⟨eq_or_eq_inv_of_isProperDual (isProperDual_slice hF x₀ p), ?_⟩
  rintro (rfl | rfl)
  · exact isProperDual_slice hF x₀ p
  · exact isProperDual_inv_iff.2 (isProperDual_slice hF x₀ p)

/-- Example.  A surface with boundary: a meridian disc of the solid torus `S¹ × D²` is dual to the
class that counts the turns around the core. -/
theorem isProperDual_meridianDisc (x₀ : Circle × ↥{z : ℂ | ‖z‖ ≤ 1}) (p : Circle) :
    IsProperDual ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
      {q : Circle × ↥{z : ℂ | ‖z‖ ≤ 1} | q.1 = p} :=
  isProperDual_slice ChiMinusSanity.hasChiMinus_closedDisc x₀ p

/-- Example.  In `S¹ × Σ_g` the closed surface `{p} × Σ_g` is dual to the class of the projection.
-/
theorem isProperDual_slice_standard (g : ℕ) (x₀ : Circle × standard g) (p : Circle) :
    IsProperDual ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
      {q : Circle × standard g | q.1 = p} :=
  isProperDual_slice (ChiMinusSanity.hasChiMinus_standard g) x₀ p

/-- Example.  For `n ≠ 0` the `|n|` parallel slices of `S¹ × F` over the solutions of `zⁿ = p` are
dual to the `n`-th multiple of the class of the projection. -/
theorem isProperDual_parallelSlices {F : Type u} [TopologicalSpace F] {c : ℕ} (hF : HasChiMinus F c)
    (x₀ : Circle × F) (p : Circle) {n : ℤ} (hn : n ≠ 0) :
    IsProperDual
      (((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ^ n)
      {q : Circle × F | q.1 ^ n = p} := by
  obtain ⟨e, he⟩ := Circle.exists_trivialization_zpow hn p
  obtain ⟨e', he'⟩ := e.exists_comp_fst (X := F)
  have hp : p ∈ e'.baseSet := he' ▸ he
  obtain ⟨e'', he''⟩ := e'.exists_preimage_singleton hp
  have : Finite ↥((fun z : Circle => z ^ n) ⁻¹' {p}) := (finite_zpow_eq hn p).to_subtype
  have hS := (ChiMinusSanity.hasChiMinus_prod_of_finite hF).of_homeomorph
    (e'.preimageSingletonHomeomorph hp).symm
  refine (isProperDual_iff_isDualSurface hS).2 (isDualSurface_of_trivialization
    ((Circle.zpowMap n).comp ContinuousMap.fst) p e'' (he'' ▸ hp) fun γ => ?_)
  rw [FundamentalGroup.map_comp_apply]
  exact Circle.windingNumber_map_zpow n _ _

/-- Link with `Manifold3.FibersOverCircle`.  A class that fibres over the circle is dual to the
fibres of some fibration. -/
theorem exists_isProperDual_of_fibersOverCircle (h : Manifold3.FibersOverCircle φ) :
    ∃ f : C(M, Circle), (∀ b, ∃ e : Bundle.Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) ∧
      ∀ b, IsProperDual φ (f ⁻¹' {b}) := by
  obtain ⟨f, hf, hfib, hφ⟩ := (fibersOverCircle_iff_fibres_hasChiMinus φ).1 h
  refine ⟨f, hf, fun b => ?_⟩
  obtain ⟨c, hc⟩ := hfib b
  obtain ⟨e, he⟩ := hf b
  exact (isProperDual_iff_isDualSurface hc).2 (isDualSurface_of_trivialization f b e he hφ)

/-- Example.  On the three-torus every class is dual to a surface. -/
theorem exists_isProperDual_torus (x₀ : Circle × Circle × Circle)
    (φ : IntegralFirstCohomology (Circle × Circle × Circle) x₀) : ∃ S, IsProperDual φ S := by
  by_cases hφ : φ = 1
  · exact ⟨∅, (isProperDual_empty_iff φ).2 hφ⟩
  · obtain ⟨f, -, h⟩ :=
      exists_isProperDual_of_fibersOverCircle ((fibersOverCircle_torus_iff x₀ φ).2 hφ)
    exact ⟨_, h 1⟩

/-! ### The Thurston norm -/

/-- Property.  The Thurston norm of `φ` is the least complexity of the properly embedded surfaces
dual to `φ`: it is at most `m` exactly when one of them has complexity at most `m`. -/
theorem thurstonNormOfHom_le_iff_isProperDual (m : ℕ) :
    thurstonNormOfHom φ ≤ m ↔
      ∃ (S : Set M) (c : ℕ), IsProperDual φ S ∧ HasChiMinus S c ∧ c ≤ m := by
  rw [thurstonNormOfHom_le_iff]
  refine exists_congr fun S => exists_congr fun c => ⟨fun h => ?_, fun h => ?_⟩
  · exact ⟨(isProperDual_iff_isDualSurface h.2.1).2 h.1, h.2⟩
  · exact ⟨h.1.2.2, h.2⟩

/-! ### Duality in homology -/

section Homology

open AlgebraicTopology TopManifold Checks.HomologicalDual

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] {x₀ : N}
  {φ : IntegralFirstCohomology N x₀} {S : Set N}

/-- Agreement with Poincaré–Lefschetz duality.  In a compact connected oriented 3-manifold `N`, with
or without boundary, a compact orientable surface is dual to `φ` exactly when it is properly
embedded and, for some orientation of the surface, its fundamental class goes to `φ ∩ [N, ∂N]` in
`H₂(N, ∂N; ℤ)`. -/
theorem isProperDual_iff_isHomologicalDual (o : Manifold.Orientation (𝓡∂ 3) N) {c : ℕ}
    (hS : HasChiMinus S c) : IsProperDual φ S ↔ IsHomologicalDual o φ S :=
  (isProperDual_iff_isDualSurface hS).trans (isDualSurface_iff_isHomologicalDual o hS)

/-- Agreement with `Manifold3.IsRealLefschetzDual`.  It is enough that the image of the fundamental
class of the surface in `H₂(N, ∂N; ℝ)` is the dual of the real class of `φ`. -/
theorem isProperDual_iff_isRealLefschetzDual (o : Manifold.Orientation (𝓡∂ 3) N) {c : ℕ}
    (hS : HasChiMinus S c) :
    IsProperDual φ S ↔ IsProperSubmanifold 3 2 S ∧
      ∃ (h : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, N)) (manifoldBoundary 2 ↥S)
          ((𝓡∂ 3).boundary N))
        (ν : ROrientation ℤ 2 ↥(manifoldBoundary 2 ↥S)ᶜ)
        (ζ : relativeHomology ℤ (Set.univ : Set ↥S) (manifoldBoundary 2 ↥S) (Set.subset_univ _) 2),
        IsRelativeFundamentalClass ν ζ ∧ IsRealLefschetzDual o (realClass φ)
          (relativeHomology.changeCoeff (Int.castRingHom ℝ) Set.univ ((𝓡∂ 3).boundary N)
            (Set.subset_univ _) 2 ((relativeHomology.map ℤ
              (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, N)) (Set.subset_univ _)
              (Set.subset_univ ((𝓡∂ 3).boundary N)) (Set.mapsTo_univ _ _) h 2).hom ζ)) :=
  (isProperDual_iff_isDualSurface hS).trans (isDualSurface_iff_isRealLefschetzDual o hS)

/-- Property.  The Thurston norm of `φ` is the least complexity of a compact orientable surface that
is dual to `φ` in homology. -/
theorem thurstonNormOfHom_eq_iInf_isHomologicalDual (o : Manifold.Orientation (𝓡∂ 3) N) :
    thurstonNormOfHom φ = ⨅ (S : Set N) (c : ℕ) (_ : IsHomologicalDual o φ S) (_ : HasChiMinus S c),
      (c : ℕ∞) :=
  Checks.HomologicalDual.thurstonNormOfHom_eq_iInf_isHomologicalDual o

end Homology

/-! ### Non-examples -/

/-- Non-example.  A point of a 3-manifold is dual to no class. -/
theorem not_isProperDual_singleton (hM : TopManifold.IsTopologicalManifold 3 M)
    (φ : IntegralFirstCohomology M x₀) (x : M) : ¬ IsProperDual φ {x} := fun h =>
  TopManifold.not_isSubmanifold_singleton two_pos x (h.2.1.isSubmanifold hM)

/-- Non-example.  In a 3-manifold without boundary no closed disc is dual to a class: it is not
properly embedded. -/
theorem not_isProperDual_closedDisc (hM : TopManifold.boundary 3 M = ∅)
    (φ : IntegralFirstCohomology M x₀)
    (e : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ S) : ¬ IsProperDual φ S := fun h => by
  have hp : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  have h1 : e ⟨_, hp⟩ ∈ TopManifold.boundary 2 S := by
    rw [← TopManifold.image_boundary e, TopManifold.boundary_closedBall]
    exact ⟨_, by simp, rfl⟩
  have h2 := (mem_boundary_iff h _).1 h1
  rw [hM] at h2
  exact h2

/-- Non-example.  In the solid torus `S¹ × D²` the empty surface is not dual to the class that
counts the turns around the core. -/
theorem not_isProperDual_empty_solidTorus (x₀ : Circle × ↥{z : ℂ | ‖z‖ ≤ 1}) :
    ¬ IsProperDual ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
      (∅ : Set (Circle × ↥{z : ℂ | ‖z‖ ≤ 1})) := fun h => by
  obtain ⟨γ, hγ⟩ := exists_windingNumber_map_fst_eq x₀ (Multiplicative.ofAdd 1)
  have h1 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd 1 :=
    (DFunLike.congr_fun ((isProperDual_empty_iff _).1 h) γ).symm.trans hγ
  exact absurd h1 (by decide)

/-- Non-example.  In `S¹ × Σ_2` the surface `{p} × Σ_2` is not dual to twice the class of the
projection. -/
theorem not_isProperDual_sq (x₀ : Circle × standard 2) (p : Circle) :
    ¬ IsProperDual
      (((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ^ 2)
      {q : Circle × standard 2 | q.1 = p} := fun h => by
  have h1 := thurstonNormOfHom_le h.2.2 (ChiMinusSanity.hasChiMinus_of_homeomorph
    (sliceHomeomorph (standard 2) p) ChiMinusSanity.hasChiMinus_standard_two)
  rw [thurstonNormOfHom_circle_prod_standard_two_sq] at h1
  exact absurd h1 (by decide)

/-- Non-example.  In `S¹ × ℝ²` the plane `{p} × ℝ²` is dual to no class: it is properly embedded and
a fibre of the projection to the circle, but not compact. -/
theorem not_isProperDual_plane (x₀ : Circle × EuclideanSpace ℝ (Fin 2)) (p : Circle)
    (φ : IntegralFirstCohomology (Circle × EuclideanSpace ℝ (Fin 2)) x₀) :
    ¬ IsProperDual φ {q : Circle × EuclideanSpace ℝ (Fin 2) | q.1 = p} := fun ⟨⟨c, hc⟩, _⟩ =>
  ChiMinusSanity.not_hasChiMinus_plane c
    (ChiMinusSanity.hasChiMinus_of_homeomorph (sliceHomeomorph _ p).symm hc)

end FurtherTheorems.DualSurface.Sanity
