/-
A flat essential disc as a disc of space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusCurves
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelCut
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage

/-!
# A flat disc in space

The placed flat discs of numbers of a piece of space triangulated by a linear map are a polyhedron
with boundedly many pieces.  If they are an essential disc, they are a disc of space whose rim is
its part on the frontier, and that rim is not null-homotopic in a frontier torus.

## Main results

* `LowDimensionalTopology.Tower.isPolyhedronWith_placedDiscs`: the polyhedron.
* `LowDimensionalTopology.Tower.exists_rim_of_flat`: **the rim**.
* `LowDimensionalTopology.Tower.exists_homeomorph_of_triangulation`: the piece as the space of its
  tetrahedra.

This file contains auxiliary lemmas only.
-/

open Set Metric Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open Manifold3 NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The placed flat discs are a polyhedron. -/
theorem isPolyhedronWith_placedDiscs {τ : Type} [Fintype τ] {N : ℕ} {V : τ → Fin 4 → Fin N}
    {x : τ × Fin 10 → ℕ} {w : ℕ} (hw : ∀ i, x i ≤ w) (P : (Fin N → ℝ) →ₗ[ℝ] Space3) :
    IsPolyhedronWith (Fintype.card τ * (7 * (w * (6 + 128 * 200 ^ 12 + 2) ^ 12)))
      (P '' placedBand V x {0}) := by
  classical
  have hcell : ∀ (t : τ) (k : Fin 7) (j : ℕ), IsPolyhedronWith ((6 + 128 * 200 ^ 12 + 2) ^ 12)
      ((fun y : Fin 4 → ℝ => P (placeMap V t y)) ''
        (stdSimplex ℝ (Fin 4) ∩ {y | discLevel x t k y - (j + 1) = 0})) := fun t k j => by
    let f : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ :=
      (∑ b, (LinearMap.proj b).smulRight (discWeight x t k b)).toAffineMap -
        AffineMap.const ℝ _ ((j : ℝ) + 1)
    have hset : {y : Fin 4 → ℝ | discLevel x t k y - (j + 1) = 0} = {y | f y = 0} := by
      ext y
      simp [f, discLevel_eq_sum]
    have hQ : stdSimplex ℝ (Fin 4) =
        convexHull ℝ (range fun b : Fin 4 => (Pi.single b 1 : Fin 4 → ℝ)) :=
      convexHull_rangle_single_eq_stdSimplex ℝ (ι := Fin 4) |>.symm
    rw [hset, hQ]
    refine (HasPiecesOn.isPolyhedronWith_image_slice _ f
      (hasPiecesOn_affine (P.comp (placeMap V t)).toAffineMap _)
      (P.comp (placeMap V t)).continuous_of_finiteDimensional.continuousOn).mono (le_of_eq ?_)
    norm_num
  have hset : P '' placedBand V x {0} = ⋃ t ∈ (Finset.univ : Finset τ),
      ⋃ k ∈ (Finset.univ : Finset (Fin 7)),
        ⋃ j ∈ Finset.range (x (t, k.castLE (by norm_num))),
          (fun y : Fin 4 → ℝ => P (placeMap V t y)) ''
            (stdSimplex ℝ (Fin 4) ∩ {y | discLevel x t k y - (j + 1) = 0}) := by
    ext a
    simp only [mem_iUnion, Finset.mem_univ, Finset.mem_range, exists_true_left, mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨t, y, ⟨k, j, hj, hy⟩, rfl⟩ := mem_iUnion.1 hv
      exact ⟨t, k, j, hj, y, ⟨y.2, hy⟩, rfl⟩
    · rintro ⟨t, k, j, hj, y, ⟨hy, hy0⟩, rfl⟩
      exact ⟨_, mem_iUnion.2 ⟨t, ⟨y, hy⟩, ⟨k, j, hj, hy0⟩, rfl⟩, rfl⟩
  rw [hset, ← Finset.card_univ]
  refine IsPolyhedronWith.biUnion_finset _ fun t _ => ?_
  refine (IsPolyhedronWith.biUnion_finset _ fun k _ =>
    (IsPolyhedronWith.biUnion_finset _ fun j _ => hcell t k j).mono
      (Nat.mul_le_mul_right _ ((Finset.card_range _).trans_le (hw _)))).mono (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin]

/-- Placed flat discs lie in the space of their tetrahedra. -/
theorem placedBand_subset_tetrahedraSpace {τ : Type} {d : ℕ × List (List ℕ)}
    {V : τ → Fin 4 → Fin (d.1 + 1)} (x : τ × Fin 10 → ℕ)
    (hplace : tetrahedraSpace d = ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) :
    placedBand V x {0} ⊆ tetrahedraSpace d := fun u hu => by
  rw [hplace]
  obtain ⟨t, y, -, rfl⟩ := mem_iUnion.1 hu
  exact mem_iUnion.2 ⟨t, _, y.2, rfl⟩

/-- A continuous bijection of a compact set onto a set of a Hausdorff space is a homeomorphism. -/
theorem exists_homeomorph_of_bijOn {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [T2Space W] {f : V → W} {A : Set V} {B : Set W} (hA : IsCompact A) (hf : ContinuousOn f A)
    (hb : BijOn f A B) : ∃ e : A ≃ₜ B, ∀ a, (e a : W) = f a := by
  have := isCompact_iff_compactSpace.1 hA
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := hb.equiv f) (hf.domRestrict.subtype_mk _),
    fun _ => rfl⟩

/-- A piece of space triangulated by a linear map is the space of its tetrahedra. -/
theorem exists_homeomorph_of_triangulation {τ : Type} [Finite τ] {d : ℕ × List (List ℕ)}
    {V : τ → Fin 4 → Fin (d.1 + 1)} {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Space3} {X : Set Space3}
    (hplace : tetrahedraSpace d = ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4))
    (hP : InjOn P (tetrahedraSpace d)) (himg : P '' tetrahedraSpace d = X) :
    IsCompact (tetrahedraSpace d) ∧
      ∃ Φ : tetrahedraSpace d ≃ₜ X, ∀ u, (Φ u : Space3) = P u := by
  have hsp : IsCompact (tetrahedraSpace d) := by
    rw [hplace]
    exact isCompact_iUnion fun t =>
      (isCompact_stdSimplex ℝ _).image (placeMap V t).continuous_of_finiteDimensional
  exact ⟨hsp, exists_homeomorph_of_bijOn hsp P.continuous_of_finiteDimensional.continuousOn
    (himg ▸ hP.bijOn_image)⟩

/-- **The rim of a flat essential disc.**  It is a simple closed curve of the frontier that is not
null-homotopic when the frontier is a torus. -/
theorem exists_rim_of_flat {X : Set Space3} {d : ℕ × List (List ℕ)} {τ : Type}
    {V : τ → Fin 4 → Fin (d.1 + 1)} {x : τ × Fin 10 → ℕ}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Space3} (Φ : tetrahedraSpace d ≃ₜ X)
    (hΦ : ∀ u, (Φ u : Space3) = P u) (hXc : IsClosed X)
    (hman : TopManifold.IsTopologicalManifold 3 X)
    (htorus : Nonempty (frontier X ≃ₜ Circle × Circle))
    (hsub : placedBand V x {0} ⊆ tetrahedraSpace d) (hess : IsEssentialDisc (flatSet V x)) :
    ∃ (j : closedBall (0 : ℂ) 1 → Space3) (γ : C(Circle, frontier X)),
      Continuous j ∧ Injective j ∧ range j = P '' placedBand V x {0} ∧
      (∀ z, j z ∈ frontier X ↔ ‖(z : ℂ)‖ = 1) ∧
      (∀ ζ : Circle, (γ ζ : Space3) = j ⟨ζ, sphere_subset_closedBall ζ.2⟩) ∧
      ¬ γ.Nullhomotopic := by
  obtain ⟨⟨f, hf, hrange, hbd⟩, hno⟩ := hess
  have hfront : ∀ u, u ∈ TopManifold.boundary 3 (tetrahedraSpace d) ↔
      (Φ u : Space3) ∈ frontier X := fun u => by
    have h1 := TopManifold.image_boundary Φ (n := 3)
    rw [boundary_eq_preimage_frontier hman] at h1
    exact (Φ.injective.mem_set_image).symm.trans (Set.ext_iff.1 h1 (Φ u))
  set j : closedBall (0 : ℂ) 1 → Space3 := fun z => Φ (f z) with hj
  have hjc : Continuous j := continuous_subtype_val.comp (Φ.continuous.comp hf.continuous)
  have hjf : ∀ z, j z ∈ frontier X ↔ ‖(z : ℂ)‖ = 1 := fun z =>
    (hfront (f z)).symm.trans (Set.ext_iff.1 hbd z)
  have hji : Injective j := fun a b hab => hf.injective (Φ.injective (Subtype.ext hab))
  let γ : C(Circle, frontier X) := ⟨fun ζ => ⟨j ⟨ζ, sphere_subset_closedBall ζ.2⟩,
    (hjf _).2 (mem_sphere_zero_iff_norm.1 ζ.2)⟩, by fun_prop⟩
  refine ⟨j, γ, hjc, hji, ?_, hjf, fun ζ => rfl, fun hnull => hno ?_⟩
  · ext a
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨f z, ?_, (hΦ _).symm⟩
      have hz : f z ∈ flatSet V x := hrange ▸ mem_range_self z
      rwa [flatSet_eq_preimage_placedBand] at hz
    · rintro ⟨u, hu, rfl⟩
      have hu' : (⟨u, hsub hu⟩ : tetrahedraSpace d) ∈ range f := by
        rw [hrange, flatSet_eq_preimage_placedBand]
        exact hu
      obtain ⟨z, hz⟩ := hu'
      exact ⟨z, by rw [hj]; simp only [hz, hΦ]⟩
  -- a null-homotopic rim bounds a disc of the boundary
  have hinj : Injective γ := fun a b hab => by
    have h' : j ⟨a, sphere_subset_closedBall a.2⟩ = j ⟨b, sphere_subset_closedBall b.2⟩ :=
      congrArg (fun w : frontier X => (w : Space3)) hab
    exact Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) (hji h'))
  obtain ⟨F, hF, hFrim⟩ := exists_disc_of_nullhomotopic htorus.some hinj hnull
  let Ψ : TopManifold.boundary 3 (tetrahedraSpace d) → frontier X :=
    fun u => ⟨Φ u.1, (hfront u.1).1 u.2⟩
  let Ψi : frontier X → TopManifold.boundary 3 (tetrahedraSpace d) := fun a =>
    ⟨Φ.symm ⟨a, hXc.frontier_subset a.2⟩,
      (hfront _).2 (by rw [Φ.apply_symm_apply]; exact a.2)⟩
  have hΨi : IsEmbedding Ψi := IsEmbedding.codRestrict
    (Φ.symm.isEmbedding.comp (IsEmbedding.inclusion hXc.frontier_subset))
    _ fun a => (hfront _).2 (by
      show ((Φ (Φ.symm (Set.inclusion hXc.frontier_subset a))) : Space3) ∈ frontier X
      rw [Φ.apply_symm_apply]
      exact a.2)
  refine ⟨Ψi ∘ F, hΨi.comp hF, ?_⟩
  rw [image_comp, hFrim]
  ext u
  constructor
  · rintro ⟨_, ⟨ζ, rfl⟩, rfl⟩
    show (Ψi (γ ζ)).1 ∈ flatSet V x
    rw [← hrange]
    exact ⟨⟨ζ, sphere_subset_closedBall ζ.2⟩, (Φ.symm_apply_apply _).symm⟩
  · intro hu
    obtain ⟨z, hz⟩ := hrange.symm.subset hu
    have h1 : ‖(z : ℂ)‖ = 1 := (Set.ext_iff.1 hbd z).1 (show f z ∈ TopManifold.boundary 3 _ from
      hz.symm ▸ u.2)
    refine ⟨_, mem_range_self (⟨z, mem_sphere_zero_iff_norm.2 h1⟩ : Circle), ?_⟩
    exact Subtype.ext ((Φ.symm_apply_apply (f z)).trans hz)

end LowDimensionalTopology.Tower
