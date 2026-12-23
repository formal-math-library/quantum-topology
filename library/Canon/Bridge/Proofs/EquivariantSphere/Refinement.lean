/-
Subdivisions on which given piecewise affine functions on faces are affine.
-/
import Canon.Bridge.Proofs.EquivariantSphere.ManifoldFaces
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement

/-!
# Refinements making functions affine

Finitely many piecewise affine functions, each on a face of a finite complex, are affine on the
faces of one finite subdivision.  A continuous bijection of the space of a finite complex onto a
Hausdorff space is a homeomorphism of its polyhedron.

## Main results

* `EquivariantSphere.exists_subdivision_affineOn`
* `EquivariantSphere.exists_polyhedronHomeomorph`
* `EquivariantSphere.exists_affineMap_eq`: affine maps with given values on independent points.
-/

open Set Filter Topology Canon
open Geometry (SimplicialComplex)

noncomputable section

namespace EquivariantSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous bijection of the space of a finite complex onto a Hausdorff space is a
homeomorphism of the polyhedron. -/
theorem exists_polyhedronHomeomorph {M : Type*} [TopologicalSpace M] [T2Space M]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {f : E → M} (hf : BijOn f K.space univ)
    (hc : ContinuousOn f K.space) : ∃ φ : K.Polyhedron ≃ₜ M, ∀ y, φ y = f y.1 := by
  have : CompactSpace K.space := isCompact_iff_compactSpace.1 <| by
    rw [SimplicialComplex.space]
    exact hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  let b : K.space ≃ M := Equiv.ofBijective (K.space.domRestrict f)
    ⟨fun a b h => Subtype.ext (hf.injOn a.2 b.2 h), fun m => by
      obtain ⟨y, hy, rfl⟩ := hf.surjOn (mem_univ m)
      exact ⟨⟨y, hy⟩, rfl⟩⟩
  let e : K.space ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := b) hc.domRestrict
  exact ⟨e.ofTopologyEq (SimplicialComplex.iSup_coinduced_eq_of_finite hK) rfl,
    fun y => Homeomorph.ofTopologyEq_apply _ _ _ y⟩

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An affine map takes given values on affinely independent points. -/
theorem exists_affineMap_eq {t : Finset E} (ht : AffineIndependent ℝ ((↑) : t → E))
    (b : E → F) : ∃ g : E →ᴬ[ℝ] F, ∀ v ∈ t, g v = b v := by
  classical
  let Λ : (t → ℝ) →ₗ[ℝ] E × ℝ := Fintype.linearCombination ℝ fun v : t => ((v : E), (1 : ℝ))
  have hker : LinearMap.ker Λ = ⊥ := LinearMap.ker_eq_bot'.2 fun w hw => funext fun v => by
    rw [Fintype.linearCombination_apply] at hw
    have h2 : ∑ v : t, w v = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hw
    have h1 : ∑ v : t, w v • (v : E) = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hw
    exact affineIndependent_iff.1 ht Finset.univ w h2 h1 v (Finset.mem_univ _)
  obtain ⟨R, hR⟩ := Λ.exists_leftInverse_of_injective hker
  let β : E × ℝ →ₗ[ℝ] F := (Fintype.linearCombination ℝ fun v : t => b v).comp R
  let g : E →ᵃ[ℝ] F :=
    β.toAffineMap.comp ((AffineMap.id ℝ E).prod (AffineMap.const ℝ E (1 : ℝ)))
  refine ⟨⟨g, g.continuous_of_finiteDimensional⟩, fun v hv => ?_⟩
  have hΛ : Λ (Pi.single ⟨v, hv⟩ 1) = (v, 1) := by
    rw [Fintype.linearCombination_apply_single, one_smul]
  show β (v, 1) = b v
  rw [LinearMap.comp_apply, ← hΛ, ← LinearMap.comp_apply R Λ, hR, LinearMap.id_apply,
    Fintype.linearCombination_apply_single, one_smul]

/-- Finitely many piecewise affine functions on faces become affine on the faces of one finite
subdivision, and the old faces are full in it. -/
theorem exists_subdivision_affineOn [FiniteDimensional ℝ F] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) {ι : Type*} [Finite ι] (t : ι → Finset E) (f : ι → E → F)
    (hf : ∀ i, IsPiecewiseAffineOn (f i) (convexHull ℝ (t i : Set E))) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      (∀ u ∈ K'.faces, ∀ s ∈ K.faces, (openFace u ∩ convexHull ℝ (s : Set E)).Nonempty →
        convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      ∀ i, ∀ u ∈ K'.faces, convexHull ℝ (u : Set E) ⊆ convexHull ℝ (t i : Set E) →
        ∃ g : E →ᴬ[ℝ] F, EqOn (f i) g (convexHull ℝ (u : Set E)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨L₀, hL₀⟩ := exists_isSignClosed_convexHull hK
  choose P hP hcov haff using fun i =>
    (hf i).exists_polyhedral_cover (convex_convexHull ℝ _)
      ((t i).finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  let L := L₀ ∪ Finset.univ.biUnion fun i => (hP i).toFinset.biUnion id
  have hL : ∀ s ∈ K.faces, IsSignClosed L (convexHull ℝ (s : Set E)) := fun s hs =>
    (hL₀ s hs).mono Finset.subset_union_left
  refine ⟨signComplex L K.space, finite_faces_signComplex _ _,
    isSubdivision_signComplex hL (isBounded_space hK),
    fun u hu s hs h => convexHull_subset_of_openFace_inter (hL s hs) hu h, fun i u hu hui => ?_⟩
  obtain ⟨y, hy, htop⟩ := exists_top_signComplex hu
  obtain ⟨Q, hQ, hyQ⟩ := hcov i y (hui (subset_convexHull ℝ _ (Finset.mem_coe.2 hy)))
  obtain ⟨g, hg⟩ := haff i Q hQ
  refine ⟨g, fun z hz => hg ⟨hui hz, isSignClosed_halfSpaceInter (fun ℓ hℓ => ?_) y hyQ z
    (htop z hz)⟩⟩
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_biUnion.2 ⟨Q, (hP i).mem_toFinset.2 hQ, hℓ⟩⟩)

end EquivariantSphere
