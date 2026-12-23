import Canon.Bridge.Proofs.ShadowStateSum.Rows.Germs
import Canon.Bridge.Proofs.ShadowStateSum.Subdivision.Invariance
import Canon.Bridge.Proofs.ShadowStateSum.Value.RegionMap

/-!
# The state sum on a refinement

A triangle of a refinement of a triangulated shadow has the region of the triangle around it, so
colourings of the regions colour both alike and, the vertex-and-edge factor being unchanged by
subdivision, the refinement has the same state sum, for any frames.

## Main results

* `Canon.ShadowRow.shadowStateSum_refinement`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Set Geometry Geometry.SimplicialComplex
  Canon.GluingSpines HandleCalculus.LineField

namespace Canon.ShadowRow

universe w v u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {T T' : SimplicialComplex ℝ E} {X : Set E}

/-- The colours of the regions are constant on corners. -/
theorem region_eq_of_sameCorner (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    {region : Finset E → Regions T.space}
    (hreg : ∀ t ∈ T.faces, t.card = 3 →
      (region t).1 = regionAt T.space ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
    {u : E} {s t : Finset E} (h : T.SameCorner u s t) : region s = region t := by
  induction h with
  | refl => rfl
  | @tail p q _ hpq ih =>
    obtain ⟨hp, hq, hp3, hq3, z, hz, huz, hns⟩ := hpq
    refine ih.trans ?_
    have key : ∀ {r : Finset E}, r ∈ T.faces → r.card = 3 → ({u, z} : Finset E) ⊆ r →
        ∃ a, T.IsOrderedFace ![u, z, a] ∧ ({u, z, a} : Finset E) = r := fun {r} hr hr3 hsub => by
      obtain ⟨a, ha, hau⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({u, z} : Finset E).card < r.card by rw [Finset.card_pair huz, hr3]; norm_num)
      obtain ⟨hau, haz⟩ : a ≠ u ∧ a ≠ z := by simpa using hau
      have he : ({u, z, a} : Finset E) = r := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (hsub (by simp)) (Finset.insert_subset (hsub (by simp))
          (Finset.singleton_subset_iff.2 ha)))
        (by rw [hr3, Finset.card_eq_three.2 ⟨u, z, a, huz, hau.symm, haz.symm, rfl⟩])
      exact ⟨a, isOrderedFace_triple.2 ⟨huz, hau.symm, haz.symm, he ▸ hr⟩, he⟩
    obtain ⟨a, ha, rfl⟩ := key hp hp3 (hz ▸ Finset.inter_subset_left)
    obtain ⟨b, hb, rfl⟩ := key hq hq3 (hz ▸ Finset.inter_subset_right)
    exact region_eq_of_regularEdge hT hX hreg (isRegularEdge_of_isOrderedFace ha hns) ha hb

/-- A triangle of a refinement has the region of the triangle around it. -/
theorem region_eq_of_subset (hT : T.faces.Finite) (hTX : T.space = X)
    (hX : IsClosedPLSimplePolyhedron X) (hT' : T'.faces.Finite) (hTX' : T'.space = X)
    {region region' : Finset E → Regions X}
    (hreg : ∀ t ∈ T.faces, t.card = 3 → (region t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
    (hreg' : ∀ t ∈ T'.faces, t.card = 3 → (region' t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
    {t' t : Finset E} (ht' : t' ∈ T'.faces) (h3' : t'.card = 3) (ht : t ∈ T.faces)
    (h3 : t.card = 3) (hsub : (t' : Set E) ⊆ convexHull ℝ (t : Set E)) :
    region' t' = region t := by
  subst hTX
  refine Subtype.ext ((hreg' t' ht' h3').trans ?_)
  have hd := centroid_mem_discPoints hT' (hTX'.symm ▸ hX) ht' h3'
  rw [hTX'] at hd
  rw [hreg t ht h3]
  refine regionAt_eq_of_mem hT hX ht h3 hd (convexHull_min hsub (convex_convexHull ℝ _)
    (openFace_subset_convexHull t' ⟨fun _ ↦ (3 : ℝ)⁻¹, fun _ _ ↦ by norm_num, by simp [h3'],
      by rw [Finset.smul_sum]⟩))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {θ : 𝟭 C ≅ 𝟭 C}

/-- **The state sum of a refinement** is that of the triangulation, for any frames. -/
theorem shadowStateSum_refinement (hθ : IsRibbon θ)
    (hr2 : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr0 : ∀ i, r i ≠ 0)
    (h : IsSurfaceRefinement T' T) {ε : T.RegionOrientation} {ε' : T'.RegionOrientation}
    (hε : IsInducedOrientation ε ε') (hTX : T.space = X) (hX : IsClosedPLSimplePolyhedron X)
    {region region' : Finset E → Regions X}
    (hreg : ∀ t ∈ T.faces, t.card = 3 → (region t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
    (hreg' : ∀ t ∈ T'.faces, t.card = 3 → (region' t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
    (F : T.GermFrame) (F' : T'.GermFrame) (χ g : Regions X → ℤ) :
    shadowStateSum k θ V r ε' F' region' χ g = shadowStateSum k θ V r ε F region χ g := by
  refine finsum_congr fun φ => congrArg _ ?_
  refine vertexEdgeFactor_subdivision hθ hr2 hr0 h hε (fun t' ht' h3' t ht hsub => ?_)
    (fun w x hwx => ?_) (fun u s t hst => ?_) F F'
  · exact congrArg φ (region_eq_of_subset h.finite hTX hX h.finite' (h.space_eq.trans hTX)
      hreg hreg' ht' h3' ht (h.card_triangle ht' h3' ht hsub) hsub)
  · subst hTX
    exact ncard_branches (isSpineComplex h.finite hX) ⟨(w, x), hwx⟩
  · subst hTX
    exact congrArg φ (region_eq_of_sameCorner h.finite hX hreg hst)

end Canon.ShadowRow

end
