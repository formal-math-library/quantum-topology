/-
State sums of a shadow in two pieces.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Components.Factor
import Canon.Bridge.Proofs.ShadowStateSum.Components.Regions
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.Regions
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.SpineComplex
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.GermFrame
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.RegionWeights

/-!
# The state sum is multiplicative over the pieces

The regions of a shadow in two pieces are those of the pieces, so a colouring is a pair of
colourings and a state sum is the product of state sums of the pieces.

## Main results

* `Canon.ShadowRow.valence_eq_two_or_four`: the valences of singular points.
* `Canon.ShadowRow.IsSplit.exists_isShadowStateSum`: the product.
-/

open Set Geometry Geometry.SimplicialComplex Canon.GluingSpines CategoryTheory MonoidalCategory
  TensorCat

noncomputable section

namespace Canon.ShadowRow

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- In a triangulated simple polyhedron without boundary singular points have valence two or
four. -/
theorem valence_eq_two_or_four {T : SimplicialComplex ℝ E} (hT : T.faces.Finite)
    (h : IsClosedPLSimplePolyhedron T.space) {w x : E} (hs : T.IsSingularEdge w x) :
    (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4 := by
  have hK := isSpineComplex_of_isClosedPLSimplePolyhedron hT h
  have hx := (Geometry.SimplicialComplex.isSingularEdge_iff hT hK).1 hs
  obtain ⟨hxw, he⟩ := pair_mem_faces_of_mem_link hT (Finset.mem_filter.1 hx).1
  obtain ⟨n, hn⟩ := hK.link w (T.down_closed he (by simp) (Finset.singleton_nonempty w))
  rw [Geometry.SimplicialComplex.branches_eq hT hK, Set.ncard_coe_finset, hn.card_branch]
  rcases hn.count with rfl | rfl | rfl
  · exact absurd (Finset.card_eq_zero.1 hn.card_branch) (Finset.ne_empty_of_mem hx)
  · exact .inl rfl
  · exact .inr rfl

variable [FiniteDimensional ℝ E] {W : SimplicialComplex ℝ E} {X A B : Set E}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C] {ι : Type*} [Finite ι] {V : ι → C} {r : ι → k}
  {θ : 𝟭 C ≅ 𝟭 C}

/-- **A state sum is the product of state sums of the pieces.** -/
theorem IsSplit.exists_isShadowStateSum (h : IsSplit W.space A B) {oW : W.Orientation 4}
    (hXW : X ⊆ W.space) (hA : (X ∩ A).Nonempty) (hB : (X ∩ B).Nonempty) {z : k}
    (hz : IsShadowStateSum k θ V r oW X z) :
    ∃ zA zB, IsShadowStateSum k θ V r (restrictOrientation oW A) (X ∩ A) zA ∧
      IsShadowStateSum k θ V r (restrictOrientation oW B) (X ∩ B) zB ∧ z = zA * zB := by
  classical
  obtain ⟨hV, hθ, hr, hr', hX, T, ε, G, L, g, region, hT, rfl, hregion, hg, rfl⟩ := hz
  have hXs : IsSplit T.space A B := h.mono hXW
  -- the data of a piece
  have side : ∀ {A B : Set E} (h : IsSplit W.space A B) (hTs : IsSplit T.space A B),
      (T.space ∩ A).Nonempty →
      ∃ (inA : Regions (T.space ∩ A) → Regions T.space)
        (regionA : Finset E → Regions (T.space ∩ A)),
        (∀ Y, (inA Y).1 = Y.1 ∧ Y.1 ⊆ A) ∧ Finite (Regions (T.space ∩ A)) ∧
        (∀ t ∈ (restrict T A).faces, t.card = 3 → region t = inA (regionA t)) ∧
        IsShadowStateSum k θ V r (restrictOrientation oW A) (T.space ∩ A)
          (shadowStateSum k θ V r (restrictRegions hTs ε) (restrictFrame hTs G) regionA
            (fun Y => (L (inA Y)).surface.eulerChar) fun Y => g (inA Y)) := by
    intro A B h hTs hne
    have hTA : (restrict T A).faces.Finite := hT.subset fun _ hs => hs.1
    have hflat := h.isFlatSimpleSubpolyhedron hXW hX hne ⟨restrict T A, hTA, hTs.space_restrict⟩
    have hin : ∀ Y : Regions (T.space ∩ A),
        (∃ x ∈ discPoints T.space, Y.1 = regionAt T.space x) ∧ Y.1 ⊆ T.space ∧ Y.1 ⊆ A :=
      fun Y => by
      obtain ⟨x, hx, hY⟩ := Y.2
      rw [hTs.discPoints_inter] at hx
      obtain ⟨he, hsub⟩ := hTs.regionAt_inter hx.1 hx.2
      rw [hY, he]
      exact ⟨⟨x, hx.1, rfl⟩, fun y hy => (connectedComponentIn_subset _ _ hy).1, hsub⟩
    let inA : Regions (T.space ∩ A) → Regions T.space := fun Y => ⟨Y.1, (hin Y).1⟩
    have hclosed : IsClosedPLSimplePolyhedron (restrict T A).space := by
      rw [hTs.space_restrict]; exact hflat.1
    obtain ⟨regionA', hregionA'⟩ := exists_regionMap hTA hclosed
    let regionA : Finset E → Regions (T.space ∩ A) := fun t =>
      ⟨(regionA' t).1, hTs.space_restrict ▸ (regionA' t).2⟩
    have hregionA : ∀ t ∈ (restrict T A).faces, t.card = 3 →
        (regionA t).1 = regionAt (T.space ∩ A) ((3 : ℝ)⁻¹ • ∑ y ∈ t, y) := fun t ht htc =>
      (hregionA' t ht htc).trans (by rw [hTs.space_restrict])
    choose L' hgl hχ using fun Y : Regions (T.space ∩ A) =>
      h.exists_regionLineField hXW (L (inA Y)) (hin Y).2.1 (hin Y).2.2
    refine ⟨inA, regionA, fun Y => ⟨rfl, (hin Y).2.2⟩, ?_, fun t ht htc => Subtype.ext ?_, hV, hθ, hr,
      hr', hflat, restrict T A, restrictRegions hTs ε, restrictFrame hTs G, L', fun Y => g (inA Y),
      regionA, hTA, hTs.space_restrict, hregionA, fun Y => ?_, ?_⟩
    · have := ShadowSignature.finite_regions hTA hclosed
      rwa [hTs.space_restrict] at this
    · show (region t).1 = (regionA t).1
      obtain ⟨hx, hxA⟩ : ((3 : ℝ)⁻¹ • ∑ y ∈ t, y) ∈ discPoints T.space ∩ A := by
        rw [← hTs.discPoints_inter, ← hTs.space_restrict]
        exact centroid_mem_discPoints hTA hclosed ht htc
      rw [hregion t ht.1 htc, hregionA t ht htc, (hTs.regionAt_inter hx hxA).1]
    · rw [IsHalfTurnCount, hgl]
      exact hg (inA Y)
    · simp only [hχ]
  obtain ⟨inA, regA, hinA, hfinA, hregA, hsA⟩ := side h hXs hA
  obtain ⟨inB, regB, hinB, hfinB, hregB, hsB⟩ := side h.symm hXs.symm hB
  refine ⟨_, _, hsA, hsB, ?_⟩
  -- the regions are those of the pieces
  have hbij : Function.Bijective (Sum.elim inA inB) := by
    have hne : ∀ Y : Regions T.space, Y.1.Nonempty := fun Y => by
      obtain ⟨x, hx, hY⟩ := Y.2
      exact ⟨x, hY ▸ mem_connectedComponentIn hx⟩
    have hsep : ∀ Y Y', inA Y ≠ inB Y' := fun Y Y' e => by
      obtain ⟨x, hx⟩ := hne (inA Y)
      exact hXs.disjoint.notMem_of_mem_left ((hinA Y).2 ((hinA Y).1.subset hx))
        ((hinB Y').2 ((hinB Y').1.subset (e ▸ hx)))
    constructor
    · rintro (Y | Y) (Y' | Y') e
      · exact congrArg Sum.inl (Subtype.ext (((hinA Y).1.symm.trans
          (congrArg Subtype.val e :)).trans (hinA Y').1))
      · exact absurd e (hsep Y Y')
      · exact absurd e.symm (hsep Y' Y)
      · exact congrArg Sum.inr (Subtype.ext (((hinB Y).1.symm.trans
          (congrArg Subtype.val e :)).trans (hinB Y').1))
    · rintro ⟨D, x, hx, rfl⟩
      rcases hXs.subset_union hx.1 with hxA | hxB
      · exact ⟨.inl ⟨_, x, hXs.discPoints_inter.superset ⟨hx, hxA⟩, rfl⟩, Subtype.ext
          ((hinA _).1.trans (hXs.regionAt_inter hx hxA).1)⟩
      · exact ⟨.inr ⟨_, x, hXs.symm.discPoints_inter.superset ⟨hx, hxB⟩, rfl⟩, Subtype.ext
          ((hinB _).1.trans (hXs.symm.regionAt_inter hx hxB).1)⟩
  let e := Equiv.ofBijective _ hbij
  have : Finite (Regions T.space) := Finite.of_equiv _ e
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite (Regions T.space)
  let _ := Fintype.ofFinite (Regions (T.space ∩ A))
  let _ := Fintype.ofFinite (Regions (T.space ∩ B))
  simp only [shadowStateSum, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.arrowCongr e (Equiv.refl ι)).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ ι)) _ _ fun φ => ?_
  rw [← e.prod_comp, Fintype.prod_sum_type,
    hXs.vertexEdgeFactor_mul hT (fun w x hs => valence_eq_two_or_four hT hX.1 hs) ε G
      (col := φ ∘ region) (colA := (φ ∘ inA) ∘ regA) (colB := (φ ∘ inB) ∘ regB)
      (fun t ht htc => congrArg φ (hregA t ht htc).symm)
      (fun t ht htc => congrArg φ (hregB t ht htc).symm)]
  exact mul_mul_mul_comm _ _ _ _

end Canon.ShadowRow

end
