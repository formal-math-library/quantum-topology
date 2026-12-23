/-
State sums seen through a split injective linear map.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Components.StateSum
import Canon.Bridge.Proofs.ShadowStateSum.Descent.Image
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.Descent
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.TransportField

/-!
# State sums of an image

A triangulation of a shadow in the range of a split injective linear map is the image of one
upstairs, with its orientations, frames, regions and line fields, so each state sum of the shadow
is one of the shadow upstairs.

## Main definitions

* `Canon.ShadowRow.pullRegions`, `Canon.ShadowRow.pullFrame`: the data upstairs.

## Main results

* `Canon.ShadowRow.isShadowStateSum_pullback`: the state sum upstairs.
-/

open Set Function Geometry Geometry.SimplicialComplex CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace Canon.ShadowRow

universe w v u uE

variable {E F : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F] {ι : F →L[ℝ] E} {π : E →L[ℝ] F}
  {T₀ : SimplicialComplex ℝ F} {T : SimplicialComplex ℝ E}
  (hπ : LeftInverse π ι) (hT : T.faces = Finset.image ι '' T₀.faces)

include hπ hT

/-- A listing of the complex upstairs gives one of the image. -/
theorem isOrderedFace_comp_iff {n : ℕ} {v : Fin (n + 1) → F} :
    T.IsOrderedFace (ι ∘ v) ↔ T₀.IsOrderedFace v := by
  refine ⟨fun hv => ?_, fun hv => ⟨hπ.injective.comp hv.1, ?_⟩⟩
  · have := (comp_comp_of_isOrderedFace hπ hT hv).1
    rwa [← comp_assoc, hπ.comp_eq_id, id_comp] at this
  · rw [← Finset.image_image, hT]
    exact ⟨_, hv.2, rfl⟩

/-- Singular edges upstairs. -/
theorem isSingularEdge_image_iff {w x : F} :
    T.IsSingularEdge (ι w) (ι x) ↔ T₀.IsSingularEdge w x := by
  obtain rfl : T = T₀.imageOfInjOn ι.toLinearMap hπ.injective.injOn := SimplicialComplex.ext hT
  exact isSingularEdge_imageOfInjOn_iff T₀ ι.toLinearMap hπ.injective w x

omit [DecidableEq F] in
/-- The vertices of the image are in the range. -/
theorem apply_apply_of_mem {s : Finset E} (hs : s ∈ T.faces) {y : E} (hy : y ∈ s) :
    ι (π y) = y := by
  classical
  obtain ⟨s₀, -, rfl⟩ := hT.subset hs
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
  rw [hπ x]

omit [DecidableEq F] in
/-- Both ends of a singular edge of the image are in the range. -/
theorem apply_apply_of_isSingularEdge {w x : E} (hs : T.IsSingularEdge w x) :
    ι (π w) = w ∧ ι (π x) = x :=
  have ⟨⟨_, ht, hw⟩, _, ht', hx⟩ := exists_face_of_isSingularEdge hs
  ⟨apply_apply_of_mem hπ hT ht hw, apply_apply_of_mem hπ hT ht' hx⟩

/-- The branches at a point upstairs. -/
theorem branches_image (w : F) : T.branches (ι w) = ι '' T₀.branches w := by
  refine Set.ext fun y => ⟨fun hy => ⟨π y, ?_, ?_⟩, ?_⟩
  · refine (isSingularEdge_image_iff hπ hT).1 ?_
    rw [(apply_apply_of_isSingularEdge hπ hT hy).2]
    exact hy
  · exact (apply_apply_of_isSingularEdge hπ hT hy).2
  · rintro ⟨x, hx, rfl⟩
    exact (isSingularEdge_image_iff hπ hT).2 hx

/-- Corners come from upstairs. -/
theorem sameCorner_image {w : F} {s t : Finset E} (h : T.SameCorner (ι w) s t) :
    T₀.SameCorner w (s.image π) (t.image π) := by
  have himg : ∀ a : Finset F, (a.image ι).image π = a := fun a => by
    rw [Finset.image_image, hπ.comp_eq_id, Finset.image_id]
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨ha, hb, hac, hbc, z, hz, hwz, hns⟩ := hab
    obtain ⟨a₀, ha₀, rfl⟩ := hT.subset ha
    obtain ⟨b₀, hb₀, rfl⟩ := hT.subset hb
    rw [Finset.card_image_of_injective _ hπ.injective] at hac hbc
    have hzv : ι (π z) = z := apply_apply_of_mem hπ hT ha
      (Finset.mem_of_mem_inter_left (hz.symm ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self z)))
    rw [himg] at ih ⊢
    refine ih.tail ⟨ha₀, hb₀, hac, hbc, π z, ?_, fun e => hwz ?_, fun hs => hns ?_⟩
    · refine Finset.image_injective hπ.injective ?_
      rw [Finset.image_inter _ _ hπ.injective, hz]
      simp [Finset.image_insert, hzv]
    · rw [e, hzv]
    · rw [← hzv]
      exact (isSingularEdge_image_iff hπ hT).2 hs

/-- The orientations of the regions upstairs. -/
def pullRegions (ε : T.RegionOrientation) : T₀.RegionOrientation where
  toFun v := ε.toFun (ι ∘ v)
  toFun_eq_zero v hv := ε.toFun_eq_zero _ fun h => hv ((isOrderedFace_comp_iff hπ hT).1 h)
  toFun_eq_one_or v hv := ε.toFun_eq_one_or _ ((isOrderedFace_comp_iff hπ hT).2 hv)
  toFun_comp_perm v σ := ε.toFun_comp_perm (ι ∘ v) σ
  opposite a b x y hab hns ha hb := by
    have hv : ∀ z, ι ∘ ![z, x, y] = ![ι z, ι x, ι y] := fun z => by
      ext i; fin_cases i <;> rfl
    rw [hv, hv]
    refine ε.opposite _ _ _ _ (hπ.injective.ne hab)
      (fun hs => hns ((isSingularEdge_image_iff hπ hT).1 hs)) ?_ ?_
    · rw [← hv]; exact (isOrderedFace_comp_iff hπ hT).2 ha
    · rw [← hv]; exact (isOrderedFace_comp_iff hπ hT).2 hb

/-- The frame upstairs. -/
def pullFrame (G : T.GermFrame) : T₀.GermFrame where
  side w x i := π (G.side (ι w) (ι x) i)
  isFirst w x := G.isFirst (ι w) (ι x)
  pairNumbering w i := π (G.pairNumbering (ι w) i)
  quadNumbering w i := π (G.quadNumbering (ι w) i)
  side_spec w x hs := by
    have hs' := (isSingularEdge_image_iff hπ hT).2 hs
    obtain ⟨hinj, hmem⟩ := G.side_spec _ _ hs'
    have hfix : ∀ i, ι (π (G.side (ι w) (ι x) i)) = G.side (ι w) (ι x) i := fun i =>
      congrFun (comp_comp_of_isOrderedFace hπ hT (G.isOrderedFace_side hs' i)).2 2
    refine ⟨fun i j e => hinj ?_, fun y => ?_⟩
    · rw [← hfix i, ← hfix j]
      exact congrArg ι e
    · have hv : ι ∘ ![w, x, y] = ![ι w, ι x, ι y] := by ext i; fin_cases i <;> rfl
      rw [← isOrderedFace_comp_iff hπ hT, hv, hmem]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, by simp [hi, hπ y]⟩,
        fun ⟨i, hi⟩ => ⟨i, (hfix i).symm.trans (congrArg ι hi)⟩⟩
  isFirst_spec w x hs := G.isFirst_spec _ _ ((isSingularEdge_image_iff hπ hT).2 hs)
  pair_spec w hw := by
    have hw' : (T.branches (ι w)).ncard = 2 := by
      rw [branches_image hπ hT, ncard_image_of_injective _ hπ.injective, hw]
    obtain ⟨h1, h2⟩ := G.pair_spec _ hw'
    refine ⟨?_, fun j => ?_⟩
    · rw [show (fun i => π (G.pairNumbering (ι w) i)) = π ∘ G.pairNumbering (ι w) from rfl,
        range_comp, h1, branches_image hπ hT, ← image_comp, hπ.comp_eq_id, image_id]
    · have hfix : ∀ i, ι (π (G.pairNumbering (ι w) i)) = G.pairNumbering (ι w) i := fun i =>
        (apply_apply_of_isSingularEdge hπ hT (h1.subset ⟨i, rfl⟩)).2
      simpa [Finset.image_insert, hπ w, hfix] using sameCorner_image hπ hT (h2 j)
  quad_spec w hw := by
    have hw' : (T.branches (ι w)).ncard = 4 := by
      rw [branches_image hπ hT, ncard_image_of_injective _ hπ.injective, hw]
    obtain ⟨h1, h2⟩ := G.quad_spec _ hw'
    refine ⟨?_, fun p q i j hi hj => ?_⟩
    · rw [show (fun i => π (G.quadNumbering (ι w) i)) = π ∘ G.quadNumbering (ι w) from rfl,
        range_comp, h1, branches_image hπ hT, ← image_comp, hπ.comp_eq_id, image_id]
    · have hfix : ∀ i, ι (π (G.quadNumbering (ι w) i)) = G.quadNumbering (ι w) i := fun i =>
        (apply_apply_of_isSingularEdge hπ hT (h1.subset ⟨i, rfl⟩)).2
      simpa [Finset.image_insert, hπ w, hfix] using sameCorner_image hπ hT (h2 p q i j hi hj)

/-- The germs upstairs map to those of the image. -/
theorem isGermMap_pullback (ε : T.RegionOrientation) (G : T.GermFrame) :
    IsGermMap ι (pullRegions hπ hT ε) (pullFrame hπ hT G) ε G where
  injective := hπ.injective
  isOrderedFace _ hv := (isOrderedFace_comp_iff hπ hT).2 hv
  sign _ _ := rfl
  branches_eq w _ := branches_image hπ hT w
  side_eq _ _ hs i := congrFun (comp_comp_of_isOrderedFace hπ hT
    (G.isOrderedFace_side ((isSingularEdge_image_iff hπ hT).2 hs) i)).2 2
  isFirst_iff _ _ _ := Iff.rfl
  pair_eq w hw i := by
    have h := (G.pair_spec (ι w) (by
      rw [branches_image hπ hT, ncard_image_of_injective _ hπ.injective, hw])).1
    exact (apply_apply_of_isSingularEdge hπ hT (h.subset ⟨i, rfl⟩)).2
  quad_eq w hw i := by
    have h := (G.quad_spec (ι w) (by
      rw [branches_image hπ hT, ncard_image_of_injective _ hπ.injective, hw])).1
    exact (apply_apply_of_isSingularEdge hπ hT (h.subset ⟨i, rfl⟩)).2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {κ : Type*} {V : κ → C} {r : κ → k} {θ : 𝟭 C ≅ 𝟭 C}

/-- **The factor upstairs.** -/
theorem vertexEdgeFactor_pullback (hT₀ : T₀.faces.Finite)
    (hX₀ : IsClosedPLSimplePolyhedron T₀.space) (hX : IsClosedPLSimplePolyhedron T.space)
    (ε : T.RegionOrientation) (G : T.GermFrame) (col : Finset E → κ) :
    vertexEdgeFactor k θ V r ε G col =
      vertexEdgeFactor k θ V r (pullRegions hπ hT ε) (pullFrame hπ hT G)
        (fun t => col (t.image ι)) := by
  refine vertexEdgeFactor_eq_of_germMap (isGermMap_pullback hπ hT ε G) (fun _ _ _ => rfl) ?_ ?_
    hT₀ (hT ▸ hT₀.image _) (fun _ _ => valence_eq_two_or_four hT₀ hX₀)
    fun _ _ => valence_eq_two_or_four (hT ▸ hT₀.image _) hX
  · rintro ⟨⟨w, x⟩, hs, hF⟩
    obtain ⟨hw, hx⟩ := apply_apply_of_isSingularEdge hπ hT hs
    refine ⟨⟨(π w, π x), (isSingularEdge_image_iff hπ hT).1 ?_, ?_⟩,
      Subtype.ext (Prod.ext hw hx)⟩
    · rw [hw, hx]; exact hs
    · show G.isFirst (ι (π w)) (ι (π x))
      rw [hw, hx]
      exact hF
  · have hfix : ∀ {w : E}, (T.branches w).ncard ≠ 0 → ι (π w) = w ∧
        (T₀.branches (π w)).ncard = (T.branches w).ncard := fun hw => by
      have h := (apply_apply_of_isSingularEdge hπ hT
        (Set.nonempty_of_ncard_ne_zero hw).choose_spec).1
      refine ⟨h, ?_⟩
      conv_rhs => rw [← h, branches_image hπ hT, ncard_image_of_injective _ hπ.injective]
    rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    · obtain ⟨h, hn⟩ := hfix (w := w) (by omega)
      exact ⟨.inl ⟨π w, hn.trans hw⟩, congrArg Sum.inl (Subtype.ext h)⟩
    · obtain ⟨h, hn⟩ := hfix (w := w) (by omega)
      exact ⟨.inr ⟨π w, hn.trans hw⟩, congrArg Sum.inr (Subtype.ext h)⟩

omit hT in
/-- **The state sum upstairs.** -/
theorem isShadowStateSum_pullback {W₀ : SimplicialComplex ℝ F} {W : SimplicialComplex ℝ E}
    (hW : W.faces = Finset.image ι '' W₀.faces) (hW₀ : W₀.faces.Finite)
    {oW₀ : W₀.Orientation 4} {oW : W.Orientation 4}
    (hoW : ∀ u, W₀.IsOrderedFace u → oW.toFun (ι ∘ u) = oW₀.toFun u) {X : Set E} {z : k}
    (hz : IsShadowStateSum k θ V r oW X z) :
    IsShadowStateSum k θ V r oW₀ (π '' X) z := by
  classical
  obtain ⟨hV, hθ, hr, hr', hX, T, ε, G, L, g, region, hT, rfl, hregion, hg, rfl⟩ := hz
  obtain ⟨hXc, hXW⟩ := HandleCalculus.isCompact_and_subset hX
  have hWfin : W.faces.Finite := hW ▸ hW₀.image _
  have hJι : LeftInvOn π ι W₀.space := fun x _ => hπ x
  obtain ⟨-, hback, hJπ⟩ := HandleCalculus.transport_symm hW₀ hW hJι
  let T₀ := T.imageOfInjOn π.toLinearMap (hJπ.injOn.mono hXW)
  have hT₀ : T₀.faces.Finite := finite_faces_imageOfInjOn _ _ _ hT
  obtain ⟨-, hTim, -⟩ := HandleCalculus.transport_symm (J := π) (J' := ι) (W' := T₀) hT rfl
    fun x hx => hJπ (hXW hx)
  have hsp : T₀.space = π '' T.space := space_imageOfInjOn _ _ _
  have hflat := HandleCalculus.isFlatSimpleSubpolyhedron_image hWfin hback hJπ hX
  have himg : ι '' (π '' T.space) = T.space := HandleCalculus.image_image_inverse hJπ hXW
  have hXc₀ : IsCompact (π '' T.space) := hXc.image π.continuous
  have hX₀W : π '' T.space ⊆ W₀.space :=
    HandleCalculus.space_image hback ▸ image_mono hXW
  have hd : discPoints T.space = ι '' discPoints (π '' T.space) := by
    rw [← HandleCalculus.discPoints_image hW₀ hW hJι hXc₀ hX₀W, himg]
  have hreg : ∀ x ∈ π '' T.space,
      regionAt T.space (ι x) = ι '' regionAt (π '' T.space) x := fun x hx => by
    rw [← HandleCalculus.regionAt_image hW₀ hW hJι hXc₀ hX₀W hx, himg]
  let inX : Regions (π '' T.space) → Regions T.space := fun Y => ⟨ι '' Y.1, by
    obtain ⟨x, hx, hY⟩ := Y.2
    exact ⟨ι x, hd.superset (mem_image_of_mem ι hx), by rw [hY, hreg x hx.1]⟩⟩
  have hbij : Bijective inX := by
    refine ⟨fun Y Y' e => Subtype.ext (hπ.injective.image_injective (congrArg Subtype.val e :)),
      fun Y => ?_⟩
    obtain ⟨x, hx, hY⟩ := Y.2
    obtain ⟨x, hx₀, rfl⟩ := hd.subset hx
    exact ⟨⟨_, x, hx₀, rfl⟩, Subtype.ext (by rw [hY, hreg x hx₀.1])⟩
  let e := Equiv.ofBijective inX hbij
  let region₀ : Finset F → Regions (π '' T.space) := fun t => e.symm (region (t.image ι))
  have hregion₀ : ∀ t ∈ T₀.faces, t.card = 3 →
      (region₀ t).1 = regionAt (π '' T.space) ((3 : ℝ)⁻¹ • ∑ y ∈ t, y) := fun t ht htc => by
    have ht' : t.image ι ∈ T.faces := hTim.superset ⟨t, ht, rfl⟩
    have htc' : (t.image ι).card = 3 := by rw [Finset.card_image_of_injective _ hπ.injective, htc]
    have hmem : ((3 : ℝ)⁻¹ • ∑ y ∈ t, y) ∈ π '' T.space := by
      rw [← hsp]
      refine T₀.convexHull_subset_space ht ?_
      rw [Finset.smul_sum]
      exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num)
        (by simp [Finset.sum_const, htc]) fun y hy => subset_convexHull ℝ _ hy
    refine hπ.injective.image_injective ?_
    show (e (region₀ t)).1 = _
    rw [e.apply_symm_apply, hregion _ ht' htc', ← hreg _ hmem, map_smul, map_sum,
      Finset.sum_image hπ.injective.injOn]
  have hL : ∀ Y : Regions (π '' T.space), ∃ L₀ : RegionLineField oW₀ (π '' T.space) Y.1,
      L₀.gleam = (L (inX Y)).gleam ∧
        L₀.surface.eulerChar = (L (inX Y)).surface.eulerChar := fun Y => by
    have hsub : (inX Y).1 ⊆ T.space := by
      obtain ⟨x, -, hY⟩ := (inX Y).2
      exact hY ▸ fun y hy => (connectedComponentIn_subset _ _ hy).1
    obtain ⟨L₀, hgl, -, hsurf⟩ := HandleCalculus.exists_lineField_image hWfin hback hJπ
      (fun u hu => HandleCalculus.toFun_image_symm hW₀ hW hJι hoW hu) hXc hXW hsub rfl
      (show π '' (ι '' Y.1) = Y.1 by rw [← image_comp, hπ.comp_eq_id, image_id]) (L (inX Y))
    exact ⟨L₀, hgl,
      congrArg (fun p : Σ d, SimplicialComplex ℝ (Fin d → ℝ) => p.2.eulerChar) hsurf⟩
  choose L₀ hgl hχ using hL
  refine ⟨hV, hθ, hr, hr', hflat, T₀, pullRegions hπ hTim ε, pullFrame hπ hTim G, L₀,
    fun Y => g (inX Y), region₀, hT₀, hsp, hregion₀, fun Y => ?_, ?_⟩
  · rw [IsHalfTurnCount, hgl]
    exact hg (inX Y)
  simp only [shadowStateSum]
  refine finsum_eq_of_bijective (fun φ => φ ∘ inX) ((e.arrowCongr (Equiv.refl κ)).symm.bijective)
    fun φ => ?_
  rw [← finprod_comp_equiv e, vertexEdgeFactor_pullback hπ hTim hT₀ (hsp ▸ hflat.1) hX.1]
  have hcol : (fun t => (φ ∘ region) (t.image ι)) = (φ ∘ inX) ∘ region₀ :=
    funext fun t => congrArg φ (e.apply_symm_apply _).symm
  rw [hcol]
  simp only [hχ]
  rfl

end Canon.ShadowRow

end
