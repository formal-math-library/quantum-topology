/-
The bijection of the blocks at corresponding triangles of two shadows.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.TriangleChains
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexCones
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.Cap
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.Turning

/-!
# The blocks of triangles

Let the junctions of the block at a triangle of a shadow with the blocks of its edges and vertices
be carried onto those of the image, extending the isomorphism of the shadows.  When the second
coordinate of the image of a longitude does not turn round the centre, this extends to the whole
blocks, again extending the isomorphism.

## Main results

* `HandleCalculus.inter_dualCell_eq_lowChains`: the polyhedron in the block of a triangle.
* `HandleCalculus.exists_triangleBlock`: **the blocks of triangles.**
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet space_restrict IsVertexIso fullSet_derived
  faces_restrict_derived centre_mem_iff)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {X : Set E} {X' : Set F}
  {f : E → F} {σ τ : Finset E}

omit [FiniteDimensional ℝ E] in
/-- The polyhedron meets the block of a triangle in its part inside. -/
theorem inter_dualCell_eq_lowChains (hfull : fullSet K X = X)
    (hX : IsClosedPLSimplePolyhedron X) (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3) (hσX : (σ : Set E) ⊆ X) :
    X ∩ dualCell (derived K c hc) c₁ {c σ} =
      chainSet (derived K c hc) c₁ (lowChains K c σ) := by
  conv_lhs => rw [← hfull]
  rw [fullSet_inter_dualCell hσ hc₁ hσX]
  refine chainSet_congr fun r hr ↦ ⟨fun ⟨hσr, hlow, hup, hA⟩ ↦ ?_, fun hl ↦ ?_⟩
  · have hU : upPart c σ r = {c σ} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hup.1, fun z hz ↦ ?_⟩
      obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ (upPart_mem hc hσ hr hσr).1 hup.1 hz
      have h := card_le_three_of_subset hfull hX hτ (hA τ hτ hz)
      rw [Finset.eq_of_subset_of_card_le (hup.2 τ hτ hz) (by omega)]
    rw [← lowPart_union_upPart (c := c) (σ := σ) (r := r), hU,
      Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hlow.1)]
    exact hlow
  · obtain ⟨hlr, hur⟩ := parts_of_mem_lowChains hc hσ hr hl
    refine ⟨hl.1, hlr.symm ▸ hl, hur.symm ▸ singleton_mem_upChains hc hσ, fun τ hτ hτr ↦ ?_⟩
    rw [hur, Finset.mem_singleton] at hτr
    rwa [hc.injOn hτ hσ hτr]

/-- **The blocks of triangles.**  A bijection of the junctions that extends the isomorphism and
does not turn the longitude extends to the blocks, extending the isomorphism. -/
theorem exists_triangleBlock (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hK' : K'.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hX' : IsFlatSimpleSubpolyhedron X' K'.space)
    (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X'))
    (hf : IsPiecewiseAffineBijOn f X X')
    (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
    (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3) (hσX : (σ : Set E) ⊆ X) {u : E → F}
    (hu : IsPiecewiseAffineBijOn u
      (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ})
      (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K' c' hc') c₁' {f (c σ), f (c τ)}))
    (huf : EqOn u f
      (X ∩ ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ}))
    (huτ : ∀ τ ∈ K.faces, τ ⊂ σ → u '' dualCell (derived K c hc) c₁ {c σ, c τ} =
      dualCell (derived K' c' hc') c₁' {f (c σ), f (c τ)})
    {γ : ℝ → E} (hγ : MarkedSphere.IsLoopParam γ
      (chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})))
    {p₀ : E} (hp₀ : p₀ ∈ chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}})) {ν : F → ℂ}
    (hν : ContinuousOn ν (chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))))
    (hνi : InjOn ν (chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))))
    (hν0 : ν (f (c σ)) = 0)
    (hturn : ∀ x : unitInterval → E,
      (∀ t, x t ∈ ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ}) →
      (∀ t : unitInterval, splitMap σ hc₁ (x t) = (γ t, p₀)) →
      Complex.logChange (fun t ↦ ν (splitMap (σ.image f) hc₁' (u (x t))).2) = 0) :
    ∃ H : E → F, IsPiecewiseAffineBijOn H (dualCell (derived K c hc) c₁ {c σ})
        (dualCell (derived K' c' hc') c₁' {f (c σ)}) ∧
      EqOn H u (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ}) ∧
      EqOn H f (X ∩ dualCell (derived K c hc) c₁ {c σ}) := by
  classical
  have hT := finite_derived (c := c) (hc := hc) hK.1
  have hT' := finite_derived (c := c') (hc := hc') hK'.1
  have hσr : σ ∈ (restrict K X).faces := ⟨hσ, hσX⟩
  obtain ⟨hσ', hσX'⟩ := hiso.image_mem hσr
  have hσ3' : (σ.image f).card = 3 := (hiso.card_image hσr).trans hσ3
  have hcσ : f (c σ) = c' (σ.image f) := (hcc σ hσr).symm
  rw [hcσ] at hu huτ hν0 ⊢
  have hiso₁ : IsVertexIso f (restrict (derived K c hc) X) (restrict (derived K' c' hc') X') := by
    rw [SimplicialComplex.ext (faces_restrict_derived hc hfull),
      SimplicialComplex.ext (faces_restrict_derived hc' hfull')]
    exact hiso.derived _ _ hcc
  have haff₁ : ∀ r ∈ (restrict (derived K c hc) X).faces,
      ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (r : Set E)) := fun r hr ↦ by
    rw [faces_restrict_derived hc hfull] at hr
    obtain ⟨s, hs, hrs⟩ := (isSubdivision_derived _).exists_face r hr
    obtain ⟨g, hg⟩ := haff s hs
    exact ⟨g, hg.mono (convexHull_min hrs (convex_convexHull ℝ _))⟩
  set A := chainSet (derived K c hc) c₁ (lowChains K c σ)
  set RA := chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})
  set D := chainSet (derived K c hc) c₁ (upChains K c σ)
  set RB := chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}})
  set A' := chainSet (derived K' c' hc') c₁' (lowChains K' c' (σ.image f))
  set RA' := chainSet (derived K' c' hc') c₁'
    (lowChains K' c' (σ.image f) \ {{c' (σ.image f)}})
  set D' := chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))
  set RB' := chainSet (derived K' c' hc') c₁'
    (upChains K' c' (σ.image f) \ {{c' (σ.image f)}})
  have hdA : IsPLCell 1 A RA := isPLCell_lowChains hK.1 hσ hσ3 hc₁
  have hdA' : IsPLCell 1 A' RA' := isPLCell_lowChains hK'.1 hσ' hσ3' hc₁'
  have hdD : IsPLCell 1 D RB := isPLCell_upChains_triangle hK hX hσ hσ3 hσX hc₁
  have hdD' : IsPLCell 1 D' RB' := isPLCell_upChains_triangle hK' hX' hσ' hσ3' hσX' hc₁'
  set S := splitMap σ hc₁
  set S' := splitMap (σ.image f) hc₁'
  have hS : IsPiecewiseAffineBijOn S (upperLink (derived K c hc) c₁ hc₁ {c σ}).space
      (RA ×ˢ D ∪ A ×ˢ RB) := isPiecewiseAffineBijOn_splitMap_upperLink hσ hK.1 hc₁
  have hS' : IsPiecewiseAffineBijOn S'
      (upperLink (derived K' c' hc') c₁' hc₁' {c' (σ.image f)}).space
      (RA' ×ˢ D' ∪ A' ×ˢ RB') := isPiecewiseAffineBijOn_splitMap_upperLink hσ' hK'.1 hc₁'
  obtain ⟨Si, hSi, hSinv⟩ := exists_symm_space (finite_upperLink hT) hS
  obtain ⟨Si', hSi', hSinv'⟩ := exists_symm_space (finite_upperLink hT') hS'
  set W := ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ}
  set W' := ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K' c' hc') c₁' {c' (σ.image f), f (c τ)}
  have hτr : ∀ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, τ ∈ (restrict K X).faces := fun τ hτ ↦
    ⟨hτ.1, (Finset.coe_subset.2 hτ.2.subset).trans hσX⟩
  have hW : W = chainSet (derived K c hc) c₁
      (splitChains c σ (lowChains K c σ \ {{c σ}}) (upChains K c σ)) :=
    (space_upperLink_lowRim hσ hc₁).symm
  have hW' : W' = chainSet (derived K' c' hc') c₁'
      (splitChains c' (σ.image f) (lowChains K' c' (σ.image f) \ {{c' (σ.image f)}})
        (upChains K' c' (σ.image f))) := by
    rw [space_upperLink_lowRim hσ' hc₁']
    refine Subset.antisymm (iUnion₂_subset fun τ hτ ↦ ?_) (iUnion₂_subset fun τ' hτ' ↦ ?_)
    · rw [← hcc τ (hτr τ hτ)]
      refine subset_biUnion_of_mem (u := fun τ' ↦
        dualCell (derived K' c' hc') c₁' {c' (σ.image f), c' τ'}) (show τ.image f ∈
          {τ' ∈ K'.faces | τ' ⊂ σ.image f} from ⟨(hiso.image_mem (hτr τ hτ)).1, ?_⟩)
      exact (Finset.image_subset_image hτ.2.subset).ssubset_of_ne fun he ↦
        hτ.2.ne (hiso.image_injOn (hτr τ hτ) hσr he)
    · obtain ⟨τ, hτ, rfl⟩ := hiso.faces_eq.subset (show τ' ∈ (restrict K' X').faces from
        ⟨hτ'.1, (Finset.coe_subset.2 hτ'.2.subset).trans hσX'⟩)
      rw [hcc τ hτ]
      refine subset_biUnion_of_mem (u := fun τ ↦
        dualCell (derived K' c' hc') c₁' {c' (σ.image f), f (c τ)}) (show τ ∈
          {τ ∈ K.faces | τ ⊂ σ} from ⟨hτ.1, ((hiso.image_subset_iff hτ hσr).1
            hτ'.2.subset).ssubset_of_ne fun he ↦ hτ'.2.ne (by rw [he])⟩)
  have hSW : IsPiecewiseAffineBijOn S W (RA ×ˢ D) := by
    rw [hW]
    exact isPiecewiseAffineBijOn_splitMap hσ hK.1 sdiff_subset subset_rfl
  have hSW' : IsPiecewiseAffineBijOn S' W' (RA' ×ˢ D') := by
    rw [hW']
    exact isPiecewiseAffineBijOn_splitMap hσ' hK'.1 sdiff_subset subset_rfl
  have hWU : W ⊆ (upperLink (derived K c hc) c₁ hc₁ {c σ}).space := by
    rw [hW, space_upperLink_eq_union hσ hc₁]
    exact subset_union_left
  have hW'U : W' ⊆ (upperLink (derived K' c' hc') c₁' hc₁' {c' (σ.image f)}).space := by
    rw [hW', space_upperLink_eq_union hσ' hc₁']
    exact subset_union_left
  have hback : ∀ x ∈ W, Si (S x) = x := fun x hx ↦ hSinv.1 (hWU hx)
  have hSiW : IsPiecewiseAffineBijOn Si (RA ×ˢ D) W := by
    refine ⟨hSi.isPiecewiseAffineOn.mono subset_union_left, hSW.bijOn.symm ⟨?_, hback⟩⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hSW.bijOn.surjOn hz
    rw [hback x hx]
  set h := S' ∘ u ∘ Si
  have hh : IsPiecewiseAffineBijOn h (RA ×ˢ D) (RA' ×ˢ D') := hSW'.comp (hu.comp hSiW)
  -- the polyhedron
  have hAX : A ⊆ X := fun x hx ↦
    ((inter_dualCell_eq_lowChains hfull hX.1 hc₁ hσ hσ3 hσX).superset hx).1
  have hS1 : ∀ x ∈ A, S x = (x, c σ) := fun x hx ↦ splitMap_of_lowChains hσ hx
  have hS1' : ∀ y ∈ A', S' y = (y, c' (σ.image f)) := fun y hy ↦ splitMap_of_lowChains hσ' hy
  have hRAW : RA ⊆ W := by
    rw [hW]
    refine chainSet_mono_faces fun r hr hl ↦ ?_
    obtain ⟨hlr, hur⟩ := parts_of_mem_lowChains hc hσ hr hl.1
    exact ⟨hl.1.1, hlr.symm ▸ hl, hur.symm ▸ singleton_mem_upChains hc hσ⟩
  have himg : ∀ {P : Set (Finset E)} {P' : Set (Finset F)}, P ⊆ lowChains K c σ →
      P' ⊆ lowChains K' c' (σ.image f) →
      (∀ r ∈ (restrict (derived K c hc) X).faces, r.image f ∈ P' ↔ r ∈ P) →
      f '' chainSet (derived K c hc) c₁ P = chainSet (derived K' c' hc') c₁' P' := fun hP hP' ↦
    image_chainSet_of_vertexIso hT hc₁ hc₁' hiso₁ haff₁ hcent
      (fun r hr h ↦ coe_subset_of_mem_lowChains hfull hσX hr (hP h))
      (fun r hr h ↦ coe_subset_of_mem_lowChains hfull' hσX' hr (hP' h))
  have hlowiff : ∀ r ∈ (restrict (derived K c hc) X).faces,
      r.image f ∈ lowChains K' c' (σ.image f) ↔ r ∈ lowChains K c σ := fun r hr ↦
    mem_lowChains_image_iff (hc' := hc') hfull hfull' hiso hf hcc hσr hr
  have hsingle : ({c σ} : Finset E) ∈ (restrict (derived K c hc) X).faces :=
    ⟨singleton_mem_derived.2 ⟨σ, hσ, rfl⟩, by
      simpa using (centre_mem_iff hc hfull hσ).2 hσX⟩
  have hfRA : f '' RA = RA' := by
    refine himg sdiff_subset sdiff_subset fun r hr ↦ and_congr (hlowiff r hr) (not_congr ?_)
    rw [mem_singleton_iff, mem_singleton_iff, ← hcσ, ← Finset.image_singleton]
    exact hiso₁.image_injOn.eq_iff hr hsingle
  have hfstar : ∀ τ ∈ {τ ∈ K.faces | τ ⊂ σ},
      f '' chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r} =
        chainSet (derived K' c' hc') c₁'
          {r ∈ lowChains K' c' (σ.image f) | c' (τ.image f) ∈ r} := fun τ hτ ↦
    himg (sep_subset _ _) (sep_subset _ _) fun r hr ↦ and_congr (hlowiff r hr)
      (centre_mem_image_vertex_iff hc hfull hf.bijOn.injOn hcc hr.2 (hτr τ hτ))
  have hstarRA : ∀ τ ∈ {τ ∈ K.faces | τ ⊂ σ},
      chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r} ⊆ RA := fun τ hτ ↦
    (subset_biUnion_of_mem (u := fun τ ↦
      chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r}) hτ).trans
        (lowRim_eq_biUnion hσ hc₁).superset
  -- the pieces of the rim
  have hpiece : ∀ τ ∈ {τ ∈ K.faces | τ ⊂ σ},
      h '' (chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r} ×ˢ D) =
        (f '' chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r}) ×ˢ D' := by
    intro τ hτ
    have hsub : dualCell (derived K c hc) c₁ {c σ, c τ} ⊆ W :=
      subset_biUnion_of_mem (u := fun τ ↦ dualCell (derived K c hc) c₁ {c σ, c τ}) hτ
    rw [← (isPiecewiseAffineBijOn_splitMap_of_subset hσ hK.1 hc₁ hτ.1 hτ.2.subset).bijOn.image_eq,
      image_comp, image_comp, LeftInvOn.image_image (fun x hx ↦ hback x (hsub hx)),
      huτ τ hτ.1 hτ.2, hfstar τ hτ, ← hcc τ (hτr τ hτ)]
    exact (isPiecewiseAffineBijOn_splitMap_of_subset hσ' hK'.1 hc₁'
      (hiso.image_mem (hτr τ hτ)).1 (Finset.image_subset_image hτ.2.subset)).bijOn.image_eq
  -- the division at an edge
  obtain ⟨e, heσ, he2⟩ := Finset.exists_subset_card_eq (show 2 ≤ σ.card by omega)
  have he : e ⊂ σ := heσ.ssubset_of_ne fun h ↦ by rw [h] at he2; omega
  have heK : e ∈ {τ ∈ K.faces | τ ⊂ σ} :=
    ⟨K.down_closed hσ heσ (Finset.card_pos.1 (by omega)), he⟩
  obtain ⟨a, ha, b, -, -, hpq, hmeet, hmera, hnAB, hnBA⟩ :=
    exists_edge_division hσ hσ3 he he2 hc₁
  set A₀ := chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c e ∈ r}
  set A₁ := ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ ∧ τ ≠ e},
    chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r}
  have hcl : IsClosed A₀ ∧ IsClosed A₁ := by
    have : ∀ P, IsClosed (chainSet (derived K c hc) c₁ P) := fun P ↦
      (GluingSpines.isCompact_chainSet hT).isClosed
    refine ⟨this _, ?_⟩
    simp only [A₁, ← chainSet_lowStars hc₁]
    exact this _
  have hcover : A₀ ∪ A₁ = RA := by
    refine Subset.antisymm (union_subset (hstarRA e heK)
      (iUnion₂_subset fun τ hτ ↦ hstarRA τ ⟨hτ.1, hτ.2.1⟩)) fun x hx ↦ ?_
    obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 ((lowRim_eq_biUnion hσ hc₁).subset hx)
    by_cases hte : τ = e
    · subst hte
      exact .inl hxτ
    · exact .inr (mem_biUnion (show τ ∈ {τ ∈ K.faces | τ ⊂ σ ∧ τ ≠ e} from
        ⟨hτ.1, hτ.2, hte⟩) hxτ)
  obtain ⟨α, t₁, hα, ht₁, hα0, hdiv⟩ :=
    MarkedSphere.exists_loop_division hγ hcl.1 hcl.2 hcover hpq hmeet hnAB hnBA
  have hfinj : InjOn f RA := hf.bijOn.injOn.mono (hdA.subset.trans hAX)
  have hα' : MarkedSphere.IsLoopParam (f ∘ α) RA' := hα.map
    ⟨hf.isPiecewiseAffineOn.mono (hdA.subset.trans hAX), hfRA ▸ hfinj.bijOn_image⟩
  have hA₁ : h '' (A₁ ×ˢ D) = (f '' A₁) ×ˢ D' := by
    simp only [A₁, image_iUnion₂, iUnion_prod_const]
    exact iUnion₂_congr fun τ hτ ↦ hpiece τ ⟨hτ.1, hτ.2.1⟩
  have harcs : ∀ I : Set ℝ, α '' I = A₀ ∨ α '' I = A₁ →
      h '' ((α '' I) ×ˢ D) = ((f ∘ α) '' I) ×ˢ D' := fun I hI ↦ by
    rw [image_comp f α]
    rcases hI with hI | hI <;> rw [hI]
    exacts [hpiece e heK, hA₁]
  have haK : ({a} : Finset E) ∈ {τ ∈ K.faces | τ ⊂ σ} :=
    ⟨K.down_closed heK.1 (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a),
      (Finset.singleton_subset_iff.2 (heσ ha)).ssubset_of_ne fun h ↦ by simp [← h] at hσ3⟩
  have hmer : h '' ({α 0} ×ˢ D) = {(f ∘ α) 0} ×ˢ D' := by
    rw [comp_apply, hα0, ← image_singleton (f := f), ← hmera, inter_prod,
      hh.bijOn.injOn.image_inter (prod_mono (hstarRA e heK) subset_rfl)
        (prod_mono (hstarRA _ haK) subset_rfl),
      hpiece e heK, hpiece _ haK, ← inter_prod,
      ← hfinj.image_inter (hstarRA e heK) (hstarRA _ haK)]
  have harc₁ := harcs (Icc 0 t₁) (hdiv.imp And.left And.left)
  have harc₂ := harcs (Icc t₁ 1) (hdiv.symm.imp And.right And.right)
  -- the torus and the lift
  obtain ⟨-, htor₁, htor₂⟩ :=
    MarkedSphere.image_torus hdD hdD' hα hα' ht₁ hh hmer harc₁ harc₂
  have hq : ∀ x ∈ RA, (h (x, p₀)).2 ∈ RB' := fun x hx ↦ by
    have hx' : x ∈ α '' Icc 0 t₁ ∪ α '' Icc t₁ 1 := by
      rwa [← image_union, Icc_union_Icc_eq_Icc ht₁.1.le ht₁.2.le, hα.image]
    rcases hx' with hx | hx
    exacts [(htor₁.subset (mem_image_of_mem h (mk_mem_prod hx hp₀))).2,
      (htor₂.subset (mem_image_of_mem h (mk_mem_prod hx hp₀))).2]
  have hmemRA : ∀ t : unitInterval, γ t ∈ RA := fun t ↦ hγ.image ▸ mem_image_of_mem γ t.2
  have hpair : ∀ t : unitInterval, (γ t, p₀) ∈ RA ×ˢ D := fun t ↦
    ⟨hmemRA t, hdD.subset hp₀⟩
  set x : unitInterval → E := fun t ↦ Si (γ t, p₀)
  have hturn' := hturn x (fun t ↦ hSiW.bijOn.mapsTo (hpair t))
    fun t ↦ hSinv.2 (.inl (hpair t))
  have hqc : Continuous fun t : unitInterval ↦ (h (γ t, p₀)).2 :=
    continuous_snd.comp (hh.isPiecewiseAffineOn.1.comp_continuous
      ((hγ.pl.1.comp_continuous continuous_subtype_val fun t ↦ t.2).prodMk continuous_const)
      hpair)
  have hcen : c' (σ.image f) ∈ D' ∧ c' (σ.image f) ∉ RB' := by
    have hp : ({c' (σ.image f)} : Finset F) ∈ (derived K' c' hc').faces :=
      singleton_mem_derived.2 ⟨_, hσ', rfl⟩
    have hn := (isRadialBase_chainSet hc₁' hp (S := upChains K' c' (σ.image f))
      fun r hr ↦ Finset.singleton_subset_iff.2 hr.1).1
    rw [hc₁'.apply_singleton hp] at hn
    refine ⟨?_, hn⟩
    have := (centre_mem_chainSet_iff hc₁' hp (S := upChains K' c' (σ.image f))).2
      (singleton_mem_upChains hc' hσ')
    rwa [hc₁'.apply_singleton hp] at this
  obtain ⟨β, fl, hβ, hflc, hfll, hfl01⟩ := MarkedSphere.exists_lift_of_logChange_eq_zero hdD' hν
    hνi hcen.1 hcen.2 hν0 hqc (fun t ↦ hq _ (hmemRA t))
    (by simp only [Set.Icc.coe_zero, Set.Icc.coe_one, hγ.closed]) hturn'
  obtain ⟨g, hg, hgγ⟩ := hγ.exists_continuousOn (f := fun t ↦ fl (projIcc 0 1 zero_le_one t))
    (hflc.comp continuous_projIcc).continuousOn (by rw [projIcc_left, projIcc_right]; exact hfl01)
  obtain ⟨G, hG, hGh⟩ := MarkedSphere.exists_cap hdD hdD' hα hα' ht₁ hh hmer harc₁ harc₂ hdA hdA'
    hβ hp₀ hg fun y hy ↦ by
      obtain ⟨t, ht, rfl⟩ := hγ.image.ge hy
      rw [hgγ t ht, projIcc_of_mem _ ht]
      exact hfll ⟨t, ht⟩
  -- the cone
  set ψ := Si' ∘ G ∘ S
  have hψ : IsPiecewiseAffineBijOn ψ (upperLink (derived K c hc) c₁ hc₁ {c σ}).space
      (upperLink (derived K' c' hc') c₁' hc₁' {c' (σ.image f)}).space := hSi'.comp (hG.comp hS)
  have hψu : EqOn ψ u W := fun x hx ↦ by
    show Si' (G (S x)) = u x
    rw [hGh (hSW.bijOn.mapsTo hx)]
    show Si' (S' (u (Si (S x)))) = u x
    rw [hback x hx]
    exact hSinv'.1 (hW'U (hu.bijOn.mapsTo hx))
  have hne : (upperLink (derived K c hc) c₁ hc₁ {c σ}).space.Nonempty :=
    ⟨γ 0, hWU (hRAW (hmemRA 0))⟩
  obtain ⟨H, hH, hHψ, hHval⟩ := exists_vertexCone hT
    (singleton_mem_derived.2 ⟨σ, hσ, rfl⟩) (singleton_mem_derived.2 ⟨_, hσ', rfl⟩) hne hψ
  refine ⟨H, hH, fun x hx ↦ (hHψ (hWU hx)).trans (hψu hx), fun x hx ↦ ?_⟩
  rw [inter_dualCell_eq_lowChains hfull hX.1 hc₁ hσ hσ3 hσX] at hx
  have hp : ({c σ} : Finset E) ∈ (derived K c hc).faces := singleton_mem_derived.2 ⟨σ, hσ, rfl⟩
  rw [chainSet_eq_coneOver hp (singleton_mem_lowChains hc hσ)
    (fun r hr ↦ Finset.singleton_subset_iff.2 hr.1) ⟨γ 0, hmemRA 0⟩,
    hc₁.apply_singleton hp] at hx
  obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hx
  have hyW := hRAW hy
  have hy' : y ∈ convexHull ℝ (σ : Set E) :=
    ((chainSet_lowChains hσ hc₁).subset (hdA.subset hy)).1
  have hcσ' : c σ ∈ convexHull ℝ (σ : Set E) := openFace_subset_convexHull σ (hc σ hσ)
  rw [hHval y (hWU hyW) t ht, hψu hyW, huf ⟨hAX (hdA.subset hy), hyW⟩, ← hcσ]
  obtain ⟨g, hg⟩ := haff σ hσr
  rw [hg ((convex_convexHull ℝ _).add_smul_sub_mem hcσ' hy' ht), hg hy', hg hcσ']
  have hcombo := Convex.combo_affine_apply (f := (g : E →ᵃ[ℝ] F)) (x := c σ) (y := y)
    (show (1 - t) + t = 1 by ring)
  simp only [ContinuousAffineMap.coe_toAffineMap] at hcombo
  rw [show c σ + t • (y - c σ) = (1 - t) • c σ + t • y by module, hcombo]
  module

end HandleCalculus
