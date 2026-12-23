/-
Links of a vertex in isomorphic full subcomplexes.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexBase
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.LinearCentres
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Uniqueness
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionExtension

/-!
# Links in isomorphic full subcomplexes

A bijection affine on the faces of a full subcomplex, and an isomorphism onto another, carries the
link of a vertex onto that of its image.  When it respects centres of a derived subdivision it
commutes with leaving out the vertex.

## Main results

* `HandleCalculus.faces_link_restrict`, `HandleCalculus.image_link_of_vertexIso`: the links.
* `HandleCalculus.apply_eraseMap`: the commutation.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet space_restrict IsVertexIso vertexSet
  coe_subset_vertexSet)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {M : SimplicialComplex ℝ E} {M' : SimplicialComplex ℝ F} {f : E → F} {X : Set E} {v : E}

/-- The link in a full subcomplex. -/
theorem faces_link_restrict {T : SimplicialComplex ℝ E} (hvX : v ∈ X) :
    ((restrict T X).link {v}).faces = {t ∈ (T.link {v}).faces | (t : Set E) ⊆ X} := by
  ext t
  refine ⟨fun h ↦ ⟨⟨h.1.1, h.2.1, h.2.2.1⟩, h.1.2⟩,
    fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2.1, ⟨h.1.2.2, ?_⟩⟩⟩
  rw [Finset.coe_union, union_subset_iff]
  exact ⟨by simpa using hvX, h.2⟩

/-- An isomorphism carries the link of a vertex onto that of its image. -/
theorem image_link_of_vertexIso (h : IsVertexIso f M M') (hv : ({v} : Finset E) ∈ M.faces) :
    (M'.link {f v}).faces = Finset.image f '' (M.link {v}).faces := by
  have hvs : ∀ {t : Finset E}, t ∈ M.faces → ∀ z ∈ t, z ∈ vertexSet M := fun ht _ hz ↦
    coe_subset_vertexSet ht hz
  have hvv : v ∈ vertexSet M := hvs hv v (Finset.mem_singleton_self v)
  ext t'
  constructor
  · rintro ⟨ht', hd, hu⟩
    obtain ⟨t, ht, rfl⟩ := h.faces_eq.subset ht'
    obtain ⟨r, hr, hre⟩ := h.faces_eq.subset hu
    refine ⟨t, ⟨ht, Finset.disjoint_singleton_left.2 fun hvt ↦
      Finset.disjoint_singleton_left.1 hd (Finset.mem_image_of_mem f hvt), ?_⟩, rfl⟩
    refine M.down_closed hr (fun z hz ↦ ?_)
      (Finset.singleton_nonempty v |>.mono Finset.subset_union_left)
    have hzs : z ∈ vertexSet M := (Finset.mem_union.1 hz).elim
      (fun hz' ↦ Finset.mem_singleton.1 hz' ▸ hvv) (hvs ht z)
    have hfz : f z ∈ r.image f := hre ▸ (Finset.mem_union.1 hz).elim
      (fun hz' ↦ Finset.mem_union_left _ (Finset.mem_singleton.1 hz' ▸ Finset.mem_singleton_self _))
      fun hz' ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem f hz')
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.1 hfz
    exact h.injOn (hvs hr y hy) hzs hyz ▸ hy
  · rintro ⟨t, ⟨ht, hd, hu⟩, rfl⟩
    refine ⟨h.image_mem ht, Finset.disjoint_singleton_left.2 fun hm ↦ ?_, ?_⟩
    · obtain ⟨z, hz, hzv⟩ := Finset.mem_image.1 hm
      exact Finset.disjoint_singleton_left.1 hd (h.injOn (hvs ht z hz) hvv hzv ▸ hz)
    · simpa [Finset.image_union] using h.image_mem hu

omit [DecidableEq E] in
/-- A bijection affine on the faces maps the space of an isomorphic complex onto it. -/
theorem image_space_of_vertexIso {L : SimplicialComplex ℝ E} {L' : SimplicialComplex ℝ F}
    (hL : L'.faces = Finset.image f '' L.faces)
    (haff : ∀ s ∈ L.faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E))) :
    f '' L.space = L'.space := by
  have hhull : ∀ s ∈ L.faces,
      f '' convexHull ℝ (s : Set E) = convexHull ℝ ((s.image f : Finset F) : Set F) := fun s hs ↦ by
    obtain ⟨g, hg⟩ := haff s hs
    rw [hg.image_eq, Finset.coe_image, (hg.mono (subset_convexHull ℝ _)).image_eq]
    exact AffineMap.image_convexHull (g : E →ᵃ[ℝ] F) _
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact L'.convexHull_subset_space (hL ▸ mem_image_of_mem _ hs)
      (hhull s hs ▸ mem_image_of_mem f hxs)
  · obtain ⟨s', hs', hys⟩ := mem_space_iff.1 hy
    obtain ⟨s, hs, rfl⟩ := hL.subset hs'
    exact image_mono (L.convexHull_subset_space hs) ((hhull s hs).symm ▸ hys)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {K : SimplicialComplex ℝ E}
  {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E} {c' c₁' : Finset F → F}
  {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {X' : Set F}

/-- **Commutation.**  On the part of the base in the subcomplex the isomorphism commutes with
leaving out the vertex, and it carries this part into the base. -/
theorem apply_eraseMap (hv : ({v} : Finset E) ∈ K.faces) (hv' : ({f v} : Finset F) ∈ K'.faces)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hiso : IsVertexIso f (restrict (derived K c hc) X) (restrict (derived K' c' hc') X'))
    (haff : ∀ r ∈ (restrict (derived K c hc) X).faces,
      ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (r : Set E)))
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
    {y : E} (hy : y ∈ chainSet (derived K c hc) c₁ {r | {v} ⊂ r ∧ (r : Set E) ⊆ X}) :
    f y ∈ (upperLink (derived K' c' hc') c₁' hc₁' {f v}).space ∧
      eraseMap {v} hc₁ y ∈ ((restrict (derived K c hc) X).link {v}).space ∧
      eraseMap {f v} hc₁' (f y) = f (eraseMap {v} hc₁ y) := by
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hy
  have hne : C.Nonempty := Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero)
  obtain ⟨t, ht, hle⟩ := hC.exists_top hne
  have hM : ∀ r ∈ C, r ∈ (restrict (derived K c hc) X).faces := fun r hr ↦ ⟨hC.1 r hr, (hCS hr).2⟩
  obtain ⟨g, hg⟩ := haff t (hM t ht)
  have hin : ∀ r ∈ C, c₁ r ∈ convexHull ℝ (t : Set E) := fun r hr ↦
    convexHull_mono (Finset.coe_subset.2 (hle r hr))
      (openFace_subset_convexHull r (hc₁ r (hC.1 r hr)))
  have hve : ∀ r ∈ C, v ∈ r ∧ r.erase v ∈ ((derived K c hc).link {v}).faces := fun r hr ↦
    (erase_mem_link_iff (hC.1 r hr)).2 (hCS hr).1
  have hMe : ∀ r ∈ C, r.erase v ∈ (restrict (derived K c hc) X).faces := fun r hr ↦
    ⟨(hve r hr).2.1, (Finset.coe_subset.2 (Finset.erase_subset v r)).trans (hCS hr).2⟩
  have hine : ∀ r ∈ C, c₁ (r.erase v) ∈ convexHull ℝ ((t.erase v : Finset E) : Set E) :=
    fun r hr ↦ convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset_erase v (hle r hr)))
      (openFace_subset_convexHull _ (hc₁ _ (hMe r hr).1))
  have hvs : ∀ {r : Finset E}, r ∈ C → ∀ z ∈ r, z ∈ vertexSet (restrict (derived K c hc) X) :=
    fun hr _ hz ↦ coe_subset_vertexSet (hM _ hr) hz
  have herase : ∀ r ∈ C, (r.erase v).image f = (r.image f).erase (f v) := fun r hr ↦ by
    ext z
    simp only [Finset.mem_image, Finset.mem_erase]
    exact ⟨fun ⟨x, ⟨hxv, hx⟩, hxz⟩ ↦ ⟨fun h ↦ hxv
        (hiso.injOn (hvs hr x hx) (hvs hr v (hve r hr).1) (hxz.trans h)), x, hx, hxz⟩,
      fun ⟨hzv, x, hx, hxz⟩ ↦ ⟨x, ⟨fun h ↦ hzv (h ▸ hxz.symm), hx⟩, hxz⟩⟩
  have hinj : InjOn (Finset.image f) ↑C :=
    hiso.image_injOn.mono fun r hr ↦ hM r hr
  have hC' : IsFaceChain (derived K' c' hc') (C.image (Finset.image f)) := by
    refine ⟨?_, ?_⟩ <;> simp only [Finset.forall_mem_image]
    · exact fun r hr ↦ (hiso.image_mem (hM r hr)).1
    · exact fun r hr q hq ↦ (hC.2 r hr q hq).imp Finset.image_subset_image
        Finset.image_subset_image
  let l' : Finset F → ℝ := fun p ↦ l (invFunOn (Finset.image f) ↑C p)
  have hl' : ∀ r ∈ C, l' (r.image f) = l r := fun r hr ↦
    congrArg l (hinj.leftInvOn_invFunOn hr)
  have hl'1 : ∑ p ∈ C.image (Finset.image f), l' p = 1 := by
    rw [Finset.sum_image hinj, Finset.sum_congr rfl hl', hl1]
  have hfy : f (∑ r ∈ C, l r • c₁ r) = ∑ p ∈ C.image (Finset.image f), l' p • c₁' p := by
    rw [Finset.sum_image hinj, map_sum_smul_of_affineOn hg (fun r _ ↦ hl r) hl1 hin]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [hl' r hr, hcent r (hM r hr)]
  obtain ⟨g', hg'⟩ := haff _ (hMe t ht)
  refine ⟨?_, ?_, ?_⟩
  · rw [hfy, space_upperLink hc₁']
    refine sum_smul_mem_chainSet (h := fun p ↦ p) (by rwa [Finset.image_id'])
      (fun p hp ↦ ?_) (fun p _ ↦ hl _) hl'1
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.singleton_subset_iff.2
      (Finset.mem_image_of_mem f (hve r hr).1)).ssubset_of_ne fun he ↦ ?_
    have hne' := ((derived K c hc).link {v}).nonempty_of_mem_faces (hve r hr).2
    have := hne'.image f
    rw [herase r hr, ← he, Finset.erase_singleton] at this
    exact Finset.not_nonempty_empty this
  · rw [eraseMap_sum_smul hv hc₁ hC (fun r _ ↦ hl r) hl1]
    refine ((restrict (derived K c hc) X).link {v}).convexHull_subset_space ?_
      ((convex_convexHull ℝ _).sum_mem (fun r _ ↦ hl r) hl1 hine)
    refine ⟨hMe t ht, (hve t ht).2.2.1, (hve t ht).2.2.2, ?_⟩
    rw [← Finset.insert_eq, Finset.insert_erase (hve t ht).1]
    exact (hCS ht).2
  · rw [hfy, eraseMap_sum_smul hv' hc₁' hC' (fun p _ ↦ hl _) hl'1, Finset.sum_image hinj,
      eraseMap_sum_smul hv hc₁ hC (fun r _ ↦ hl r) hl1,
      map_sum_smul_of_affineOn hg' (fun r _ ↦ hl r) hl1 hine]
    exact Finset.sum_congr rfl fun r hr ↦ by
      show l' (r.image f) • _ = _
      rw [hl' r hr, ← herase r hr, hcent _ (hMe r hr)]

end HandleCalculus
