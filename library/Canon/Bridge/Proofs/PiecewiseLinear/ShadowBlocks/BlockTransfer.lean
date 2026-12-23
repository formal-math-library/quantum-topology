/-
An isomorphism of full subcomplexes in the split blocks.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.Blocks
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.LinearCentres
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Uniqueness

/-!
# Transfer of split blocks

An isomorphism of full subcomplexes that respects the centres commutes with cutting the chains
through the centre of a face into their parts inside and around the face.  So it commutes with
splitting the part of the block of the face in the subcomplex as a product.

## Main results

* `HandleCalculus.derived_isVertexIso`: the isomorphism of derived subdivisions.
* `HandleCalculus.parts_image`: the parts of an image.
* `HandleCalculus.splitMap_map`: the commutation.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet IsVertexIso centre_mem_iff fullSet_derived
  faces_restrict_derived)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {X : Set E} {X' : Set F}
  {f : E → F} {σ : Finset E}

omit [FiniteDimensional ℝ E] in
/-- An isomorphism of full subcomplexes that respects the centres is one of their derived
subdivisions, affine on the faces there. -/
theorem derived_isVertexIso {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F}
    {c : Finset E → E} {c' : Finset F → F} (hc : IsCentreMap K c) (hc' : IsCentreMap K' c')
    (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X'))
    (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s)) :
    IsVertexIso f (restrict (derived K c hc) X) (restrict (derived K' c' hc') X') ∧
      ∀ r ∈ (restrict (derived K c hc) X).faces,
        ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (r : Set E)) := by
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [SimplicialComplex.ext (faces_restrict_derived hc hfull),
      SimplicialComplex.ext (faces_restrict_derived hc' hfull')]
    exact hiso.derived _ _ hcc
  rw [faces_restrict_derived hc hfull] at hr
  obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 hr
  obtain ⟨t, ht, hle⟩ := hC.exists_top hne
  obtain ⟨g, hg⟩ := haff t (hC.1 t ht)
  refine ⟨g, hg.mono (convexHull_min ?_ (convex_convexHull ℝ _))⟩
  rw [Finset.coe_image]
  rintro _ ⟨q, hq, rfl⟩
  exact convexHull_mono (Finset.coe_subset.2 (hle q hq))
    (openFace_subset_convexHull q (hc q (hC.1 q hq).1))

variable (hfull : fullSet K X = X) (hiso : IsVertexIso f (restrict K X) (restrict K' X'))
  (hinj : InjOn f X) (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
  (hσ : σ ∈ K.faces) (hσX : (σ : Set E) ⊆ X)

include hfull hiso hinj hcc hσ hσX

omit [FiniteDimensional ℝ E] in
/-- The parts of the image of a chain in the subcomplex are the images of its parts. -/
theorem parts_image {r : Finset E} (hr : r ∈ (derived K c hc).faces) (hrX : (r : Set E) ⊆ X)
    (hσr : c σ ∈ r) (hr' : r.image f ∈ (derived K' c' hc').faces) :
    lowPart c' (σ.image f) (r.image f) = (lowPart c σ r).image f ∧
      upPart c' (σ.image f) (r.image f) = (upPart c σ r).image f := by
  have hσ' : σ.image f ∈ K'.faces := (hiso.image_mem ⟨hσ, hσX⟩).1
  have hσr' : c' (σ.image f) ∈ r.image f :=
    hcc σ ⟨hσ, hσX⟩ ▸ Finset.mem_image_of_mem f hσr
  have key : ∀ z ∈ r, ∃ τ ∈ K.faces, c τ = z ∧ τ.image f ∈ K'.faces ∧
      c' (τ.image f) = f z ∧ (τ.image f ⊆ σ.image f ↔ τ ⊆ σ) ∧
      (σ.image f ⊆ τ.image f ↔ σ ⊆ τ) := fun z hz ↦ by
    obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ hr hσr hz
    have hτX : (τ : Set E) ⊆ X := (centre_mem_iff hc hfull hτ).1 (hrX hz)
    exact ⟨τ, hτ, rfl, (hiso.image_mem ⟨hτ, hτX⟩).1, hcc τ ⟨hτ, hτX⟩,
      Finset.image_subset_image_iff_of_injOn (hinj.mono (by simp [hτX, hσX]))
        (Finset.subset_union_left (s₂ := σ)) Finset.subset_union_right,
      Finset.image_subset_image_iff_of_injOn (hinj.mono (by simp [hτX, hσX]))
        (Finset.subset_union_right (s₁ := τ)) Finset.subset_union_left⟩
  constructor
  · ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hy).1
      obtain ⟨τ, hτ, rfl, hτ', he, hle, -⟩ := key z hz
      rw [← he, mem_lowPart hc' hσ' hτ'] at hy
      exact Finset.mem_image_of_mem f ((mem_lowPart hc hσ hτ).2 ⟨hz, hle.1 hy.2⟩)
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      have hzr := (Finset.mem_inter.1 hz).1
      obtain ⟨τ, hτ, rfl, hτ', he, hle, -⟩ := key z hzr
      rw [← he, mem_lowPart hc' hσ' hτ']
      exact ⟨he.symm ▸ Finset.mem_image_of_mem f hzr, hle.2 ((mem_lowPart hc hσ hτ).1 hz).2⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hy).1
      obtain ⟨τ, hτ, rfl, hτ', he, -, hge⟩ := key z hz
      rw [← he, mem_upPart hc' hσ' hr' hσr' hτ'] at hy
      exact Finset.mem_image_of_mem f ((mem_upPart hc hσ hr hσr hτ).2 ⟨hz, hge.1 hy.2⟩)
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      have hzr := (Finset.mem_sdiff.1 hz).1
      obtain ⟨τ, hτ, rfl, hτ', he, -, hge⟩ := key z hzr
      rw [← he, mem_upPart hc' hσ' hr' hσr' hτ']
      exact ⟨he.symm ▸ Finset.mem_image_of_mem f hzr,
        hge.2 ((mem_upPart hc hσ hr hσr hτ).1 hz).2⟩

/-- **Commutation.**  On the block the isomorphism goes into the block of the image face and
commutes with splitting. -/
theorem splitMap_map [FiniteDimensional ℝ F] (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hiso₁ : IsVertexIso f (restrict (derived K c hc) X) (restrict (derived K' c' hc') X'))
    (haff₁ : ∀ r ∈ (restrict (derived K c hc) X).faces,
      ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (r : Set E)))
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
    {x : E} (hx : x ∈ X ∩ dualCell (derived K c hc) c₁ {c σ}) :
    f x ∈ dualCell (derived K' c' hc') c₁' {c' (σ.image f)} ∧
      splitMap (σ.image f) hc₁' (f x) =
        (f (splitMap σ hc₁ x).1, f (splitMap σ hc₁ x).2) := by
  have hx' : x ∈ chainSet (derived K c hc) c₁ ({r | ({c σ} : Finset E) ⊆ r} ∩ {r | (r : Set E) ⊆ X}) := by
    rw [← chainSet_inter hc₁]
    refine ⟨dualCell_eq_chainSet.subset hx.2, ?_⟩
    rw [chainSet_eq_biUnion (S := {r | (r : Set E) ⊆ X}) hc₁
      fun r hr q hq _ ↦ (Finset.coe_subset.2 hq).trans hr]
    exact (fullSet_derived hc hfull).superset hx.1
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx'
  have hM : ∀ r ∈ C, r ∈ (restrict (derived K c hc) X).faces := fun r hr ↦
    ⟨hC.1 r hr, (hCS hr).2⟩
  obtain ⟨t, ht, hle⟩ := hC.exists_top (Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero))
  obtain ⟨g, hg⟩ := haff₁ t (hM t ht)
  have hmem : ∀ r ∈ C, ∀ q ⊆ r, q.Nonempty → c₁ q ∈ convexHull ℝ (t : Set E) :=
    fun r hr q hq hne ↦ convexHull_mono (Finset.coe_subset.2 (hq.trans (hle r hr)))
      (openFace_subset_convexHull q (hc₁ q ((derived K c hc).down_closed (hC.1 r hr) hq hne)))
  have hval : ∀ p : Finset E → Finset E, (∀ r ∈ C, p r ⊆ r ∧ (p r).Nonempty) →
      f (∑ r ∈ C, l r • c₁ (p r)) = ∑ r ∈ C, l r • c₁' ((p r).image f) := fun p hp ↦ by
    rw [map_sum_smul_of_affineOn hg (fun r _ ↦ hl r) hl1
      fun r hr ↦ hmem r hr _ (hp r hr).1 (hp r hr).2]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hcent _ ((restrict (derived K c hc) X).down_closed (hM r hr) (hp r hr).1 (hp r hr).2)]
  have hσC : ∀ r ∈ C, c σ ∈ r := fun r hr ↦ Finset.singleton_subset_iff.1 (hCS hr).1
  have himg : ∀ r ∈ C, r.image f ∈ (derived K' c' hc').faces ∧ c' (σ.image f) ∈ r.image f :=
    fun r hr ↦ ⟨(hiso₁.image_mem (hM r hr)).1,
      hcc σ ⟨hσ, hσX⟩ ▸ Finset.mem_image_of_mem f (hσC r hr)⟩
  have hC' : IsFaceChain (derived K' c' hc') (C.image fun r ↦ r.image f) := by
    refine ⟨?_, ?_⟩ <;> simp only [Finset.forall_mem_image]
    · exact fun r hr ↦ (himg r hr).1
    · exact fun r hr q hq ↦ (hC.2 r hr q hq).imp Finset.image_subset_image
        Finset.image_subset_image
  have hfx := hval (fun r ↦ r) fun r hr ↦ ⟨subset_rfl, ⟨_, hσC r hr⟩⟩
  rw [hfx]
  refine ⟨?_, ?_⟩
  · rw [dualCell_eq_chainSet]
    exact sum_smul_mem_chainSet hC' (fun r hr ↦ Finset.singleton_subset_iff.2 (himg r hr).2)
      (fun r _ ↦ hl r) hl1
  · have hinjC : InjOn (fun r : Finset E ↦ r.image f) ↑C := fun r hr q hq h ↦ by
      refine Finset.coe_injective ?_
      have h' := congrArg (fun s : Finset F ↦ (s : Set F)) h
      simp only [Finset.coe_image] at h'
      exact (hinj.image_eq_image_iff (hM r hr).2 (hM q hq).2).1 h'
    rw [splitMap_sum_smul hC (fun r _ ↦ hl r) hl1]
    refine (vertexMap_sum_smul hc₁' (h := fun r : Finset E ↦ r.image f) hC' (fun r _ ↦ hl r) hl1
      _).trans ?_
    rw [hval (lowPart c σ) fun r hr ↦ ⟨Finset.inter_subset_left,
        ⟨_, (mem_lowPart hc hσ hσ).2 ⟨hσC r hr, subset_rfl⟩⟩⟩,
      hval (upPart c σ) fun r hr ↦ ⟨Finset.sdiff_subset,
        ⟨_, (mem_upPart hc hσ (hC.1 r hr) (hσC r hr) hσ).2 ⟨hσC r hr, subset_rfl⟩⟩⟩]
    simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
    constructor <;> refine Finset.sum_congr rfl fun r hr ↦ ?_ <;>
      obtain ⟨hlo, hup⟩ := parts_image hfull hiso hinj hcc hσ hσX (hC.1 r hr) (hM r hr).2
        (hσC r hr) (hc' := hc') (himg r hr).1 <;>
      rw [hc₁'.injOn.leftInvOn_invFunOn (himg r hr).1] <;> simp only [hlo, hup]

end HandleCalculus
