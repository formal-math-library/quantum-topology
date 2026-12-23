import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Complex
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Other.Proofs.Lemmas.Manifold.PL.SubdividedSurface
import Mathlib.Topology.Separation.Connected

/-!
# The sides of a level as unions of cells

A subdivision along the affine functions on the faces makes the two sides of a level and the level
unions of cells.  The points of one sign are dense on their closed side in each face of the coarse
complex.

* `Canon.Ends.exists_subdivision_sides`: the subdivision.
* `Canon.Ends.mem_closure_openFace_neg`, `mem_closure_openFace_pos`: density.
* `Canon.Ends.cellEulerSum_of_finite`, `hasPLEulerChar_convexHull`: two Euler characteristics.
-/

noncomputable section

open Set Topology Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K₀ K : SimplicialComplex ℝ E}
  {P : E → ℝ} {r s : Finset E} {y : E}

/-- The sides and the level of a face are convex. -/
theorem convex_sides_inter [FiniteDimensional ℝ E] (hr : r ∈ K.faces) :
    Convex ℝ (levelSet K P ∩ convexHull ℝ (r : Set E)) ∧
      Convex ℝ (nonposSet K P ∩ convexHull ℝ (r : Set E)) := by
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hr) P
  have key : ∀ S : Set ℝ, Convex ℝ S →
      Convex ℝ ({z | z ∈ K.space ∧ vertexMap K P z ∈ S} ∩ convexHull ℝ (r : Set E)) := by
    intro S hS
    have : {z | z ∈ K.space ∧ vertexMap K P z ∈ S} ∩ convexHull ℝ (r : Set E) =
        (g ⁻¹' S) ∩ convexHull ℝ (r : Set E) := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
      exact ⟨fun h ↦ ⟨vertexMap_eq_affine hr h.2 hg ▸ h.1.2, h.2⟩,
        fun h ↦ ⟨⟨K.convexHull_subset_space hr h.2, (vertexMap_eq_affine hr h.2 hg).symm ▸ h.1⟩,
          h.2⟩⟩
    rw [this]
    exact (hS.affine_preimage g.toAffineMap).inter (convex_convexHull ℝ _)
  exact ⟨key {0} (convex_singleton 0), key (Iic 0) (convex_Iic 0)⟩

/-- A point on the level of an open face sees vertices of both signs. -/
theorem exists_neg_of_eq_zero (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0) (hr : r ∈ K.faces)
    (hy : y ∈ openFace r) (h0 : vertexMap K P y = 0) :
    (∃ a ∈ r, P a < 0) ∧ ∃ b ∈ r, 0 < P b := by
  rw [vertexMap_eq_sum hr (openFace_subset_convexHull r hy)] at h0
  have hw : ∀ w ∈ r, 0 < bary K w y := fun w hw ↦ (bary_pos_iff hr hy w).2 hw
  constructor <;> by_contra! h
  · exact (Finset.sum_pos (fun w hw' ↦ smul_pos (hw w hw') (lt_of_le_of_ne (h w hw')
      (hP r hr w hw').symm)) (K.nonempty_of_mem_faces hr)).ne' h0
  · exact (Finset.sum_neg (fun w hw' ↦ smul_neg_of_pos_of_neg (hw w hw') (lt_of_le_of_ne (h w hw')
      (hP r hr w hw'))) (K.nonempty_of_mem_faces hr)).ne h0

variable [FiniteDimensional ℝ E]

/-- **A subdivision in which the sides and the level are unions of cells.** -/
theorem exists_subdivision_sides (hK : K.faces.Finite) (P : E → ℝ) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      IsCellUnion K' (nonposSet K P) ∧ IsCellUnion K' (nonnegSet K P) ∧
      IsCellUnion K' (levelSet K P) := by
  classical
  choose g hg using fun r : K.faces ↦ exists_affine_interpolation (K.indep r.2) P
  have := hK.fintype
  obtain ⟨K', hK', hsub, hsign, -⟩ := exists_subdivision hK (Finset.univ.image g)
    (S := ∅) finite_empty
  refine ⟨K', hK', hsub, ?_⟩
  suffices key : ∀ S : Set SignType, IsClosed {t : ℝ | SignType.sign t ∈ S} →
      IsCellUnion K' {z | z ∈ K.space ∧ SignType.sign (vertexMap K P z) ∈ S} by
    have h₁ : {t : ℝ | SignType.sign t ∈ ({-1, 0} : Set SignType)} = Iic 0 := by
      ext t
      rcases lt_trichotomy t 0 with h | h | h
      · simp [h, h.le]
      · simp [h]
      · simp [h, h.ne']
    have h₂ : {t : ℝ | SignType.sign t ∈ ({1, 0} : Set SignType)} = Ici 0 := by
      ext t
      rcases lt_trichotomy t 0 with h | h | h
      · simp [h, h.ne]
      · simp [h]
      · simp [h, h.le]
    have h₃ : {t : ℝ | SignType.sign t ∈ ({0} : Set SignType)} = {0} := by
      ext t
      simp [sign_eq_zero_iff]
    refine ⟨?_, ?_, ?_⟩
    · have := key {-1, 0} (h₁ ▸ isClosed_Iic)
      rwa [show {z | z ∈ K.space ∧ SignType.sign (vertexMap K P z) ∈ ({-1, 0} : Set SignType)} =
          nonposSet K P by
        ext z; exact and_congr_right fun _ ↦ Set.ext_iff.1 h₁ (vertexMap K P z)] at this
    · have := key {1, 0} (h₂ ▸ isClosed_Ici)
      rwa [show {z | z ∈ K.space ∧ SignType.sign (vertexMap K P z) ∈ ({1, 0} : Set SignType)} =
          nonnegSet K P by
        ext z; exact and_congr_right fun _ ↦ Set.ext_iff.1 h₂ (vertexMap K P z)] at this
    · have := key {0} (h₃ ▸ isClosed_singleton)
      rwa [show {z | z ∈ K.space ∧ SignType.sign (vertexMap K P z) ∈ ({0} : Set SignType)} =
          levelSet K P by
        ext z; exact and_congr_right fun _ ↦ Set.ext_iff.1 h₃ (vertexMap K P z)] at this
  intro S hS
  refine ⟨fun z hz ↦ hsub.space_eq.symm ▸ hz.1, fun σ hσ ⟨z, hzσ, hz⟩ ↦ ?_⟩
  obtain ⟨r, hr, hσr⟩ := hsub.exists_openFace_subset hσ
  have hvm : ∀ x ∈ convexHull ℝ (r : Set E), vertexMap K P x = g ⟨r, hr⟩ x := fun x hx ↦
    vertexMap_eq_affine hr hx (hg ⟨r, hr⟩)
  have hsubset : openFace σ ⊆ g ⟨r, hr⟩ ⁻¹' {t | SignType.sign t ∈ S} := fun x hx ↦ by
    show SignType.sign (g ⟨r, hr⟩ x) ∈ S
    rw [hsign σ hσ _ (Finset.mem_image_of_mem g (Finset.mem_univ _)) x hx z hzσ,
      ← hvm z (openFace_subset_convexHull r (hσr hzσ))]
    exact hz.2
  have hclosed : IsClosed (g ⟨r, hr⟩ ⁻¹' {t | SignType.sign t ∈ S}) :=
    hS.preimage (g ⟨r, hr⟩).continuous
  intro x hx
  have hxr := convexHull_subset_of_openFace_subset hσr hx
  have hxc : x ∈ closure (openFace σ) := mem_closure_iff.2 fun U hU hxU ↦
    let ⟨w, hw, hwU⟩ := exists_mem_openFace_inter hx hU hxU
    ⟨w, hwU, hw⟩
  refine ⟨K.convexHull_subset_space hr hxr, ?_⟩
  rw [hvm x hxr]
  exact closure_minimal hsubset hclosed hxc

/-- In a face of the coarse complex the points of negative value are dense on their closed
side. -/
theorem mem_closure_openFace_neg (hK : K.faces.Finite) (hsub : IsSubdivision K K₀)
    (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0) (hs : s ∈ K₀.faces)
    (hy : y ∈ convexHull ℝ (s : Set E)) (h : vertexMap K P y ≤ 0) :
    y ∈ closure (openFace s ∩ {z | vertexMap K P z < 0}) := by
  classical
  have hsK : convexHull ℝ (s : Set E) ⊆ K.space :=
    hsub.space_eq ▸ K₀.convexHull_subset_space hs
  obtain ⟨r, hr, hyr⟩ := exists_face_mem_openFace K (hsK hy)
  have hcell := hsub.isCellUnion_biUnion (A := {s})
    fun q hq ↦ (Finset.mem_singleton.1 hq).symm ▸ hs
  simp only [Finset.set_biUnion_singleton] at hcell
  have hrs := hcell.convexHull_subset r hr ⟨y, hyr, hy⟩
  obtain ⟨a, ha, hPa⟩ : ∃ a ∈ r, P a < 0 := by
    rcases h.lt_or_eq with hlt | h0
    · by_contra! hall
      rw [vertexMap_eq_sum hr (openFace_subset_convexHull r hyr)] at hlt
      refine hlt.not_ge (Finset.sum_nonneg fun w hw ↦ smul_nonneg ?_ (hall w hw))
      exact ((bary_spec hr (openFace_subset_convexHull r hyr)).1 w)
    · exact (exists_neg_of_eq_zero hP hr hyr h0).1
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hr) P
  rw [mem_closure_iff]
  intro U hU hyU
  -- a nearby point of negative value towards the negative vertex
  have hlim : Filter.Tendsto (fun θ : ℝ ↦ AffineMap.lineMap y a θ) (𝓝 0) (𝓝 y) := by
    have := (AffineMap.lineMap_continuous (R := ℝ) (p := y) (q := a)).tendsto 0
    simpa using this
  obtain ⟨θ, hθU, hθ, hθ0⟩ : ∃ θ : ℝ, AffineMap.lineMap y a θ ∈ U ∧ θ < 1 ∧ 0 < θ :=
    ((((hlim.eventually (hU.mem_nhds hyU)).and (eventually_lt_nhds (one_pos (α := ℝ)))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists.imp
      fun θ h ↦ ⟨h.1.1, h.1.2, h.2⟩
  set z := AffineMap.lineMap y a θ with hz
  have hzr : z ∈ convexHull ℝ (r : Set E) :=
    (convex_convexHull ℝ _).lineMap_mem (openFace_subset_convexHull r hyr)
      (subset_convexHull ℝ _ ha) ⟨hθ0.le, hθ.le⟩
  have hzneg : vertexMap K P z < 0 := by
    rw [vertexMap_eq_affine hr hzr hg, hz, ← ContinuousAffineMap.coe_toAffineMap,
      AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [ContinuousAffineMap.coe_toAffineMap, hg a ha, smul_eq_mul]
    rw [← vertexMap_eq_affine hr (openFace_subset_convexHull r hyr) hg]
    nlinarith [mul_nonpos_iff.2 (.inl ⟨sub_nonneg.2 hθ.le, h⟩),
      mul_neg_of_pos_of_neg hθ0 hPa]
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 (isPiecewiseAffineOn_vertexMap hK P).1 (Iio 0)
    isOpen_Iio
  have hzO : z ∈ O := (hOeq.subset ⟨hzneg, K.convexHull_subset_space hr hzr⟩).1
  obtain ⟨w, hw, hwU, hwO⟩ := exists_mem_openFace_inter (hrs hzr) (hU.inter hO) ⟨hθU, hzO⟩
  exact ⟨w, hwU, hw, (hOeq.superset ⟨hwO, hsK (openFace_subset_convexHull s hw)⟩).1⟩

/-- In a face of the coarse complex the points of positive value are dense on their closed
side. -/
theorem mem_closure_openFace_pos (hK : K.faces.Finite) (hsub : IsSubdivision K K₀)
    (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0) (hs : s ∈ K₀.faces)
    (hy : y ∈ convexHull ℝ (s : Set E)) (h : 0 ≤ vertexMap K P y) :
    y ∈ closure (openFace s ∩ {z | 0 < vertexMap K P z}) := by
  have hneg : ∀ z, vertexMap K (fun w ↦ -P w) z = -vertexMap K P z := fun z ↦ by
    simp only [vertexMap, smul_neg, finsum_neg_distrib]
  have := mem_closure_openFace_neg hK hsub (P := fun w ↦ -P w)
    (fun s hs w hw ↦ neg_ne_zero.2 (hP s hs w hw)) hs hy (by rw [hneg]; linarith)
  simpa only [hneg, neg_neg_iff_pos] using this

omit [FiniteDimensional ℝ E] in
/-- A finite union of cells has as Euler sum its number of points. -/
theorem cellEulerSum_of_finite (hK : K.faces.Finite) {A : Set E} (hA : IsCellUnion K A)
    (hfin : A.Finite) : cellEulerSum hK A = hfin.toFinset.card := by
  classical
  have h1 : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ A → ∃ a ∈ A, s = {a} := by
    intro s hs hsA
    obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces hs
    refine ⟨a, hsA (subset_convexHull ℝ _ ha), Finset.eq_singleton_iff_unique_mem.2
      ⟨ha, fun b hb ↦ ?_⟩⟩
    by_contra hne
    exact (IsPreconnected.infinite_of_nontrivial (convex_convexHull ℝ _).isPreconnected
      ⟨b, subset_convexHull ℝ _ hb, a, subset_convexHull ℝ _ ha, hne⟩) (hfin.subset hsA)
  have hset : hK.toFinset.filter (fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ A) =
      hfin.toFinset.image fun a ↦ {a} := by
    ext s
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨hs, hsA⟩
      obtain ⟨a, ha, rfl⟩ := h1 s hs hsA
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨s, hs, has⟩ := exists_face_mem_openFace K (hA.subset ha)
      obtain ⟨b, -, rfl⟩ := h1 s hs (hA.convexHull_subset s hs ⟨a, has, ha⟩)
      rw [openFace_singleton, mem_singleton_iff] at has
      subst has
      exact ⟨hs, by simpa using ha⟩
  rw [cellEulerSum, hset, Finset.sum_image fun a _ b _ hab ↦ Finset.singleton_injective hab]
  simp

omit [FiniteDimensional ℝ E] in
/-- A simplex has Euler characteristic one. -/
theorem hasPLEulerChar_convexHull (hs : AffineIndependent ℝ ((↑) : s → E)) (hne : s.Nonempty) :
    HasPLEulerChar (convexHull ℝ (s : Set E)) 1 := by
  classical
  let L : SimplicialComplex ℝ E :=
    { faces := {u | u ⊆ s ∧ u.Nonempty}
      isRelLowerSet_faces := fun u hu ↦ ⟨hu.2, fun w hw hne ↦ ⟨hw.trans hu.1, hne⟩⟩
      indep := fun hu ↦ hs.mono (Finset.coe_subset.2 hu.1)
      inter_subset_convexHull := fun hu hw ↦ by
        exact (AffineIndependent.convexHull_inter' (hs.mono
          (Finset.coe_subset.2 (Finset.union_subset hu.1 hw.1)))).ge }
  have hL : L.faces.Finite := s.powerset.finite_toSet.subset fun u hu ↦
    Finset.mem_powerset.2 hu.1
  have hspace : L.space = convexHull ℝ (s : Set E) := by
    refine subset_antisymm (fun x hx ↦ ?_) (L.convexHull_subset_space ⟨subset_rfl, hne⟩)
    obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact convexHull_mono (Finset.coe_subset.2 hu.1) hxu
  refine ⟨L, hL, hspace, ?_⟩
  have hfin : hL.toFinset = s.powerset.filter (·.Nonempty) := by
    ext u
    rw [hL.mem_toFinset, Finset.mem_filter, Finset.mem_powerset]
    rfl
  rw [hfin]
  refine Eq.trans (Finset.sum_congr rfl fun u hu ↦ ?_)
    ((TriangleSurface.sum_neg_one_pow_succ_card s).trans (if_neg hne.ne_empty))
  obtain ⟨k, hk⟩ : ∃ k, u.card = k + 1 :=
    ⟨u.card - 1, by have := (Finset.mem_filter.1 hu).2.card_pos; omega⟩
  simp [hk, pow_succ]

end Canon.Ends
