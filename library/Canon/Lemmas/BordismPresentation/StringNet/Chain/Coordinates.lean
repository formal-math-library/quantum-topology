import Canon.Lemmas.BordismPresentation.StringNet.Chain.Cut
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine

/-!
# Changes of coordinates between two layouts

The charts of two layouts differ by finitely many positive affine maps. So a layout cut along
finitely many lines is carried piece by piece, affinely, into the charts of the other one.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

section Plane

variable {ι : Type*} {s : Set ι} {next : ι → ι} {pos : ι → ℂ}

/-- The height over a side as an affine function. -/
noncomputable def sideLine (next : ι → ι) (pos : ι → ℂ) (i : ι) : ℂ →ᵃ[ℝ] ℝ where
  toFun := sideHeight next pos i
  linear := -crossWith (pos (next i) - pos i)
  map_vadd' p v := by
    simp only [sideHeight, LinearMap.neg_apply, crossWith_apply, vadd_eq_add, cross,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    ring

@[simp]
theorem sideLine_apply (i : ι) (z : ℂ) : sideLine next pos i z = sideHeight next pos i z := rfl

/-- The closed polygon is in the closure of the open one. -/
theorem IsPolygon.polygon_subset_closure (h : IsPolygon s next pos) :
    polygon s next pos ⊆ closure (openPolygon s next pos) := by
  obtain ⟨c, hc, -⟩ := h.exists_center
  intro z hz
  have hlim : Tendsto (fun ε : ℝ => AffineMap.lineMap z c ε) (𝓝[>] 0) (𝓝 z) := by
    have h1 : Continuous fun ε : ℝ => (AffineMap.lineMap z c ε : ℂ) := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε i hi
  rw [sideHeight_lineMap]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hε.2]) (hz i hi))
    (mul_pos hε.1 (hc i hi))

/-- A closed polygon is compact. -/
theorem IsPolygon.isCompact_polygon (h : IsPolygon s next pos) :
    IsCompact (polygon s next pos) :=
  ((h.finite.image pos).isCompact_convexHull (𝕜 := ℝ)).of_isClosed_subset (isClosed_polygon s)
    (h.polygon_subset_of_convex (convex_convexHull ℝ _)
      fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩)

theorem convex_openPolygon : Convex ℝ (openPolygon s next pos) := by
  have e : openPolygon s next pos = ⋂ i ∈ s, sideLine next pos i ⁻¹' Ioi 0 := by
    ext z
    simp [openPolygon]
  rw [e]
  exact convex_iInter₂ fun i _ => (convex_Ioi (0 : ℝ)).affine_preimage _

/-- An affine function of one sign on a set vanishes at no inner point of it, unless everywhere. -/
theorem ne_zero_of_isOneSided {φ : ℂ →ᵃ[ℝ] ℝ} {P O : Set ℂ} (hO : IsOpen O) (hOP : O ⊆ P)
    (h : IsOneSided φ P) (hφ : ∃ z, φ z ≠ 0) {z : ℂ} (hz : z ∈ O) : φ z ≠ 0 := by
  intro e
  obtain ⟨w, hw⟩ := hφ
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, AffineMap.lineMap z w ε ∈ O ∧ AffineMap.lineMap z w (-ε) ∈ O := by
    have h1 : Continuous fun ε : ℝ => (AffineMap.lineMap z w ε : ℂ) := by fun_prop
    have h2 : Continuous fun ε : ℝ => (AffineMap.lineMap z w (-ε) : ℂ) := by fun_prop
    exact ((h1.tendsto' 0 z (by simp)).eventually_mem (hO.mem_nhds hz)).and
      ((h2.tendsto' 0 z (by simp)).eventually_mem (hO.mem_nhds hz))
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  have e1 : ∀ x : ℝ, φ (AffineMap.lineMap z w x) = x * φ w := fun x => by
    rw [φ.apply_lineMap, e, AffineMap.lineMap_apply_module]
    simp
  rcases h with h | h
  · have h3 := h _ (hOP h1)
    have h4 := h _ (hOP h2)
    rw [e1] at h3 h4
    exact hw (le_antisymm (by nlinarith [hε.out]) (by nlinarith [hε.out]))
  · have h3 := h _ (hOP h1)
    have h4 := h _ (hOP h2)
    rw [e1] at h3 h4
    exact hw (le_antisymm (by nlinarith [hε.out]) (by nlinarith [hε.out]))

/-- An affine function of one sign on a set keeps its sign inside. -/
theorem pos_of_isOneSided {φ : ℂ →ᵃ[ℝ] ℝ} {P O : Set ℂ} (hO : IsOpen O) (hOP : O ⊆ P)
    (h : IsOneSided φ P) {z w : ℂ} (hz : z ∈ O) (hw : w ∈ O) (hpos : 0 < φ z) : 0 < φ w := by
  rcases h with h | h
  · exact (h w (hOP hw)).lt_of_ne' (ne_zero_of_isOneSided hO hOP (.inl h) ⟨z, hpos.ne'⟩ hw)
  · exact absurd (h z (hOP hz)) (not_le.2 hpos)

/-- An affine change of coordinates multiplies the heights by its determinant. -/
theorem sideHeight_affine {next' : ι → ι} {pos' : ι → ℂ} (c : ℂ →ᵃ[ℝ] ℂ) {i : ι}
    (h0 : pos' i = c (pos i)) (h1 : pos' (next' i) = c (pos (next i))) (z : ℂ) :
    sideHeight next' pos' i (c z) = LinearMap.det c.linear * sideHeight next pos i z := by
  rw [sideHeight, h0, h1, ← vsub_eq_sub, ← c.linearMap_vsub, ← vsub_eq_sub (c z),
    ← c.linearMap_vsub, cross_map]
  rfl

end Plane

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {N : CombinatorialMapB D' V' E' F'} {q q' : ℕ}

namespace Layout

/-- Near each point a layout is a selection of positive affine maps in each positive chart. -/
theorem exists_pos_selection_near (L : Layout σ M q) (f : F) {z₀ : ℂ}
    (hz₀ : z₀ ∈ facePolygon M L.pos f) {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts)
    (hze : L.chart f z₀ ∈ e.source) :
    ∃ W ∈ 𝓝 z₀, ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧
      ∀ z ∈ W ∩ facePolygon M L.pos f, ∃ a ∈ A, e (L.chart f z) = a z := by
  classical
  obtain ⟨u, hu, A, hA⟩ := (L.isPLMap f).2 e (σ.subset_maximalAtlas he) ⟨z₀, hz₀⟩ hze
  obtain ⟨W, hW, hWu⟩ := (mem_nhds_subtype _ _ _).1 hu
  have hc : ContinuousOn (L.chart f) (facePolygon M L.pos f) :=
    continuousOn_iff_continuous_domRestrict.2 (L.isPLMap f).1
  obtain ⟨U, hU, hUpre⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((hc z₀ hz₀).preimage_mem_nhdsWithin (e.open_source.mem_nhds hze))
  obtain ⟨W', hW's, hW', hz'⟩ := mem_nhds_iff.1 (inter_mem hW hU)
  have hO : IsOpen (W' ∩ openFacePolygon M L.pos f) :=
    hW'.inter (isOpen_openPolygon (L.isPolygon f).finite)
  refine ⟨W', hW'.mem_nhds hz', A.filter fun a => 0 < LinearMap.det a.linear,
    fun a ha => (Finset.mem_filter.1 ha).2, fun z hz => ?_⟩
  obtain ⟨a, ha, hdet, e'⟩ := exists_pos_selection (K := W' ∩ facePolygon M L.pos f) hO
    (inter_subset_inter_right _ openPolygon_subset)
    ((inter_subset_inter_right _ (L.isPolygon f).polygon_subset_closure).trans
      hW'.inter_closure)
    (g := fun z => e (L.chart f z))
    (e.continuousOn.comp (hc.mono inter_subset_right) fun w hw =>
      hUpre ⟨(hW's hw.1).2, hw.2⟩)
    (fun w hw => hA ⟨w, hw.2⟩ (hWu (hW's hw.1).1))
    (fun w hw => L.positive f w hw.2 e he
      (hUpre ⟨(hW's hw.1).2, openPolygon_subset hw.2⟩)) hz
  exact ⟨a, Finset.mem_filter.2 ⟨ha, hdet⟩, e'⟩

/-- Finitely many positive affine maps change the coordinates of one layout into the other's. -/
theorem exists_coordinates [T2Space S] (L : Layout σ M q) (K : Layout σ N q') :
    ∃ C : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ c ∈ C, 0 < LinearMap.det c.linear) ∧
      ∀ f f', ∀ z ∈ facePolygon M L.pos f, ∀ w ∈ facePolygon N K.pos f',
        L.chart f z = K.chart f' w → ∃ c ∈ C, w = c z := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite F' := Finite.of_surjective _ N.face_surjective
  have key : ∀ p : F × F', ∃ C : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ c ∈ C, 0 < LinearMap.det c.linear) ∧
      ∀ z ∈ facePolygon M L.pos p.1, ∀ w ∈ facePolygon N K.pos p.2,
        L.chart p.1 z = K.chart p.2 w → ∃ c ∈ C, w = c z := by
    rintro ⟨f, f'⟩
    have hcp : IsCompact (facePolygon M L.pos f ×ˢ facePolygon N K.pos f') :=
      (L.isPolygon f).isCompact_polygon.prod (K.isPolygon f').isCompact_polygon
    let R : Set (ℂ × ℂ) := {x | x ∈ facePolygon M L.pos f ×ˢ facePolygon N K.pos f' ∧
      L.chart f x.1 = K.chart f' x.2}
    have hR : IsCompact R := by
      have h1 : ContinuousOn (fun x : ℂ × ℂ => (L.chart f x.1, K.chart f' x.2))
          (facePolygon M L.pos f ×ˢ facePolygon N K.pos f') :=
        ContinuousOn.prodMk
          ((continuousOn_iff_continuous_domRestrict.2 (L.isPLMap f).1).comp continuousOn_fst
            fun x hx => hx.1)
          ((continuousOn_iff_continuous_domRestrict.2 (K.isPLMap f').1).comp continuousOn_snd
            fun x hx => hx.2)
      exact hcp.of_isClosed_subset
        (h1.preimage_isClosed_of_isClosed hcp.isClosed isClosed_diagonal) fun x hx => hx.1
    have : ∃ C : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ c ∈ C, 0 < LinearMap.det c.linear) ∧
        ∀ x ∈ R, ∃ c ∈ C, x.2 = c x.1 := by
      refine hR.induction_on ⟨∅, by simp, by simp⟩
        (fun s t hst ⟨C, h1, h2⟩ => ⟨C, h1, fun x hx => h2 x (hst hx)⟩)
        (fun s t ⟨C, h1, h2⟩ ⟨C', h1', h2'⟩ => ⟨C ∪ C', fun c hc =>
          (Finset.mem_union.1 hc).elim (h1 c) (h1' c), fun x hx => hx.elim
            (fun hx => (h2 x hx).imp fun c h => ⟨Finset.mem_union_left _ h.1, h.2⟩)
            fun hx => (h2' x hx).imp fun c h => ⟨Finset.mem_union_right _ h.1, h.2⟩⟩) ?_
      rintro ⟨z₀, w₀⟩ ⟨⟨hz₀, hw₀⟩, h0⟩
      obtain ⟨e, he, hx⟩ := σ.exists_chart (L.chart f z₀)
      obtain ⟨W, hW, A, hA, hA'⟩ := L.exists_pos_selection_near f hz₀ he hx
      obtain ⟨W', hW', B, hB, hB'⟩ := K.exists_pos_selection_near f' hw₀ he
        (by rwa [← show L.chart f z₀ = K.chart f' w₀ from h0])
      have hinv : ∀ b ∈ B, ∃ b' : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det b'.linear ∧
          ∀ w, b' (b w) = w := fun b hb => by
        obtain ⟨T, hT, hTd⟩ := exists_affineEquiv b (hB b hb)
        refine ⟨T.symm, ?_, fun w => by rw [← hT]; exact T.symm_apply_apply w⟩
        have e1 : LinearMap.det (T.symm.linear : ℂ →ₗ[ℝ] ℂ) =
            (LinearMap.det (T.linear : ℂ →ₗ[ℝ] ℂ))⁻¹ := LinearEquiv.det_coe_symm T.linear
        show 0 < LinearMap.det (T.symm.linear : ℂ →ₗ[ℝ] ℂ)
        rw [e1]
        exact inv_pos.2 hTd
      choose! inv hinv hinv' using hinv
      refine ⟨R ∩ W ×ˢ W', inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (prod_mem_nhds hW hW')),
        Finset.image₂ (fun b a => (inv b).comp a) B A, fun c hc => ?_, ?_⟩
      · obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hc
        show 0 < LinearMap.det ((inv b).linear ∘ₗ a.linear)
        rw [LinearMap.det_comp]
        exact mul_pos (hinv b hb) (hA a ha)
      · rintro ⟨z, w⟩ ⟨⟨⟨hz, hw⟩, h1⟩, hzW, hwW⟩
        obtain ⟨a, ha, ea⟩ := hA' z ⟨hzW, hz⟩
        obtain ⟨b, hb, eb⟩ := hB' w ⟨hwW, hw⟩
        refine ⟨_, Finset.mem_image₂_of_mem hb ha, ?_⟩
        show w = inv b (a z)
        rw [← ea, show L.chart f z = K.chart f' w from h1, eb, hinv' b hb]
    obtain ⟨C, hC, hC'⟩ := this
    exact ⟨C, hC, fun z hz w hw e => hC' (z, w) ⟨⟨hz, hw⟩, e⟩⟩
  choose C hC hC' using key
  have : Fintype (F × F') := Fintype.ofFinite _
  refine ⟨Finset.univ.biUnion C, fun c hc => ?_, fun f f' z hz w hw e => ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hc
    exact hC p c hp
  · obtain ⟨c, hc, e'⟩ := hC' (f, f') z hz w hw e
    exact ⟨c, Finset.mem_biUnion.2 ⟨(f, f'), Finset.mem_univ _, hc⟩, e'⟩

/-- A piece crossed by no pulled-back side and by no line where two changes of coordinates agree
goes affinely into one face. -/
theorem exists_affine_piece [T2Space S] (L : Layout σ M q) (K : Layout σ N q') {f : F}
    {C : Finset (ℂ →ᵃ[ℝ] ℂ)} (hC : ∀ c ∈ C, 0 < LinearMap.det c.linear)
    (hcoord : ∀ f', ∀ z ∈ facePolygon M L.pos f, ∀ w ∈ facePolygon N K.pos f',
      L.chart f z = K.chart f' w → ∃ c ∈ C, w = c z)
    {Λ : Finset (ℂ →ᵃ[ℝ] ℝ)}
    (hside : ∀ c ∈ C, ∀ i, (sideLine (nextPart (nextDart N)) K.pos i).comp c ∈ Λ)
    (hdiff : ∀ c ∈ C, ∀ c' ∈ C, Complex.reLm.toAffineMap.comp (c - c') ∈ Λ ∧
      Complex.imLm.toAffineMap.comp (c - c') ∈ Λ)
    {P O : Set ℂ} (hO : IsOpen O) (hOP : O ⊆ P) (hOc : Convex ℝ O) (hOne : O.Nonempty)
    (hPO : P ⊆ closure O) (hP : P ⊆ facePolygon M L.pos f)
    (hone : ∀ φ ∈ Λ, IsOneSided φ P) :
    ∃ f', ∃ c ∈ C, MapsTo c P (facePolygon N K.pos f') ∧ MapsTo c O (openFacePolygon N K.pos f') ∧
      EqOn (L.chart f) (fun z => K.chart f' (c z)) P := by
  classical
  have : Finite F' := Finite.of_surjective _ N.face_surjective
  -- two changes of coordinates agree nowhere inside
  have hne : ∀ c ∈ C, ∀ c' ∈ C, ∀ z ∈ O, c z = c' z → c = c' := by
    intro c hc c' hc' z hz e
    have h0 : ∀ ψ : ℂ →ₗ[ℝ] ℝ, ψ.toAffineMap.comp (c - c') ∈ Λ →
        ∀ w, ψ (c w) = ψ (c' w) := fun ψ hψ w => by
      by_contra hw
      refine ne_zero_of_isOneSided hO hOP (hone _ hψ)
        ⟨w, fun e1 => hw (sub_eq_zero.1 ((map_sub ψ _ _).symm.trans e1))⟩ hz ?_
      show ψ (c z - c' z) = 0
      rw [e, sub_self, map_zero]
    exact AffineMap.ext fun w => Complex.ext (h0 Complex.reLm (hdiff c hc c' hc').1 w)
      (h0 Complex.imLm (hdiff c hc c' hc').2 w)
  -- a change of coordinates sends the inside into one open face or off it
  have hinto : ∀ c ∈ C, ∀ f', ∀ z ∈ O, c z ∈ facePolygon N K.pos f' →
      MapsTo c O (openFacePolygon N K.pos f') := by
    intro c hc f' z hz hcz w hw i hi
    obtain ⟨j, hj, hpos⟩ := (K.isPolygon f').strict i hi
    obtain ⟨T, hT, -⟩ := exists_affineEquiv c (hC c hc)
    have hφ : ∃ x, (sideLine (nextPart (nextDart N)) K.pos i).comp c x ≠ 0 :=
      ⟨T.symm (K.pos j), by
        show sideHeight _ _ i (c (T.symm (K.pos j))) ≠ 0
        rw [← hT]
        simpa using hpos.ne'⟩
    exact pos_of_isOneSided hO hOP (hone _ (hside c hc i)) hz hw
      ((hcz i hi).lt_of_ne' (ne_zero_of_isOneSided hO hOP (hone _ (hside c hc i)) hφ hz))
  have hlabel : ∀ z ∈ O, ∃ f', ∃ c ∈ C, MapsTo c O (openFacePolygon N K.pos f') ∧
      L.chart f z = K.chart f' (c z) := by
    intro z hz
    obtain ⟨f', w, hw, e⟩ := K.cover (L.chart f z)
    obtain ⟨c, hc, rfl⟩ := hcoord f' z (hP (hOP hz)) w hw e.symm
    exact ⟨f', c, hc, hinto c hc f' z hz hw, e.symm⟩
  obtain ⟨z₀, hz₀⟩ := hOne
  obtain ⟨f', c, hc, hmaps, he⟩ := hlabel z₀ hz₀
  have hLc : ContinuousOn (L.chart f) P :=
    (continuousOn_iff_continuous_domRestrict.2 (L.isPLMap f).1).mono hP
  have hmapsP : MapsTo c P (facePolygon N K.pos f') := by
    intro z hz
    exact (isClosed_polygon _).closure_subset_iff.2 (hmaps.image_subset.trans openPolygon_subset)
      (_root_.mem_closure_image c.continuous_of_finiteDimensional.continuousAt (hPO hz))
  have hKc : ∀ (g : F') (d : ℂ →ᵃ[ℝ] ℂ), MapsTo d O (openFacePolygon N K.pos g) →
      Continuous fun z : O => K.chart g (d z) := fun g d hd =>
    continuousOn_iff_continuous_domRestrict.1
      ((continuousOn_iff_continuous_domRestrict.2 (K.isPLMap g).1).comp
        d.continuous_of_finiteDimensional.continuousOn
        fun z hz => openPolygon_subset (hd hz))
  have hLO : Continuous fun z : O => L.chart f z :=
    continuousOn_iff_continuous_domRestrict.1 (hLc.mono hOP)
  let A : F' × C → Set O := fun p =>
    if MapsTo p.2.1 O (openFacePolygon N K.pos p.1) then
      {z | L.chart f z = K.chart p.1 (p.2.1 z)} else ∅
  have hA : ∀ p, IsClosed (A p) := fun p => by
    simp only [A]
    split_ifs with h
    · exact isClosed_eq hLO (hKc _ _ h)
    · exact isClosed_empty
  -- at each inner point one face and one change of coordinates fit
  have hone' : A (f', ⟨c, hc⟩) = (⋃ p ∈ {p | p ≠ (f', ⟨c, hc⟩)}, A p)ᶜ := by
    ext z
    simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and, mem_ofPred_eq]
    constructor
    · intro hz p hp hzp
      simp only [A] at hz hzp
      rw [if_pos hmaps] at hz
      split_ifs at hzp with h
      · obtain ⟨e1, e2⟩ := K.eq_of_open f' p.1 _ (hmaps z.2) _ (openPolygon_subset (h z.2))
          ((Eq.symm hz).trans hzp)
        exact hp (Prod.ext e1 (Subtype.ext (hne _ p.2.2 _ hc z z.2 e2)))
      · exact hzp
    · intro hz
      obtain ⟨g, d, hd, hdm, hde⟩ := hlabel z z.2
      by_contra hno
      have : (g, (⟨d, hd⟩ : C)) ≠ (f', ⟨c, hc⟩) := fun e1 => hno (by
        rw [← e1]; simp only [A]; rw [if_pos hdm]; exact hde)
      refine hz _ this ?_
      simp only [A]
      rw [if_pos hdm]
      exact hde
  have hclopen : IsClopen (A (f', ⟨c, hc⟩)) := by
    refine ⟨hA _, ?_⟩
    rw [hone', isOpen_compl_iff]
    exact (Set.toFinite _).isClosed_biUnion fun p _ => hA p
  have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.1 hOc.isPreconnected
  have hall : A (f', ⟨c, hc⟩) = univ :=
    hclopen.eq_univ ⟨⟨z₀, hz₀⟩, by simp only [A]; rw [if_pos hmaps]; exact he⟩
  refine ⟨f', c, hc, hmapsP, hmaps, ?_⟩
  refine EqOn.of_subset_closure (fun z hz => ?_) hLc
    ((continuousOn_iff_continuous_domRestrict.2 (K.isPLMap f').1).comp
      c.continuous_of_finiteDimensional.continuousOn hmapsP) hOP hPO
  have := hall.ge (mem_univ ⟨z, hz⟩)
  simp only [A] at this
  rw [if_pos hmaps] at this
  exact this

/-- A straight layout whose pieces go affinely into the faces of another one is drawn in the
charts of that one with the same paths. -/
theorem exists_affine (L : Layout σ M 1) (K : Layout σ N q') (π : F → F')
    (c : F → ℂ →ᵃ[ℝ] ℂ) (hc : ∀ f, 0 < LinearMap.det (c f).linear)
    (hmaps : ∀ f, MapsTo (c f) (facePolygon M L.pos f) (facePolygon N K.pos (π f)) ∧
      MapsTo (c f) (openFacePolygon M L.pos f) (openFacePolygon N K.pos (π f)))
    (heq : ∀ f, EqOn (L.chart f) (fun z => K.chart (π f) (c f z)) (facePolygon M L.pos f)) :
    ∃ L' : Layout σ M 1, (∀ f, L'.chart f = K.chart (π f) ∧
      facePolygon M L'.pos f ⊆ facePolygon N K.pos (π f) ∧
      openFacePolygon M L'.pos f ⊆ openFacePolygon N K.pos (π f)) ∧
      ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, L'.path d t = L.path d t := by
  classical
  let pos : D × Fin 1 → ℂ := fun a => c (M.face a.1) (L.pos a)
  have hpos : ∀ f, ∀ a ∈ faceParts M 1 f, pos a = c f (L.pos a) := fun f a ha => by
    simp only [pos, mem_faceParts.1 ha]
  have hh : ∀ f, ∀ i ∈ faceParts M 1 f, ∀ z, sideHeight (nextPart (nextDart M)) pos i (c f z) =
      LinearMap.det (c f).linear * sideHeight (nextPart (nextDart M)) L.pos i z := fun f i hi z =>
    sideHeight_affine (c f) (hpos f i hi) (hpos f _ (mapsTo_nextPart M 1 f hi)) z
  choose T hT hTd using fun f => exists_affineEquiv (c f) (hc f)
  have hcT : ∀ f z, c f ((T f).symm z) = z := fun f z => by
    rw [← hT f]; exact (T f).apply_symm_apply z
  have hcinj : ∀ f, Function.Injective (c f) := fun f => by
    rw [← hT f]; exact (T f).injective
  have hpoly : ∀ f z, (c f z ∈ facePolygon M pos f ↔ z ∈ facePolygon M L.pos f) ∧
      (c f z ∈ openFacePolygon M pos f ↔ z ∈ openFacePolygon M L.pos f) := fun f z =>
    ⟨forall₂_congr fun i hi => by rw [hh f i hi, mul_nonneg_iff_of_pos_left (hc f)],
      forall₂_congr fun i hi => by rw [hh f i hi, mul_pos_iff_of_pos_left (hc f)]⟩
  have hP : ∀ f, IsPolygon (faceParts M 1 f) (nextPart (nextDart M)) pos := fun f => by
    have h := L.isPolygon f
    refine ⟨h.finite, h.nonempty, h.mapsTo, h.injOn_next, fun i hi j hj e => ?_,
      fun i hi j hj => ?_, fun i hi => ?_⟩
    · rw [hpos f i hi, hpos f j hj] at e
      exact h.injOn hi hj (hcinj f e)
    · rw [hpos f j hj, hh f i hi]
      exact mul_nonneg (hc f).le (h.weak i hi j hj)
    · obtain ⟨j, hj, hlt⟩ := h.strict i hi
      exact ⟨j, hj, by rw [hpos f j hj, hh f i hi]; exact mul_pos (hc f) hlt⟩
  have hin : ∀ f, ∀ w ∈ facePolygon M pos f, (T f).symm w ∈ facePolygon M L.pos f := fun f w hw =>
    (hpoly f _).1.1 (by rwa [hcT])
  have hin' : ∀ f, ∀ w ∈ openFacePolygon M pos f,
      (T f).symm w ∈ openFacePolygon M L.pos f := fun f w hw =>
    (hpoly f _).2.1 (by rwa [hcT])
  have hback : ∀ f, ∀ w ∈ facePolygon M pos f, K.chart (π f) w = L.chart f ((T f).symm w) :=
    fun f w hw => by rw [heq f (hin f w hw)]; simp only [hcT]
  have hside : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
      sideCurve M pos d t = c (M.face d) (sideCurve M L.pos d t) := fun d t ht => by
    obtain ⟨r, u, hu, rfl⟩ : ∃ r : Fin 1, ∃ u ∈ Icc (0 : ℝ) 1, t = ((r.1 : ℝ) + u) / (1 : ℕ) :=
      ⟨0, t, ht, by simp⟩
    rw [StringNets.sideCurve_part pos d r hu, L.sideCurve_part d r hu]
    simp only [sidePoint, AffineMap.apply_lineMap]
    rw [hpos _ (d, r) (mem_faceParts.2 rfl),
      hpos (M.face d) _ (mapsTo_nextPart M 1 _ (mem_faceParts.2 rfl))]
  have hpath : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
      K.chart (π (M.face d)) (sideCurve M pos d t) = L.path d t := fun d t ht => by
    rw [hside d t ht]
    exact (heq _ (L.sideCurve_mem d ht)).symm
  have hsub : ∀ f, facePolygon M pos f ⊆ facePolygon N K.pos (π f) ∧
      openFacePolygon M pos f ⊆ openFacePolygon N K.pos (π f) := fun f =>
    ⟨fun w hw => hcT f w ▸ (hmaps f).1 (hin f w hw),
      fun w hw => hcT f w ▸ (hmaps f).2 (hin' f w hw)⟩
  refine ⟨{
    chart := fun f => K.chart (π f)
    pos := pos
    parts_pos := one_pos
    isPolygon := hP
    isPLMap := fun f => isPLMap_mono (K.isPLMap _) (hsub f).1
    positive := fun f z hz => K.positive _ z ((hsub f).2 hz)
    seam := fun d t ht => by
      rw [hpath _ t ht, hpath d _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      exact L.path_flip d ht
    vert_eq := fun d d' e => by
      rw [hpath d 0 ⟨le_rfl, zero_le_one⟩, hpath d' 0 ⟨le_rfl, zero_le_one⟩] at e
      exact L.vert_eq d d' e
    eq_of_open := fun f f' z hz z' hz' e => by
      rw [hback f z (openPolygon_subset hz), hback f' z' hz'] at e
      obtain ⟨rfl, e2⟩ := L.eq_of_open f f' _ (hin' f z hz) _ (hin f' z' hz') e
      exact ⟨rfl, (T f').symm.injective e2⟩
    eq_of_side := fun d f' t ht z' hz' e => by
      rw [hpath d t (Ioo_subset_Icc_self ht), hback f' z' hz'] at e
      rcases L.eq_of_side d f' t ht _ (hin f' z' hz') e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine .inl ⟨h1, ?_⟩
        rw [hside d t (Ioo_subset_Icc_self ht), ← hcT f' z', h2, h1]
      · refine .inr ⟨h1, ?_⟩
        rw [hside _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, ← hcT f' z', h2, h1]
    cover := fun x => by
      obtain ⟨f, z, hz, rfl⟩ := L.cover x
      exact ⟨f, c f z, (hpoly f z).1.2 hz, (heq f hz).symm⟩ },
    fun f => ⟨rfl, hsub f⟩, hpath⟩

open Classical in
/-- A regular straight layout is joined to one drawn in the charts of another layout. -/
theorem exists_subordinate [T2Space S] [Nonempty D] (L : Layout σ M 1) (K : Layout σ N q')
    (hinj : ∀ f, InjOn M.vert {d | M.face d = f}) (X : Drawing.{s, t} σ) (hX : L.IsJoinedTo X) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (L₁ : Layout σ M₁ 1) (π : F₁ → F'), (∀ f, L₁.chart f = K.chart (π f) ∧
        facePolygon M₁ L₁.pos f ⊆ facePolygon N K.pos (π f) ∧
        openFacePolygon M₁ L₁.pos f ⊆ openFacePolygon N K.pos (π f)) ∧
      (∀ f, InjOn M₁.vert {d | M₁.face d = f}) ∧ L₁.IsJoinedTo X := by
  obtain ⟨C, hC, hcoord⟩ := L.exists_coordinates K
  have : Fintype D := Fintype.ofFinite D
  have : Fintype D' := Fintype.ofFinite D'
  let own : Finset (ℂ →ᵃ[ℝ] ℝ) :=
    (Finset.univ : Finset (D × Fin 1)).image (sideLine (nextPart (nextDart M)) L.pos)
  let pulled : Finset (ℂ →ᵃ[ℝ] ℝ) := Finset.image₂ AffineMap.comp
    ((Finset.univ : Finset (D' × Fin q')).image (sideLine (nextPart (nextDart N)) K.pos)) C
  let Λ : Finset (ℂ →ᵃ[ℝ] ℝ) := own ∪ pulled ∪
    (Finset.image₂ (fun c c' => Complex.reLm.toAffineMap.comp (c - c')) C C ∪
      Finset.image₂ (fun c c' => Complex.imLm.toAffineMap.comp (c - c')) C C)
  have hs : L.SidesOn (fun _ => ()) fun _ => Λ := fun d => by
    obtain ⟨j, hj, hpos⟩ := (L.isPolygon (M.face d)).strict (d, 0) (mem_faceParts.2 rfl)
    refine ⟨sideLine (nextPart (nextDart M)) L.pos (d, 0), ?_, ⟨_, hpos.ne'⟩, sideHeight_pos _, ?_⟩
    · simp only [Λ, own, Finset.mem_union, Finset.mem_image]
      exact .inl (.inl ⟨_, Finset.mem_univ _, rfl⟩)
    · rw [← nextPart_one]; exact sideHeight_pos_next _
  obtain ⟨D₂, V₂, E₂, F₂, hfin, M₂, L₂, τ, hτ, hinj₂, -, hone, hX₂⟩ :=
    L.exists_cut (fun _ => ()) (fun _ => Λ) hinj hs X hX
  have hpiece : ∀ g, ∃ f', ∃ c ∈ C, MapsTo c (facePolygon M₂ L₂.pos g) (facePolygon N K.pos f') ∧
      MapsTo c (openFacePolygon M₂ L₂.pos g) (openFacePolygon N K.pos f') ∧
      EqOn (L.chart (τ g)) (fun z => K.chart f' (c z)) (facePolygon M₂ L₂.pos g) := fun g =>
    L.exists_affine_piece K hC (hcoord (τ g))
      (fun c hc i => by
        simp only [Λ, pulled, Finset.mem_union]
        exact .inl (.inr (Finset.mem_image₂_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hc)))
      (fun c hc c' hc' => by
        simp only [Λ, Finset.mem_union]
        exact ⟨.inr (.inl (Finset.mem_image₂_of_mem hc hc')),
          .inr (.inr (Finset.mem_image₂_of_mem hc hc'))⟩)
      (isOpen_openPolygon (L₂.isPolygon g).finite) openPolygon_subset convex_openPolygon
      (L₂.isPolygon g).openPolygon_nonempty (L₂.isPolygon g).polygon_subset_closure (hτ g).2.1
      fun φ hφ => hone g φ hφ
  choose π c hc hmaps hmaps' heq using hpiece
  obtain ⟨L₁, hsub, hpath⟩ := L₂.exists_affine K π c (fun g => hC _ (hc g))
    (fun g => ⟨hmaps g, hmaps' g⟩) fun g => by rw [(hτ g).1]; exact heq g
  have : Nonempty D₂ := by
    obtain ⟨g, -⟩ := L₂.cover (L.path (Classical.arbitrary D) 0)
    exact ⟨(M₂.face_surjective g).choose⟩
  exact ⟨D₂, V₂, E₂, F₂, hfin, M₂, L₁, π, hsub, hinj₂, hX₂.of_paths hpath⟩

end Layout

end BordismPresentation.StringNets
