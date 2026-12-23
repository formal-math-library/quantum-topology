/-
Germs of dual lines at the centres of faces.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Face

/-!
# Germs of lines at the centre of a face

A germ of the line to a face is a short smooth framed curve from its centre into the tetrahedron
along which the opposite coordinate rises and the framing is on the positive side of the sheets.
One framed curve through the centre of an inner face gives the germs on both sides.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.IsGerm`: such germs.

## Main results

* `FieldTheoryResults.Orbifold.Dual.exists_isGerm`: they are made from conditions at the centre.
* `FieldTheoryResults.Orbifold.Dual.exists_isGerm_pair`: the germs at an inner face.
-/

open Set Filter Function RibbonGraphB DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  {T : TriangulationB M}

/-- The velocity of a framed curve over `[0, δ]`. -/
def germVelocity (P : ℝ → TangentBundle (𝓡∂ (2 + 1)) M) (δ τ : ℝ) :
    TangentBundle (𝓡∂ (2 + 1)) M :=
  tangentMapWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (P u).1) (Icc 0 δ) ⟨τ, (1 : ℝ)⟩

variable [IsManifold (𝓡∂ (2 + 1)) ∞ M]

variable (T) in
/-- A germ over `[0, δ]` of the line to the face of `s` without the vertex `i`: a smooth framed
curve from the centre of the face into the open tetrahedron along which the coordinate of that
vertex rises, framed on the positive side of the sheets. -/
structure IsGerm (s : T.Simplex 3) (i : Fin 4) (P : ℝ → TangentBundle (𝓡∂ (2 + 1)) M)
    (δ : ℝ) : Prop where
  /-- The length is positive. -/
  pos : 0 < δ
  /-- It is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ P (Icc 0 δ)
  /-- It starts at the centre of the face. -/
  base : (P 0).1 = facePoint T s i
  /-- It runs inside the tetrahedron. -/
  mem : ∀ τ ∈ Ioc 0 δ, (P τ).1 ∈ cellInterior s
  /-- The opposite coordinate rises. -/
  rises : ∀ τ ∈ Icc 0 δ, 0 < rate (cellVelocity T s (germVelocity P δ τ)) i
  /-- The framing is on the positive side of the sheets. -/
  sheets : ∀ τ ∈ Icc 0 δ, 0 < (-1 : ℝ) ^ (i : ℕ) *
    det3 (cellVelocity T s (germVelocity P δ τ)) (sheetRow i) (cellVelocity T s (P τ))

/-- The curve of a smooth framed curve is smooth. -/
theorem contMDiffOn_proj {P : ℝ → TangentBundle (𝓡∂ (2 + 1)) M} {S : Set ℝ}
    (hP : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ P S) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (fun u => (P u).1) S :=
  (Bundle.contMDiff_proj _).comp_contMDiffOn hP

/-- Over a shorter interval the velocity is the same. -/
theorem germVelocity_mono {P : ℝ → TangentBundle (𝓡∂ (2 + 1)) M} {δ δ' τ : ℝ}
    (hP : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ P (Icc 0 δ)) (h0 : 0 < δ') (h : δ' ≤ δ)
    (hτ : τ ∈ Icc 0 δ') : germVelocity P δ' τ = germVelocity P δ τ :=
  tangentMapWithin_subset (Icc_subset_Icc le_rfl h)
    ((uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc h0)) τ hτ)
    ((contMDiffOn_proj hP τ ⟨hτ.1, hτ.2.trans h⟩).mdifferentiableWithinAt (by simp))

/-- A shorter germ is a germ. -/
theorem IsGerm.mono {s : T.Simplex 3} {i : Fin 4} {P : ℝ → TangentBundle (𝓡∂ (2 + 1)) M}
    {δ δ' : ℝ} (hg : IsGerm T s i P δ) (h0 : 0 < δ') (h : δ' ≤ δ) : IsGerm T s i P δ' where
  pos := h0
  smooth := hg.smooth.mono (Icc_subset_Icc le_rfl h)
  base := hg.base
  mem τ hτ := hg.mem τ ⟨hτ.1, hτ.2.trans h⟩
  rises τ hτ := germVelocity_mono hg.smooth h0 h hτ ▸ hg.rises τ ⟨hτ.1, hτ.2.trans h⟩
  sheets τ hτ := germVelocity_mono hg.smooth h0 h hτ ▸ hg.sheets τ ⟨hτ.1, hτ.2.trans h⟩

/-- The velocity of a germ has its derivative along the coordinates. -/
theorem hasDerivWithinAt_germ (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {s : T.Simplex 3}
    {P : ℝ → TangentBundle (𝓡∂ (2 + 1)) M} {δ τ : ℝ}
    (hP : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ P (Icc 0 δ)) (hτ : τ ∈ Icc 0 δ)
    (hs : ∀ u ∈ Icc 0 δ, (P u).1 ∈ T.simplex s.1) :
    HasDerivWithinAt (fun u => cellCoord T s (P u).1)
      (cellVelocity T s (germVelocity P δ τ)) (Icc 0 δ) τ :=
  hasDerivWithinAt_cellCoord hT
    ((contMDiffOn_proj hP τ hτ).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    (fun u hu => hs u hu) (hs τ hτ)

/-- The coordinate of the opposite vertex does not fall where a curve from the centre of the face
returns to the tetrahedron. -/
theorem rate_cellVelocity_nonneg (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {s : T.Simplex 3} {i : Fin 4}
    {γ : ℝ → M} {v : EuclideanSpace ℝ (Fin (2 + 1))}
    (hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ (Ici 0) 0
      (ContinuousLinearMap.toSpanSingleton ℝ v))
    (h0 : γ 0 = facePoint T s i) (hfreq : ∃ᶠ τ in 𝓝[>] 0, γ τ ∈ T.simplex s.1) :
    0 ≤ rate (cellVelocity T s ⟨facePoint T s i, v⟩) i := by
  rw [← h0]
  set S : Set ℝ := {τ | 0 ≤ τ ∧ γ τ ∈ T.simplex s.1}
  have hd := hasDerivWithinAt_cellCoord hT (hγ.mono (fun τ hτ => hτ.1 : S ⊆ Ici 0))
    (fun τ hτ => hτ.2) (h0 ▸ cellPoint_mem s _)
  have hl : HasDerivWithinAt (fun τ => rate (cellCoord T s (γ τ)) i)
      (rate (cellVelocity T s ⟨γ 0, v⟩) i) S 0 := by
    have e := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
      rate).hasFDerivAt.comp_hasDerivWithinAt 0 hd
    refine e.congr_deriv (congrArg (fun u => rate (cellVelocity T s ⟨γ 0, u⟩) i) ?_)
    exact one_smul ℝ v
  have hne : (𝓝[S \ {0}] (0 : ℝ)).NeBot := by
    refine (frequently_mem_iff_neBot).1 ?_
    refine ((hfreq.and_eventually self_mem_nhdsWithin).filter_mono nhdsWithin_le_nhds).mono
      fun τ hτ => ⟨⟨(mem_Ioi.1 hτ.2).le, hτ.1⟩, (mem_Ioi.1 hτ.2).ne'⟩
  refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hl) ?_
  filter_upwards [self_mem_nhdsWithin] with τ ⟨⟨hτ, hτs⟩, hτ0⟩
  have hb : bary (cellCoord T s (γ 0)) i ≤ bary (cellCoord T s (γ τ)) i := by
    refine le_of_eq_of_le ?_ (cellCoord_mem hτs i)
    rw [h0, cellCoord_facePoint, bary_faceCentre, Fin.insertNth_apply_same]
  simp only [bary, Pi.add_apply, add_le_add_iff_left] at hb
  rw [slope_def_field]
  exact div_nonneg (by linarith) (by linarith)

/-- The coordinates of the velocity of a framed curve in a tetrahedron are continuous. -/
theorem continuousOn_germVelocity (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {s : T.Simplex 3}
    {P : ℝ → TangentBundle (𝓡∂ (2 + 1)) M} {d : ℝ}
    (hP : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (fun u => (P u).1) (Icc 0 d)) (hd : 0 < d)
    (hin : ∀ τ ∈ Icc 0 d, (P τ).1 ∈ T.simplex s.1) :
    ContinuousOn (fun τ => cellVelocity T s (germVelocity P d τ)) (Icc 0 d) := by
  have h := hP.continuousOn_tangentMapWithin (by simp)
    (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc hd))
  have hi : Continuous fun τ : ℝ => (⟨τ, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact (continuousOn_cellVelocity hT s).comp
    (h.comp hi.continuousOn fun τ hτ => hτ) fun τ hτ => hin τ hτ

variable [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
/-- **A germ from conditions at the centre.** A smooth framed curve from the centre of a face that
stays in the tetrahedron near it, starting with rising opposite coordinate and framed on the
positive side of the sheets, is a germ over a short interval. -/
theorem exists_isGerm (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {s : T.Simplex 3} {i : Fin 4}
    {P : ℝ → TangentBundle (𝓡∂ (2 + 1)) M} {δ : ℝ} (hδ : 0 < δ)
    (hP : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ P (Icc 0 δ))
    (h0 : (P 0).1 = facePoint T s i)
    (hev : ∀ᶠ τ in 𝓝[>] 0, (P τ).1 ∈ T.simplex s.1)
    (hrise : 0 < rate (cellVelocity T s (germVelocity P δ 0)) i)
    (hsheets : 0 < (-1 : ℝ) ^ (i : ℕ) *
      det3 (cellVelocity T s (germVelocity P δ 0)) (sheetRow i) (cellVelocity T s (P 0))) :
    ∃ δ', IsGerm T s i P δ' := by
  obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set d := min δ (η / 2)
  have hd : 0 < d := lt_min hδ (half_pos hη)
  have hin : ∀ τ ∈ Icc 0 d, (P τ).1 ∈ T.simplex s.1 := fun τ hτ => by
    rcases hτ.1.eq_or_lt with rfl | h
    · exact h0 ▸ cellPoint_mem s _
    · exact hηs ⟨h, lt_of_le_of_lt (hτ.2.trans (min_le_right _ _)) (by linarith [hη.out])⟩
  have hPd := hP.mono (Icc_subset_Icc le_rfl (min_le_left δ (η / 2)))
  have hv0 : germVelocity P d 0 = germVelocity P δ 0 :=
    germVelocity_mono hP hd (min_le_left _ _) (left_mem_Icc.2 hd.le)
  have hV : ContinuousOn (fun τ => cellVelocity T s (germVelocity P d τ)) (Icc 0 d) :=
    continuousOn_germVelocity hT (contMDiffOn_proj hPd) hd hin
  have hF : ContinuousOn (fun τ => cellVelocity T s (P τ)) (Icc 0 d) :=
    (continuousOn_cellVelocity hT s).comp hPd.continuousOn fun τ hτ => hin τ hτ
  have hrC : ContinuousOn (fun τ => rate (cellVelocity T s (germVelocity P d τ)) i) (Icc 0 d) :=
    ((continuous_apply i).comp rate.continuous).comp_continuousOn hV
  have hdet : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (-1 : ℝ) ^ (i : ℕ) * det3 p.1 (sheetRow i) p.2 := by
    unfold det3
    fun_prop
  have hsC := hdet.comp_continuousOn (hV.prodMk hF)
  have hcC : ∀ j, ContinuousOn (fun τ => bary (cellCoord T s (P τ).1) j) (Icc 0 d) := fun j =>
    ((continuous_apply j).comp (continuous_bary.comp (continuous_cellCoord s))).comp_continuousOn
      (contMDiffOn_proj hPd).continuousOn
  have hpos : ∀ j, j ≠ i → 0 < bary (cellCoord T s (P 0).1) j := fun j hj => by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [h0, cellCoord_facePoint, bary_faceCentre, Fin.insertNth_apply_succAbove]
    fin_cases k <;> simp
  have hall : ∀ᶠ τ in 𝓝[Icc 0 d] 0, 0 < rate (cellVelocity T s (germVelocity P d τ)) i ∧
      0 < (-1 : ℝ) ^ (i : ℕ) * det3 (cellVelocity T s (germVelocity P d τ)) (sheetRow i)
        (cellVelocity T s (P τ)) ∧
      ∀ j, j ≠ i → 0 < bary (cellCoord T s (P τ).1) j := by
    have hm := left_mem_Icc.2 hd.le
    refine ((hrC 0 hm).eventually_const_lt ?_).and (((hsC 0 hm).eventually_const_lt ?_).and
      (eventually_all.2 fun j => ?_))
    · simpa [hv0] using hrise
    · simpa [hv0] using hsheets
    · by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      · exact ((hcC j 0 hm).eventually_const_lt (hpos j hj)).mono fun _ h _ => h
  rw [nhdsWithin_Icc_eq_nhdsGE hd] at hall
  obtain ⟨c, hc, hcs⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hall
  set d' := min c d
  have hd' : 0 < d' := lt_min hc hd
  have key : ∀ τ ∈ Icc 0 d', _ := fun τ hτ => hcs ⟨hτ.1, hτ.2.trans (min_le_left c d)⟩
  have hmono : StrictMonoOn (fun τ => bary (cellCoord T s (P τ).1) i) (Icc 0 d') := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun τ => rate (cellVelocity T s (germVelocity P d τ)) i) (convex_Icc _ _)
      ((hcC i).mono (Icc_subset_Icc le_rfl (min_le_right c d))) (fun τ hτ => ?_)
      fun τ hτ => (key τ (interior_subset hτ)).1
    rw [interior_Icc] at hτ ⊢
    have h := hasDerivWithinAt_germ hT hPd (τ := τ)
      ⟨hτ.1.le, hτ.2.le.trans (min_le_right c d)⟩ hin
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
      rate).hasFDerivAt.comp_hasDerivWithinAt τ h).const_add _ |>.mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (min_le_right c d)))
  refine ⟨d', hd', hPd.mono (Icc_subset_Icc le_rfl (min_le_right c d)), h0, fun τ hτ => ?_,
    fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have hs' := hin τ ⟨hτ.1.le, hτ.2.trans (min_le_right c d)⟩
    have hpj : ∀ j, 0 < bary (cellCoord T s (P τ).1) j := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · refine lt_of_eq_of_lt ?_ (hmono (left_mem_Icc.2 hd'.le) (Ioc_subset_Icc_self hτ) hτ.1)
        simp only []; rw [h0, cellCoord_facePoint, bary_faceCentre, Fin.insertNth_apply_same]
      · exact (key τ (Ioc_subset_Icc_self hτ)).2.2 j hj
    intro j
    have := hpj j
    rwa [bary_cellCoord hs'] at this
  · rw [germVelocity_mono hPd hd' (min_le_right c d) hτ]
    exact (key τ hτ).1
  · rw [germVelocity_mono hPd hd' (min_le_right c d) hτ]
    exact (key τ hτ).2.1

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- The velocity over an interval of a curve with a two-sided differential. -/
theorem germVelocity_eq {P : ℝ → TangentBundle (𝓡∂ (2 + 1)) M} {δ : ℝ} (hδ : 0 < δ)
    {v : EuclideanSpace ℝ (Fin (2 + 1))} (h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun u => (P u).1) (0 : ℝ) (ContinuousLinearMap.toSpanSingleton ℝ v)) :
    germVelocity P δ 0 = ⟨(P 0).1, v⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact (DFunLike.congr_fun (h.hasMFDerivWithinAt.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      ((uniqueDiffOn_Icc hδ) 0 (left_mem_Icc.2 hδ.le)))) (1 : ℝ)).trans (one_smul ℝ v)

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- The centre of an inner face is inside the manifold. -/
theorem isInteriorPoint_facePoint {s s' : T.Simplex 3} {i i' : Fin 4}
    (h : partner T (s, i) = some (s', i')) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (facePoint T s i) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : s.toSingular ⟨bary (faceCentre i), bary_mem_stdSimplex (faceCentre_mem i)⟩ ∈
      (𝓡∂ (2 + 1)).boundary M := by
    rwa [facePoint, cellPoint, dif_pos (faceCentre_mem i)] at hb
  have hzero : ∀ j, bary (faceCentre i) j = 0 → j = i := fun j hj => by
    by_contra hji
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    rw [bary_faceCentre, Fin.insertNth_apply_succAbove] at hj
    fin_cases k <;> simp at hj
  obtain ⟨j, hj, hnone⟩ := (toSingular_mem_boundary_iff T s _ (Finset.card_le_one.2
    fun a ha b hb => (hzero a (Finset.mem_filter.1 ha).2).trans
      (hzero b (Finset.mem_filter.1 hb).2).symm)).1 hb'
  rw [hzero j hj, h] at hnone
  exact Option.some_ne_none _ hnone

omit [T2Space M] [CompactSpace M] in
/-- A smooth framed curve through an interior point with given velocity and framing there. -/
theorem exists_framed_curve {x : M} (hx : (𝓡∂ (2 + 1)).IsInteriorPoint x)
    (w F : EuclideanSpace ℝ (Fin (2 + 1))) :
    ∃ (Z : ℝ → TangentBundle (𝓡∂ (2 + 1)) M) (r : ℝ), 0 < r ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ Z (Icc (-r) r) ∧ Z 0 = ⟨x, F⟩ ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun τ => (Z τ).1) (0 : ℝ)
        (ContinuousLinearMap.toSpanSingleton ℝ w) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun τ => (Z (-τ)).1) (0 : ℝ)
        (ContinuousLinearMap.toSpanSingleton ℝ (-w)) := by
  set φ := extChartAt (𝓡∂ (2 + 1)) x
  set O := interior φ.target
  have hpO : φ x ∈ O :=
    ((𝓡∂ (2 + 1)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x)
      (mem_chart_source _ x)).1 hx
  have hsymm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (𝓡∂ (2 + 1)) ∞ φ.symm O :=
    (contMDiffOn_extChartAt_symm x).mono interior_subset
  have hsd := ((hsymm.contMDiffAt (isOpen_interior.mem_nhds hpO)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  set A := mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) φ x
  set B := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (𝓡∂ (2 + 1)) φ.symm (φ x)
  have hBA : ∀ v : EuclideanSpace ℝ (Fin (2 + 1)), B (A v) = v := fun v => by
    have he : φ.symm ∘ φ =ᶠ[𝓝 x] id :=
      eventually_of_mem (extChartAt_source_mem_nhds x) fun y hy => φ.left_inv hy
    have h1 := mfderiv_comp x hsd.mdifferentiableAt
      (mdifferentiableAt_extChartAt (I := 𝓡∂ (2 + 1)) (mem_chart_source _ x))
    rw [he.mfderiv_eq, mfderiv_id] at h1
    exact (DFunLike.congr_fun h1 v).symm
  set Aw : EuclideanSpace ℝ (Fin (2 + 1)) := A w
  set AF : EuclideanSpace ℝ (Fin (2 + 1)) := A F
  set l : ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun τ => φ x + τ • Aw
  have hl : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hl0 : l 0 = φ x := by simp [l]
  obtain ⟨r, hr, hrO⟩ : ∃ r > 0, ∀ τ ∈ Icc (-r) r, l τ ∈ O := by
    have he : ∀ᶠ τ in 𝓝 (0 : ℝ), l τ ∈ O :=
      hl.continuous.continuousAt.eventually_mem (isOpen_interior.mem_nhds (hl0.symm ▸ hpO))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 he
    exact ⟨r / 2, half_pos hr, fun τ hτ => hball (by
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hτ.1, hτ.2])⟩
  have hd : ∀ (g : ℝ → EuclideanSpace ℝ (Fin (2 + 1))) (v : EuclideanSpace ℝ (Fin (2 + 1))),
      HasDerivAt g (A v : EuclideanSpace ℝ (Fin (2 + 1))) 0 → g 0 = φ x →
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (φ.symm ∘ g) (0 : ℝ)
        (ContinuousLinearMap.toSpanSingleton ℝ v) := fun g v hg h0 => by
    rw [← h0] at hsd
    refine (hsd.comp (0 : ℝ) hg.hasFDerivAt.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
    show B ((1 : ℝ) • A v) = (1 : ℝ) • v
    rw [one_smul, one_smul]
    exact hBA v
  refine ⟨fun τ => tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (𝓡∂ (2 + 1)) φ.symm
    ⟨l τ, AF⟩, r, hr, ?_, ?_, ?_, ?_⟩
  · have h1 := hsymm.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      isOpen_interior.uniqueMDiffOn
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))).tangent ∞
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))).symm ∘
          fun τ => (l τ, AF)) :=
      contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp (by
        have h3 := (hl.prodMk (contDiff_const (c := AF))).contMDiff
        rw [modelWithCornersSelf_prod] at h3
        exact h3)
    refine (h1.comp h2.contMDiffOn fun τ hτ => hrO τ hτ).congr fun τ hτ => ?_
    exact (tangentMapWithin_eq_tangentMap (isOpen_interior.uniqueMDiffWithinAt (hrO τ hτ))
      ((hsymm.contMDiffAt (isOpen_interior.mem_nhds (hrO τ hτ))).mdifferentiableAt
        (by simp))).symm
  · refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show φ.symm (l 0) = x
      rw [hl0]
      exact φ.left_inv (mem_extChartAt_source x)
    · show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (𝓡∂ (2 + 1)) φ.symm (l 0) AF = F
      rw [hl0]
      exact hBA F
  · exact hd l w (((hasDerivAt_id (0 : ℝ)).smul_const Aw).const_add (φ x) |>.congr_deriv
      (one_smul ℝ _)) hl0
  · refine hd (fun τ => l (-τ)) (-w) ?_ (by simp [hl0])
    refine (((hasDerivAt_id (0 : ℝ)).neg.smul_const Aw).const_add (φ x)).congr_deriv ?_
    rw [neg_one_smul]
    exact (A.map_neg w).symm

omit [T2Space M] [CompactSpace M] in
/-- A velocity transverse to a face in one tetrahedron at it is so in the other. -/
theorem rate_cellVelocity_ne_zero (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {s s' : T.Simplex 3}
    {i i' : Fin 4} (hface : s'.face i' = s.face i) {b : ℝ × ℝ × ℝ} (hb : rate b i ≠ 0) :
    rate (cellVelocity T s' ⟨facePoint T s i, cellFrame T s (faceCentre i) b⟩) i' ≠ 0 := by
  intro h0
  rw [← facePoint_eq hface] at h0
  set a' := cellVelocity T s' ⟨facePoint T s' i', cellFrame T s (faceCentre i) b⟩
  have hsum : ∑ m, i.insertNth (0 : ℝ) (fun k => rate a' (i'.succAbove k)) m = 0 := by
    have h2 := sum_rate a'
    rw [Fin.sum_univ_succAbove _ i', h0, zero_add] at h2
    simpa [Fin.sum_univ_succAbove _ i] using h2
  have he := cellFrame_eq_of_face hT hface
    (a := lastThree (i.insertNth 0 fun k => rate a' (i'.succAbove k)))
    (by rw [rate_lastThree hsum, Fin.insertNth_apply_same]) h0 fun k => by
      rw [rate_lastThree hsum, Fin.insertNth_apply_succAbove]
  have hw := cellFrame_cellVelocity hT s' (cellPoint_mem s' (faceCentre i'))
    (cellFrame T s (faceCentre i) b)
  rw [show cellCoord T s' (cellPoint T s' (faceCentre i')) = faceCentre i' from
    cellCoord_facePoint s' i'] at hw
  apply hb
  rw [(bijective_cellFrame hT s (faceCentre_mem i)).1 (hw.symm.trans he), rate_lastThree hsum,
    Fin.insertNth_apply_same]

/-- **The germs at an inner face** are the two halves of one smooth framed curve. -/
theorem exists_isGerm_pair (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {s s' : T.Simplex 3}
    {i i' : Fin 4} (h : partner T (s, i) = some (s', i')) :
    ∃ (Z : ℝ → TangentBundle (𝓡∂ (2 + 1)) M) (δ : ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ Z (Icc (-δ) δ) ∧
      IsGerm T s i (fun τ => Z (-τ)) δ ∧ IsGerm T s' i' Z δ := by
  obtain ⟨-, hface⟩ := (partner_eq_some_iff T (s, i) (s', i')).1 h
  set w : EuclideanSpace ℝ (Fin (2 + 1)) := cellFrame T s (faceCentre i) (awayStep i)
  set F : EuclideanSpace ℝ (Fin (2 + 1)) := cellFrame T s (faceCentre i) (faceStep i)
  obtain ⟨Z, r, hr, hZ, hZ0, hw, hw'⟩ := exists_framed_curve (isInteriorPoint_facePoint h) w F
  have hx : (Z 0).1 = facePoint T s i := by rw [hZ0]
  have hx' : (Z 0).1 = facePoint T s' i' := hx.trans (facePoint_eq hface).symm
  have hcv : cellVelocity T s ⟨facePoint T s i, w⟩ = awayStep i :=
    cellVelocity_cellFrame hT s (faceCentre_mem i) _
  have hF : cellVelocity T s ⟨facePoint T s i, F⟩ = faceStep i :=
    cellVelocity_cellFrame hT s (faceCentre_mem i) _
  have hF' : cellVelocity T s' ⟨facePoint T s' i', F⟩ = faceStep i' := by
    rw [show F = cellFrame T s' (faceCentre i') (faceStep i') from
      (cellFrame_faceStep_eq hT hface).symm]
    exact cellVelocity_cellFrame hT s' (faceCentre_mem i') _
  have hneg : ∀ (q : T.Simplex 3) (y : M),
      cellVelocity T q ⟨y, -w⟩ = -cellVelocity T q ⟨y, w⟩ := fun q y => by
    rw [← neg_one_smul ℝ w, cellVelocity_smul, neg_one_smul]
  have hor : ∀ {γ : ℝ → M} {L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))},
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ (0 : ℝ) L → γ 0 = facePoint T s i →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), γ τ ∈ T.simplex s.1 ∨ γ τ ∈ T.simplex s'.1 := fun hd h0 => by
    have h3 := hd.continuousAt.tendsto
    rw [h0] at h3
    refine nhdsWithin_le_nhds ((h3.eventually (eventually_exists_mem_simplex s i)).mono ?_)
    rintro τ ⟨a, ha, hy⟩
    by_cases has : a.1 = s
    · exact Or.inl (has ▸ hy)
    · refine Or.inr ?_
      obtain rfl := Option.some.inj
        (((partner_eq_some_iff T (s, i) a).2 ⟨has, ha⟩).symm.trans h)
      exact hy
  have hplus : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (Z τ).1 ∈ T.simplex s'.1 := by
    refine ((hor hw hx).and (not_frequently.1 fun hf => ?_)).mono fun τ hτ =>
      hτ.1.resolve_left hτ.2
    have h1 := rate_cellVelocity_nonneg hT hw.hasMFDerivWithinAt hx hf
    rw [hcv, rate_awayStep_self] at h1
    linarith
  have hr' : 0 < rate (cellVelocity T s' ⟨facePoint T s' i', w⟩) i' := by
    refine (rate_cellVelocity_nonneg hT hw.hasMFDerivWithinAt hx' hplus.frequently).lt_of_ne'
      ?_
    rw [facePoint_eq hface]
    exact rate_cellVelocity_ne_zero hT hface (by rw [rate_awayStep_self]; norm_num)
  have hminus : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (Z (-τ)).1 ∈ T.simplex s.1 := by
    refine ((hor hw' (by rw [neg_zero, hx])).and (not_frequently.1 fun hf => ?_)).mono
      fun τ hτ => hτ.1.resolve_right hτ.2
    have h1 := rate_cellVelocity_nonneg hT hw'.hasMFDerivWithinAt (by rw [neg_zero, hx']) hf
    rw [hneg, map_neg, Pi.neg_apply] at h1
    linarith
  obtain ⟨δ₁, h₁⟩ : ∃ δ, IsGerm T s i (fun τ => Z (-τ)) δ := by
    have hv : germVelocity (fun τ => Z (-τ)) r 0 = ⟨facePoint T s i, -w⟩ := by
      rw [germVelocity_eq hr hw', neg_zero]
      exact congrArg (fun y => (⟨y, -w⟩ : TangentBundle (𝓡∂ (2 + 1)) M)) hx
    refine exists_isGerm hT hr (hZ.comp contDiff_neg.contMDiff.contMDiffOn fun τ hτ =>
      ⟨by simp only [neg_le_neg_iff]; exact hτ.2, by linarith [hτ.1]⟩)
      (by simp [hx]) hminus ?_ ?_
    · rw [hv, hneg, hcv, map_neg, Pi.neg_apply, rate_awayStep_self]
      norm_num
    · rw [hv, hneg, hcv, neg_zero, hZ0, hF, ← add_zero (faceStep i),
        ← zero_smul ℝ (-awayStep i), det3_sheets, map_neg, Pi.neg_apply, rate_awayStep_self]
      norm_num
  obtain ⟨δ₂, h₂⟩ : ∃ δ, IsGerm T s' i' Z δ := by
    have hv : germVelocity Z r 0 = ⟨facePoint T s' i', w⟩ := by
      rw [germVelocity_eq hr hw]
      exact congrArg (fun y => (⟨y, w⟩ : TangentBundle (𝓡∂ (2 + 1)) M)) hx'
    refine exists_isGerm hT hr (hZ.mono (Icc_subset_Icc (by linarith) le_rfl)) hx' hplus
      (by rw [hv]; exact hr') ?_
    rw [hv, hZ0, ← facePoint_eq hface, hF', ← add_zero (faceStep i'),
      ← zero_smul ℝ (cellVelocity T s' ⟨facePoint T s' i', w⟩), det3_sheets]
    exact mul_pos two_pos hr'
  refine ⟨Z, min (min δ₁ δ₂) r, hZ.mono (Icc_subset_Icc (neg_le_neg (min_le_right _ _))
    (min_le_right _ _)), h₁.mono ?_ ((min_le_left _ _).trans (min_le_left _ _)),
    h₂.mono ?_ ((min_le_left _ _).trans (min_le_right _ _))⟩ <;>
  exact lt_min (lt_min h₁.pos h₂.pos) hr

end FieldTheoryResults.Orbifold.Dual

end
