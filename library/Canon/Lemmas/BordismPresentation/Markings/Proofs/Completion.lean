/-
Disjoint essential curves inside a piece, no two parallel, occur together in a marking.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartMarking
import Canon.Lemmas.BordismPresentation.Markings.Complete.OutsideCharts
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Exists
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CompletionExclusion
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CompletionPieces
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CutPants

/-!
# Completing curves to markings

Finitely many disjoint curves inside a piece of a marking, essential there and no two of them
parallel there, each with a point on it, occur in a marking which agrees with the given one
outside the piece: the pieces which they leave are surfaces of negative Euler characteristic,
which are cut into pairs of pants, and these carry charts with the points at the lowest points.

## Main results

* `BordismPresentation.Markings.exists_agreeOutside_carrying`
-/

noncomputable section

open Set Topology Metric Function Surface
open scoped Manifold ContDiff

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {U : Set S}
  {D : Set (Set S)} {g n : ℕ}

/-- A piece left by the curves is cut into pairs of pants with charts. -/
theorem exists_pants_of_piece (hS : IsOfType S g n 0) (hU : M.IsAdapted U) (hD : D.Finite)
    (hne : D.Nonempty) (hDi : ∀ c ∈ D, IsInnerCurve U c) (hDc : D.Pairwise (Compat U)) {W : Set S}
    (hW : W ∈ piecesIn I U (outer M U ∪ D)) :
    ∃ F Q : Set (Set S), F.Finite ∧
      ((∀ c ∈ F, IsSimpleClosedCurve c ∧ c ⊆ W) ∧ F.Pairwise Disjoint) ∧
      ((∀ P ∈ Q, IsOpen P ∧ IsConnected P) ∧ Q.Pairwise Disjoint ∧ ⋃₀ Q = W \ ⋃₀ F) ∧
      ∀ C' V : Set _, outer M U ∪ D ⊆ C' → F ⊆ C' →
        (∀ d, d ∈ C' ∨ IsBoundaryCircle I d → (d ∩ V).Nonempty) →
        ∀ P ∈ Q, IsCutComponent I C' P → ∃ φ : ℂ → S,
          IsPieceChart X C' V 2 Planar.pantsHoles φ ∧
            φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P := by
  have := X.t2Space
  obtain ⟨hf, hc, hd, hb⟩ := outer_union_curves hU hD hDi (hDc.mono' fun _ _ h => h.1)
  obtain ⟨K, _, _, _, ⟨T⟩⟩ := exists_cutModel X hS hf hc hd hb hW.1
  obtain ⟨-, h3⟩ := three_le_of_cutModel hS hU hD hne hDi hDc hW.1 hW.2 T
  obtain ⟨P⟩ := nonempty_pantsCutting T.isOfType h3
  have hWo := isOpen_of_isCutComponent_of_finite hf hc hW.1
  refine ⟨(fun d => T.toFun '' d) '' P.curves, T.pantsImage '' P.maps,
    P.finite_curves.image _, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨d, hd', rfl⟩
    exact ⟨T.isSimpleClosedCurve_image (P.isSimpleClosedCurve d hd') (P.isPlanarAt d hd'),
      fun _ ⟨x, hx, e⟩ => e ▸ T.image_eq.subset (mem_image_of_mem _ (P.isPlanarAt d hd' x hx))⟩
  · rintro _ ⟨d, hd', rfl⟩ _ ⟨d', hd'', rfl⟩ hne'
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    have hdd : d ≠ d' := fun e => hne' (e ▸ rfl)
    exact disjoint_left.1 (P.pairwise_disjoint hd' hd'' hdd) hx
      (T.injOn (P.isPlanarAt d' hd'' x' hx') (P.isPlanarAt d hd' x hx) h ▸ hx')
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨T.isOpen_pantsImage P hψ hW.1 hWo, T.isConnected_pantsImage P hψ⟩
  · rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨ψ', hψ', rfl⟩ hne'
    exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h =>
      hne' (congrArg _ (T.eq_of_pantsImage P hψ hψ' h)))
  · rw [sUnion_image, sUnion_image]
    refine Subset.antisymm (iUnion₂_subset fun ψ hψ => T.pantsImage_subset P hψ) fun y hy => ?_
    obtain ⟨ψ, hψ, h⟩ := T.exists_pantsImage P hy.1 hy.2
    exact mem_biUnion hψ h
  · rintro C' V hC hF hV _ ⟨ψ, hψ, rfl⟩ hP
    exact T.exists_pieceChart P hψ X hW.1 hWo hC (fun d hd' => hF (mem_image_of_mem _ hd')) hP hV

/-- **Completion.**  Disjoint curves inside a piece of a marking, essential there and no two
parallel there, with a point on each, occur in a marking which agrees with the given one outside
the piece. -/
theorem exists_agreeOutside_carrying (hS : IsOfType S g n 0) (hU : M.IsAdapted U) (hDf : D.Finite)
    (hDU : ∀ c ∈ D, c ⊆ U) (hDd : D.Pairwise Disjoint)
    (hess : ∀ c ∈ D, IsEssentialCurve (Subtype.val ⁻¹' c : Set U))
    (hpar : ∀ c ∈ D, ∀ d ∈ D, c ≠ d → ¬ IsParallelIn U c d) (p : Set S → S)
    (hp : ∀ c ∈ D, p c ∈ c) :
    ∃ N, Marking.AgreeOutside U M N ∧ ∀ c ∈ D, c ∈ N.curves ∧ p c ∈ N.points := by
  classical
  have := X.t2Space
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨M, ⟨hU, hU, rfl, rfl, rfl⟩, fun c hc => hc.elim⟩
  have : Nonempty S := ⟨p hne.some⟩
  have hDi : ∀ c ∈ D, IsInnerCurve U c := fun c hc => ⟨hDU c hc, hess c hc⟩
  have hDc : D.Pairwise (Compat U) := fun c hc d hd hcd =>
    ⟨hDd hc hd hcd, hpar c hc d hd hcd⟩
  obtain ⟨hf, hΓc, hΓd, hΓb⟩ := outer_union_curves hU hDf hDi hDd
  have hfin := finite_piecesIn_of_curves hS hU hDf hDi hDd hne
  choose! F Q hFf hFc hQ hchart using fun W (hW : W ∈ piecesIn I U (outer M U ∪ D)) =>
    exists_pants_of_piece hS hU hDf hne hDi hDc hW
  -- the curves, their points and the pieces
  set G : Set (Set S) := D ∪ ⋃ W ∈ piecesIn I U (outer M U ∪ D), F W with hG
  have hWr : ∀ W ∈ piecesIn I U (outer M U ∪ D), ∀ x ∈ W,
      x ∈ U ∧ x ∉ I.boundary S ∧ ∀ c ∈ outer M U ∪ D, x ∉ c := fun W hW x hx =>
    ⟨hW.2 hx, mem_region.1 (subset_region hW.1 hx)⟩
  have hWd : ∀ W ∈ piecesIn I U (outer M U ∪ D), ∀ W' ∈ piecesIn I U (outer M U ∪ D),
      ∀ x ∈ W, x ∈ W' → W = W' := fun W hW W' hW' x hx hx' =>
    (eq_or_disjoint hW'.1 hW.1).resolve_right fun h => disjoint_left.1 h hx hx'
  have hGc : ∀ c ∈ G, IsSimpleClosedCurve c ∧ c ⊆ U := by
    rintro c (hc | hc)
    · exact ⟨(hDi c hc).isSimpleClosedCurve, hDU c hc⟩
    · obtain ⟨W, hW, hc⟩ := mem_iUnion₂.1 hc
      exact ⟨((hFc W hW).1 c hc).1, ((hFc W hW).1 c hc).2.trans hW.2⟩
  have hGf : G.Finite := hDf.union (hfin.biUnion hFf)
  have hGd : G.Pairwise Disjoint := by
    rintro c (hc | hc) d (hd | hd) hcd
    · exact hDd hc hd hcd
    · obtain ⟨W, hW, hd⟩ := mem_iUnion₂.1 hd
      exact disjoint_left.2 fun x hxc hxd =>
        (hWr W hW x (((hFc W hW).1 d hd).2 hxd)).2.2 c (Or.inr hc) hxc
    · obtain ⟨W, hW, hc⟩ := mem_iUnion₂.1 hc
      exact disjoint_left.2 fun x hxc hxd =>
        (hWr W hW x (((hFc W hW).1 c hc).2 hxc)).2.2 d (Or.inr hd) hxd
    · obtain ⟨W, hW, hc⟩ := mem_iUnion₂.1 hc
      obtain ⟨W', hW', hd⟩ := mem_iUnion₂.1 hd
      refine disjoint_left.2 fun x hxc hxd => ?_
      obtain rfl := hWd W hW W' hW' x (((hFc W hW).1 c hc).2 hxc) (((hFc W' hW').1 d hd).2 hxd)
      exact disjoint_left.1 ((hFc W hW).2 hc hd hcd) hxc hxd
  have houter : ∀ c ∈ outer M U, Disjoint c U := fun c hc =>
    (curve_subset_or_disjoint hU hc.1).resolve_left hc.2
  let r : Set S → S := fun c => if c ∈ D then p c else
    if h : c.Nonempty then h.choose else p c
  have hr : ∀ c ∈ G, r c ∈ c := fun c hc => by
    by_cases hcD : c ∈ D
    · simp only [r, if_pos hcD]
      exact hp c hcD
    · simp only [r, if_neg hcD, dif_pos (hGc c hc).1.isConnected.nonempty]
      exact (hGc c hc).1.isConnected.nonempty.choose_spec
  let pts : Set S := (M.points \ U) ∪ r '' G
  let C : Set (Set S) := outer M U ∪ G
  let V : Set S := pts ∪ X.markedPoints
  have hCsub : outer M U ∪ D ⊆ C := union_subset_union_right _ subset_union_left
  have hCc : ∀ c ∈ C, IsSimpleClosedCurve c := by
    rintro c (hc | hc)
    exacts [hΓc c (Or.inl hc), (hGc c hc).1]
  have hCd : C.Pairwise Disjoint := by
    rintro c (hc | hc) d (hd | hd) hcd
    · exact hΓd (Or.inl hc) (Or.inl hd) hcd
    · exact (houter c hc).mono_right (hGc d hd).2
    · exact ((houter d hd).mono_right (hGc c hc).2).symm
    · exact hGd hc hd hcd
  have hCb : ∀ c ∈ C, Disjoint c (I.boundary S) := by
    rintro c (hc | hc)
    · exact M.disjoint_boundary c hc.1
    · exact disjoint_left.2 fun x hx => notMem_boundary_of_isAdapted hU ((hGc c hc).2 hx)
  have hpt : ∀ c ∈ C, ∃! q, q ∈ pts ∧ q ∈ c := by
    rintro c (hc | hc)
    · obtain ⟨q, ⟨hq, hqc⟩, hu⟩ := M.existsUnique_point c hc.1
      refine ⟨q, ⟨Or.inl ⟨hq, disjoint_left.1 (houter c hc) hqc⟩, hqc⟩, ?_⟩
      rintro q' ⟨hq' | ⟨d, hd, rfl⟩, hq'c⟩
      · exact hu q' ⟨hq'.1, hq'c⟩
      · exact absurd ((hGc d hd).2 (hr d hd)) (disjoint_left.1 (houter c hc) hq'c)
    · refine ⟨r c, ⟨Or.inr (mem_image_of_mem r hc), hr c hc⟩, ?_⟩
      rintro q' ⟨hq' | ⟨d, hd, rfl⟩, hq'c⟩
      · exact absurd ((hGc c hc).2 hq'c) hq'.2
      · rw [show d = c from by_contra fun h => disjoint_left.1 (hGd hd hc h) (hr d hd) hq'c]
  have hV : ∀ d, d ∈ C ∨ IsBoundaryCircle I d → (d ∩ V).Nonempty := by
    rintro d (hd | ⟨x, hx, rfl⟩)
    · obtain ⟨q, hq, -⟩ := hpt d hd
      exact ⟨q, hq.2, Or.inl hq.1⟩
    · obtain ⟨q, hq, -⟩ := X.existsUnique_markedPoint x hx
      exact ⟨q, hq.2, Or.inr hq.1⟩
  let pieces : Set (Set S) :=
    {P | IsPants M P ∧ Disjoint P U} ∪ ⋃ W ∈ piecesIn I U (outer M U ∪ D), Q W
  have hsub : ∀ W ∈ piecesIn I U (outer M U ∪ D), ∀ P ∈ Q W,
      P ⊆ W ∧ Disjoint P (⋃₀ F W) := fun W hW P hP =>
    have h := (subset_sUnion_of_mem hP).trans (hQ W hW).2.2.subset
    ⟨fun x hx => (h hx).1, disjoint_left.2 fun x hx => (h hx).2⟩
  have hcov : region I C = ⋃₀ pieces := by
    refine Subset.antisymm (fun x hx => ?_) (sUnion_subset ?_)
    · by_cases hxU : x ∈ U
      · have hxr : x ∈ region I (outer M U ∪ D) := region_anti hCsub hx
        have hW : connectedComponentIn (region I (outer M U ∪ D)) x ∈
            piecesIn I U (outer M U ∪ D) :=
          ⟨⟨x, hxr, rfl⟩, subset_of_isPreconnected (isCutComponent_outer hU)
            isPreconnected_connectedComponentIn
            ((connectedComponentIn_subset _ _).trans (region_anti subset_union_left))
            ⟨x, mem_connectedComponentIn hxr, hxU⟩⟩
        obtain ⟨P, hP, hxP⟩ := (hQ _ hW).2.2.symm.subset
          ⟨mem_connectedComponentIn hxr, fun ⟨c, hc, hxc⟩ =>
            (mem_region.1 hx).2 c (Or.inr (Or.inr (mem_biUnion hW hc))) hxc⟩
        exact ⟨P, Or.inr (mem_biUnion hW hP), hxP⟩
      · obtain ⟨P, hP, hPU, hxP⟩ :=
          exists_isPants_outside hU hx hxU
        exact ⟨P, Or.inl ⟨hP, hPU⟩, hxP⟩
    · rintro P (⟨hP, hPU⟩ | hP) x hx
      · obtain ⟨hxb, hxc⟩ := mem_region.1 (subset_region hP hx)
        refine mem_region.2 ⟨hxb, ?_⟩
        rintro c (hc | hc) hxc'
        · exact hxc c hc.1 hxc'
        · exact disjoint_left.1 hPU hx ((hGc c hc).2 hxc')
      · obtain ⟨W, hW, hP⟩ := mem_iUnion₂.1 hP
        obtain ⟨hPW, hPF⟩ := hsub W hW P hP
        obtain ⟨-, hxb, hxc⟩ := hWr W hW x (hPW hx)
        refine mem_region.2 ⟨hxb, ?_⟩
        rintro c (hc | hc | hc) hxc'
        · exact hxc c (Or.inl hc) hxc'
        · exact hxc c (Or.inr hc) hxc'
        · obtain ⟨W', hW', hc⟩ := mem_iUnion₂.1 hc
          obtain rfl := hWd W hW W' hW' x (hPW hx) (((hFc W' hW').1 c hc).2 hxc')
          exact disjoint_left.1 hPF hx ⟨c, hc, hxc'⟩
  have hpo : ∀ P ∈ pieces, IsOpen P ∧ IsConnected P := by
    rintro P (⟨hP, -⟩ | hP)
    · exact ⟨isOpen_of_isCutComponent M Subset.rfl hP, isConnected_of_isCutComponent hP⟩
    · obtain ⟨W, hW, hP⟩ := mem_iUnion₂.1 hP
      exact (hQ W hW).1 P hP
  have hpd : pieces.Pairwise Disjoint := by
    rintro P (⟨hP, hPU⟩ | hP) P' (⟨hP', hPU'⟩ | hP') hPP
    · exact (eq_or_disjoint hP' hP).resolve_left hPP
    · obtain ⟨W, hW, hP'⟩ := mem_iUnion₂.1 hP'
      exact hPU.mono_right ((hsub W hW P' hP').1.trans hW.2)
    · obtain ⟨W, hW, hP⟩ := mem_iUnion₂.1 hP
      exact (hPU'.mono_right ((hsub W hW P hP).1.trans hW.2)).symm
    · obtain ⟨W, hW, hP⟩ := mem_iUnion₂.1 hP
      obtain ⟨W', hW', hP'⟩ := mem_iUnion₂.1 hP'
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain rfl := hWd W hW W' hW' x ((hsub W hW P hP).1 hx) ((hsub W' hW' P' hP').1 hx')
      exact disjoint_left.1 ((hQ W hW).2.1 hP hP' hPP) hx hx'
  have hcharts : ∀ P ∈ pieces, ∃ φ : ℂ → S, IsPieceChart X C V 2 Planar.pantsHoles φ ∧
      φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P := by
    intro P hP
    have hcut := isCutComponent_of_cover (fun P hP => (hpo P hP).1) (fun P hP => (hpo P hP).2)
      hpd hcov hP
    rcases hP with ⟨hP, hPU⟩ | hP
    · exact exists_pieceChart_outside hU (fun c hc => (hGc c hc).2) hP hPU
        (fun x hx => Or.inl (Or.inl hx)) subset_union_right
    · obtain ⟨W, hW, hP⟩ := mem_iUnion₂.1 hP
      exact hchart W hW C V hCsub
        (fun c hc => Or.inr (Or.inr (mem_biUnion hW hc))) hV P hP hcut
  choose! φ hφ hφP using hcharts
  let data : PantsChartData X :=
    { curves := C
      points := pts
      charts := φ '' pieces
      finite_curves := (M.finite_curves.subset fun _ hc => hc.1).union hGf
      isSimpleClosedCurve := hCc
      pairwise_disjoint := hCd
      disjoint_boundary := hCb
      points_subset := by
        rintro x (⟨hx, hxU⟩ | ⟨c, hc, rfl⟩)
        · obtain ⟨c, hc, hxc⟩ := M.points_subset hx
          exact ⟨c, Or.inl ⟨hc, fun h => hxU (h hxc)⟩, hxc⟩
        · exact ⟨c, Or.inr hc, hr c hc⟩
      existsUnique_point := hpt
      isPieceChart := by
        rintro _ ⟨P, hP, rfl⟩
        exact hφ P hP
      eq_of_inter_nonempty := by
        rintro _ ⟨P, hP, rfl⟩ _ ⟨P', hP', rfl⟩ hne'
        rw [hφP P hP, hφP P' hP'] at hne'
        rw [show P = P' from by_contra fun h => disjoint_iff_inter_eq_empty.1 (hpd hP hP' h) ▸
          hne' |>.ne_empty <| rfl]
      cover := fun x hx => by
        obtain ⟨P, hP, hxP⟩ := hcov.subset hx
        exact ⟨φ P, mem_image_of_mem φ hP, (hφP P hP).symm ▸ hxP⟩ }
  have hcomp : Compatible (outer M U) U M data.marking :=
    { cut := isCutComponent_outer hU
      left := fun _ hc => hc.1
      right := fun _ hc => Or.inl hc
      points_eq := fun c hc => by
        refine Subset.antisymm (fun x hx =>
          ⟨hx.1, Or.inl ⟨hx.2, disjoint_left.1 (houter c hc) hx.1⟩⟩) ?_
        rintro x ⟨hxc, hx | ⟨d, hd, rfl⟩⟩
        · exact ⟨hxc, hx.1⟩
        · exact absurd ((hGc d hd).2 (hr d hd)) (disjoint_left.1 (houter c hc) hxc) }
  refine ⟨splice hcomp, agreeOutside_splice hcomp, fun c hc => ?_⟩
  refine ⟨Or.inr ⟨Or.inr (Or.inl hc), hDU c hc⟩, Or.inr ⟨Or.inr ⟨c, Or.inl hc, ?_⟩, ?_⟩⟩
  · simp only [r, if_pos hc]
  · exact hDU c hc (hp c hc)

end BordismPresentation.Markings
