/-
The pieces into which disjoint curves cut a piece of a marking.
-/
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Curves
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Sides
import Canon.Lemmas.BordismPresentation.Markings.Pieces
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CutModel

/-!
# The pieces cut off by curves inside a piece

Let finitely many disjoint curves lie in a piece `U` of a marking.  Together with the curves of
the marking outside `U` they cut `U` into pieces; the closure of each contains one of the curves,
and as each curve has two sides there are finitely many pieces.

## Main results

* `BordismPresentation.Markings.isCutComponent_of_cover`: open connected disjoint sets which fill
  the interior off the curves are the pieces.
* `BordismPresentation.Markings.finite_piecesIn_of_curves`
-/

noncomputable section

open Set Topology Metric Function Surface
open scoped Manifold ContDiff

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Disjoint connected open sets which fill the interior off curves are its pieces. -/
theorem isCutComponent_of_cover {C : Set (Set S)} {Q : Set (Set S)}
    (ho : ∀ W ∈ Q, IsOpen W) (hc : ∀ W ∈ Q, IsConnected W) (hd : Q.Pairwise Disjoint)
    (hcov : region I C = ⋃₀ Q) {W : Set S} (hW : W ∈ Q) : IsCutComponent I C W := by
  obtain ⟨y, hy⟩ := (hc W hW).nonempty
  have hsub : W ⊆ region I C := fun x hx => hcov.symm.subset ⟨W, hW, hx⟩
  refine ⟨y, hsub hy, Subset.antisymm ((hc W hW).isPreconnected.subset_connectedComponentIn hy hsub)
    ?_⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (ho W hW)
    (isOpen_sUnion fun V hV => ho V hV.1 : IsOpen (⋃₀ (Q \ {W})))
    (disjoint_left.2 fun x hx ⟨V, ⟨hV, hne⟩, hxV⟩ =>
      disjoint_left.1 (hd hW hV fun e => hne e.symm) hx hxV)
    (fun x hx => ?_) ⟨y, mem_connectedComponentIn (hsub hy), hy⟩
  obtain ⟨V, hV, hxV⟩ := hcov.subset (connectedComponentIn_subset _ _ hx)
  by_cases e : V = W
  exacts [Or.inl (e ▸ hxV), Or.inr ⟨V, ⟨hV, e⟩, hxV⟩]

variable [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {U W : Set S} {D : Set (Set S)}

/-- The curves outside a piece and disjoint curves inside it are disjoint curves. -/
theorem outer_union_curves (hU : M.IsAdapted U) (hD : D.Finite) (hDi : ∀ c ∈ D, IsInnerCurve U c)
    (hDd : D.Pairwise Disjoint) :
    (outer M U ∪ D).Finite ∧ (∀ c ∈ outer M U ∪ D, IsSimpleClosedCurve c) ∧
      (outer M U ∪ D).Pairwise Disjoint ∧ ∀ c ∈ outer M U ∪ D, Disjoint c (I.boundary S) := by
  refine ⟨(M.finite_curves.subset fun _ hc => hc.1).union hD, ?_, ?_, ?_⟩
  · rintro c (hc | hc)
    exacts [M.isSimpleClosedCurve c hc.1, (hDi c hc).isSimpleClosedCurve]
  · rintro c (hc | hc) d (hd | hd) hne
    · exact M.pairwise_disjoint hc.1 hd.1 hne
    · exact ((curve_subset_or_disjoint hU hc.1).resolve_left hc.2).mono_right (hDi d hd).1
    · exact (((curve_subset_or_disjoint hU hd.1).resolve_left hd.2).mono_right (hDi c hc).1).symm
    · exact hDd hc hd hne
  · rintro c (hc | hc)
    · exact M.disjoint_boundary c hc.1
    · exact disjoint_left.2 fun x hx => notMem_boundary_of_isAdapted hU ((hDi c hc).1 hx)

/-- The interior off finitely many curves is open. -/
theorem isOpen_region_of_finite [T2Space S] {C : Set (Set S)} (hC : C.Finite)
    (hCc : ∀ c ∈ C, IsSimpleClosedCurve c) : IsOpen (region I C) := by
  refine ((ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)).union
    ?_).isOpen_compl
  rw [sUnion_eq_biUnion]
  exact hC.isClosed_biUnion fun c hc => by
    obtain ⟨γ, hγ, rfl⟩ := hCc c hc
    exact (isCompact_range hγ.continuous).isClosed

/-- A piece cut by finitely many curves is open. -/
theorem isOpen_of_isCutComponent_of_finite [T2Space S] {C : Set (Set S)} (hC : C.Finite)
    (hCc : ∀ c ∈ C, IsSimpleClosedCurve c) (hW : IsCutComponent I C W) : IsOpen W := by
  obtain ⟨x, -, rfl⟩ := hW
  have := locallyConnectedSpace I S
  exact (isOpen_region_of_finite hC hCc).connectedComponentIn

/-- The closure of a piece in `U` contains one of the curves inside. -/
theorem exists_curve_subset_closure {g n : ℕ} (hS : IsOfType S g n 0) (hU : M.IsAdapted U)
    (hD : D.Finite) (hDi : ∀ c ∈ D, IsInnerCurve U c) (hDd : D.Pairwise Disjoint)
    (hne : D.Nonempty) (hW : W ∈ piecesIn I U (outer M U ∪ D)) :
    ∃ c ∈ D, c ⊆ closure W := by
  have := X.t2Space
  obtain ⟨hf, hc, hd, hb⟩ := outer_union_curves hU hD hDi hDd
  obtain ⟨K, _, _, _, ⟨T⟩⟩ := exists_cutModel X hS hf hc hd hb hW.1
  by_contra! h
  have hside : ∀ e z, T.toFun (T.rim e z) ∉ U := by
    intro e z hzU
    have hm : T.toFun (T.rim e z) ∈ range (T.toFun ∘ T.rim e) := mem_range_self z
    rcases T.side_mem e with (ho | hi) | ⟨y, -, hy⟩
    · exact disjoint_left.1 ((curve_subset_or_disjoint hU ho.1).resolve_left ho.2) hm hzU
    · exact h _ hi ((range_comp_subset_range _ _).trans T.range_eq.subset)
    · exact notMem_boundary_of_isAdapted hU hzU (connectedComponentIn_subset _ _ (hy ▸ hm))
  have hcl : closure W ∩ U ⊆ W := by
    rintro x ⟨hx, hxU⟩
    obtain ⟨a, rfl⟩ := T.range_eq.symm.subset hx
    by_cases ha : IsPlanarAt a
    · exact T.image_eq.subset (mem_image_of_mem _ ha)
    · obtain ⟨e, z, rfl⟩ := T.exists_rim a ha
      exact absurd hxU (hside e z)
  have hWo := isOpen_of_isCutComponent_of_finite hf hc hW.1
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hW.1).nonempty
  have hUW : U ⊆ W := by
    obtain ⟨D', -, hU'⟩ := id hU
    exact (isConnected_of_isCutComponent hU').isPreconnected.subset_of_closure_inter_subset hWo
      ⟨y, hW.2 hy, hy⟩ hcl
  obtain ⟨c, hc⟩ := hne
  obtain ⟨p, hp⟩ := (hDi c hc).isSimpleClosedCurve.isConnected.nonempty
  exact (mem_region.1 (subset_region hW.1 (hUW ((hDi c hc).1 hp)))).2 c (Or.inr hc) hp

/-- Disjoint curves inside a piece cut it into finitely many pieces. -/
theorem finite_piecesIn_of_curves {g n : ℕ} (hS : IsOfType S g n 0) (hU : M.IsAdapted U)
    (hD : D.Finite) (hDi : ∀ c ∈ D, IsInnerCurve U c) (hDd : D.Pairwise Disjoint)
    (hne : D.Nonempty) : (piecesIn I U (outer M U ∪ D)).Finite := by
  classical
  have := X.t2Space
  have hUo := isOpen_of_isAdapted hU
  have hUp : ∀ x : U, ∃ e : OpenPartialHomeomorph U ℂ, x ∈ e.source := fun x => by
    obtain ⟨e, he⟩ : IsPlanarAt x :=
      (isPlanarAt_iff_of_isOpenEmbedding hUo.isOpenEmbedding_subtypeVal).1
        (isPlanarAt_of_notMem_boundary X (notMem_boundary_of_isAdapted hU x.2))
    refine ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph,
      ?_⟩
    simpa using he
  obtain ⟨hf, hc, hd, hb⟩ := outer_union_curves hU hD hDi hDd
  -- near a point of a curve there are two sides
  have key : ∀ c ∈ D, ∃ F : Set (Set S), F.Finite ∧
      ∀ V ∈ piecesIn I U (outer M U ∪ D), c ⊆ closure V → V ∈ F := by
    intro c hcD
    obtain ⟨p, hp⟩ := (hDi c hcD).isSimpleClosedCurve.isConnected.nonempty
    obtain ⟨e, hpe, he0, heK⟩ := IsSimpleClosedCurve.planarAt hUp (hDi c hcD).2.1
      (show (⟨p, (hDi c hcD).1 hp⟩ : U) ∈ Subtype.val ⁻¹' c from hp)
    have hoth : IsClosed (⋃ d ∈ D \ {c}, Subtype.val ⁻¹' d : Set U) :=
      (hD.sdiff).isClosed_biUnion fun d hd' =>
        ((hDi d hd'.1).isSimpleClosedCurve.isCompact.isClosed).preimage continuous_subtype_val
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1
      (e.isOpen_inter_preimage_symm hoth.isOpen_compl) 0 (by
        rw [← he0]
        refine ⟨e.map_source hpe, ?_⟩
        rw [mem_preimage, e.left_inv hpe, mem_compl_iff, mem_iUnion₂]
        rintro ⟨d, hd', hpd⟩
        exact disjoint_left.1 (hDd hcD hd'.1 fun h => hd'.2 h.symm) hp hpd)
    let half : Bool → Set S := fun s =>
      (fun z => (e.symm z : S)) '' (ball 0 r ∩ {z | 0 < (if s then z.im else -z.im)})
    have hhalf : ∀ s, IsPreconnected (half s) ∧ half s ⊆ region I (outer M U ∪ D) := by
      intro s
      refine ⟨IsPreconnected.image ?_ _ ((continuous_subtype_val.comp_continuousOn
        e.continuousOn_symm).mono fun z hz => (hrs hz.1).1), ?_⟩
      · refine ((convex_ball (0 : ℂ) r).inter ?_).isPreconnected
        cases s
        · simpa using convex_halfSpace_im_lt (0 : ℝ)
        · exact convex_halfSpace_im_gt (0 : ℝ)
      · rintro _ ⟨z, ⟨hz, hzs⟩, rfl⟩
        obtain ⟨hzt, hzo⟩ := hrs hz
        refine mem_region.2 ⟨notMem_boundary_of_isAdapted hU (e.symm z).2, ?_⟩
        rintro d (hd' | hd') hzd
        · exact disjoint_left.1 ((curve_subset_or_disjoint hU hd'.1).resolve_left hd'.2) hzd
            (e.symm z).2
        · by_cases hdc : d = c
          · subst hdc
            have h0 : e (e.symm z) ∈ {w : ℂ | w.im = 0} ∩ e.target :=
              heK.subset (mem_image_of_mem e ⟨hzd, e.map_target hzt⟩)
            rw [e.right_inv hzt] at h0
            have := h0.1
            cases s <;> simp_all
          · exact hzo (mem_biUnion (⟨hd', hdc⟩ : d ∈ D \ {c}) hzd)
    refine ⟨(fun s => connectedComponentIn (region I (outer M U ∪ D))
      (e.symm (if s then ((r / 2 : ℝ) : ℂ) * Complex.I else -(((r / 2 : ℝ) : ℂ) * Complex.I)) : S))
      '' (univ : Set Bool), finite_univ.image _, fun V hV hcV => ?_⟩
    have hO : IsOpen (Subtype.val '' (e.source ∩ e ⁻¹' ball 0 r) : Set S) :=
      hUo.isOpenMap_subtype_val _ (e.isOpen_inter_preimage isOpen_ball)
    obtain ⟨_, ⟨x, ⟨hxs, hxr⟩, rfl⟩, hxV⟩ := mem_closure_iff_nhds.1 (hcV hp) _
      (hO.mem_nhds ⟨⟨p, (hDi c hcD).1 hp⟩, ⟨hpe, by simp [he0, hr]⟩, rfl⟩)
    have hx0 : (e x).im ≠ 0 := fun h0 => by
      obtain ⟨x', hx', hxx'⟩ : e x ∈ e '' (Subtype.val ⁻¹' c ∩ e.source) :=
        heK.symm.subset ⟨h0, e.map_source hxs⟩
      obtain rfl := e.injOn hx'.2 hxs hxx'
      exact (mem_region.1 (subset_region hV.1 hxV)).2 c (Or.inr hcD) hx'.1
    obtain ⟨s, hs⟩ : ∃ s : Bool, 0 < (if s then (e x).im else -(e x).im) := by
      rcases hx0.lt_or_gt with h | h
      exacts [⟨false, by simpa using h⟩, ⟨true, h⟩]
    refine ⟨s, mem_univ _, ?_⟩
    show connectedComponentIn _ _ = V
    rw [eq_connectedComponentIn_of_mem hV.1 hxV]
    refine (connectedComponentIn_eq ?_)
    refine (hhalf s).1.subset_connectedComponentIn ⟨_, ?_, rfl⟩ (hhalf s).2 ?_
    · refine ⟨?_, ?_⟩
      · cases s <;> simp [abs_of_pos hr, hr]
      · cases s <;> simp [hr]
    · exact ⟨e x, ⟨hxr, hs⟩, by simp [e.left_inv hxs]⟩
  choose! F hF hFV using key
  refine (hD.biUnion hF).subset fun V hV => ?_
  obtain ⟨c, hc', hcV⟩ := exists_curve_subset_closure hS hU hD hDi hDd hne hV
  exact mem_biUnion hc' (hFV c hc' V hV hcV)

end BordismPresentation.Markings
