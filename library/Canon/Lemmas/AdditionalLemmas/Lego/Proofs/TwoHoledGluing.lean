/-
The charts of two pairs of pants in which a curve that runs through both is straight.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CrossingHalves
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CurveLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.StraightArcs
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledCharts

/-!
# Three curves on a torus with two holes

Let two disjoint curves on a torus with two holes be crossed once each by a third one.  They are the
curves of a standard marking, whose two pairs of pants are exchanged by the mirror, and the third
curve consists of the two straight arcs between the holes.

## Main results

* `AdditionalLemmas.Lego.isStandardChart_chartSeamMarking_of_disjoint`: the charts of the other pairs of
  pants when the seams in one of them are changed.
* `AdditionalLemmas.Lego.exists_gluing_of_crossOnce`: the marking with its charts.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {c c' w : Set S}

/-- New seams in one pair of pants leave the standard charts of the others standard. -/
theorem isStandardChart_chartSeamMarking_of_disjoint {φ χ : ℂ → S}
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ)
    (hχ : M.IsStandardChart χ)
    (hd : Disjoint (φ '' openHoledDisc 2 pantsHoles) (χ '' openHoledDisc 2 pantsHoles)) :
    (chartSeamMarking M hφ).IsStandardChart χ := by
  refine ⟨hχ.1, hχ.2 ▸ ?_⟩
  have hne : (φ '' openHoledDisc 2 pantsHoles).Nonempty :=
    (isConnected_of_isCutComponent hφ.2.2.1).nonempty
  have key : ∀ L : Marking X, L.curves = M.curves → ∀ A ∈ L.seams,
      (A ∩ χ '' openHoledDisc 2 pantsHoles).Nonempty →
        A ∉ seamsIn L.seams (φ '' openHoledDisc 2 pantsHoles) := fun L hL A hA hA' hA'' => by
    obtain ⟨x, hx⟩ := hne
    have hL' : ∀ {U}, IsPants M U → IsPants L U := fun h => (hL.symm ▸ h : IsCutComponent I _ _)
    exact disjoint_left.1 hd hx ((existsUnique_pants_of_seam L hA).unique
      ⟨hL' hφ.2.2.1, hA''.2⟩ ⟨hL' hχ.1.2.2.1, hA'⟩ ▸ hx)
  have hs := Set.ext_iff.1 (seams_sdiff_chartSeamMarking hφ)
  exact Set.ext fun A => ⟨fun h => ⟨((hs A).1 ⟨h.1, key (chartSeamMarking M hφ) rfl A h.1 h.2⟩).1, h.2⟩,
    fun h => ⟨((hs A).2 ⟨h.1, key _ rfl A h.1 h.2⟩).1, h.2⟩⟩

variable [FiniteDimensional ℝ E]

/-- **Two curves and a third one which crosses both once**, on a torus with two holes: the first two
are the curves of a standard marking, with charts exchanged by the mirror, in which the third one is
straight. -/
theorem exists_gluing_of_crossOnce (hS : IsOfType S 1 2 0) (hc : IsInnerCurve (I.interior S) c)
    (hc' : IsInnerCurve (I.interior S) c') (hcc' : Compat (I.interior S) c c')
    (hw : IsSimpleClosedCurve w) (hwI : w ⊆ I.interior S) (h : CrossOnce c w)
    (h' : CrossOnce c' w) : ∃ (N : StandardMarking X) (f : Bool → ℂ → S),
      (∀ i, N.1.IsStandardChart (f i)) ∧
        IsGluing X N.1.curves (N.1.points ∪ X.markedPoints) (!·) f ∧ N.1.curves = {c, c'} ∧
          f true '' holeCircle 1 = c ∧ f true '' holeCircle (-1) = c' ∧
            f true '' longitude ∪ f false '' longitude = w := by
  obtain ⟨φ, -, hp, -⟩ := id h
  obtain ⟨φ', -, hp', -⟩ := id h'
  have hpc := hp.ge rfl
  have hpc' := hp'.ge rfl
  obtain ⟨M, hM, hpM, hpM'⟩ := exists_curves_eq_pair X hS (by norm_num)
    (q := (c, φ (0, 0))) (r := (c', φ' (0, 0))) ⟨hc, hpc.1⟩ ⟨hc', hpc'.1⟩ hcc'
  have hcM : c ∈ M.1.curves := hM ▸ Or.inl rfl
  have hcM' : c' ∈ M.1.curves := hM ▸ Or.inr rfl
  obtain ⟨P, Q, A, B, hP, hQ, hPQ, hA, hB, hAB, hAP, hBQ⟩ :=
    exists_arcs_of_crossOnce hM hcc'.1 hw hwI h h' hp hp'
  obtain ⟨φ, hφ, hφP, hφr, hφl, hφA⟩ := exists_chart_longitude hP hQ hPQ hcM hcM' hcc'.1 hA hAP hpM
    hpc.1 hpM' hpc'.1 (closure_mono hBQ hB.left_mem_closure_diff)
    (closure_mono hBQ hB.right_mem_closure_diff)
  obtain ⟨χ, hχ, hχQ, hχr, hχl, hχB⟩ := exists_chart_longitude hQ hP hPQ.symm hcM' hcM hcc'.1.symm hB
    hBQ hpM' hpc'.1 hpM hpc.1 (closure_mono hAP hA.left_mem_closure_diff)
    (closure_mono hAP hA.right_mem_closure_diff)
  have hd : Disjoint (φ '' openHoledDisc 2 pantsHoles) (χ '' openHoledDisc 2 pantsHoles) := by
    rw [hφP, hχQ]
    exact (eq_or_disjoint hQ hP).resolve_left hPQ
  let N₁ := chartSeamMarking M.1 hφ
  let N := chartSeamMarking N₁ (φ := χ) hχ
  have hN : N.IsStandard :=
    isStandard_chartSeamMarking _ (isStandard_chartSeamMarking hφ M.2)
  have hφN : N.IsStandardChart φ :=
    isStandardChart_chartSeamMarking_of_disjoint _ (isStandardChart_chartSeamMarking hφ) hd.symm
  have hχN : N.IsStandardChart χ := isStandardChart_chartSeamMarking _
  obtain ⟨f, hf, hg, hC, hs⟩ := exists_gluing_of_twoHoled hS hφN hχN hd
    (hM.trans (by rw [hφr, hφl])) (hχl.trans hφr.symm) (hχr.trans hφl.symm)
  refine ⟨⟨N, hN⟩, f, hf, hg, hM, (hC _ right_mem_circles).1.trans hφr,
    (hC _ left_mem_circles).1.trans hφl, ?_⟩
  have hlong := hs longitude (Or.inl rfl)
  rw [hlong.1.image_eq, hlong.2.image_eq, hφA, hχB, hAB]

end AdditionalLemmas.Lego
