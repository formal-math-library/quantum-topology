/-
Isotopic diagrams without crossings are homotopic multicurves.
-/
import Canon.Lemmas.Export.Skein.MulticurveHomotopy
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyCrossingless
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Reparam

/-!
# The homotopy class of a diagram without crossings

The curves of a diagram without crossings of the other part of the library are curves of the surface with its
marked points, and an isotopy of diagrams gives a homotopy of the multicurves of their curves.

## Main results

* `Export.exists_markedCurve_of_diagram`: a curve of a diagram as a curve with marked ends.
* `Export.exists_equiv_homotopic`: isotopic diagrams have homotopic curves, matched.
* `Export.homotopicMulticurves_of_isIsotopic`: isotopic diagrams give homotopic multicurves.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export

open Canon Canon.MarkedSurface _root_.Skein.HomotopicMulticurves

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {S : Canon.MarkedSurface}

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The parameters of a curve of a diagram in the two parts of the library. -/
lemma markedCurve_domain_not (a : Bool) : MarkedCurve.domain (!a) = paramDomain a := by
  cases a <;> rfl

/-- A curve of a diagram is the parametrisation of a curve of the surface with marked points. -/
theorem exists_markedCurve_of_diagram (D : CurveDiagram S) (i : Fin D.numCurves) :
    ∃ c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier),
      c.loop = !D.isArc i ∧ EqOn c.toFun (D.curve i) (paramDomain (D.isArc i)) := by
  obtain ⟨c, hl, hc⟩ := exists_markedCurve (M := (S.marked : Set S.carrier)) (loop := !D.isArc i)
    (g := D.curve i) (fun h => D.isTransverse.periodic (by simpa using h))
    (markedCurve_domain_not (D.isArc i) ▸ D.isTransverse.contMDiffOn i)
    (fun t ht h0 => D.isTransverse.2.2.1 i t (markedCurve_domain_not (D.isArc i) ▸ ht) (by
      rw [curveVelocityWithin, ← markedCurve_domain_not, h0]
      rfl))
    (fun h => ⟨D.isTransverse.end_mem_marked (by simpa using h) false,
      D.isTransverse.end_mem_marked (by simpa using h) true⟩)
    (fun t ht => D.isTransverse.notMem_marked (i := i) (by
      cases hi : D.isArc i
      · trivial
      · exact ht.resolve_left (by simp [hi])))
  exact ⟨c, hl, markedCurve_domain_not (D.isArc i) ▸ hc⟩

/-- Isotopic diagrams have the same kinds of curves up to numbering, and homotopic curves. -/
theorem exists_equiv_homotopic {D D' : CurveDiagram S} (h : D.IsIsotopic D') :
    (D.IsCrossingless ↔ D'.IsCrossingless) ∧ (D.IsCrossingless →
      ∃ e : Fin D.numCurves ≃ Fin D'.numCurves, ∀ i, D'.isArc (e i) = D.isArc i ∧
        ∀ c c' : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier),
          c.loop = (!D.isArc i) → EqOn c.toFun (D.curve i) (paramDomain (D.isArc i)) →
          c'.loop = (!D'.isArc (e i)) →
          EqOn c'.toFun (D'.curve (e i)) (paramDomain (D'.isArc (e i))) → c.Homotopic c') := by
  induction h with
  | rel X Y hXY =>
    obtain ⟨Φ, hΦ, himg⟩ := hXY
    let Z : CurveDiagram S := ⟨X.numCurves, X.isArc, fun i => Φ i 1, hΦ.2.1 1⟩
    have hXZ : X.IsCrossingless ↔ Z.IsCrossingless := (hΦ.isCrossingless_iff 1).symm
    refine ⟨hXZ.trans (CurveDiagram.isCrossingless_iff_of_image_eq (D := Z) himg), fun hX => ?_⟩
    obtain ⟨e, u, hu⟩ := (hXZ.1 hX).exists_reparam (D' := Y) himg
    refine ⟨e, fun i => ?_⟩
    obtain ⟨hea, hus, humaps, -, hval, hne, hper⟩ := hu i
    refine ⟨hea, fun c c' hcl hc hc'l hc' => ?_⟩
    obtain ⟨z, hzl, hz⟩ := exists_markedCurve_of_diagram Z i
    have hdom : MarkedCurve.domain c.loop = paramDomain (X.isArc i) :=
      hcl ▸ markedCurve_domain_not _
    refine markedCurve_homotopic_trans (y := z) ?_ ?_
    · refine homotopic_of_family (hzl.trans hcl.symm) (fun s t => Φ i s t) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hdom]
        have := (hΦ.1 i).mono (prod_mono (subset_univ (Icc (0 : ℝ) 1)) Subset.rfl)
        rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
      · exact fun s _ hl => (hΦ.2.1 s).periodic (by simpa [hcl] using hl)
      · rw [hdom]
        exact fun s _ t ht h0 => (hΦ.2.1 s).2.2.1 i t ht (by
          rw [curveVelocityWithin, h0]
          rfl)
      · intro s _ t ht
        refine (hΦ.2.1 s).notMem_marked (i := i) ?_
        cases hi : X.isArc i
        · trivial
        · exact ht.resolve_left (by simp [hcl, hi])
      · intro hl s _
        have hi : X.isArc i = true := by simpa [hcl] using hl
        have h0 := hc (show endParam false ∈ paramDomain (X.isArc i) by
          rw [hi]; exact endParam_mem_paramDomain false)
        have h1 := hc (show endParam true ∈ paramDomain (X.isArc i) by
          rw [hi]; exact endParam_mem_paramDomain true)
        exact ⟨(hΦ.apply_endParam hi false s).trans h0.symm,
          (hΦ.apply_endParam hi true s).trans h1.symm⟩
      · rw [hdom]
        exact fun t ht => (hΦ.2.2 i ht).trans (hc ht).symm
      · rw [hdom]
        exact fun t ht => (hz ht).symm
    · have hzdom : MarkedCurve.domain z.loop = paramDomain (X.isArc i) :=
        hzl ▸ markedCurve_domain_not _
      refine homotopic_of_reparam (hc'l.trans (hzl ▸ congrArg _ hea)) (u := u i) ?_ ?_ ?_ ?_ ?_
      · rw [hzdom]; exact hus
      · rw [hzdom]; exact humaps
      · rw [hzdom]; exact hne
      · rw [hzdom]
        intro t ht
        rw [hc' (hea.symm ▸ humaps ht), hval t ht, hz ht]
      · exact fun hl => hper (by simpa [hzl] using hl)
  | refl X =>
    refine ⟨Iff.rfl, fun _ => ⟨Equiv.refl _, fun i => ⟨rfl, fun c c' hcl hc hc'l hc' => ?_⟩⟩⟩
    obtain rfl : c = c' := markedCurve_ext (hcl.trans hc'l.symm)
      (by rw [hcl, markedCurve_domain_not]; exact fun t ht => (hc ht).trans (hc' ht).symm)
    exact ⟨fun _ => c, ⟨fun _ => rfl, c.2.2.2.1.comp
      (contDiff_snd.contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ)).contMDiffOn
      fun _ hp => hp.2, fun _ _ => ⟨rfl, rfl⟩⟩, rfl, Or.inl rfl⟩
  | symm X Y _ ih =>
    refine ⟨ih.1.symm, fun hY => ?_⟩
    obtain ⟨e, he⟩ := ih.2 (ih.1.2 hY)
    refine ⟨e.symm, fun j => ?_⟩
    obtain ⟨hea, hv⟩ := he (e.symm j)
    rw [e.apply_symm_apply] at hea hv
    exact ⟨hea.symm, fun c c' hcl hc hc'l hc' =>
      markedCurve_homotopic_symm (hv c' c hc'l hc' hcl hc)⟩
  | trans X Y Z _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun hX => ?_⟩
    obtain ⟨e, he⟩ := ih₁.2 hX
    obtain ⟨e', he'⟩ := ih₂.2 (ih₁.1.1 hX)
    refine ⟨e.trans e', fun i => ⟨(he' (e i)).1.trans (he i).1,
      fun c c' hcl hc hc'l hc' => ?_⟩⟩
    obtain ⟨b, hbl, hb⟩ := exists_markedCurve_of_diagram Y (e i)
    exact markedCurve_homotopic_trans ((he i).2 c b hcl hc hbl hb)
      ((he' (e i)).2 b c' hbl hb hc'l hc')

/-- **Isotopic diagrams without crossings give homotopic multicurves.** -/
theorem homotopicMulticurves_of_isIsotopic {D D' : CurveDiagram S} (h : D.IsIsotopic D')
    (hD : D.IsCrossingless)
    (c : Fin D.numCurves → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))
    (hcl : ∀ i, (c i).loop = !D.isArc i)
    (hc : ∀ i, EqOn (c i).toFun (D.curve i) (paramDomain (D.isArc i)))
    (c' : Fin D'.numCurves → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))
    (hc'l : ∀ i, (c' i).loop = !D'.isArc i)
    (hc' : ∀ i, EqOn (c' i).toFun (D'.curve i) (paramDomain (D'.isArc i))) :
    _root_.Skein.HomotopicMulticurves (Finset.univ.val.map c) (Finset.univ.val.map c') := by
  obtain ⟨e, he⟩ := (exists_equiv_homotopic h).2 hD
  exact homotopicMulticurves_of_equiv c c' e fun i =>
    (he i).2 (c i) (c' (e i)) (hcl i) (hc i) (hc'l (e i)) (hc' (e i))

end Export

end
