/-
The quadruple models of handleslides from the counts of discs and triangles.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.ModelParts
import Canon.Lemmas.FloerAnalysis.HS.Proofs.NiceInputs
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideSmallCount
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopCount
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopCycle
import Canon.Lemmas.FloerAnalysis.HS.SlideBaseClasses
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists
import Canon.Lemmas.FloerAnalysis.HS.SlideQuadruples
import Canon.Lemmas.FloerAnalysis.HS.SlideTranslatePairs

/-!
# The quadruple models of handleslides

For small amplitudes the first family, the cores, the slid family and the translates of a base
have the properties of a model.  The cores and the slid family, and the slid family and the
translates, have vanishing differential by invariance under isotopy from the nice model, the
cores and the translates as a band pair.  For paths near the complex structure the products of
the triangles at the tops and of those from every generator to its translate persist, so both
counts are odd, as soon as the linearised equations of triangles are Fredholm with the index of
the class.

## Main results

* `FloerAnalysis.HS.SlideBase.holdsForGenericPath_tops`: the three cycles.
* `FloerAnalysis.HS.SlideBase.eventually_quadrupleModel`: the models over a base.
* `FloerAnalysis.HS.exists_slideQuadrupleModel`: the models of a slide, with their top corners.
* `FloerAnalysis.HS.hasQuadrupleModels_of_isotopy`: the models of all slides.
-/

noncomputable section

open Set Filter Topology HeegaardFloer Manifold3
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real ENNReal

namespace FloerAnalysis.HS

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)
  {a : Fin D.d → Circle → D.Surface} {η : ℝ}
  {hc : ∀ i, IsDiagramFamily D (B.families a η i)}
  {hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j)}
  {h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
    range (B.families a η i m) ∩ range (B.families a η j m') ∩
      range (B.families a η l m'') = ∅}

/-- **The three pairs of translates have zero differential**, given invariance under isotopy. -/
theorem holdsForGenericPath_tops
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hw : range D.w ⊆ K) (hη : η ∈ Ioc 0 (1 / 32))
    (hadm : (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible)
    (Δ : MultiAnalyticData (familiesQuadruple D (B.families a η) hc hx h3)) :
    ((Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      ((familiesQuadruple D (B.families a η) hc hx h3).pair 1 2 (by decide)).hatDifferential J =
        0) ∧
    ((Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
      ((familiesQuadruple D (B.families a η) hc hx h3).pair 2 3 (by decide)).hatDifferential J =
        0) ∧
    (Δ.pairData 1 3 (by decide)).HoldsForGenericPath fun J =>
      ((familiesQuadruple D (B.families a η) hc hx h3).pair 1 3 (by decide)).hatDifferential J =
        0 := by
  have hη4 : |η| ≤ 1 / 4 := by rw [abs_of_pos hη.1]; linarith [hη.2]
  have h12 : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      ((familiesQuadruple D (B.families a η) hc hx h3).pair 1 2 (by decide)).hatDifferential J =
        0 :=
    B.holdsForGenericPath_hatDifferential_eq_zero hiso
      (fun N A hN => by
        obtain ⟨U, hU, hUd, hUP⟩ := counts_in_nice_diagrams_polygonDomain N A hN
        exact ⟨U, hU, hUd, fun J hJ x y φ hwf hμ =>
          ⟨fun f hf hp => ((hUP J hJ x y φ hwf hμ).1 f hf hp).2, (hUP J hJ x y φ hwf hμ).2⟩⟩)
      rfl rfl hw hadm _
  refine ⟨h12, B.holdsForGenericPath_eq_zero_slid_translate hiso hw ⟨hη.1.le, hη.2⟩
    (hadm.pair (by decide)) (hadm.pair (by decide)) _ _ h12, ?_⟩
  obtain ⟨G, hG, -⟩ :=
    B.exists_isBandPair_core_translate (hc := hc) (hx := hx) (h3 := h3) hw hη.1.ne' hη4
  obtain ⟨R, -⟩ := hG.exists_pairRealisation
  refine B.holdsForGenericPath_eq_zero_core_translate hw hη.1.ne' hη4
    (fun x y φ f hf hwf hμ hpos => isEmptyPolygon_of_class R.isNiceDiagram x y φ f hf hwf hμ hpos)
    ?_
  obtain ⟨U, hU, hUd, hUP⟩ := counts_in_nice_diagrams_polygonDomain _
    (Δ.pairData 1 3 (by decide)) R.isNiceDiagram
  exact ⟨U, hU, hUd, fun J hJ x y φ hwf hμ =>
    ⟨fun f hf hp => ((hUP J hJ x y φ hwf hμ).1 f hf hp).2, (hUP J hJ x y φ hwf hμ).2⟩⟩

omit hc hx h3 in
/-- **The models over a base.**  For all small amplitudes the quadruple is admissible and for all
data it is a model, whose first top has periodic classes of all jumps and lies at the top
corners. -/
theorem eventually_quadrupleModel {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
      HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p ∧
        HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p)
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hw : range D.w ⊆ K) (ha : IsDiagramFamily D a) (hab : CurveFamily.Crosses a B.coreCurve)
    (hzeros : ∀ k θ, Real.cos θ = 0 → B.band k (θ, 0) ∉ circleSet a)
    (hadm₀ : IsAdmissibleDiagram univ a B.coreCurve (range D.w))
    {Q : Set D.Surface} (hQs : Disjoint Q B.skeleton)
    (hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1 / 16) ∧
      ∃ (hc : ∀ i, IsDiagramFamily D (B.families a η i))
        (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
        (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
          range (B.families a η i m) ∩ range (B.families a η j m') ∩
            range (B.families a η l m'') = ∅),
        HasTips (familiesQuadruple D (B.families a η) hc hx h3) Q ∧
        Disjoint Q (⋃ i, ⋃ c, range (B.families a η i c)) ∧
        (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible)
    {z : Finset D.Surface} (hzK : (z : Set D.Surface) ⊆ K) (hza : ∀ q ∈ z, q ∉ circleSet a) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1 / 16) ∧
      ∃ (hc : ∀ i, IsDiagramFamily D (B.families a η i))
        (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
        (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
          range (B.families a η i m) ∩ range (B.families a η j m') ∩
            range (B.families a η l m'') = ∅),
        (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible ∧
        ∀ Δ : MultiAnalyticData (familiesQuadruple D (B.families a η) hc hx h3),
          ∃ O θ θ' θ'', QuadrupleModel Δ z O θ θ' θ'' ∧
            HasPrescribedJumps (familiesQuadruple D (B.families a η) hc hx h3) θ ∧
            ∃ top, B.IsTopCorners top ∧ θ.1 = SymmetricProductSpace.mk top := by
  filter_upwards [hev, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 32 by norm_num),
    B.eventually_hasPrescribedJumps hw a,
    B.eventually_smallCounts hw ha hab hzeros hadm₀ z.finite_toSet hzK hza
      fun N Δ τ R F Φ Ψ φ x y v P =>
        Δ.eventually_odd_translateTriangle hp hp'
          (hfred N Δ 0 1 3 (by decide) (by decide) (by decide)).1
          (hfred N Δ 0 1 3 (by decide) (by decide) (by decide)).2 τ R F Φ Ψ φ x y v P]
    with η ⟨hη, hc, hx, h3, htips, hQ, hadm⟩ hη' hjumps hsmall
  refine ⟨hη, hc, hx, h3, hadm, fun Δ => ?_⟩
  have hη4 : |η| ≤ 1 / 4 := by rw [abs_of_pos hη.1]; linarith [hη.2]
  obtain ⟨θ, θ', θ'', top, hcorners, hθ, hθ'', ψ₀, hw₀, hμ₀, h₀, htop⟩ :=
    B.exists_topCount hw hη hadm htips hQ hQs
  obtain ⟨O₁, hO₁, htop⟩ :=
    htop Δ p hp hp' (hfred _ Δ 1 2 3 (by decide) (by decide) (by decide)).1
      (hfred _ Δ 1 2 3 (by decide) (by decide) (by decide)).2
  obtain ⟨e, htr, O₂, hO₂, hsc⟩ := hsmall.2 hc hx h3 Δ θ'' hθ'' hadm
  obtain ⟨h12, h23, h13⟩ := B.holdsForGenericPath_tops hiso hw hη' hadm Δ
  have hcycle : ∀ {i j : Fin 4} {h : i ≠ j}
      (x : (familiesQuadruple D (B.families a η) hc hx h3).Generator i j),
      ((Δ.pairData i j h).HoldsForGenericPath fun J =>
        ((familiesQuadruple D (B.families a η) hc hx h3).pair i j h).hatDifferential J = 0) →
      (Δ.pairData i j h).HoldsForGenericPath fun J =>
        ((familiesQuadruple D (B.families a η) hc hx h3).pair i j h).hatDifferential J
          (Finsupp.single x 1) = 0 := fun x h => by
    obtain ⟨U, hU, hUd, hUP⟩ := h
    exact ⟨U, hU, hUd, fun J hJ => LinearMap.congr_fun (hUP J hJ) _⟩
  refine ⟨O₁ ∩ O₂, θ, θ', θ'', ?_, hjumps hc hx h3 θ, top, hcorners, hθ⟩
  refine quadrupleModel_of_parts (Δ := Δ) (E := (z : Set D.Surface)) (e := e) (inter_mem hO₁ hO₂)
    (fun q hq h => ?_) (fun hv φ hφ => ?_) (hcycle θ h12) (hcycle θ' h23) (hcycle θ'' h13)
    (hjumps hc hx h3 θ) hw₀ hμ₀ (fun q hq => h₀ q (hzK hq))
    (fun v φ => B.eq_top_core_translate hw hη.1.ne' hη4 hθ'' v φ)
    (fun J₁ m₁ J₂ m₂ J₃ m₃ => htop J₁ m₁.1 J₂ m₂.1 J₃ m₃.1) subset_rfl htr
    fun J₁ m₁ J₂ m₂ J₃ m₃ => hsc J₁ m₁.2 J₂ m₂.2 J₃ m₃.2
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨c, hc'⟩ := mem_iUnion.1 hi
    rcases eq_or_ne i 0 with rfl | hi0
    · exact hza q hq (mem_iUnion.2 ⟨c, hc'⟩)
    · refine disjoint_left.1 B.disjoint_skeleton_avoid ?_ (hzK hq)
      fin_cases i
      · exact absurd rfl hi0
      · exact B.range_bandCurve_subset_skeleton (by simp) c hc'
      · exact B.range_slidFamily_subset_skeleton c hc'
      · exact B.range_bandCurve_subset_skeleton
          (by simp only [abs_zero, zero_add, abs_of_pos hη.1]; linarith [hη.2]) c hc'
  · exact B.sum_eq_zero hη hw hc hx h3 (fun x hx' => ⟨hzK hx', hza x hx'⟩) hv hφ

end SlideBase

/-- **The models of a slide**, with the base whose corners are their first tops. -/
theorem exists_slideQuadrupleModel {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
      HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p ∧
        HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p)
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    {D D' : PointedDiagram} {z : Finset D.Surface} {z' : Finset D'.Surface}
    (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hw : e '' range D.w = range D'.w) (hez : e '' (z : Set D.Surface) = (z' : Set D'.Surface))
    (hl : range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i)
      D'.upper) :
    ∃ (B : SlideBase D' (range D'.w ∪ (z' : Set D'.Surface))) (η : ℝ)
      (a : Fin D'.d → Circle → D'.Surface) (hc : ∀ i, IsDiagramFamily D' (B.families a η i))
      (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
      (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
        range (B.families a η i m) ∩ range (B.families a η j m') ∩
          range (B.families a η l m'') = ∅),
      η ∈ Ioc 0 (1 / 16) ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.lower i) a ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i)
        B.coreCurve ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) D'.upper B.slidFamily ∧
      (familiesQuadruple D' (B.families a η) hc hx h3).IsAdmissible ∧
      ∀ Δ : MultiAnalyticData (familiesQuadruple D' (B.families a η) hc hx h3),
        ∃ O θ θ' θ'', QuadrupleModel Δ z' O θ θ' θ'' ∧
          HasPrescribedJumps (familiesQuadruple D' (B.families a η) hc hx h3) θ ∧
          ∃ top, B.IsTopCorners top ∧ θ.1 = SymmetricProductSpace.mk top := by
  have hK : (range D'.w ∪ (z' : Set D'.Surface)).Finite :=
    (finite_range D'.w).union z'.finite_toSet
  obtain ⟨B, hB, hcore, hslid⟩ := exists_slideBase_of_slide e hz hw hez hu
  obtain ⟨a, Q, ha, hiso', hab, -, -, hzeros, -, hKa, hadm₀, -, hQs, hev⟩ :=
    B.exists_firstFamily hK subset_union_left hcore hslid (disjoint_avoid_lower e hz hez hl)
      (X := ∅) finite_empty
  obtain ⟨η, hη, hc, hx, h3, hadm, hmodel⟩ :=
    (B.eventually_quadrupleModel hp hp' hfred hiso subset_union_left ha hab hzeros hadm₀ hQs hev
      (z := z') subset_union_right fun q hq => disjoint_left.1 hKa (Or.inr hq)).exists
  exact ⟨B, η, a, hc, hx, h3, hη, isSmoothCircleIsotopy_lower_of_slide e hl hiso', hB,
    B.isSmoothCircleIsotopy_slidFamily, hadm, hmodel⟩

/-- **The models of all slides.** -/
theorem hasQuadrupleModels_of_isotopy {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
      HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p ∧
        HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p)
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z') :
    HasQuadrupleModels := by
  intro D D' z z' e hz _ _ hw hez hl hu
  obtain ⟨B, η, a, hc, hx, h3, -, h₀, h₁, h₂, hadm, hmodel⟩ :=
    exists_slideQuadrupleModel hp hp' hfred hiso e hz hw hez hl hu
  exact ⟨B.families a η, hc, hx, h3, h₀, h₁, h₂, hadm, fun Δ =>
    let ⟨O, θ, θ', θ'', M, _⟩ := hmodel Δ
    ⟨O, θ, θ', θ'', M⟩⟩

end FloerAnalysis.HS

end
