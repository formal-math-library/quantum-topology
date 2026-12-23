/-
A longitude in the place of a meridian: the circles that cut the upper body of a triple.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.HandlebodyCut
import Canon.Lemmas.FloerAnalysis.CLS.CrossingFamilies
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates.Basic
import Canon.Lemmas.Surface.DualCurveComplement

/-!
# The upper body of a triple, cut along translates and a meridian

In the triple of a two-handle all circles of the third family but one, the longitude, are translates
of upper circles, so bound discs in the upper body.  With the meridian, which meets the longitude
once, they do not separate the surface, so they cut the upper body into a ball.

## Main results

* `FloerAnalysis.TwoHandleLink.crossOnce_of_isCrossingChart`: one crossing with a chart.
* `FloerAnalysis.TwoHandleLink.exists_isBallCut_upperBody`: **the cut ball.**
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Topology HeegaardFloer Manifold3 BorderedFloer.Gluing

noncomputable section

namespace FloerAnalysis.TwoHandleLink

/-- Two sets that meet in one point, with a crossing chart there, cross once. -/
theorem crossOnce_of_isCrossingChart {S : Type*} [TopologicalSpace S] {A B : Set S} {p : S}
    {c : OpenPartialHomeomorph (univ : Set S) ℂ} (hc : IsCrossingChart univ A B p c)
    (hAB : A ∩ B = {p}) : Surface.CrossOnce A B := by
  obtain ⟨ht, h0, h⟩ := hc
  let u : ℝ × ℝ → ℂ := fun q => Homeomorph.unitBall (Complex.equivRealProdCLM.symm q)
  have hu : ∀ q, u q ∈ ball (0 : ℂ) 1 := fun q => (Homeomorph.unitBall _).2
  have hu' : ∀ q, ∃ r : ℝ, 0 < r ∧ u q = r • Complex.equivRealProdCLM.symm q := fun q =>
    ⟨_, by positivity, rfl⟩
  have huo : IsOpenEmbedding u := isOpen_ball.isOpenEmbedding_subtypeVal.comp
    (Homeomorph.unitBall.isOpenEmbedding.comp
      Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding)
  have hui : ∀ q, (u q).im = 0 ↔ q.2 = 0 := fun q => by
    obtain ⟨r, hr, he⟩ := hu' q
    simp [he, hr.ne']
  have hur : ∀ q, (u q).re = 0 ↔ q.1 = 0 := fun q => by
    obtain ⟨r, hr, he⟩ := hu' q
    simp [he, hr.ne']
  have hut : ∀ q, u q ∈ c.target := fun q => ht.symm ▸ hu q
  have h00 : u (0, 0) = 0 := Complex.ext ((hur _).2 rfl) ((hui _).2 rfl)
  refine ⟨fun q => ((c.symm (u q) : (univ : Set S)) : S), ?_, ?_, ?_, ?_⟩
  · refine isOpen_univ.isOpenEmbedding_subtypeVal.comp ?_
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact c.continuousOn_symm.comp_continuous huo.continuous hut
    · exact fun q q' e => huo.injective (c.symm.injOn (hut q) (hut q') e)
    · intro O hO
      rw [← image_image c.symm u]
      exact c.symm.isOpen_image_of_subset_source (huo.isOpenMap O hO)
        (image_subset_iff.2 fun q _ => hut q)
  · simp only [h00, h0, hAB]
  · ext q
    exact (h _ (hu q)).1.trans (hui q)
  · ext q
    exact (h _ (hu q)).2.trans (hur q)

/-- In subordinate position with one longitude `c j`, its meridian `b i` misses the other circles of
`c`, and these are homotopic to circles of `b`. -/
theorem exists_homotopy_of_ne {S : Type*} [TopologicalSpace S] {d : ℕ}
    {b c : Fin d → Circle → S} {z : S} (h : HasSubordinatePosition b c z 1) {i j : Fin d}
    (hij : (range (b i) ∩ range (c j)).ncard = 1) :
    (∀ k ≠ j, Disjoint (range (b i)) (range (c k))) ∧
      ∀ k ≠ j, ∃ (l : Fin d) (F : unitInterval × Circle → S), Continuous F ∧
        (∀ u, F (0, u) = b l u) ∧ Injective (fun u => F (1, u)) ∧
        range (fun u => F (1, u)) = range (c k) := by
  obtain ⟨σ, L, hL, hoff, -, htwo⟩ := h
  have hj : j = σ i := by
    by_contra hne
    simp [(hoff i j hne).inter_eq] at hij
  have hi : i ∈ L := by
    by_contra hi
    have := (htwo i hi).1
    rw [← hj] at this
    omega
  refine ⟨fun k hk => hoff i k (hj ▸ hk), fun k hk => ?_⟩
  have hk' : σ.symm k ∉ L := fun hkL => hk (by
    rw [hj, ← Finset.card_le_one.1 hL.le _ hkL _ hi, σ.apply_symm_apply])
  obtain ⟨F, hF, hF0, hF1, hFr, -⟩ := (htwo _ hk').2
  exact ⟨σ.symm k, F, hF, hF0, hF1, by rw [hFr, σ.apply_symm_apply]⟩

/-- The circles `c` but the longitude, and the meridian, do not separate the surface. -/
theorem isPreconnected_compl_exchange {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} {b c : Fin d → Circle → S} {z : S}
    (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z) (hbc : IsTransversePair b c)
    {i j : Fin d} (hij : (range (b i) ∩ range (c j)).ncard = 1)
    (hoff : ∀ k ≠ j, Disjoint (range (b i)) (range (c k))) :
    IsPreconnected ((⋃ k : {k // k ≠ j}, range (c k)) ∪ range (b i))ᶜ := by
  have hbf := hb.isCurveFamily
  have hcf := hc.isCurveFamily
  have hbe : ∀ k, Continuous (b k) := fun k => hbf.continuous k
  have hce : ∀ k, Continuous (c k) := fun k => hcf.continuous k
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hij
  have hcurve : ∀ {γ : Circle → S}, Continuous γ → Injective γ →
      Surface.IsSimpleClosedCurve (range γ) := fun h h' =>
    ⟨_, (h.isClosedEmbedding h').isEmbedding, rfl⟩
  have hsingle : ∀ {g : Fin d → Circle → S}, CurveFamily.IsCurveFamily g → ∀ k,
      CurveFamily.IsCurveFamily fun _ : Fin 1 => g k := fun hg k =>
    ⟨fun _ => hg.injective k, fun a b hab => absurd (Subsingleton.elim a b) hab,
      fun _ => hg.contMDiff k, fun _ => hg.velocity_ne_zero k⟩
  obtain ⟨χ, hχ⟩ := MOV.exists_isCrossingChart_of_crosses (hsingle hbf i) (hsingle hcf j)
    (fun _ _ s t h => hbc.crosses i j s t h) (p := p)
    (by simp only [circleSet, iUnion_const, hp, mem_singleton_iff])
  simp only [circleSet, iUnion_const] at hχ
  refine Surface.isPreconnected_compl_union_of_crossOnce
    (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩)
    (isClosed_iUnion_of_finite fun k => (isCompact_range (hce _)).isClosed) ?_
    (hcurve (hbe i) (hbf.injective i)) (hcurve (hce j) (hcf.injective j)) ?_ ?_
    (crossOnce_of_isCrossingChart hχ hp)
  · refine hc.2.2.1.subset_closure (compl_subset_compl.2 ?_) ?_
    · exact iUnion_subset fun k => subset_iUnion (fun k => range (c k)) (k : Fin d)
    · rw [circleSet, (dense_compl_iUnion_range hcf).closure_eq]
      exact subset_univ _
  · exact disjoint_iUnion_left.2 fun k => (hoff k k.2).symm
  · exact disjoint_iUnion_right.2 fun k => hc.2.1 k.2.symm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {i j : Fin (D.genus + 1 - 1)}

/-- The circles `c` but the longitude `c j`, and the meridian `D.upper i`, **cut the upper body into
a ball**. -/
theorem exists_isBallCut_upperBody (h : IsTwoHandleTriple D.lower D.upper c D.basepoint 1)
    (hij : (range (D.upper i) ∩ range (c j)).ncard = 1) :
    ∃ G δ, IsBallCut D.upperBody (range D.inclusion)
      (Sum.elim (fun k : {k // k ≠ j} => range (D.inclusion ∘ c k))
        fun _ : Unit => range (D.inclusion ∘ D.upper i)) G δ := by
  have hC := D.isDiagram.complexStructure
  have hP := D.isDiagram.isPointed
  obtain ⟨⟨-, -, hup, hcf, -, -, htr, -⟩, hsub⟩ := h
  obtain ⟨hoff, hhom⟩ := exists_homotopy_of_ne hsub hij
  obtain ⟨Φ, hΦ⟩ := hP.isHeegaardSplitting.exists_homeomorph_snd
  have hι : ∀ p, D.inclusion p ∈ D.lowerBody ∩ D.upperBody := fun p =>
    hC.range_eq ▸ mem_range_self p
  have hinj := hC.isEmbedding.injective
  -- the upper circles are null in the upper body
  have hnull : ∀ l, ∃ f : C(Circle, D.upperBody), f.Nullhomotopic ∧
      ∀ u, (f u : Y) = D.inclusion (D.upper l u) := fun l => by
    obtain ⟨E, hE, hEr, -, hEu⟩ := hP.upper_bounds l
    let E' : C(closedBall (0 : ℂ) 1, D.upperBody) := ⟨fun z => ⟨E z, hEr (mem_range_self z)⟩,
      hE.continuous.subtype_mk _⟩
    let k : C(Circle, closedBall (0 : ℂ) 1) := ⟨Circle.toClosedBall, by fun_prop⟩
    exact ⟨E'.comp k, (Circle.nullhomotopic_iff_exists_extension_closedBall _).2
      ⟨E', fun _ => rfl⟩, fun u => hEu _ u rfl⟩
  refine exists_isBallCut_of_loops (hC.range_eq ▸ inter_subset_right) Φ (fun x => ?_)
    ((finCongr (by simp)).trans ((Equiv.optionSubtypeNe j).symm.trans
      (Equiv.optionEquivSumPUnit _))) ?_ ?_ ?_
  · rw [hC.range_eq, ← hΦ]
    exact and_iff_left x.2
  · rintro (⟨k, hk⟩ | u)
    · obtain ⟨l, F, hF, hF0, hF1, hFr⟩ := hhom k hk
      obtain ⟨f, hf, hfu⟩ := hnull l
      let H : f.Homotopy ⟨fun u => ⟨D.inclusion (F (1, u)), (hι _).2⟩,
          (hC.contMDiff.continuous.comp (hF.comp (by fun_prop))).subtype_mk _⟩ :=
        { toFun := fun x => ⟨D.inclusion (F x), (hι _).2⟩
          continuous_toFun := (hC.contMDiff.continuous.comp hF).subtype_mk _
          map_zero_left := fun u => Subtype.ext (by rw [hfu, hF0])
          map_one_left := fun u => rfl }
      obtain ⟨y, hy⟩ := hf
      refine ⟨_, ⟨y, (ContinuousMap.Homotopic.symm ⟨H⟩).trans hy⟩, fun u v e => ?_, fun u => ?_,
        ?_⟩
      · exact hF1 (hinj (congrArg Subtype.val e))
      · exact mem_range_self _
      · show range (D.inclusion ∘ fun u => F (1, u)) = range (D.inclusion ∘ c k)
        rw [range_comp, hFr, ← range_comp]
    · obtain ⟨f, hf, hfu⟩ := hnull i
      refine ⟨f, hf, fun u v e => ?_, fun u => hfu u ▸ mem_range_self _,
        congrArg range (funext hfu)⟩
      exact hup.isCurveFamily.injective i (hinj (by rw [← hfu, ← hfu, e]))
  · have hd : ∀ {γ γ' : Circle → D.Surface}, Disjoint (range γ) (range γ') →
        Disjoint (range (D.inclusion ∘ γ)) (range (D.inclusion ∘ γ')) := fun h => by
      rw [range_comp, range_comp]
      exact (disjoint_image_iff hinj).2 h
    rintro (⟨k, hk⟩ | u) (⟨k', hk'⟩ | u') hne
    · exact hd (hcf.2.1 fun e => hne (by subst e; rfl))
    · exact hd (hoff k hk).symm
    · exact hd (hoff k' hk')
    · exact absurd rfl hne
  · have he : range D.inclusion \ ⋃ x : {k // k ≠ j} ⊕ Unit, Sum.elim
        (fun k : {k // k ≠ j} => range (D.inclusion ∘ c k))
        (fun _ : Unit => range (D.inclusion ∘ D.upper i)) x =
        D.inclusion '' ((⋃ k : {k // k ≠ j}, range (c k)) ∪ range (D.upper i))ᶜ := by
      rw [compl_eq_univ_sdiff, image_sdiff hinj, image_univ, image_union, image_iUnion]
      simp only [iUnion_sum, Sum.elim_inl, Sum.elim_inr, iUnion_const, range_comp]
    rw [he]
    refine ⟨⟨_, D.basepoint, ?_, rfl⟩, (isPreconnected_compl_exchange hup hcf htr hij hoff).image _
      hC.contMDiff.continuous.continuousOn⟩
    rintro (h | h)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact hcf.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)
    · exact hup.2.2.2 (mem_iUnion.2 ⟨i, h⟩)

end FloerAnalysis.TwoHandleLink

end
