/-
Validity and gradings of the numbered diagram with a small free pair.
-/
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.LINK.FreeClasses

/-!
# Validity of the diagram with a small free pair

Let the coordinate lie in the region of the further point of the pair `j₀` and miss the other
further points.  Then the numbered diagram with the pair is valid for the distribution with the
new pair on the component of `j₀`, when the old one is: a periodic domain without negative
coefficients and zero at the basepoints has an old part of the same kind and so vanishes.  Its
gradings are the old ones at `θ`; the other point lowers both by one, the Alexander grading on
that component only.

## Main definitions

* `FloerAnalysis.Link.freeMaslov`, `FloerAnalysis.Link.freeAlexander`: the gradings.

## Main results

* `FloerAnalysis.Link.isRelativeGrading_free`: they are relative gradings.
* `FloerAnalysis.Link.isAdmissible_free`: admissibility.
* `FloerAnalysis.Link.isValid_freePointed`: validity.
-/

open Set Metric Filter Function Manifold3 HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Link

variable {k r : ℕ} {P : LinkPointed k} {comp : Fin k → Fin r} {j₀ : Fin k} {τ l : ℝ}
  {c : BoundaryCoordinates P.D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
  (h : IsFreeScale τ l) (hτ : 0 < τ)

/-- The Maslov grading of the diagram with the pair. -/
def freeMaslov (M : P.D.Generator → ℤ) (x : (freePairData hc hdis h).addPair.Generator) : ℤ :=
  M ((freeGenerators hc hdis h).symm x).1 + ((freeGenerators hc hdis h).symm x).2.toNat - 1

/-- The Alexander grading of the diagram with the pair. -/
def freeAlexander (comp : Fin k → Fin r) (j₀ : Fin k) (A : P.D.Generator → Fin r → ℚ)
    (x : (freePairData hc hdis h).addPair.Generator) (j : Fin r) : ℚ :=
  A ((freeGenerators hc hdis h).symm x).1 j +
    if comp j₀ = j then (((freeGenerators hc hdis h).symm x).2.toNat : ℚ) - 1 else 0

/-- The gradings at the two generators over an old one. -/
theorem freeMaslov_apply (M : P.D.Generator → ℤ) (A : P.D.Generator → Fin r → ℚ)
    (x : P.D.Generator) :
    freeMaslov hc hdis h M (freeGenerators hc hdis h (x, true)) = M x ∧
      freeMaslov hc hdis h M (freeGenerators hc hdis h (x, false)) = M x - 1 ∧
      freeAlexander hc hdis h comp j₀ A (freeGenerators hc hdis h (x, true)) = A x ∧
      ∀ j, freeAlexander hc hdis h comp j₀ A (freeGenerators hc hdis h (x, false)) j =
        A x j - if comp j₀ = j then 1 else 0 := by
  refine ⟨?_, ?_, funext fun j => ?_, fun j => ?_⟩ <;>
    simp only [freeMaslov, freeAlexander, Equiv.symm_apply_apply, Bool.toNat_true, Bool.toNat_false]
  · ring
  · ring
  · simp
  · split_ifs <;> simp [sub_eq_add_neg]

include hc hdis in
/-- Points off the domain of the coordinate and off the old circles are off all circles. -/
theorem mem_offCurves_of_notMem_source {p : P.D.Surface}
    (hp : p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hs : p ∉ (c.coord 0).source) :
    p ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) := by
  show p ∉ circleSet (freePairData hc hdis h).addPair.lower ∪
    circleSet (freePairData hc hdis h).addPair.upper
  rw [(freePairData hc hdis h).circleSet_lower, (freePairData hc hdis h).circleSet_upper]
  rintro ((hm | hm) | (hm | hm))
  exacts [hs ((range_subset_source hc h).1 hm), hp (Or.inl hm),
    hs ((range_subset_source hc h).2 hm), hp (Or.inr hm)]

include hτ in
/-- The centre and the two centres of the circles lie in the three regions. -/
theorem centres_mem_freeRegion :
    c.point 0 ∈ freeRegion c τ l 0 ∧ freePoint c l (-Complex.I / (τ : ℂ)) ∈ freeRegion c τ l 1 ∧
      freePoint c l ((τ : ℂ) * Complex.I) ∈ freeRegion c τ l 2 := by
  refine ⟨⟨0, ?_, ?_⟩, mem_image_of_mem _ ?_, mem_image_of_mem _ ?_⟩
  · simp [freePiece, freeSign, lowerFn, upperFn, hτ]
  · rw [freePoint, mul_zero, ← c.coord_point, (c.coord 0).left_inv (c.point_mem 0)]
  all_goals
    simp [freePiece, freeSign, lowerFn, upperFn, Complex.normSq_apply, Complex.div_ofReal_re,
      Complex.div_ofReal_im]
    constructor <;> field_simp <;> nlinarith

include hdis in
/-- An old basepoint is off the domain of the coordinate. -/
theorem w_notMem_source (i : Fin k) : P.w i ∉ (c.coord 0).source := fun hs =>
  notMem_of_mem_source hdis hs (Or.inr (P.range_w ▸ mem_range_self i))

variable (hsub : (c.coord 0).source ⊆
    connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z j₀))
  (hnot : ∀ j, j ≠ j₀ → P.z j ∉ (c.coord 0).source)

include hsub hnot hτ in
/-- **The gradings of the diagram with the pair.** -/
theorem isRelativeGrading_free (hz : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin r → ℚ}
    (hMA : P.IsRelativeGrading comp M A) :
    (freePointed P j₀ hc hdis h).IsRelativeGrading (Fin.snoc comp (comp j₀))
      (freeMaslov hc hdis h M) (freeAlexander hc hdis h comp j₀ A) := by
  set F := freePairData hc hdis h
  obtain ⟨h0, h1, h2⟩ := centres_mem_freeRegion hτ (c := c) (l := l)
  have hoff := fun i p (hp : p ∈ freeRegion c τ l i) =>
    freeRegion_subset_offCurves hc hdis h hτ i hp
  constructor
  · intro x' y' φ' μ' nw hμ' hn
    obtain ⟨⟨x, a⟩, rfl⟩ := (freeGenerators hc hdis h).surjective x'
    obtain ⟨⟨y, b⟩, rfl⟩ := (freeGenerators hc hdis h).surjective y'
    obtain ⟨f, hf⟩ := exists_isDomain φ'
    obtain ⟨φ, g, e, v, hg, -, hv, hd⟩ := exists_class_of_free hc hdis h hτ hf
    obtain ⟨v1, -, v3⟩ := freeDomain_values hc hdis h hτ hg e v
    obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex P.D.isCurveFamily_lower
      P.D.isCurveFamily_upper P.D.crosses φ).exists
    have hM := hMA.1 x y φ μ (fun i => g (P.w i)) hμ
      fun i => (hg _ (P.w_mem_offCurves i) _).2 rfl
    have hI := isMaslovIndex_free hc hdis h hτ hg hv hd hμ hμ'
    have hold : ∀ i, nw (Fin.castSucc i) = g (P.w i) + e := fun i => by
      have hn' := hn (Fin.castSucc i)
      simp only [freePointed, Fin.snoc_castSucc] at hn'
      rw [(hd _ (mem_offCurves_of_notMem_source hc hdis h (P.w_mem_offCurves i)
        (w_notMem_source hdis i)) _).1 hn', v1 _ (w_notMem_source hdis i)]
    have hlast : nw (Fin.last k) = v 0 := by
      have hn' := hn (Fin.last k)
      simp only [freePointed, Fin.snoc_last] at hn'
      rw [(hd _ (hoff 0 _ h0) _).1 hn', v3 0 _ h0]
    simp only [maslovDifference] at hM ⊢
    simp only [freeMaslov, Equiv.symm_apply_apply, Fin.sum_univ_castSucc, hold, hlast,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [P.k_eq] at hI
    linarith
  · intro x' y' φ' j nw nz hw hz'
    obtain ⟨⟨x, a⟩, rfl⟩ := (freeGenerators hc hdis h).surjective x'
    obtain ⟨⟨y, b⟩, rfl⟩ := (freeGenerators hc hdis h).surjective y'
    obtain ⟨f, hf⟩ := exists_isDomain φ'
    obtain ⟨φ, g, e, v, hg, -, hv, hd⟩ := exists_class_of_free hc hdis h hτ hf
    obtain ⟨v1, -, v3⟩ := freeDomain_values hc hdis h hτ hg e v
    obtain ⟨hev, -⟩ := eventually_and_hasCorners_of_isDomain hg
    have hA := hMA.2 x y φ j (fun i => g (P.w i)) (fun i => g (P.z i))
      (fun i _ => (hg _ (P.w_mem_offCurves i) _).2 rfl) fun i _ => (hg _ (hz i) _).2 rfl
    have hcz : g (P.z j₀) = g (c.point 0) := (BP.eq_of_mem_connectedComponentIn
      (U' := offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (fun q hq => hev q hq)
      (hsub (c.point_mem 0))).symm
    have hterm : ∀ i, comp i = j → ((nz (Fin.castSucc i) : ℚ) - nw (Fin.castSucc i)) =
        (g (P.z i) - g (P.w i)) + if i = j₀ then (v 1 : ℚ) - e - g (c.point 0) else 0 := by
      intro i hi
      have hcs : (Fin.snoc comp (comp j₀) : Fin (k + 1) → Fin r) (Fin.castSucc i) = j := by
        rw [Fin.snoc_castSucc, hi]
      have hw' := hw (Fin.castSucc i) hcs
      have hz'' := hz' (Fin.castSucc i) hcs
      simp only [freePointed, Fin.snoc_castSucc] at hw' hz''
      rw [(hd _ (mem_offCurves_of_notMem_source hc hdis h (P.w_mem_offCurves i)
        (w_notMem_source hdis i)) _).1 hw', v1 _ (w_notMem_source hdis i)]
      by_cases hij : i = j₀
      · subst hij
        rw [update_self] at hz''
        rw [(hd _ (hoff 1 _ h1) _).1 hz'', v3 1 _ h1, if_pos rfl, hcz]
        push_cast
        ring
      · rw [update_of_ne hij] at hz''
        rw [(hd _ (mem_offCurves_of_notMem_source hc hdis h (hz i) (hnot i hij)) _).1 hz'',
          v1 _ (hnot i hij), if_neg hij]
        push_cast
        ring
    have hlast : comp j₀ = j → ((nz (Fin.last k) : ℚ) - nw (Fin.last k)) = v 2 - v 0 := by
      intro hj
      have hcs : (Fin.snoc comp (comp j₀) : Fin (k + 1) → Fin r) (Fin.last k) = j := by
        rw [Fin.snoc_last, hj]
      have hw' := hw _ hcs
      have hz'' := hz' _ hcs
      simp only [freePointed, Fin.snoc_last] at hw' hz''
      rw [(hd _ (hoff 0 _ h0) _).1 hw', v3 0 _ h0, (hd _ (hoff 2 _ h2) _).1 hz'', v3 2 _ h2]
    simp only [alexanderDifference, Finset.sum_filter] at hA ⊢
    simp only [freeAlexander, Equiv.symm_apply_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
    rw [Finset.sum_congr rfl fun i _ => show (if comp i = j then
        (nz (Fin.castSucc i) : ℚ) - nw (Fin.castSucc i) else 0) =
        (if comp i = j then ((g (P.z i) : ℚ) - g (P.w i)) else 0) +
          if i = j₀ then (if comp i = j then (v 1 : ℚ) - e - g (c.point 0) else 0) else 0 by
      split_ifs with hi hij
      · rw [hterm i hi, if_pos hij]
      · rw [hterm i hi, if_neg hij]
      all_goals simp, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ j₀)]
    by_cases hj : comp j₀ = j
    · rw [if_pos hj, if_pos hj, if_pos hj, if_pos hj, hlast hj]
      have hvq : ((v 1 + v 2 : ℤ) : ℚ) =
          ((g (c.point 0) + e + v 0 + a.toNat - b.toNat : ℤ) : ℚ) := by rw [hv]
      push_cast at hvq
      linarith
    · rw [if_neg hj, if_neg hj, if_neg hj, if_neg hj]
      linarith

include hτ in
/-- **Admissibility.** -/
theorem isAdmissible_free (hP : P.D.IsAdmissible) :
    (freePairData hc hdis h).addPair.IsAdmissible := by
  classical
  set F := freePairData hc hdis h
  intro p hp hpos y hy
  have hpreg := DomainBoundary.eq_on_regions_of_isPeriodicDomain hp
  obtain ⟨g, v, hev, hpg⟩ := exists_eq_freeDomain hc hdis h hτ fun x hx =>
    DomainBoundary.eventually_eq_of_regions
      (DomainBoundary.isClosed_curves F.addPair.isCurveFamily_lower)
      (DomainBoundary.isClosed_curves F.addPair.isCurveFamily_upper) hpreg hx
  have hK : DomainBoundary.HasCorners (circleSet F.addPair.lower) (circleSet F.addPair.upper)
      (freeDomain c τ l g v) (SymmetricProductSpace.mk fun _ : Fin (P.D.d + 1) => c.point 0)
      (SymmetricProductSpace.mk fun _ : Fin (P.D.d + 1) => c.point 0) := by
    intro q hq
    obtain ⟨Ψ, hΨ, hax, halt⟩ := DomainBoundary.hasCorners_of_isPeriodicDomain
      F.addPair.isCurveFamily_lower F.addPair.isCurveFamily_upper F.addPair.crosses hp
      (SymmetricProductSpace.mk fun _ : Fin (P.D.d + 1) => c.point 0) q hq
    refine ⟨Ψ, hΨ, hax, ?_⟩
    have hq' : ∀ j, p (quadrantPoint (CornerChart.onUniv Ψ) j) =
        freeDomain c τ l g v (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j => hpg _
      (quadrantPoint_mem_offCurves (a := range ∘ F.addPair.lower) (b := range ∘ F.addPair.upper)
        (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) j)
    simp only [CornerChart.alternatingSum] at halt ⊢
    rwa [← hq', ← hq', ← hq', ← hq']
  obtain ⟨hKg, hrel⟩ := hasCorners_of_freeDomain hc hdis h hτ hev hK
  rw [sub_self] at hrel
  have hgK := hKg (x := SymmetricProductSpace.mk fun _ : Fin P.D.d => c.point 0)
    (y := SymmetricProductSpace.mk fun _ : Fin P.D.d => c.point 0) fun q _ => by
      rw [sub_self, sub_self]
  have hoff := fun i q (hq : q ∈ freeRegion c τ l i) =>
    freeRegion_subset_offCurves hc hdis h hτ i hq
  obtain ⟨h0, h1, h2⟩ := centres_mem_freeRegion hτ (c := c) (l := l)
  have hreg : ∀ i, ∀ q ∈ freeRegion c τ l i, p q = v i := fun i q hq => by
    rw [hpg q (hoff i q hq), freeDomain_of_mem hc hdis h hτ hev hq]
  have hv0 : v 0 = 0 := (hreg 0 _ h0).symm.trans (hp.2.1 _ ⟨0, rfl⟩)
  have hout : ∀ q ∉ (c.coord 0).source, ∀ _ : q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper),
      p q = g q := fun q hq hq' => by
    rw [hpg q (mem_offCurves_of_notMem_source hc hdis h hq' hq),
      freeDomain_of_notMem fun i hi => hq (freeRegion_subset_source hc h hτ i hi)]
  have hnonneg : ∀ q ∈ offCurves (range ∘ F.addPair.lower) (range ∘ F.addPair.upper), 0 ≤ p q :=
    fun q hq => hpos q ⟨mem_univ q, hq⟩
  obtain ⟨⟨hl5, hu5⟩, hb5⟩ := five_outside h hτ
  have hc0 : 0 ≤ g (c.point 0) := by
    have h5 := (freePoint_notMem_iff hc hdis h hτ hb5).2 ⟨hl5.ne', hu5.ne'⟩
    have hn5 : ∀ i, freePoint c l 5 ∉ freeRegion c τ l i := by
      rintro i ⟨e, he, hee⟩
      obtain rfl := (isDisc_freePoint hc h.pos).injOn
        (freePiece_subset_scaled h hτ i he) hb5 hee
      obtain ⟨a, b⟩ := he
      fin_cases i <;> simp [freeSign] at a b <;> linarith
    have := hnonneg _ h5
    rwa [hpg _ h5, freeDomain_of_notMem hn5,
      apply_eq_centre hc hdis hev (freePoint_mem_source hc h hb5)] at this
  have hgreg := BP.eq_on_regions hev
  have hgper : IsPeriodicDomain univ (circleSet P.D.lower) (circleSet P.D.upper) (range P.D.w) g :=
    by
    refine ⟨fun x hx z hz => hgreg x hx.2 z (by rwa [← compl_eq_univ_sdiff] at hz), ?_,
      fun q hq e he u hu => ?_⟩
    · rintro _ ⟨m, rfl⟩
      have hs : P.D.w m ∉ (c.coord 0).source := fun hs =>
        notMem_of_mem_source hdis hs (Or.inr ⟨m, rfl⟩)
      rw [← hout _ hs (P.D.w_notMem m)]
      exact hp.2.1 _ ⟨m.succ, rfl⟩
    · obtain ⟨Ψ, hΨ, hax, halt⟩ := hgK q hq
      rw [sub_self] at halt
      have hz : CornerChart.alternatingSum g e = 0 := by
        rcases CornerChart.alternatingSum_eq_or_neg hgreg he
          (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) with
          h' | h' <;> simp [h', halt]
      have hu' : ∀ i, g (u i) = g (quadrantPoint e i) := fun i => by
        obtain ⟨z, hz, hzu⟩ := hu i
        rw [← hzu]
        exact CornerChart.apply_eq_quadrantPoint hgreg he hz
      simp only [CornerChart.alternatingSum] at hz
      rw [sum_neg_one_pow_val_mul (fun i => g (u i)), hu', hu', hu', hu']
      exact hz
  have hg0 := hP g hgper fun q hq => by
    by_cases hs : q ∈ (c.coord 0).source
    · rwa [apply_eq_centre hc hdis hev hs]
    · rw [← hout q hs hq.2]
      exact hnonneg q (mem_offCurves_of_notMem_source hc hdis h hq.2 hs)
  have hgc : g (c.point 0) = 0 :=
    hg0 _ ⟨mem_univ _, source_subset_offCurves hdis (c.point_mem 0)⟩
  have hv1 : 0 ≤ v 1 := hreg 1 _ h1 ▸ hnonneg _ (hoff 1 _ h1)
  have hv2 : 0 ≤ v 2 := hreg 2 _ h2 ▸ hnonneg _ (hoff 2 _ h2)
  have hv : ∀ i, v i = 0 := by
    intro i
    fin_cases i
    exacts [hv0, show v 1 = 0 by linarith, show v 2 = 0 by linarith]
  rw [hpg y hy.2, freeDomain]
  simp [hv, hgc, hg0 y ⟨hy.1, F.offCurves_subset hy.2⟩]

include hsub hnot hτ in
/-- **Validity.** -/
theorem isValid_freePointed (hP : P.IsValid comp) :
    (freePointed P j₀ hc hdis h).IsValid (Fin.snoc comp (comp j₀)) := by
  obtain ⟨h0, h1, h2⟩ := centres_mem_freeRegion hτ (c := c) (l := l)
  refine ⟨isAdmissible_free hc hdis h hτ hP.isAdmissible, fun i => ?_, fun x' y' => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      simp only [freePointed, Fin.snoc_last]
      exact freeRegion_subset_offCurves hc hdis h hτ 2 h2
    | cast i =>
      by_cases hi : i = j₀
      · subst hi
        simp only [freePointed, Fin.snoc_castSucc, update_self]
        exact freeRegion_subset_offCurves hc hdis h hτ 1 h1
      · simp only [freePointed, Fin.snoc_castSucc, update_of_ne hi]
        exact mem_offCurves_of_notMem_source hc hdis h (hP.z_mem_offCurves i) (hnot i hi)
  · obtain ⟨⟨x, a⟩, rfl⟩ := (freeGenerators hc hdis h).surjective x'
    obtain ⟨⟨y, b⟩, rfl⟩ := (freeGenerators hc hdis h).surjective y'
    obtain ⟨φ⟩ := hP.joined x y
    obtain ⟨g, hg⟩ := exists_isDomain φ
    obtain ⟨φ', -⟩ := exists_free_class hc hdis h hτ hg 0 (a := a) (b := b)
      (v := ![0, g (c.point 0), (a.toNat : ℤ) - b.toNat]) (by simp [Matrix.cons_val]; ring)
    exact ⟨φ'⟩
  · obtain ⟨M, A, hMA⟩ := hP.gradings
    exact ⟨_, _, isRelativeGrading_free hc hdis h hτ hsub hnot hP.z_mem_offCurves hMA⟩

end FloerAnalysis.Link

end
