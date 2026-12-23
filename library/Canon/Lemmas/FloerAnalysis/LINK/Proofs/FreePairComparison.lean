/-
The complex of a diagram with a small free pair from its four kinds of counts.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Continuation.Relative
import Canon.Lemmas.FloerAnalysis.LINK.FreeStabilisationLevels
import Canon.Lemmas.FloerAnalysis.LINK.FreeValidity
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Continuation

/-!
# The comparison of a diagram with its diagram with a small pair

Along a disc of the diagram with a small pair the multiplicities outside the three small regions
are those of an old class, raised by a constant, so they are nonnegative there and the old
Alexander gradings drop at most by the exponents of the old variables.  With four identities of
coefficients the complex is thus a free stabilisation of the old one, hence quasi-isomorphic to it
along the inclusion of the variables (Manolescu, Ozsváth and Sarkar, Proposition 2.3).

## Main results

* `FloerAnalysis.Link.le_of_coeff_freePointed`: the old gradings along a count.
* `FloerAnalysis.Link.filteredQuasiIsomorphicAlong_freePointed`: the comparison.
-/

open Set Metric Function HeegaardFloer MvPolynomial
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open LinkPointed (IsGood)

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k} {i₀ : Fin k}
  {c : BoundaryCoordinates P.D.Surface 1} {τ l : ℝ}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
  (hs : IsFreeScale τ l) (hτ : 0 < τ)
  (hsub : (c.coord 0).source ⊆
    connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z i₀))
  (hnot : ∀ j, j ≠ i₀ → P.z j ∉ (c.coord 0).source)

include hτ hsub hnot in
/-- **The old gradings along a count**: they drop at most by the exponents of the old variables. -/
theorem le_of_coeff_freePointed (hP : P.IsValid comp)
    {M : P.D.Generator → ℤ} {L : P.D.Generator → Fin r → ℚ}
    (hML : P.IsRelativeGrading comp M L)
    {B : AnalyticData (freePointed P i₀ hc hdis hs).D} {K : (freePointed P i₀ hc hdis hs).Path}
    (hK : IsGood (freePointed P i₀ hc hdis hs) B K) {x y : P.D.Generator} {a b : Bool}
    {m : Fin (k + 1) →₀ ℕ}
    (hm : coeff m ((freePointed P i₀ hc hdis hs).differential K
      (Finsupp.single (freeGenerators hc hdis hs (x, a)) 1) (freeGenerators hc hdis hs (y, b))) ≠ 0)
    (j : Fin r) :
    L y j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i.castSucc : ℚ) ≤ L x j := by
  have hFv := isValid_freePointed hc hdis hs hτ hsub hnot hP
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ (freePointed P i₀ hc hdis hs).D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ (freePointed P i₀ hc hdis hs).D.upper)) := (freePointed P i₀ hc hdis hs).D.finite_generator
  have hfin := hK.finite_indexOneDiscs hFv (freeGenerators hc hdis hs (x, a))
    (freeGenerators hc hdis hs (y, b))
  obtain ⟨φ', -, hmult, ⟨-, u, hu, -⟩⟩ := MinusDifferential.exists_class_of_mem_support
    (w := (freePointed P i₀ hc hdis hs).w) hfin (mem_support_iff.2 hm)
  obtain ⟨f, hf⟩ := exists_isDomain φ'
  have hnn : ∀ p ∈ offCurves (range ∘ (freePointed P i₀ hc hdis hs).D.lower) (range ∘ (freePointed P i₀ hc hdis hs).D.upper), 0 ≤ f p := fun p hp =>
    GLUA.isClassMultiplicity_nonneg B.toNearlySymmetricData hK.1 hu hp ((hf p hp _).2 rfl)
  obtain ⟨φ, g, e, v, hg, -, -, hfd⟩ := exists_class_of_free hc hdis hs hτ hf
  obtain ⟨hout, hmid, -⟩ := freeDomain_values hc hdis hs hτ hg e v
  have hval : ∀ p ∈ offCurves (range ∘ (freePointed P i₀ hc hdis hs).D.lower) (range ∘ (freePointed P i₀ hc hdis hs).D.upper),
      f p = freeDomain c τ l (fun p => g p + e) v p := fun p hp => ((hf p hp _).1 ((hfd p hp _).2 rfl)).symm
  -- the value at the point of the region of the split pair
  have hfive := five_outside hs hτ
  have hq : freePoint c l 5 ∈ (c.coord 0).source := freePoint_mem_source hc hs hfive.2
  have hqo : freePoint c l 5 ∈ offCurves (range ∘ (freePointed P i₀ hc hdis hs).D.lower) (range ∘ (freePointed P i₀ hc hdis hs).D.upper) := by
    obtain ⟨h1, h2⟩ := freePoint_mem_circleSet hc hdis hs hτ hfive.2
    rintro (h | h)
    · exact hfive.1.1.ne' (h1.1 h)
    · exact hfive.1.2.ne' (h2.1 h)
  have hqr : ∀ i, freePoint c l 5 ∉ freeRegion c τ l i := by
    rintro i ⟨e', he', hee⟩
    obtain rfl : e' = 5 := (isDisc_freePoint hc hs.pos).injOn
      (freePiece_subset_scaled hs hτ i he') hfive.2 hee
    obtain ⟨h1, h2⟩ := hfive.1
    obtain ⟨h3, h4⟩ := he'
    fin_cases i <;> simp [freeSign] at h3 h4 <;> linarith
  have hev := (eventually_and_hasCorners_of_isDomain hg).1
  have hz₀ : g (P.z i₀) = g (c.point 0) :=
    (BP.eq_on_regions hev _ (hP.z_mem_offCurves i₀) _ (hsub (c.point_mem 0))).symm
  have hnz : ∀ i, 0 ≤ g (P.z i) + e := fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [hz₀, ← hmid _ hq hqr, ← hval _ hqo]
      exact hnn _ hqo
    · have hp := mem_offCurves_of_notMem_source hc hdis hs (hP.z_mem_offCurves i) (hnot i hi)
      rw [← hout _ (hnot i hi), ← hval _ hp]
      exact hnn _ hp
  have hnw : ∀ i : Fin k, g (P.w i) + e = m i.castSucc := fun i => by
    have hp := mem_offCurves_of_notMem_source hc hdis hs (P.w_mem_offCurves i)
      (w_notMem_source hdis i)
    rw [← hout _ (w_notMem_source hdis i), ← hval _ hp]
    have h := hmult i.castSucc
    simp only [freePointed, Fin.snoc_castSucc] at h
    exact ((hf _ hp _).1 h).symm
  have hA := hML.2 x y φ j (fun i => g (P.w i)) (fun i => g (P.z i))
    (fun i _ => (hg _ (P.w_mem_offCurves i) _).2 rfl)
    (fun i _ => (hg _ (hP.z_mem_offCurves i) _).2 rfl)
  have hle : -(∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i.castSucc : ℚ)) ≤
      alexanderDifference comp (fun i => g (P.w i)) (fun i => g (P.z i)) j := by
    rw [alexanderDifference, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (0 : ℚ) ≤ g (P.z i) + e := by exact_mod_cast hnz i
    have h2 : (g (P.w i) : ℚ) + e = m i.castSucc := by exact_mod_cast hnw i
    linarith
  linarith

include hτ hsub hnot in
/-- **The comparison**: a good path of the diagram with the pair whose coefficients out of the
generators over `θ` are the old ones, with the constant and the new linear ones out of the others
as asked at equal gradings, gives a complex quasi-isomorphic to the old one. -/
theorem filteredQuasiIsomorphicAlong_freePointed (hP : P.IsValid comp)
    {M : P.D.Generator → ℤ} {L : P.D.Generator → Fin r → ℚ}
    (hML : P.IsRelativeGrading comp M L) {J : P.Path}
    {B : AnalyticData (freePointed P i₀ hc hdis hs).D} {K : (freePointed P i₀ hc hdis hs).Path}
    (hK : IsGood (freePointed P i₀ hc hdis hs) B K)
    (hsq : (freePointed P i₀ hc hdis hs).differential K ∘ₗ
      (freePointed P i₀ hc hdis hs).differential K = 0)
    (map_true : ∀ x, (freePointed P i₀ hc hdis hs).differential K
      (Finsupp.single (freeGenerators hc hdis hs (x, true)) 1) =
        freeInclusion (freeGenerators hc hdis hs) (P.differential J (Finsupp.single x 1)))
    (constant_false : ∀ x y, L x = L y →
      coeff 0 ((freePointed P i₀ hc hdis hs).differential K
        (Finsupp.single (freeGenerators hc hdis hs (x, false)) 1)
          (freeGenerators hc hdis hs (y, false))) =
        coeff 0 (P.differential J (Finsupp.single x 1) y))
    (linear_self : ∀ x, coeff (Finsupp.single (Fin.last k) 1)
      ((freePointed P i₀ hc hdis hs).differential K
        (Finsupp.single (freeGenerators hc hdis hs (x, false)) 1)
          (freeGenerators hc hdis hs (x, true))) = 1)
    (linear_ne : ∀ x y, x ≠ y → L x = L y → coeff (Finsupp.single (Fin.last k) 1)
      ((freePointed P i₀ hc hdis hs).differential K
        (Finsupp.single (freeGenerators hc hdis hs (x, false)) 1)
          (freeGenerators hc hdis hs (y, true))) = 0) :
    Grid.FilteredQuasiIsomorphicAlong (fun j : Fin k => Pi.single (comp j) (1 : ℚ)) id
      Fin.castSucc (maslovPiece M) (alexanderLevel comp L) (P.differential J)
      (maslovPiece (freeMaslov hc hdis hs M))
      (alexanderLevel (Fin.snoc comp (comp i₀)) (freeAlexander hc hdis hs comp i₀ L))
      ((freePointed P i₀ hc hdis hs).differential K) := by
  classical
  have := P.D.finite_generator
  let := Fintype.ofFinite P.D.Generator
  have : Finite (freePairData hc hdis hs).addPair.Generator := (freePointed P i₀ hc hdis hs).D.finite_generator
  let := Fintype.ofFinite (freePairData hc hdis hs).addPair.Generator
  have hFv := isValid_freePointed hc hdis hs hτ hsub hnot hP
  have hrel := isRelativeGrading_free hc hdis hs hτ hsub hnot hP.z_mem_offCurves hML
  have hC := hrel.isFilteredComplex hFv.z_mem_offCurves B hK.1 (hK.finite_indexOneDiscs hFv) hsq
  have hap := freeMaslov_apply hc hdis hs (comp := comp) (j₀ := i₀) M L
  have hA : ∀ x, freeAlexander hc hdis hs comp i₀ L (freeGenerators hc hdis hs (x, true)) = L x :=
    fun x => (hap x).2.2.1
  have hA' : ∀ x j, freeAlexander hc hdis hs comp i₀ L (freeGenerators hc hdis hs (x, false)) j ≤
      freeAlexander hc hdis hs comp i₀ L (freeGenerators hc hdis hs (x, true)) j -
        if (Fin.snoc comp (comp i₀) : Fin (k + 1) → Fin r) (Fin.last k) = j then 1 else 0 := by
    intro x j
    rw [(hap x).2.2.2 j, hA, Fin.snoc_last]
  have hint : ∀ x y, ∃ z : ℤ, ∑ j, L x j - ∑ j, L y j = z := fun x y => by
    obtain ⟨φ⟩ := hP.joined x y
    obtain ⟨g, hg⟩ := exists_isDomain φ
    refine ⟨∑ j, ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (g (P.z i) - g (P.w i)), ?_⟩
    rw [← Finset.sum_sub_distrib]
    push_cast
    exact Finset.sum_congr rfl fun j _ => hML.2 x y φ j _ _
      (fun i _ => (hg _ (P.w_mem_offCurves i) _).2 rfl)
      fun i _ => (hg _ (hP.z_mem_offCurves i) _).2 rfl
  obtain ⟨ρ, hfs⟩ := exists_isFreeStabilised (e := freeGenerators hc hdis hs)
    (comp' := Fin.snoc comp (comp i₀)) hint (fun x y a b m hm j => by
      simpa using le_of_coeff_freePointed hc hdis hs hτ hsub hnot hP hML hK hm j)
    map_true constant_false linear_self linear_ne hA hA' hC
  have h := filteredQuasiIsomorphicAlong_freeStabilised hfs (M := M)
    (fun x => (hap x).1) (fun x => by rw [(hap x).1, (hap x).2.1]) hA hA' hC
  simpa using h

end FloerAnalysis.Link

end
