/-
Bounded multiplicities of the classes next to a small free pair.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ShiftedDomainBound
import Canon.Lemmas.FloerAnalysis.LINK.FreeValidity

/-!
# Classes of bounded index without negative multiplicities

On a valid diagram with numbered pairs the index and the gradings bound the multiplicities at the
basepoints of a class without negative multiplicities, so admissibility bounds all of them.  One
bound then serves the diagrams with a small free pair of every place, parameter and factor: the old
part, the lens and the two bigons.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsValid.exists_shifted_index_bound`: the old diagram.
* `FloerAnalysis.Link.exists_free_multiplicity_bound`: all diagrams with a pair.
-/

open Set Metric Filter Function Manifold3 HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Link

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k}

/-- **Bounded shifted domains.**  For a valid diagram one bound serves all domains of classes,
shifted by a constant `e`, that are nowhere negative and whose index, with `2 e` added for every
basepoint, is at most `N`. -/
theorem LinkPointed.IsValid.exists_shifted_index_bound (hP : P.IsValid comp) (N : ℤ) :
    ∃ L : ℕ, ∀ (x y : P.D.Generator)
      (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1)
      (f : P.D.Surface → ℤ) (e μ : ℤ), IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ f →
      IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ → μ + 2 * e * k ≤ N →
      (∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), 0 ≤ f p + e) →
      (∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), f p + e ≤ (L : ℤ)) ∧
        -(L : ℤ) ≤ μ + 2 * e * k := by
  classical
  have : Finite P.D.Generator := P.D.finite_generator
  obtain ⟨M, A, hMA⟩ := hP.gradings
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : P.D.Generator × P.D.Generator =>
    (N - (M q.1 - M q.2)).toNat + (M q.2 - M q.1).toNat
  -- the possible values at the basepoints
  let T := P.D.Generator × P.D.Generator × (Fin P.D.k → Icc (0 : ℤ) B)
  choose L hL using fun q : T =>
    PointedDiagram.exists_shifted_domain_bound hP.isAdmissible q.1 q.2.1 fun i => (q.2.2 i : ℤ)
  obtain ⟨K, hK⟩ := Finite.exists_le L
  refine ⟨K + B, fun x y φ f e μ hf hμ hN hnn => ?_⟩
  have hM : μ + 2 * e * k = M x - M y + 2 * ∑ i, (f (P.w i) + e) := by
    have := hMA.1 x y φ μ (fun i => f (P.w i)) hμ
      fun i => (hf _ (P.w_mem_offCurves i) _).2 rfl
    simp only [maslovDifference] at this
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith
  have hsum : 0 ≤ ∑ i, (f (P.w i) + e) :=
    Finset.sum_nonneg fun i _ => hnn _ (P.w_mem_offCurves i)
  have hB' := hB (x, y)
  have hw : ∀ m, f (P.D.w m) + e ∈ Icc (0 : ℤ) B := by
    intro m
    obtain ⟨i, hi⟩ : P.D.w m ∈ range P.w := P.range_w ▸ mem_range_self m
    refine ⟨hnn _ (P.D.w_notMem m), ?_⟩
    have := Finset.single_le_sum (f := fun i => f (P.w i) + e)
      (fun i _ => hnn _ (P.w_mem_offCurves i)) (Finset.mem_univ i)
    rw [← hi]
    dsimp only at this hB'
    omega
  refine ⟨fun p hp => ?_, ?_⟩
  · have h1 := hL (x, y, fun m => ⟨_, hw m⟩) φ f e hf hnn (fun _ => rfl) p hp
    have h2 := hK (x, y, fun m => ⟨_, hw m⟩)
    push_cast
    omega
  · dsimp only at hB'
    push_cast
    omega

/-- **One bound for all small free pairs.**  For a valid diagram and an index `N` one bound serves
the multiplicities of all classes without negative ones and of index at most `N` of the diagrams
with a small free pair. -/
theorem exists_free_multiplicity_bound (hP : P.IsValid comp) (N : ℤ) :
    ∃ L : ℕ, ∀ (c : BoundaryCoordinates P.D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
      (τ l : ℝ) (h : IsFreeScale τ l) (_ : 0 < τ)
      (x' y' : (freePairData hc hdis h).addPair.Generator)
      (φ : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
        (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x'.1 y'.1)
      (f : P.D.Surface → ℤ) (μ : ℤ),
      IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) φ f →
      IsMaslovIndex (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) φ μ → μ ≤ N →
      (∀ p ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper), 0 ≤ f p) →
      ∀ p ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper), f p ≤ (L : ℤ) := by
  obtain ⟨K, hK⟩ := hP.exists_shifted_index_bound (N + 1)
  refine ⟨(N + 1).toNat + 2 * K + 1, fun c hc hdis τ l h hτ x' y' φ' f μ' hf hμ' hN hnn => ?_⟩
  obtain ⟨⟨x, a⟩, rfl⟩ := (freeGenerators hc hdis h).surjective x'
  obtain ⟨⟨y, b⟩, rfl⟩ := (freeGenerators hc hdis h).surjective y'
  set F := (freePairData hc hdis h).addPair
  obtain ⟨φ, g, e, v, hg, -, hv, hd⟩ := exists_class_of_free hc hdis h hτ hf
  obtain ⟨hout, hcen, hin⟩ := freeDomain_values hc hdis h hτ hg e v
  obtain ⟨hev, -⟩ := eventually_and_hasCorners_of_isDomain hg
  have hfd : EqOn f (freeDomain c τ l (fun p => g p + e) v)
      (offCurves (range ∘ F.lower) (range ∘ F.upper)) := fun p hp =>
    (hd p hp _).1 ((hf p hp _).2 rfl)
  have hv0 : ∀ i, 0 ≤ v i := fun i => by
    obtain ⟨x₀, hx₀, hx₀'⟩ := freeRegion_mem_regions hc hdis h hτ i
    have hm : x₀ ∈ freeRegion c τ l i := hx₀' ▸ mem_connectedComponentIn hx₀
    rw [← hin i x₀ hm, ← hfd hx₀]
    exact hnn _ hx₀
  -- the value outside both circles in the coordinate
  obtain ⟨⟨hl5, hu5⟩, hb5⟩ := five_outside h hτ
  have hc0 : 0 ≤ g (c.point 0) + e := by
    have h5 := (freePoint_notMem_iff hc hdis h hτ hb5).2 ⟨hl5.ne', hu5.ne'⟩
    have hn5 : ∀ i, freePoint c l 5 ∉ freeRegion c τ l i := by
      rintro i ⟨e', he', hee⟩
      obtain rfl := (isDisc_freePoint hc h.pos).injOn
        (freePiece_subset_scaled h hτ i he') hb5 hee
      obtain ⟨u, u'⟩ := he'
      fin_cases i <;> simp [freeSign] at u u' <;> linarith
    rw [← hcen _ (freePoint_mem_source hc h hb5) hn5, ← hfd h5]
    exact hnn _ h5
  have hold : ∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), 0 ≤ g p + e := fun p hp => by
    by_cases hs : p ∈ (c.coord 0).source
    · rwa [apply_eq_centre hc hdis hev hs]
    · have hp' := mem_offCurves_of_notMem_source hc hdis h hp hs
      rw [← hout p hs, ← hfd hp']
      exact hnn _ hp'
  obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex P.D.isCurveFamily_lower
    P.D.isCurveFamily_upper P.D.crosses φ).exists
  have hI := isMaslovIndex_free hc hdis h hτ hg hv hd hμ hμ'
  rw [P.k_eq] at hI
  have hab : (a.toNat : ℤ) ≤ 1 ∧ (b.toNat : ℤ) ≤ 1 := by cases a <;> cases b <;> simp
  have hv00 := hv0 0
  obtain ⟨hgK, hμK⟩ := hK x y φ g e μ hg hμ (by omega) hold
  have hgc := hgK _ (source_subset_offCurves hdis (c.point_mem 0))
  intro p hp
  rw [hfd hp]
  by_cases hs : p ∈ (c.coord 0).source
  · by_cases hr : ∃ i, p ∈ freeRegion c τ l i
    · obtain ⟨i, hi⟩ := hr
      rw [hin i p hi]
      have h1 := hv0 1
      have h2 := hv0 2
      push_cast
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    · rw [hcen p hs fun i hi => hr ⟨i, hi⟩]
      push_cast
      omega
  · rw [hout p hs]
    have := hgK p ((freePairData hc hdis h).offCurves_subset hp)
    push_cast
    omega

end FloerAnalysis.Link

end
