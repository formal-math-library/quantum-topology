/-
The classes of the curves of a bordered diagram and their indices.
-/
import Canon.Lemmas.BorderedFloer.Boundedness.PositiveDomains
import Canon.Lemmas.BorderedFloer.CurveImage.Holomorphic
import Canon.Lemmas.BorderedFloer.CurveImage.Translation
import Canon.Lemmas.BorderedFloer.SectorPoint
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift

/-!
# Classes of curves

A class is given by multiplicities off the curves, and the image of a curve determines it.  The
embedded index of a class only sees these multiplicities, and it adds up when two curves follow
one another.

## Main results

* `BorderedFloer.eqOn_of_mem_moduliSpace`: a point of a moduli space determines the class.
* `BorderedFloer.embeddedIndex_congr`: the index only sees the class.
* `BorderedFloer.embeddedIndex_add_of_jumps`: the index of a juxtaposition.
* `BorderedFloer.embeddedIndex_add`: the index of two stories.
-/

open scoped Manifold Real Topology
open Set HeegaardFloer

noncomputable section

namespace BorderedFloer

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Two domains of one map agree off the curves. -/
theorem eqOn_of_isDomain {X : Type} {u : X → H.Surface} {n n' : H.Surface → ℤ}
    (hn : H.IsDomain u n) (hn' : H.IsDomain u n') : EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ := by
  intro a ha
  obtain ⟨hc, B, hB, hnB⟩ := hn
  obtain ⟨hc', B', hB', hnB'⟩ := hn'
  obtain ⟨b, hb, hbB⟩ := DomainCorners.exists_mem_component ha (hB.union hB')
  have hb' : b ∉ H.alphaSet ∪ H.betaSet := connectedComponentIn_subset _ _ hb
  rw [← hc a ha b hb, ← hc' a ha b hb,
    hnB b fun h => h.elim hb' fun h => hbB (.inl h),
    hnB' b fun h => h.elim hb' fun h => hbB (.inr h)]

variable {J : H.StructureFamily} {x y : H.Generator} {n n' : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **A point of a moduli space determines the class.** -/
theorem eqOn_of_mem_moduliSpace {O : Set (Set (H.Surface × ℂ))}
    (h : O ∈ H.imageModuliSpace J x y n ρs) (h' : O ∈ H.imageModuliSpace J x y n' ρs) :
    EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ := by
  obtain ⟨C, hC, rfl⟩ := h
  obtain ⟨C', hC', he⟩ := h'
  have hmem : C' ∈ H.translates C := he ▸ ⟨0, by simp⟩
  obtain ⟨r, hr⟩ := hmem
  have hC'' : C' ∈ H.curves J x y n ρs := hr ▸ image_translate_mem_curves hC r
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, rfl⟩ := hC''
  exact eqOn_of_isDomain hn ((hc.image_mem_curves_iff n').1 hC')

/-- Membership in a moduli space only depends on the class. -/
theorem moduliSpace_congr (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n' b = n' a)
    (h : EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ) :
    H.imageModuliSpace J x y n ρs ⊆ H.imageModuliSpace J x y n' ρs := by
  rintro _ ⟨C, ⟨X, _, _, Pm, Pp, E, u, v, hc, ⟨-, B, hB, hnB⟩, rfl⟩, rfl⟩
  exact ⟨_, ⟨X, _, _, Pm, Pp, E, u, v, hc, ⟨hn, B, hB, fun a ha => by
    rw [← h fun e => ha (.inl e), hnB a ha]⟩, rfl⟩, rfl⟩

/-- The points off the curves in the two notations. -/
theorem offCurves_eq : FloerAnalysis.offCurves (fun _ : Fin 1 => H.alphaSet)
    (fun _ : Fin 1 => H.betaSet) = (H.alphaSet ∪ H.betaSet)ᶜ := by
  simp [FloerAnalysis.offCurves, FloerAnalysis.curveUnion, iUnion_const]

/-- **The index only sees the class.** -/
theorem embeddedIndex_congr (h : EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ) :
    H.embeddedIndex x y n ρs = H.embeddedIndex x y n' ρs := by
  have h' := h
  rw [← offCurves_eq] at h'
  simp only [embeddedIndex, AnalyticBorderedDiagram.eulerMeasure,
    FloerAnalysis.eulerMeasure_congr h', FloerAnalysis.pointMeasureAt_congr h',
    h (H.sectorPoint_notMem _)]

/-- The regions of a diagram are finitely many. -/
theorem finite_regions : (FloerAnalysis.regions (fun _ : Fin 1 => H.alphaSet)
    (fun _ : Fin 1 => H.betaSet)).Finite := by
  obtain ⟨B, hB, -, hmeet⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H
  refine (hB.image (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ)).subset ?_
  rw [FloerAnalysis.regions, offCurves_eq]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨z, hz, hzc⟩ := hmeet a ha
  exact ⟨z, hz, (connectedComponentIn_eq hzc).symm⟩

/-- The Euler measure adds. -/
theorem eulerMeasure_add (n n' : H.Surface → ℤ) :
    H.eulerMeasure (n + n') = H.eulerMeasure n + H.eulerMeasure n' := by
  have hval : ∀ R, FloerAnalysis.regionValue (n + n') R =
      FloerAnalysis.regionValue n R + FloerAnalysis.regionValue n' R := fun R => by
    unfold FloerAnalysis.regionValue
    split_ifs <;> simp
  simp only [AnalyticBorderedDiagram.eulerMeasure, FloerAnalysis.eulerMeasure, hval, Int.cast_add,
    add_mul, Pi.add_apply, Finset.sum_add_distrib]
  rw [finsum_mem_add_distrib finite_regions]
  ring

/-- Four times the point measure at a crossing is a quadrant sum. -/
theorem hasQuadrantSum_pointMeasureAt {p : H.Surface} {m : ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hm : H.HasQuadrantSum n p m) :
    (m : ℚ) = 4 * FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n p := by
  have hA : FloerAnalysis.curveUnion (fun _ : Fin 1 => H.alphaSet) = H.alphaSet := iUnion_const _
  have hB : FloerAnalysis.curveUnion (fun _ : Fin 1 => H.betaSet) = H.betaSet := iUnion_const _
  have hex : FloerAnalysis.IsCrossing (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) p := by
    obtain ⟨c, hc, -⟩ := hm
    exact ⟨c, by rwa [hA, hB]⟩
  have hch : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet p (Classical.choose hex) := by
    have h := Classical.choose_spec hex
    generalize Classical.choose hex = c at h ⊢
    rwa [hA, hB] at h
  rw [FloerAnalysis.pointMeasureAt, dif_pos hex, IndexAdditivity.hasQuadrantSum_eq hn hm hch]
  push_cast
  simp only [FloerAnalysis.crossingChart]
  ring

/-- Four times the point measures over a generator add up to the quadrant sums. -/
theorem finsum_pointMeasureAt {f m : H.Surface → ℤ}
    (hf : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, f b = f a)
    (z : H.Generator) (hm : ∀ a ∈ z.1, H.HasQuadrantSum f a (m a)) :
    (∑ᶠ a ∈ z.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) f a) = ((∑ᶠ a ∈ z.1, m a : ℤ) : ℚ) / 4 := by
  have hfin : z.1.Finite :=
    (finite_crossings H).subset fun a ha => ⟨(z.2.1 ha).1.1, (z.2.1 ha).2⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hasQuadrantSum_pointMeasureAt hf (hm a ((Set.Finite.mem_toFinset hfin).1 ha))]
  ring

/-- **The index of a juxtaposition.**  If `n` runs from `x` to `w` and `n'` from `w` to `y`, with
the corners and the chord numbers of two sequences of up chords at the puncture, the index of the
sum and of the sequence of all chords is the sum of the two indices. -/
theorem embeddedIndex_add_of_jumps {w : H.Generator}
    {σs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hn' : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n' b = n' a)
    (hρ : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2) (hσ : ∀ σ ∈ σs, ∀ c ∈ σ, c.1 < c.2)
    (hnc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      n (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        EastInfinity.chordCount H ρs t)
    (hnc' : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      n' (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        EastInfinity.chordCount H σs t)
    (hx : IndexAdditivity.HasCornerJumps n x w) (hy : IndexAdditivity.HasCornerJumps n' w y) :
    H.embeddedIndex x y (n + n') (ρs ++ σs) =
      H.embeddedIndex x w n ρs + H.embeddedIndex w y n' σs := by
  classical
  choose! mf hmf using fun p (hq : p ∈ H.alphaSet ∩ H.betaSet) =>
    IndexAdditivity.exists_hasQuadrantSum hx hq
  choose! mg hmg using fun p (hq : p ∈ H.alphaSet ∩ H.betaSet) =>
    IndexAdditivity.exists_hasQuadrantSum hy hq
  have hm : ∀ p ∈ H.alphaSet ∩ H.betaSet, H.HasQuadrantSum (n + n') p (mf p + mg p) :=
    fun p hq => IndexAdditivity.hasQuadrantSum_add hn hn' (hmf p hq) (hmg p hq)
  have key := IndexAdditivity.index_add hn hn' hρ hσ hnc hnc' hx hy hmf hmg hm
  have hgen : ∀ z : H.Generator, ∀ a ∈ z.1, a ∈ H.alphaSet ∩ H.betaSet :=
    fun z a ha => ⟨(z.2.1 ha).1.1, (z.2.1 ha).2⟩
  have hnn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, (n + n') b = (n + n') a :=
    fun a ha b hb => by simp [hn a ha b hb, hn' a ha b hb]
  simp only [embeddedIndex, eulerMeasure_add, List.length_append,
    finsum_pointMeasureAt hn _ fun a ha => hmf a (hgen _ a ha),
    finsum_pointMeasureAt hn' _ fun a ha => hmg a (hgen _ a ha),
    finsum_pointMeasureAt hnn _ fun a ha => hm a (hgen _ a ha)]
  have key' := congrArg (fun z : ℤ => (z : ℚ)) key
  push_cast at key' ⊢
  linarith

/-- **The index of two stories.**  If a curve from `x` to `w` is followed by one from `w` to `y`,
the index of the sum of the classes and of the sequence of all chords is the sum of the two
indices. -/
theorem embeddedIndex_add {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {w : H.Generator} {σs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {C C' : Set (H.Surface × ℂ)} (hC : C ∈ H.curves J x w n ρs)
    (hC' : C' ∈ H.curves J w y n' σs) :
    H.embeddedIndex x y (n + n') (ρs ++ σs) =
      H.embeddedIndex x w n ρs + H.embeddedIndex w y n' σs := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, -⟩ := hC
  obtain ⟨X', _, _, Pm', Pp', E', u', v', hc', hn', -⟩ := hC'
  have hup : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
      {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
      {u : X → H.Surface} {v : X → ℂ}, H.IsEmbeddedCurve J x y ρs Pm Pp E u v →
        ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2 := by
    intro X _ _ x y ρs Pm Pp E u v h ρ hρ c hc
    obtain ⟨t, lab, -, hlab, hlab'⟩ := h.chords
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show ((⟨i, hi⟩ : Fin ρs.length), c) ∈ _ from hc)
    simpa [hq] using (hlab' q).2.1
  have hp := Boundedness.isPositiveDomain_of_isCurve hc hJ hn
  have hp' := Boundedness.isPositiveDomain_of_isCurve hc' hJ hn'
  have hsplit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w :=
    fun s hs a ha z => (hJ.2 s hs).2 a ha z
  exact embeddedIndex_add_of_jumps hn.1 hn'.1 (hup hc) (hup hc')
    (fun s hs t ht hoff => EastInfinity.domain_eq_chordCount hc hV hsplit hn hs ht hoff)
    (fun s hs t ht hoff => EastInfinity.domain_eq_chordCount hc' hV hsplit hn' hs ht hoff)
    hp.corners hp'.corners

end BorderedFloer
