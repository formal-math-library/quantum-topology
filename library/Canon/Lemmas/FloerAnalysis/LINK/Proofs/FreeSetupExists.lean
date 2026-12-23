/-
Good paths that are the complex structure near the ends, with a place for a free pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeNeckModel
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Continuation
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.RegularPoint
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ModelSetup
import Canon.Lemmas.FloerAnalysis.TR.Proofs.EdgeRegularity
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate

/-!
# The place of a free pair exists

Some good path of every choice of data is the complex structure near the ends of the interval.
For a good path of a valid diagram the non-constant discs of index at most one form finitely many
orbits, so near a marked point of the region of a further point almost every point is crossed by
them transversally, in finitely many tuples of distinct points, as often as their multiplicity
there.  Such a point with a small coordinate is a place for a free pair.

## Main results

* `FloerAnalysis.Link.exists_isGood_eq_I_edge`: the paths.
* `FloerAnalysis.Link.nonempty_freeSetup`: the place.
* `FloerAnalysis.Link.exists_freeSetup`: every valid diagram has some, for all data.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k}

/-- **Good paths that are the complex structure near the ends** exist for all data. -/
theorem exists_isGood_eq_I_edge (A : AnalyticData P.D) :
    ∃ J : P.Path, LinkPointed.IsGood P A J ∧
      ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0 ⊔ 𝓝[Icc (0 : ℝ) 1] 1,
        ∀ (x : SymmetricProductSpace P.D.Surface P.D.d) (v : Fin P.D.d → ℂ),
          J s x v = Complex.I • v := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨⟨J, hJS⟩, hreg⟩ := TR.exists_regular_path_eq_I_on A hp ENNReal.ofNat_ne_top
    (TR.hasDiscIndex_of_smooth hp ENNReal.ofNat_ne_top (TR.hasSmoothDiscs A))
    (S := Iic (1 / 4) ∪ Ici (3 / 4)) (isClosed_Iic.union isClosed_Ici) (by norm_num)
  refine ⟨J.1, ⟨J.2, fun x y φ u hu ⟨z, hz⟩ => ?_⟩, eventually_sup.2 ⟨?_, ?_⟩⟩
  · obtain ⟨hd, -⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
    exact hreg x y u hd ⟨z, ⟨-Complex.I, by simp⟩, fun h => hz (h.trans (hd.1.1 _ rfl))⟩
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with s hs hs'
    exact hJS s hs (Or.inl hs')
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (show (3 : ℝ) / 4 < 1 by norm_num))] with s hs hs'
    exact hJS s hs (Or.inr hs')

variable {A : AnalyticData P.D} {J : P.Path}

/-- **The place of a free pair.**  At a good path that is the complex structure near the ends some
point in the region of each further point, with a small coordinate, has finitely many crossing
tuples of distinct points, met by the discs as often as their multiplicity. -/
theorem nonempty_freeSetup (hP : P.IsValid comp) (hJ : LinkPointed.IsGood P A J)
    (hedge : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0 ⊔ 𝓝[Icc (0 : ℝ) 1] 1,
      ∀ (x : SymmetricProductSpace P.D.Surface P.D.d) (v : Fin P.D.d → ℂ),
        J s x v = Complex.I • v) (j₀ : Fin k) :
    Nonempty (FreeSetup P A J j₀) := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h23 : (2 : ℝ≥0∞) < 3 := by norm_num
  have := SmoothEmbedding.isManifold_real P.D.Surface
  have : LocallyConnectedSpace P.D.Surface := ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
  obtain ⟨-, ⟨hBf, hBoff, hV, hdiag, hdiv, hdisj, -⟩, -⟩ := A.exists_isNearlySymmetric
  set α := range ∘ P.D.lower
  set β := range ∘ P.D.upper
  -- the finitely many orbits and their representatives
  let Orb := Σ x : P.D.Generator, Σ y : P.D.Generator,
    MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk α β J x.1 y.1
  have : Finite P.D.Generator := P.D.finite_generator
  have := hJ.finite_indexOneDiscs hP
  have : Finite Orb := inferInstance
  choose rep hrep horb using fun O : Orb => O.2.2.2.2
  have hhol : ∀ O, Bubble.IsHolomorphicIn A.nearDiagonal (rep O) := fun O =>
    .of_mem_moduliSpace (fun s hs => hJ.1.2.1 s hs) (hrep O)
  have hmoff : ∀ q ∈ A.marked, (∀ i, q ∉ α i) ∧ ∀ i, q ∉ β i := fun q hq =>
    ⟨fun i hi => disjoint_left.1 hBoff hq (mem_iUnion.2 ⟨i, Or.inl hi⟩),
      fun i hi => disjoint_left.1 hBoff hq (mem_iUnion.2 ⟨i, Or.inr hi⟩)⟩
  set bad : Set P.D.Surface := (⋃ O, ⋃ ζ ∈ {ζ ∈ ball (0 : ℂ) 1 |
      ¬ (points (diskExtension (rep O) ζ)).Nodup}, {q | q ∈ points (diskExtension (rep O) ζ)}) ∪
    ⋃ O, ⋃ b ∈ A.marked, ⋃ ξ ∈ {ξ ∈ range (rep O) | b ∈ points ξ}, {q | q ∈ points ξ}
  have hbadf : bad.Finite := (finite_iUnion fun O => (finite_diagonalPreimage hV hdiag
    (fun s hs => hJ.1.2.1 s hs) (A.disjoint_closure.mono_left subset_closure)
    (hrep O)).biUnion fun ζ _ => Multiset.finite_toSet _).union
    (finite_iUnion fun O => hBf.biUnion fun b hb => (Stab.finite_crossing_tuples hV (hmoff b hb).1
      (hmoff b hb).2 (fun t ⟨j, hj⟩ => hdiv ⟨t, ⟨j, hj ▸ hb⟩, rfl⟩) (hrep O).2.1
      (hhol O)).1.biUnion fun ξ _ => Multiset.finite_toSet _)
  set F : Set P.D.Surface := bad ∪ (range P.D.w ∪ range P.z ∪ A.marked)
  have hFf : F.Finite := hbadf.union (((finite_range _).union (finite_range _)).union hBf)
  -- the open set about a marked point of the region
  have hoffeq : offCurves α β = (⋃ i, α i ∪ β i)ᶜ := by
    ext q
    simp [offCurves, curveUnion, forall_and]
  have hz₀ : P.z j₀ ∈ (⋃ i, α i ∪ β i)ᶜ := hoffeq ▸ hP.z_mem_offCurves j₀
  obtain ⟨b₀, hb₀, hb₀C⟩ := A.meetsEveryRegion (P.z j₀) hz₀
  rw [← hoffeq] at hb₀C
  obtain ⟨W, hWo, hbW, hWV⟩ := Stab.exists_isOpen_divisor_subset hV (w := b₀)
    fun t ⟨j, hj⟩ => hdiv ⟨t, ⟨j, hj ▸ hb₀⟩, rfl⟩
  have hoffo : IsOpen (offCurves α β) :=
    isOpen_offCurves (fun i => (P.D.isClosed_circles i).1) fun i => (P.D.isClosed_circles i).2
  set C := connectedComponentIn (offCurves α β) (P.z j₀)
  have hCW : IsOpen (W ∩ C) := hWo.inter hoffo.connectedComponentIn
  set e := chartAt ℂ b₀
  have hinf : (W ∩ C).Infinite := ((infinite_of_mem_nhds (e b₀)
      ((e.isOpen_image_of_subset_source (e.open_source.inter hCW) inter_subset_left).mem_nhds
        (mem_image_of_mem e ⟨mem_chart_source ℂ _, hbW, hb₀C⟩))).of_image e).mono
    inter_subset_right
  have hGne : ((W ∩ C) ∩ Fᶜ).Nonempty := (hinf.sdiff hFf).nonempty
  obtain ⟨p, ⟨⟨hpW, hpC⟩, hpF⟩, hreg⟩ := Bubble.exists_mem_forall_regular hV hdiag
    (hCW.inter hFf.isClosed.isOpen_compl) hGne (u := rep) (fun O z hz => by
      have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      refine nodup_points_of_notMem hdiag fun hzV =>
        disjoint_left.1 (A.disjoint_closure.mono_left subset_closure) hzV ?_
      rw [diskExtension, dif_pos hzb]
      rcases le_total 0 z.re with hre | hre
      · exact Or.inl ((hrep O).2.1.2.2.1 ⟨z, hzb⟩ hz hre)
      · exact Or.inr ((hrep O).2.1.2.2.2 ⟨z, hzb⟩ hz hre)) hhol
  simp only [F, mem_compl_iff, mem_union, not_or] at hpF
  obtain ⟨hpbad, ⟨hpw, hpz⟩, hpm⟩ := hpF
  have hpoff : p ∈ offCurves α β := connectedComponentIn_subset _ _ hpC
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hpoff
  have hpV : ∀ t : Fin P.D.d → P.D.Surface, (∃ j, t j = p) →
      SymmetricProductSpace.mk t ∈ A.nearDiagonal := fun t ⟨j, hj⟩ =>
    hWV _ ⟨p, mem_points_mk.2 ⟨j, hj⟩, hpW⟩
  -- the crossing tuples
  have hcr := fun O : Orb =>
    Stab.finite_crossing_tuples hV hpa hpb hpV (hrep O).2.1 (hhol O)
  set X : Set (SymmetricProductSpace P.D.Surface P.D.d) :=
    ⋃ O, {ξ ∈ range (rep O) | p ∈ points ξ}
  have hXf : X.Finite := finite_iUnion fun O => (hcr O).1
  have hXnodup : ∀ ξ ∈ X, (points ξ).Nodup := by
    rintro ξ hξ
    obtain ⟨O, hξu, hpξ⟩ := mem_iUnion.1 hξ
    obtain ⟨ζ, hζ, rfl⟩ := (hcr O).2 ξ hξu hpξ
    by_contra hnd
    exact hpbad (Or.inl (mem_iUnion.2 ⟨O, mem_biUnion ⟨hζ, hnd⟩ hpξ⟩))
  set others : Set P.D.Surface := (⋃ ξ ∈ X, {q | q ∈ points ξ}) \ {p}
  have hof : others.Finite := (hXf.biUnion fun ξ _ => Multiset.finite_toSet _).sdiff
  set G : Set P.D.Surface := others ∪ (range P.D.w ∪ range P.z ∪ A.marked)
  have hGf : G.Finite := hof.union (((finite_range _).union (finite_range _)).union hBf)
  obtain ⟨c, hcp, hc, hcO⟩ := Stab.exists_coordinates (hCW.inter hGf.isClosed.isOpen_compl)
    (show p ∈ (W ∩ C) ∩ Gᶜ from ⟨⟨hpW, hpC⟩, by simp [G, others, hpw, hpz, hpm]⟩)
  refine ⟨{
    coord := c
    crossings := hXf.toFinset
    target := hc
    good := hJ
    eq_I_edge := hedge
    disjoint := disjoint_left.2 fun q hq h => ?_
    notMem := fun j _ h => (hcO h).2 (Or.inr (Or.inl (Or.inr ⟨j, rfl⟩)))
    disjoint_marked := disjoint_left.2 fun q hq h => (hcO hq).2 (Or.inr (Or.inr h))
    source_subset := fun q hq => (hcO hq).1.2
    mem_nearDiagonal := fun x ⟨q, hqx, hq⟩ => hWV x ⟨q, hqx, (hcO hq).1.1⟩
    points_crossing := fun ξ hξ => ?_
    notMem_marked := fun ξ hξ q hq _ hqB => ?_
    mem_crossings := fun x y φ μ n hμ hμ1 hn u hu hne => ?_ }⟩
  · rcases h with (h | h) | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (notMem_of_mem_offCurves (connectedComponentIn_subset _ _ (hcO hq).1.2)).1 i hi
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (notMem_of_mem_offCurves (connectedComponentIn_subset _ _ (hcO hq).1.2)).2 i hi
    · exact (hcO hq).2 (Or.inr (Or.inl (Or.inl h)))
  · rw [hXf.mem_toFinset] at hξ
    obtain ⟨O, -, hpξ⟩ := mem_iUnion.1 hξ
    rw [hcp]
    refine ⟨hpξ, hXnodup ξ hξ, fun q hq hqc => ?_⟩
    by_contra hqp
    exact (hcO hqc).2 (Or.inl ⟨mem_biUnion hξ hq, hqp⟩)
  · obtain ⟨O, hξu, hpξ⟩ := mem_iUnion.1 (hXf.mem_toFinset.1 hξ)
    exact hpbad (Or.inr (mem_iUnion.2 ⟨O, mem_biUnion hqB (mem_biUnion ⟨hξu, hq⟩ hpξ)⟩))
  · rw [hcp] at hn ⊢
    obtain rfl : μ = 1 := le_antisymm hμ1
      (A.one_le_index_of_isMinusRegular h23 ENNReal.ofNat_ne_top hJ.1 hJ.2 x y φ u hu hne μ hμ)
    set O : Orb := ⟨x, y, ⟨φ, hμ⟩, {v | IsTranslate u v}, u, hu, rfl⟩
    have htr : IsTranslate (rep O) u :=
      show IsTranslate (rep O) u from (horb O).subset (IsTranslate.refl u)
    refine ⟨fun z hz hpu => ?_, ?_⟩
    · have hmem : stripForm u z ∈ range (rep O) := by
        obtain ⟨c', hc', he⟩ := htr.exists_eq_comp_diskTranslation
        have hb : HeegaardFloer.stripMap (Complex.equivRealProdCLM.symm z) ∈
            closedBall (0 : ℂ) 1 := StripDisc.stripMap_mem_closedBall
          (by rw [StripDisc.re_equivRealProdCLM_symm]; exact hz.1)
        refine ⟨diskTranslation c' hc' ⟨_, hb⟩, ?_⟩
        rw [StripDisc.stripForm_eq, diskExtension, dif_pos hb]
        exact (DFunLike.congr_fun he _).symm
      exact hXf.mem_toFinset.2 (mem_iUnion.2 ⟨O, hmem, hpu⟩)
    · -- the count of the representative, moved along the time
      obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq htr
      have hcard : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}.ncard =
          {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm (rep O) z)}.ncard := by
        refine Set.ncard_congr (fun z _ => (z.1, z.2 + τ)) (fun z hz => ?_) (fun z z' _ _ h => ?_)
          fun z hz => ⟨(z.1, z.2 - τ), ?_, by simp⟩
        · have := hz.2
          rw [← hτ, NICE.stripForm_translate τ _
            (prod_mono Ioo_subset_Icc_self Subset.rfl hz.1)] at this
          exact ⟨⟨hz.1.1, mem_univ _⟩, this⟩
        · simp only [Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext h.1 h.2
        · refine ⟨⟨hz.1.1, mem_univ _⟩, ?_⟩
          rw [← hτ, NICE.stripForm_translate τ _
            (show ((z.1, z.2 - τ) : ℝ × ℝ) ∈ strip from ⟨Ioo_subset_Icc_self hz.1.1, mem_univ _⟩)]
          simpa using hz.2
      rw [hcard]
      exact le_antisymm (Bubble.finite_and_ncard_preimage_le hV hpa hpb hpV hn (hrep O).2.1
        (hrep O).2.2.1 (hhol O)).2
        (Bubble.le_ncard_preimage_of_forall_regular (show p ∈ (⋃ i, α i ∪ β i)ᶜ from hoffeq ▸ hpoff)
          (hrep O).2.1 (hrep O).2.2.1 (hreg O) hn)

/-- **Every valid diagram has places for free pairs**, for all data, at good paths that are the
complex structure near the ends. -/
theorem exists_freeSetup (hP : P.IsValid comp) (A : AnalyticData P.D) (j₀ : Fin k) :
    ∃ J : P.Path, Nonempty (FreeSetup P A J j₀) := by
  obtain ⟨J, hJ, hedge⟩ := exists_isGood_eq_I_edge A
  exact ⟨J, nonempty_freeSetup hP hJ hedge j₀⟩

end FloerAnalysis.Link

end
