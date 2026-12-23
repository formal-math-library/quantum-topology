/-
Genericity from pieces of small zeros, and what a regular piece gives.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.LocalPieces
import Canon.Lemmas.FloerAnalysis.TR.ModuliCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Pieces of small zeros

A piece lives in the space of its own model, so that regularity there needs no comparison of
models.  When every solution has near it only solutions for which regularity of a piece gives a
property, the property holds for all solutions of a generic structure.  Where the derivative is
bijective at all zeros of a compact piece the piece is finite; where it is onto, a map that is
injective on the piece and covers the solutions near one of them gives these a chart.

## Main results

* `BorderedFloer.Strips.exists_isGδ_dense_of_pieces`: genericity.
* `BorderedFloer.Strips.finite_of_bijective_fderiv`: finiteness.
* `BorderedFloer.Strips.exists_chart_of_piece`: the chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

/-- **Genericity from pieces.**  For countably many types let every solution of a type have a piece
with the three inputs of genericity such that nearby solutions are good when all of it is regular.
Then on a dense `G_δ` set of the structures split over `V` all solutions are good. -/
theorem exists_isGδ_dense_of_pieces {ι M : Type*} [Countable ι] [TopologicalSpace M]
    [SecondCountableTopology M]
    (Sol : ι → H.structuresSplitOver V → Set M) (Good : ι → H.structuresSplitOver V → M → Prop)
    (hloc : ∀ i J, ∀ u ∈ Sol i J, ∃ (W : Type) (_ : TopologicalSpace W)
      (_ : SecondCountableTopology W) (_ : RegularSpace W) (_ : T0Space W)
      (piece : H.structuresSplitOver V → Set W) (Reg : H.structuresSplitOver V → W → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ J, ∀ w ∈ piece J, ∃ Ys : Finset (DirectionOf H V), ∃ N ∈ 𝓝 w,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ w' ∈ piece J ∩ N,
          TR.IsNullSingularAt piece Reg (directionFamily J Y) w') ∧
      ∀ᶠ q : H.structuresSplitOver V × M in 𝓝 (J, u), q.2 ∈ Sol i q.1 →
        (∀ η ∈ piece q.1, Reg q.1 η) → Good i q.1 q.2) :
    ∃ G : Set (H.structuresSplitOver V),
      IsGδ G ∧ Dense G ∧ ∀ J ∈ G, ∀ i, ∀ u ∈ Sol i J, Good i J u := by
  have := baireSpace_structuresSplitOver (H := H) (V := V)
  have := secondCountableTopology_structuresSplitOver (H := H) (V := V)
  set S : ι → Set (H.structuresSplitOver V × M) := fun i => {q | q.2 ∈ Sol i q.1}
  choose W tW scW rW t0W piece Reg hcpt hreg hpert hnear using
    fun (i : ι) (q : S i) => hloc i q.1.1 q.1.2 q.2
  have hcov : ∀ i, ∃ T : Set (S i), T.Countable ∧ ∀ J, ∀ u ∈ Sol i J, ∃ q ∈ T,
      u ∈ Sol i J → (∀ η ∈ piece i q J, Reg i q J η) → Good i J u := fun i => by
    classical
    obtain ⟨t, -, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (f := fun q => if hq : q ∈ S i then
        {p | p.2 ∈ Sol i p.1 → (∀ η ∈ piece i ⟨q, hq⟩ p.1, Reg i ⟨q, hq⟩ p.1 η) →
          Good i p.1 p.2} else ∅) (s := S i)
      fun q hq => by
        rw [dif_pos hq]
        exact nhdsWithin_le_nhds (hnear i ⟨q, hq⟩)
    refine ⟨Subtype.val ⁻¹' t, htc.preimage Subtype.val_injective, fun J u hu => ?_⟩
    obtain ⟨q, hqt, hq⟩ := mem_iUnion₂.1 (ht (show (J, u) ∈ S i from hu))
    by_cases hqS : q ∈ S i
    · rw [dif_pos hqS] at hq
      exact ⟨⟨q, hqS⟩, hqt, hq⟩
    · rw [dif_neg hqS] at hq
      exact absurd hq (notMem_empty _)
  choose T hT hTcov using hcov
  have hgen : ∀ (i : ι) (q : T i), ∃ G : Set (H.structuresSplitOver V),
      IsGδ G ∧ Dense G ∧ ∀ J ∈ G, ∀ η ∈ piece i q J, Reg i q J η := fun i q => by
    obtain ⟨G, hGδ, hGd, hG⟩ := @exists_isGδ_dense_regular_structures k Z H V (W i q) (tW i q)
      (scW i q) (rW i q) (t0W i q) (fun _ : ℕ => piece i q) (Reg i q) (fun _ => hcpt i q)
      (fun _ => hreg i q) (fun _ => hpert i q)
    exact ⟨G, hGδ, hGd, fun J hJ η hη => hG J hJ 0 η hη⟩
  choose G hGδ hGd hG using hgen
  have : ∀ i, Countable (T i) := fun i => (hT i).to_subtype
  refine ⟨⋂ a : Σ i, T i, G a.1 a.2, .iInter fun a => hGδ a.1 a.2,
    dense_iInter_of_Gδ (fun a => hGδ a.1 a.2) fun a => hGd a.1 a.2, fun J hJ i u hu => ?_⟩
  obtain ⟨q, hq, hgood⟩ := hTcov i J u hu
  exact hgood hu (hG i ⟨q, hq⟩ J (mem_iInter.1 hJ ⟨i, ⟨q, hq⟩⟩))

variable {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **Finiteness.**  A compact set of zeros at each of which the derivative is bijective is
finite. -/
theorem finite_of_bijective_fderiv {U : Set W} (hU : IsOpen U) {F : W → L}
    (hF : ContDiffOn ℝ 1 F U) {K : Set W} (hK : IsCompact K) (hKU : K ⊆ U)
    (hzero : ∀ z ∈ K, F z = 0) (hbij : ∀ z ∈ K, Function.Bijective (fderiv ℝ F z)) :
    K.Finite := by
  refine hK.finite (isDiscrete_iff_discreteTopology.2
    (discreteTopology_subtype_iff.2 fun z hz => ?_))
  have hat : ContDiffAt ℝ 1 F z := hF.contDiffAt (hU.mem_nhds (hKU hz))
  let e : W ≃L[ℝ] L := .ofBijective (fderiv ℝ F z) (LinearMap.ker_eq_bot.2 (hbij z hz).1)
    (LinearMap.range_eq_top.2 (hbij z hz).2)
  have hd : HasStrictFDerivAt F (e : W →L[ℝ] L) z := by
    convert hat.hasStrictFDerivAt one_ne_zero using 1
    exact ContinuousLinearMap.ext fun _ => rfl
  rw [← disjoint_iff]
  refine disjoint_principal_right.2 (mem_nhdsWithin.2 ?_)
  obtain ⟨O, hO, hOz, hinj⟩ : ∃ O, IsOpen O ∧ z ∈ O ∧ InjOn F O :=
    ⟨(hd.toOpenPartialHomeomorph F).source, (hd.toOpenPartialHomeomorph F).open_source,
      hd.mem_toOpenPartialHomeomorph_source, by
        simpa [hd.toOpenPartialHomeomorph_coe] using (hd.toOpenPartialHomeomorph F).injOn⟩
  exact ⟨O, hO, hOz, fun y hy hyK => hy.2
    (hinj hy.1 hOz ((hzero y hyK).trans (hzero z hz).symm))⟩

/-- **The chart of a piece.**  Let `Φ` be injective and continuous on a compact piece `K` of zeros,
let the zeros near `η₀` be in the piece with values in `S` and let the members of `S` near `Φ η₀`
be values on the piece.  If the derivative at `η₀` is onto with an `n`-dimensional kernel, then
`S` has a chart in `ℝ^n` there. -/
theorem exists_chart_of_piece {M : Type*} [TopologicalSpace M] [T2Space M] {U : Set W}
    (hU : IsOpen U) {F : W → L} {r : WithTop ℕ∞} (hr : r ≠ 0) (hF : ContDiffOn ℝ r F U)
    {K : Set W} (hK : IsCompact K) (hzero : ∀ η ∈ K, F η = 0) {Φ : W → M}
    (hΦ : ContinuousOn Φ K) (hinj : InjOn Φ K) {η₀ : W} (hη₀ : η₀ ∈ U) (hη₀K : η₀ ∈ K)
    {S : Set M} (hzeros : ∀ᶠ η in 𝓝 η₀, F η = 0 → η ∈ K ∧ Φ η ∈ S)
    (hnear : ∀ᶠ w in 𝓝 (Φ η₀), w ∈ S → w ∈ Φ '' K) (hw₀ : Φ η₀ ∈ S)
    (hsurj : Function.Surjective (fderiv ℝ F η₀))
    [FiniteDimensional ℝ (fderiv ℝ F η₀).ker] {n : ℕ}
    (hn : Module.finrank ℝ (fderiv ℝ F η₀).ker = n) :
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin n)), ⟨Φ η₀, hw₀⟩ ∈ e.source := by
  classical
  obtain ⟨O, hOsub, hO, hO0⟩ := eventually_nhds_iff.1 hzeros
  obtain ⟨N, hNsub, hN, hN0⟩ := eventually_nhds_iff.1 hnear
  -- the values off the neighbourhood stay away
  have hbad : IsClosed (Φ '' (K \ O)) :=
    ((hK.diff hO).image_of_continuousOn (hΦ.mono sdiff_subset)).isClosed
  have hw0 : Φ η₀ ∉ Φ '' (K \ O) := fun ⟨η, hη, he⟩ =>
    hη.2 ((hinj hη.1 hη₀K he) ▸ hO0)
  set U' := U ∩ O
  let T := {z // z ∈ U' ∧ F z = 0}
  set V₀ : Set S := {w | (w : M) ∈ N ∧ (w : M) ∉ Φ '' (K \ O) ∧ (w : M) ∉ Φ '' (K \ U)}
  have hUc : IsClosed (Φ '' (K \ U)) :=
    ((hK.diff hU).image_of_continuousOn (hΦ.mono sdiff_subset)).isClosed
  have hV₀ : IsOpen V₀ :=
    (hN.inter (hbad.isOpen_compl.inter hUc.isOpen_compl)).preimage continuous_subtype_val
  have hpre : ∀ w ∈ V₀, ∃ z : T, z.1 ∈ K ∧ Φ z.1 = (w : M) := fun w hw => by
    obtain ⟨η, hη, he⟩ := hNsub _ hw.1 w.2
    have h1 : η ∈ O := by_contra fun h => hw.2.1 ⟨η, ⟨hη, h⟩, he⟩
    have h2 : η ∈ U := by_contra fun h => hw.2.2 ⟨η, ⟨hη, h⟩, he⟩
    exact ⟨⟨η, ⟨h2, h1⟩, hzero η hη⟩, hη, he⟩
  choose g hgK hgΦ using hpre
  have hTK : ∀ z : T, z.1 ∈ K ∧ Φ z.1 ∈ S := fun z => hOsub _ z.2.1.2 z.2.2
  let z₀ : T := ⟨η₀, ⟨hη₀, hO0⟩, hzero η₀ hη₀K⟩
  let f : T → S := fun z => ⟨Φ z.1, (hTK z).2⟩
  have hf : Continuous f :=
    (hΦ.comp_continuous continuous_subtype_val fun z => (hTK z).1).subtype_mk _
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let q : K → M := fun z => Φ z.1
  have hq : IsEmbedding q :=
    ((hΦ.comp_continuous continuous_subtype_val fun z => z.2).isClosedEmbedding
      fun a b h => Subtype.ext (hinj a.2 b.2 h)).isEmbedding
  let g' : V₀ → T := fun w => g w.1 w.2
  have hg : Continuous g' := by
    have h1 : Continuous fun w : V₀ => (⟨(g w.1 w.2).1, hgK w.1 w.2⟩ : K) :=
      hq.isInducing.continuous_iff.2 (by
        convert continuous_subtype_val.comp continuous_subtype_val using 1
        exact funext fun w => hgΦ w.1 w.2)
    have h2 : Continuous fun w : V₀ => (g w.1 w.2).1 := by
      simpa [Function.comp_def] using Continuous.comp (continuous_subtype_val (p := (· ∈ K))) h1
    exact h2.subtype_mk fun w => (g w.1 w.2).2
  have hfg : ∀ w (hw : w ∈ V₀), f (g w hw) = w := fun w hw => Subtype.ext (hgΦ w hw)
  have hgf : ∀ z (hz : f z ∈ V₀), g (f z) hz = z := fun z hz =>
    Subtype.ext (hinj (hgK _ hz) (hTK z).1 (hgΦ _ hz))
  have hwV : f z₀ ∈ V₀ := ⟨hN0, hw0, fun ⟨η, hη, he⟩ =>
    hη.2 ((hinj hη.1 hη₀K he) ▸ hη₀)⟩
  let h : V₀ ≃ₜ (f ⁻¹' V₀ : Set T) :=
    { toFun := fun w => ⟨g' w, show f (g w.1 w.2) ∈ V₀ by rw [hfg w.1 w.2]; exact w.2⟩
      invFun := fun z => ⟨f z.1, z.2⟩
      left_inv := fun w => Subtype.ext (hfg w.1 w.2)
      right_inv := fun z => Subtype.ext (hgf z.1 z.2)
      continuous_toFun := hg.subtype_mk _
      continuous_invFun := (hf.comp continuous_subtype_val).subtype_mk _ }
  have : Nonempty V₀ := ⟨⟨_, hwV⟩⟩
  have hemb : IsOpenEmbedding fun w : V₀ => (h w : T) :=
    (hV₀.preimage hf).isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
  let ψ := hemb.toOpenPartialHomeomorph _
  let θ : OpenPartialHomeomorph S T :=
    ((⟨V₀, hV₀⟩ : TopologicalSpace.Opens S).openPartialHomeomorphSubtypeCoe this).symm.trans ψ
  have hθs : (⟨Φ η₀, hw₀⟩ : S) ∈ θ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨by simpa using hwV, by simp [ψ]⟩
  have hθ : (θ ⟨Φ η₀, hw₀⟩).1 = η₀ := by
    have h1 : ((⟨V₀, hV₀⟩ : TopologicalSpace.Opens S).openPartialHomeomorphSubtypeCoe this).symm
        (f z₀) = (⟨f z₀, hwV⟩ : V₀) := by
      apply Subtype.ext
      exact ((⟨V₀, hV₀⟩ : TopologicalSpace.Opens S).openPartialHomeomorphSubtypeCoe this).right_inv
        (by simpa using hwV)
    show (ψ (((⟨V₀, hV₀⟩ : TopologicalSpace.Opens S).openPartialHomeomorphSubtypeCoe this).symm
      (f z₀))).1 = η₀
    rw [h1]
    exact congrArg Subtype.val (hgf z₀ hwV)
  have : FiniteDimensional ℝ (fderiv ℝ F (θ ⟨Φ η₀, hw₀⟩).1).ker := by rw [hθ]; infer_instance
  exact exists_chart_of_zeroSet hr (hU.inter hO) (hF.mono inter_subset_left) θ hθs
    (by rw [hθ]; exact hsurj) (n := n) (by rw [hθ]; exact hn)

end BorderedFloer.Strips
