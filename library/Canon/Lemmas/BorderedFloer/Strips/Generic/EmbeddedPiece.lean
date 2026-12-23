/-
The piece of a model that gives charts of a space of curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.StratumPiece

/-!
# The piece of a model with a chart

In a model at a solution let the equation have, in the sections, a Fredholm derivative, let
directions of perturbation complete it, and let the small zeros map continuously and injectively
onto the solutions nearby, for all nearby structures.  Then a piece of those zeros, where all of it
is regular, gives the nearby solutions a chart in the space of dimension the index plus the number
of parameters.

## Main results

* `BorderedFloer.Strips.CurveModel.exists_piece_of_lifts`: the piece, for a property that follows
  from the chart and from the lifting of nearby solutions to zeros near a regular one.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace BorderedFloer.Strips

/-- **Lifts.**  A value on a piece of zeros with values injective on each member has near it only
values of zeros near its own, when the solutions nearby are values of the pieces. -/
private theorem eventually_exists_lift {𝒥 W M : Type*} [TopologicalSpace 𝒥]
    [FirstCountableTopology 𝒥] [PseudoMetricSpace W] [TopologicalSpace M]
    [FirstCountableTopology M] [T2Space M] {piece : 𝒥 → Set W}
    (hcpt : TR.IsSeqCompactFamily piece) {Φ : W → M} {O : Set W} (hΦ : ContinuousOn Φ O)
    (hO : ∀ J, piece J ⊆ O) {Sol : 𝒥 → Set M} {K : 𝒥} (hinj : InjOn Φ (piece K)) {η : W}
    (hη : η ∈ piece K)
    (hcover : ∀ᶠ q : 𝒥 × M in 𝓝 (K, Φ η), q.2 ∈ Sol q.1 → q.2 ∈ Φ '' piece q.1) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ q : 𝒥 × M in 𝓝 (K, Φ η),
      q.2 ∈ Sol q.1 → ∃ z ∈ piece q.1, dist z η < ε ∧ Φ z = q.2 := by
  by_contra hnot
  obtain ⟨q, hq, hbad⟩ :=
    exists_seq_forall_of_frequently ((not_eventually.1 hnot).and_eventually hcover)
  simp only [Classical.not_imp] at hbad
  choose z hz hzq using fun n => (hbad n).2 (hbad n).1.1
  obtain ⟨φ, z₀, hφ, hz₀, hlim⟩ :=
    hcpt (fun n => (q n).1) K ((continuous_fst.tendsto _).comp hq) z hz
  have h1 : Tendsto (fun n => Φ (z (φ n))) atTop (𝓝 (Φ z₀)) :=
    (hΦ z₀ (hO K hz₀)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n => hO _ (hz _)⟩)
  have h2 : Tendsto (fun n => Φ (z (φ n))) atTop (𝓝 (Φ η)) :=
    (((continuous_snd.tendsto _).comp hq).comp hφ.tendsto_atTop).congr fun n => (hzq _).symm
  obtain rfl := hinj hz₀ hη (tendsto_nhds_unique h1 h2)
  obtain ⟨n, hn⟩ := (hlim.eventually (ball_mem_nhds _ hε)).exists
  exact (hbad (φ n)).1.2 ⟨z (φ n), hz _, hn, hzq _⟩

/-- The piece with a property of its regular points, from the index at the centre. -/
private theorem exists_piece_of_index {k : ℕ} {Z : PointedMatchedCircle k}
    {H : AnalyticBorderedDiagram Z} {V : Set H.Surface} [RegularSpace (H.structuresSplitOver V)]
    {M : Type*} [TopologicalSpace M] [T2Space M] [FirstCountableTopology M]
    {Q S L : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [SecondCountableTopology (Q × S)]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    (J₀ : H.structuresSplitOver V) {w : M}
    {F : H.structuresSplitOver V → Q × S → L}
    {D : H.structuresSplitOver V → Q × S → Q × S →L[ℝ] L} {w₀ : Q × S} {U : Set (Q × S)}
    (hU : IsOpen U) (hF : ∀ K, ContDiffOn ℝ 1 (F K) U)
    (hd : ∀ K, ∀ η ∈ U, HasFDerivAt (F K) (D K η) η)
    (hD : ContinuousAt (fun a : H.structuresSplitOver V × (Q × S) => D a.1 a.2) (J₀, w₀))
    {T : S →L[ℝ] L} (hT : (D J₀ w₀).comp (ContinuousLinearMap.inr ℝ Q S) = T)
    (hFr : IsFredholm T) {n : ℕ} (hindex : T.toLinearMap.index + Module.finrank ℝ Q = n)
    {N : Set (H.structuresSplitOver V)} (hN : N ∈ 𝓝 J₀) {δ : ℝ} (hδ : 0 < δ)
    (hδU : closedBall w₀ δ ⊆ U)
    (hpiece : ∀ piece : H.structuresSplitOver V → Set (Q × S),
      (piece = fun K => {η | K ∈ N ∧ η ∈ closedBall w₀ δ ∧ F K η = 0}) →
      (∀ K, IsCompact (piece K)) ∧ TR.IsSeqCompactFamily piece ∧
        TR.IsRegularityOpen piece (fun K η => Surjective (D K η)) ∧
        ∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 η,
          ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N',
            TR.IsNullSingularAt piece (fun K η => Surjective (D K η)) (directionFamily K Y) η')
    (Sol : H.structuresSplitOver V → Set M) (Φ : Q × S → M) {O : Set (Q × S)} (hO : O ∈ 𝓝 w₀)
    (hΦ : ContinuousOn Φ O) {N' : Set (H.structuresSplitOver V)} (hN' : N' ∈ 𝓝 J₀)
    (hinj : ∀ K ∈ N', InjOn Φ {η ∈ O | F K η = 0})
    (hmem : ∀ᶠ a : H.structuresSplitOver V × (Q × S) in 𝓝 (J₀, w₀),
      F a.1 a.2 = 0 → Φ a.2 ∈ Sol a.1)
    (hcover : ∀ r > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V × M in 𝓝 (J₀, w),
      q.2 ∈ Sol q.1 → ∃ η ∈ closedBall w₀ r, F q.1 η = 0 ∧ Φ η = q.2)
    {Good : H.structuresSplitOver V → M → Prop}
    (hgood : ∀ K, ∀ η ∈ O, F K η = 0 → Surjective (D K η) → FiniteDimensional ℝ (D K η).ker →
      (∀ᶠ a : H.structuresSplitOver V × (Q × S) in 𝓝 (K, η),
        F a.1 a.2 = 0 → Φ a.2 ∈ Sol a.1) →
      (∀ ε > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V × M in 𝓝 (K, Φ η),
        q.2 ∈ Sol q.1 → ∃ z, dist z η < ε ∧ F q.1 z = 0 ∧ Φ z = q.2) →
      ∀ hS : Φ η ∈ Sol K, (∃ e : OpenPartialHomeomorph (Sol K) (EuclideanSpace ℝ (Fin n)),
        ⟨Φ η, hS⟩ ∈ e.source) → Good K (Φ η)) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N₀ ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N₀,
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V × M in 𝓝 (J₀, w), q.2 ∈ Sol q.1 →
        (∀ η ∈ piece q.1, Reg q.1 η) → Good q.1 q.2 := by
  have : CompleteSpace Q := FiniteDimensional.complete ℝ Q
  have := secondCountableTopology_structuresSplitOver (H := H) (V := V)
  subst hT
  obtain ⟨N₁, hN₁, U₁, hU₁, hrank⟩ := mem_nhds_prod_iff.1
    (eventually_finrank_ker_of_surjective (D := fun a : H.structuresSplitOver V × (Q × S) =>
      D a.1 a.2) hD hFr)
  obtain ⟨N₂, hN₂, U₂, hU₂, hval⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hU₁ hU₂) (inter_mem hO (closedBall_mem_nhds w₀ hδ)))
  obtain ⟨C, hC, hCc, hCsub⟩ :=
    exists_mem_nhds_isClosed_subset (inter_mem (inter_mem hN₁ hN₂) (inter_mem hN hN'))
  obtain ⟨hc, hc1, hc2, hc3⟩ := hpiece _ rfl
  obtain ⟨h1, h2, h3⟩ := restrict_piece (fun K {_} Y => directionFamily K Y) hc1 hc2 hc3
    (hCc.prod Metric.isClosed_closedBall)
  set piece : H.structuresSplitOver V → Set (Q × S) := fun K =>
    {η | K ∈ N ∧ η ∈ closedBall w₀ δ ∧ F K η = 0} ∩ {η | (K, η) ∈ C ×ˢ closedBall w₀ r}
  refine ⟨Q × S, inferInstance, inferInstance, inferInstance, inferInstance, piece,
    fun K η => Surjective (D K η), h1, h2, h3, ?_⟩
  obtain ⟨A, hAsub, hA, hA0⟩ := eventually_nhds_iff.1
    ((hcover (r / 2) (half_pos hr)).and
      ((continuous_fst.tendsto (J₀, w)).eventually (eventually_mem_nhds_iff.2 hC)))
  refine eventually_nhds_iff.2 ⟨A, fun q hq hmem' hreg => ?_, hA, hA0⟩
  obtain ⟨K, w'⟩ := q
  have hKC : K ∈ C := mem_of_mem_nhds (hAsub _ hq).2
  obtain ⟨⟨hK1, hK2⟩, hKN, hKN'⟩ := hCsub hKC
  -- the piece is the set of zeros in the small ball
  have hball : ∀ η ∈ closedBall w₀ r, F K η = 0 → η ∈ piece K := fun η hη h0 => by
    exact ⟨⟨hKN, (hrU hη).2.2, h0⟩, hKC, hη⟩
  have hsub : ∀ η ∈ piece K, η ∈ closedBall w₀ r := fun η hη => hη.2.2
  have hcpt : IsCompact (piece K) := by
    rw [show piece K = {η | K ∈ N ∧ η ∈ closedBall w₀ δ ∧ F K η = 0} ∩ closedBall w₀ r from
      Set.ext fun η => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hKC, h.2⟩⟩]
    exact (hc K).inter_right isClosed_closedBall
  obtain ⟨η, hη, h0, hηw⟩ := (hAsub _ hq).1 hmem'
  have hηr : η ∈ ball w₀ r := mem_ball.2 ((mem_closedBall.1 hη).trans_lt (half_lt_self hr))
  have hηU : η ∈ U := hδU (hrU (ball_subset_closedBall hηr)).2.2
  have hηp : η ∈ piece K := hball η (ball_subset_closedBall hηr) h0
  have hsurj : Surjective (D K η) := hreg η hηp
  obtain ⟨hfin, hdim⟩ :=
    hrank (mk_mem_prod hK1 (hrU (ball_subset_closedBall hηr)).1.1) hsurj
  have hder : fderiv ℝ (F K) η = D K η := (hd K η hηU).fderiv
  have : FiniteDimensional ℝ (fderiv ℝ (F K) η).ker := by rw [hder]; exact hfin
  have hn : Module.finrank ℝ (fderiv ℝ (F K) η).ker = n := by
    rw [hder]; exact_mod_cast hdim.trans hindex
  have hinj' : InjOn Φ (piece K) := fun a ha b hb =>
    hinj K hKN' ⟨(hrU (hsub a ha)).2.1, ha.1.2.2⟩ ⟨(hrU (hsub b hb)).2.1, hb.1.2.2⟩
  subst hηw
  have hlift : ∀ ε > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V × M in 𝓝 (K, Φ η),
      q.2 ∈ Sol q.1 → ∃ z, dist z η < ε ∧ F q.1 z = 0 ∧ Φ z = q.2 := fun ε hε => by
    refine (eventually_exists_lift h1 (hΦ.mono fun z hz => (hrU hz).2.1) (fun K' z hz => hz.2.2)
      (Sol := Sol) (K := K) (fun a ha b hb => hinj' ha hb) hηp ?_ hε).mono fun q' hq' h => ?_
    · filter_upwards [hA.mem_nhds hq] with q' hA' h
      obtain ⟨η', hη', h', he⟩ := (hAsub _ hA').1 h
      obtain ⟨⟨-, -⟩, hN', -⟩ := hCsub (mem_of_mem_nhds (hAsub _ hA').2)
      exact ⟨η', ⟨⟨hN', (hrU (closedBall_subset_closedBall (half_le_self hr.le) hη')).2.2, h'⟩,
        mem_of_mem_nhds (hAsub _ hA').2, closedBall_subset_closedBall (half_le_self hr.le) hη'⟩,
        he⟩
    · obtain ⟨z, hz, hd', he⟩ := hq' h
      exact ⟨z, hd', hz.1.2.2, he⟩
  have hzeros : ∀ᶠ a : H.structuresSplitOver V × (Q × S) in 𝓝 (K, η),
      F a.1 a.2 = 0 → Φ a.2 ∈ Sol a.1 :=
    eventually_of_mem (prod_mem_nhds ((hAsub _ hq).2) (isOpen_ball.mem_nhds hηr)) fun a ha h =>
      hval (mk_mem_prod (hCsub ha.1).1.2 (hrU (ball_subset_closedBall ha.2)).1.2) h
  refine hgood K η (hrU (ball_subset_closedBall hηr)).2.1 h0 hsurj hfin hzeros hlift hmem' ?_
  exact exists_chart_of_piece hU one_ne_zero (hF K) hcpt (fun η h => h.1.2.2) (Φ := Φ)
    (hΦ.mono fun η h => (hrU (hsub η h)).2.1)
    hinj' hηU hηp
    (eventually_of_mem (isOpen_ball.mem_nhds hηr) fun η' hη' h =>
      ⟨hball η' (ball_subset_closedBall hη') h,
        hval (mk_mem_prod hK2 (hrU (ball_subset_closedBall hη')).1.2) h⟩)
    (eventually_nhds_iff.2 ⟨{w' | (K, w') ∈ A}, fun w' hw' hin => by
        obtain ⟨η', hη', h', he⟩ := (hAsub _ hw').1 hin
        exact ⟨η', hball η' (closedBall_subset_closedBall (half_le_self hr.le) hη') h', he⟩,
      hA.preimage (continuous_const.prodMk continuous_id), hq⟩)
    hmem' (by rw [hder]; exact hsurj) hn

namespace CurveModel

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (hv : IsStripMap v Pm Pp)
  (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
  {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  (hL' : M.cover.IsFrame L') {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  (ℓ : Q →L[ℝ] M.data.Parameter)

/-- **The piece of a property.**  For any property that follows, at a zero
near `w₀` with derivative onto, from a chart of the solutions at its value and from the lifting
of nearby solutions of nearby structures to zeros near it. -/
theorem exists_piece_of_lifts (hp : 2 < p) (K₀ : H.structuresSplitOver V)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [FirstCountableTopology Y] {w : Y}
    {w₀ : Q × (M.cover.system hv hL).sections p}
    (hw₀ : w₀ ∈ M.structureDomain hv hL ℓ)
    {T : (M.cover.system hv hL).sections p →L[ℝ] (M.cover.system hv hL').values p}
    (hT : (M.structureDeriv hv hL hL' hp' ℓ K₀ w₀).comp
      (ContinuousLinearMap.inr ℝ Q ((M.cover.system hv hL).sections p)) = T)
    (hF : IsFredholm T) {n : ℕ} (hindex : T.toLinearMap.index + Module.finrank ℝ Q = n)
    {m₀ : ℕ} (Y₀ : Fin m₀ → DirectionOf H V)
    (hsurj : ∀ l, ∃ (c : Fin m₀ → ℝ) (ξ : Q × (M.cover.system hv hL).sections p),
      M.structureDeriv hv hL hL' hp' ℓ K₀ w₀ ξ +
        ∑ i, c i • M.structureDirection hv hL hL' hp' ℓ (Y₀ i) K₀ w₀ = l)
    (Sol : H.structuresSplitOver V → Set Y) (Φ : Q × (M.cover.system hv hL).sections p → Y)
    {O : Set (Q × (M.cover.system hv hL).sections p)} (hO : O ∈ 𝓝 w₀) (hΦ : ContinuousOn Φ O)
    {N' : Set (H.structuresSplitOver V)} (hN' : N' ∈ 𝓝 K₀)
    (hinj : ∀ K ∈ N', InjOn Φ {η ∈ O | M.structureEquation hv hL hL' hp' ℓ K η = 0})
    (hmem : ∀ᶠ a : H.structuresSplitOver V × (Q × (M.cover.system hv hL).sections p) in
      𝓝 (K₀, w₀), M.structureEquation hv hL hL' hp' ℓ a.1 a.2 = 0 → Φ a.2 ∈ Sol a.1)
    (hcover : ∀ r > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V × Y in 𝓝 (K₀, w),
      q.2 ∈ Sol q.1 → ∃ η ∈ closedBall w₀ r,
        M.structureEquation hv hL hL' hp' ℓ q.1 η = 0 ∧ Φ η = q.2)
    {Good : H.structuresSplitOver V → Y → Prop}
    (hgood : ∀ K, ∀ η ∈ O, M.structureEquation hv hL hL' hp' ℓ K η = 0 →
      Surjective (M.structureDeriv hv hL hL' hp' ℓ K η) →
      FiniteDimensional ℝ (M.structureDeriv hv hL hL' hp' ℓ K η).ker →
      (∀ᶠ a : H.structuresSplitOver V × (Q × (M.cover.system hv hL).sections p) in 𝓝 (K, η),
        M.structureEquation hv hL hL' hp' ℓ a.1 a.2 = 0 → Φ a.2 ∈ Sol a.1) →
      (∀ ε > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V × Y in 𝓝 (K, Φ η), q.2 ∈ Sol q.1 →
        ∃ z, dist z η < ε ∧ M.structureEquation hv hL hL' hp' ℓ q.1 z = 0 ∧ Φ z = q.2) →
      ∀ hS : Φ η ∈ Sol K, (∃ e : OpenPartialHomeomorph (Sol K) (EuclideanSpace ℝ (Fin n)),
        ⟨Φ η, hS⟩ ∈ e.source) → Good K (Φ η)) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N₀ ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N₀,
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V × Y in 𝓝 (K₀, w), q.2 ∈ Sol q.1 →
        (∀ η ∈ piece q.1, Reg q.1 η) → Good q.1 q.2 := by
  have : SecondCountableTopology (Q × (M.cover.system hv hL).sections p) :=
    secondCountableTopology_parameters_sections hp' _
  have := regularSpace_structuresSplitOver (H := H) (V := V)
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have := (M.cover.system hv hL).completeSpace_sections hp hp'
  obtain ⟨hfin, hrange, -⟩ := ker_range_of_comp_inr hT hF
  obtain ⟨N, hN, δ, hδ, hδU, hpiece⟩ := M.exists_modelPiece (hp' := hp') (ℓ := ℓ) hp K₀ hw₀ hrange
    Y₀ hsurj
  obtain ⟨r₀, hr₀, -, -, hcont⟩ := exists_ball_sectionMap (hp := hp) (hp' := hp')
    (hG := M.cover.isProduct_glue hv hL') (ℓ := ℓ) isOpen_univ M.isOpen_params.2.2.1
    M.isContinuousStripFamily_structures hw₀
  have := (M.cover.system hv hL').completeSpace_values (p := p) hp'
  exact exists_piece_of_index (S := (M.cover.system hv hL).sections p)
    (L := (M.cover.system hv hL').values p)
    (F := fun K => M.structureEquation hv hL hL' hp' ℓ K)
    (D := fun K η => M.structureDeriv hv hL hL' hp' ℓ K η)
    (U := M.structureDomain hv hL ℓ) K₀ (M.isOpen_structureDomain (ℓ := ℓ) hp hp')
    (fun K => (M.contDiffOn_structureEquation hp K).of_le (by simp))
    (fun K η hη => M.hasFDerivAt_structureEquation hp K hη)
    (hcont K₀ (mem_univ _) w₀ (mem_ball_self hr₀)) hT hF hindex hN hδ hδU hpiece Sol Φ hO hΦ hN'
    hinj hmem hcover hgood

end CurveModel

end BorderedFloer.Strips
