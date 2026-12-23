/-
Late maps near a collision as translated maps of nearby zeros.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsNearby
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsPosition
import Canon.Lemmas.BorderedFloer.Strips.Generic.StratumCover
import Canon.Lemmas.BorderedFloer.Strips.Generic.Translate

/-!
# Late maps near a collision are maps of nearby zeros

In a model at a curve with the join of two neighbouring sets in place of them in a strongly
boundary monotone sequence, let maps of the class of the sequence tend to the map of the curve.
The lower of the two levels tends to the height of the join; translated so that it is there, late
maps are maps of zeros of the equations with offsets, tending to the zero of the curve.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.exists_lateZeros`: the zeros.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {Js : H.StructureFamily} {x y : H.Generator} {n₀ : H.Surface → ℤ}
  {L ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι]

omit [CompactSpace X] in
/-- Late curves have full fibres near the heights of a curve of one level fewer. -/
theorem exists_radius_ncard_fibre {κ : Type*} [Fintype κ] (D : DeformationData v ι κ)
    (hc : H.IsEmbeddedCurve Js x y L Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hdom : H.IsDomain u n₀) (hlen : L.length + 1 = ρs.length)
    (hindex : H.embeddedIndex x y n₀ ρs = H.embeddedIndex x y n₀ L + 1)
    (hord : ∀ i, 2 ≤ D.order i) {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
    {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    (hcn : ∀ n, H.IsEmbeddedCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlim : Tendsto wn atTop (𝓝 w)) :
    ∃ R > 0, ∀ᶠ n in atTop, ∀ (t : ℝ) (ζ : ℂ), ‖ζ‖ < R → 0 < ζ.im →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint t ζ}.ncard = H.genus := by
  have hs := isSimpleCurve_of_isCurve hc
  have hre : ∀ i, (D.value i).re < 1 := fun i => by
    have h0 : (0 : ℂ) ∈ (D.disc i).target :=
      D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
    have h1 := hs.isStripMap.re_mem_Ioo (D.inside i _ ((D.disc i).map_target h0))
    rw [D.eq_pow i _ ((D.disc i).map_target h0), (D.disc i).right_inv h0,
      zero_pow (D.order_pos i).ne', add_zero] at h1
    exact h1.2
  obtain ⟨σ, hσ, hσ1, hσre⟩ : ∃ σ > 0, σ ≤ 1 ∧ ∀ i, 2 * σ ≤ 1 - (D.value i).re := by
    have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ≤ 1 ∧ ∀ i, 2 * σ ≤ 1 - (D.value i).re :=
      ((ge_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds).and (eventually_all.2 fun i =>
        (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
          (ge_mem_nhds (sub_pos.2 (hre i)))).filter_mono nhdsWithin_le_nhds)
    obtain ⟨σ, h1, h2⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨σ, h1, h2⟩
  refine ⟨σ, hσ, (eventually_ncard_fibre D hV hJ hc hw hdom hlen hindex hord hcn hwn hlim hσ).mono
    fun n hn t ζ hζ hi => ?_⟩
  have him : ζ.im < σ := ((le_abs_self _).trans (Complex.abs_im_le_norm ζ)).trans_lt hζ
  refine hn _ ?_ fun i => ?_
  · rw [eastPoint_re, mem_Icc]
    constructor <;> linarith
  · have h1 := (Complex.re_le_norm (eastPoint t ζ - D.value i))
    rw [Complex.sub_re, eastPoint_re] at h1
    linarith [hσre i]

omit [CompactSpace X] in
/-- **The translation.**  Maps of curves with a sequence of chords that tend to the map of a
curve with the join at `l` have translates tending to it whose level `l` is at the height of the
join. -/
theorem exists_translated_curves {κ : Type*} [Fintype κ] (D : DeformationData v ι κ) {l : ℕ}
    {hlL : l < L.length} (hc : H.IsEmbeddedCurve Js x y L Pm Pp E u v) (hVo : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {o : Finset (Fin (2 * k))} (hm : IsStronglyBoundaryMonotone Z o ρs) {hl : l + 1 < ρs.length}
    (hL : L = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2))
    (hcard : (joinChordSets ρs[l] ρs[l + 1]).card + (composablePairs ρs[l] ρs[l + 1]).card =
      ρs[l].card + ρs[l + 1].card)
    (hn₀ : H.IsDomain u n₀)
    (hindex : H.embeddedIndex x y n₀ ρs = H.embeddedIndex x y n₀ L + 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hord : ∀ i, 2 ≤ D.order i) {t : Fin L.length → ℝ}
    (ht : StrictMono t) (hE : ∀ q ∈ E, ∃ j, v q = 1 + t j * Complex.I)
    {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
    {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    (hcn : ∀ n, H.IsEmbeddedCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hdn : ∀ n, H.IsDomain (un n) n₀)
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlim : Tendsto wn atTop (𝓝 w)) :
    ∃ τ : ℕ → ℝ, Tendsto (fun n => translate (τ n) (wn n)) atTop (𝓝 w) ∧
      (∀ n, ∃ (s : Fin ρs.length → ℝ)
        (lab : En n → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
        StrictMono s ∧ BijOn lab univ {c | c.2 ∈ ρs[(c.1 : ℕ)]'c.1.isLt} ∧
        (∀ q : En n, vn n q + (-τ n : ℝ) * Complex.I = 1 + s (lab q).1 * Complex.I ∧
          H.HasChord (un n) q (lab q).2) ∧
        s ⟨l, by omega⟩ = t ⟨l, hlL⟩) ∧
      ∀ᶠ n in atTop, ∀ q ∈ En n,
        vn n q + (-τ n : ℝ) * Complex.I = 1 + t ⟨l, hlL⟩ * Complex.I →
        ∀ c, H.HasChord (un n) q c → c ∈ ρs[l] := by
  have hlen : L.length + 1 = ρs.length := by
    have e := congrArg List.length hL
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at e
    omega
  have hV : V ∈ 𝓝 H.puncture := hVo.mem_nhds hpV
  choose tn htn hcov hiff hpuncture using fun n =>
    (isSimpleCurve_of_isCurve (hcn n)).exists_height_data (hcn n).nonempty_chords (hwn n)
  -- the lower level tends to the height of the join
  obtain ⟨R, hR, hfull⟩ := exists_radius_ncard_fibre D hc hV hJ hw hn₀ hlen hindex hord hcn hwn
    hlim
  have hpos := tendsto_collision_height hVo hpV hJ hm hL hcard hc hw ht
    hE
    (fun j => ⟨R, hR, hfull.mono fun n hn => hn (t j)⟩) hcn hdn hwn hlim htn hcov hiff
    (hlL := hlL)
  set τ : ℕ → ℝ := fun n => tn n ⟨l, by omega⟩ - t ⟨l, hlL⟩
  have hτ : Tendsto τ atTop (𝓝 0) := by simpa using hpos.sub_const (t ⟨l, hlL⟩)
  have hlim' : Tendsto (fun n => translate (τ n) (wn n)) atTop (𝓝 w) := by
    have hc' : Continuous fun q : ℝ × C(closedBall (0 : ℂ) 1,
        SymmetricProductSpace H.Surface H.genus) => q.2.comp (diskShift q.1) :=
      ContinuousMap.continuous_comp'.comp
        ((continuous_diskShift.comp continuous_fst).prodMk continuous_snd)
    have h := (hc'.tendsto (0, w)).comp (hτ.prodMk_nhds hlim)
    simpa [Function.comp_def, diskShift_zero, translate_eq_comp_diskShift] using h
  have hcn' := fun n => (hcn n).translate (-τ n)
  -- the levels of the translated curves
  have hlab : ∀ n, ∃ (s : Fin ρs.length → ℝ)
      (lab : En n → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono s ∧ BijOn lab univ {c | c.2 ∈ ρs[(c.1 : ℕ)]'c.1.isLt} ∧
      (∀ q : En n, vn n q + (-τ n : ℝ) * Complex.I = 1 + s (lab q).1 * Complex.I ∧
        H.HasChord (un n) q (lab q).2) ∧
      s ⟨l, by omega⟩ = t ⟨l, hlL⟩ := fun n => by
    obtain ⟨s, lab, hs, hbij, hval⟩ := (hcn' n).chords
    refine ⟨s, lab, hs, hbij, hval, ?_⟩
    have hshift : s = fun i => tn n i - τ n := by
      refine (hs.range_inj fun a b hab => sub_lt_sub_right (htn n hab) _).1
        (eq_of_subset_of_ncard_le ?_ ?_)
      · rintro _ ⟨i, rfl⟩
        obtain ⟨c, hc'⟩ := (hcn n).nonempty_chords _ (List.getElem_mem (l := ρs) i.2)
        obtain ⟨q, -, hq⟩ := hbij.surjOn (show (i, c) ∈ {e | e.2 ∈ ρs[(e.1 : ℕ)]} from hc')
        obtain ⟨i', hi'⟩ := hcov n q q.2
        refine ⟨i', ?_⟩
        have h := congrArg Complex.im (hval q).1
        rw [hq, hi'] at h
        simpa [sub_eq_add_neg] using h
      · rw [ncard_range_of_injective hs.injective,
          ncard_range_of_injective fun a b h => (htn n).injective (sub_left_injective h)]
    rw [hshift]
    simp [τ]
  refine ⟨τ, hlim', hlab, ?_⟩
  -- the chords of the lower level
  refine .of_forall fun n q hq hqv c hch => ?_
  refine (hiff n ⟨l, by omega⟩ c).2 ⟨q, hq, ?_, hch⟩
  simp only [τ] at hqv
  push_cast at hqv ⊢
  linear_combination hqv

namespace LevelSplit

open Linear

variable {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin L.length)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : ℕ}

omit [CompactSpace X] in
/-- **Translated sources.**  Late maps have translates that are maps of the deformed source with
the punctures of the split, the lower chords at the height of the join. -/
theorem exists_translated_source {t : Fin L.length → ℝ} {hlL : l < L.length}
    (S : LevelSplit M (t ⟨l, hlL⟩)) (hc : H.IsEmbeddedCurve Js x y L Pm Pp E u v) (hVo : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) 
    {o : Finset (Fin (2 * k))} (hm : IsStronglyBoundaryMonotone Z o ρs) {hl : l + 1 < ρs.length}
    (hL : L = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2))
    (hcard : (joinChordSets ρs[l] ρs[l + 1]).card + (composablePairs ρs[l] ρs[l + 1]).card =
      ρs[l].card + ρs[l + 1].card)
    {pt md tp : X → Fin (4 * k)} (hS : S.IsSplitAlong ρs[l] ρs[l + 1] pt md tp)
    (hn₀ : H.IsDomain u n₀)
    (hindex : H.embeddedIndex x y n₀ ρs = H.embeddedIndex x y n₀ L + 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hord : ∀ i, 2 ≤ M.data.order i) (ht : StrictMono t)
    (hcentre : ∀ j, M.data.centre j = 1 + t j * Complex.I)
    (hsep : Pairwise fun j j' => Disjoint (closedBall (M.data.centre j) (M.data.bump j).rOut)
      (closedBall (M.data.centre j') (M.data.bump j').rOut))
    (hE : ∀ q ∈ E, ∃ j, M.data.centre j = v q)
    {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
    {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    (hcn : ∀ n, H.IsEmbeddedCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hdn : ∀ n, H.IsDomain (un n) n₀)
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlim : Tendsto wn atTop (𝓝 w)) :
    ∃ (τ : ℕ → ℝ) (b : ℕ → M.data.Parameter) (d : ℕ → ℝ) (Φ : ∀ n, X → Xn n),
      Tendsto b atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ n, IsSimpleCurve H Js x y ρs (Pmn n) (Ppn n) (En n) (un n)
        (fun q => vn n q + (-τ n : ℝ) * Complex.I)) ∧
      (∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (fun q => vn n q + (-τ n : ℝ) * Complex.I)
        (translate (τ n) (wn n))) ∧
      (∀ᶠ n in atTop, ∀ q ∈ En n,
        vn n q + (-τ n : ℝ) * Complex.I = 1 + t ⟨l, hlL⟩ * Complex.I →
        ∀ c, H.HasChord (un n) q c → c ∈ ρs[l]) ∧
      (∀ᶠ n in atTop, (b n).2 ⟨l, hlL⟩ = 0 ∧ 0 < d n ∧ IsHomeomorph (Φ n) ∧
        Φ n '' Pm = Pmn n ∧ Φ n '' Pp = Ppn n ∧ Φ n '' S.splitEast ![0, d n] = En n ∧
        (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
        ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) + (-τ n : ℝ) * Complex.I = M.data.deform (b n) r) ∧
      ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) := by
  have hlen : L.length + 1 = ρs.length := by
    have e := congrArg List.length hL
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at e
    omega
  obtain ⟨τ, hlim', hlab, hlow⟩ := exists_translated_curves M.data hc hVo hpV hJ hm hL hcard hn₀
    hindex hw hord ht (fun q hq => (hE q hq).imp fun j hj => hj.symm.trans (hcentre j)) hcn hdn hwn
    hlim (hlL := hlL)
  have hwn' : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n)
      (fun q => vn n q + (-τ n : ℝ) * Complex.I) (translate (τ n) (wn n)) := fun n => by
    simpa using isTautological_translate (hwn n) (-τ n)
  have hcn' := fun n => (hcn n).translate (-τ n)
  obtain ⟨b, d, Φ, hb, hd, hsrc, hlimΦ⟩ := hS.exists_deformedSource (hVo.mem_nhds hpV) hJ hc hw hn₀
    hlen hindex hord ht hcentre hsep (fun q hq => (hE q hq).imp fun j hj => hj.symm) hcn' hwn' hlim'
    hlab
  exact ⟨τ, b, d, Φ, hb, hd, fun n => isSimpleCurve_of_isCurve (hcn' n), hwn', hlow, hsrc, hlimΦ⟩

/-- **Late maps of deformed sources.**  Late maps of deformed sources with the punctures of the
split that converge to the curve are maps of zeros tending to the zero of the curve. -/
theorem exists_zeros_of_source {κ : Type} [Fintype κ]
    {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)
    (h : IsSimpleCurve H Js x y L Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hJ₀ : J p₀ = Js)
    {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} {pt md tp : X → Fin (4 * k)}
    (hS : S.IsSplitAlong ρ σ pt md tp)
    (hsep : Pairwise fun j j' => Disjoint (closedBall (M.data.centre j) (M.data.bump j).rOut)
      (closedBall (M.data.centre j') (M.data.bump j').rOut))
    (hE : ∀ q ∈ E, ∃ j, M.data.centre j = v q) {l₀ : κ}
    (hl₀ : M.data.centre l₀ = 1 + t₀ * Complex.I)
    {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    (hp2 : 2 < p) (hp : p ≠ ⊤)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L')
    {ξ : (M.cover.system h.isStripMap
      (M.isFrame h.boundary h.isStripMap)).sections p}
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    (hdom : ((0 : M.data.Parameter), ξ.1) ∈ gluedDomain
      (M.cover.reading h.isStripMap
        (M.isFrame h.boundary h.isStripMap)) M.params
      fun _ => M.radius)
    (D : (M.cover.system h.isStripMap
        (M.isFrame h.boundary h.isStripMap)).sections p →L[ℝ]
      (M.cover.system h.isStripMap hL').values p)
    (hD : ∀ η, (D η).1 = fderiv ℝ
      (gluedMap (M.cover.reading h.isStripMap
          (M.isFrame h.boundary h.isStripMap))
        (M.cover.gluing h.isStripMap hL') (M.pathLead Js)
        (M.pathZero Js)) (0, ξ.1) (0, η.1))
    [FiniteDimensional ℝ D.ker] (hrange : IsClosed (range D))
    {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
    {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hn : ∀ n, IsSimpleCurve H Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hwn : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlow : ∀ᶠ n in atTop, ∀ q ∈ En n, vn n q = 1 + t₀ * Complex.I →
      ∀ c, H.HasChord (un n) q c → c ∈ ρ)
    {b : ℕ → M.data.Parameter} {d : ℕ → ℝ} {Φ : ∀ n, X → Xn n}
    (hb : Tendsto b atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hsrc : ∀ᶠ n in atTop, (b n).2 l₀ = 0 ∧ 0 < d n ∧ IsHomeomorph (Φ n) ∧ Φ n '' Pm = Pmn n ∧
      Φ n '' Pp = Ppn n ∧ Φ n '' S.splitEast ![0, d n] = En n ∧
      (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
      ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = M.data.deform (b n) r)
    (hlimΦ : ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r))) :
    ∃ e : ℕ → M.data.Parameter ×
        (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      Tendsto e atTop (𝓝 (0, ξ)) ∧
      ∀ᶠ n in atTop, 0 < d n ∧ (e n).1.2 l₀ = 0 ∧
        S.SolvesEquations h.isStripMap h.boundary ![0, d n] ((p₀, (e n).1), (e n).2.1) ∧
        IsTautological H Pm Pp (S.splitCurve ![0, d n] (e n).2.1) (M.data.deform (e n).1)
          (wn n) := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  obtain ⟨η, hη, hηlim⟩ := S.exists_nearby_splitZeros hS h hV hJ hJ₀ hsep hE hl₀ hn hlow hb hd hsrc
    hlimΦ hδ hη₀ hclose hp2 hp hL' ξ hξ hdom D hD hrange
  refine ⟨fun n => (b n, η n), ?_, ?_⟩
  · exact hb.prodMk_nhds hηlim
  filter_upwards [hη, hsrc] with n ⟨hcurve, hsol⟩ ⟨hbl, hd0, hhom, hPm, hPp, _, _, hv⟩
  refine ⟨hd0, hbl, hsol, ?_⟩
  rw [hcurve]
  exact (hwn n).comp_bijective hhom.bijective hPm hPp hv

/-- **Late maps near a collision.**  Maps of the class of a strongly boundary monotone sequence
that tend to the map of a curve with the join at `l` are, translated, maps of zeros with offsets
`(0, d)` near the zero of the curve. -/
theorem exists_lateZeros {t : Fin L.length → ℝ} {hlL : l < L.length}
    (S : LevelSplit M (t ⟨l, hlL⟩)) (hc : H.IsEmbeddedCurve Js x y L Pm Pp E u v) (hVo : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hJ₀ : J p₀ = Js)
    {o : Finset (Fin (2 * k))} (hm : IsStronglyBoundaryMonotone Z o ρs) {hl : l + 1 < ρs.length}
    (hL : L = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2))
    (hcard : (joinChordSets ρs[l] ρs[l + 1]).card + (composablePairs ρs[l] ρs[l + 1]).card =
      ρs[l].card + ρs[l + 1].card)
    {pt md tp : X → Fin (4 * k)} (hS : S.IsSplitAlong ρs[l] ρs[l + 1] pt md tp)
    (hn₀ : H.IsDomain u n₀)
    (hindex : H.embeddedIndex x y n₀ ρs = H.embeddedIndex x y n₀ L + 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hord : ∀ i, 2 ≤ M.data.order i) (ht : StrictMono t)
    (hcentre : ∀ j, M.data.centre j = 1 + t j * Complex.I)
    (hsep : Pairwise fun j j' => Disjoint (closedBall (M.data.centre j) (M.data.bump j).rOut)
      (closedBall (M.data.centre j') (M.data.bump j').rOut))
    (hE : ∀ q ∈ E, ∃ j, M.data.centre j = v q)
    {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    (hp2 : 2 < p) (hp : p ≠ ⊤)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L')
    {ξ : (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p}
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    (hdom : ((0 : M.data.Parameter), ξ.1) ∈ gluedDomain
      (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) M.params
      fun _ => M.radius)
    (D : (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p →L[ℝ]
      (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap hL').values p)
    (hD : ∀ η, (D η).1 = fderiv ℝ
      (gluedMap (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap))
        (M.cover.gluing (isSimpleCurve_of_isCurve hc).isStripMap hL') (M.pathLead Js)
        (M.pathZero Js)) (0, ξ.1) (0, η.1))
    [FiniteDimensional ℝ D.ker] (hrange : IsClosed (range D))
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hmem : ∀ n, wn n ∈ tautMaps H Js x y n₀ ρs) (hlim : Tendsto wn atTop (𝓝 w)) :
    ∃ (τ d : ℕ → ℝ) (e : ℕ → M.data.Parameter ×
        (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p),
      Tendsto d atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 (0, ξ)) ∧
      ∀ᶠ n in atTop, 0 < d n ∧ (e n).1.2 ⟨l, hlL⟩ = 0 ∧
        S.SolvesEquations (isSimpleCurve_of_isCurve hc).isStripMap hc.boundary ![0, d n]
          ((p₀, (e n).1), (e n).2.1) ∧
        IsTautological H Pm Pp (S.splitCurve ![0, d n] (e n).2.1) (M.data.deform (e n).1)
          (translate (τ n) (wn n)) := by
  choose Xn tXn cXn Pmn Ppn En un vn hcn hdn hwn using hmem
  obtain ⟨τ, b, d, Φ, hb, hd, hsn, hwn', hlow, hsrc, hlimΦ⟩ := exists_translated_source S hc hVo hpV
    hJ hm hL hcard hS hn₀ hindex hw hord ht hcentre hsep hE hcn hdn hwn hlim
  exact ⟨τ, d, (exists_zeros_of_source S (isSimpleCurve_of_isCurve hc)
    (hVo.mem_nhds hpV) hJ hJ₀ hS hsep hE (hcentre ⟨l, hlL⟩) hδ hη₀ hclose hp2 hp hL' hξ hdom D hD
    hrange hsn hwn' hlow hb hd hsrc hlimΦ).imp fun _ he => ⟨hd, he⟩⟩

end LevelSplit

end BorderedFloer.Strips.East

end
