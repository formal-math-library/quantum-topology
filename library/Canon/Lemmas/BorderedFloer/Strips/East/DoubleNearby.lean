/-
Curves near a curve with two merging sheets are nearby matched zeros.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleTransferSections
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleTermLimit

/-!
# Nearby matched zeros

Let late curves be transferred to the old source off two merging sheets, over deformed projections
with parameters and numbers tending to zero, for structures of the family tending to that of the
curve of the model, and let their values converge to it.  If the derivative of the equation of the
model in the sections at the section of the curve has finite-dimensional kernel and closed range,
they are given by matched zeros that tend to it with their numbers and parameters in the norm.

## Main results

* `BorderedFloer.Strips.East.DoublePair.exists_nearby_matchedZeros`: the zeros.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {D : DoublePair M t₀}
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {b : ℕ → M.data.Parameter} {β : ℕ → ℝ} {s : ℕ → ℝ × ℝ} {η : ℕ → Bool → ℂ → ℂ}
  {Jn : ℕ → H.StructureFamily} {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {xn yn : ℕ → H.Generator}
  {ρn : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {Φ : ∀ n, X → Xn n}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The points off the closed inner discs are on the old part of the glued surface. -/
theorem far_subset_outer : D.far D.gluingRadius ⊆ D.outer := fun _ ha k hk =>
  ha k (image_mono (inter_subset_inter_left _ ball_subset_closedBall) hk)

/-- **Nearby curves are nearby matched zeros.**  Late transferred curves are the maps of matched
zeros, whose value on the piece is the form of their pairs, and these tend to the zero of the
curve. -/
theorem exists_nearby_matchedZeros [FiniteDimensional ℝ P]
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hn : ∀ n, IsSimpleCurve H (Jn n) (xn n) (yn n) (ρn n) (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {c : ℕ → P} (hc : Tendsto c atTop (𝓝 p₀))
    (hJc : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) = J (c n))
    (hb : Tendsto b atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0))
    (hT : ∀ᶠ n in atTop,
      D.IsTransfer (b n) (β n) (s n) (η n) (un n) (vn n) (Pmn n) (Ppn n) (En n) (Φ n))
    (hlim : ∀ a ∈ D.outer, Tendsto (fun z : ℕ × X => un z.1 (Φ z.1 z.2))
      (atTop ×ˢ 𝓝[D.outer] a) (𝓝 (u a)))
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
    (ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    (hdom : (M.base, ξ.1) ∈ gluedDomain
      (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) M.domain
      fun _ => M.radius)
    (hzero : gluedMap (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
      (M.cover.gluing h.isStripMap hL') M.lead M.zero (M.base, ξ.1) = 0)
    (T : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p →L[ℝ]
      (M.cover.system h.isStripMap hL').values p)
    (hTd : ∀ θ, (T θ).1 = fderiv ℝ
      (gluedMap (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
        (M.cover.gluing h.isStripMap hL') M.lead M.zero) (M.base, ξ.1) (0, θ.1))
    [FiniteDimensional ℝ (LinearMap.ker
      (T : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p →ₗ[ℝ]
        (M.cover.system h.isStripMap hL').values p))]
    (hrange : IsClosed (range T)) :
    ∃ θ : ℕ → (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      (∀ᶠ n in atTop, D.IsMatchedZero h.isStripMap h.boundary (s n) ((c n, b n), (θ n).1) ∧
        (∀ a ∈ D.far D.gluingRadius, D.outerCurve (s n) (θ n).1 a = un n (Φ n a)) ∧
        ∀ z ∈ D.piece (s n), z ≠ (s n).1 → z ≠ -((s n).2 : ℂ) →
          D.innerValue (s n) (θ n).1 z = Complex.exp ((D.angle : ℂ) * Complex.I +
            doubleLog (s n).1 (s n).2 D.left D.right D.lower z +
            pairFunction (η n true) (η n false) (s n).1 (s n).2 z)) ∧
      Tendsto (fun n => (s n, ((c n, b n), θ n))) atTop (𝓝 (0, (M.base, ξ))) := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  have hlim' : ∀ a ∈ D.far D.gluingRadius,
      Tendsto (fun z : ℕ × X => un z.1 (Φ z.1 z.2)) (atTop ×ˢ 𝓝 a) (𝓝 (u a)) := fun a ha => by
    have ho : D.outer ∈ 𝓝 a := mem_of_superset ((isOpen_far (D := D) (by
      obtain ⟨h1, h2, h3⟩ := D.gluingRadius_spec
      linarith)).mem_nhds ha) far_subset_outer
    have := hlim a (far_subset_outer ha)
    rwa [nhdsWithin_eq_nhds.2 ho] at this
  obtain ⟨θ, hzeros, hsup⟩ := exists_transfer_zeros (c := c) h hs hT hlim' hV hJ hsep hE hJn hn hc
    hJc hb hδ hη₀ hclose hp2 hp ξ hξ hdom
  exact ⟨θ, hzeros, hs.prodMk_nhds ((hc.prodMk_nhds hb).prodMk_nhds
    (D.tendsto_sections_of_solvesEquations h.isStripMap h.boundary hp2 hp hL' ξ hdom hzero T hTd
      hrange hs (hc.prodMk_nhds hb) hsup (hzeros.mono fun n hn' => hn'.1.solves)))⟩

end BorderedFloer.Strips.East.DoublePair
