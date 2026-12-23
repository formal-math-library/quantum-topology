/-
The ends of rectangles of bounded multiplicity at the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.RectangleEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndexEnd
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLowerIndexEnd
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckIndexEnd
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSquaresUpTo

/-!
# The ends of the rectangles up to a multiplicity

Let a family over rectangles be plumbed at large and at small heights from four regular families
over triangles, let its rectangles of index at most `0` that wind at most `β` times about the
basepoints be regular, and let sequences of them of bounded energy have little of it on small
squares.  Then a class of index `0` that winds so has the ends of all configurations of rigid
triangles, rectangles and discs that splice to it, once the discs glue at the four vertices
(Ozsváth and Szabó, Theorem 8.16).

## Main results

* `FloerAnalysis.MultiAnalyticData.hasEndsOver_of_index`: the ends.
-/

open Complex Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal Real

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Jr : RectangleFields D.Surface D.d}

/-- **The ends of a class of index zero up to a multiplicity.** -/
theorem hasEndsOver_of_index (hij : i < j) (hjl : j < l) (hlo : l < o) (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : Fin N → Fin N → D.PathOn}
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b))
    {σ : ℝ → ℝ} (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {K₁ K₂ K₃ K₄ : D.FamilyOn} {T lo TJ : ℝ}
    (hK₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁)
    (hK₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂)
    (hK₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃)
    (hK₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄)
    (hlo0 : 0 < lo)
    (hlarge : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S K₁ K₂ z)
    (hsmall : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
      Jr (h, z) = flippedFamily h K₃ K₄ z)
    (hfred : ∀ a b c, a < b → b < c → HasTriangleFredholm (range ∘ D.curve a) (range ∘ D.curve b)
      (range ∘ D.curve c) Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c) (J a c) T p)
    (hindex : ∀ a b c, a < b → b < c → HasTriangleFredholmIndex (range ∘ D.curve a)
      (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c)
      (J a c) T p)
    (hreg₁ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K₁)
    (hreg₂ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) p K₂)
    (hreg₃ : HasRegularTriangles (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) p K₃)
    (hreg₄ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) p K₄)
    {β : ℕ} (hreg : D.HasRegularRectanglesUpTo p i j l o Jr β)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {E : ℝ≥0}
    (hE : ∀ R : D.RectClass x y z v, (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
      ∀ a ∈ rectangleModuli Jr R, energy G (ball 0 1) (diskExtension a.2) ≤ E)
    (hsq : ∀ q h₀, D.IsSequenceUpTo Jr β x y z v q → Tendsto (fun n => (q n).1) atTop (𝓝 h₀) →
      0 < h₀ → (∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) →
      HasSmallRectangleSquares e (fun n => (q n).1) (fun n => σ (q n).1) fun n => (q n).2)
    (hsq_top : ∀ q, D.IsSequenceUpTo Jr β x y z v q → Tendsto (fun n => (q n).1) atTop atTop →
      (∀ n, max (2 * TJ + 1) (2 * |T| + 10) ≤ (q n).1) →
      (∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) →
      HasSmallRectangleSquares e (fun n => (q n).1) (fun _ => 0) fun n => (q n).2)
    (hsq_zero : ∀ q, D.IsSequenceUpTo Jr β x y z v q → Tendsto (fun n => (q n).1) atTop (𝓝 0) →
      (∀ n, 2 * |T| + 10 ≤ 2 * dualModulus ((q n).1 / 2) ∧ (q n).1 ≤ min lo 1) →
      (∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) →
      HasSmallFlippedSquares e (fun n => (q n).1) (fun n => 2 * dualModulus ((q n).1 / 2))
        fun n => (q n).2)
    {k : D.RectClass x y z v}
    (hkμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0)
    (hkβ : ∀ m r, HasRectangleWinding (D.w m) k r → r ≤ (β : ℤ))
    (hfirst : ∀ x' (φ : D.DiscClass x x') (R : D.RectClass x' y z v),
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
      spliceRectangleFirst φ R = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 x'.1 φ, ∀ q ∈ rectangleModuli Jr R,
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 0
        q.1 q.2 (Duality.halfTurn u)))
    (hsecond : ∀ y' (φ : D.DiscClass y y') (R : D.RectClass x y' z v),
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
      spliceRectangleSecond φ R = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) y.1 y'.1 φ, ∀ q ∈ rectangleModuli Jr R,
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 1
        q.1 q.2 (Duality.halfTurn u)))
    (hthird : ∀ z' (φ : D.DiscClass z z') (R : D.RectClass x y z' v),
      IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
      spliceRectangleThird φ R = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) z.1 z'.1 φ, ∀ q ∈ rectangleModuli Jr R,
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 2
        q.1 q.2 (Duality.halfTurn u)))
    (hlast : ∀ v' (φ : D.DiscClass v' v) (R : D.RectClass x y z v'),
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
      spliceRectangleLast R φ = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve o)) v'.1 v.1 φ, ∀ q ∈ rectangleModuli Jr R,
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 3
        q.1 q.2 u)) :
    D.HasEndsOver (he i j hij.ne).isClosedEmbedding.isEmbedding (D.indexSelection i j l o) J Jr
      K₁ K₂ K₃ K₄ k := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have hcoef := Δ.hasRectangleCoefficients hij.ne hjl.ne hlo.ne ![J i j, J j l, J l o, J i o]
    ![fun _ => 0, fun _ => 0, σ, fun _ => 0]
  have hcoef' := Δ.hasRectangleCoefficients hjl.ne hlo.ne hio.ne'
    (turnedPaths ![J i j, J j l, J l o, J i o])
    (turnedShifts ![fun _ => 0, fun _ => 0, σ, fun _ => 0])
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  have hsec := Δ.hasNearbyRectangleSections_const hij.ne hjl.ne hlo.ne hio.ne hP (he i j hij.ne) hp
    hp' hJr.moved hcoef (p := p) (rectangleModuli Jr k)
  have hsec' := Δ.hasNearbyRectangleSections_const hjl.ne hlo.ne hio.ne' hij.ne'
    (isNearlySymmetricPathFor_turnedPaths hP) (he i j hij.ne) hp hp' hJr.moved.turned hcoef' (p := p)
    (rectangleModuli (turnedFamily Jr) (turnClass k))
  refine
    { chart := exists_family_curveChart hp hp' hJr.moved hcoef hcoef' hNc hNo hNd hsec hsec'
        (Δ.hasBandRectangles hij.ne hlo.ne hio.ne hp hp' hcoef hJr.moved)
        (Δ.hasBandRectangles hjl.ne hio.ne' hij.ne' hp hp' hcoef' hJr.moved.turned)
        (hreg x y z v k hkβ 0 le_rfl hkμ) hkμ
        (hkμ.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
          (D.isCurveFamily_curve o) (D.pair i j hij.ne).crosses (D.pair i o hio.ne).crosses)
      first := hfirst
      second := hsecond
      third := hthird
      last := hlast
      upper := fun w ψ ψ' h h' hs U hU U' hU' => Δ.isGluedEnd_neckEndSet hij.ne hjl.ne hil.ne
        hlo.ne hio.ne (hJ i j) (hJ j l) (hJ i l) (hJ l o) (hJ i o) (F₁ := ⟨K₁, hK₁⟩)
        (F₂ := ⟨K₂, hK₂⟩) hp hp' (Δ.hasTriangleCoefficients hij.ne hjl.ne _ _ _ T)
        (Δ.hasTriangleCoefficients hil.ne hlo.ne _ _ _ T) (hfred i j l hij hjl)
        (hfred i l o hil hlo) (hindex i j l hij hjl) (hindex i l o hil hlo) hP hJr hlarge h
        h' hs hU hU' (hreg₁ _ _ _ _ _ hU) (hreg₂ _ _ _ _ _ hU')
        (he i j hij.ne).isClosedEmbedding.isEmbedding
      lower := fun w ψ ψ' h h' hs U hU U' hU' => Δ.isGluedEnd_lowerNeckEndSet hij.ne hjl.ne hjo.ne
        hlo.ne hio.ne (hJ i j) (hJ j l) (hJ j o) (hJ l o) (hJ i o) (F₃ := ⟨K₃, hK₃⟩)
        (F₄ := ⟨K₄, hK₄⟩) hp hp' (Δ.hasTriangleCoefficients hjl.ne hlo.ne _ _ _ T)
        (Δ.hasTriangleCoefficients hij.ne hjo.ne _ _ _ T) (hfred j l o hjl hlo)
        (hfred i j o hij hjo) (hindex j l o hjl hlo) (hindex i j o hij hjo) hP hJr hlo0
        (fun h h0 hh => hsmall h h0 hh.le) h h' hs hU hU' (hreg₃ _ _ _ _ _ hU)
        (hreg₄ _ _ _ _ _ hU') (he i j hij.ne).isClosedEmbedding.isEmbedding
      breaking := ?_ }
  intro w
  have hseq : ∀ t : ℕ → ℕ, D.IsSequenceUpTo Jr β x y z v fun n => (w (t n)).1 := fun t n =>
    ⟨k, (w (t n)).2, hkβ, 0, le_rfl, hkμ⟩
  have hlow : ∀ (a b c : Fin N) (hab : a < b) (hbc : b < c) {K : D.FamilyOn},
      IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked
        Δ.nearDiagonal Δ.metric (J a b) (J b c) (J a c) T K →
      HasRegularTriangles (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) p K →
      ∀ (r : D.Generator a b) (s : D.Generator b c) (m : D.Generator a c) (c' : D.TriClass r s m),
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c').Nonempty → D.IndexAtLeast c' 0 :=
    fun a b c hab hbc K hK hR _ _ _ c' ⟨u, hu⟩ => by
      obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve a)
        (D.isCurveFamily_curve b) (D.isCurveFamily_curve c) (D.transverse a b hab.ne)
        (D.transverse b c hbc.ne) (D.transverse a c (hab.trans hbc).ne) c'
      exact ⟨ν, hν, Δ.index_nonneg_of_mem (J := ⟨K, hK⟩) hab.ne hbc.ne (hab.trans hbc).ne (hJ a b)
        (hJ b c) (hJ a c) (hindex a b c hab hbc) hν hR hu⟩
  obtain ⟨s, hs, hlim | ⟨h₀, hh₀, hlim⟩⟩ :=
    exists_subseq_tendsto_atTop_or_nhds fun n => (height_pos_of_mem (w n)).le
  · obtain ⟨-, t, ht, hend⟩ := Δ.exists_subseq_rectangle_neck_end_of_index hK₁ hK₂ hlarge hJ
      hpos G he hij hjl hlo (hlow i j l hij hjl hK₁ hreg₁) (hlow i l o hil hlo hK₂ hreg₂) le_rfl
      hkμ (w ∘ s) hlim (fun n => hE k hkβ _ (w (s n)).2) fun n₀ hn₀ =>
        hsq_top _ (hseq fun n => s (n + n₀)) (hlim.comp (tendsto_add_atTop_nat n₀)) hn₀
          fun n => hE k hkβ _ (w (s (n + n₀))).2
    exact Or.inr ⟨s ∘ t, hs.comp ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hend))))⟩
  rcases hh₀.eq_or_lt with rfl | hh₀
  · obtain ⟨-, t, ht, hend⟩ := Δ.exists_subseq_rectangle_lower_end_of_index hK₃ hK₄ hsmall hJ
      hpos G he hij hjl hlo hlo0 (hlow j l o hjl hlo hK₃ hreg₃) (hlow i j o hij hjo hK₄ hreg₄)
      le_rfl hkμ (w ∘ s) hlim (fun n => hE k hkβ _ (w (s n)).2) fun n₀ hn₀ =>
        hsq_zero _ (hseq fun n => s (n + n₀)) (hlim.comp (tendsto_add_atTop_nat n₀))
          (fun n => (hn₀ n).symm)
          fun n => hE k hkβ _ (w (s (n + n₀))).2
    exact Or.inr ⟨s ∘ t, hs.comp ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hend))))⟩
  obtain ⟨t, ht, ⟨q, hq⟩ | ⟨-, hend⟩⟩ := Δ.exists_subseq_rectangle_tendsto_or_index_end hij hjl
    hlo hJr hJ hpos
    (fun _ _ _ _ _ hc hne ν hν => MultiDiagram.neg_one_le_rectangleIndex_upTo hij.ne hio.ne hreg
      hc hne hν)
    le_rfl hkμ hkβ G he (w ∘ s) hlim hh₀ (fun n => hE k hkβ _ (w (s n)).2)
    (hsq _ h₀ (hseq s) hlim hh₀ fun n => hE k hkβ _ (w (s n)).2)
  · exact Or.inl ⟨q, s ∘ t, hs.comp ht, hq⟩
  refine Or.inr ⟨s ∘ t, hs.comp ht, ?_⟩
  rcases hend with h | h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
    Or.inr (Or.inr (Or.inr (Or.inl h)))]

end MultiAnalyticData

end FloerAnalysis
