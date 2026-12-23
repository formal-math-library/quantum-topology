/-
The ends of the rectangles of a regular plumbed family.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiagramRectangleBand
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBreakingEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFamilyCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLowerNeckEnd
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNearbySections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckEnd
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedIndex

/-!
# The ends of a regular plumbed family

Let a family over rectangles be plumbed at large and at small heights from four regular families
over triangles, and let each rectangle of a `w`-free class of index at most `0` be regular in its
frame or in the turned one.  Then the rectangles of a counted class of index `0` are a curve,
pairs of counted triangles give ends at large and at small heights, and a sequence without limit
tends to one of the six kinds of configurations (Ozsváth and Szabó, §8.4.3).  With the gluing at
the four vertices these are all the ends.

## Main definitions

* `FloerAnalysis.MultiDiagram.HasRegularRectangles`: regular rectangles up to index `0`.

## Main results

* `FloerAnalysis.MultiDiagram.neg_one_le_rectangleIndex`: the bound on the index.
* `FloerAnalysis.MultiAnalyticData.hasRectangleEnds_of_regular`: the ends from the gluing.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis

namespace MultiDiagram

variable {N : ℕ} (D : MultiDiagram N) {i j l o : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Jr : RectangleFields D.Surface D.d}

/-- The rectangles of the classes of index at most `0` without winding about the basepoints are
regular in their frame or in the turned one, where they have height at least a fifth. -/
def HasRegularRectangles (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j l o : Fin N)
    (Jr : RectangleFields D.Surface D.d) : Prop :=
  ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
    (R : D.RectClass x y z v), (∀ m, HasRectangleWinding (D.w m) R 0) → ∀ μ, μ ≤ 0 →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
    ∀ q ∈ rectangleModuli Jr R,
      (1 / 5 ≤ q.1 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q) ∨
        1 / 5 ≤ dualHeight q.1 ∧ IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i)
          p (turnedFamily Jr) (turnPair q)

/-- **No rectangle of a regular family has a class of index less than `-1`.** -/
theorem neg_one_le_rectangleIndex (hij : i ≠ j) (hio : i ≠ o)
    (hreg : D.HasRegularRectangles p i j l o Jr) {x : D.Generator i j}
    {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o} {R : D.RectClass x y z v}
    (hR : ∀ m, HasRectangleWinding (D.w m) R 0) (hne : Nonempty ↥(rectangleModuli Jr R)) {ν : ℤ}
    (hν : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R ν) :
    -1 ≤ ν := by
  by_contra! hlt
  exact hlt.not_ge (index_add_one_nonneg_of_family
    (fun q hq => (hreg x y z v R hR ν (by omega) hν q hq).imp_right And.right) hν
    (hν.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve o)
      (D.pair i j hij).crosses (D.pair i o hio).crosses) (nonempty_coe_sort.1 hne))

end MultiDiagram

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Jr : RectangleFields D.Surface D.d}

/-- **The ends of a counted class of index zero.**  For a plumbed family with regular rectangles
and gluing at the vertices, they are those of
`HasRectangleEnds`. -/
theorem hasRectangleEnds_of_regular (hadm : D.IsAdmissible) {Z : Finset D.Surface}
    (hZ : ∀ q ∈ Z, q ∉ ⋃ e, ⋃ c, range (D.curve e c)) {A : ∀ a b, D.Generator a b → ℚ}
    (hA : D.IsLevelSystem Z A) (hij : i < j) (hjl : j < l) (hlo : l < o) (hp : 2 < p)
    (hp' : p ≠ ⊤) {J : Fin N → Fin N → D.PathOn}
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpos : ∀ a b, a < b → D.HasPositiveDiscs a b (J a b))
    {σ : ℝ → ℝ} (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {C : ℝ≥0} (htame : ∀ q ∈ rectangleDomain, IsTamedField Δ.metric G Δ.nearDiagonal C (Jr q))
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
    (hreg : D.HasRegularRectangles p i j l o Jr)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {k : D.RectClass x y z v} (hk : D.IsCountedRectangle Z A 0 k)
    (hfirst : ∀ x' (φ : D.DiscClass x x') (R : D.RectClass x' y z v),
      IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ →
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 →
      D.IsCountedRectangle Z A (-1) R → spliceRectangleFirst φ R = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 x'.1 φ, ∀ q ∈ rectangleModuli Jr R,
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 0
        q.1 q.2 (Duality.halfTurn u)))
    (hsecond : ∀ y' (φ : D.DiscClass y y') (R : D.RectClass x y' z v),
      IsWFree (range ∘ D.curve j) (range ∘ D.curve l) D.w φ →
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1 →
      D.IsCountedRectangle Z A (-1) R → spliceRectangleSecond φ R = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) y.1 y'.1 φ, ∀ q ∈ rectangleModuli Jr R,
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 1
        q.1 q.2 (Duality.halfTurn u)))
    (hthird : ∀ z' (φ : D.DiscClass z z') (R : D.RectClass x y z' v),
      IsWFree (range ∘ D.curve l) (range ∘ D.curve o) D.w φ →
      IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1 →
      D.IsCountedRectangle Z A (-1) R → spliceRectangleThird φ R = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) z.1 z'.1 φ, ∀ q ∈ rectangleModuli Jr R,
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 2
        q.1 q.2 (Duality.halfTurn u)))
    (hlast : ∀ v' (φ : D.DiscClass v' v) (R : D.RectClass x y z v'),
      IsWFree (range ∘ D.curve i) (range ∘ D.curve o) D.w φ →
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1 →
      D.IsCountedRectangle Z A (-1) R → spliceRectangleLast R φ = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve o)) v'.1 v.1 φ, ∀ q ∈ rectangleModuli Jr R,
      letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
        (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
      IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 3
        q.1 q.2 u)) :
    D.HasRectangleEnds (he i j hij.ne).isClosedEmbedding.isEmbedding Z A J Jr K₁ K₂ K₃ K₄ k := by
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
        (fun q hq => (hreg x y z v k hk.1 0 le_rfl hk.2.1 q hq).imp_right And.right) hk.2.1
        (hk.2.1.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
          (D.isCurveFamily_curve o) (D.pair i j hij.ne).crosses (D.pair i o hio.ne).crosses)
      first := fun x' φ R h => hfirst x' φ R h.1 h.2
      second := fun y' φ R h => hsecond y' φ R h.1 h.2
      third := fun z' φ R h => hthird z' φ R h.1 h.2
      last := fun v' φ R h => hlast v' φ R h.1 h.2
      upper := fun w ψ ψ' h h' hs U hU U' hU' => Δ.isGluedEnd_neckEndSet hij.ne hjl.ne hil.ne
        hlo.ne hio.ne (hJ i j) (hJ j l) (hJ i l) (hJ l o) (hJ i o) (F₁ := ⟨K₁, hK₁⟩)
        (F₂ := ⟨K₂, hK₂⟩) hp hp' (Δ.hasTriangleCoefficients hij.ne hjl.ne _ _ _ T)
        (Δ.hasTriangleCoefficients hil.ne hlo.ne _ _ _ T) (hfred i j l hij hjl)
        (hfred i l o hil hlo) (hindex i j l hij hjl) (hindex i l o hil hlo) hP hJr hlarge h.2.1
        h'.2.1 hs hU hU' (hreg₁ _ _ _ _ _ hU) (hreg₂ _ _ _ _ _ hU')
        (he i j hij.ne).isClosedEmbedding.isEmbedding
      lower := fun w ψ ψ' h h' hs U hU U' hU' => Δ.isGluedEnd_lowerNeckEndSet hij.ne hjl.ne hjo.ne
        hlo.ne hio.ne (hJ i j) (hJ j l) (hJ j o) (hJ l o) (hJ i o) (F₃ := ⟨K₃, hK₃⟩)
        (F₄ := ⟨K₄, hK₄⟩) hp hp' (Δ.hasTriangleCoefficients hjl.ne hlo.ne _ _ _ T)
        (Δ.hasTriangleCoefficients hij.ne hjo.ne _ _ _ T) (hfred j l o hjl hlo)
        (hfred i j o hij hjo) (hindex j l o hjl hlo) (hindex i j o hij hjo) hP hJr hlo0
        (fun h h0 hh => hsmall h h0 hh.le) h.2.1 h'.2.1 hs hU hU' (hreg₃ _ _ _ _ _ hU)
        (hreg₄ _ _ _ _ _ hU') (he i j hij.ne).isClosedEmbedding.isEmbedding
      breaking := ?_ }
  intro w
  have hlow : ∀ (a b c : Fin N) (hab : a < b) (hbc : b < c) {K : D.FamilyOn},
      IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked
        Δ.nearDiagonal Δ.metric (J a b) (J b c) (J a c) T K →
      HasRegularTriangles (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) p K →
      ∀ (r : D.Generator a b) (s : D.Generator b c) (m : D.Generator a c) (c' : D.TriClass r s m),
      IsWFreeTriangle D.w c' → (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c').Nonempty →
      ∀ ν, IsTriangleIndex (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) c' ν →
        0 ≤ ν :=
    fun a b c hab hbc K hK hR _ _ _ _ _ ⟨u, hu⟩ ν hν => Δ.index_nonneg_of_mem (J := ⟨K, hK⟩) hab.ne
      hbc.ne (hab.trans hbc).ne (hJ a b) (hJ b c) (hJ a c) (hindex a b c hab hbc) hν hR hu
  refine (Δ.rectangle_breaking hadm hZ hA hij hjl hlo hJr hJ hpos G htame hK₁ hK₂ hlarge
    (fun _ _ _ _ c hc hne ν hν => D.neg_one_le_rectangleIndex hij.ne hio.ne hreg hc hne hν)
    (hlow i j l hij hjl hK₁ hreg₁) (hlow i l o hil hlo hK₂ hreg₂) he hk hlo0 hK₃ hK₄ hsmall
    (hlow j l o hjl hlo hK₃ hreg₃) (hlow i j o hij hjo hK₄ hreg₄) w).imp id ?_
  rintro ⟨s, hs, ⟨x', φ, R, h₁, h₂, h⟩ | ⟨y', φ, R, h₁, h₂, h⟩ | ⟨z', φ, R, h₁, h₂, h⟩ |
    ⟨v', φ, R, h₁, h₂, h⟩ | ⟨w', ψ, ψ', h₁, h₂, h₃, h₄, h⟩ | ⟨w', ψ, ψ', h₁, h₂, h₃, h₄, h⟩⟩
  · exact ⟨s, hs, .inl ⟨x', φ, R, ⟨h₁, h₂⟩, h⟩⟩
  · exact ⟨s, hs, .inr <| .inl ⟨y', φ, R, ⟨h₁, h₂⟩, h⟩⟩
  · exact ⟨s, hs, .inr <| .inr <| .inl ⟨z', φ, R, ⟨h₁, h₂⟩, h⟩⟩
  · exact ⟨s, hs, .inr <| .inr <| .inr <| .inl ⟨v', φ, R, ⟨h₁, h₂⟩, h⟩⟩
  · exact ⟨s, hs, .inr <| .inr <| .inr <| .inr <| .inl
      ⟨w', ψ, ψ', ⟨h₁, h₂, trivial⟩, ⟨h₃, h₄, trivial⟩, h⟩⟩
  · exact ⟨s, hs, .inr <| .inr <| .inr <| .inr <| .inr
      ⟨w', ψ, ψ', ⟨h₁, h₂, trivial⟩, ⟨h₃, h₄, trivial⟩, h⟩⟩

end MultiAnalyticData

end FloerAnalysis
