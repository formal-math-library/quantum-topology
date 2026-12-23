/-
Finiteness of the counted rectangles of index minus one of a regular family.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClassFinite
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndsOfRegular
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuliFinite

/-!
# Finiteness of the counted rectangles

Let the rectangles of a family be regular, and let those of index at most minus one without
windings about the basepoints have heights in a compact interval of positive numbers.  Then in
index minus one the counted classes with rectangles are finitely many and each has finitely many
rectangles (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.discreteTopology_rectangleModuli`: discreteness.
* `FloerAnalysis.MultiAnalyticData.finite_countedRectangleModuli`: finitely many rectangles.
* `FloerAnalysis.MultiAnalyticData.finite_countedRectangleClasses`: finitely many classes.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

include Δ in
/-- **Discreteness.**  The rectangles of a class of index minus one are discrete if each is regular
in one of its two readings. -/
theorem discreteTopology_rectangleModuli (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    {P : Fin 4 → D.PathOn} {σ : ℝ → ℝ} {Jr : RectangleFields D.Surface D.d}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {R : D.RectClass x y z v}
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    (hreg : ∀ q ∈ rectangleModuli Jr R,
      (1 / 5 ≤ q.1 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q) ∨
        IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
          (turnPair q)) : DiscreteTopology ↥(rectangleModuli Jr R) := by
  have hcoef := Δ.hasRectangleCoefficients hij hjl hlo P
    ![fun _ => 0, fun _ => 0, σ, fun _ => 0]
  have hcoef' := Δ.hasRectangleCoefficients hjl hlo hio.symm
    (turnedPaths P)
    (turnedShifts ![fun _ => 0, fun _ => 0, σ, fun _ => 0])
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  have hsec := Δ.hasNearbyRectangleSections_const hij hjl hlo hio hP (he i j hij) hp
    hp' hJr.moved hcoef (p := p) (rectangleModuli Jr R)
  have hsec' := Δ.hasNearbyRectangleSections_const hjl hlo hio.symm hij.symm
    (isNearlySymmetricPathFor_turnedPaths hP) (he i j hij) hp hp' hJr.moved.turned hcoef'
    (p := p) (rectangleModuli (turnedFamily Jr) (turnClass R))
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  exact discreteTopology_family hp hp' hJr.moved hcoef hcoef' hNc hNo hNd hsec hsec'
    (Δ.hasBandRectangles hij hlo hio hp hp' hcoef hJr.moved)
    (Δ.hasBandRectangles hjl hio.symm hij.symm hp hp' hcoef' hJr.moved.turned)
    hreg hμ (hμ.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve o) (D.pair i j hij).crosses (D.pair i o hio).crosses)

variable (hadm : D.IsAdmissible) (hij : i < j) (hjl : j < l) (hlo : l < o)
  {Z : Finset D.Surface} {A : ∀ e e', D.Generator e e' → ℚ} {σ : ℝ → ℝ}
  {J : Fin N → Fin N → D.PathOn} {Jr : RectangleFields D.Surface D.d}
  (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {C : ℝ≥0} (htame : ∀ q ∈ rectangleDomain, IsTamedField Δ.metric G Δ.nearDiagonal C (Jr q))
  {a b : ℝ} (ha : 0 < a)
  (hbounds : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) (R : D.RectClass x y z v), (∀ m, HasRectangleWinding (D.w m) R 0) →
    ∀ μ, μ ≤ -1 → Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      R μ → ∀ q ∈ rectangleModuli Jr R, q.1 ∈ Icc a b)

include hadm hij hjl hlo hJr hJ G htame ha hbounds

/-- **Finitely many classes**: the counted classes of index minus one with rectangles. -/
theorem finite_countedRectangleClasses (x : D.Generator i j) (y : D.Generator j l)
    (z : D.Generator l o) (v : D.Generator i o) (n : ℕ) :
    {R : D.RectClass x y z v | D.IsCountedRectangle Z A (-1) R ∧
      Nonempty ↥(rectangleModuli Jr R) ∧
      ∀ q ∈ Δ.marked, ∀ M, HasRectangleWinding q R M → M ≤ (n : ℤ)}.Finite :=
  (Δ.finite_rectangleClasses_Icc hij.ne hjl.ne hlo.ne ((hij.trans hjl).trans hlo).ne
    (hij.trans hjl).ne hJr (fun m => by fin_cases m <;> exact hJ _ _) G hadm htame x y z v
    (b := b) ha).subset fun R ⟨hR, ⟨q, hq⟩, _⟩ =>
      ⟨hR.1, q, hq, hbounds x y z v R hR.1 _ le_rfl hR.2.1 q hq⟩

/-- **Finitely many rectangles**: a counted class of index minus one. -/
theorem finite_countedRectangleModuli (hZ : ∀ q ∈ Z, q ∉ ⋃ e, ⋃ c, range (D.curve e c))
    (hA : D.IsLevelSystem Z A) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hpos : ∀ a b, a < b → D.HasPositiveDiscs a b (J a b))
    (hreg : D.HasRegularRectangles p i j l o Jr) {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} {R : D.RectClass x y z v}
    (hR : D.IsCountedRectangle Z A (-1) R) : Finite ↥(rectangleModuli Jr R) := by
  have hio := (hij.trans hjl).trans hlo
  have := Δ.discreteTopology_rectangleModuli hij.ne hjl.ne hlo.ne hio.ne hJr
    (fun m => by fin_cases m <;> exact hJ _ _) hp hp' hR.2.1
    fun q hq => (hreg x y z v R hR.1 (-1) (by norm_num) hR.2.1 q hq).imp_right And.right
  have hmem := fun w : ↥(rectangleModuli Jr R) =>
    hbounds x y z v R hR.1 _ le_rfl hR.2.1 w.1 w.2
  refine Δ.finite_rectangleModuli hadm hZ hA hij hjl hlo hJr hJ hpos G htame
    (fun _ _ _ _ c hc hne ν hν => D.neg_one_le_rectangleIndex hij.ne hio.ne hreg hc hne hν)
    (by norm_num) hR (fun w hw => ?_) fun w hw => ?_
  · obtain ⟨n, hn⟩ := (hw.eventually_gt_atTop b).exists
    exact hn.not_ge (hmem (w n)).2
  · exact ha.not_ge (ge_of_tendsto' hw fun n => (hmem (w n)).1)

end FloerAnalysis.MultiAnalyticData

end
