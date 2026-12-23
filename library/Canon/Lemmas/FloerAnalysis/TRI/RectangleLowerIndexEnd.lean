/-
Rectangles of height tending to zero, told apart by the index alone.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.EndsBound
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLowerThreshold

/-!
# Rectangles of small height by index

At small heights the family is the flipped model of two families over triangles.  When every
non-constant disc of the five paths has index at least one and every triangle of the two families
index at least zero, whatever their multiplicities at the basepoints, a class of index at most zero
that splits at small height is a second pair of triangles of index zero.  Turned, its rectangles
with small squares and bounded energy come near such a pair, so below one height the turns of the
rectangles of index at most zero that wind at most `β` times about each basepoint are regular of
index zero (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_subseq_flipped_index_pair`: one pair for classes that
  may vary.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_lower_end_of_index`: the end.
* `FloerAnalysis.MultiAnalyticData.exists_height_isRegularRectangle_turned_of_index`: the
  threshold.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open GLUB (stripPointIn)
open CornerBreaking
open MultiDiagram (IndexAtLeast.spliceFirst IndexAtLeast.spliceSecond IndexAtLeast.spliceThird)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {J : Fin N → Fin N → D.PathOn}
  {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
  {K₃ K₄ : D.FamilyOn} {T lo : ℝ}
  (hK₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃)
  (hK₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄)
  (hJT : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
    Jr (h, z) = flippedFamily h K₃ K₄ z)
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b))
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

include hK₃ hK₄ hJT hJ hpos

/-- **Rectangles of index at most zero and height tending to zero are, turned, near one pair of
triangles of index zero,** when their energy is bounded and they have small squares: a subsequence
lies in the class of such a pair.  The classes may vary. -/
theorem exists_subseq_flipped_index_pair (hij : i < j) (hjl : j < l) (hlo : l < o)
    (hlow₃ : ∀ (p : D.Generator j l) (r : D.Generator l o) (m : D.Generator j o)
      (c : D.TriClass p r m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ c).Nonempty →
      D.IndexAtLeast c 0)
    (hlow₄ : ∀ (p : D.Generator i j) (r : D.Generator j o) (m : D.Generator i o)
      (c : D.TriClass p r m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ c).Nonempty →
      D.IndexAtLeast c 0)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {R : ℕ → D.RectClass x y z v}
    (hR : ∀ n, ∃ μ ≤ 0,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R n) μ)
    {q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : ∀ n, q n ∈ rectangleModuli Jr (R n)) (hh : Tendsto (fun n => (q n).1) atTop (𝓝 0))
    (hle : ∀ n, (q n).1 ≤ min lo 1)
    (hbig : ∀ n, 2 * |T| + 10 ≤ 2 * dualModulus ((q n).1 / 2))
    {E : ℝ≥0} (hE : ∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E)
    (hsq : HasSmallFlippedSquares e (fun n => (q n).1)
      (fun n => 2 * dualModulus ((q n).1 / 2)) fun n => (q n).2) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ (p : D.Generator j o) (ψ : D.TriClass y z p) (ψ' : D.TriClass x p v),
        IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) ψ 0 ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) ψ' 0 ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
          (spliceSecondPair ψ ψ') 0 ∧
        (∀ n, R (s n) = spliceSecondPair ψ ψ') ∧
        ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ ψ,
        ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ ψ', ∀ ε > 0, ∀ᶠ n in atTop,
          IsNearSplit (fun σ t => U (stripPointIn σ t))
            (fun σ t => turnedUpperTriangle U' (stripPointIn σ t)) ε (dualHeight (q (s n)).1)
            fun σ t => (q (s n)).2 (turnMap (dualHeight (q (s n)).1) (stripPointIn σ t)) := by
  have hjo := hjl.trans hlo
  have hio := hij.trans hjo
  obtain ⟨s, hs, p, b₁, b₂, c₁, c₂, hB₁, hB₂, hsp, hend⟩ :=
    Δ.exists_subseq_rectangle_flipped_splice (J := J) hij.ne hjl.ne hlo.ne hio.ne hjo.ne hK₃ hK₄
      hJT hJ G he hq hh hle hbig hE hsq
      (fun b p r m c => D.IndexAtLeast (x := p) (y := r) (v := m) c b)
      (fun p r m c hne => by simpa using hlow₃ p r m c hne)
      (fun b p p' r m δ c hd hB => by
        simpa using IndexAtLeast.spliceFirst hjl.ne hlo.ne hjo.ne (hpos j l hjl) hd hB)
      (fun b p r r' m δ c hd hB => by
        simpa using IndexAtLeast.spliceSecond hjl.ne hlo.ne hjo.ne (hpos l o hlo) hd hB)
      (fun b p r m m' δ c hd hB => by
        simpa using IndexAtLeast.spliceThird hjl.ne hlo.ne hjo.ne (hpos j o hjo) hd hB)
      (fun b p r m c => D.IndexAtLeast (x := p) (y := r) (v := m) c b)
      (fun p r m c hne => by simpa using hlow₄ p r m c hne)
      (fun b p p' r m δ c hd hB => by
        simpa using IndexAtLeast.spliceFirst hij.ne hjo.ne hio.ne (hpos i j hij) hd hB)
      (fun b p r m m' δ c hd hB => by
        simpa using IndexAtLeast.spliceThird hij.ne hjo.ne hio.ne (hpos i o hio) hd hB)
  obtain ⟨ν₁, hν₁, hle₁⟩ := hB₁
  obtain ⟨ν₂, hν₂, hle₂⟩ := hB₂
  have hadd := Polygon.isRectangleClassIndex_spliceSecondPair (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
    (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse j o hjo.ne)
    (D.transverse l o hlo.ne) (D.transverse i o hio.ne) hν₁ hν₂
  obtain ⟨μ, hμ, hidx⟩ := hR (s 0)
  have hsum := rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne (hsp 0 ▸ hidx) hadd
  obtain rfl : b₁ = 0 := by omega
  obtain rfl : b₂ = 0 := by omega
  obtain rfl : ν₁ = 0 := by omega
  obtain rfl : ν₂ = 0 := by omega
  exact ⟨s, hs, p, c₁, c₂, hν₁, hν₂, by simpa using hadd, hsp, hend rfl rfl⟩

/-- **Rectangles of height tending to zero enter the end of one pair of triangles of index zero.**
For a class of index `μ ≤ 0`, rectangles of bounded energy with small squares whose heights tend
to zero have a subsequence that, turned, is in every neighbourhood of one such pair, and `μ` is
zero. -/
theorem exists_subseq_rectangle_lower_end_of_index (hij : i < j) (hjl : j < l) (hlo : l < o)
    (hlo0 : 0 < lo)
    (hlow₃ : ∀ (p : D.Generator j l) (r : D.Generator l o) (m : D.Generator j o)
      (c : D.TriClass p r m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ c).Nonempty →
      D.IndexAtLeast c 0)
    (hlow₄ : ∀ (p : D.Generator i j) (r : D.Generator j o) (m : D.Generator i o)
      (c : D.TriClass p r m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ c).Nonempty →
      D.IndexAtLeast c 0)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {μ : ℤ} (hμ : μ ≤ 0) {k : D.RectClass x y z v}
    (hk : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k μ)
    {E : ℝ≥0} (w : ℕ → ↥(rectangleModuli Jr k))
    (hh : Tendsto (fun n => (w n).1.1) atTop (𝓝 0))
    (hE : ∀ n, energy G (ball 0 1) (diskExtension (w n).1.2) ≤ E)
    (hsq : ∀ n₀, (∀ n, (w (n + n₀)).1.1 ≤ min lo 1 ∧
        2 * |T| + 10 ≤ 2 * dualModulus ((w (n + n₀)).1.1 / 2)) →
      HasSmallFlippedSquares e (fun n => (w (n + n₀)).1.1)
        (fun n => 2 * dualModulus ((w (n + n₀)).1.1 / 2)) fun n => (w (n + n₀)).1.2) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    μ = 0 ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ (p : D.Generator j o) (ψ : D.TriClass y z p) (ψ' : D.TriClass x p v),
        IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) ψ 0 ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) ψ' 0 ∧
        spliceSecondPair ψ ψ' = k ∧ ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ ψ,
        ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ ψ', ∀ ε > 0, ∀ᶠ n in atTop,
          w (s n) ∈ lowerNeckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) U
            (turnedUpperTriangle U') ε := by
  have hR := tendsto_two_mul_dualModulus.comp
    (tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall fun n => (w n).2.1⟩)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hh.eventually_le_const (lt_min hlo0 one_pos)).and
    (hR.eventually_ge_atTop (2 * |T| + 10)))
  have hge := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  obtain ⟨s, hs, p, ψ, ψ', hψ, hψ', h0, hsp, hend⟩ :=
    Δ.exists_subseq_flipped_index_pair hK₃ hK₄ hJT hJ hpos G he hij hjl hlo hlow₃ hlow₄
      (R := fun _ => k) (fun _ => ⟨μ, hμ, hk⟩) (fun n => (w (n + n₀)).2)
      (hh.comp (tendsto_add_atTop_nat n₀)) (fun n => (hge n).1) (fun n => (hge n).2)
      (fun n => hE (n + n₀)) (hsq n₀ hge)
  exact ⟨rectangleClassIndex_unique hij.ne hjl.ne hlo.ne ((hij.trans hjl).trans hlo).ne
    (hsp 0 ▸ hk) h0, fun n => s n + n₀, fun a b hab => Nat.add_lt_add_right (hs hab) n₀, p, ψ, ψ',
    hψ, hψ', (hsp 0).symm, hend⟩

include G he in
/-- **Below one height the turns of rectangles of index at most zero are regular of index zero,**
for the classes that wind at most `β` times about each basepoint, when their energy is bounded
for each four corners, such sequences have small squares and the triangles of the two families
are regular. -/
theorem exists_height_isRegularRectangle_turned_of_index (hij : i < j) (hjl : j < l) (hlo : l < o)
    (hlo0 : 0 < lo) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred₃ : HasTriangleFredholm (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T p)
    (hfred₄ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T p)
    (hindex₃ : HasTriangleFredholmIndex (range ∘ D.curve j) (range ∘ D.curve l)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T p)
    (hindex₄ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T p)
    (hreg₃ : HasRegularTriangles (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) p K₃)
    (hreg₄ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) p K₄)
    {σ : ℝ → ℝ}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
    (hcoef : HasRectangleCoefficients (D.curve j) (D.curve l) (D.curve o) (D.curve i)
      Δ.nearDiagonal Δ.metric (turnedPaths ![J i j, J j l, J l o, J i o])
      (turnedShifts ![fun _ => 0, fun _ => 0, σ, fun _ => 0]))
    (β : ℕ)
    (hE : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o), ∃ E : ℝ≥0, ∀ R : D.RectClass x y z v,
      (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
      ∀ a ∈ rectangleModuli Jr R, energy G (ball 0 1) (diskExtension a.2) ≤ E)
    (hsq : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o)
      (q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (R : ℕ → D.RectClass x y z v),
      (∀ n m r, HasRectangleWinding (D.w m) (R n) r → r ≤ (β : ℤ)) →
      (∀ n, ∃ μ ≤ 0,
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R n) μ) →
      (∀ n, q n ∈ rectangleModuli Jr (R n)) → Tendsto (fun n => (q n).1) atTop (𝓝 0) →
      (∀ n, (q n).1 ≤ min lo 1 ∧ 2 * |T| + 10 ≤ 2 * dualModulus ((q n).1 / 2)) →
      ∀ E : ℝ≥0, (∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) →
      HasSmallFlippedSquares e (fun n => (q n).1) (fun n => 2 * dualModulus ((q n).1 / 2))
        fun n => (q n).2) :
    ∃ L > 0, ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v),
      (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, q.1 ≤ L → μ = 0 ∧
        IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
          (turnPair q) := by
  have hjo := hjl.trans hlo
  have hio := hij.trans hjo
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have hlow₃ : ∀ (a : D.Generator j l) (b : D.Generator l o) (m : D.Generator j o)
      (c : D.TriClass a b m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ c).Nonempty →
      D.IndexAtLeast c 0 := fun a b m c ⟨u, hu⟩ => by
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.transverse j l hjl.ne)
      (D.transverse l o hlo.ne) (D.transverse j o hjo.ne) c
    exact ⟨ν, hν, Δ.index_nonneg_of_mem (J := ⟨K₃, hK₃⟩) hjl.ne hlo.ne hjo.ne
      (hJ j l) (hJ l o) (hJ j o) hindex₃ hν hreg₃ hu⟩
  have hlow₄ : ∀ (a : D.Generator i j) (b : D.Generator j o) (m : D.Generator i o)
      (c : D.TriClass a b m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ c).Nonempty →
      D.IndexAtLeast c 0 := fun a b m c ⟨u, hu⟩ => by
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve o) (D.transverse i j hij.ne)
      (D.transverse j o hjo.ne) (D.transverse i o hio.ne) c
    exact ⟨ν, hν, Δ.index_nonneg_of_mem (J := ⟨K₄, hK₄⟩) hij.ne hjo.ne hio.ne
      (hJ i j) (hJ j o) (hJ i o) hindex₄ hν hreg₄ hu⟩
  -- one bound for each of the finitely many tuples of vertices
  suffices h : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o), ∃ L > 0, ∀ R : D.RectClass x y z v,
      (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, q.1 ≤ L → μ = 0 ∧
        IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
          (turnPair q) by
    have : Finite (D.Generator i j) := (D.pair i j hij.ne).finite_generator
    have : Finite (D.Generator j l) := (D.pair j l hjl.ne).finite_generator
    have : Finite (D.Generator l o) := (D.pair l o hlo.ne).finite_generator
    have : Finite (D.Generator i o) := (D.pair i o hio.ne).finite_generator
    choose L hL0 hL using h
    obtain ⟨b, hb⟩ := (finite_range fun t : D.Generator i j × D.Generator j l ×
      D.Generator l o × D.Generator i o => (L t.1 t.2.1 t.2.2.1 t.2.2.2)⁻¹).bddAbove
    refine ⟨(max b 1)⁻¹, by positivity, fun x y z v R hR μ hμ hi q hq hle =>
      hL x y z v R hR μ hμ hi q hq (hle.trans ?_)⟩
    exact inv_le_of_inv_le₀ (hL0 x y z v) ((hb ⟨(x, y, z, v), rfl⟩).trans (le_max_left _ _))
  intro x y z v
  by_contra hcon
  push Not at hcon
  choose R hR μ hμ hi q hq hle hbad using fun n : ℕ =>
    hcon (min lo (((n : ℝ) + 1)⁻¹)) (lt_min hlo0 (by positivity))
  obtain ⟨E, hE⟩ := hE x y z v
  have hpq : ∀ n, 0 < (q n).1 := fun n => (hq n).1
  have hh : Tendsto (fun n => (q n).1) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hpq n).le) (fun n => (hle n).trans (min_le_right _ _))
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hh.eventually_le_const (lt_min hlo0 one_pos)).and
    ((tendsto_two_mul_dualModulus.comp
      (tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall hpq⟩)).eventually_ge_atTop
        (2 * |T| + 10)))
  have hge := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  have hidx := fun n => (⟨μ (n + n₀), hμ _, hi _⟩ : ∃ ν ≤ 0,
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R (n + n₀)) ν)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨s, hs, w', ψ, ψ', hψi, hψi', h0, hsp, U, hU, U', hU', hev⟩ :=
    Δ.exists_subseq_flipped_index_pair hK₃ hK₄ hJT hJ hpos G he hij hjl hlo hlow₃ hlow₄ hidx
      (fun n => hq (n + n₀)) (hh.comp (tendsto_add_atTop_nat n₀)) (fun n => (hge n).1)
      (fun n => (hge n).2) (fun n => hE _ (hR _) _ (hq (n + n₀)))
      (hsq x y z v (fun n => q (n + n₀)) (fun n => R (n + n₀)) (fun n => hR _) hidx
        (fun n => hq _) (hh.comp (tendsto_add_atTop_nat n₀)) hge E
        fun n => hE _ (hR _) _ (hq (n + n₀)))
  obtain ⟨ε, hε, hregular⟩ := Δ.exists_forall_isRegularRectangle_of_mem_lowerNeckEndSet hij.ne
    hjl.ne hjo.ne hlo.ne hio.ne (hJ i j) (hJ j l) (hJ j o) (hJ l o) (hJ i o)
    (F₃ := ⟨K₃, hK₃⟩) (F₄ := ⟨K₄, hK₄⟩) hp hp' (Δ.hasTriangleCoefficients hjl.ne hlo.ne _ _ _ T)
    (Δ.hasTriangleCoefficients hij.ne hjo.ne _ _ _ T) hfred₃ hfred₄ hindex₃ hindex₄ hP hcoef hJr
    hlo0 (fun h h0 hh => hJT h h0 hh.le) hψi hψi' rfl hU hU' (hreg₃ _ _ _ _ _ hU)
    (hreg₄ _ _ _ _ _ hU') (he i j hij.ne).isClosedEmbedding.isEmbedding
  obtain ⟨n, hn⟩ := (hev ε hε).exists
  exact hbad (s n + n₀)
    (rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne (hsp n ▸ hi (s n + n₀)) h0)
    (hregular ⟨q (s n + n₀), hsp n ▸ hq (s n + n₀)⟩ hn)

end FloerAnalysis.MultiAnalyticData
