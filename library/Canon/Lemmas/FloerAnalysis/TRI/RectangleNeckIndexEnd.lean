/-
Rectangles of growing height, told apart by the index alone.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.EndsBound
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckThreshold

/-!
# Rectangles of growing height by index

Let every non-constant disc of the five paths have index at least one and every triangle of the
two families at large heights index at least zero, whatever their multiplicities at the
basepoints.  A class of rectangles of index at most zero that splits at large height then consists
of two triangles of index zero and no disc.  So rectangles of such a class with small squares and
bounded energy enter the end of one such pair, and beyond one height the rectangles of index at
most zero that wind at most `β` times about each basepoint are regular of index zero (Ozsváth and
Szabó, §8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_index_pair`: one pair for classes that
  may vary.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_neck_end_of_index`: the end.
* `FloerAnalysis.MultiAnalyticData.exists_height_isRegularRectangle_of_index`: the threshold.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open GLUB (stripPointIn)
open MultiDiagram (IndexAtLeast.spliceFirst IndexAtLeast.spliceSecond IndexAtLeast.spliceThird)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {J : Fin N → Fin N → D.PathOn} {Jr : RectangleFields D.Surface D.d} {K₁ K₂ : D.FamilyOn}
  {T TJ : ℝ}
  (hK₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁)
  (hK₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂)
  (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain →
    Jr (2 * S, z) = rectangleFamily S K₁ K₂ z)
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b))
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

include hK₁ hK₂ hJT hJ hpos

/-- **Rectangles of index at most zero and growing height are near one pair of triangles of index
zero,** when their energy is bounded and they have small squares: a subsequence lies in the class
of such a pair and is eventually near it.  The classes may vary. -/
theorem exists_subseq_rectangle_index_pair (hij : i < j) (hjl : j < l) (hlo : l < o)
    (hlow₁ : ∀ (p : D.Generator i j) (r : D.Generator j l) (m : D.Generator i l)
      (c : D.TriClass p r m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ c).Nonempty →
      D.IndexAtLeast c 0)
    (hlow₂ : ∀ (p : D.Generator i l) (r : D.Generator l o) (m : D.Generator i o)
      (c : D.TriClass p r m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ c).Nonempty →
      D.IndexAtLeast c 0)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {R : ℕ → D.RectClass x y z v}
    (hR : ∀ n, ∃ μ ≤ 0,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R n) μ)
    {q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : ∀ n, q n ∈ rectangleModuli Jr (R n)) (hh : Tendsto (fun n => (q n).1) atTop atTop)
    (hge : ∀ n, max (2 * TJ + 1) (2 * |T| + 10) ≤ (q n).1)
    {E : ℝ≥0} (hE : ∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E)
    (hsq : HasSmallRectangleSquares e (fun n => (q n).1) (fun _ => 0) fun n => (q n).2) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ (p : D.Generator i l) (ψ : D.TriClass x y p) (ψ' : D.TriClass p z v),
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) ψ' 0 ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
          (spliceFirstPair ψ ψ') 0 ∧
        (∀ n, R (s n) = spliceFirstPair ψ ψ') ∧
        ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ ψ,
        ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ ψ', ∀ ε > 0, ∀ᶠ n in atTop,
          IsNearSplit (fun σ t => U (stripPointIn σ t)) (fun σ t => U' (stripPointIn σ t)) ε
            (q (s n)).1 fun σ t => (q (s n)).2 (stripPointIn σ t) := by
  have hil := hij.trans hjl
  have hio := hil.trans hlo
  obtain ⟨s, hs, p, b₁, b₂, c₁, c₂, hB₁, hB₂, hsp, hend⟩ :=
    Δ.exists_subseq_rectangle_neck_splice (J := J) hij.ne hjl.ne hlo.ne hio.ne hil.ne hK₁ hK₂ hJT
      hJ G he hq hh hge hE hsq
      (fun b p r m c => D.IndexAtLeast (x := p) (y := r) (v := m) c b)
      (fun p r m c hne => by simpa using hlow₁ p r m c hne)
      (fun b p p' r m δ c hd hB => by
        simpa using IndexAtLeast.spliceFirst hij.ne hjl.ne hil.ne (hpos i j hij) hd hB)
      (fun b p r r' m δ c hd hB => by
        simpa using IndexAtLeast.spliceSecond hij.ne hjl.ne hil.ne (hpos j l hjl) hd hB)
      (fun b p r m m' δ c hd hB => by
        simpa using IndexAtLeast.spliceThird hij.ne hjl.ne hil.ne (hpos i l hil) hd hB)
      (fun b p r m c => D.IndexAtLeast (x := p) (y := r) (v := m) c b)
      (fun p r m c hne => by simpa using hlow₂ p r m c hne)
      (fun b p r r' m δ c hd hB => by
        simpa using IndexAtLeast.spliceSecond hil.ne hlo.ne hio.ne (hpos l o hlo) hd hB)
      (fun b p r m m' δ c hd hB => by
        simpa using IndexAtLeast.spliceThird hil.ne hlo.ne hio.ne (hpos i o hio) hd hB)
  obtain ⟨ν₁, hν₁, hle₁⟩ := hB₁
  obtain ⟨ν₂, hν₂, hle₂⟩ := hB₂
  have hadd := Polygon.isRectangleClassIndex_spliceFirstPair (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
    (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse i l hil.ne)
    (D.transverse l o hlo.ne) (D.transverse i o hio.ne) hν₁ hν₂
  obtain ⟨μ, hμ, hidx⟩ := hR (s 0)
  have hsum := rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne (hsp 0 ▸ hidx) hadd
  obtain rfl : b₁ = 0 := by omega
  obtain rfl : b₂ = 0 := by omega
  obtain rfl : ν₁ = 0 := by omega
  obtain rfl : ν₂ = 0 := by omega
  exact ⟨s, hs, p, c₁, c₂, hν₁, hν₂, by simpa using hadd, hsp, hend rfl rfl⟩

/-- **Rectangles of growing height enter the end of one pair of triangles of index zero.**  For a
class of index `μ ≤ 0`, rectangles of bounded energy with small squares whose heights tend to
infinity have a subsequence in every neighbourhood of one such pair, and `μ` is zero. -/
theorem exists_subseq_rectangle_neck_end_of_index (hij : i < j) (hjl : j < l) (hlo : l < o)
    (hlow₁ : ∀ (p : D.Generator i j) (r : D.Generator j l) (m : D.Generator i l)
      (c : D.TriClass p r m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ c).Nonempty →
      D.IndexAtLeast c 0)
    (hlow₂ : ∀ (p : D.Generator i l) (r : D.Generator l o) (m : D.Generator i o)
      (c : D.TriClass p r m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ c).Nonempty →
      D.IndexAtLeast c 0)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {μ : ℤ} (hμ : μ ≤ 0) {k : D.RectClass x y z v}
    (hk : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k μ)
    {E : ℝ≥0} (w : ℕ → ↥(rectangleModuli Jr k))
    (hh : Tendsto (fun n => (w n).1.1) atTop atTop)
    (hE : ∀ n, energy G (ball 0 1) (diskExtension (w n).1.2) ≤ E)
    (hsq : ∀ n₀, (∀ n, max (2 * TJ + 1) (2 * |T| + 10) ≤ (w (n + n₀)).1.1) →
      HasSmallRectangleSquares e (fun n => (w (n + n₀)).1.1) (fun _ => 0)
        fun n => (w (n + n₀)).1.2) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    μ = 0 ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ (p : D.Generator i l) (ψ : D.TriClass x y p) (ψ' : D.TriClass p z v),
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) ψ' 0 ∧
        spliceFirstPair ψ ψ' = k ∧ ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ ψ,
        ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ ψ', ∀ ε > 0, ∀ᶠ n in atTop,
          w (s n) ∈ neckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1)
            U U' ε := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hh.eventually_ge_atTop (max (2 * TJ + 1) (2 * |T| + 10)))
  have hge : ∀ n, max (2 * TJ + 1) (2 * |T| + 10) ≤ (w (n + n₀)).1.1 := fun n =>
    hn₀ (n + n₀) (Nat.le_add_left _ _)
  obtain ⟨s, hs, p, ψ, ψ', hψ, hψ', h0, hsp, hend⟩ :=
    Δ.exists_subseq_rectangle_index_pair hK₁ hK₂ hJT hJ hpos G he hij hjl hlo hlow₁ hlow₂
      (R := fun _ => k) (fun _ => ⟨μ, hμ, hk⟩) (fun n => (w (n + n₀)).2)
      (hh.comp (tendsto_add_atTop_nat n₀)) hge (fun n => hE (n + n₀)) (hsq n₀ hge)
  exact ⟨rectangleClassIndex_unique hij.ne hjl.ne hlo.ne ((hij.trans hjl).trans hlo).ne
    (hsp 0 ▸ hk) h0, fun n => s n + n₀, fun a b hab => Nat.add_lt_add_right (hs hab) n₀, p, ψ, ψ',
    hψ, hψ', (hsp 0).symm, hend⟩

include G he in
/-- **Beyond one height rectangles of index at most zero are regular of index zero,** for the
classes that wind at most `β` times about each basepoint, when their energy is bounded for each
four corners, such sequences have small squares and the triangles of the two families are
regular. -/
theorem exists_height_isRegularRectangle_of_index (hij : i < j) (hjl : j < l) (hlo : l < o)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred₁ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
    (hfred₂ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T p)
    (hindex₁ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
    (hindex₂ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve l)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T p)
    (hreg₁ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K₁)
    (hreg₂ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) p K₂)
    {σ : ℝ → ℝ}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
    (hcoef : HasRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o]
      ![fun _ => 0, fun _ => 0, σ, fun _ => 0])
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
      (∀ n, q n ∈ rectangleModuli Jr (R n)) → Tendsto (fun n => (q n).1) atTop atTop →
      (∀ n, max (2 * TJ + 1) (2 * |T| + 10) ≤ (q n).1) →
      ∀ E : ℝ≥0, (∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) →
      HasSmallRectangleSquares e (fun n => (q n).1) (fun _ => 0) fun n => (q n).2) :
    ∃ H : ℝ, ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v),
      (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, H ≤ q.1 →
        μ = 0 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q := by
  have hil := hij.trans hjl
  have hio := hil.trans hlo
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have hlow₁ : ∀ (a : D.Generator i j) (b : D.Generator j l) (m : D.Generator i l)
      (c : D.TriClass a b m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ c).Nonempty →
      D.IndexAtLeast c 0 := fun a b m c ⟨u, hu⟩ => by
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij.ne)
      (D.transverse j l hjl.ne) (D.transverse i l hil.ne) c
    exact ⟨ν, hν, Δ.index_nonneg_of_mem (J := ⟨K₁, hK₁⟩) hij.ne hjl.ne hil.ne
      (hJ i j) (hJ j l) (hJ i l) hindex₁ hν hreg₁ hu⟩
  have hlow₂ : ∀ (a : D.Generator i l) (b : D.Generator l o) (m : D.Generator i o)
      (c : D.TriClass a b m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ c).Nonempty →
      D.IndexAtLeast c 0 := fun a b m c ⟨u, hu⟩ => by
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.transverse i l hil.ne)
      (D.transverse l o hlo.ne) (D.transverse i o hio.ne) c
    exact ⟨ν, hν, Δ.index_nonneg_of_mem (J := ⟨K₂, hK₂⟩) hil.ne hlo.ne hio.ne
      (hJ i l) (hJ l o) (hJ i o) hindex₂ hν hreg₂ hu⟩
  -- one bound for each of the finitely many tuples of vertices
  suffices h : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o), ∃ H : ℝ, ∀ R : D.RectClass x y z v,
      (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, H ≤ q.1 →
        μ = 0 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q by
    have : Finite (D.Generator i j) := (D.pair i j hij.ne).finite_generator
    have : Finite (D.Generator j l) := (D.pair j l hjl.ne).finite_generator
    have : Finite (D.Generator l o) := (D.pair l o hlo.ne).finite_generator
    have : Finite (D.Generator i o) := (D.pair i o hio.ne).finite_generator
    choose H hH using h
    obtain ⟨H₀, hH₀⟩ := (finite_range fun t : D.Generator i j × D.Generator j l ×
      D.Generator l o × D.Generator i o => H t.1 t.2.1 t.2.2.1 t.2.2.2).bddAbove
    exact ⟨H₀, fun x y z v R hR μ hμ hi q hq hle =>
      hH x y z v R hR μ hμ hi q hq ((hH₀ ⟨(x, y, z, v), rfl⟩).trans hle)⟩
  intro x y z v
  by_contra hcon
  push Not at hcon
  choose R hR μ hμ hi q hq hge hbad using fun n : ℕ =>
    hcon (max (n : ℝ) (max (2 * TJ + 1) (2 * |T| + 10)))
  obtain ⟨E, hE⟩ := hE x y z v
  have hh : Tendsto (fun n => (q n).1) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_left _ _).trans (hge n)) tendsto_natCast_atTop_atTop
  have hge' : ∀ n, max (2 * TJ + 1) (2 * |T| + 10) ≤ (q n).1 := fun n =>
    (le_max_right _ _).trans (hge n)
  have hidx := fun n => (⟨μ n, hμ n, hi n⟩ : ∃ ν ≤ 0,
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R n) ν)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨s, hs, w', ψ, ψ', hψi, hψi', h0, hsp, U, hU, U', hU', hev⟩ :=
    Δ.exists_subseq_rectangle_index_pair hK₁ hK₂ hJT hJ hpos G he hij hjl hlo hlow₁ hlow₂ hidx hq hh
      hge' (fun n => hE _ (hR n) _ (hq n))
      (hsq x y z v q R hR hidx hq hh hge' E fun n => hE _ (hR n) _ (hq n))
  obtain ⟨ε, hε, hregular⟩ := Δ.exists_forall_isRegularRectangle_of_mem_neckEndSet hij.ne hjl.ne
    hil.ne hlo.ne hio.ne (hJ i j) (hJ j l) (hJ i l) (hJ l o) (hJ i o) (F₁ := ⟨K₁, hK₁⟩)
    (F₂ := ⟨K₂, hK₂⟩) hp hp' (Δ.hasTriangleCoefficients hij.ne hjl.ne _ _ _ T)
    (Δ.hasTriangleCoefficients hil.ne hlo.ne _ _ _ T) hfred₁ hfred₂ hindex₁ hindex₂ hP hcoef hJr
    hJT hψi hψi' rfl hU hU' (hreg₁ _ _ _ _ _ hU) (hreg₂ _ _ _ _ _ hU')
    (he i j hij.ne).isClosedEmbedding.isEmbedding
  obtain ⟨n, hn⟩ := (hev ε hε).exists
  exact hbad (s n) (rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne (hsp n ▸ hi (s n)) h0)
    (hregular ⟨q (s n), hsp n ▸ hq (s n)⟩ hn)

end FloerAnalysis.MultiAnalyticData
