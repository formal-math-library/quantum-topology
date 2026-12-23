/-
Below one height the rectangles of index at most zero are, turned, regular of index zero.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFiniteEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFlippedBreaking
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLowerEndRegular
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedClass
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients

/-!
# The threshold of small heights

For a family over rectangles that is flipped at small heights from two families over triangles, a
sequence of rectangles with heights tending to zero, bounded energy and no winding about the
basepoints has a subsequence in one class.  When the triangles of both families are regular and
have index at least zero, such a class of index at most zero has index zero, and the rectangles
near its limit pairs are regular once turned.  So below one height the rectangles of index at most
zero that do not wind about the basepoints are, turned, regular of index zero (Ozsváth and Szabó,
§8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_subseq_flipped_rectangleClass_eq`: one class.
* `FloerAnalysis.MultiAnalyticData.exists_height_isRegularRectangle_turned`: the threshold.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open CornerBreaking

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {J : Fin N → Fin N → D.PathOn}
  {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
  {K₃ K₄ : D.FamilyOn}
  {T lo : ℝ}
  (hK₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃)
  (hK₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄)
  (hlo0 : 0 < lo)
  (hJT : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
    Jr (h, z) = flippedFamily h K₃ K₄ z)
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

include hK₃ hK₄ hlo0 hJT hJ

/-- **Rectangles of heights tending to zero have a subsequence in one class.** -/
theorem exists_subseq_flipped_rectangleClass_eq (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) (hjo : j ≠ o) {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} {R : ℕ → D.RectClass x y z v}
    (hR : ∀ n m, HasRectangleWinding (D.w m) (R n) 0)
    {q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : ∀ n, q n ∈ rectangleModuli Jr (R n)) (hh : Tendsto (fun n => (q n).1) atTop (𝓝 0))
    {E : ℝ≥0} (hE : ∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ k, ∀ n, R (s n) = k := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  choose hpos hb hf hc using hq
  have hh' : Tendsto (fun n => (q n).1) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall hpos⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hh.eventually_le_const (lt_min hlo0 one_pos)).and
    ((tendsto_two_mul_dualModulus.comp hh').eventually_ge_atTop (2 * |T| + 10)))
  have hle : ∀ n, (q (n + n₀)).1 ≤ lo ∧ (q (n + n₀)).1 ≤ 1 := fun n =>
    le_min_iff.1 (hn₀ (n + n₀) (Nat.le_add_left _ _)).1
  have hbig : ∀ n, 2 * |T| + 10 ≤ 2 * dualModulus ((q (n + n₀)).1 / 2) := fun n =>
    (hn₀ (n + n₀) (Nat.le_add_left _ _)).2
  have hwind : ∀ n m, HasDiscWinding SymmetricProductSpace.mk (D.w m)
      (diskExtension (q n).2) 0 := fun n m =>
    (hasRectangleWinding_rectangleClassAt_iff (D.w_notMem_circle' m i) (D.w_notMem_circle' m j)
      (D.w_notMem_circle' m l) (D.w_notMem_circle' m o) (tanh_heights (hpos n)) (hb n)).1
      (by rw [hc]; exact hR n m)
  obtain ⟨s, hs, t, -, -, c₁, c₂, -, -, hsp, -⟩ :=
    Δ.exists_subseq_rectangle_flipped_splice (J := J) hij hjl hlo hio hjo hK₃ hK₄ hJT hJ G he
      (q := fun n => q (n + n₀)) (R := fun n => R (n + n₀))
      (fun n => ⟨hpos _, hb _, hf _, hc _⟩) (hh.comp (tendsto_add_atTop_nat n₀))
      (fun n => (hn₀ (n + n₀) (Nat.le_add_left _ _)).1) hbig (fun n => hE (n + n₀))
      (Δ.hasSmallFlippedSquares_of_flipped G hij hjl hlo hio hjo
        (P := ![J i j, J j l, J l o, J i o]) (fun m => by fin_cases m <;> exact hJ _ _)
        (hJ j o) hK₃ hK₄ (fun n => hpos (n + n₀)) hbig
        (fun n w hw => hJT _ (hpos (n + n₀)) (hle n).1 w hw) (fun n => hf (n + n₀))
        (fun n => hwind (n + n₀)) he fun n => hE (n + n₀))
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
  exact ⟨fun n => s n + n₀, fun a b hab => Nat.add_lt_add_right (hs hab) n₀,
    spliceSecondPair c₁ c₂, hsp⟩

include G in
/-- **Below one height the turns of rectangles of index at most zero are regular of index zero,**
when the triangles of the two families at small heights are regular with index at least zero. -/
theorem exists_height_isRegularRectangle_turned (hadm : D.IsAdmissible) (hij : i < j) (hjl : j < l)
    (hlo : l < o) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hpos : ∀ a b, a < b → D.HasPositiveDiscs a b (J a b))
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
    {C : ℝ≥0} (htame : ∀ q ∈ rectangleDomain, IsTamedField Δ.metric G Δ.nearDiagonal C (Jr q)) :
    ∃ L > 0, ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v),
      (∀ m, HasRectangleWinding (D.w m) R 0) → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, q.1 ≤ L → μ = 0 ∧
        IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
          (turnPair q) := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have hlow₃ : ∀ (a : D.Generator j l) (b : D.Generator l o) (m : D.Generator j o)
      (c : D.TriClass a b m), IsWFreeTriangle D.w c →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ c).Nonempty → ∀ ν,
      IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) c ν → 0 ≤ ν :=
    fun _ _ _ _ _ ⟨u, hu⟩ ν hν => Δ.index_nonneg_of_mem (J := ⟨K₃, hK₃⟩) hjl.ne hlo.ne hjo.ne
      (hJ j l) (hJ l o) (hJ j o) hindex₃ hν hreg₃ hu
  have hlow₄ : ∀ (a : D.Generator i j) (b : D.Generator j o) (m : D.Generator i o)
      (c : D.TriClass a b m), IsWFreeTriangle D.w c →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ c).Nonempty → ∀ ν,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) c ν → 0 ≤ ν :=
    fun _ _ _ _ _ ⟨u, hu⟩ ν hν => Δ.index_nonneg_of_mem (J := ⟨K₄, hK₄⟩) hij.ne hjo.ne hio.ne
      (hJ i j) (hJ j o) (hJ i o) hindex₄ hν hreg₄ hu
  -- one bound for each of the finitely many tuples of vertices
  suffices h : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o), ∃ M : ℕ, ∀ R : D.RectClass x y z v,
      (∀ m, HasRectangleWinding (D.w m) R 0) → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, q.1 ≤ ((M : ℝ) + 1)⁻¹ → μ = 0 ∧
        IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
          (turnPair q) by
    have : Finite (D.Generator i j) := (D.pair i j hij.ne).finite_generator
    have : Finite (D.Generator j l) := (D.pair j l hjl.ne).finite_generator
    have : Finite (D.Generator l o) := (D.pair l o hlo.ne).finite_generator
    have : Finite (D.Generator i o) := (D.pair i o hio.ne).finite_generator
    choose M hM using h
    obtain ⟨M₀, hM₀⟩ := (finite_range fun t : D.Generator i j × D.Generator j l ×
      D.Generator l o × D.Generator i o => M t.1 t.2.1 t.2.2.1 t.2.2.2).bddAbove
    refine ⟨((M₀ : ℝ) + 1)⁻¹, by positivity, fun x y z v R hR μ hμ hi q hq hle =>
      hM x y z v R hR μ hμ hi q hq (hle.trans ?_)⟩
    have : (M x y z v : ℝ) ≤ M₀ := Nat.cast_le.2 (hM₀ ⟨(x, y, z, v), rfl⟩)
    gcongr
  intro x y z v
  by_contra hcon
  push Not at hcon
  choose R hR μ hμ hi q hq hle hbad using hcon
  obtain ⟨E, hE⟩ := Δ.exists_energy_bound_rectangleModuli hij.ne hjl.ne hlo.ne hio.ne hJr hP G
    hadm htame x y z v
  have hh : Tendsto (fun n => (q n).1) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hq n).1.le) hle
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop)
  obtain ⟨s, hs, k, hk⟩ := Δ.exists_subseq_flipped_rectangleClass_eq hK₃ hK₄ hlo0 hJT hJ G hij.ne
    hjl.ne hlo.ne hio.ne hjo.ne hR hq hh fun n => hE _ (hR n) _ (hq n)
  have hindex : ∀ n, μ (s n) = μ (s 0) := fun n =>
    rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne (hk n ▸ hi (s n)) (hk 0 ▸ hi (s 0))
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
  -- the class is counted for no marked points and the levels zero
  have hcount : D.IsCountedRectangle ∅ (fun _ _ _ => 0) (μ (s 0)) k :=
    ⟨hk 0 ▸ hR (s 0), hk 0 ▸ hi (s 0), fun _ => 0, by simp, by simp⟩
  let w : ℕ → ↥(rectangleModuli Jr k) := fun n => ⟨q (s n), hk n ▸ hq (s n)⟩
  obtain ⟨hμ0, t, ht, w', ψ, ψ', hψ, hψi, hψ', hψi', hsp, U, hU, U', hU', hev⟩ :=
    Δ.exists_subseq_rectangle_counted_lower_end hij hjl hlo hK₃ hK₄ hlo0 hJT hJ hpos hlow₃ hlow₄
      (hμ (s 0)) hcount G he w (hh.comp hs.tendsto_atTop) fun n => hE _ (hR _) _ (hq (s n))
  obtain ⟨ε, hε, hregular⟩ := Δ.exists_forall_isRegularRectangle_of_mem_lowerNeckEndSet hij.ne
    hjl.ne hjo.ne hlo.ne hio.ne (hJ i j) (hJ j l) (hJ j o) (hJ l o) (hJ i o)
    (F₃ := ⟨K₃, hK₃⟩) (F₄ := ⟨K₄, hK₄⟩) hp hp' (Δ.hasTriangleCoefficients hjl.ne hlo.ne _ _ _ T)
    (Δ.hasTriangleCoefficients hij.ne hjo.ne _ _ _ T) hfred₃ hfred₄ hindex₃ hindex₄ hP hcoef hJr
    hlo0 (fun h h0 hh => hJT h h0 hh.le) hψi hψi' hsp hU hU' (hreg₃ _ _ _ _ _ hU)
    (hreg₄ _ _ _ _ _ hU') (he i j hij.ne).isClosedEmbedding.isEmbedding
  obtain ⟨n, hn⟩ := (hev ε hε).exists
  exact hbad (s (t n)) ((hindex (t n)).trans hμ0) (hregular _ hn)

end FloerAnalysis.MultiAnalyticData
