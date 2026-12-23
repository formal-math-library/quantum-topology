/-
Finiteness of the rectangles of index minus one and bounded multiplicity of a regular family.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedRectangles
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCountedFinite
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndexEnd
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSquaresUpTo

/-!
# Finitely many rectangles of index minus one and bounded multiplicity

Let the rectangles that wind at most `β` times about the basepoints have bounded energy and little
of it on small squares, be regular in index at most zero and, in index at most minus one, have
heights in a compact interval of positive numbers, and let non-constant discs have index at least
one.  Then there are finitely many rectangles of index minus one that wind so (Ozsváth and Szabó,
§8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.finite_rectangleModuli_of_index`: in each class.
* `FloerAnalysis.MultiAnalyticData.finite_rectangles_of_index`: in all.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i < j) (hjl : j < l) (hlo : l < o) {σ : ℝ → ℝ} {J : Fin N → Fin N → D.PathOn}
  {Jr : RectangleFields D.Surface D.d}
  (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {β : ℕ}
  (hE : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o),
    ∃ E : ℝ≥0, ∀ R : D.RectClass x y z v,
      (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
      ∀ a ∈ rectangleModuli Jr R, energy G (ball 0 1) (diskExtension a.2) ≤ E)
  (hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b))
  {a b : ℝ} (ha : 0 < a)
  (hbounds : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) (R : D.RectClass x y z v),
    (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
    ∀ μ, μ ≤ -1 → Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      R μ → ∀ q ∈ rectangleModuli Jr R, q.1 ∈ Icc a b)
  (hsq : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) (R : ℕ → D.RectClass x y z v)
    (q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
    (∀ n, (∀ m r, HasRectangleWinding (D.w m) (R n) r → r ≤ (β : ℤ)) ∧ ∃ μ ≤ 0,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R n) μ) →
    (∀ n, q n ∈ rectangleModuli Jr (R n)) →
    ∀ (E : ℝ≥0) (h₀ : ℝ), (∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) → 0 < h₀ →
      Tendsto (fun n => (q n).1) atTop (𝓝 h₀) →
      HasSmallRectangleSquares e (fun n => (q n).1) (fun n => σ (q n).1) fun n => (q n).2)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hreg : D.HasRegularRectanglesUpTo p i j l o Jr β)

include hij hjl hlo hJr hJ he hE hpos ha hbounds hsq hp hp' hreg

/-- **Finitely many rectangles in a class** of index minus one that winds at most `β` times about
the basepoints. -/
theorem finite_rectangleModuli_of_index {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} {R : D.RectClass x y z v}
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    (hβ : ∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) :
    Finite ↥(rectangleModuli Jr R) := by
  have hio := (hij.trans hjl).trans hlo
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have := Δ.discreteTopology_rectangleModuli hij.ne hjl.ne hlo.ne hio.ne hJr hP hp hp' hμ
    (hreg x y z v R hβ (-1) (by norm_num) hμ)
  have hlow : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (c : D.RectClass x y z v),
      (∀ m r, HasRectangleWinding (D.w m) c r → r ≤ (β : ℤ)) → Nonempty ↥(rectangleModuli Jr c) →
      ∀ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν →
        -1 ≤ ν := fun _ _ _ _ _ hc hne _ hν =>
    MultiDiagram.neg_one_le_rectangleIndex_upTo hij.ne hio.ne hreg hc hne hν
  refine not_infinite_iff_finite.1 fun hinf => ?_
  let f := Infinite.natEmbedding ↥(rectangleModuli Jr R)
  obtain ⟨h₀, hh₀, s, hs, hlim⟩ := isCompact_Icc.tendsto_subseq
    fun n => hbounds x y z v R hβ (-1) le_rfl hμ (f n).1 (f n).2
  obtain ⟨E, hE⟩ := hE x y z v
  have hEn := fun n => hE R hβ _ (f (s n)).2
  obtain ⟨t, ht, ⟨q, hq⟩ | ⟨h0, -⟩⟩ := Δ.exists_subseq_rectangle_tendsto_or_index_end hij hjl
    hlo hJr hJ hpos hlow (by norm_num : (-1 : ℤ) ≤ 0) hμ hβ G he (f ∘ s) hlim
    (ha.trans_le hh₀.1) hEn
    (hsq x y z v (fun _ => R) _ (fun _ => ⟨hβ, -1, by norm_num, hμ⟩) (fun n => (f (s n)).2) E h₀
      hEn (ha.trans_le hh₀.1) hlim)
  · rw [nhds_discrete] at hq
    obtain ⟨M, hM⟩ := eventually_atTop.1 (tendsto_pure.1 hq)
    exact (Nat.lt_succ_self M).ne
      ((hs.comp ht).injective (f.injective ((hM M le_rfl).trans (hM (M + 1) M.le_succ).symm)))
  · omega

/-- **Finitely many rectangles**: of index minus one that wind at most `β` times about the
basepoint. -/
theorem finite_rectangles_of_index [Subsingleton (Fin D.k)] (m : Fin D.k) (x : D.Generator i j)
    (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o) :
    {t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v |
      ∀ r, HasRectangleWinding (D.w m) t.1.1 r → r ≤ (β : ℤ)}.Finite := by
  have hio := (hij.trans hjl).trans hlo
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  obtain ⟨E, hE'⟩ := hE x y z v
  have hS : {R | R ∈ {R : D.RectClass x y z v |
      (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1)} ∧
      ∃ q ∈ rectangleModuli Jr R, q.1 ∈ Icc a b}.Finite :=
    Δ.finite_rectangleClasses_Icc_of_squares hij.ne hjl.ne hlo.ne hio.ne (hij.trans hjl).ne hJr
      hP G he _ (fun R hR => hE' R hR.1) (fun R q hR hq h₀ hh₀ hh => hsq x y z v R q
        (fun n => ⟨(hR n).1, -1, by norm_num, (hR n).2⟩) hq E h₀
        (fun n => hE' _ (hR n).1 _ (hq n)) hh₀ hh) ha
  have hβ : ∀ R : D.RectClass x y z v, (∀ r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
      ∀ m' r, HasRectangleWinding (D.w m') R r → r ≤ (β : ℤ) := fun R hR m' r hr =>
    hR r (Subsingleton.elim m' m ▸ hr)
  have : Finite {R : {R : D.RectClass x y z v // Polygon.IsRectangleClassIndex (D.curve i)
      (D.curve j) (D.curve l) (D.curve o) R (-1)} //
      (∀ r, HasRectangleWinding (D.w m) R.1 r → r ≤ (β : ℤ)) ∧
        Nonempty ↥(rectangleModuli Jr R.1)} := by
    refine ((hS.preimage Subtype.val_injective.injOn).subset ?_).to_subtype
    exact fun R ⟨hR, ⟨q⟩⟩ =>
      ⟨⟨hβ _ hR, R.2⟩, q.1, q.2, hbounds x y z v R.1 (hβ _ hR) _ le_rfl R.2 q.1 q.2⟩
  have := fun R : {R : {R : D.RectClass x y z v // Polygon.IsRectangleClassIndex (D.curve i)
      (D.curve j) (D.curve l) (D.curve o) R (-1)} //
      (∀ r, HasRectangleWinding (D.w m) R.1 r → r ≤ (β : ℤ)) ∧
        Nonempty ↥(rectangleModuli Jr R.1)} =>
    Δ.finite_rectangleModuli_of_index hij hjl hlo hJr hJ G he hE hpos ha hbounds hsq hp hp' hreg
      R.1.2 (hβ _ R.2.1)
  refine ((Set.finite_univ (α := Σ R : {R : {R : D.RectClass x y z v //
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1)} //
      (∀ r, HasRectangleWinding (D.w m) R.1 r → r ≤ (β : ℤ)) ∧
        Nonempty ↥(rectangleModuli Jr R.1)}, ↥(rectangleModuli Jr R.1.1))).image
    fun t => ⟨t.1.1, t.2⟩).subset fun t ht => ⟨⟨⟨t.1, ht, ⟨t.2⟩⟩, t.2⟩, trivial, rfl⟩

end FloerAnalysis.MultiAnalyticData

end
