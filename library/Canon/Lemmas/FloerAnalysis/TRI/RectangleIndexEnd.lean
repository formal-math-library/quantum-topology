/-
The pieces of rectangles of bounded multiplicity at the basepoints and converging height.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.EndsBound
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndexBound

/-!
# The pieces of a class of rectangles by index

When every non-constant disc has index at least one and rectangles of multiplicity at most `β` at
the basepoints index at least minus one, a class of index at most zero and multiplicity at most
`β` takes at most one disc, of index one, and leaves a rectangle of index minus one and
multiplicity at most `β`.  So rectangles of converging height with little energy on small squares
converge or enter one end at a vertex (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.MultiDiagram.IndexAtLeastUpTo`: the lower bound on the index up to a multiplicity.

## Main results

* `FloerAnalysis.MultiAnalyticData.indexAtLeastUpTo_of_splice`: a disc adds one.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_tendsto_or_index_end`: the alternative.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal

noncomputable section

namespace FloerAnalysis

/-- The class winds non-negatively about the basepoints and, if it winds at most `β` times about
each, has index at least `μ`. -/
def MultiDiagram.IndexAtLeastUpTo {N : ℕ} (D : MultiDiagram N) {i j l o : Fin N}
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    (c : D.RectClass x y z v) (β μ : ℤ) : Prop :=
  (∀ m r, HasRectangleWinding (D.w m) c r → 0 ≤ r) ∧
    ((∀ m r, HasRectangleWinding (D.w m) c r → r ≤ β) →
      ∃ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν ∧
        μ ≤ ν)

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o a b : Fin N}
  {J₁ : D.PathOn} {p p' : D.Generator a b} {φ : D.DiscClass p p'}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {x x' : D.Generator i j} {y y' : D.Generator j l} {z z' : D.Generator l o}
  {v v' : D.Generator i o} {R : D.RectClass x' y' z' v'} {k : D.RectClass x y z v}

include Δ in
/-- The windings of a piece are at most those of the splice. -/
theorem winding_le_of_splice {β : ℤ} (hab : a ≠ b)
    (hJ₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 p'.1 φ)
    (hadd : ∀ q, q ∉ (⋃ e, familySet D.curve e) → ∀ n r,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b) q φ n →
      HasRectangleWinding q R r → HasRectangleWinding q k (n + r))
    (hk : ∀ m r, HasRectangleWinding (D.w m) k r → r ≤ β) :
    ∀ m r, HasRectangleWinding (D.w m) R r → r ≤ β := fun m r hr => by
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' m a)
    (D.w_notMem_circle' m b) φ
  have h1 := Δ.disc_multiplicity_nonneg hab hJ₁ hu hn
  have h2 := hk m _ (hadd _ (D.w_notMem_familySet m) n r hn hr)
  omega

include Δ in
/-- **A non-constant holomorphic disc adds at least one to the bound.** -/
theorem indexAtLeastUpTo_of_splice {β : ℤ} (hab : a ≠ b)
    (hJ₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁)
    (hpos : D.HasPositiveIndex a b J₁)
    (hadd : ∀ q, q ∉ (⋃ e, familySet D.curve e) → ∀ n r,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b) q φ n →
      HasRectangleWinding q R r → HasRectangleWinding q k (n + r))
    (hidx : ∀ ρ ν, IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ ρ →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R ν →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k (ρ + ν))
    (hd : ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 p'.1 φ, ∃ c c', w c ≠ w c')
    {μ : ℤ} (hc : D.IndexAtLeastUpTo R β μ) : D.IndexAtLeastUpTo k β (μ + 1) := by
  obtain ⟨w, hw, hne⟩ := hd
  refine ⟨fun m s hs => ?_, fun hk => ?_⟩
  · obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' m a)
      (D.w_notMem_circle' m b) φ
    obtain ⟨r, hr, -⟩ := existsUnique_hasRectangleWinding (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) (D.w_notMem_circle' m o) R
    rw [(existsUnique_hasRectangleWinding (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) (D.w_notMem_circle' m o) k).unique hs
        (hadd _ (D.w_notMem_familySet m) n r hn hr)]
    linarith [Δ.disc_multiplicity_nonneg hab hJ₁ hw hn, hc.1 m r hr]
  obtain ⟨ν, hν, hle⟩ := hc.2 (Δ.winding_le_of_splice hab hJ₁ hw hadd hk)
  obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve a)
    (D.isCurveFamily_curve b) (D.transverse a b hab) φ
  exact ⟨ρ + ν, hidx ρ ν hρ hν, by linarith [hpos _ _ φ w hw hne ρ hρ]⟩

include Δ in
/-- **The pieces of a class of index at most zero.**  The disc has index one, the rectangle index
minus one and multiplicity at most `β`, and the class index zero. -/
theorem index_of_splice {β : ℤ} (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hab : a ≠ b)
    (hJ₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁)
    (hpos : D.HasPositiveIndex a b J₁)
    (hadd : ∀ q, q ∉ (⋃ e, familySet D.curve e) → ∀ n r,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b) q φ n →
      HasRectangleWinding q R r → HasRectangleWinding q k (n + r))
    (hidx : ∀ ρ ν, IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ ρ →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R ν →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k (ρ + ν))
    (hd : ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 p'.1 φ, ∃ c c', w c ≠ w c')
    (hR : D.IndexAtLeastUpTo R β (-1)) (hk : ∀ m r, HasRectangleWinding (D.w m) k r → r ≤ β)
    {μ : ℤ} (hμ : μ ≤ 0)
    (hkμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k μ) :
    μ = 0 ∧ IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ 1 ∧
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) ∧
      ∀ m r, HasRectangleWinding (D.w m) R r → r ≤ β := by
  obtain ⟨w, hw, hne⟩ := hd
  have hRle := Δ.winding_le_of_splice hab hJ₁ hw hadd hk
  obtain ⟨ν, hν, hle⟩ := hR.2 hRle
  obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve a)
    (D.isCurveFamily_curve b) (D.transverse a b hab) φ
  have hρ1 := hpos _ _ φ w hw hne ρ hρ
  have hsum := rectangleClassIndex_unique hij hjl hlo hio hkμ (hidx ρ ν hρ hν)
  obtain rfl : ρ = 1 := by omega
  obtain rfl : ν = -1 := by omega
  exact ⟨by omega, hρ, hν, hRle⟩

include Δ in
/-- **Rectangles of converging height converge or enter one end.**  Let non-constant discs of the
four paths have index at least one and rectangles that wind at most `β` times about the
basepoints index at least minus one.  Then rectangles of a class of index `μ ≤ 0` that winds so,
with bounded energy and little of it on small squares, of heights tending to a positive one, have
a subsequence that converges in the space of the class, or `μ` is zero and it enters every
neighbourhood of one end at a vertex. -/
theorem exists_subseq_rectangle_tendsto_or_index_end (hij : i < j) (hjl : j < l) (hlo : l < o)
    {σ : ℝ → ℝ} {J : Fin N → Fin N → D.PathOn}
    {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b)) {β : ℤ}
    (hlow : ∀ (p : D.Generator i j) (q : D.Generator j l) (r : D.Generator l o)
      (m : D.Generator i o) (c : D.RectClass p q r m),
      (∀ t s, HasRectangleWinding (D.w t) c s → s ≤ β) → Nonempty ↥(rectangleModuli Jr c) →
      ∀ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν →
        -1 ≤ ν)
    {μ : ℤ} (hμ : μ ≤ 0)
    (hkμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k μ)
    (hkβ : ∀ t s, HasRectangleWinding (D.w t) k s → s ≤ β)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {E : ℝ≥0} (w : ℕ → ↥(rectangleModuli Jr k)) {h₀ : ℝ}
    (hh : Tendsto (fun n => (w n).1.1) atTop (𝓝 h₀)) (hh₀ : 0 < h₀)
    (hE : ∀ n, energy G (ball 0 1) (diskExtension (w n).1.2) ≤ E)
    (hsq : HasSmallRectangleSquares e (fun n => (w n).1.1) (fun n => σ (w n).1.1)
      fun n => (w n).1.2) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ((∃ p, Tendsto (w ∘ s) atTop (𝓝 p)) ∨ μ = 0 ∧
      ((∃ (x' : D.Generator i j) (φ : D.DiscClass x x') (R : D.RectClass x' y z v),
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) ∧
        spliceRectangleFirst φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) x.1 x'.1 φ, ∃ q ∈ rectangleModuli Jr R,
        ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) 0 q.1 q.2 (Duality.halfTurn u) ε) ∨
      (∃ (y' : D.Generator j l) (φ : D.DiscClass y y') (R : D.RectClass x y' z v),
        IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1 ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) ∧
        spliceRectangleSecond φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) y.1 y'.1 φ, ∃ q ∈ rectangleModuli Jr R,
        ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) 1 q.1 q.2 (Duality.halfTurn u) ε) ∨
      (∃ (z' : D.Generator l o) (φ : D.DiscClass z z') (R : D.RectClass x y z' v),
        IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1 ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) ∧
        spliceRectangleThird φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
          (torus (range ∘ D.curve o)) z.1 z'.1 φ, ∃ q ∈ rectangleModuli Jr R,
        ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) 2 q.1 q.2 (Duality.halfTurn u) ε) ∨
      ∃ (v' : D.Generator i o) (φ : D.DiscClass v' v) (R : D.RectClass x y z v'),
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1 ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) ∧
        spliceRectangleLast R φ = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve o)) v'.1 v.1 φ, ∃ q ∈ rectangleModuli Jr R,
        ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) 3 q.1 q.2 u ε)) := by
  have hil := hij.trans hjl
  have hio := hil.trans hlo
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hd := D.isCurveFamily_curve o
  have off : ∀ {q : D.Surface}, q ∉ (⋃ e, familySet D.curve e) → ∀ e c,
      q ∉ (range ∘ D.curve e) c := fun hq e c => D.notMem_circle hq e c
  have hbase : ∀ (p : D.Generator i j) (q : D.Generator j l) (r : D.Generator l o)
      (m : D.Generator i o) (c : D.RectClass p q r m), Nonempty ↥(rectangleModuli Jr c) →
      D.IndexAtLeastUpTo c β (-1) := fun p q r m c hne => by
    refine ⟨fun t n hn => Δ.winding_nonneg_of_rectangleModuli hJr c hne _ (Δ.w_mem t) n hn,
      fun hfree => ?_⟩
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isRectangleClassIndex ha hb hc hd
      (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse l o hlo.ne)
      (D.transverse i o hio.ne) c
    exact ⟨ν, hν, hlow p q r m c hfree hne ν hν⟩
  have hstep : ∀ n : ℕ, ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℤ) - 1) + 1 := fun n => by omega
  obtain ⟨s, hs, hcases⟩ := Δ.exists_subseq_rectangle_tendsto_or_breaking_once hij.ne hjl.ne
    hlo.ne hio.ne hil.ne hJr (fun m => by fin_cases m <;> exact hJ _ _) G he w hh hh₀ hE hsq
    (fun n p q r m c => D.IndexAtLeastUpTo c β ((n : ℤ) - 1))
    (fun p q r m c ⟨u, hu⟩ => by simpa using hbase p q r m c ⟨⟨_, hu⟩⟩)
    (fun n p p' q r m φ c ⟨u, hu, hne⟩ hcb => hstep n ▸ Δ.indexAtLeastUpTo_of_splice hij.ne
      (hJ i j) (hpos i j hij) (fun t ht n s => hasRectangleWinding_spliceRectangleFirst (off ht i)
        (off ht j) (off ht l) (off ht o))
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleFirst ha hb
        (D.transverse i j hij.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hcb)
    (fun n p q q' r m φ c ⟨u, hu, hne⟩ hcb => hstep n ▸ Δ.indexAtLeastUpTo_of_splice hjl.ne
      (hJ j l) (hpos j l hjl) (fun t ht n s => hasRectangleWinding_spliceRectangleSecond (off ht i)
        (off ht j) (off ht l) (off ht o))
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleSecond hb hc
        (D.transverse j l hjl.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hcb)
    (fun n p q r r' m φ c ⟨u, hu, hne⟩ hcb => hstep n ▸ Δ.indexAtLeastUpTo_of_splice hlo.ne
      (hJ l o) (hpos l o hlo) (fun t ht n s => hasRectangleWinding_spliceRectangleThird (off ht i)
        (off ht j) (off ht l) (off ht o))
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleThird hc hd
        (D.transverse l o hlo.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hcb)
    (fun n p q r m m' φ c ⟨u, hu, hne⟩ hcb => hstep n ▸ Δ.indexAtLeastUpTo_of_splice hio.ne
      (hJ i o) (hpos i o hio) (fun t ht n s hn hs' => add_comm n s ▸
        hasRectangleWinding_spliceRectangleLast (off ht i) (off ht j) (off ht l) (off ht o) hs' hn)
      (fun ρ ν h₁ h₂ => add_comm ρ ν ▸ Polygon.isRectangleClassIndex_spliceRectangleLast ha hd
        (D.transverse i o hio.ne) h₂ h₁)
      ⟨u, hu, exists_apply_ne_apply (Or.inl hu.2.choose.1) hne⟩ hcb)
    (fun n hn => by
      obtain ⟨ν, hν, hle⟩ := hn.2 hkβ
      have := rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne hkμ hν
      omega)
  refine ⟨s, hs, ?_⟩
  rcases hcases with h | ⟨x', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩ |
    ⟨y', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩ | ⟨z', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩ |
    ⟨v', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩
  · exact Or.inl h
  · obtain ⟨h0, h1, h2, -⟩ := Δ.index_of_splice hij.ne hjl.ne hlo.ne hio.ne hij.ne (hJ i j)
      (hpos i j hij) (fun t ht n r => hasRectangleWinding_spliceRectangleFirst (off ht i)
        (off ht j) (off ht l) (off ht o))
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleFirst ha hb
        (D.transverse i j hij.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) (hsp ▸ hkβ) hμ (hsp ▸ hkμ)
    exact Or.inr ⟨h0, Or.inl ⟨x', φ, R, h1, h2, hsp, u, hu, q, hq, hev⟩⟩
  · obtain ⟨h0, h1, h2, -⟩ := Δ.index_of_splice hij.ne hjl.ne hlo.ne hio.ne hjl.ne (hJ j l)
      (hpos j l hjl) (fun t ht n r => hasRectangleWinding_spliceRectangleSecond (off ht i)
        (off ht j) (off ht l) (off ht o))
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleSecond hb hc
        (D.transverse j l hjl.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) (hsp ▸ hkβ) hμ (hsp ▸ hkμ)
    exact Or.inr ⟨h0, Or.inr (Or.inl ⟨y', φ, R, h1, h2, hsp, u, hu, q, hq, hev⟩)⟩
  · obtain ⟨h0, h1, h2, -⟩ := Δ.index_of_splice hij.ne hjl.ne hlo.ne hio.ne hlo.ne (hJ l o)
      (hpos l o hlo) (fun t ht n r => hasRectangleWinding_spliceRectangleThird (off ht i)
        (off ht j) (off ht l) (off ht o))
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleThird hc hd
        (D.transverse l o hlo.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) (hsp ▸ hkβ) hμ (hsp ▸ hkμ)
    exact Or.inr ⟨h0, Or.inr (Or.inr (Or.inl ⟨z', φ, R, h1, h2, hsp, u, hu, q, hq, hev⟩))⟩
  · obtain ⟨h0, h1, h2, -⟩ := Δ.index_of_splice hij.ne hjl.ne hlo.ne hio.ne hio.ne (hJ i o)
      (hpos i o hio) (fun t ht n r hn hr => add_comm n r ▸
        hasRectangleWinding_spliceRectangleLast (off ht i) (off ht j) (off ht l) (off ht o) hr hn)
      (fun ρ ν h₁ h₂ => add_comm ρ ν ▸ Polygon.isRectangleClassIndex_spliceRectangleLast ha hd
        (D.transverse i o hio.ne) h₂ h₁)
      ⟨u, hu, exists_apply_ne_apply (Or.inl hu.2.choose.1) hne⟩
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) (hsp ▸ hkβ) hμ (hsp ▸ hkμ)
    exact Or.inr ⟨h0, Or.inr (Or.inr (Or.inr ⟨v', φ, R, h1, h2, hsp, u, hu, q, hq, hev⟩))⟩

end MultiAnalyticData

end FloerAnalysis
