/-
The index bound along the discs that break off a sequence of rectangles, and the pieces of a
counted class.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativityFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliFinite

/-!
# The pieces of counted classes of rectangles

Let a class of discs be spliced to a class of rectangles, both with holomorphic representatives,
and let the result not wind about the basepoints.  Then neither piece does, the indices add and the
levels subtract.  So when non-constant discs have index at least one and rectangles at least minus
one, a class of index `μ ≤ 0` takes at most `μ + 1` discs, and a disc of a counted class of index
zero has index one and leaves a counted class of index minus one: rectangles of converging height
converge or enter the neighbourhoods of one of the ends that are counted (Ozsváth and Szabó,
§8.4.3).

## Main definitions

* `FloerAnalysis.MultiDiagram.HasRectangleBound`: the lower bound on the index along the splices.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasRectangleBound_of_splice`: a disc adds one.
* `FloerAnalysis.MultiAnalyticData.isCountedRectangle_of_splice`: the pieces of a counted class.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_tendsto_or_counted_end`: the
  alternative.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal

noncomputable section

namespace FloerAnalysis

/-- The class has no negative winding about a basepoint and, when it winds about none, its index
is at least `μ`. -/
def MultiDiagram.HasRectangleBound {N : ℕ} (D : MultiDiagram N) {i j l o : Fin N}
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    (c : D.RectClass x y z v) (μ : ℤ) : Prop :=
  (∀ m n, HasRectangleWinding (D.w m) c n → 0 ≤ n) ∧ ((∀ m, HasRectangleWinding (D.w m) c 0) →
    ∃ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν ∧
      μ ≤ ν)

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o a b : Fin N}
  {J₁ : D.PathOn} {p p' : D.Generator a b} {φ : D.DiscClass p p'}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {x x' : D.Generator i j} {y y' : D.Generator j l} {z z' : D.Generator l o}
  {v v' : D.Generator i o} {R : D.RectClass x' y' z' v'} {k : D.RectClass x y z v}

/-- The index of a class of rectangles of a diagram is unique. -/
theorem rectangleClassIndex_unique (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    {μ ν : ℤ} (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      k μ)
    (hν : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k ν) :
    μ = ν :=
  (Polygon.existsUnique_isRectangleClassIndex (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse l o hlo) (D.transverse i o hio) k).unique hμ hν

include Δ in
/-- The pieces of a splice that does not wind about the basepoints do not either. -/
theorem windings_of_splice (hab : a ≠ b)
    (hJ₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 p'.1 φ)
    (hR : ∀ m n, HasRectangleWinding (D.w m) R n → 0 ≤ n)
    (hadd : ∀ q, q ∉ (⋃ e, familySet D.curve e) → ∀ n r,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b) q φ n →
      HasRectangleWinding q R r → HasRectangleWinding q k (n + r))
    (hk : ∀ m, HasRectangleWinding (D.w m) k 0) :
    IsWFree (range ∘ D.curve a) (range ∘ D.curve b) D.w φ ∧
      ∀ m, HasRectangleWinding (D.w m) R 0 := by
  have hzero : ∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a)
      (range ∘ D.curve b) (D.w m) φ 0 ∧ HasRectangleWinding (D.w m) R 0 := fun m => by
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' m a)
      (D.w_notMem_circle' m b) φ
    obtain ⟨r, hr, -⟩ := existsUnique_hasRectangleWinding (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) (D.w_notMem_circle' m o) R
    have h0 := (existsUnique_hasRectangleWinding (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) (D.w_notMem_circle' m o) k).unique
      (hk m) (hadd _ (D.w_notMem_familySet m) n r hn hr)
    have h1 := Δ.disc_multiplicity_nonneg hab hJ₁ hu hn
    have h2 := hR m r hr
    exact ⟨(show n = 0 by omega) ▸ hn, (show r = 0 by omega) ▸ hr⟩
  refine ⟨fun m n => ⟨fun hn => ?_, fun hn => hn ▸ (hzero m).1⟩, fun m => (hzero m).2⟩
  exact (CLS.existsUnique_hasClassMultiplicity (D.w_notMem_circle' m a)
    (D.w_notMem_circle' m b) φ).unique hn (hzero m).1

include Δ in
/-- **A non-constant holomorphic disc adds at least one to the bound.** -/
theorem hasRectangleBound_of_splice (hab : a ≠ b)
    (hJ₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁)
    (hpos : D.HasPositiveDiscs a b J₁)
    (hadd : ∀ q, q ∉ (⋃ e, familySet D.curve e) → ∀ n r,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b) q φ n →
      HasRectangleWinding q R r → HasRectangleWinding q k (n + r))
    (hidx : ∀ ρ ν, IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ ρ →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R ν →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k (ρ + ν))
    (hd : ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 p'.1 φ, ∃ c c', w c ≠ w c')
    {μ : ℤ} (hc : D.HasRectangleBound R μ) : D.HasRectangleBound k (μ + 1) := by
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
  obtain ⟨hdf, hRf⟩ := Δ.windings_of_splice hab hJ₁ hw hc.1 hadd hk
  obtain ⟨ν, hν, hle⟩ := hc.2 hRf
  obtain ⟨ρ, hρ1, hρ⟩ := hpos _ _ φ w hw hne hdf
  exact ⟨ρ + ν, hidx ρ ν hρ hν, by omega⟩

include Δ in
/-- **The pieces of a counted class.**  A non-constant disc that splices with a rectangle to a
counted class of index at most zero, where rectangles have index at least minus one, has index
one, and the rectangle is counted of index minus one; so the index was zero. -/
theorem isCountedRectangle_of_splice {Z : Finset D.Surface}
    (hZ : ∀ q ∈ Z, q ∉ ⋃ e, ⋃ c, range (D.curve e c)) {A : ∀ e e', D.Generator e e' → ℚ}
    (hA : D.IsLevelSystem Z A) (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hab : a < b)
    (hJ₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁)
    (hpos : D.HasPositiveDiscs a b J₁)
    (hadd : ∀ q, q ∉ (⋃ e, familySet D.curve e) → ∀ n r,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b) q φ n →
      HasRectangleWinding q R r → HasRectangleWinding q k (n + r))
    (hidx : ∀ ρ ν, IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ ρ →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R ν →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k (ρ + ν))
    (hlev : (A i j x + A j l y + A l o z - A i o v) -
      (A i j x' + A j l y' + A l o z' - A i o v') = A a b p - A a b p')
    (hd : ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 p'.1 φ, ∃ c c', w c ≠ w c')
    (hR : D.HasRectangleBound R (-1)) {μ : ℤ} (hμ : μ ≤ 0) (hk : D.IsCountedRectangle Z A μ k) :
    μ = 0 ∧ IsWFree (range ∘ D.curve a) (range ∘ D.curve b) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ 1 ∧
      D.IsCountedRectangle Z A (-1) R := by
  obtain ⟨w, hw, hne⟩ := hd
  obtain ⟨hk0, hkμ, Nk, hNk, hlevk⟩ := hk
  obtain ⟨hdf, hRf⟩ := Δ.windings_of_splice hab.ne hJ₁ hw hR.1 hadd hk0
  obtain ⟨ν, hν, hle⟩ := hR.2 hRf
  obtain ⟨ρ, hρ1, hρ⟩ := hpos _ _ φ w hw hne hdf
  have hsum := rectangleClassIndex_unique hij hjl hlo hio hkμ (hidx ρ ν hρ hν)
  obtain rfl : ρ = 1 := by omega
  obtain rfl : ν = -1 := by omega
  refine ⟨by omega, hdf, hρ, hRf, hν, ?_⟩
  obtain ⟨Nφ, -, hNφ⟩ := D.exists_discDomain hab.ne φ hdf
  refine ⟨fun q => Nk q - Nφ q, fun q hq => ?_, ?_⟩
  · have off : ∀ e c, q ∉ (range ∘ D.curve e) c := fun e c => D.notMem_circle (hZ q hq) e c
    obtain ⟨r, hr, -⟩ := existsUnique_hasRectangleWinding (off i) (off j) (off l) (off o) R
    have := (existsUnique_hasRectangleWinding (off i) (off j) (off l) (off o) k).unique
      (hNk q hq) (hadd q (hZ q hq) (Nφ q) r ((hNφ q (hZ q hq) _).2 rfl) hr)
    show HasRectangleWinding q R (Nk q - Nφ q)
    rwa [show Nk q - Nφ q = r by omega]
  · have e' := hA.1 a b hab p p' φ hdf Nφ fun q hq => (hNφ q (hZ q hq) _).2 rfl
    push_cast
    rw [Finset.sum_sub_distrib, ← hlevk, ← e', ← hlev]
    ring

include Δ in
/-- **Rectangles of converging height converge or enter one counted end.**  Let non-constant
`w`-free discs of the four paths have index at least one and rectangles without windings about
the basepoints index at least minus one.  Then rectangles of a counted class of index `μ ≤ 0`
and bounded energy, of heights tending to a positive one, have a subsequence that converges in
the space of the class, or `μ` is zero and it enters every neighbourhood of one end at a vertex. -/
theorem exists_subseq_rectangle_tendsto_or_counted_end {Z : Finset D.Surface}
    (hZ : ∀ q ∈ Z, q ∉ ⋃ e, ⋃ c, range (D.curve e c)) {A : ∀ e e', D.Generator e e' → ℚ}
    (hA : D.IsLevelSystem Z A) (hij : i < j) (hjl : j < l) (hlo : l < o)
    {σ : ℝ → ℝ} {J : Fin N → Fin N → D.PathOn}
    {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpos : ∀ a b, a < b → D.HasPositiveDiscs a b (J a b))
    (hlow : ∀ (p : D.Generator i j) (q : D.Generator j l) (r : D.Generator l o)
      (m : D.Generator i o) (c : D.RectClass p q r m), (∀ t, HasRectangleWinding (D.w t) c 0) →
      Nonempty ↥(rectangleModuli Jr c) →
      ∀ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν →
        -1 ≤ ν)
    {μ : ℤ} (hμ : μ ≤ 0) {k : D.RectClass x y z v} (hk : D.IsCountedRectangle Z A μ k)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {E : ℝ≥0} (w : ℕ → ↥(rectangleModuli Jr k)) {h₀ : ℝ}
    (hh : Tendsto (fun n => (w n).1.1) atTop (𝓝 h₀)) (hh₀ : 0 < h₀)
    (hE : ∀ n, energy G (ball 0 1) (diskExtension (w n).1.2) ≤ E) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ((∃ p, Tendsto (w ∘ s) atTop (𝓝 p)) ∨ μ = 0 ∧
      ((∃ (x' : D.Generator i j) (φ : D.DiscClass x x') (R : D.RectClass x' y z v),
        IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ ∧
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
        D.IsCountedRectangle Z A (-1) R ∧ spliceRectangleFirst φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) x.1 x'.1 φ, ∃ q ∈ rectangleModuli Jr R,
        ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) 0 q.1 q.2 (Duality.halfTurn u) ε) ∨
      (∃ (y' : D.Generator j l) (φ : D.DiscClass y y') (R : D.RectClass x y' z v),
        IsWFree (range ∘ D.curve j) (range ∘ D.curve l) D.w φ ∧
        IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1 ∧
        D.IsCountedRectangle Z A (-1) R ∧ spliceRectangleSecond φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) y.1 y'.1 φ, ∃ q ∈ rectangleModuli Jr R,
        ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) 1 q.1 q.2 (Duality.halfTurn u) ε) ∨
      (∃ (z' : D.Generator l o) (φ : D.DiscClass z z') (R : D.RectClass x y z' v),
        IsWFree (range ∘ D.curve l) (range ∘ D.curve o) D.w φ ∧
        IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1 ∧
        D.IsCountedRectangle Z A (-1) R ∧ spliceRectangleThird φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
          (torus (range ∘ D.curve o)) z.1 z'.1 φ, ∃ q ∈ rectangleModuli Jr R,
        ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) 2 q.1 q.2 (Duality.halfTurn u) ε) ∨
      ∃ (v' : D.Generator i o) (φ : D.DiscClass v' v) (R : D.RectClass x y z v'),
        IsWFree (range ∘ D.curve i) (range ∘ D.curve o) D.w φ ∧
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1 ∧
        D.IsCountedRectangle Z A (-1) R ∧ spliceRectangleLast R φ = k ∧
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
      D.HasRectangleBound c (-1) := fun p q r m c hne => by
    refine ⟨fun t n hn => Δ.winding_nonneg_of_rectangleModuli hJr c hne _ (Δ.w_mem t) n hn,
      fun hfree => ?_⟩
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isRectangleClassIndex ha hb hc hd
      (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse l o hlo.ne)
      (D.transverse i o hio.ne) c
    exact ⟨ν, hν, hlow p q r m c hfree hne ν hν⟩
  -- the four splices add windings and indices
  have a₁ : ∀ {p p' : D.Generator i j} {q : D.Generator j l} {r : D.Generator l o}
      {m : D.Generator i o} (φ : D.DiscClass p p') (c : D.RectClass p' q r m),
      (∀ t, t ∉ (⋃ e, familySet D.curve e) → ∀ n s, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ D.curve i) (range ∘ D.curve j) t φ n → HasRectangleWinding t c s →
        HasRectangleWinding t (spliceRectangleFirst φ c) (n + s)) ∧
      ∀ ρ ν, IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ ρ →
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν →
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
          (spliceRectangleFirst φ c) (ρ + ν) := fun φ c =>
    ⟨fun t ht n s => hasRectangleWinding_spliceRectangleFirst (off ht i) (off ht j) (off ht l)
        (off ht o),
      fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleFirst ha hb
        (D.transverse i j hij.ne)⟩
  have a₂ : ∀ {p : D.Generator i j} {q q' : D.Generator j l} {r : D.Generator l o}
      {m : D.Generator i o} (φ : D.DiscClass q q') (c : D.RectClass p q' r m),
      (∀ t, t ∉ (⋃ e, familySet D.curve e) → ∀ n s, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ D.curve j) (range ∘ D.curve l) t φ n → HasRectangleWinding t c s →
        HasRectangleWinding t (spliceRectangleSecond φ c) (n + s)) ∧
      ∀ ρ ν, IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ ρ →
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν →
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
          (spliceRectangleSecond φ c) (ρ + ν) := fun φ c =>
    ⟨fun t ht n s => hasRectangleWinding_spliceRectangleSecond (off ht i) (off ht j) (off ht l)
        (off ht o),
      fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleSecond hb hc
        (D.transverse j l hjl.ne)⟩
  have a₃ : ∀ {p : D.Generator i j} {q : D.Generator j l} {r r' : D.Generator l o}
      {m : D.Generator i o} (φ : D.DiscClass r r') (c : D.RectClass p q r' m),
      (∀ t, t ∉ (⋃ e, familySet D.curve e) → ∀ n s, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ D.curve l) (range ∘ D.curve o) t φ n → HasRectangleWinding t c s →
        HasRectangleWinding t (spliceRectangleThird φ c) (n + s)) ∧
      ∀ ρ ν, IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ ρ →
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν →
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
          (spliceRectangleThird φ c) (ρ + ν) := fun φ c =>
    ⟨fun t ht n s => hasRectangleWinding_spliceRectangleThird (off ht i) (off ht j) (off ht l)
        (off ht o),
      fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleThird hc hd
        (D.transverse l o hlo.ne)⟩
  have a₄ : ∀ {p : D.Generator i j} {q : D.Generator j l} {r : D.Generator l o}
      {m m' : D.Generator i o} (φ : D.DiscClass m' m) (c : D.RectClass p q r m'),
      (∀ t, t ∉ (⋃ e, familySet D.curve e) → ∀ n s, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ D.curve i) (range ∘ D.curve o) t φ n → HasRectangleWinding t c s →
        HasRectangleWinding t (spliceRectangleLast c φ) (n + s)) ∧
      ∀ ρ ν, IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ ρ →
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν →
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
          (spliceRectangleLast c φ) (ρ + ν) := fun φ c =>
    ⟨fun t ht n s hn hs => add_comm n s ▸ hasRectangleWinding_spliceRectangleLast (off ht i)
        (off ht j) (off ht l) (off ht o) hs hn,
      fun ρ ν h₁ h₂ => add_comm ρ ν ▸ Polygon.isRectangleClassIndex_spliceRectangleLast ha hd
        (D.transverse i o hio.ne) h₂ h₁⟩
  have step : ∀ {b : ℕ} {μ' : ℤ}, μ' = (b : ℤ) - 1 → μ' + 1 = ((b + 1 : ℕ) : ℤ) - 1 :=
    fun h => by omega
  obtain ⟨s, hs, hcases⟩ := Δ.exists_subseq_rectangle_tendsto_or_breaking_once hij.ne hjl.ne
    hlo.ne hio.ne hil.ne hJr (fun m => by fin_cases m <;> exact hJ _ _) G he w hh hh₀ hE
    (Δ.hasSmallRectangleSquares_of_class hij.ne hjl.ne hlo.ne hio.ne hil.ne hJr
      (fun m => by fin_cases m <;> exact hJ _ _) hk.1 G he w hh hh₀)
    (fun b p q r m c => D.HasRectangleBound c ((b : ℤ) - 1))
    (fun p q r m c ⟨u, hu⟩ => by simpa using hbase p q r m c ⟨⟨_, hu⟩⟩)
    (fun b p p' q r m φ c ⟨u, hu, hne⟩ hc => step rfl ▸ Δ.hasRectangleBound_of_splice hij.ne
      (hJ i j) (hpos i j hij) (a₁ φ c).1 (a₁ φ c).2
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hc)
    (fun b p q q' r m φ c ⟨u, hu, hne⟩ hc => step rfl ▸ Δ.hasRectangleBound_of_splice hjl.ne
      (hJ j l) (hpos j l hjl) (a₂ φ c).1 (a₂ φ c).2
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hc)
    (fun b p q r r' m φ c ⟨u, hu, hne⟩ hc => step rfl ▸ Δ.hasRectangleBound_of_splice hlo.ne
      (hJ l o) (hpos l o hlo) (a₃ φ c).1 (a₃ φ c).2
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hc)
    (fun b p q r m m' φ c ⟨u, hu, hne⟩ hc => step rfl ▸ Δ.hasRectangleBound_of_splice hio.ne
      (hJ i o) (hpos i o hio) (a₄ φ c).1 (a₄ φ c).2
      ⟨u, hu, exists_apply_ne_apply (Or.inl hu.2.choose.1) hne⟩ hc)
    (fun b hb => by
      obtain ⟨ν, hν, hle⟩ := hb.2 hk.1
      have := rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne hk.2.1 hν
      omega)
  refine ⟨s, hs, ?_⟩
  rcases hcases with h | ⟨x', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩ |
    ⟨y', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩ | ⟨z', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩ |
    ⟨v', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩
  · exact Or.inl h
  · obtain ⟨h0, h1, h2, h3⟩ := Δ.isCountedRectangle_of_splice hZ hA hij.ne hjl.ne hlo.ne hio.ne
      hij (hJ i j) (hpos i j hij) (a₁ φ R).1 (a₁ φ R).2 (by ring)
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) hμ (hsp ▸ hk)
    exact Or.inr ⟨h0, Or.inl ⟨x', φ, R, h1, h2, h3, hsp, u, hu, q, hq, hev⟩⟩
  · obtain ⟨h0, h1, h2, h3⟩ := Δ.isCountedRectangle_of_splice hZ hA hij.ne hjl.ne hlo.ne hio.ne
      hjl (hJ j l) (hpos j l hjl) (a₂ φ R).1 (a₂ φ R).2 (by ring)
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) hμ (hsp ▸ hk)
    exact Or.inr ⟨h0, Or.inr (Or.inl ⟨y', φ, R, h1, h2, h3, hsp, u, hu, q, hq, hev⟩)⟩
  · obtain ⟨h0, h1, h2, h3⟩ := Δ.isCountedRectangle_of_splice hZ hA hij.ne hjl.ne hlo.ne hio.ne
      hlo (hJ l o) (hpos l o hlo) (a₃ φ R).1 (a₃ φ R).2 (by ring)
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) hμ (hsp ▸ hk)
    exact Or.inr ⟨h0, Or.inr (Or.inr (Or.inl ⟨z', φ, R, h1, h2, h3, hsp, u, hu, q, hq, hev⟩))⟩
  · obtain ⟨h0, h1, h2, h3⟩ := Δ.isCountedRectangle_of_splice hZ hA hij.ne hjl.ne hlo.ne hio.ne
      hio (hJ i o) (hpos i o hio) (a₄ φ R).1 (a₄ φ R).2 (by ring)
      ⟨u, hu, exists_apply_ne_apply (Or.inl hu.2.choose.1) hne⟩
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) hμ (hsp ▸ hk)
    exact Or.inr ⟨h0, Or.inr (Or.inr (Or.inr ⟨v', φ, R, h1, h2, h3, hsp, u, hu, q, hq, hev⟩))⟩

end MultiAnalyticData

end FloerAnalysis
