/-
Finiteness of the holomorphic triangles of index zero.
-/
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy

/-!
# Finiteness in index zero

In a limit of triangles of a `w`-free class every piece is `w`-free, since no multiplicity is
negative, and the indices add.  When non-constant `w`-free discs have index at least one, a
sequence of triangles of bounded energy in a class of index `μ` therefore has a subsequence that
either converges uniformly to a triangle of the class, or leaves a triangle of a `w`-free class of
index below `μ`.  So with no triangles of negative index, and those of index zero isolated, the
triangles of a class of index at most zero are finite in number (Ozsváth and Szabó, proof of
Theorem 8.12).

## Main definitions

* `FloerAnalysis.MultiDiagram.HasPositiveDiscs`: what is used of transversality for discs.
* `FloerAnalysis.MultiDiagram.HasIndexBound`: the lower bound on the index along the splices.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasIndexBound_spliceFirst` and its companions: a disc adds one.
* `FloerAnalysis.MultiAnalyticData.isWFree_of_spliceFirst` and its companions: the pieces of a
  `w`-free splice are `w`-free.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_tendsto_or_index_lt`: the dichotomy.
* `FloerAnalysis.MultiAnalyticData.finite_triangleModuli`: finiteness.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

/-- A map of the disc that leaves its value at a vertex `±i` is not constant. -/
theorem exists_apply_ne_apply {X : Type*} [TopologicalSpace X]
    {w : C(closedBall (0 : ℂ) 1, X)} {q : X}
    (hq : (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → w z = q) ∨
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = I → w z = q)
    (h : ∃ z, w z ≠ q) : ∃ z z', w z ≠ w z' := by
  obtain ⟨z, hz⟩ := h
  rcases hq with hq | hq
  exacts [⟨z, ⟨-I, by simp⟩, by rwa [hq ⟨-I, by simp⟩ rfl]⟩,
    ⟨z, ⟨I, by simp⟩, by rwa [hq ⟨I, by simp⟩ rfl]⟩]

/-- The non-constant holomorphic discs of the path `P` in `w`-free classes of the pair `(a, b)` have
index at least one, as they do for a path with transversality. -/
def MultiDiagram.HasPositiveDiscs {N : ℕ} (D : MultiDiagram N) (a b : Fin N)
    (P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) : Prop :=
  ∀ (p q : D.Generator a b) (φ : D.DiscClass p q),
    ∀ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 q.1 φ, (∃ z z', w z ≠ w z') →
    IsWFree (range ∘ D.curve a) (range ∘ D.curve b) D.w φ →
      ∃ μ, 1 ≤ μ ∧ IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ μ

/-- The class has no negative multiplicity at a basepoint and, when it is `w`-free, its index is at
least `μ`. -/
def MultiDiagram.HasIndexBound {N : ℕ} (D : MultiDiagram N) {i j l : Fin N} {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} (c : D.TriClass x y v) (μ : ℤ) : Prop :=
  (∀ o n, IsTriangleMultiplicity (D.w o) c n → 0 ≤ n) ∧ (IsWFreeTriangle D.w c →
    ∃ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c ν ∧ μ ≤ ν)

namespace MultiAnalyticData

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

include Δ in
/-- No holomorphic disc has a negative multiplicity at a basepoint. -/
theorem disc_multiplicity_nonneg {a b : Fin N} (hab : a ≠ b)
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    {p q : D.Generator a b} {φ : D.DiscClass p q}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 q.1 φ) {m : Fin D.k} {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b)
      (D.w m) φ n) : 0 ≤ n := by
  obtain ⟨hV, -, hBV, -⟩ := Δ.data_conditions
  refine hasClassMultiplicity_nonneg
    (fun k => (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed)
    (fun k => (isCompact_range ((D.isCurveFamily_curve b).continuous k)).isClosed)
    (Δ.pairData a b hab).meetsEveryRegion hV hBV
    hP.2.1 hw ?_ hn
  simp only [mem_iUnion, mem_union, not_exists, not_or]
  exact fun k => ⟨D.w_notMem_circle' m a k, D.w_notMem_circle' m b k⟩

variable {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

include Δ in
/-- A `w`-free splice at the first vertex of a holomorphic disc and of a class without negative
multiplicities has `w`-free pieces. -/
theorem isWFree_of_spliceFirst (hij : i ≠ j)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    {p p' : D.Generator i j} {q : D.Generator j l} {m : D.Generator i l}
    {d : D.DiscClass p p'} {c : D.TriClass p' q m}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jab (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) p.1 p'.1 d)
    (hc : ∀ o n, IsTriangleMultiplicity (D.w o) c n → 0 ≤ n)
    (hsp : IsWFreeTriangle D.w (spliceFirst d c)) :
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w d ∧ IsWFreeTriangle D.w c := by
  have hzero : ∀ o, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) (D.w o) d 0 ∧ IsTriangleMultiplicity (D.w o) c 0 := fun o => by
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o j) d
    obtain ⟨r, hr, -⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o j) (D.w_notMem_circle' o l) c
    have h0 := (hsp o _).1 (isTriangleMultiplicity_spliceFirst (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o j) (D.w_notMem_circle' o l) hn hr)
    have h1 := Δ.disc_multiplicity_nonneg hij hab hw hn
    have h2 := hc o r hr
    exact ⟨(show n = 0 by omega) ▸ hn, (show r = 0 by omega) ▸ hr⟩
  refine ⟨fun o n => ⟨fun hn => ?_, fun hn => hn ▸ (hzero o).1⟩,
    D.isWFreeTriangle_of_zero fun o => (hzero o).2⟩
  exact (CLS.existsUnique_hasClassMultiplicity (D.w_notMem_circle' o i)
    (D.w_notMem_circle' o j) d).unique hn (hzero o).1

include Δ in
/-- A non-constant holomorphic disc spliced at the first vertex adds at least one to the bound. -/
theorem hasIndexBound_spliceFirst (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hdab : D.HasPositiveDiscs i j Jab)
    {p p' : D.Generator i j} {q : D.Generator j l} {m : D.Generator i l}
    {d : D.DiscClass p p'} {c : D.TriClass p' q m}
    (hd : ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jab (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) p.1 p'.1 d, ∃ z, w z ≠ p'.1)
    {μ : ℤ} (hc : D.HasIndexBound c μ) : D.HasIndexBound (spliceFirst d c) (μ + 1) := by
  obtain ⟨w, hw, hne⟩ := hd
  refine ⟨fun o s hs => ?_, fun hsp => ?_⟩
  · obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o j) d
    obtain ⟨r, hr, -⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o j) (D.w_notMem_circle' o l) c
    rw [(existsUnique_isTriangleMultiplicity (D.w_notMem_circle' o i) (D.w_notMem_circle' o j)
      (D.w_notMem_circle' o l) (spliceFirst d c)).unique hs
        (isTriangleMultiplicity_spliceFirst (D.w_notMem_circle' o i) (D.w_notMem_circle' o j)
          (D.w_notMem_circle' o l) hn hr)]
    linarith [Δ.disc_multiplicity_nonneg hij hab hw hn, hc.1 o r hr]
  obtain ⟨hdf, hcf⟩ := Δ.isWFree_of_spliceFirst hij hab hw hc.1 hsp
  obtain ⟨ν, hν, hle⟩ := hc.2 hcf
  obtain ⟨ρ, hρ1, hρ⟩ := hdab _ _ d w hw (exists_apply_ne_apply (Or.inr hw.2.choose.2.1) hne) hdf
  exact ⟨ρ + ν, Polygon.isTriangleIndex_spliceFirst (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) hρ hν, by omega⟩

include Δ in
/-- A `w`-free splice at the second vertex of a holomorphic disc and of a class without negative
multiplicities has `w`-free pieces. -/
theorem isWFree_of_spliceSecond (hjl : j ≠ l)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    {p : D.Generator i j} {q q' : D.Generator j l} {m : D.Generator i l}
    {d : D.DiscClass q q'} {c : D.TriClass p q' m}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jbc (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) q.1 q'.1 d)
    (hc : ∀ o n, IsTriangleMultiplicity (D.w o) c n → 0 ≤ n)
    (hsp : IsWFreeTriangle D.w (spliceSecond d c)) :
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) D.w d ∧ IsWFreeTriangle D.w c := by
  have hzero : ∀ o, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j)
      (range ∘ D.curve l) (D.w o) d 0 ∧ IsTriangleMultiplicity (D.w o) c 0 := fun o => by
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' o j)
      (D.w_notMem_circle' o l) d
    obtain ⟨r, hr, -⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o j) (D.w_notMem_circle' o l) c
    have h0 := (hsp o _).1 (isTriangleMultiplicity_spliceSecond (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o j) (D.w_notMem_circle' o l) hn hr)
    have h1 := Δ.disc_multiplicity_nonneg hjl hbc hw hn
    have h2 := hc o r hr
    exact ⟨(show n = 0 by omega) ▸ hn, (show r = 0 by omega) ▸ hr⟩
  refine ⟨fun o n => ⟨fun hn => ?_, fun hn => hn ▸ (hzero o).1⟩,
    D.isWFreeTriangle_of_zero fun o => (hzero o).2⟩
  exact (CLS.existsUnique_hasClassMultiplicity (D.w_notMem_circle' o j)
    (D.w_notMem_circle' o l) d).unique hn (hzero o).1

include Δ in
/-- A non-constant holomorphic disc spliced at the second vertex adds at least one to the bound. -/
theorem hasIndexBound_spliceSecond (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hdbc : D.HasPositiveDiscs j l Jbc)
    {p : D.Generator i j} {q q' : D.Generator j l} {m : D.Generator i l}
    {d : D.DiscClass q q'} {c : D.TriClass p q' m}
    (hd : ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jbc (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) q.1 q'.1 d, ∃ z, w z ≠ q'.1)
    {μ : ℤ} (hc : D.HasIndexBound c μ) : D.HasIndexBound (spliceSecond d c) (μ + 1) := by
  obtain ⟨w, hw, hne⟩ := hd
  refine ⟨fun o s hs => ?_, fun hsp => ?_⟩
  · obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' o j)
      (D.w_notMem_circle' o l) d
    obtain ⟨r, hr, -⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o j) (D.w_notMem_circle' o l) c
    rw [(existsUnique_isTriangleMultiplicity (D.w_notMem_circle' o i) (D.w_notMem_circle' o j)
      (D.w_notMem_circle' o l) (spliceSecond d c)).unique hs
        (isTriangleMultiplicity_spliceSecond (D.w_notMem_circle' o i) (D.w_notMem_circle' o j)
          (D.w_notMem_circle' o l) hn hr)]
    linarith [Δ.disc_multiplicity_nonneg hjl hbc hw hn, hc.1 o r hr]
  obtain ⟨hdf, hcf⟩ := Δ.isWFree_of_spliceSecond hjl hbc hw hc.1 hsp
  obtain ⟨ν, hν, hle⟩ := hc.2 hcf
  obtain ⟨ρ, hρ1, hρ⟩ := hdbc _ _ d w hw (exists_apply_ne_apply (Or.inr hw.2.choose.2.1) hne) hdf
  exact ⟨ρ + ν, Polygon.isTriangleIndex_spliceSecond (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) hρ hν, by omega⟩

include Δ in
/-- A `w`-free splice at the third vertex of a holomorphic disc and of a class without negative
multiplicities has `w`-free pieces. -/
theorem isWFree_of_spliceThird (hil : i ≠ l)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    {p : D.Generator i j} {q : D.Generator j l} {m m' : D.Generator i l}
    {d : D.DiscClass m' m} {c : D.TriClass p q m'}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jac (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) m'.1 m.1 d)
    (hc : ∀ o n, IsTriangleMultiplicity (D.w o) c n → 0 ≤ n)
    (hsp : IsWFreeTriangle D.w (spliceThird c d)) :
    IsWFree (range ∘ D.curve i) (range ∘ D.curve l) D.w d ∧ IsWFreeTriangle D.w c := by
  have hzero : ∀ o, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve l) (D.w o) d 0 ∧ IsTriangleMultiplicity (D.w o) c 0 := fun o => by
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o l) d
    obtain ⟨r, hr, -⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o j) (D.w_notMem_circle' o l) c
    have h0 := (hsp o _).1 (isTriangleMultiplicity_spliceThird (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o j) (D.w_notMem_circle' o l) hr hn)
    have h1 := Δ.disc_multiplicity_nonneg hil hac hw hn
    have h2 := hc o r hr
    exact ⟨(show n = 0 by omega) ▸ hn, (show r = 0 by omega) ▸ hr⟩
  refine ⟨fun o n => ⟨fun hn => ?_, fun hn => hn ▸ (hzero o).1⟩,
    D.isWFreeTriangle_of_zero fun o => (hzero o).2⟩
  exact (CLS.existsUnique_hasClassMultiplicity (D.w_notMem_circle' o i)
    (D.w_notMem_circle' o l) d).unique hn (hzero o).1

include Δ in
/-- A non-constant holomorphic disc spliced at the third vertex adds at least one to the bound. -/
theorem hasIndexBound_spliceThird (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hdac : D.HasPositiveDiscs i l Jac)
    {p : D.Generator i j} {q : D.Generator j l} {m m' : D.Generator i l}
    {d : D.DiscClass m' m} {c : D.TriClass p q m'}
    (hd : ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jac (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) m'.1 m.1 d, ∃ z, w z ≠ m'.1)
    {μ : ℤ} (hc : D.HasIndexBound c μ) : D.HasIndexBound (spliceThird c d) (μ + 1) := by
  obtain ⟨w, hw, hne⟩ := hd
  refine ⟨fun o s hs => ?_, fun hsp => ?_⟩
  · obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o l) d
    obtain ⟨r, hr, -⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' o i)
      (D.w_notMem_circle' o j) (D.w_notMem_circle' o l) c
    rw [(existsUnique_isTriangleMultiplicity (D.w_notMem_circle' o i) (D.w_notMem_circle' o j)
      (D.w_notMem_circle' o l) (spliceThird c d)).unique hs
        (isTriangleMultiplicity_spliceThird (D.w_notMem_circle' o i) (D.w_notMem_circle' o j)
          (D.w_notMem_circle' o l) hr hn)]
    linarith [Δ.disc_multiplicity_nonneg hil hac hw hn, hc.1 o r hr]
  obtain ⟨hdf, hcf⟩ := Δ.isWFree_of_spliceThird hil hac hw hc.1 hsp
  obtain ⟨ν, hν, hle⟩ := hc.2 hcf
  obtain ⟨ρ, hρ1, hρ⟩ := hdac _ _ d w hw (exists_apply_ne_apply (Or.inl hw.2.choose.1) hne) hdf
  exact ⟨ν + ρ, Polygon.isTriangleIndex_spliceThird (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) hν hρ, by omega⟩

include Δ G in
/-- **The dichotomy.**  A subsequence converges uniformly to a triangle of the class, or there is a
triangle of a `w`-free class of smaller index. -/
theorem exists_subseq_tendsto_or_index_lt (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {J : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (J n))
    (hfam' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J')
    (hJ : Tendsto J atTop (𝓝 J'))
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hdab : D.HasPositiveDiscs i j Jab) (hdbc : D.HasPositiveDiscs j l Jbc)
    (hdac : D.HasPositiveDiscs i l Jac)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
    (hfree : IsWFreeTriangle D.w k) {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (J n) k) {A : ℝ≥0}
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' k,
      Tendsto (fun n => u (φ n)) atTop (𝓝 U)) ∨
    ∃ (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (k' : D.TriClass x' y' v') (μ' : ℤ), μ' < μ ∧ IsWFreeTriangle D.w k' ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k' μ' ∧
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' k').Nonempty := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  obtain ⟨φ, x', y', v', k₀, U, hφ, hU, hR⟩ := Δ.exists_subseq_triangle_breaking G hij hjl hil
    hfam hfam' hJ hab hbc hac (fun _ => hfree) hu hA
  obtain ⟨μ₀, hμ₀, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) k₀
  have hk₀ : ∀ o n, IsTriangleMultiplicity (D.w o) k₀ n → 0 ≤ n := fun o n hn =>
    (Δ.multiplicity_nonneg_of_triangle hfam' hU
      (Δ.marked_finite_and_off.2 _ (Δ.w_mem o)) hn).1
  obtain ⟨b, c, ⟨⟨-, hcB⟩, hcR, hcU⟩, hev, huni⟩ := hR
    (fun b p q m c => D.HasIndexBound c (μ₀ + (if b then 1 else 0)) ∧
      (IsWFreeTriangle D.w c → IsWFreeTriangle D.w k₀) ∧
      (b = false → ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) p.1 q.1 m.1 U, c = Quot.mk _ ⟨U, h⟩))
    ⟨⟨hk₀, fun _ => ⟨μ₀, hμ₀, by simp⟩⟩, id, fun _ => ⟨hU.1, hU.2.1.symm⟩⟩
    (fun b p p' q m d c hd ⟨hc, hcR, _⟩ => by
      obtain ⟨h1, h2⟩ := Δ.hasIndexBound_spliceFirst hij hjl hil hab hdab hd hc
      refine ⟨⟨h1, fun hf => ?_⟩, fun hf => ?_, by simp⟩
      · obtain ⟨ν, hν, hle⟩ := h2 hf
        exact ⟨ν, hν, by cases b <;> simp at hle ⊢ <;> omega⟩
      · obtain ⟨w, hw, -⟩ := hd
        exact hcR (Δ.isWFree_of_spliceFirst hij hab hw hc.1 hf).2)
    (fun b p q q' m d c hd ⟨hc, hcR, _⟩ => by
      obtain ⟨h1, h2⟩ := Δ.hasIndexBound_spliceSecond hij hjl hil hbc hdbc hd hc
      refine ⟨⟨h1, fun hf => ?_⟩, fun hf => ?_, by simp⟩
      · obtain ⟨ν, hν, hle⟩ := h2 hf
        exact ⟨ν, hν, by cases b <;> simp at hle ⊢ <;> omega⟩
      · obtain ⟨w, hw, -⟩ := hd
        exact hcR (Δ.isWFree_of_spliceSecond hjl hbc hw hc.1 hf).2)
    (fun b p q m m' d c hd ⟨hc, hcR, _⟩ => by
      obtain ⟨h1, h2⟩ := Δ.hasIndexBound_spliceThird hij hjl hil hac hdac hd hc
      refine ⟨⟨h1, fun hf => ?_⟩, fun hf => ?_, by simp⟩
      · obtain ⟨ν, hν, hle⟩ := h2 hf
        exact ⟨ν, hν, by cases b <;> simp at hle ⊢ <;> omega⟩
      · obtain ⟨w, hw, -⟩ := hd
        exact hcR (Δ.isWFree_of_spliceThird hil hac hw hc.1 hf).2)
  obtain rfl : k = c := by
    obtain ⟨n, hn⟩ := hev.exists
    exact hn
  have hfree₀ := hcR hfree
  obtain ⟨ν, hν, hle⟩ := hcB hfree
  obtain rfl : ν = μ := (Polygon.existsUnique_isTriangleIndex ha hb hc (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) k).unique hν hμ
  cases b with
  | false =>
    obtain ⟨h, rfl⟩ := hcU rfl
    exact Or.inl ⟨φ, hφ, U, ⟨h, rfl, hU.2.2⟩, huni rfl⟩
  | true => exact Or.inr ⟨x', y', v', k₀, μ₀, by simpa using hle, hfree₀, hμ₀, U, hU⟩

include Δ in
/-- **Finiteness.**  With no triangle of negative index and those of index zero isolated, a
`w`-free class of index at most zero has finitely many triangles. -/
theorem finite_triangleModuli (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hdab : D.HasPositiveDiscs i j Jab) (hdbc : D.HasPositiveDiscs j l Jbc)
    (hdac : D.HasPositiveDiscs i l Jac)
    (hneg : ∀ x y v (k : D.TriClass (i := i) (j := j) (l := l) x y v) (μ : ℤ),
      IsWFreeTriangle D.w k → μ < 0 →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ →
        triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J k = ∅)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
    (hfree : IsWFreeTriangle D.w k) {μ : ℤ} (hμ0 : μ ≤ 0)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ)
    (hiso : DiscreteTopology (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J k)) :
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J k).Finite := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨C, hC⟩ := Δ.exists_energy_le_triangle G hab hbc hac hfam
  -- one class has bounded multiplicities at the marked points
  have hoff := Δ.marked_finite_and_off
  choose f₀ hf₀ using fun z : Δ.marked => existsUnique_isTriangleMultiplicity
    (D.notMem_circle (hoff.2 z z.2) i) (D.notMem_circle (hoff.2 z z.2) j)
    (D.notMem_circle (hoff.2 z z.2) l) k
  have := hoff.1.to_subtype
  obtain ⟨M, hM⟩ := (Set.finite_range fun z => (f₀ z).toNat).bddAbove
  have hA : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J k,
      energy G (ball 0 1) (diskExtension u) ≤ ↑(C * (M : ℝ≥0)) := fun u hu => by
    rw [ENNReal.coe_mul, ENNReal.coe_natCast]
    refine hC x y v k u hu (Δ.triangle_energy_ne_top G hij hjl hil hab hbc hac hfam hu) M
      fun z hz m hm => ?_
    rw [(hf₀ ⟨z, hz⟩).2 m hm]
    exact (Int.self_le_toNat _).trans (by exact_mod_cast hM ⟨⟨z, hz⟩, rfl⟩)
  by_contra hinf
  set f := Set.Infinite.natEmbedding _ hinf
  rcases Δ.exists_subseq_tendsto_or_index_lt G hij hjl hil (J := fun _ => J) (fun _ => hfam) hfam
      tendsto_const_nhds hab hbc hac hdab hdbc hdac hfree hμ (u := fun n => (f n).1)
      (fun n => (f n).2)
      (fun n => hA _ (f n).2) with ⟨φ, hφ, U, hU, hlim⟩ | ⟨_, _, _, k', μ', hlt, hf, hi, hne⟩
  · have h : Tendsto (fun n => f (φ n)) atTop (𝓝 ⟨U, hU⟩) := tendsto_subtype_rng.2 hlim
    rw [nhds_discrete] at h
    obtain ⟨n, hn⟩ := eventually_atTop.1 (tendsto_pure.1 h)
    exact absurd (f.injective ((hn n le_rfl).trans (hn (n + 1) n.le_succ).symm))
      (hφ n.lt_succ_self).ne
  · exact hne.ne_empty (hneg _ _ _ k' μ' hf (by omega) hi)

end MultiAnalyticData

end FloerAnalysis
