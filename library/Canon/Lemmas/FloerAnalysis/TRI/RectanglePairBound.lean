/-
The index bound of two spliced triangles and the pairs of a counted class.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndexBound
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairIndex

/-!
# Pairs of triangles in counted classes of rectangles

The windings and the indices of two classes of triangles spliced to a class of rectangles add.  So
bounds below on their indices add to one on the index of the pair, from which every non-constant
disc leads one further up, and a pair that is a counted class of index at most zero consists of two
`w`-free classes of index zero (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.hasRectangleBound_spliceFirstPair`,
  `FloerAnalysis.MultiAnalyticData.hasRectangleBound_spliceSecondPair`: the bound of a pair.
* `FloerAnalysis.MultiAnalyticData.isWFree_pieces_spliceFirstPair`,
  `FloerAnalysis.MultiAnalyticData.isWFree_pieces_spliceSecondPair`: the pairs of a counted class.
-/

open Set HeegaardFloer
open scoped Manifold

noncomputable section

namespace FloerAnalysis

variable {N : ℕ} {D : MultiDiagram N}

/-- **The bookkeeping of a pair.**  A class of rectangles with the sums of the windings and the
indices of two classes of triangles has the sum of their bounds and, when it winds about no
basepoint and has index at most their sum, both classes are `w`-free and attain their bounds. -/
theorem MultiDiagram.hasRectangleBound_of_pair {i j l o a b c a' b' c' : Fin N} (hio : i ≠ o)
    (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} {k : D.RectClass x y z v}
    {p : D.Generator a b} {q : D.Generator b c} {r : D.Generator a c} {ψ : D.TriClass p q r}
    {p' : D.Generator a' b'} {q' : D.Generator b' c'} {r' : D.Generator a' c'}
    {ψ' : D.TriClass p' q' r'}
    (hadd : ∀ t, t ∉ (⋃ e, familySet D.curve e) → ∀ n s, IsTriangleMultiplicity t ψ n →
      IsTriangleMultiplicity t ψ' s → HasRectangleWinding t k (n + s))
    (hidx : ∀ ρ ν, IsTriangleIndex (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) ψ ρ →
      IsTriangleIndex (range ∘ D.curve a') (range ∘ D.curve b') (range ∘ D.curve c') ψ' ν →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k (ρ + ν))
    {μ₁ μ₂ : ℤ} (h : D.HasIndexBound ψ μ₁) (h' : D.HasIndexBound ψ' μ₂) :
    D.HasRectangleBound k (μ₁ + μ₂) ∧
    ((∀ m, HasRectangleWinding (D.w m) k 0) → ∀ μ,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k μ →
      μ ≤ μ₁ + μ₂ → μ = μ₁ + μ₂ ∧ IsWFreeTriangle D.w ψ ∧
        IsTriangleIndex (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) ψ μ₁ ∧
        IsWFreeTriangle D.w ψ' ∧
        IsTriangleIndex (range ∘ D.curve a') (range ∘ D.curve b') (range ∘ D.curve c') ψ' μ₂) := by
  have off := fun m => D.w_notMem_familySet m
  have hun := fun m => existsUnique_hasRectangleWinding (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) (D.w_notMem_circle' m o) k
  have hpieces : ∀ m, ∃ n s, IsTriangleMultiplicity (D.w m) ψ n ∧
      IsTriangleMultiplicity (D.w m) ψ' s := fun m => by
    obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m a)
      (D.w_notMem_circle' m b) (D.w_notMem_circle' m c) ψ
    obtain ⟨s, hs, -⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m a')
      (D.w_notMem_circle' m b') (D.w_notMem_circle' m c') ψ'
    exact ⟨n, s, hn, hs⟩
  have hfree : (∀ m, HasRectangleWinding (D.w m) k 0) →
      IsWFreeTriangle D.w ψ ∧ IsWFreeTriangle D.w ψ' := fun hk => by
    have key : ∀ m, IsTriangleMultiplicity (D.w m) ψ 0 ∧
        IsTriangleMultiplicity (D.w m) ψ' 0 := fun m => by
      obtain ⟨n, s, hn, hs⟩ := hpieces m
      have h0 := (hun m).unique (hk m) (hadd _ (off m) n s hn hs)
      have h1 := h.1 m n hn
      have h2 := h'.1 m s hs
      exact ⟨(show n = 0 by omega) ▸ hn, (show s = 0 by omega) ▸ hs⟩
    exact ⟨D.isWFreeTriangle_of_zero fun m => (key m).1, D.isWFreeTriangle_of_zero fun m =>
      (key m).2⟩
  refine ⟨⟨fun m t ht => ?_, fun hk => ?_⟩, fun hk μ hμ hle => ?_⟩
  · obtain ⟨n, s, hn, hs⟩ := hpieces m
    rw [(hun m).unique ht (hadd _ (off m) n s hn hs)]
    linarith [h.1 m n hn, h'.1 m s hs]
  · obtain ⟨hf, hf'⟩ := hfree hk
    obtain ⟨ρ, hρ, h1⟩ := h.2 hf
    obtain ⟨ν, hν, h2⟩ := h'.2 hf'
    exact ⟨ρ + ν, hidx ρ ν hρ hν, by omega⟩
  · obtain ⟨hf, hf'⟩ := hfree hk
    obtain ⟨ρ, hρ, h1⟩ := h.2 hf
    obtain ⟨ν, hν, h2⟩ := h'.2 hf'
    have hsum := MultiAnalyticData.rectangleClassIndex_unique hij hjl hlo hio hμ (hidx ρ ν hρ hν)
    obtain rfl : ρ = μ₁ := by omega
    obtain rfl : ν = μ₂ := by omega
    exact ⟨hsum, hf, hρ, hf', hν⟩

namespace MultiAnalyticData

variable {i j l o : Fin N} (hij : i < j) (hjl : j < l) (hlo : l < o)
  {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}

include hij hjl hlo

/-- A first pair has the sum of the bounds, and in a class without windings about the basepoints
of at most that index both triangles are `w`-free and attain them. -/
theorem hasRectangleBound_spliceFirstPair {t : D.Generator i l} {ψ : D.TriClass x y t}
    {ψ' : D.TriClass t z v} {μ₁ μ₂ : ℤ} (h : D.HasIndexBound ψ μ₁) (h' : D.HasIndexBound ψ' μ₂) :
    D.HasRectangleBound (spliceFirstPair ψ ψ') (μ₁ + μ₂) :=
  (MultiDiagram.hasRectangleBound_of_pair ((hij.trans hjl).trans hlo).ne hij.ne hjl.ne hlo.ne
    (fun _ hp _ _ => hasRectangleWinding_spliceFirstPair (fun e => D.notMem_circle hp i e)
      (fun e => D.notMem_circle hp j e) (fun e => D.notMem_circle hp l e)
      fun e => D.notMem_circle hp o e)
    (fun _ _ => Polygon.isRectangleClassIndex_spliceFirstPair (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
      (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse i l (hij.trans hjl).ne)
      (D.transverse l o hlo.ne) (D.transverse i o ((hij.trans hjl).trans hlo).ne)) h h').1

/-- A second pair has the sum of the bounds. -/
theorem hasRectangleBound_spliceSecondPair {t : D.Generator j o} {ψ : D.TriClass y z t}
    {ψ' : D.TriClass x t v} {μ₁ μ₂ : ℤ} (h : D.HasIndexBound ψ μ₁) (h' : D.HasIndexBound ψ' μ₂) :
    D.HasRectangleBound (spliceSecondPair ψ ψ') (μ₁ + μ₂) :=
  (MultiDiagram.hasRectangleBound_of_pair ((hij.trans hjl).trans hlo).ne hij.ne hjl.ne hlo.ne
    (fun _ hp _ _ => hasRectangleWinding_spliceSecondPair (fun e => D.notMem_circle hp i e)
      (fun e => D.notMem_circle hp j e) (fun e => D.notMem_circle hp l e)
      fun e => D.notMem_circle hp o e)
    (fun _ _ => Polygon.isRectangleClassIndex_spliceSecondPair (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
      (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse j o (hjl.trans hlo).ne)
      (D.transverse l o hlo.ne) (D.transverse i o ((hij.trans hjl).trans hlo).ne)) h h').1

/-- **The first pairs of a counted class.**  Triangles without negative multiplicities and index,
spliced to a counted class of index at most zero, are `w`-free of index zero, and so is it. -/
theorem isWFree_pieces_spliceFirstPair {Z : Finset D.Surface} {A : ∀ a b, D.Generator a b → ℚ}
    {t : D.Generator i l} {ψ : D.TriClass x y t} {ψ' : D.TriClass t z v}
    (h : D.HasIndexBound ψ 0) (h' : D.HasIndexBound ψ' 0) {μ : ℤ} (hμ : μ ≤ 0)
    (hk : D.IsCountedRectangle Z A μ (spliceFirstPair ψ ψ')) :
    μ = 0 ∧ IsWFreeTriangle D.w ψ ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      IsWFreeTriangle D.w ψ' ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) ψ' 0 := by
  simpa using (MultiDiagram.hasRectangleBound_of_pair ((hij.trans hjl).trans hlo).ne hij.ne hjl.ne
    hlo.ne
    (fun _ hp _ _ => hasRectangleWinding_spliceFirstPair (fun e => D.notMem_circle hp i e)
      (fun e => D.notMem_circle hp j e) (fun e => D.notMem_circle hp l e)
      fun e => D.notMem_circle hp o e)
    (fun _ _ => Polygon.isRectangleClassIndex_spliceFirstPair (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
      (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse i l (hij.trans hjl).ne)
      (D.transverse l o hlo.ne) (D.transverse i o ((hij.trans hjl).trans hlo).ne)) h h').2 hk.1 μ
    hk.2.1 (by simpa using hμ)

/-- **The second pairs of a counted class.** -/
theorem isWFree_pieces_spliceSecondPair {Z : Finset D.Surface} {A : ∀ a b, D.Generator a b → ℚ}
    {t : D.Generator j o} {ψ : D.TriClass y z t} {ψ' : D.TriClass x t v}
    (h : D.HasIndexBound ψ 0) (h' : D.HasIndexBound ψ' 0) {μ : ℤ} (hμ : μ ≤ 0)
    (hk : D.IsCountedRectangle Z A μ (spliceSecondPair ψ ψ')) :
    μ = 0 ∧ IsWFreeTriangle D.w ψ ∧
      IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) ψ 0 ∧
      IsWFreeTriangle D.w ψ' ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) ψ' 0 := by
  simpa using (MultiDiagram.hasRectangleBound_of_pair ((hij.trans hjl).trans hlo).ne hij.ne hjl.ne
    hlo.ne
    (fun _ hp _ _ => hasRectangleWinding_spliceSecondPair (fun e => D.notMem_circle hp i e)
      (fun e => D.notMem_circle hp j e) (fun e => D.notMem_circle hp l e)
      fun e => D.notMem_circle hp o e)
    (fun _ _ => Polygon.isRectangleClassIndex_spliceSecondPair (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
      (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse j o (hjl.trans hlo).ne)
      (D.transverse l o hlo.ne) (D.transverse i o ((hij.trans hjl).trans hlo).ne)) h h').2 hk.1 μ
    hk.2.1 (by simpa using hμ)

end MultiAnalyticData

end FloerAnalysis
