/-
The filtered tilde complex of a grid diagram is a copy of the hat complex of its torus diagram.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.Grid.DomainGrading
import Canon.Lemmas.FloerAnalysis.Grid.RectangleCount
import Canon.Lemmas.Grid.TotalAlexander
import Canon.Lemmas.GridConcordance.Mirror.TildeFiltered

/-!
# The tilde complex as a hat complex

On the diagram of a grid diagram the relative Maslov grading is the difference of the grid Maslov
gradings and the levels of the centres of the squares with an `X` are the differences of the
total Alexander gradings.  With the differential of
`FloerAnalysis.Grid.hatDifferential_single_apply` the filtered tilde complex is a copy of the hat
complex (Manolescu, Ozsváth and Sarkar, Theorem 3.3).

## Main results

* `FloerAnalysis.Grid.blackPoints`: the centres of the squares with an `X`.
* `FloerAnalysis.Grid.maslov_sub_eq_of_hasDegreeDifference`: the relative Maslov grading.
* `FloerAnalysis.Grid.isLevel_totalAlexander`: the levels.
* `FloerAnalysis.Grid.isHatComplex_tildeComplex`: the copy.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer
open _root_.Grid (State)
open scoped Manifold ContDiff

variable {n : ℕ}

open Classical in
/-- The centres of the squares with an `X`. -/
def blackPoints (G : _root_.Grid.Diagram n) : Finset AngleTorus :=
  Finset.univ.image fun i => squareCentre n i (G.X i)

/-- The grid Maslov gradings have the differences of the relative Maslov grading. -/
theorem maslov_sub_eq_of_hasDegreeDifference (G : _root_.Grid.Diagram n) (hn : n ≠ 0)
    (hindex : ∀ (x y : State n) (φ : GridClass n x y) (μ : ℤ) (f : AngleTorus → ℤ),
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ μ →
      IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
        (μ : ℚ) = eulerMeasure (range ∘ horizontal n) (range ∘ vertical n) f +
          pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f
            (SymmetricProductSpace.mk (stateTuple n x)) +
          pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f
            (SymmetricProductSpace.mk (stateTuple n y)))
    {x y : State n} {m : ℤ}
    (h : (torusDiagram G hn).HasDegreeDifference (gridGenerators n x) (gridGenerators n y) m) :
    G.maslov x - G.maslov y = m := by
  obtain ⟨φ, μ, nw, hμ, hnw, rfl⟩ := h
  have hn2 : 2 ≤ n := by
    by_contra hlt
    obtain rfl : n = 1 := by omega
    exact G.O_ne_X 0 (Subsingleton.elim _ _)
  let ψ : GridClass n x y := φ
  obtain ⟨f, hf⟩ := exists_isDomain ψ
  have h4 := index_eq_pointSum hn2 hindex (φ := ψ) hμ hf
  have hM := maslov_sub_maslov G (cornerDiff_cellValue_eq hf)
  have hO : ∀ i, cellValue n f (i, G.O i) = nw i := fun i =>
    (hf _ (squareCentre_notMem i (G.O i)) (nw i)).1 (hnw i) |>.symm
  simp only [hO] at hM
  show G.maslov x - G.maslov y = μ - 2 * ∑ i : Fin n, nw i
  linarith

/-- The total Alexander grading gives the levels of the centres of the squares with an `X`. -/
theorem isLevel_totalAlexander (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    (torusDiagram G hn).IsLevel (blackPoints G)
      (G.totalAlexander ∘ (gridGenerators n).symm) := by
  classical
  intro s t φ c m hc hm
  obtain ⟨x, rfl⟩ := (gridGenerators n).surjective s
  obtain ⟨y, rfl⟩ := (gridGenerators n).surjective t
  let ψ : GridClass n x y := φ
  obtain ⟨f, hf⟩ := exists_isDomain ψ
  have hO : ∀ i, cellValue n f (i, G.O i) = c := fun i =>
    (hf _ (squareCentre_notMem i (G.O i)) c).1 (hc i) |>.symm
  have hX : ∀ i, cellValue n f (i, G.X i) = m (squareCentre n i (G.X i)) := fun i =>
    (hf _ (squareCentre_notMem i (G.X i)) _).1
      (hm _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) |>.symm
  have hsum : ∑ p ∈ blackPoints G, (m p - c) = ∑ i, (m (squareCentre n i (G.X i)) - c) :=
    Finset.sum_image fun i _ j _ h => (squareCentre_inj h).1
  show G.totalAlexander ((gridGenerators n).symm (gridGenerators n x)) -
    G.totalAlexander ((gridGenerators n).symm (gridGenerators n y)) =
      ((∑ p ∈ blackPoints G, (m p - c) : ℤ) : ℤ)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine (Int.cast_injective (α := ℚ)) ?_
  rw [Int.cast_sub, G.totalAlexander_cast, G.totalAlexander_cast, ← Finset.sum_sub_distrib]
  simp only [alexander_sub_alexander G (cornerDiff_cellValue_eq hf), hO, hX]
  rw [← Int.cast_sum]
  refine congrArg Int.cast (Eq.trans ?_ hsum.symm)
  exact Finset.sum_fiberwise Finset.univ G.comp fun i => m (squareCentre n i (G.X i)) - c

/-- **The tilde complex is a copy of the hat complex of the grid**, filtered by the centres of
the squares with an `X`, for a path for which the index formula and the counts in nice diagrams
hold. -/
theorem isHatComplex_tildeComplex (G : _root_.Grid.Diagram n) (hn : n ≠ 0)
    {J : ℝ → ∀ p : SymmetricProductSpace AngleTorus n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) p}
    (hindex : ∀ (x y : ↥(torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n)))
      (φ : WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n)) x.1 y.1),
      (∃! μ : ℤ, IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ μ) ∧
        (∃ f : AngleTorus → ℤ, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f) ∧
        ∀ (μ : ℤ) (f : AngleTorus → ℤ),
          IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ μ →
          IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
            (μ : ℚ) = eulerMeasure (range ∘ horizontal n) (range ∘ vertical n) f +
              pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f x.1 +
              pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f y.1)
    (hcount : ∀ (x y : ↥(torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n)))
      (φ : WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n)) x.1 y.1),
      IsWFree (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G) φ →
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 →
        (∀ f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
            (IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) 2 x.1 y.1 f) →
          (¬ ((torusDiagram G hn).genus = 2 ∧ (torusDiagram G hn).k = 1) →
            Odd (unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
              (torus (range ∘ vertical n)) x.1 y.1 φ).ncard) ∧
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n))
              x.1 y.1) (_ : IsDomain (range ∘ horizontal n) (range ∘ vertical n) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
              (torus (range ∘ vertical n)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f ∧
            (IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
            (torus (range ∘ vertical n)) x.1 y.1 φ = ∅)) :
    IsHatComplex (torusDiagram G hn) J (blackPoints G) (GridConcordance.tildeComplex G) := by
  refine ⟨gridGenerators n, fun x y m h => ?_, isLevel_totalAlexander G hn, fun x y => ?_⟩
  · exact maslov_sub_eq_of_hasDegreeDifference G hn
      (fun a b φ => (hindex (gridGenerators n a) (gridGenerators n b) φ).2.2) h
  · exact (hatDifferential_single_apply G hn hindex hcount x y).symm

end FloerAnalysis.Grid
