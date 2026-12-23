/-
The values at the point of the transforms along a flat word.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.FlatValues
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.PointDiagonal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.KernelComposition
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PointLikeKernels

/-!
# The values at the point of the transforms along a flat word

The transform of the kernel of a flat word, at the structure sheaf of the point, is the composite
of the transforms of its maxima and minima there.  From the point to itself the transform of a
kernel has, in each bidegree, the cohomology of the kernel.  So the values at the point of the
functors along a flat word without ends have the dimensions of the labellings of its circles.

## Main results

* `CautisKamnitzer.nonempty_transform_flatKernel_nil`,
  `CautisKamnitzer.nonempty_transform_flatKernel_true`,
  `CautisKamnitzer.nonempty_transform_flatKernel_false`
* `CautisKamnitzer.nonempty_pointPiece_transform`, `CautisKamnitzer.finrank_pointPiece_flatKernel`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

open Diagram.FlatWord

noncomputable section

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The structure sheaf of the point. -/
abbrev pointUnit (N : ℕ) : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules :=
  unitObject (chartDiagram (Nat.zero_le N) 2 w)

/-- The weight `j` part of the cohomology in degree `i` of an object on `Y₀`, as a functor. -/
abbrev pointPiece (N : ℕ) (i j : ℤ) :
    DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules ⥤ ModuleCat.{0} ℂ :=
  DerivedCategory.homologyFunctor _ i ⋙ ObjectProperty.ι _ ⋙
    (evaluation (chartDiagram (Nat.zero_le N) 2 w).Site _).obj
      ⟨⟨Finset.univ, Finset.univ_nonempty⟩, j⟩

/-- The transform of the kernel of a word, at the structure sheaf of the point. -/
abbrev transformValue (W : List (Bool × ℕ)) (n : ℕ) (hn : n ≤ N) :
    DerivedCategory (chartDiagram hn 2 w).Modules :=
  letI := wordOrder 0
  ((fourierMukai (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram hn 2 w)).obj
    (flatKernel w W n hn)).obj (pointUnit w N)

/-- The empty word gives the structure sheaf. -/
theorem nonempty_transform_flatKernel_nil :
    Nonempty (transformValue w [] 0 (Nat.zero_le N) ≅ pointUnit w N) :=
  letI := wordOrder 0
  ⟨(fourierMukaiIdentityIso (chartDiagram (Nat.zero_le N) 2 w)
    (diagonalSheafZeroLineIso N 2 w)).app _⟩

/-- A maximum applies the transform of its cap. -/
theorem nonempty_transform_flatKernel_true (W : List (Bool × ℕ)) {m i : ℕ} (hm : m ≤ N)
    (hm₂ : m + 2 ≤ N) (hi : i < m + 1) :
    letI := wordOrder m
    Nonempty (transformValue w ((true, i) :: W) (m + 2) hm₂ ≅
      ((fourierMukai (chartDiagram hm 2 w) (chartDiagram hm₂ 2 w)).obj
        (capKernel w hm hm₂ ⟨i, hi⟩)).obj (transformValue w W m hm)) := by
  let _ := wordOrder 0
  let _ := wordOrder m
  unfold transformValue
  rw [flatKernel_true w W hm hm₂ hi]
  exact ⟨(fourierMukaiConvolutionObjIso (chartDiagram (Nat.zero_le N) 2 w)
    (chartDiagram hm 2 w) (chartDiagram hm₂ 2 w) _ _).app _⟩

/-- A minimum applies the transform of its cup. -/
theorem nonempty_transform_flatKernel_false (W : List (Bool × ℕ)) {n i : ℕ} (hn : n ≤ N)
    (hn₂ : n + 2 ≤ N) (hi : i < n + 1) :
    letI := wordOrder (n + 2)
    Nonempty (transformValue w ((false, i) :: W) n hn ≅
      ((fourierMukai (chartDiagram hn₂ 2 w) (chartDiagram hn 2 w)).obj
        (cupKernel w hn₂ hn ⟨i, hi⟩)).obj (transformValue w W (n + 2) hn₂)) := by
  let _ := wordOrder 0
  let _ := wordOrder (n + 2)
  unfold transformValue
  rw [flatKernel_false w W hn hn₂ hi]
  exact ⟨(fourierMukaiConvolutionObjIso (chartDiagram (Nat.zero_le N) 2 w)
    (chartDiagram hn₂ 2 w) (chartDiagram hn 2 w) _ _).app _⟩

/-- **The transform of a kernel between points has at the structure sheaf, in each bidegree, the
cohomology of the kernel.** -/
theorem nonempty_pointPiece_transform
    (K : DerivedCategory
      ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules)
    (i j : ℤ) :
    letI := wordOrder 0
    Nonempty ((pointPiece w N i j).obj
      (((fourierMukai (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram (Nat.zero_le N) 2 w)).obj
        K).obj (pointUnit w N)) ≃ₗ[ℂ] bigradedCohomology w K i j) := by
  let _ := wordOrder 0
  let _ : Unique (Fin 0 → Fin 2) := Pi.uniqueOfIsEmpty _
  let X := chartDiagram (Nat.zero_le N) 2 w
  let e := (fourierMukaiEvalUnitIso X).app K ≪≫
    (derivedPullbackIsoRestrict (Map.diagonal X)
      (bijective_app_pointLike (Map.diagonal X))).app K
  obtain ⟨h⟩ := DerivedCategory.nonempty_homology_mapDerivedCategory_iso
    (Linear.RightModule.restrict (k := ℂ)
      ((Map.diagonal X).siteFunctor (bijective_app_pointLike (Map.diagonal X)))) K i
  exact ⟨(((pointPiece w N i j).mapIso e) ≪≫
    ((evaluation X.Site _).obj ⟨⟨Finset.univ, Finset.univ_nonempty⟩, j⟩).mapIso
      ((ObjectProperty.ι _).mapIso h) ≪≫
    valueIso (X.prod X) _ (B := weightSite w N j) rfl).toLinearEquiv⟩

/-- **The values at the point along a flat word without ends count the choices on its circles.** -/
theorem finrank_pointPiece_flatKernel {W : List (Bool × ℕ)} (hW : IsPath 0 W 0)
    (hN : Fits N 0 W) (i j : ℤ) :
    Module.Finite ℂ ((pointPiece w N i j).obj (transformValue w W 0 (Nat.zero_le N))) ∧
      Module.finrank ℂ ((pointPiece w N i j).obj (transformValue w W 0 (Nat.zero_le N))) =
        shiftCount ((1, 1) : ℤ × ℤ) (-1, -1) (numCircles W) (i, j) := by
  obtain ⟨hF, hr⟩ := finrank_bigradedCohomology_flatKernel w hW hN i j
  obtain ⟨e⟩ := nonempty_pointPiece_transform w (flatKernel w W 0 (Nat.zero_le N)) i j
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans hr⟩

end CautisKamnitzer

end
