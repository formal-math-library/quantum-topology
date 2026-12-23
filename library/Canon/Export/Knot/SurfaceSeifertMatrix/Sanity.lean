import Canon.Export.Knot.SurfaceSeifertMatrix
import Canon.Knot.SeifertMatrix.Sanity
import Canon.Lemmas.Export.Knot.SurfaceSeifertLaws

/-!
# Tests for Seifert matrices of a given surface

* Forgetting the surface gives back the Seifert matrices of the link.
* The flat disc, the flat annulus, the band with one full twist and the torus with one hole have
  the expected matrices, and no matrices of the wrong size or sign.
* The orientation is part of the datum: the disc with the downward normal has no matrix as a
  surface of the counterclockwise circle.
* The matrices of one surface are one class of matrices under unimodular congruence, in particular
  they are closed under a change of the order of the basis.
* For a surface of genus `g` of a knot they have size `2 g`, and `S - Sᵀ`, the intersection form,
  has determinant one.
-/

namespace Export

open scoped Manifold Matrix
open Knot

/-- A matrix is a Seifert matrix of a link exactly when it is one of some surface of the link. -/
theorem exists_isSurfaceSeifertMatrix_iff {n r : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (S : Matrix (Fin r) (Fin r) ℤ) :
    (∃ F ν, IsSurfaceSeifertMatrix L F ν S) ↔ IsSeifertMatrix L S :=
  Iff.rfl

/-- The matrices of the flat disc, oriented upwards, are the empty ones. -/
theorem isSurfaceSeifertMatrix_planeDisc_iff {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSurfaceSeifertMatrix unknot planeDisc
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) S ↔ r = 0 :=
  ⟨fun h => (isSeifertMatrixOn_planeDisc_iff _ S).1 h.2,
    fun h => ⟨isOrientedSeifertSurface_unknot_planeDisc,
      (isSeifertMatrixOn_planeDisc_iff _ S).2 h⟩⟩

/-- The flat disc has no `1 × 1` Seifert matrix. -/
theorem not_isSurfaceSeifertMatrix_planeDisc_zero :
    ¬ IsSurfaceSeifertMatrix unknot planeDisc
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (0 : Matrix (Fin 1) (Fin 1) ℤ) := fun h =>
  one_ne_zero ((isSurfaceSeifertMatrix_planeDisc_iff _).1 h)

/-- Oriented downwards, the flat disc is not a surface of the counterclockwise circle. -/
theorem not_isSurfaceSeifertMatrix_planeDisc_downward (S : Matrix (Fin 0) (Fin 0) ℤ) :
    ¬ IsSurfaceSeifertMatrix unknot planeDisc
      (fun _ => EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) S := fun h =>
  not_isOrientedSeifertSurface_unknot_planeDisc_downward h.1

/-- The only matrix of the flat annulus is the `1 × 1` zero matrix. -/
theorem isSurfaceSeifertMatrix_planeAnnulus_iff {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSurfaceSeifertMatrix annulusLink planeAnnulus
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) S ↔ r = 1 ∧ ∀ i j, S i j = 0 :=
  ⟨fun h => (isSeifertMatrixOn_planeAnnulus_iff S).1 h.2,
    fun h => ⟨isOrientedSeifertSurface_annulusLink_planeAnnulus,
      (isSeifertMatrixOn_planeAnnulus_iff S).2 h⟩⟩

/-- The band with one full twist has the matrix with the single entry `-1`. -/
theorem isSurfaceSeifertMatrix_twistedBand :
    IsSurfaceSeifertMatrix bandLink twistedBand bandNormal !![-1] :=
  ⟨isOrientedSeifertSurface_bandLink_twistedBand, isSeifertMatrixOn_twistedBand⟩

/-- The sign of a Seifert matrix is determined: the band does not have the entry `1`. -/
theorem not_isSurfaceSeifertMatrix_twistedBand_one :
    ¬ IsSurfaceSeifertMatrix bandLink twistedBand bandNormal !![1] := fun h =>
  not_isSeifertMatrixOn_twistedBand_one h.2

/-- The torus with one hole has a matrix that is not symmetric. -/
theorem isSurfaceSeifertMatrix_handleSurface :
    IsSurfaceSeifertMatrix unknot handleSurface handleNormal !![0, 0; -1, 0] :=
  ⟨isOrientedSeifertSurface_unknot_handleSurface, isSeifertMatrixOn_handleSurface⟩

/-- The torus with one hole has no symmetric matrix of size two. -/
theorem not_isSurfaceSeifertMatrix_handleSurface_zero :
    ¬ IsSurfaceSeifertMatrix unknot handleSurface handleNormal
      (0 : Matrix (Fin 2) (Fin 2) ℤ) := fun h =>
  not_isSeifertMatrixOn_handleSurface_zero h.2

/-- **Change of basis.** The matrices of one surface are those congruent to any one of them by a
unimodular matrix. -/
theorem isSurfaceSeifertMatrix_iff_congr {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {S : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSurfaceSeifertMatrix L F ν S) (S' : Matrix (Fin r) (Fin r) ℤ) :
    IsSurfaceSeifertMatrix L F ν S' ↔
      ∃ P : Matrix (Fin r) (Fin r) ℤ, IsUnit P.det ∧ S' = Pᵀ * S * P :=
  h.iff_congr S'

/-- For a surface of genus `g` of a knot, the matrices have size `2 g`. -/
theorem size_eq_two_mul_genus {r g : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {S : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSurfaceSeifertMatrix K F ν S) (hg : Surface.IsOfType F g 1 0) : r = 2 * g :=
  (h.size_eq_and_det_sub_transpose hg).1

/-- **The intersection form.** For a surface of a knot, `S - Sᵀ` has determinant one. -/
theorem det_sub_transpose {r : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {S : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSurfaceSeifertMatrix K F ν S) : (S - Sᵀ).det = 1 :=
  h.det_sub_transpose

/-- Reordering the basis permutes rows and columns alike. -/
theorem IsSurfaceSeifertMatrix.submatrix {n r : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {S : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSurfaceSeifertMatrix L F ν S) (σ : Equiv.Perm (Fin r)) :
    IsSurfaceSeifertMatrix L F ν (S.submatrix σ σ) := by
  obtain ⟨hF, x₀, a, b, hsm, hrep, hS⟩ := h
  refine ⟨hF, x₀, a ∘ σ, b.reindex σ.symm, fun i => hsm (σ i), fun i => ?_, ?_⟩
  · obtain ⟨g, hg, hb⟩ := hrep (σ i)
    exact ⟨g, hg, by rw [Module.Basis.reindex_apply, Equiv.symm_symm]; exact hb⟩
  · filter_upwards [hS] with ε hε i j
    exact hε (σ i) (σ j)

end Export
