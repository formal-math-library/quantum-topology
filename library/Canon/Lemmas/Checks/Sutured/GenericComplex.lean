/-
Sutured Floer homology is the homology of a chain complex.
-/
import Canon.Lemmas.Checks.Sutured.FloerComplex
import Canon.Lemmas.FurtherNotions.SuturedPaths.Square
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Sutured Floer homology is the homology of a chain complex

The differential of an admissible balanced diagram takes a generator to the sum of the generators,
each as often as rigid holomorphic disks lead to it.  Along a generic path of complex structures its
square is zero, with coefficients in any commutative ring, and sutured Floer homology is the
homology of this complex.

* `FurtherNotions.holdsForGenericPath_suturedFloerHomology_iso`
-/

open scoped Manifold ContDiff
open CategoryTheory Sutured Finsupp

namespace FurtherNotions

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)}

/-- **Sutured Floer homology is the homology of a chain complex.**  Let the diagram be admissible,
and the path of complex structures generic.  Then `∂ x = ∑ y, #M(x, y) y` is a differential on the
free module on the generators, and the homology of this complex is `SFH(Σ, α, β; R)`. -/
theorem holdsForGenericPath_suturedFloerHomology_iso (R : Type) [CommRing R]
    (hD : D.IsAdmissible) (or : T.Orientations) : T.HoldsForGenericPath fun J =>
      ∃ (d : (D.Generator →₀ R) →ₗ[R] (D.Generator →₀ R)) (h : d ∘ₗ d = 0),
        (∀ x, d (single x 1) = ∑ᶠ y : D.Generator,
          single y ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : R)) ∧
        Nonempty (suturedFloerHomology R J or ≅ (ShortComplex.moduleCatMk d d h).homology) := by
  classical
  have := FarFloer.Sutured.finite_generator (D := D)
  have := Fintype.ofFinite D.Generator
  refine (SuturedPaths.holdsForGenericPath_signedDifferential_comp_self hD or).mono fun J hJ => ?_
  let N : Matrix D.Generator D.Generator ℤ :=
    .of fun y x => or.signedCount J.1 x y (D.IsCounted x y)
  let e := Equiv.Set.univ D.Generator
  let b := Finsupp.basisSingleOne (R := ℤ) (ι := ↥(Set.univ : Set D.Generator))
  -- the matrix of the integral differential
  have hN : or.signedDifferential J.1 D.IsCounted Set.univ =
      Matrix.toLin b b (N.submatrix e e) := b.ext fun x => by
    rw [Matrix.toLin_self, coe_basisSingleOne, HeegaardFloer.CoherentOrientation.signedDifferential]
    simp [N, e, finsum_eq_sum_of_fintype]
  have h0 : N * N = 0 := by
    have h := hJ.1
    rw [hN, ← Matrix.toLin_mul, Matrix.submatrix_mul_equiv, LinearEquiv.map_eq_zero_iff] at h
    exact Matrix.ext fun y x => congrFun (congrFun h (e.symm y)) (e.symm x)
  let b' := Finsupp.basisSingleOne (R := R) (ι := D.Generator)
  let d := Matrix.toLin b' b' (N.map (Int.castRingHom R))
  have hd (x) : d (single x 1) = ∑ᶠ y : D.Generator,
      single y ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : R) := by
    have hb : b' x = single x 1 := congrFun Finsupp.coe_basisSingleOne x
    rw [← hb, Matrix.toLin_self]
    simp [b', N, finsum_eq_sum_of_fintype]
  have h : d ∘ₗ d = 0 := by
    rw [← Matrix.toLin_mul, ← Matrix.map_mul, h0]
    simp
  exact ⟨d, h, hd, nonempty_suturedFloerHomology_iso R J or hd h⟩

end FurtherNotions
