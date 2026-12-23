import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.ClosedUnknot
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedSeries
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration

/-!
# The Kontsevich–LMO invariant of a closed diagram is the Århus integral

A value of the Kontsevich–LMO invariant computed from a diagram of a framed link in `ℝ³`, without
arcs, is the rational series that becomes over the complex numbers the Århus integral computed
from any string link that closes to the link.

## Main results

* `FiniteTypeFoundations.exists_eq_ofClosed_of_isSurgeryValue`.
-/

open scoped Manifold
open StrandChord Jacobi
open Kontsevich (ParenthesizedDiagram)

noncomputable section

namespace FiniteTypeFoundations

/-- A map of rings takes the inverse of a unit to the inverse of its image. -/
theorem map_inverse_of_isUnit {A B : Type*} [Ring A] [Ring B] (f : A →+* B) {y : A}
    (hy : IsUnit y) : f (Ring.inverse y) = Ring.inverse (f y) := by
  obtain ⟨u, rfl⟩ := hy
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map f.toMonoidHom u)).symm

/-- **The closed case of the Kontsevich–LMO invariant.** -/
theorem exists_eq_ofClosed_of_isSurgeryValue {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {k : ℕ}
    {D : QTangleDecomposition (ArcIndex 0 0 ⊕ Fin k)} {Lk : Matrix (Fin k) (Fin k) ℤ}
    {z : JacobiSeries ℚ (ArcIndex 0 0)} (hz : IsSurgeryValue Φ D Lk z)
    {P : ParenthesizedDiagram k} (hl : D.levels = P.slices) (ht : D.top = 1)
    (hw : ∀ i, D.walk (Sum.inr i) = P.walk i)
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hP : P.Presents L)
    (hLk : L.toSphere.toLink.linkingMatrix L.framing = Lk)
    {T : TangleB k 0} (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) :
    ∃ y, z = JacobiSeries.ofClosed _ y ∧
      Space.Completed.baseChange (algebraMap ℚ ℂ) y = Aarhus.integral T L := by
  obtain ⟨hdet, G, hlift, hgA, rfl⟩ := hz
  set Lam : Matrix (Colour k) (Colour k) ℚ := Lk.map ((↑) : ℤ → ℚ)
  set e : ArcIndex 0 0 ⊕ Fin k ≃ Colour k := Equiv.emptySum (ArcIndex 0 0) (Fin k)
  set G' : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds k)) :=
    GradedCompletion.mk _ fun d =>
      ⟨GaussianParts.recolour (κ := fun _ : ArcIndex 0 0 ⊕ Fin k => SiteKind.asterisk)
          (fun _ => rfl) e (G.1 d),
        GaussianParts.recolour_mem_degreePart _ e d _ (G.2 d)⟩
  have hG' : ∀ d, GradedCompletion.component _ d G' =
      GaussianParts.recolour (κ := fun _ : ArcIndex 0 0 ⊕ Fin k => SiteKind.asterisk)
        (fun _ => rfl) e (G.1 d) :=
    fun d => GradedCompletion.component_mk _ _
  have hopen : ofOpenSeries (ArcIndex 0 0 ⊕ Fin k) G =
      JacobiSeries.recolour ℚ (Sum.inr : Fin k → ArcIndex 0 0 ⊕ Fin k) (ofOpenSeriesHom k G') := by
    refine GradedCompletion.ext fun d => ?_
    rw [component_ofOpenSeries, component_recolour_ofOpen, hG', ofOpenSpace_eq_recolour e]
    rfl
  rw [hopen] at hgA ⊢
  have hg : IsGaussian Lam G' := isGaussian_of_isGaussianAlong hgA
  obtain ⟨yp, hyp, hcp⟩ := exists_unknotFactor_eq_ofClosed hΦ hG (ε := 1) (Or.inl rfl)
  obtain ⟨yn, hyn, hcn⟩ := exists_unknotFactor_eq_ofClosed hΦ hG (ε := -1) (Or.inr rfl)
  have hunit : ∀ {y : Space.Completed ℚ} {ε : ℤ},
      Space.Completed.baseChange (algebraMap ℚ ℂ) y = Aarhus.unknotIntegral ε → IsUnit y :=
    fun {y ε} hy => GradedCompletion.isUnit_of_component_zero_eq_one _
      (Space.baseChange_rat_complex_injective (L := Empty) (by
        rw [← Space.Completed.component_baseChange, hy, Aarhus.component_zero_unknotIntegral,
          Space.baseChange_one]))
  set σp := (Lk.map ((↑) : ℤ → ℝ)).posInertia
  set σn := (Lk.map ((↑) : ℤ → ℝ)).negInertia
  refine ⟨Ring.inverse yp ^ σp * Ring.inverse yn ^ σn * gaussianIntegral Lam G', ?_, ?_⟩
  · have hinv : ∀ {y : Space.Completed ℚ}, IsUnit y →
        Ring.inverse (JacobiSeries.ofClosed Empty y) =
          JacobiSeries.ofClosed Empty (Ring.inverse y) := fun {y} hy => by
      rw [← ofClosedHom_apply, ← ofClosedHom_apply]
      exact (map_inverse_of_isUnit (ofClosedHom Empty).toRingHom hy).symm
    rw [gaussianIntegralAlong_ofOpen hg, signatureFactor, hyp, hyn, hinv (hunit hcp),
      hinv (hunit hcn), map_mul, map_pow, map_pow, recolour_ofClosed, recolour_ofClosed]
    simp only [← ofClosedHom_apply, map_mul, map_pow]
    rfl
  · rw [map_mul, map_mul, map_pow, map_pow, map_inverse_of_isUnit _ (hunit hcp), map_inverse_of_isUnit _ (hunit hcn), hcp,
      hcn, Aarhus.integral, hLk,
      baseChange_gaussianIntegral_eq_preIntegral hΦ hG e hl ht hw hP hT hTL ?_
        (isUnit_iff_ne_zero.2 hdet) ?_ hG' hg]
    · ext i j
      simp [Lam, Aarhus.matrixOf, hLk]
    · rw [QTangleDecomposition.integralNu] at hlift
      convert hlift using 5 with x
      rcases x with x | x
      · exact isEmptyElim x
      · rfl

end FiniteTypeFoundations

end
