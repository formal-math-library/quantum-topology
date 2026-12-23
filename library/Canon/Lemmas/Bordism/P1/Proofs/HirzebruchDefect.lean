/-
Every p₁-structure on a closed three-manifold has exactly one Hirzebruch defect.
-/
import Canon.Lemmas.Bordism.P1.DefectUnique
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberExists
import Canon.Lemmas.Manifold.Pontryagin.Proofs.SignatureTheorem

/-!
# Existence and uniqueness of the Hirzebruch defect

A closed oriented three-manifold bounds a compact oriented four-manifold, which has tangent data
adapted to any p₁-structure.  So the structure has a Hirzebruch defect, and by the signature theorem
only one, which can be found from any filling.

## Main results

* `BordismB.existsUnique_isHirzebruchDefect`: existence and uniqueness.
* `BordismB.isHirzebruchDefect_of_diffeomorph`: the defect from a filling over any model.
-/

open scoped Manifold ContDiff
open Set Module Manifold

noncomputable section

namespace BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Every p₁-structure on a closed three-manifold has exactly one Hirzebruch defect.** -/
theorem existsUnique_isHirzebruchDefect (α : P1Lift o 0) : ∃! s, IsHirzebruchDefect α s := by
  borelize BoundingModel
  obtain ⟨W, -⟩ := ({ carrier := M, orientation := o } :
    ClosedOrientedManifold 3).exists_componentwise_bounding
  obtain ⟨n, hn⟩ := exists_isSignature_bounding W
  have hb : (𝓡 3).boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  obtain ⟨β, hαβ, hβ, -⟩ := P1Lift.Smoothing.exists_homotopic_smooth α (S := ∅) (U := ∅)
    isClosed_empty isOpen_empty Subset.rfl hb.subset fun q hq => hq.elim
  obtain ⟨m, D, hD⟩ := Manifold.exists_isAdapted W (isSmoothFamily_const hβ) 1
  have h := (isHirzebruchDefect_of_isAdapted hβ one_pos hD hn).of_homotopic hαβ
  exact ⟨_, h, fun s hs => hs.eq_of_signatureFormula
    (fun _ => integral_form_eq_three_mul_signature) h⟩

/-- **The Hirzebruch defect from a filling over any model** of the boundary. -/
theorem isHirzebruchDefect_of_diffeomorph {α : P1Lift o 0} (hα : IsSmoothP1 α) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (CollarModel E)] [BorelSpace (CollarModel E)] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {P : Type} [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold I ∞ P] {q : Manifold.Orientation I P} {W : Bounding I P q} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {D : TangentData ((𝓡∂ 1).prod I) W.carrier ((Fin 4 → ℂ) × G)} (ψ : P ≃ₘ^∞⟮I, 𝓡 3⟯ M)
    (hψ : q.Preserves o ψ) {γ : P1Lift q 0} {hγ : P1Lift.IsSmoothFamily fun _ : ℝ => γ}
    (h : ∀ (x : P) (v : TangentSpace I x),
      γ.toFun x (0, v) = α.toFun (ψ x) (0, mfderiv I (𝓡 3) ψ x v))
    {R : ℝ} (hR : 0 < R) (hD : D.IsAdapted hγ R) {n : ℤ} (hn : IsSignature 1 W.orientation n) :
    IsHirzebruchDefect α (integral ((𝓡∂ 1).prod I) W.orientation D.form - 3 * (n : ℝ)) := by
  obtain ⟨s, hs, -⟩ := existsUnique_isHirzebruchDefect α
  exact hs.eq_of_isAdapted (fun _ => integral_form_eq_three_mul_signature) ψ hψ
    (P1Lift.homotopic_equivalence.refl α) hα h hR hD hn ▸ hs

end BordismB

end
