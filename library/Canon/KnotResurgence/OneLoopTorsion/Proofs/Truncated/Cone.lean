/-
The torsion of the cone of the map from the spine to the truncated triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.Blocks
import Canon.Lemmas.SpineCalculus.OneLoop.Expansion

/-!
# The spine is simple homotopy equivalent to the truncated triangulation

The map from the spine complex to the twisted chains of the subdivided truncated triangulation is
the inclusion of an expansion along the matching of its simplices, so its cone has torsion a sign.

## Main results

* `SpineCalculus.OneLoop.Truncated.exists_sign_matTorsion_coneMat_inclMatrix`: the sign.
-/

noncomputable section

open Matrix TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop.Truncated

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
  {x₀ : M} {γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)}
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  {V : VertexLift T}

/-- The frame at a wedge is invertible. -/
theorem det_wedgeFrame_ne_zero (s : T.Wedge) : (V.wedgeFrame s).det ≠ 0 := by
  have hb : brk (V.vec s.1 (s.2.1 0)) (V.vec s.1 (s.2.1 1)) ≠ 0 :=
    V.brk_ne_zero _ _ _ (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 1))
  rw [VertexLift.wedgeFrame, det_frameMatrix hb, neg_ne_zero]
  exact pow_ne_zero 2 hb

open Classical in
/-- **The cone of the map from the spine has torsion a sign.** -/
theorem exists_sign_matTorsion_coneMat_inclMatrix (h : T.IsOrientedIdeal)
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      ρ (T.crossingLoop γ f)) :
    ∃ s : ℤˣ, SpineCalculus.Torsion.matTorsion (SpineCalculus.Torsion.coneMat
      ((triangulation hI).twistedBoundary (Hyperbolic.adjointPSL.comp ρ) (lifts γ))
      V.spineMatrix (inclMatrix hI γ ρ V)) = ((s : ℤ) : ℂ) := by
  have : ∀ n, Fintype (Pair T n) := fun n => Fintype.ofFinite _
  exact SpineCalculus.exists_sign_matTorsion_coneMat_of_matching
    (σ := fun n => Pair T n × Fin 3) ⟨fun p => (isEmpty_pair (T := T)).false p.1⟩
    (chainSplit hI h) (m := (triangulation hI).numVertices + 2)
    (fun k hk => by
      have := TriangulationB.isEmpty_simplex_of_numVertices_le (triangulation hI)
        (show (triangulation hI).numVertices ≤ k by omega)
      infer_instance)
    V.spineMatrix (V.spineMatrix_mul h) _
    ((triangulation hI).twistedBoundary_mul_twistedBoundary (Hyperbolic.adjointPSL.comp ρ)
      (lifts γ))
    (inclMatrix hI γ ρ V) (twistedBoundary_mul_inclMatrix hI γ ρ hρ h)
    (inclMatrix_chainSplit_lower hI γ ρ h V)
    (det_inclMatrix_kept_sq hI γ ρ h V fun e => det_wedgeFrame_ne_zero _)
    fun n => det_twistedBoundary_matched_sq hI γ ρ h n

end SpineCalculus.OneLoop.Truncated

end
