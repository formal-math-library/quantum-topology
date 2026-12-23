import Canon.Bordism.Higher.FramedAction

/-!
# The orthogonal group acting on the frames of framed bordisms

A framing identifies the stabilised tangent space at a point with `ℝ^n`; read backwards it is a
frame, which sends a vector of `ℝ^n` to a stabilised tangent vector.  The action of the orthogonal
group follows the framings with the matrix, so it precomposes the frames with the inverse matrix.

## Main results

* `Checks.RotatedFrames.mem_smul_graph_iff`
-/

open CategoryTheory Opposite Bundle HigherBord

namespace Checks.RotatedFrames

variable {n d : ℕ} {m : HigherCat.SegalGamma} {K : (Fin d → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ}

/-- **On frames a matrix acts by precomposing with its inverse.**  A point `x` of the graph of the
stabilised tangent bundle is a tangent vector at a point over the parameter `x.1.2.2`.  It is the
value of the new frame at `v` exactly when it is the value of the old frame at `(γ x.1.2.2)⁻¹ v`. -/
theorem mem_smul_graph_iff (γ : C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) (β : Fin m)
    (x : TotalInf d L.unop.len × ((ℕ → ℝ) × (Fin d → ℝ))) (v : EuclideanSpace ℝ (Fin n)) :
    (x, TotalSpace.mk PUnit.unit v) ∈
        ((((PBordFrGamma.mod n d).obj m).obj K).mod.smul.app L (γ, p)).1.2 β ↔
      (x, TotalSpace.mk PUnit.unit (orthogonalLinearEquiv (γ x.1.2.2)⁻¹ v)) ∈ p.1.2 β := by
  have e (y : EuclideanSpace ℝ (Fin n)) (g : Matrix.orthogonalGroup (Fin n) ℝ) :
      orthogonalLinearEquiv g (orthogonalLinearEquiv g⁻¹ y) = y := by
    rw [← orthogonalLinearEquiv_mul, mul_inv_cancel, orthogonalLinearEquiv_one]
  have e' (y : EuclideanSpace ℝ (Fin n)) (g : Matrix.orthogonalGroup (Fin n) ℝ) :
      orthogonalLinearEquiv g⁻¹ (orthogonalLinearEquiv g y) = y := by
    rw [← orthogonalLinearEquiv_mul, inv_mul_cancel, orthogonalLinearEquiv_one]
  refine ⟨?_, fun h => ⟨_, h, Prod.ext rfl (congrArg (TotalSpace.mk PUnit.unit) (e v _))⟩⟩
  rintro ⟨⟨x', _, w⟩, h, hz⟩
  obtain rfl : x' = x := congrArg Prod.fst hz
  obtain rfl : orthogonalLinearEquiv (γ x'.1.2.2) w = v :=
    congrArg (fun z => TotalSpace.snd (Prod.snd z)) hz
  exact (congrArg (fun u => (x', TotalSpace.mk PUnit.unit u) ∈ p.1.2 β) (e' w _)).mpr h

end Checks.RotatedFrames
