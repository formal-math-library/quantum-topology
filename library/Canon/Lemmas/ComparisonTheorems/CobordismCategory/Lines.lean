import Canon.Lemmas.CobordismProgram.Theta.InfiniteGrassmannian

/-!
# The line through a vector

The line of `ℝ^∞` through a non-zero vector of `ℝ^q` is a point of `BO(1)` that depends
continuously on the vector, as for the tangent lines of a curve.

## Main definitions

* `ComparisonTheorems.CobordismCategory.lineThrough q`: the map from the non-zero vectors to `BO(1)`.
-/

open CobordismProgram.Theta TopCat

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-- The line of `ℝ^∞` through a non-zero vector of `ℝ^q`. -/
def lineThrough (q : ℕ) : C({v : EuclideanSpace ℝ (Fin q) // v ≠ 0}, infiniteGrassmannian 1) where
  toFun v := ⟨Submodule.span ℝ {finiteCoordinates q v.1}, by
    rw [← Module.finrank_eq_rank, finrank_span_singleton
      ((map_ne_zero_iff _ (finiteCoordinates_injective q)).2 v.2), Nat.cast_one]⟩
  continuous_toFun := by
    have h (v : {v : EuclideanSpace ℝ (Fin q) // v ≠ 0}) :
        Orthonormal ℝ fun _ : Fin 1 => (‖v.1‖⁻¹ : ℝ) • v.1 :=
      ⟨fun _ => by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)],
        fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    have hc : Continuous fun v : {v : EuclideanSpace ℝ (Fin q) // v ≠ 0} =>
        (‖v.1‖⁻¹ : ℝ) • v.1 :=
      (continuous_subtype_val.norm.inv₀ fun v => norm_ne_zero_iff.2 v.2).smul
        continuous_subtype_val
    refine ((continuous_plane (d := 1) q).comp
      (Continuous.subtype_mk (continuous_pi fun _ => hc) h)).congr fun v => Subtype.ext ?_
    change Submodule.span ℝ (Set.range fun _ : Fin 1 => finiteCoordinates q (‖v.1‖⁻¹ • v.1)) = _
    rw [Set.range_const, map_smul]
    exact Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 v.2))) _

end ComparisonTheorems.CobordismCategory
