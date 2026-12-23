/-
Simplices are isometrically embedded in the orthoscheme complex of the braid group.
-/
import Canon.Lemmas.Braid.OrthoschemeComplex.StarChart

/-!
# Edge lengths in the orthoscheme complex

The coordinates of the star of `1`, read in every point, are `1`-Lipschitz for the length metric
and preserve the coordinates of the simplices at `1`. So these simplices keep their Euclidean
distances, and an edge from `g` to `g * s` has length the square root of the length of `s`.

## Main results

* `Braid.OrthoschemeComplex.edist_eq_coordDist_of_one_mem`: simplices at `1`.
* `Braid.OrthoschemeComplex.edist_vertex_mul_simple`: the edges.
-/

open Geometry.OrthoschemeComplex (vertex coordDist)

namespace Braid.OrthoschemeComplex

variable {n : ℕ}

/-- In a simplex at `1` the distance is the Euclidean one of the coordinates. -/
theorem edist_eq_coordDist_of_one_mem {t : Finset (BraidGroup n)}
    (ht : t ∈ (dualComplex n).faces) (h1 : (1 : BraidGroup n) ∈ t) {p q : OrthoschemeComplex n}
    (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    edist p q = ENNReal.ofReal (coordDist p q) := by
  refine le_antisymm (Geometry.OrthoschemeComplex.edist_le_coordDist ht hp hq) ?_
  rw [← (DualChart.norm_starVec_sub ht hp hq).2 h1]
  exact Geometry.OrthoschemeComplex.le_edist_of_forall_segment
    (fun p q => ‖DualChart.starVec n p - DualChart.starVec n q‖)
    (fun p r q => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    (fun p q s hs hps hqs => (DualChart.norm_starVec_sub hs hps hqs).1) p q

/-- **The edge from `g` to `g * s` has length the square root of the length of `s`.** -/
theorem edist_vertex_mul_simple (g : BraidGroup n) {s : BraidGroup n}
    (hs : s ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    @edist (OrthoschemeComplex n) _ (vertex (dualComplex n) dualRank g)
        (vertex (dualComplex n) dualRank (g * s)) =
      ENNReal.ofReal √(dualRank s : ℝ) := by
  classical
  let o : BraidGroup n → OrthoschemeComplex n := vertex (dualComplex n) dualRank
  have hv : ∀ h, g • o h = o (g * h) := fun h =>
    Geometry.OrthoschemeComplex.Point.ext (Finsupp.embDomain_single _ _ _)
  have h1s : dualPrefixLE 1 s := (DualSimples.mem_simples_iff.1 hs).1
  have ht : ({1, s} : Finset (BraidGroup n)) ∈ (dualComplex n).faces := by
    refine ⟨fun x hx y hy => ?_, 1, by simp, s, by simp, fun x hx => ?_, by simpa using hs⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [.inl (dualPrefixLE_refl _), .inl h1s, .inr h1s, .inl (dualPrefixLE_refl _)]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [⟨dualPrefixLE_refl _, h1s⟩, ⟨h1s, dualPrefixLE_refl _⟩]
  have h0 : dualRank (1 : BraidGroup n) = 0 := by simp [dualRank]
  have hle := dualRank_le_of_dualPrefixLE h1s
  calc edist (o g) (o (g * s))
      = edist (g • o 1) (g • o s) := by rw [hv, hv, mul_one]
    _ = edist (o 1) (o s) := isometry_smul g _ _
    _ = ENNReal.ofReal √(dualRank s : ℝ) := by
        rw [edist_eq_coordDist_of_one_mem ht (by simp)
          (by simp [o, Geometry.OrthoschemeComplex.support_weight_vertex])
          (by simp [o, Geometry.OrthoschemeComplex.support_weight_vertex])]
        refine congrArg _ ((Geometry.OrthoschemeComplex.coordDist_vertex hle).trans ?_)
        simp [h0]

end Braid.OrthoschemeComplex
