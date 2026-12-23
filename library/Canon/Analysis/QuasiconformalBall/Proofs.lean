/-
Quasiconformal homeomorphisms of a ball and their boundary maps: proofs.
-/
import Canon.Analysis.QuasiconformalBall.Statements
import Canon.Lemmas.Analysis.Quasiconformal.Dilatation

/-!
# Proofs of the boundary theorems for quasiconformal homeomorphisms of balls

The linear dilatation is the upper limit of the ratio of the outer to the inner radius of the
image of a sphere, to which the lemmas on eccentricity apply.
-/

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace Quasiconformal

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The linear dilatation in terms of the suprema and infima over spheres of the distance. -/
theorem linearDilatation_eq_limsup_sphere (f : X → Y) (p : X) :
    linearDilatation f p = limsup (fun s => (⨆ y ∈ sphere p s, edist (f y) (f p)) /
      ⨅ y ∈ sphere p s, edist (f y) (f p)) (𝓝[>] (0 : ℝ)) := by
  refine limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have h : ∀ q : X, edist p q = ENNReal.ofReal s ↔ q ∈ sphere p s := fun q => by
    rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg hs.le, dist_comm, mem_sphere]
  simp only [h, edist_comm (f p)]

/-- A quasiconformal self-homeomorphism of a ball extends to the closed ball.

Route: in dimension at least two the uniform continuity of the map and of its inverse, by
`IsEmbeddingOn.exists_extension_closedBall`, from the separation bound
`exists_separation_bound`, whose source is the energy estimate `exists_capacity_bound` for pairs
of continua; almost-everywhere differentiability and the line property are proved for the metric
definition, by `IsEmbeddingOn.ae_differentiableAt` and the line lemma, in place of a citation of
Gehring; in dimension at most one the monotone extension `exists_extension_Icc`. -/
theorem exists_homeomorph_closedBall_extension_proved (n : ℕ) (c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (hr : 0 < r) (φ : ball c r ≃ₜ ball c r) (hφ : IsQuasiconformal φ) :
    ∃ Φ : closedBall c r ≃ₜ closedBall c r, ∀ x : ball c r,
      (Φ ⟨x, ball_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin n)) = φ x := by
  obtain ⟨-, C, hC⟩ := hφ
  refine exists_homeomorph_closedBall hr φ ⟨max C 0 + 1, fun x => ?_⟩
  have h0 : 0 < max C 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  refine sphereDistortionAt_of_limsup_lt h0.le ?_
  rw [← linearDilatation_eq_limsup_sphere]
  exact (hC x).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff h0).2 ((le_max_left C 0).trans_lt (lt_add_one _)))

/-- The boundary map of a quasiconformal homeomorphism of a ball is quasiconformal.

Route: the separation bound `exists_separation_bound` applied inside the ball to continua next
to a boundary point, `exists_boundary_distortion`, in place of an extension by reflection in the
sphere; it gives a bound at every point of the sphere, so no statement about null sets of the
sphere is needed. -/
theorem exists_forall_boundary_isQuasiconformalWith_proved (n : ℕ) (hn : 2 ≤ n) (K : ℝ) :
    ∃ K' : ℝ, ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∀ (φ : ball c r ≃ₜ ball c r) (Φ : closedBall c r ≃ₜ closedBall c r)
        (ψ : sphere c r ≃ₜ sphere c r),
        (∀ x : ball c r,
          (Φ ⟨x, ball_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin n)) = φ x) →
        (∀ x : sphere c r,
          (Φ ⟨x, sphere_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin n)) = ψ x) →
        IsQuasiconformalWith φ K
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val) →
        IsQuasiconformal ψ ∧
          IsQuasiconformalWith ψ K' (Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)) := by
  obtain ⟨K', hK', h⟩ := exists_limsup_bound_sphere (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (hn.trans_eq finrank_euclideanSpace_fin.symm) K
  refine ⟨K', fun c r _ φ Φ ψ hΦφ hΦψ ⟨⟨_, C, hC⟩, hK⟩ => ?_⟩
  have hψ : ∀ p, linearDilatation ψ p ≤ ENNReal.ofReal K' := fun p => by
    rw [linearDilatation_eq_limsup_sphere]
    refine h c r φ Φ ψ hΦφ hΦψ ⟨C, fun x => ?_⟩ (hK.mono fun x hx => ?_) p
    · rw [← linearDilatation_eq_limsup_sphere]; exact hC x
    · rw [← linearDilatation_eq_limsup_sphere, ← ENNReal.ofReal_toReal hx.1]
      exact ENNReal.ofReal_le_ofReal hx.2
  exact ⟨⟨ψ.isHomeomorph, K', hψ⟩, ⟨ψ.isHomeomorph, K', hψ⟩, Eventually.of_forall fun p =>
    ⟨((hψ p).trans_lt ENNReal.ofReal_lt_top).ne, ENNReal.toReal_le_of_le_ofReal hK' (hψ p)⟩⟩

end Quasiconformal
