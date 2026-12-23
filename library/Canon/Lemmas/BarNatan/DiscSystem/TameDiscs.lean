/-
Families of disjoint tame discs with the same rims.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.Caps
import Canon.Lemmas.FurtherTheory.TameDisc.Sides

/-!
# Disjoint tame discs in a ball

## Main results

* `FurtherTheory.TameDisc.IsTame.isGoodCut`: a tame disc cuts the ball into two balls onto which the
  ball can be squeezed.
* `FurtherTheory.TameDisc.exists_homeomorph_image_eq_of_rim_eq`: two finite families of disjoint
  tame discs with the same rims are carried onto each other by a homeomorphism of the ball that
  fixes the sphere.
-/

open Set Metric Topology BallCut

namespace FurtherTheory.TameDisc

/-- A tame disc is a good cut of the ball. -/
theorem IsTame.isGoodCut {D : Set Ball} (hD : IsTame D) :
    IsGoodCut (EuclideanSpace ℝ (Fin 3)) ℂ {x : Ball | ‖x.1‖ = 1} D := by
  obtain ⟨h, rfl⟩ := hD
  let g : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.toAffineMap
  have key := isGoodCut_hyperplane (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ) (f := g)
    rfl (by simp [Complex.finrank_real_complex])
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (isCompact_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    ⟨EuclideanSpace.single 2 (-1), by simp, by simp [g]⟩
    ⟨EuclideanSpace.single 2 1, by simp, by simp [g]⟩
  have hflat : IsGoodCut (EuclideanSpace ℝ (Fin 3)) ℂ {x : Ball | ‖x.1‖ = 1} {x | x.1 2 = 0} := by
    convert key using 1
    · ext x
      simp [frontier_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
    · rfl
  refine hflat.image h ?_
  ext x
  obtain ⟨x, rfl⟩ := h.surjective x
  rw [h.injective.mem_set_image]
  exact (norm_apply_eq_one_iff h).symm

/-- **Disjoint tame discs with the same rims.**  Two finite families of disjoint tame discs with the
same rims are carried onto each other by a homeomorphism of the ball that fixes the sphere. -/
theorem exists_homeomorph_image_eq_of_rim_eq {ι : Type*} [Finite ι] {D D' : ι → Set Ball}
    (hD : ∀ i, IsTame (D i)) (hD' : ∀ i, IsTame (D' i))
    (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hd' : Pairwise fun i j => Disjoint (D' i) (D' j)) (h : ∀ i, rim (D i) = rim (D' i)) :
    ∃ u : Ball ≃ₜ Ball, (∀ x : Ball, ‖x.1‖ = 1 → u x = x) ∧ ∀ i, u '' D i = D' i := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hS : ∀ i, D i ∩ {x | ‖x.1‖ = 1} = D' i ∩ {x | ‖x.1‖ = 1} := fun i => by
    rw [← range_ofSphere, ← image_preimage_eq_inter_range, ← image_preimage_eq_inter_range]
    exact congrArg _ (h i)
  obtain ⟨u, hu, hui⟩ := BallCut.exists_homeomorph_image_eq isBallPair_ball
    (D := fun i => D (e.symm i)) (D' := fun i => D' (e.symm i))
    (fun i j hij => hd (e.symm.injective.ne hij)) (fun i j hij => hd' (e.symm.injective.ne hij))
    (fun i => (hD _).isGoodCut.imp fun A hA => hA.imp fun B hB => hB.1)
    (fun i => (hD' _).isGoodCut.imp fun A hA => hA.imp fun B hB => hB.1)
    (fun i j _ => Or.inl ⟨(hD _).isGoodCut, (hD' _).isGoodCut⟩) (g := id) continuousOn_id
    (bijOn_id _) fun i => by rw [image_id, hS]
  exact ⟨u, fun x hx => hu hx, fun i => by simpa using hui (e i)⟩

end FurtherTheory.TameDisc
