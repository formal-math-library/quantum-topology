import Canon.Bridge.Proofs.Knot.Movie.Circle
import Canon.Bridge.Proofs.Knot.Movie.SaddleShape
import Canon.Bridge.Proofs.Knot.Movie.SlabEnds

/-!
# Saddle steps have the shape of a saddle

The surface in the slab of a saddle step has the shape of a saddle, in the coordinates of the plane,
and it is upright near its ends.

## Main results

* `Knot.IsSaddleStep.exists_isSaddleShape`;
* `Knot.LinkCobordism.isUprightNearEnds_toSlab`.
-/

noncomputable section

open scoped Manifold
open Set Diagram

namespace Knot

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

namespace LinkCobordism

variable {n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The surface in the slab is upright near its ends. -/
theorem isUprightNearEnds_toSlab (S : LinkCobordism L₀ L₁) : S.toSlab.IsUprightNearEnds :=
  fun _ hp hend => S.eventually_upright_toSlab hp hend

end LinkCobordism

/-- The coordinates of a vector of the plane, as a linear equivalence. -/
def coordPairEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ :=
  LinearEquiv.ofBijective (coordPairL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ)
    ⟨coordPairL_injective, fun p => ⟨!₂[p.1, p.2], by simp⟩⟩

/-- An affine bijection of the plane, in the coordinates of the plane. -/
def pairConj (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ :=
  AffineEquiv.toContinuousAffineEquiv
    (coordPairEquiv.symm.toAffineEquiv.trans (e.trans coordPairEquiv.toAffineEquiv))

theorem pairConj_symm_coordPairL (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : (pairConj e).symm (coordPairL z) = coordPairL (e.symm z) := by
  apply (pairConj e).injective
  rw [ContinuousAffineEquiv.apply_symm_apply]
  show coordPairEquiv z = coordPairEquiv (e (coordPairEquiv.symm (coordPairEquiv (e.symm z))))
  rw [LinearEquiv.symm_apply_apply, e.apply_symm_apply]

/-- A saddle step has the shape of a saddle in the slab. -/
theorem IsSaddleStep.exists_isSaddleShape (hs : IsSaddleStep F G E s) :
    ∃ (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (h τ σ : ℝ) (γ : ℝ → ℝ → ℝ),
      E.toSlab.IsSaddleShape e h τ σ γ := by
  obtain ⟨e, h, τ, γ, hτ0, hτ1, hout, hin, hlt, hprof, -⟩ := hs
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 3),
      (pairConj e).symm (x 0, x 1) = ((e.symm (vertProj x)) 0, (e.symm (vertProj x))
          1) := fun x => by
    rw [← vertProj_coords, pairConj_symm_coordPairL, coordPairL_apply]
  have hcyl : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ vertCylinder (e '' unitSquare) ↔
      (pairConj e).symm (x 0, x 1) ∈ Canon.profileSquare := fun x => by
    rw [hcoord]
    show vertProj x ∈ e '' unitSquare ↔ _
    rw [← AffineEquiv.coe_toEquiv, e.toEquiv.image_eq_preimage_symm]
    exact and_congr abs_le abs_le
  have hcar : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((x, t) ∈ E.toSlab.carrier ↔ (x, t) ∈ E.carrier) := fun x t ht => and_iff_left ht
  have hinside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 3),
      (pairConj e).symm (x 0, x 1) ∈ Canon.profileSquare → ((x, t) ∈ E.toSlab.carrier ↔
        x 2 = h ∧ ((pairConj e).symm (x 0, x 1)).1 ^ 2 =
          γ ((pairConj e).symm (x 0, x 1)).2 t) := fun t ht x hx => by
    rw [hcar x t ht, hin t ht x ((hcyl x).2 hx), hcoord]
    refine and_congr_right fun _ => ⟨?_, fun hq => ⟨_, e.apply_symm_apply _, hq⟩⟩
    rintro ⟨z, hz, hq⟩
    rwa [← hz, e.symm_apply_apply]
  have houtside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 3),
      (pairConj e).symm (x 0, x 1) ∉ Canon.profileSquare →
        ((x, t) ∈ E.toSlab.carrier ↔ x ∈ F.link.toPeriodOne.image) := fun t ht x hx => by
    rw [hcar x t ht, hout t ht x fun hm => hx ((hcyl x).1 hm), F.link.image_toPeriodOne]
  rcases hprof with hp | hp
  · exact ⟨pairConj e, h, τ, 1, γ, ⟨hτ0, hτ1⟩, .inl rfl, houtside, hinside, hlt,
      fun t ht hneg => (hp t ht).1 (by linarith), fun t ht hpos => (hp t ht).2 (by linarith)⟩
  · exact ⟨pairConj e, h, τ, -1, γ, ⟨hτ0, hτ1⟩, .inr rfl, houtside, hinside, hlt,
      fun t ht hneg => (hp t ht).2 (by linarith), fun t ht hpos => (hp t ht).1 (by linarith)⟩

end Knot

end
