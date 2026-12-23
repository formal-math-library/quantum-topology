/-
The straightening homeomorphism of the ball for moved dots.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Projection

/-!
# The straightening of pushed caps

Moving the dots by the cone over a plane diffeomorphism, sliding, and moving them back by the
fibred map gives a homeomorphism of 4-space, fixed outside the open ball, that carries the pushed
copy of a pulled back cap onto a flat disc.

## Main definitions and results

* `Kirby.Straightening.straighten`
* `Kirby.Straightening.image_straighten_pushed`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace Kirby.Straightening

variable {φ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {a : ℝ}

/-- The map over a plane diffeomorphism fixed near the circle keeps the sphere. -/
theorem norm_fibreMap_diffeo (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1) : ‖fibreMap φ p‖ = 1 :=
  norm_fibreMap_eq_one (Φ := φ) (norm_lt_one_of_fixed φ.injective ha hid)
    (fun h => hid _ (ha.trans_le h)) hp

/-- The map over a plane diffeomorphism fixed near the circle keeps the ball. -/
theorem norm_fibreMap_diffeo_lt (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) : ‖fibreMap φ p‖ < 1 :=
  norm_fibreMap_lt_one (Φ := φ) (norm_lt_one_of_fixed φ.injective ha hid (by
    nlinarith [norm_sq_eq p, norm_nonneg (secondCoord p), norm_nonneg p])) hp

/-- The map over a plane diffeomorphism fixed near the circle keeps the closed ball. -/
theorem norm_fibreMap_diffeo_le (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1) : ‖fibreMap φ p‖ ≤ 1 :=
  hp.lt_or_eq.elim (fun h => (norm_fibreMap_diffeo_lt ha hid h).le)
    fun h => (norm_fibreMap_diffeo ha hid h).le

/-- The map over a plane diffeomorphism fixed near the circle is continuous. -/
theorem continuous_fibreMap_diffeo (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w) :
    Continuous (fibreMap φ) :=
  (contDiff_fibreMap ha φ.contMDiff.contDiff
    (fun _ => norm_lt_one_of_fixed φ.injective ha hid) hid).continuous

/-- The map over the inverse has the map over `φ` as inverse. -/
theorem fibreMap_apply_symm (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w)
    (p : EuclideanSpace ℝ (Fin 4)) : fibreMap φ (fibreMap φ.symm p) = p :=
  fibreMap_fibreMap (φ.apply_symm_apply _)
    (norm_lt_one_of_fixed φ.symm.injective ha (symm_fixed hid))
    fun h => symm_fixed hid _ (ha.trans_le h)

/-- The slide keeps the closed ball. -/
theorem norm_slide_le_one {k : ℝ → ℝ} (hk : ∀ r, 0 < k r) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : ‖p‖ ≤ 1) : ‖slide k p‖ ≤ 1 :=
  hp.lt_or_eq.elim (fun h => (norm_slide_lt_one hk h).le)
    fun h => by rw [slide_of_one_le k h.ge]; exact hp

/-- The straightening of the ball, extended by the identity: move the dots by the cone over `φ`,
slide, and move them back by the fibred map. -/
def straighten (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w) :
    EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun p := if ‖p‖ ≤ 1 then fibreMap φ.symm (slide pushFactor (cone (fibreMap φ) p)) else p
  invFun p :=
    if ‖p‖ ≤ 1 then cone (fibreMap φ.symm) (slide (fun r => (pushFactor r)⁻¹) (fibreMap φ p))
    else p
  left_inv p := by
    by_cases hp : ‖p‖ ≤ 1
    · have h1 : ‖cone (fibreMap φ) p‖ ≤ 1 :=
        (norm_cone (fun _ => norm_fibreMap_diffeo ha hid) p).le.trans hp
      simp only [if_pos hp, if_pos (norm_fibreMap_diffeo_le (φ := φ.symm) ha (symm_fixed hid)
        (norm_slide_le_one pushFactor_pos h1))]
      rw [fibreMap_apply_symm ha hid, slide_slide pushFactor_pos,
        cone_cone (fun _ => norm_fibreMap_diffeo ha hid) (fibreMap_symm_apply ha hid)]
    · simp only [if_neg hp]
  right_inv p := by
    by_cases hp : ‖p‖ ≤ 1
    · have h1 : ‖slide (fun r => (pushFactor r)⁻¹) (fibreMap φ p)‖ ≤ 1 :=
        norm_slide_le_one (fun r => inv_pos.2 (pushFactor_pos r))
          (norm_fibreMap_diffeo_le ha hid hp)
      have h2 := (norm_cone (fun _ => norm_fibreMap_diffeo (φ := φ.symm) ha (symm_fixed hid))
        (slide (fun r => (pushFactor r)⁻¹) (fibreMap φ p))).le.trans h1
      simp only [if_pos hp, if_pos h2]
      rw [cone_cone (fun _ => norm_fibreMap_diffeo (φ := φ.symm) ha (symm_fixed hid))
        (fibreMap_apply_symm ha hid)]
      have h := slide_slide (k := fun r => (pushFactor r)⁻¹)
        (fun r => inv_pos.2 (pushFactor_pos r)) (fibreMap φ p)
      simp only [inv_inv] at h
      rw [h, fibreMap_symm_apply ha hid]
    · simp only [if_neg hp]
  continuous_toFun := by
    refine Continuous.if_le ((continuous_fibreMap_diffeo (φ := φ.symm) ha (symm_fixed hid)).comp
      ((continuous_slide continuous_pushFactor pushFactor_pos).comp
        (continuous_cone (continuous_fibreMap_diffeo ha hid)
          fun _ => norm_fibreMap_diffeo ha hid)))
      continuous_id continuous_norm continuous_const fun p hp => ?_
    simp only [cone_of_norm hp,
      slide_of_one_le pushFactor (norm_fibreMap_diffeo ha hid hp).ge, fibreMap_symm_apply ha hid]
  continuous_invFun := by
    refine Continuous.if_le ((continuous_cone
      (continuous_fibreMap_diffeo (φ := φ.symm) ha (symm_fixed hid))
        fun _ => norm_fibreMap_diffeo (φ := φ.symm) ha (symm_fixed hid)).comp
      ((continuous_slide (continuous_pushFactor.inv₀ fun r => (pushFactor_pos r).ne')
        fun r => inv_pos.2 (pushFactor_pos r)).comp (continuous_fibreMap_diffeo ha hid)))
      continuous_id continuous_norm continuous_const fun p hp => ?_
    have h1 := norm_fibreMap_diffeo (φ := φ) ha hid hp
    simp only [slide_of_one_le _ h1.ge, cone_of_norm h1,
      fibreMap_symm_apply ha hid]

/-- The straightening fixes everything outside the open ball. -/
theorem straighten_of_one_le (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : 1 ≤ ‖p‖) : straighten ha hid p = p := by
  rcases hp.lt_or_eq with h | h
  · exact if_neg h.not_ge
  · exact (if_pos h.ge).trans (by
      rw [cone_of_norm h.symm, slide_of_one_le _ (norm_fibreMap_diffeo ha hid h.symm).ge,
        fibreMap_symm_apply ha hid])

/-- The straightening maps the open ball onto itself. -/
theorem image_straighten_ball (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w) :
    straighten ha hid '' ball 0 1 = ball 0 1 := by
  have h : straighten ha hid '' (ball 0 1)ᶜ = (ball 0 1)ᶜ :=
    (image_congr fun p hp => straighten_of_one_le ha hid (by simpa using hp)).trans (image_id _)
  rw [image_compl_eq (straighten ha hid).bijective] at h
  exact compl_injective h

/-- The straightening carries the pushed copy of a pulled back cap onto a flat disc. -/
theorem image_straighten_pushed (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w) {e c : ℂ}
    (he : ‖e‖ = 1) (hc : φ c = (1 / 2 : ℝ) • e) :
    straighten ha hid '' ({x | (∃ q, ‖q‖ = 1 ∧ secondCoord q = c ∧
        ∃ s ∈ Icc (1 / 2 : ℝ) 1, x = s • q) ∨
      ∃ u ∈ closedBall (0 : ℂ) 1, x = (1 / 2 : ℝ) • fibreMap φ.symm (cap e u)} ∩ ball 0 1) =
      {p | ‖p‖ < 1 ∧ secondCoord p = c} := by
  have hid' := symm_fixed hid
  have hf : ∀ x, ‖x‖ = 1 → ‖fibreMap φ x‖ = 1 := fun _ => norm_fibreMap_diffeo ha hid
  have hf' : ∀ x, ‖x‖ = 1 → ‖fibreMap φ.symm x‖ = 1 := fun _ =>
    norm_fibreMap_diffeo (φ := φ.symm) ha hid'
  set P := {x | (∃ q, ‖q‖ = 1 ∧ secondCoord q = c ∧ ∃ s ∈ Icc (1 / 2 : ℝ) 1, x = s • q) ∨
      ∃ u ∈ closedBall (0 : ℂ) 1, x = (1 / 2 : ℝ) • fibreMap φ.symm (cap e u)} with hP
  have hcone : cone (fibreMap φ) '' (P ∩ ball 0 1) = pushedCap e ∩ ball 0 1 := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp, hb⟩, rfl⟩
      refine ⟨?_, mem_ball_zero_iff.2 (by rw [norm_cone hf]; exact mem_ball_zero_iff.1 hb)⟩
      rcases hp with ⟨q, hq, hqw, s, hs, rfl⟩ | ⟨u, hu, rfl⟩
      · exact Or.inl ⟨fibreMap φ q, hf q hq, by rw [secondCoord_fibreMap, hqw, hc], s, hs,
          cone_smul hq (le_trans (by norm_num) hs.1)⟩
      · exact Or.inr ⟨u, hu, by
          rw [cone_smul (hf' _ (norm_cap he u)) (by norm_num), fibreMap_apply_symm ha hid]⟩
    · rintro ⟨hx, hb⟩
      refine ⟨cone (fibreMap φ.symm) x, ⟨?_, mem_ball_zero_iff.2 ?_⟩,
        cone_cone hf' (fibreMap_apply_symm ha hid) x⟩
      · rcases hx with ⟨q, hq, hqw, s, hs, rfl⟩ | ⟨u, hu, rfl⟩
        · exact Or.inl ⟨fibreMap φ.symm q, hf' q hq,
            by rw [secondCoord_fibreMap, hqw, ← hc, φ.symm_apply_apply], s, hs,
            cone_smul hq (le_trans (by norm_num) hs.1)⟩
        · exact Or.inr ⟨u, hu, cone_smul (norm_cap he u) (by norm_num)⟩
      · rw [norm_cone hf']
        exact mem_ball_zero_iff.1 hb
  have hS : straighten ha hid '' (P ∩ ball 0 1) =
      fibreMap φ.symm '' (slide pushFactor '' (cone (fibreMap φ) '' (P ∩ ball 0 1))) := by
    rw [image_image, image_image]
    exact image_congr fun p hp => if_pos (mem_ball_zero_iff.1 hp.2).le
  rw [hS, hcone, image_slide_pushedCap he]
  ext p
  constructor
  · rintro ⟨x, ⟨hx, hw⟩, rfl⟩
    exact ⟨norm_fibreMap_diffeo_lt (φ := φ.symm) ha hid' hx,
      by rw [secondCoord_fibreMap, hw, ← hc, φ.symm_apply_apply]⟩
  · rintro ⟨hp, hw⟩
    exact ⟨fibreMap φ p, ⟨norm_fibreMap_diffeo_lt ha hid hp,
      by rw [secondCoord_fibreMap, hw, hc]⟩, fibreMap_symm_apply ha hid p⟩

end Kirby.Straightening

end
