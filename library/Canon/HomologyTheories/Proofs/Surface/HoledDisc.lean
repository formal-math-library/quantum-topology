/-
An open disc with round holes and punctures as a punctured plane.
-/
import Canon.Lemmas.Surface.GenusReduction

/-!
# Discs with round holes

The open unit disc of the plane without finitely many disjoint closed round discs, some of which
may be single points, is the plane without finitely many points: each hole collapses to its
centre, and the open disc is the plane.

## Main results

* `HomologyTheories.exists_isOpenEmbedding_image_closedBall`: a chart of the space inside a ball
  with a prescribed image of the closed unit ball.
* `HomologyTheories.exists_finite_homeomorph_holedDisc`: a disc with round holes and punctures is
  the complement of a finite set in the plane.
-/

open Set Metric Topology

namespace HomologyTheories

/-- For `0 < r < R` there is an open embedding of a normed space into its ball `ball c R` that
takes the closed unit ball onto `closedBall c r`. -/
theorem exists_isOpenEmbedding_image_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ f : E → E, IsOpenEmbedding f ∧ (∀ v, f v ∈ ball c R) ∧
      f '' closedBall 0 1 = closedBall c r := by
  have hR : 0 < R := hr.trans hrR
  set a : ℝ := R / r - 1 with ha_def
  have ha : 0 < a := sub_pos.2 ((one_lt_div hr).2 hrR)
  have hra : r * (a + 1) = R := by
    rw [ha_def, sub_add_cancel, mul_div_cancel₀ _ hr.ne']
  let f : E → E := fun v => c + (R / (a + ‖v‖)) • v
  let g : E → E := fun y => (a / (R - ‖y - c‖)) • (y - c)
  have hdist : ∀ v, ‖f v - c‖ = R * ‖v‖ / (a + ‖v‖) := fun v => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
  have hmem : ∀ v, f v ∈ ball c R := fun v => by
    rw [mem_ball_iff_norm, hdist, div_lt_iff₀ (by positivity)]
    nlinarith
  have hgf : ∀ v, g (f v) = v := fun v => by
    have h : 0 < a + ‖v‖ := by positivity
    have h' : R - ‖f v - c‖ = R * a / (a + ‖v‖) := by
      rw [hdist]
      field_simp
      ring
    change (a / (R - ‖f v - c‖)) • (f v - c) = v
    rw [h', add_sub_cancel_left, smul_smul]
    convert one_smul ℝ v
    field_simp
  have hfg : ∀ y ∈ ball c R, f (g y) = y := fun y hy => by
    have h : 0 < R - ‖y - c‖ := sub_pos.2 (mem_ball_iff_norm.1 hy)
    have h' : a + ‖g y‖ = a * R / (R - ‖y - c‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
      ring
    change c + (R / (a + ‖g y‖)) • g y = y
    rw [h', smul_smul]
    convert add_sub_cancel c y
    convert one_smul ℝ (y - c)
    field_simp
  let e : OpenPartialHomeomorph E E :=
    { toFun := f
      invFun := g
      source := univ
      target := ball c R
      map_source' := fun v _ => hmem v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => hgf v
      right_inv' := hfg
      open_source := isOpen_univ
      open_target := isOpen_ball
      continuousOn_toFun := (continuous_const.add ((continuous_const.div
        (continuous_const.add continuous_norm)
          fun v => (add_pos_of_pos_of_nonneg ha (norm_nonneg v)).ne').smul
          continuous_id)).continuousOn
      continuousOn_invFun := (continuousOn_const.div
        (continuous_const.sub (continuous_id.sub continuous_const).norm).continuousOn
        fun y hy => (sub_pos.2 (mem_ball_iff_norm.1 hy)).ne').smul
          (continuous_id.sub continuous_const).continuousOn }
  have hle : ∀ v, ‖f v - c‖ ≤ r ↔ ‖v‖ ≤ 1 := fun v => by
    rw [hdist, div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  refine ⟨f, e.isOpenEmbedding rfl, hmem, Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_closedBall_iff_norm.2 ((hle v).2 (mem_closedBall_zero_iff.1 hv))
  · have hy' : f (g y) = y := hfg y (closedBall_subset_ball hrR hy)
    refine ⟨g y, mem_closedBall_zero_iff.2 ((hle _).1 ?_), hy'⟩
    rw [hy']
    exact mem_closedBall_iff_norm.1 hy

/-- An open unit disc with finitely many disjoint round holes, a hole of radius `0` being a
puncture, is homeomorphic to the complement of a finite set in the plane. -/
theorem exists_finite_homeomorph_holedDisc {ι : Type*} [Finite ι] (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, ‖c i‖ + r i < 1)
    (hd : Pairwise fun i j => r i + r j < ‖c i - c j‖) :
    ∃ P : Set ℂ, P.Finite ∧
      Nonempty ({z : ℂ | ‖z‖ < 1 ∧ ∀ i, r i < ‖z - c i‖} ≃ₜ ↥Pᶜ) := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  choose f hf hfR hf1 using fun i : {i // 0 < r i} =>
    exists_isOpenEmbedding_image_closedBall (c i) i.2
      (lt_sub_iff_add_lt'.2 (hc i) : r i < 1 - ‖c i‖)
  have hmem : ∀ i v, f i v ∈ ball (0 : ℂ) 1 := fun i v =>
    ball_subset_ball' (by simp) (hfR i v)
  let D : {i // 0 < r i} → EuclideanSpace ℝ (Fin 2) → ball (0 : ℂ) 1 := fun i v =>
    ⟨f i (L v), hmem i _⟩
  have hD : ∀ i, IsOpenEmbedding (D i) := fun i =>
    .of_comp (g := Subtype.val) _ isOpen_ball.isOpenEmbedding_subtypeVal
      ((hf i).comp L.toHomeomorph.isOpenEmbedding)
  have hD1 : ∀ i (x : ball (0 : ℂ) 1), x ∈ D i '' closedBall 0 1 ↔ ‖x.1 - c i‖ ≤ r i := by
    intro i x
    have : Subtype.val '' (D i '' closedBall 0 1) = closedBall (c i) (r i) := by
      rw [image_image, ← image_image (f i) L, L.image_closedBall, map_zero, hf1]
    rw [← mem_closedBall_iff_norm, ← this, Subtype.val_injective.mem_set_image]
  have hsep : ∀ {i j : ι} {x : ℂ}, i ≠ j → ‖x - c i‖ ≤ r i → ‖x - c j‖ ≤ r j → False :=
    fun {i j x} hij hi hj => by
      linarith [hd hij, norm_sub_le_norm_sub_add_norm_sub (c i) x (c j), norm_sub_rev (c i) x]
  let P : Set (ball (0 : ℂ) 1) := {x | ∃ i, r i = 0 ∧ x.1 = c i}
  have hP : P.Finite := ((finite_range c).preimage Subtype.val_injective.injOn).subset
    fun x ⟨i, _, hi⟩ => ⟨i, hi.symm⟩
  obtain ⟨φ⟩ := Surface.nonempty_homeomorph_compl_closedDiscs D P hD
    (fun i j hij => Set.disjoint_left.2 fun x hi hj =>
      hsep (Subtype.coe_ne_coe.2 hij) ((hD1 i x).1 hi) ((hD1 j x).1 hj))
    hP fun i => Set.disjoint_left.2 fun x hi ⟨j, hj, hx⟩ =>
      hsep (i := i.1) (j := j) (fun h => i.2.ne' (h.symm ▸ hj)) ((hD1 i x).1 hi)
        (by simp [hx, hj])
  have hset : ∀ x : ball (0 : ℂ) 1,
      x ∈ ((⋃ i, D i '' closedBall 0 1) ∪ P)ᶜ ↔ ∀ i, r i < ‖x.1 - c i‖ := by
    intro x
    simp only [mem_compl_iff, mem_union, mem_iUnion, hD1, not_or, not_exists, not_le]
    constructor
    · rintro ⟨h1, h2⟩ i
      rcases (hr i).lt_or_eq with hi | hi
      · exact h1 ⟨i, hi⟩
      · rw [← hi, norm_pos_iff, sub_ne_zero]
        exact fun h => h2 ⟨i, hi.symm, h⟩
    · exact fun h => ⟨fun i => h i, fun ⟨i, hi, hx⟩ => by simpa [hx, hi] using h i⟩
  let ψ : {z : ℂ | ‖z‖ < 1 ∧ ∀ i, r i < ‖z - c i‖} ≃ₜ
      {x : ball (0 : ℂ) 1 // ∀ i, r i < ‖x.1 - c i‖} :=
    { toFun := fun z => ⟨⟨z.1, mem_ball_zero_iff.2 z.2.1⟩, z.2.2⟩
      invFun := fun x => ⟨x.1.1, mem_ball_zero_iff.1 x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let η : ball (0 : ℂ) 1 ≃ₜ ℂ := (Homeomorph.unitBall (E := ℂ)).symm
  exact ⟨_, (hP.union (finite_range _)).image η,
    ⟨(((ψ.trans ((Homeomorph.refl _).subtype fun x => (hset x).symm)).trans φ).trans
      (η.image _)).trans (Homeomorph.setCongr (image_compl_eq η.bijective))⟩⟩

end HomologyTheories
