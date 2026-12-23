/-
Framed links of disks and orientation preserving diffeomorphisms of the ball.
-/
import Canon.Lemmas.ComplementaryLemmas.StringLink.BallDiffeomorphism
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Links of disks that differ by a diffeomorphism of the ball

* `ComplementaryLemmas.StringLink.exists_rotation`: in dimension at least `2` every unit vector is rotated
  to every other one.
* `ComplementaryLemmas.StringLink.exists_notMem_image`: a link of finitely many disks of positive
  codimension does not contain the whole unit sphere.
* `ComplementaryLemmas.StringLink.joined_of_diffeomorph`: framed links of disks of positive codimension
  that differ by an orientation preserving diffeomorphism of the ball are joined by a path of framed
  links of disks.
-/

open Metric Set ContDiff Topology Function Module Manifold

noncomputable section

namespace ComplementaryLemmas.StringLink

variable {d : ℕ}

/-- The determinant of the reflection in the hyperplane orthogonal to a nonzero vector. -/
theorem det_reflection_singleton {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    LinearMap.det ((ℝ ∙ w)ᗮ.reflection.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = -1 := by
  have h := (ℝ ∙ w)ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hw, pow_one] at h
  exact h

/-- In dimension at least `2` every unit vector is rotated to every other one. -/
theorem exists_rotation (hd : 1 < d) {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) : ∃ O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      0 < LinearMap.det (O.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) ∧ O u = v := by
  rcases eq_or_ne u v with rfl | huv
  · exact ⟨LinearIsometryEquiv.refl ℝ _, one_pos.trans_eq LinearMap.det_id.symm, rfl⟩
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (ℝ ∙ v)ᗮ, w ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
    have h1 := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [h, finrank_bot, finrank_span_singleton (norm_ne_zero_iff.1 (hv ▸ one_ne_zero)),
      finrank_euclideanSpace_fin] at h1
    exact hd.ne h1
  refine ⟨(ℝ ∙ (u - v))ᗮ.reflection.trans (ℝ ∙ w)ᗮ.reflection, ?_, ?_⟩
  · have h1 := LinearMap.det_comp
      ((ℝ ∙ w)ᗮ.reflection.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
      ((ℝ ∙ (u - v))ᗮ.reflection.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
    rw [det_reflection_singleton hw0, det_reflection_singleton (sub_ne_zero.2 huv)] at h1
    refine lt_of_lt_of_eq ?_ h1.symm
    norm_num
  · change (ℝ ∙ w)ᗮ.reflection ((ℝ ∙ (u - v))ᗮ.reflection u) = v
    rw [Submodule.reflection_sub (hu.trans hv.symm)]
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
    rwa [real_inner_comm]

variable {ι : Type*} {p : ι → ℕ}

/-- A point of a disk that a link maps to the sphere lies on the boundary of the disk. -/
theorem norm_eq_one_of_norm (L : FramedDiskLink p d) {i : ι}
    {x : closedBall (0 : EuclideanSpace ℝ (Fin (p i))) 1} (h : ‖(L.comp i).toFun x‖ = 1) :
    ‖(x : EuclideanSpace ℝ (Fin (p i)))‖ = 1 :=
  (L.isNeat i x).2.1.1 h

/-- A link of finitely many disks of positive codimension does not contain the whole unit sphere. -/
theorem exists_notMem_image [Finite ι] (hp : ∀ i, p i < d) (hd : 0 < d) (L : FramedDiskLink p d) :
    ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧ e ∉ image L := by
  -- the cone over the boundary of a component
  set c : ∀ i, EuclideanSpace ℝ (Fin (p i)) → EuclideanSpace ℝ (Fin d) := fun i x =>
    ‖x‖ • Function.extend Subtype.val (L.comp i).toFun 0 (‖x‖⁻¹ • x)
  have hc (i : ι) : ContDiffOn ℝ 1 (c i) {0}ᶜ := by
    have h1 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin (p i)) => ‖x‖) {0}ᶜ := fun x hx =>
      (contDiffAt_norm ℝ hx).contDiffWithinAt
    refine h1.smul ((((L.comp i).contDiffOn_toFun).of_le (by simp)).comp
      ((h1.inv fun x hx => norm_ne_zero_iff.2 hx).smul contDiffOn_id) fun x hx => ?_)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hdim : dimH (⋃ i, c i '' {0}ᶜ) < finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [dimH_iUnion, finrank_euclideanSpace_fin]
    refine lt_of_le_of_lt (b := ((d - 1 : ℕ) : ENNReal)) (iSup_le fun i => ?_)
      (by exact_mod_cast Nat.sub_one_lt_of_lt hd)
    refine (dimH_image_le_of_locally_lipschitzOn fun x hx => ?_).trans
      ((dimH_mono (subset_univ _)).trans ?_)
    · obtain ⟨K, t, ht, h⟩ :=
        ((hc i).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
    · rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.le_sub_one_of_lt (hp i)
  obtain ⟨y, hy, hy0⟩ : ∃ y, y ∉ ⋃ i, c i '' {0}ᶜ ∧ y ≠ 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
    obtain ⟨y, hy, hy'⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open
      isOpen_compl_singleton (exists_ne (0 : EuclideanSpace ℝ (Fin d)))
    exact ⟨y, hy, hy'⟩
  have hy1 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
  have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy1]
  refine ⟨‖y‖⁻¹ • y, hn, fun h => hy ?_⟩
  obtain ⟨i, x, hx⟩ := mem_iUnion.1 h
  have hx1 := norm_eq_one_of_norm L (hx ▸ hn)
  have hx2 : ‖‖y‖ • (x : EuclideanSpace ℝ (Fin (p i)))‖ = ‖y‖ := by
    rw [norm_smul, norm_norm, hx1, mul_one]
  refine mem_iUnion.2 ⟨i, ‖y‖ • (x : EuclideanSpace ℝ (Fin (p i))), ?_, ?_⟩
  · exact norm_ne_zero_iff.1 (hx2.trans_ne hy1)
  · change ‖‖y‖ • (x : EuclideanSpace ℝ (Fin (p i)))‖ • Function.extend Subtype.val
      (L.comp i).toFun 0 (‖‖y‖ • (x : EuclideanSpace ℝ (Fin (p i)))‖⁻¹ • ‖y‖ • _) = y
    rw [hx2, inv_smul_smul₀ hy1, extend_val, hx, smul_inv_smul₀ hy1]

/-- An orientation preserving diffeomorphism of the space that maps the unit ball onto itself keeps
the open ball and the sphere. -/
theorem isBallMap_diffeomorph (Ψ : EuclideanSpace ℝ (Fin d) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin d))
    (hdet : ∀ x, 0 < (fderiv ℝ Ψ x).det) (h : Ψ '' closedBall 0 1 = closedBall 0 1) :
    IsBallMap Ψ := by
  have hi : Injective Ψ := Ψ.injective
  have h1 : Ψ '' ball 0 1 = ball 0 1 := by
    have h2 := Ψ.toHomeomorph.image_interior (closedBall 0 1)
    rw [Ψ.coe_toHomeomorph, h, interior_closedBall _ one_ne_zero] at h2
    exact h2
  have h3 (x : EuclideanSpace ℝ (Fin d)) : ‖Ψ x‖ < 1 ↔ ‖x‖ < 1 := by
    have h5 := hi.mem_set_image (s := ball 0 1) (a := x)
    rwa [h1, mem_ball_zero_iff, mem_ball_zero_iff] at h5
  have h4 (x : EuclideanSpace ℝ (Fin d)) : ‖Ψ x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
    have h5 := hi.mem_set_image (s := closedBall 0 1) (a := x)
    rwa [h, mem_closedBall_zero_iff, mem_closedBall_zero_iff] at h5
  refine ⟨Ψ.contDiff, fun x => ?_, hi, fun x hx => (h3 x).2 hx, fun x hx => ?_⟩
  · exact ((fderiv ℝ Ψ x).toContinuousLinearEquivOfDetNeZero (hdet x).ne').bijective
  · exact le_antisymm ((h4 x).2 hx.le) (not_lt.1 fun h5 => ((h3 x).1 h5).ne hx)

/-- An orientation preserving diffeomorphism of the interval `D¹` fixes the end points. -/
theorem IsBallMap.apply_eq {Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (h : IsBallMap Ψ) (hdet : ∀ x, 0 < (fderiv ℝ Ψ x).det) {e : EuclideanSpace ℝ (Fin 1)}
    (he : ‖e‖ = 1) : Ψ e = e := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hmono : StrictMono fun s : ℝ => inner ℝ e (Ψ (s • e)) := by
    refine strictMono_of_hasDerivAt_pos (f' := fun s => inner ℝ e (fderiv ℝ Ψ (s • e) e))
      (fun s => ?_) fun s => ?_
    · have h1 := (h.contDiff.differentiable (by simp) (s • e)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).smul_const e)
      rw [one_smul] at h1
      exact (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt s h1
    · obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd
        (fderiv ℝ Ψ (s • e)).toLinearMap
      have h1 := hdet (s • e)
      rw [ContinuousLinearMap.det, hc, LinearMap.det_smul, hd, LinearMap.det_id, pow_one,
        mul_one] at h1
      have h2 : fderiv ℝ Ψ (s • e) e = c • e := LinearMap.congr_fun hc e
      simp only [h2, inner_smul_right, real_inner_self_eq_norm_sq, he]
      simpa using h1
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hd he0 (Ψ e)
  have h1 : |a| = 1 := by
    rw [← h.norm_eq e he, ← ha, norm_smul, he, mul_one, Real.norm_eq_abs]
  have h2 := hmono (zero_lt_one' ℝ)
  simp only [zero_smul, one_smul, ← ha, inner_smul_right, real_inner_self_eq_norm_sq, he] at h2
  have h3 := (abs_lt.1 ((abs_real_inner_le_norm e (Ψ 0)).trans_lt (by
    rw [he, one_mul]
    exact h.norm_lt 0 (by simp)))).1
  rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
  · rw [← ha, one_smul]
  · linarith

/-- The derivative of a map that is followed by a linear isometry of the space. -/
theorem fderiv_toCLM (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x => O (Ψ x)) x = (toCLM O).comp (fderiv ℝ Ψ x) :=
  O.toContinuousLinearEquiv.comp_fderiv

/-- **Links of disks and diffeomorphisms of the ball.** Framed links of disks of positive
codimension that differ by an orientation preserving diffeomorphism of the space that maps the unit
ball onto itself are joined by a path of framed links of disks. -/
theorem joined_of_diffeomorph [Finite ι] (hp : ∀ i, p i < d) {L L' : FramedDiskLink p d}
    (Ψ : EuclideanSpace ℝ (Fin d) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin d))
    (hdet : ∀ x, 0 < (fderiv ℝ Ψ x).det) (hΨ : Ψ '' closedBall 0 1 = closedBall 0 1)
    (h : ∀ i x, (L'.comp i).toFun x = Ψ ((L.comp i).toFun x))
    (h' : ∀ i x, (L'.comp i).frame x =
      (fderiv ℝ Ψ ((L.comp i).toFun x)).comp ((L.comp i).frame x)) : Joined L L' := by
  rcases d.eq_zero_or_pos with rfl | hd
  · have h1 : L = L' := link_ext (fun i => absurd (hp i) (Nat.not_lt_zero _))
      fun i => absurd (hp i) (Nat.not_lt_zero _)
    exact h1 ▸ Joined.refl L
  have hb := isBallMap_diffeomorph Ψ hdet hΨ
  obtain ⟨e, he, heL⟩ := exists_notMem_image hp hd L
  rw [← norm_neg] at he
  -- after a rotation the diffeomorphism fixes the opposite point
  obtain ⟨O, hO, hOe⟩ : ∃ O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      0 < LinearMap.det (O.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) ∧
        O (Ψ (-e)) = -e := by
    rcases (Nat.succ_le_of_lt hd).eq_or_lt with rfl | hd1
    · exact ⟨LinearIsometryEquiv.refl ℝ _, one_pos.trans_eq LinearMap.det_id.symm,
        hb.apply_eq hdet he⟩
    · exact exists_rotation hd1 (hb.norm_eq _ he) he
  have hb' : IsBallMap fun x => O (Ψ x) := by
    refine ⟨O.contDiff.comp hb.contDiff, fun x => ?_, O.injective.comp hb.injective,
      fun x hx => (O.norm_map _).trans_lt (hb.norm_lt x hx),
      fun x hx => (O.norm_map _).trans (hb.norm_eq x hx)⟩
    rw [fderiv_toCLM]
    exact O.bijective.comp (hb.bijective x)
  have hdet' : 0 < (fderiv ℝ (fun x => O (Ψ x)) (-e)).det := by
    rw [fderiv_toCLM]
    exact (mul_pos hO (hdet (-e))).trans_eq (LinearMap.det_comp _ _).symm
  have h1 : Joined L (rotate O L') := by
    refine joined_of_fixed he (by rwa [neg_neg]) hb' hOe hdet'
      ⟨fun i x => congrArg O (h i x), fun i x => ?_⟩
    rw [fderiv_toCLM]
    exact congrArg (toCLM O).comp (h' i x)
  exact h1.trans (joined_of_rotation O hO (fun _ _ => rfl) fun _ _ => rfl).symm

end ComplementaryLemmas.StringLink
