import Canon.HigherFusion.Ribbon.Proofs.BeadModel
import Canon.TangleGeneral.Continuous.Proofs.PushLabel
import Canon.TangleGeneral.Higher.Proofs.ShearLabel

/-!
# Upward vectors

A path of planes in space that ends at the base plane has upward vectors: normal vectors of its
first plane moved along the path to the vertical one.  They all lie on one side, for paths near
one they are given by the projections of one of them, and pushed paths carry them to pushed
vectors.

## Main results

* `HigherFusion.Bead.exists_isUpwardVector`: every label has an upward vector.
* `HigherFusion.Bead.IsUpwardVector.inner_pos`: two upward vectors have positive product.
* `HigherFusion.Bead.IsUpwardVector.eventually_near`: upward vectors of nearby labels.
* `HigherFusion.Bead.IsUpwardVector.push`: pushed upward vectors.
* `HigherFusion.Bead.exists_continuous_upward`: the continuous field of upward unit vectors.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology unitInterval RealInnerProductSpace

noncomputable section

namespace HigherFusion.Bead

/-- The Euclidean space of the times of space. -/
abbrev TimeSpace : Type := EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1))

variable {S : Type} [TopologicalSpace S]

/-- The vertical vector is not zero. -/
theorem verticalVector_ne_zero : verticalVector ≠ 0 := by
  intro h
  have := congrArg (fun x : TimeSpace ↦ x (.inr 2)) h
  simp [verticalVector] at this

/-- The vertical vector is normal to the base plane. -/
theorem basePoint_apply_verticalVector : (basePoint 0 2 1).1 verticalVector = 0 := by
  refine (Submodule.starProjection_apply_eq_zero_iff _).2 ((Submodule.mem_orthogonal _ _).2 ?_)
  intro w hw
  have h : w (Sum.inr (Fin.natAdd 2 (0 : Fin 1))) = 0 := hw 0
  rw [verticalVector, EuclideanSpace.inner_single_right]
  simp only [one_mul]
  exact congrArg (starRingEnd ℝ) h |>.trans (map_zero _)

/-- A projection of a plane kills what is left by it. -/
theorem plane_apply_sub (P : Plane 2 1) (x : TimeSpace) : P.1 (x - P.1 x) = 0 := by
  rw [map_sub, show P.1 (P.1 x) = P.1 x from DFunLike.congr_fun P.2.1.isIdempotentElem.eq x,
    sub_self]

/-- A projection of a plane is symmetric. -/
theorem inner_plane_apply (P : Plane 2 1) (x y : TimeSpace) : ⟪P.1 x, y⟫ = ⟪x, P.1 y⟫ := by
  conv_lhs => rw [← P.2.1.isSelfAdjoint.adjoint_eq]
  exact ContinuousLinearMap.adjoint_inner_left P.1 y x

/-- The vectors normal to a plane form a line. -/
theorem exists_smul_eq_of_plane_apply_eq_zero (P : Plane 2 1) {u v : TimeSpace} (hu : P.1 u = 0)
    (hu0 : u ≠ 0) (hv : P.1 v = 0) : ∃ a : ℝ, a • u = v := by
  have h := P.1.toLinearMap.finrank_range_add_finrank_ker
  have hr : Module.finrank ℝ (LinearMap.range P.1.toLinearMap) = 0 + 2 := P.2.2
  have hd : Module.finrank ℝ TimeSpace = 3 := by simp
  rw [hr, hd] at h
  have hk : Module.finrank ℝ (LinearMap.ker P.1.toLinearMap) = 1 := by omega
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hk
    (x := ⟨u, hu⟩) (fun he ↦ hu0 (congrArg Subtype.val he)) ⟨v, hv⟩
  exact ⟨a, congrArg Subtype.val ha⟩

/-- Every label has an upward vector. -/
theorem exists_isUpwardVector (z : PathSpace (beadPlane S)) :
    ∃ v, IsUpwardVector z.1.2 v := by
  let γ : ℝ → Plane 2 1 := IccExtend zero_le_one z.1.2
  have hγ : Continuous γ := z.1.2.continuous.Icc_extend'
  have hγ' : Continuous fun t ↦ (γ t).1 := continuous_subtype_val.comp hγ
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous hγ'.continuousOn)
    1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0 : ℝ) < m := (one_div_pos.2 hδ).trans hm
  have hstep : (1 : ℝ) / m < δ := by
    rw [div_lt_iff₀ hm0]
    have := (div_lt_iff₀ hδ).1 hm
    linarith
  have key : ∀ k : ℕ, ∃ u : ℝ → TimeSpace, Continuous u ∧ u 1 = verticalVector ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 1 - k / m ≤ t → u t ≠ 0 ∧ (γ t).1 (u t) = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ verticalVector, continuous_const, rfl, fun t ht h ↦ ?_⟩
      obtain rfl : t = 1 := le_antisymm ht.2 (by simpa using h)
      refine ⟨verticalVector_ne_zero, ?_⟩
      rw [show γ 1 = basePoint 0 2 1 from ?_, basePoint_apply_verticalVector]
      exact (IccExtend_right zero_le_one z.1.2).trans z.2
    | succ k ih =>
      obtain ⟨u, hu, hu1, hok⟩ := ih
      set a := max 0 (1 - k / (m : ℝ)) with ha
      have haI : a ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩
      refine ⟨fun t ↦ u (max t a) - (γ t).1 (u (max t a)),
        (hu.comp (continuous_id.max continuous_const)).sub
          (hγ'.clm_apply (hu.comp (continuous_id.max continuous_const))), ?_,
        fun t ht hk ↦ ⟨?_, plane_apply_sub _ _⟩⟩
      · have h1 := hok 1 (right_mem_Icc.2 zero_le_one) (sub_le_self _ (by positivity))
        simp only [max_eq_left haI.2]
        rw [h1.2, sub_zero, hu1]
      · intro h0
        rcases le_total a t with hat | hta
        · obtain ⟨hne, hz⟩ := hok t ht ((le_max_right _ _).trans hat)
          simp only [max_eq_left hat, hz, sub_zero] at h0
          exact hne h0
        · obtain ⟨hne, hz⟩ := hok a haI (le_max_right _ _)
          simp only [max_eq_right hta] at h0
          have hd : dist t a < δ := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hta)]
            have : ((k + 1 : ℕ) : ℝ) / m = k / m + 1 / m := by push_cast; ring
            rw [this] at hk
            rcases max_choice 0 (1 - k / (m : ℝ)) with e | e <;> rw [← ha] at e <;>
              linarith [ht.1]
          have hn := hclose t ht a haI hd
          rw [dist_eq_norm] at hn
          have : ‖u a‖ < ‖u a‖ := by
            calc ‖u a‖ = ‖((γ t).1 - (γ a).1) (u a)‖ := by
                  rw [sub_apply, hz, sub_zero, ← sub_eq_zero.1 h0]
              _ ≤ ‖(γ t).1 - (γ a).1‖ * ‖u a‖ := ContinuousLinearMap.le_opNorm _ _
              _ < 1 * ‖u a‖ := mul_lt_mul_of_pos_right hn (norm_pos_iff.2 hne)
              _ = ‖u a‖ := one_mul _
          exact lt_irrefl _ this
  obtain ⟨u, hu, hu1, hok⟩ := key m
  refine ⟨u 0, ⟨fun τ : I ↦ u τ, hu.comp continuous_subtype_val⟩, fun τ ↦ ?_,
    congrArg u Icc.coe_zero, (congrArg u Icc.coe_one).trans hu1⟩
  have h := hok τ τ.2 (by rw [div_self hm0.ne', sub_self]; exact τ.2.1)
  rwa [show γ τ = z.1.2 τ from IccExtend_val zero_le_one z.1.2 τ] at h

/-- **Upward vectors lie on one side.** -/
theorem IsUpwardVector.inner_pos {γ : PlanePath 2 1} {v v' : TimeSpace} (h : IsUpwardVector γ v)
    (h' : IsUpwardVector γ v') : 0 < ⟪v, v'⟫ := by
  obtain ⟨u, hu, hu0, hu1⟩ := h
  obtain ⟨u', hu', hu0', hu1'⟩ := h'
  let f : I → ℝ := fun τ ↦ ⟪u τ, u' τ⟫
  have hf : Continuous f := u.continuous.inner u'.continuous
  have hne : ∀ τ, f τ ≠ 0 := fun τ hτ ↦ by
    obtain ⟨a, ha⟩ :=
      exists_smul_eq_of_plane_apply_eq_zero (γ τ) (hu τ).2 (hu τ).1 (hu' τ).2
    simp only [f, ← ha, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_eq_zero] at hτ
    rcases hτ with hτ | hτ
    · exact (hu' τ).1 (by rw [← ha, hτ, zero_smul])
    · exact (hu τ).1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hτ))
  have h1 : 0 < f 1 := by
    simp only [f, hu1, hu1', real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 verticalVector_ne_zero) 2
  rw [← hu0, ← hu0']
  refine lt_of_not_ge fun h0 ↦ ?_
  obtain ⟨τ, hτ⟩ := intermediate_value_univ (0 : I) 1 hf ⟨h0, h1.le⟩
  exact hne τ hτ

/-- An upward vector is not zero and normal to the first plane. -/
theorem IsUpwardVector.ne_zero {γ : PlanePath 2 1} {v : TimeSpace} (h : IsUpwardVector γ v) :
    v ≠ 0 ∧ (γ 0).1 v = 0 := by
  obtain ⟨u, hu, rfl, -⟩ := h
  exact hu 0

/-- **Upward vectors of nearby labels** are the projections of one. -/
theorem IsUpwardVector.eventually_near {z₀ : PathSpace (beadPlane S)} {v : TimeSpace}
    (h : IsUpwardVector z₀.1.2 v) :
    ∀ᶠ z in 𝓝 z₀, IsUpwardVector z.1.2 (v - (z.1.2 0).1 v) := by
  obtain ⟨u, hu, hu0, hu1⟩ := h
  let A : Set (PathSpace (beadPlane S) × I) := {p | (p.1.1.2 p.2).1 (u p.2) = u p.2}
  have hγ : Continuous fun p : PathSpace (beadPlane S) × I ↦ p.1.1.2 p.2 :=
    continuous_eval.comp (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
      continuous_snd)
  have hA : IsClosed A := isClosed_eq
    ((continuous_subtype_val.comp hγ).clm_apply (u.continuous.comp continuous_snd))
    (u.continuous.comp continuous_snd)
  have hz₀ : z₀ ∈ (Prod.fst '' A)ᶜ := by
    rintro ⟨p, hp, rfl⟩
    exact (hu p.2).1 (hp.symm.trans (hu p.2).2)
  filter_upwards [(isClosedMap_fst_of_compactSpace A hA).isOpen_compl.mem_nhds hz₀] with z hz
  have hc : Continuous fun τ ↦ u τ - (z.1.2 τ).1 (u τ) :=
    u.continuous.sub ((continuous_subtype_val.comp z.1.2.continuous).clm_apply u.continuous)
  refine ⟨⟨_, hc⟩, fun τ ↦ ⟨fun h0 ↦ hz ⟨(z, τ), (sub_eq_zero.1 h0).symm, rfl⟩,
    plane_apply_sub _ _⟩, by simp [hu0], ?_⟩
  change u 1 - (z.1.2 1).1 (u 1) = verticalVector
  rw [z.2, hu1]
  exact (congrArg _ basePoint_apply_verticalVector).trans (sub_zero _)

/-- **Pushed upward vectors** are upward for pushed paths. -/
theorem IsUpwardVector.push {γ : PlanePath 2 1} {v : TimeSpace} (h : IsUpwardVector γ v)
    {A : C(I, TimeSpace →L[ℝ] TimeSpace)} {hA : ∀ τ x, A τ x = 0 → x = 0} (h₁ : A 1 = 1) :
    IsUpwardVector (pushPath A hA γ) (A 0 v) := by
  obtain ⟨u, hu, hu0, hu1⟩ := h
  refine ⟨⟨fun τ ↦ A τ (u τ), A.continuous.clm_apply u.continuous⟩,
    fun τ ↦ ⟨fun h0 ↦ (hu τ).1 (hA τ _ h0), ?_⟩, congrArg (A 0) hu0, ?_⟩
  · have hmem : A τ (u τ) ∈ (pushPlane (A τ) (γ τ) fun x _ ↦ hA τ x).toSubmoduleᗮ := by
      rw [toSubmodule_pushPlane, Submodule.orthogonal_orthogonal]
      refine Submodule.mem_map_of_mem ?_
      exact (Higher.mem_orthogonal_toSubmodule_iff (γ τ)).2 (hu τ).2
    exact (Higher.mem_orthogonal_toSubmodule_iff (pushPlane (A τ) (γ τ) fun x _ ↦ hA τ x)).1 hmem
  · change A 1 (u 1) = verticalVector
    rw [h₁, hu1]
    rfl

/-- Positive multiples of upward vectors are upward. -/
theorem IsUpwardVector.smul {γ : PlanePath 2 1} {v : TimeSpace} (h : IsUpwardVector γ v) {a : ℝ}
    (ha : 0 < a) : IsUpwardVector γ (a • v) := by
  obtain ⟨u, hu, hu0, hu1⟩ := h
  refine ⟨⟨fun τ : I ↦ ((1 - (τ : ℝ)) * a + τ) • u τ, by fun_prop⟩, fun τ ↦ ⟨?_, ?_⟩,
    by simp [hu0], by simp [hu1]⟩
  · refine smul_ne_zero (ne_of_gt ?_) (hu τ).1
    rcases τ.2.1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 τ.2.2) ha.le) h
    · simpa [← h] using ha
  · change (γ τ).1 (((1 - (τ : ℝ)) * a + τ) • u τ) = 0
    rw [map_smul, (hu τ).2, smul_zero]

/-- Two upward vectors are positive multiples of each other. -/
theorem IsUpwardVector.exists_pos_smul {γ : PlanePath 2 1} {v v' : TimeSpace}
    (h : IsUpwardVector γ v)
    (h' : IsUpwardVector γ v') : ∃ a : ℝ, 0 < a ∧ a • v = v' := by
  obtain ⟨a, ha⟩ :=
    exists_smul_eq_of_plane_apply_eq_zero (γ 0) h.ne_zero.2 h.ne_zero.1 h'.ne_zero.2
  have := h.inner_pos h'
  rw [← ha, real_inner_smul_right] at this
  exact ⟨a, pos_of_mul_pos_left this real_inner_self_nonneg, ha⟩

/-- **Labels have upward unit vectors**, continuously. -/
theorem exists_continuous_upward (S : Type) [TopologicalSpace S] :
    ∃ u : C(PathSpace (beadPlane S), TimeSpace),
      ∀ z, IsUpwardVector z.1.2 (u z) ∧ ‖u z‖ = 1 := by
  have hex : ∀ z : PathSpace (beadPlane S), ∃ v, IsUpwardVector z.1.2 v ∧ ‖v‖ = 1 := fun z ↦ by
    obtain ⟨v, hv⟩ := exists_isUpwardVector z
    exact ⟨_, hv.smul (inv_pos.2 (norm_pos_iff.2 hv.ne_zero.1)),
      norm_smul_inv_norm (𝕜 := ℝ) hv.ne_zero.1⟩
  choose u hu using hex
  refine ⟨⟨u, continuous_iff_continuousAt.2 fun z₀ ↦ ?_⟩, hu⟩
  set f : PathSpace (beadPlane S) → TimeSpace := fun z ↦ u z₀ - (z.1.2 0).1 (u z₀) with hf
  have hfc : Continuous f :=
    continuous_const.sub ((continuous_subtype_val.comp ((continuous_eval_const
      (0 : I)).comp (continuous_snd.comp continuous_subtype_val))).clm_apply continuous_const)
  have hf₀ : f z₀ = u z₀ := by simp [hf, (hu z₀).1.ne_zero.2]
  refine ContinuousAt.congr (f := fun z ↦ ‖f z‖⁻¹ • f z) ((hfc.continuousAt.norm.inv₀
    (by rw [hf₀, (hu z₀).2]; exact one_ne_zero)).smul hfc.continuousAt) ?_
  filter_upwards [(hu z₀).1.eventually_near] with z hz
  obtain ⟨a, ha, hav⟩ := hz.exists_pos_smul (hu z).1
  have hn : a * ‖f z‖ = 1 := by
    rw [← (hu z).2, ← hav, norm_smul, Real.norm_of_nonneg ha.le]
  rw [← hav, inv_eq_of_mul_eq_one_left hn]

/-- The vertical vector, projected, is upward for an upright label. -/
theorem IsUpright.isUpwardVector {z : PathSpace (beadPlane S)} (h : IsUpright z) :
    IsUpwardVector z.1.2 (verticalVector - (z.1.2 0).1 verticalVector) := by
  refine ⟨⟨fun τ ↦ verticalVector - (z.1.2 τ).1 verticalVector, continuous_const.sub
    ((continuous_subtype_val.comp z.1.2.continuous).clm_apply continuous_const)⟩,
    fun τ ↦ ⟨fun h0 ↦ h τ (sub_eq_zero.1 h0).symm, plane_apply_sub _ _⟩, rfl, ?_⟩
  change verticalVector - (z.1.2 1).1 verticalVector = verticalVector
  rw [z.2]
  exact (congrArg _ basePoint_apply_verticalVector).trans (sub_zero _)

/-- Upward vectors of upright labels point up. -/
theorem IsUpwardVector.inner_verticalVector_pos {z : PathSpace (beadPlane S)} {v : TimeSpace}
    (h : IsUpwardVector z.1.2 v) (hz : IsUpright z) : 0 < ⟪v, verticalVector⟫ := by
  have hp := h.inner_pos hz.isUpwardVector
  rwa [inner_sub_right, ← inner_plane_apply, h.ne_zero.2, inner_zero_left, sub_zero] at hp

end HigherFusion.Bead

end
