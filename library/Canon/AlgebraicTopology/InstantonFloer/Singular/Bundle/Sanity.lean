/-
Tests for the closed tubular neighbourhoods of a subset of codimension two.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Bundle
import Canon.Lemmas.InstantonFloer.FibreSphere
import Canon.Lemmas.InstantonFloer.ProductTube
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for `InstantonFloer.TubularNbhd`

A closed tubular neighbourhood is a disc bundle: over each point of the core lies a closed disc,
whose boundary circle is the part of this fibre outside the interior of the neighbourhood.  The unit
disc is one of the origin of the plane and the whole plane is none, since it is not compact.  The
origin of the line has none: it has codimension one.  In a strip as wide as the unit disc, the disc
is no closed tubular neighbourhood of its centre, as it cuts the strip in two.
-/

section

open Metric Set Topology

namespace InstantonFloer.TubularNbhdSanity

noncomputable section

variable {X : Type} [TopologicalSpace X] {S : Set X}

/-- The unit disc bundle `{(z, w) | ‖w‖ ≤ 1}` of the plane `ℂ × 0` in `ℂ × ℂ`, retracted along the
normal discs. -/
def planeTube : TubularNbhd {q : ℂ × ℂ | q.2 = 0} :=
  .ofProduct (Φ := id) .id (fun _ => Iff.rfl) (fun q _ => ⟨q, rfl⟩)
    (by simpa using isClosed_univ.prod isClosed_closedBall)

/-- It consists of the points at distance at most one from the plane. -/
theorem mem_carrier_planeTube (q : ℂ × ℂ) : q ∈ planeTube.carrier ↔ ‖q.2‖ ≤ 1 := by
  simp [planeTube, TubularNbhd.ofProduct]

/-- The retraction is `(z, w) ↦ (z, 0)`. -/
theorem retract_planeTube (q : planeTube.carrier) :
    (planeTube.retract q : ℂ × ℂ) = ((q : ℂ × ℂ).1, 0) := by
  have h : (TubularNbhd.productCoord .id ⟨q, q, rfl⟩).1 = (q : ℂ × ℂ).1 :=
    congrArg Prod.fst (TubularNbhd.productCoord_apply (Φ := id) (V := ℂ) .id q _)
  exact Prod.ext h rfl

/-- The unit disc is a closed tubular neighbourhood of the origin of the plane. -/
theorem exists_carrier_eq_closedBall :
    ∃ N : TubularNbhd ({0} : Set ℂ), N.carrier = closedBall 0 1 := by
  have h : ⇑(Homeomorph.punitProd ℂ) '' (univ ×ˢ closedBall 0 1) = closedBall 0 1 := by
    ext z
    exact ⟨fun ⟨q, hq, hz⟩ => hz ▸ hq.2, fun hz => ⟨((), z), ⟨trivial, hz⟩, rfl⟩⟩
  exact ⟨.ofProduct (Homeomorph.punitProd ℂ).isOpenEmbedding (fun _ => Iff.rfl) (by simp)
    (by simpa only [h] using isClosed_closedBall), h⟩

/-- Only closed subsets have a closed tubular neighbourhood. -/
theorem isClosed_core {X : Type} [TopologicalSpace X] {S : Set X} (N : TubularNbhd S) :
    IsClosed S :=
  N.isClosed

/-- The fibre over a point of the core is a closed disc. -/
theorem nonempty_homeomorph_fibre (N : TubularNbhd S) (x : S) :
    Nonempty (N.retract ⁻¹' {x} ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨e, hx, -⟩ := N.isDiscBundle x
  exact ⟨e.preimageSingletonHomeomorph hx⟩

/-- The boundary of the neighbourhood is a circle bundle: over each point of the core, the points of
the fibre outside the interior of the neighbourhood form a circle. -/
theorem nonempty_homeomorph_boundary {X : Type} [TopologicalSpace X] {S : Set X}
    (N : TubularNbhd S) (x : S) :
    Nonempty ({y : N.carrier // N.retract y = x ∧ (y : X) ∉ interior N.carrier} ≃ₜ
      sphere (0 : ℂ) 1) := by
  obtain ⟨e, hx, he⟩ := N.isDiscBundle x
  have hs : ∀ y : N.carrier, N.retract y = x → y ∈ e.source := fun y h => e.mem_source.2 (h ▸ hx)
  have h1 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have h2 : ∀ y : {y : N.carrier // N.retract y = x ∧ (y : X) ∉ interior N.carrier},
      ((e y.1).2 : ℂ) ∈ sphere (0 : ℂ) 1 := fun y => mem_sphere_zero_iff_norm.2
    (le_antisymm (mem_closedBall_zero_iff.1 (e y.1).2.2)
      (not_lt.1 ((he _ (hs _ y.2.1)).2.not.1 y.2.2)))
  exact ⟨
    { toFun := fun y => ⟨(e y.1).2, h2 y⟩
      invFun := fun z => ⟨e.toOpenPartialHomeomorph.symm (x, ⟨z, h1 z.2⟩),
        e.proj_symm_apply' hx, fun h => by
          have h2 := (coe_symm_mem_iff hx he _).2.1 h
          exact h2.ne (mem_sphere_zero_iff_norm.1 z.2)⟩
      left_inv := fun y => Subtype.ext (by
        have h := e.symm_apply_mk_proj (hs _ y.2.1)
        rwa [y.2.1] at h)
      right_inv := fun z => Subtype.ext (by
        have h : e (e.toOpenPartialHomeomorph.symm (x, ⟨z, h1 z.2⟩)) = (x, ⟨z, h1 z.2⟩) :=
          e.apply_symm_apply' hx
        simp only [h])
      continuous_toFun := (continuous_subtype_val.comp (continuous_snd.comp
        (e.toOpenPartialHomeomorph.continuousOn.comp_continuous continuous_subtype_val
          fun y => hs _ y.2.1))).subtype_mk h2
      continuous_invFun := (e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))
          fun _ => e.mem_target.2 hx).subtype_mk _ }⟩

/-- The whole plane is no closed tubular neighbourhood of the origin: it is not compact. -/
theorem carrier_ne_univ (N : TubularNbhd ({0} : Set ℂ)) : N.carrier ≠ univ := by
  intro h
  obtain ⟨φ⟩ := nonempty_homeomorph_fibre N ⟨0, rfl⟩
  have h1 : N.retract ⁻¹' {⟨0, rfl⟩} = univ := eq_univ_of_forall fun _ => Subsingleton.elim _ _
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have hc : IsCompact (N.retract ⁻¹' {⟨0, rfl⟩}) := isCompact_iff_compactSpace.2 φ.symm.compactSpace
  rw [h1] at hc
  refine noncompact_univ ℂ ?_
  have h2 := hc.image continuous_subtype_val
  rwa [image_univ, Subtype.range_coe, h] at h2

/-- The origin of the line has no closed tubular neighbourhood: it has codimension one. -/
theorem isEmpty_tubularNbhd_real : IsEmpty (TubularNbhd ({0} : Set ℝ)) := by
  refine ⟨fun N => ?_⟩
  obtain ⟨e, he, hK⟩ := N.isDiscBundle ⟨0, rfl⟩
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := exists_retraction_closedBall
  have hc : Continuous fun z => (e.toOpenPartialHomeomorph.symm (⟨0, rfl⟩, ρ z) : ℝ) :=
    continuous_subtype_val.comp ((continuous_coe_symm he).comp hρ)
  -- the neighbourhood has points on both sides of the origin
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (N.subset_interior rfl))
  have hs : ∀ t : ℝ, |t| < ε → t ≠ 0 → t ∈ (fun z =>
      (e.toOpenPartialHomeomorph.symm (⟨0, rfl⟩, ρ z) : ℝ)) '' {0}ᶜ := fun t ht ht0 => by
    have htN : t ∈ N.carrier := hεN (by simpa using ht)
    have h0 : N.retract ⟨t, htN⟩ = ⟨0, rfl⟩ := Subsingleton.elim _ _
    have hy : (⟨t, htN⟩ : N.carrier) ∈ e.source := e.mem_source.2 (h0 ▸ he)
    refine ⟨(e ⟨t, htN⟩).2, fun h => ht0 ((hK _ hy).1.2 h), ?_⟩
    have h1 : ρ (e ⟨t, htN⟩).2 = (e ⟨t, htN⟩).2 :=
      Subtype.ext (hρ1 _ (mem_closedBall_zero_iff.1 (e ⟨t, htN⟩).2.2))
    have h2 := e.symm_apply_mk_proj hy
    rw [h0] at h2
    simp only [h1, h2]
  obtain ⟨z, hz, h0⟩ := ((isConnected_compl_singleton_of_one_lt_rank
    (by simp) (0 : ℂ)).isPreconnected.image _ hc.continuousOn).ordConnected.out
      (hs (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
        (neg_ne_zero.2 (half_pos hε).ne'))
      (hs (ε / 2) (by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε) (half_pos hε).ne')
      (show (0 : ℝ) ∈ Icc (-(ε / 2)) (ε / 2) from ⟨by linarith, by linarith⟩)
  have h1 : (ρ z : ℂ) = 0 := (coe_symm_mem_iff he hK (ρ z)).1.1 h0
  rcases le_total ‖z‖ 1 with h2 | h2
  · exact hz ((hρ1 z h2).symm.trans h1)
  · exact zero_ne_one ((norm_eq_zero.2 h1).symm.trans (hρ2 z h2))

/-- The strip `|Re z| ≤ 1` of the plane. -/
abbrev Strip : Type := {z : ℂ // |z.re| ≤ 1}

/-- The unit disc in the strip `|Re z| ≤ 1` is no closed tubular neighbourhood of the origin.  It
touches the boundary of the strip and cuts the strip in two, while the rest of a plane round a disc
is connected. -/
theorem carrier_ne_disc_of_strip
    (N : TubularNbhd ({⟨0, by simp⟩} : Set Strip)) :
    N.carrier ≠ {z : Strip | ‖(z : ℂ)‖ ≤ 1} := by
  intro hN
  obtain ⟨T, π, hT, hTo, -, htriv⟩ := N.exists_planeBundle
  obtain ⟨e, he, hK⟩ := htriv ⟨_, rfl⟩
  have hs : ∀ y : T, y ∈ e.source := fun y =>
    e.mem_source.2 ((Subsingleton.elim (π y) ⟨_, rfl⟩) ▸ he)
  -- the points of the plane off the disc, as an image of the punctured plane
  let F : ℂ → T := fun w => e.toOpenPartialHomeomorph.symm (⟨_, rfl⟩, (1 + ‖w‖⁻¹) • w)
  have hF : ContinuousOn (fun w => ((F w : Strip) : ℂ).im) {0}ᶜ := by
    have h1 : ContinuousOn (fun w : ℂ => (1 + ‖w‖⁻¹) • w) {0}ᶜ :=
      (continuousOn_const.add (continuous_norm.continuousOn.inv₀ fun w hw =>
        norm_ne_zero_iff.2 hw)).smul continuousOn_id
    exact Complex.continuous_im.comp_continuousOn (continuous_subtype_val.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn (e.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuousOn_const.prodMk h1) fun w _ => e.mem_target.2 he)))
  have hnorm : ∀ w : ℂ, w ≠ 0 → ‖(1 + ‖w‖⁻¹) • w‖ = ‖w‖ + 1 := fun w hw => by
    have := norm_pos_iff.2 hw
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hoff : ∀ w : ℂ, w ≠ 0 → ((F w : Strip) : ℂ).im ≠ 0 := fun w hw h => by
    have h1 : (F w : Strip) ∈ N.carrier := by
      rw [hN, mem_ofPred_eq, ← Complex.re_add_im ((F w : Strip) : ℂ), h]
      simpa using (F w : Strip).2
    have h2 := (hK _ (hs _)).2.1 h1
    have h3 : e (F w) = (⟨_, rfl⟩, (1 + ‖w‖⁻¹) • w) := e.apply_symm_apply' he
    rw [h3, hnorm w hw] at h2
    linarith [norm_pos_iff.2 hw]
  -- it has points above and below the disc
  have hpt : ∀ σ : ℝ, |σ| = 1 → ∃ w : ℂ, w ≠ 0 ∧
      0 < σ * ((F w : Strip) : ℂ).im := fun σ hσ => by
    let c : ℝ → Strip := fun t => ⟨⟨0, σ * t⟩, by simp⟩
    have hc : Continuous c := by
      refine Continuous.subtype_mk ?_ _
      have : (fun t : ℝ => (⟨0, σ * t⟩ : ℂ)) = fun t : ℝ => ((σ * t : ℝ) : ℂ) * Complex.I :=
        funext fun t => by apply Complex.ext <;> simp
      rw [this]
      fun_prop
    have hn : ∀ t, ‖(c t : ℂ)‖ = |t| := fun t => by
      have : (c t : ℂ) = ((σ * t : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [c]
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ,
        one_mul]
    have h1 : c 1 ∈ T := hT (by rw [hN, mem_ofPred_eq, hn]; simp)
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 ((hTo.preimage hc).mem_nhds h1)
    have ht : c (1 + ε / 2) ∈ T := h (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    let y : T := ⟨_, ht⟩
    have h2 : 1 < ‖(e y).2‖ := not_le.1 fun h' => by
      have h3 := (hK y (hs y)).2.2 h'
      rw [hN, mem_ofPred_eq, hn, abs_of_pos (by linarith)] at h3
      linarith
    have h0 : 0 < ‖(e y).2‖ := by linarith
    have hw : ‖(1 - ‖(e y).2‖⁻¹) • (e y).2‖ = ‖(e y).2‖ - 1 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h2.le))]
      field_simp
    refine ⟨(1 - ‖(e y).2‖⁻¹) • (e y).2, norm_pos_iff.1 (by rw [hw]; linarith), ?_⟩
    have h4 : F ((1 - ‖(e y).2‖⁻¹) • (e y).2) = y := by
      have h5 : (1 + (‖(e y).2‖ - 1)⁻¹) * (1 - ‖(e y).2‖⁻¹) = 1 := by
        have : ‖(e y).2‖ - 1 ≠ 0 := by linarith
        field_simp
        ring
      have h6 := e.symm_apply_mk_proj (hs y)
      rw [Subsingleton.elim (π y) ⟨_, rfl⟩] at h6
      simp only [F]
      rw [hw, smul_smul, h5, one_smul]
      exact h6
    rw [h4]
    change 0 < σ * (σ * (1 + ε / 2))
    rw [← mul_assoc, ← abs_mul_abs_self, hσ]
    linarith
  obtain ⟨w, hw, hw1⟩ := hpt 1 (by simp)
  obtain ⟨v, hv, hv1⟩ := hpt (-1) (by simp)
  obtain ⟨u, hu, hu0⟩ := ((isConnected_compl_singleton_of_one_lt_rank
    (by simp) (0 : ℂ)).isPreconnected.image _ hF).ordConnected.out (mem_image_of_mem _ hv)
      (mem_image_of_mem _ hw) (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact hoff u hu hu0

end

end InstantonFloer.TubularNbhdSanity

end
