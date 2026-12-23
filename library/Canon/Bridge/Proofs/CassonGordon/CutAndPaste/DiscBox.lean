/-
The box about a disc of a wall whose rim a crossing sphere cuts out.
-/
import Canon.Bridge.Proofs.CassonGordon.CutAndPaste.Crossing
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.CappedHalves
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart

/-!
# The box about a disc in a wall

A disc in a wall which a crossing sphere meets exactly in its rim has a box about it: coordinates
in which the wall is the horizontal plane and the sphere the vertical cylinder.  The open disc is
where a function with the sphere as its zeros is positive; the part above a small height has
coordinates, and a flow that keeps the wall and lowers the function brings them to height zero.

## Main results

* `CassonGordon.exists_discBox`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {φ : N → ℝ} {Z V : Set N} {G : ℂ → N}

/-- The open annulus of radii `r` and `1`. -/
private theorem isPreconnected_annulus {r : ℝ} (hr : 0 < r) :
    IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
  have e : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} =
      (fun p : ℝ × ℂ => p.1 • p.2) '' (Ioo r 1 ×ˢ sphere 0 1) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : ‖z‖ ≠ 0 := by linarith
      exact ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨h1, h2⟩, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])⟩, smul_inv_smul₀ h0 z⟩
    · rintro ⟨⟨t, u⟩, ⟨⟨h1, h2⟩, hu⟩, rfl⟩
      have : ‖t • u‖ = t := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
          Real.norm_of_nonneg (hr.trans h1).le]
      exact ⟨by rwa [this], by rwa [this]⟩
  rw [e]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0
    1)).image _ continuous_smul.continuousOn

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The defining function of a sphere may be taken positive just inside a disc whose interior
misses it. -/
private theorem exists_signed (hZ : IsLevelSphere Z) (hG : IsDiscMap G)
    (hGr : G '' sphere 0 1 ⊆ Z) (hGb : Disjoint (G '' ball 0 1) Z) :
    ∃ (U : Set N) (f : N → ℝ) (r : ℝ), IsOpen U ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧
      (∀ x ∈ U, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) ∧ Z = {x | x ∈ U ∧ f x = 0} ∧
      r < 1 ∧ ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → G z ∈ U ∧ 0 < f (G z) := by
  obtain ⟨-, U, f, hU, hf, hr, hZe⟩ := hZ
  obtain ⟨r', hr', hC⟩ := exists_lt_subset_ball
    (hG.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall hU.isClosed_compl)
    (x := (0 : ℂ)) (r := 1) fun z hz => mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne fun h =>
        hz.2 (hZe.subset (hGr (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h)))).1)
  set r := max r' (1 / 2)
  have hr1 : r < 1 := max_lt hr' (by norm_num)
  set A := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}
  have hAU : ∀ z ∈ A, G z ∈ U := fun z hz => by_contra fun h => by
    have := mem_ball_zero_iff.1 (hC ⟨mem_closedBall_zero_iff.2 hz.2.le, h⟩)
    linarith [hz.1, le_max_left r' (1 / 2)]
  have hAball : A ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.2 hz.2
  have hAne : ∀ z ∈ A, f (G z) ≠ 0 := fun z hz h0 =>
    disjoint_left.1 hGb (mem_image_of_mem G (hAball hz)) (hZe.superset ⟨hAU z hz, h0⟩)
  have hcont : ContinuousOn (fun z => f (G z)) A := hf.continuousOn.comp
    (hG.continuousOn.mono (hAball.trans ball_subset_closedBall)) hAU
  have hA : IsPreconnected A :=
    isPreconnected_annulus (lt_max_of_lt_right (by norm_num))
  have hmid : (((r + 1) / 2 : ℝ) : ℂ) ∈ A := by
    have h0 : 0 < r := lt_max_of_lt_right (by norm_num)
    have : ‖(((r + 1) / 2 : ℝ) : ℂ)‖ = (r + 1) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
  rcases lt_or_gt_of_ne (hAne _ hmid) with h | h
  · refine ⟨U, fun x => -f x, r, hU, hf.neg, fun x hx h0 => ?_, ?_, hr1,
      fun z hz hz' => ⟨hAU z ⟨hz, hz'⟩, ?_⟩⟩
    · rw [show (fun x => -f x) = -f from rfl, mfderiv_neg]
      exact neg_ne_zero.2 (hr x hx (neg_eq_zero.1 h0))
    · rw [hZe]
      simp only [neg_eq_zero]
    · refine neg_pos.2 (not_le.1 fun hle => ?_)
      obtain ⟨w, hw, h0⟩ := hA.intermediate_value hmid (show z ∈ A from ⟨hz, hz'⟩) hcont
        ⟨h.le, hle⟩
      exact hAne w hw h0
  · refine ⟨U, f, r, hU, hf, hr, hZe, hr1, fun z hz hz' => ⟨hAU z ⟨hz, hz'⟩, ?_⟩⟩
    refine not_le.1 fun hle => ?_
    obtain ⟨w, hw, h0⟩ := hA.intermediate_value (show z ∈ A from ⟨hz, hz'⟩) hmid hcont
      ⟨hle, h.le⟩
    exact hAne w hw h0

/-- A function with the sphere as its zeros near the disc, positive inside the disc. -/
private theorem exists_height (hZ : IsLevelSphere Z) {K : Set N} (hK : IsCompact K)
    (hKZ : K ⊆ Z) (hG : IsDiscMap G) (hGr : G '' sphere 0 1 ⊆ K)
    (hGb : Disjoint (G '' ball 0 1) Z) :
    ∃ (h : N → ℝ) (R O : Set N), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ IsOpen R ∧ IsOpen O ∧ K ⊆ R ∧
      R ⊆ O ∧ G '' closedBall 0 1 ⊆ O ∧ (∀ y ∈ O, y ∈ Z ↔ h y = 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 < h (G z)) ∧
      ∀ y ∈ K, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0 := by
  obtain ⟨U, f, r, hU, hf, hr, hZe, hr1, hpos⟩ := exists_signed hZ hG (hGr.trans hKZ) hGb
  have hcl : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hin : IsCompact (G '' closedBall 0 r) := (isCompact_closedBall _ _).image_of_continuousOn
    (hG.continuousOn.mono (hcl.trans ball_subset_closedBall))
  obtain ⟨χ, hχ0, hχ1, hχ01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (hU.isClosed_compl.union hin.isClosed) hK.isClosed
    (disjoint_left.2 fun y hy hyK => hy.elim (fun h => h (hZe.subset (hKZ hyK)).1)
      fun h => disjoint_left.1 hGb (image_mono hcl h) (hKZ hyK)) (n := (⊤ : ℕ∞))
  obtain ⟨R₀, hR₀, hKR₀, hR₀1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  rw [eventually_nhdsSet_iff_forall] at hχ0
  let h : N → ℝ := fun y => χ y * f y + (1 - χ y)
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := fun y => by
    by_cases hy : y ∈ U
    · exact ((χ.contMDiff y).mul (hf.contMDiffAt (hU.mem_nhds hy))).add
        (contMDiffAt_const.sub (χ.contMDiff y))
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0 y (Or.inl hy)] with z hz
      simp [h, hz]
  have hhR : EqOn h f (R₀ ∩ U) := fun y hy => by simp [h, hR₀1 y hy.1]
  have hKR : K ⊆ R₀ ∩ U := fun y hy => ⟨hKR₀ hy, (hZe.subset (hKZ hy)).1⟩
  have hball : ∀ z ∈ ball (0 : ℂ) 1, 0 < h (G z) := fun z hz => by
    by_cases h0 : χ (G z) = 0
    · simp [h, h0]
    obtain ⟨-, hfz⟩ := hpos z (not_le.1 fun hle => h0 ((hχ0 (G z) (Or.inr (mem_image_of_mem G
      (mem_closedBall_zero_iff.2 hle)))).self_of_nhds)) (mem_ball_zero_iff.1 hz)
    nlinarith [(hχ01 (G z)).1, (hχ01 (G z)).2, mul_pos ((hχ01 (G z)).1.lt_of_ne' h0) hfz]
  refine ⟨h, R₀ ∩ U, R₀ ∩ U ∪ ({y | h y ≠ 0} ∩ Zᶜ), hh, hR₀.inter hU,
    (hR₀.inter hU).union ((isOpen_ne_fun hh.continuous continuous_const).inter
      hZ.isCompact.isClosed.isOpen_compl), hKR, subset_union_left, ?_, ?_, hball, fun y hy => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · have hz' := mem_ball_zero_iff.2 h1
      exact Or.inr ⟨(hball z hz').ne', disjoint_left.1 hGb (mem_image_of_mem G hz')⟩
    · exact Or.inl (hKR (hGr (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h1))))
  · rintro y (hy | ⟨hy, hyZ⟩)
    · rw [hhR hy]
      exact ⟨fun h => (hZe.subset h).2, fun h => hZe.superset ⟨hy.2, h⟩⟩
    · exact iff_of_false hyZ hy
  · rw [(hhR.eventuallyEq_of_mem ((hR₀.inter hU).mem_nhds (hKR hy))).mfderiv_eq]
    exact hr y (hKR hy).2 (hZe.subset (hKZ hy)).2

omit [T2Space N] [CompactSpace N] in
/-- Near a common zero of two functions with independent differentials the positive part of the
zeros of the second is connected. -/
private theorem exists_connected_side {h g : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {y : N}
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (h x, g x)) y)) {M : Set N}
    (hM : M ∈ 𝓝 y) :
    ∃ B, IsOpen B ∧ y ∈ B ∧ B ⊆ M ∧ IsPreconnected (B ∩ {x | g x = 0 ∧ 0 < h x}) := by
  obtain ⟨e, hye, he⟩ := exists_regularPairChart hh hg hs
  obtain ⟨η, hη, hsub⟩ : ∃ η > 0, ball (e y) η ⊆ e.target ∩ e.symm ⁻¹' M :=
    Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds (e.map_source hye))
      ((e.continuousAt_symm (e.map_source hye)).preimage_mem_nhds (by rwa [e.left_inv hye])))
  refine ⟨e.source ∩ e ⁻¹' ball (e y) η, e.isOpen_inter_preimage isOpen_ball,
    ⟨hye, mem_ball_self hη⟩, fun x hx => e.left_inv hx.1 ▸ (hsub hx.2).2, ?_⟩
  let L₁ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let L₂ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  have heq : e.source ∩ e ⁻¹' ball (e y) η ∩ {x | g x = 0 ∧ 0 < h x} =
      e.symm '' (ball (e y) η ∩ ({p | L₂ p = 0} ∩ {p | 0 < L₁ p})) := by
    ext x
    constructor
    · rintro ⟨⟨hxe, hxb⟩, hx0, hxp⟩
      refine ⟨e x, ⟨hxb, ?_, ?_⟩, e.left_inv hxe⟩
      · show (e x).1.2 = 0
        rw [he x hxe]; exact hx0
      · show 0 < (e x).1.1
        rw [he x hxe]; exact hxp
    · rintro ⟨p, ⟨hpb, hp2, hp1⟩, rfl⟩
      have hpt := (hsub hpb).1
      have hp := he _ (e.map_target hpt)
      rw [e.right_inv hpt] at hp
      exact ⟨⟨e.map_target hpt, by rwa [mem_preimage, e.right_inv hpt]⟩,
        (congrArg Prod.snd hp).symm.trans hp2,
        (show (0 : ℝ) < p.1.1 from hp1).trans_eq (congrArg Prod.fst hp)⟩
  rw [heq]
  exact ((convex_ball _ _).inter ((convex_hyperplane L₂.toLinearMap.isLinear 0).inter
    (convex_halfSpace_gt L₁.toLinearMap.isLinear 0))).isPreconnected.image _
      (e.continuousOn_symm.mono fun p hp => (hsub hp.1).1)

/-- A flow raising one function near a part of a disc and keeping the other near the disc. -/
private theorem exists_keeping {h g : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {D K : Set N} (hD : IsCompact D) (hK : IsCompact K)
    (hreg : ∀ y ∈ K, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (h x, g x)) y)) :
    ∃ (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (R T : Set N), IsFlowOf Φ X ∧
      IsOpen R ∧ K ⊆ R ∧ IsOpen T ∧ D ⊆ T ∧
      (∀ y ∈ R, mvfderiv (𝓡 3) h y (X y) = 1) ∧ ∀ y ∈ T, mvfderiv (𝓡 3) g y (X y) = 0 := by
  have : LocallyCompactSpace N :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set P := interior {y | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (h x, g x)) y)}
  obtain ⟨L, hL, hKL, hLP⟩ := exists_compact_between hK (isOpen_interior : IsOpen P)
    fun y hy => mem_interior_iff_mem_nhds.2
      (eventually_surjective_mfderiv (hh.prodMk_space hg) (hreg y hy))
  have hd : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q y := fun hq y => (hq y).mdifferentiableAt (by simp)
  obtain ⟨Φ, X, T, hΦ, hT, hDT, hX⟩ := exists_flow_mem_of_local (hD.union hL)
    (fun y => {v | mvfderiv (𝓡 3) g y v = 0 ∧ (y ∈ L → mvfderiv (𝓡 3) h y v = 1)})
    (fun y v hv w hw s t _ _ hst => by
      simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hv hw ⊢
      exact ⟨by rw [hv.1, hw.1, mul_zero, mul_zero, add_zero],
        fun h => by rw [hv.2 h, hw.2 h, mul_one, mul_one, hst]⟩)
    fun x _ => by
      by_cases hx : x ∈ L
      · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
          (hh.prodMk_space hg).contMDiffOn (mem_univ x)
          (interior_subset (hLP hx) :
            x ∈ {y | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (h x, g x)) y)})
          (((1 : ℝ), (0 : ℝ)))
        refine ⟨U, Y, hU, hxU, hY, fun y hy => ?_⟩
        have e := (Sutured.mfderiv_pair_apply (hd hh y) (hd hg y) (Y y)).symm.trans (hYv y hy)
        exact ⟨congrArg Prod.snd e, fun _ => congrArg Prod.fst e⟩
      · exact ⟨Lᶜ, fun _ => 0, hL.isClosed.isOpen_compl, hx,
          (Bundle.contMDiff_zeroSection ℝ
            (TangentSpace (𝓡 3) : N → Type _)).contMDiffOn,
          fun y hy => ⟨map_zero _, fun h => absurd h hy⟩⟩
  exact ⟨Φ, X, T ∩ interior L, T, hΦ, hT.inter isOpen_interior,
    subset_inter (fun y hy => hDT (Or.inr (interior_subset (hKL hy)))) hKL, hT,
    fun y hy => hDT (Or.inl hy), fun y hy => (hX y hy.1).2 (interior_subset hy.2),
    fun y hy => (hX y hy).1⟩

omit [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] in
/-- A compact set in an open set stays in it for a short time of a flow, with a neighbourhood. -/
private theorem exists_flow_tube {Φ : ℝ → N → N} (hΦ : Continuous fun p : ℝ × N => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) {C O : Set N} (hC : IsCompact C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ (τ : ℝ) (T : Set N), 0 < τ ∧ IsOpen T ∧ C ⊆ T ∧ ∀ y ∈ T, ∀ s, |s| < τ → Φ s y ∈ O := by
  obtain ⟨I, T, hI, hT, hI0, hCT, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hC (hO.preimage hΦ)
    (fun p ⟨hp, hp'⟩ => by
      show Φ p.1 p.2 ∈ O
      rw [show p.1 = 0 from hp, h0]
      exact hCO hp')
  obtain ⟨τ, hτ, hτI⟩ := Metric.isOpen_iff.1 hI 0 (hI0 rfl)
  exact ⟨τ, T, hτ, hT, hCT, fun y hy s hs => hsub (show (s, y) ∈ I ×ˢ T from
    ⟨hτI (by rwa [mem_ball_zero_iff, Real.norm_eq_abs]), hy⟩)⟩

/-- A disc of a wall met by a crossing sphere in its rim alone has a box, in which the wall is
level zero and the sphere the cylinder. -/
theorem exists_discBox (hZ : IsLevelSphere Z) (hV : IsOpen V)
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ V)
    (hreg : ∀ x ∈ V, φ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x ≠ 0)
    (hK : IsCompact (Z ∩ {x | x ∈ V ∧ φ x = 0}))
    (hcross : ∀ x ∈ Z, x ∈ V → φ x = 0 → Crosses φ Z x) (hG : IsDiscMap G)
    (hGS : MapsTo G (closedBall 0 1) {x | x ∈ V ∧ φ x = 0}) (hGr : G '' sphere 0 1 ⊆ Z)
    (hGb : Disjoint (G '' ball 0 1) Z)
    (hrest : IsClosed ((Z ∩ {x | x ∈ V ∧ φ x = 0}) \ G '' sphere 0 1)) {M : Set N}
    (hM : IsOpen M) (hGM : G '' closedBall 0 1 ⊆ M) :
    ∃ (κ : OpenPartialHomeomorph (ℂ × ℝ) N) (ε : ℝ), 0 < ε ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ κ.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ κ.symm κ.target ∧ Alexander.cutBox ε ⊆ κ.source ∧
      κ '' Alexander.cutBox ε ⊆ M ∧
      (∀ p ∈ Alexander.cutBox ε, κ p ∈ Z ↔ ‖p.1‖ = 1) ∧
      (∀ p ∈ Alexander.cutBox ε, κ p ∈ {x | x ∈ V ∧ φ x = 0} ↔ p.2 = 0) ∧
      κ '' Alexander.cylinder {0} = G '' sphere 0 1 := by
  set S := {x | x ∈ V ∧ φ x = 0}
  set Δ := G '' closedBall 0 1
  have hrimK : G '' sphere 0 1 ⊆ Z ∩ S :=
    subset_inter hGr ((image_mono sphere_subset_closedBall).trans hGS.image_subset)
  obtain ⟨h, R₀, O₀, hh, hR₀, hO₀, hKR₀, hR₀O, hΔO₀, hO₀Z, hball, hhreg⟩ :=
    exists_height hZ hK inter_subset_left hG hrimK hGb
  have hhrim : ∀ y ∈ G '' sphere 0 1, h y = 0 := fun y hy =>
    (hO₀Z y (hR₀O (hKR₀ (hrimK hy)))).1 (hGr hy)
  obtain ⟨g, R₂, hg, hR₂, hDR₂, hR₂V, hgeq⟩ := exists_contMDiff_eqOn hV hφ
    (hG.isCompact_image.union hK) (union_subset (fun y hy => (hGS.image_subset hy).1)
      fun y hy => hy.2.1)
  have hgS : ∀ y ∈ R₂, g y = 0 ↔ y ∈ S := fun y hy => by
    rw [hgeq hy]
    exact ⟨fun h0 => ⟨hR₂V hy, h0⟩, fun h => h.2⟩
  have hgd : ∀ y ∈ R₂, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y := fun y _ =>
    (hg y).mdifferentiableAt (by simp)
  have hgev : ∀ y ∈ R₂, g =ᶠ[𝓝 y] φ := fun y hy =>
    hgeq.eventuallyEq_of_mem (hR₂.mem_nhds hy)
  have hpair : ∀ y ∈ Z ∩ S,
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (h x, g x)) y) := fun y hy => by
    have hyR : y ∈ R₂ := hDR₂ (Or.inr hy)
    obtain ⟨c, hc0, hc, hcZ, hcd⟩ := hcross y hy.1 hy.2.1 hy.2.2
    refine Crosses.surjective_pair (Z := Z) ⟨c, hc0, hc, hcZ, ?_⟩ (hgd y hyR)
      ((hh y).mdifferentiableAt (by simp)) (hhreg y hy) ?_
    · have he : g ∘ c =ᶠ[𝓝 0] φ ∘ c := by
        have hev : g =ᶠ[𝓝 (c 0)] φ := hc0.symm ▸ hgev y hyR
        exact hc.continuousAt.tendsto.eventually hev
      rwa [he.deriv_eq]
    · filter_upwards [hO₀.mem_nhds (hR₀O (hKR₀ hy))] with x hx using (hO₀Z x hx).1
  -- outside the disc the wall is negative near the rim
  have hside : ∀ y ∈ G '' sphere 0 1, ∃ B, IsOpen B ∧ y ∈ B ∧ B ⊆ O₀ ∩ R₂ ∧
      ∀ x ∈ B, x ∈ S → 0 ≤ h x → x ∈ Δ := by
    intro y hy
    obtain ⟨B, hB, hyB, hBM, hBc⟩ := exists_connected_side hh hg (hpair y (hrimK hy))
      (((hR₀.inter hR₂).sdiff hrest).mem_nhds
        ⟨⟨hKR₀ (hrimK hy), hDR₂ (Or.inr (hrimK hy))⟩, fun h => h.2 hy⟩)
    refine ⟨B, hB, hyB, fun x hx => ⟨hR₀O (hBM hx).1.1, (hBM hx).1.2⟩, fun x hx hxS hx0 => ?_⟩
    rcases hx0.lt_or_eq with hpos | h0
    swap
    · by_contra hxΔ
      exact (hBM hx).2 ⟨⟨(hO₀Z x (hR₀O (hBM hx).1.1)).2 h0.symm, hxS⟩,
        fun h => hxΔ (image_mono sphere_subset_closedBall h)⟩
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨y', hy'B, z, hz, rfl⟩ := mem_closure_iff.1
      (hG.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hw).le) B hB hyB
    obtain ⟨O₁, hO₁, hO₁e⟩ := WaldhausenSphere.exists_isOpen_inter_eq_image
      (hasPlaneCharts_wall hV hφ hreg) isOpen_ball (hG.continuousOn.mono ball_subset_closedBall)
      (hG.injOn.mono ball_subset_closedBall) (hGS.mono_left ball_subset_closedBall)
    by_contra hxΔ
    have hBS : ∀ u ∈ B ∩ {x | g x = 0 ∧ 0 < h x}, u ∈ S := fun u hu =>
      (hgS u (hBM hu.1).1.2).1 hu.2.1
    obtain ⟨u, hu, hu₁, hu₂⟩ := hBc O₁ Δᶜ hO₁ hG.isCompact_image.isClosed.isOpen_compl
      (fun u hu => by
        by_cases huΔ : u ∈ Δ
        · obtain ⟨a, ha, rfl⟩ := huΔ
          rcases (mem_closedBall_zero_iff.1 ha).lt_or_eq with h1 | h1
          · exact Or.inl (hO₁e.ge ⟨a, mem_ball_zero_iff.2 h1, rfl⟩).1
          · exact absurd (hhrim _ (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h1)))
              hu.2.2.ne'
        · exact Or.inr huΔ)
      ⟨G z, ⟨hy'B, (hgS _ (hBM hy'B).1.2).2 (hGS (ball_subset_closedBall hz)), hball z hz⟩,
        (hO₁e.ge (mem_image_of_mem G hz)).1⟩
      ⟨x, ⟨hx, (hgS x (hBM hx).1.2).2 hxS, hpos⟩, hxΔ⟩
    exact hu₂ (image_mono ball_subset_closedBall (hO₁e.le ⟨hu₁, hBS u hu⟩))
  choose! B hB hyB hBM hBΔ using hside
  obtain ⟨O₁, hO₁, hO₁e⟩ := WaldhausenSphere.exists_isOpen_inter_eq_image
    (hasPlaneCharts_wall hV hφ hreg) isOpen_ball (hG.continuousOn.mono ball_subset_closedBall)
    (hG.injOn.mono ball_subset_closedBall) (hGS.mono_left ball_subset_closedBall)
  set O := ((⋃ y ∈ G '' sphere 0 1, B y) ∪ O₁) ∩ (O₀ ∩ R₂ ∩ M)
  have hO : IsOpen O :=
    ((isOpen_biUnion hB).union hO₁).inter ((hO₀.inter hR₂).inter hM)
  have hOΔ : ∀ y ∈ O, g y = 0 → 0 ≤ h y → y ∈ Δ := fun y hy hy0 hyh => by
    have hyS := (hgS y hy.2.1.2).1 hy0
    rcases hy.1 with h1 | h1
    · obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 h1
      exact hBΔ w hw y hyw hyS hyh
    · exact image_mono ball_subset_closedBall (hO₁e.le ⟨h1, hyS⟩)
  have hΔO : Δ ⊆ O := fun y hy => by
    refine ⟨?_, ⟨hΔO₀ hy, hDR₂ (Or.inl hy)⟩, hGM hy⟩
    obtain ⟨z, hz, rfl⟩ := hy
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · exact Or.inr (hO₁e.ge ⟨z, mem_ball_zero_iff.2 h1, rfl⟩).1
    · have := mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h1)
      exact Or.inl (mem_biUnion this (hyB _ this))
  have hnonneg : ∀ y ∈ Δ, 0 ≤ h y := by
    rintro _ ⟨z, hz, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    exacts [(hball z (mem_ball_zero_iff.2 h1)).le,
      (hhrim _ (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h1))).ge]
  have hrim : ∀ z ∈ closedBall (0 : ℂ) 1, h (G z) = 0 ↔ ‖z‖ = 1 := fun z hz =>
    ⟨fun h0 => (mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun h1 =>
      (hball z (mem_ball_zero_iff.2 h1)).ne' h0,
      fun h1 => hhrim _ (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h1))⟩
  have hΔS : ∀ y ∈ Δ, g y = 0 := fun y hy => (hgS y (hDR₂ (Or.inl hy))).2 (hGS.image_subset hy)
  -- coordinates above a small height
  let ι := Complex.orthonormalBasisOneI.repr
  have hιm : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ι.symm p.1 ∈ closedBall (0 : ℂ) 1 := fun p =>
    mem_closedBall_zero_iff.2 ((ι.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 p.2))
  let F : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N := fun p => G (ι.symm p.1)
  have hFr : range F = {y | y ∈ O ∧ g y = 0 ∧ 0 ≤ h y} := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      have hy : F p ∈ Δ := mem_image_of_mem G (hιm p)
      exact ⟨hΔO hy, hΔS _ hy, hnonneg _ hy⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨z, hz, rfl⟩ := hOΔ y h1 h2 h3
      exact ⟨⟨ι z, mem_closedBall_zero_iff.2
        ((ι.norm_map z).trans_le (mem_closedBall_zero_iff.1 hz))⟩,
        congrArg G (ι.symm_apply_apply z)⟩
  have hFΔ : range F ⊆ Δ := fun y ⟨p, hp⟩ => hp ▸ mem_image_of_mem G (hιm p)
  have hvec : ∀ y ∈ range F, h y = 0 → y ∈ Z ∩ S := fun y hy h0 => by
    obtain ⟨h1, -, -⟩ := hFr.subset hy
    exact ⟨(hO₀Z y h1.2.1.1).2 h0, hGS.image_subset (hFΔ hy)⟩
  obtain ⟨ε₀, hε₀, hchart⟩ := exists_discChart hO hg.contMDiffOn hh.contMDiffOn
    (hG.continuousOn.comp_continuous (ι.symm.continuous.comp continuous_subtype_val) hιm)
    (fun a b hab => Subtype.ext (ι.symm.injective (hG.injOn (hιm a) (hιm b) hab))) hFr
    (fun p => (hrim _ (hιm p)).trans (by rw [ι.symm.norm_map]))
    (fun y hy => by
      obtain ⟨h1, h2, -⟩ := hFr.subset hy
      rw [(hgev y h1.2.1.2).mfderiv_eq]
      by_contra! hall
      exact hreg y (hR₂V h1.2.1.2) ((hgS y h1.2.1.2).1 h2).2 (ContinuousLinearMap.ext hall))
    (fun y hy h0 => by
      have hyR : y ∈ R₂ := hDR₂ (Or.inr (hvec y hy h0))
      obtain ⟨v, hv1, hv2⟩ := (surjective_mfderiv_pair_iff ((hh y).mdifferentiableAt (by simp))
        (hgd y hyR)).1 (hpair y (hvec y hy h0)) 0 1
      exact ⟨v, hv1, fun h' => one_ne_zero (α := ℝ) (hv2.symm.trans h')⟩)
    (fun y hy h0 => by
      by_contra! hall
      exact hhreg y (hvec y hy h0) (ContinuousLinearMap.ext hall))
    isOpen_univ fun _ _ _ => mem_univ _
  -- a flow lowering the height near the rim and keeping the wall
  obtain ⟨Φ, X, R, T, hΦ, hR, hrimR, hT, hΔT, hXh, hXg⟩ := exists_keeping hh hg
    hG.isCompact_image ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      (hG.continuousOn.mono sphere_subset_closedBall))
    fun y hy => hpair y (hrimK hy)
  have hc := hΦ.contMDiff.continuous
  obtain ⟨τ, T₀, hτ, hT₀, hΔT₀, hτO⟩ := exists_flow_tube hc hΦ.map_zero hG.isCompact_image
    (hT.inter hO) (subset_inter hΔT hΔO)
  obtain ⟨τ₁, T₁, hτ₁, hT₁, hrimT₁, hτR⟩ := exists_flow_tube hc hΦ.map_zero
    ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      (hG.continuousOn.mono sphere_subset_closedBall)) hR hrimR
  have hdeep : ∀ y ∈ Δ \ T₁, 0 < h y := by
    rintro _ ⟨⟨z, hz, rfl⟩, hy⟩
    exact hball z (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 =>
      hy (hrimT₁ (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h1)))))
  obtain ⟨c, hc0, hcle⟩ := (hG.isCompact_image.diff hT₁).exists_forall_le'
    hh.continuous.continuousOn hdeep
  obtain ⟨τ₂, T₂, hτ₂, -, hT₂, hτpos⟩ := exists_flow_tube hc hΦ.map_zero
    (hG.isCompact_image.diff hT₁) (isOpen_lt continuous_const hh.continuous) hdeep
  obtain ⟨ε, hε, hεlt⟩ :=
    exists_between (lt_min hε₀ (lt_min hτ (lt_min hτ₁ (lt_min hτ₂ hc0))))
  simp only [lt_min_iff] at hεlt
  obtain ⟨hεε₀, hετ, hετ₁, hετ₂, hεc⟩ := hεlt
  have habs : ∀ {a b s : ℝ}, a < b → 0 < a → s ∈ uIcc 0 a ∨ s ∈ uIcc 0 (-a) → |s| < b :=
    fun {a b s} hab ha hs => by
      rw [uIcc_of_le ha.le, uIcc_of_ge (neg_nonpos.2 ha.le), mem_Icc, mem_Icc] at hs
      rw [abs_lt]
      rcases hs with hs | hs <;> constructor <;> linarith [hs.1, hs.2]
  have hgflow : ∀ y ∈ T₀, ∀ s, s = ε ∨ s = -ε → g (Φ s y) = g y := fun y hy s hs => by
    rw [hΦ.apply_eq_add_mul hg (c := 0) fun r hr => hXg _ (hτO y hy r (habs hετ hε (by
      rcases hs with rfl | rfl
      exacts [Or.inl hr, Or.inr hr]))).1, zero_mul, add_zero]
  have hhflow : ∀ y ∈ T₁, ∀ s, s = ε ∨ s = -ε → h (Φ s y) = h y + s := fun y hy s hs => by
    rw [hΦ.apply_eq_add_mul hh (c := 1) fun r hr => hXh _ (hτR y hy r (habs hετ₁ hε (by
      rcases hs with rfl | rfl
      exacts [Or.inl hr, Or.inr hr]))), one_mul]
  have hεabs : |(-ε)| < τ ∧ |ε| < τ ∧ |(-ε)| < τ₂ := by
    rw [abs_neg, abs_of_pos hε]
    exact ⟨hετ, hετ, hετ₂⟩
  obtain ⟨j, e, -, hjr, hjeq, hjlt, -, hjd, hej, -, heg, hes, hes'⟩ := hchart ε hε hεε₀
  have hjΔ : ∀ z, j z ∈ Δ := fun z => by
    obtain ⟨h1, h2, h3⟩ := hjr.subset (mem_range_self z)
    exact hOΔ _ h1 h2 h3.le
  have hjT₁ : ∀ z, h (j z) = ε → j z ∈ T₁ := fun z hz =>
    by_contra fun h1 => absurd (hcle _ ⟨hjΔ z, h1⟩) (by rw [hz]; exact hεc.not_ge)
  let Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N :=
    ⟨⟨Φ (-ε), Φ ε, fun x => by rw [← hΦ.map_add, add_neg_cancel, hΦ.map_zero],
      fun x => by rw [← hΦ.map_add, neg_add_cancel, hΦ.map_zero]⟩,
      hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
      hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩
  set e₁ := e.restrOpen (e.source ∩ e ⁻¹' T₀) (e.isOpen_inter_preimage hT₀)
  set e₂ := e₁.transHomeomorph Ψ.toHomeomorph
  have he₂ : ∀ p, e₂ p = Φ (-ε) (e p) := fun p => rfl
  have hsrc : ∀ p ∈ e₂.source, p ∈ e.source ∧ e p ∈ T₀ := fun p hp => ⟨hp.1, hp.2.2⟩
  have hje : ∀ z : ℂ, ‖z‖ ≤ 1 → ((z, 0) : ℂ × ℝ) ∈ e.source ∧ e (z, 0) = j z := hej
  have hdisc : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ e₂.source := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    obtain ⟨h1, h2⟩ := hje z (mem_closedBall_zero_iff.1 hz)
    exact ⟨h1, h1, show e (z, 0) ∈ T₀ from h2.symm ▸ hΔT₀ (hjΔ z)⟩
  have hs₂ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e₂ e₂.source :=
    (Ψ.contMDiff.comp_contMDiffOn (hes.mono fun p hp => hp.1)).congr fun p _ => rfl
  have hs₂' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e₂.symm e₂.target :=
    (hes'.comp Ψ.symm.contMDiff.contMDiffOn fun y hy => hy.1).congr fun y _ => rfl
  have hh₂ : ∀ z, ‖z‖ = 1 → h (e₂ (z, 0)) = 0 := fun z hz => by
    rw [he₂, (hje z hz.le).2, hhflow _ (hjT₁ z ((hjeq z).2 hz)) _ (Or.inr rfl), (hjeq z).2 hz,
      add_neg_cancel]
  have hin₂ : ∀ z, ‖z‖ < 1 → 0 < h (e₂ (z, 0)) := fun z hz => by
    rw [he₂, (hje z hz.le).2]
    by_cases h1 : j z ∈ T₁
    · rw [hhflow _ h1 _ (Or.inr rfl)]
      linarith [(hjlt z).2 hz]
    · exact hτpos _ (hT₂ ⟨hjΔ z, h1⟩) _ hεabs.2.2
  have hne₂ : ∀ z, ‖z‖ = 1 → fderiv ℝ (fun w => h (e₂ (w, 0))) z ≠ 0 := fun z hz => by
    obtain ⟨hze, hzj⟩ := hje z hz.le
    have hcont : ContinuousAt (fun w => e (w, 0)) z :=
      ContinuousAt.comp (g := e) (e.continuousAt hze)
        (continuousAt_id.prodMk continuousAt_const)
    have hev : (fun w => h (e₂ (w, 0))) =ᶠ[𝓝 z] fun w => h (e (w, 0)) - ε := by
      filter_upwards [hcont.eventually_mem (hT₁.mem_nhds
        (hzj.symm ▸ hjT₁ z ((hjeq z).2 hz)))] with w hw
      rw [he₂, hhflow _ hw _ (Or.inr rfl), sub_eq_add_neg]
    rw [hev.fderiv_eq, fderiv_sub_const]
    intro h0
    refine hjd z hz ?_
    have hs : ContDiffAt ℝ ∞ (fun p => h (e p)) (z, (0 : ℝ)) := contMDiffAt_iff_contDiffAt.1
      ((hh _).comp _ (hes.contMDiffAt (e.open_source.mem_nhds hze)))
    have h1 : HasFDerivWithinAt (fun w => h (e (w, 0))) (0 : ℂ →L[ℝ] ℝ) (closedBall 0 1) z := by
      rw [← h0]
      exact ((hs.comp z (f := fun w : ℂ => (w, (0 : ℝ))) (contDiffAt_id.prodMk
        contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have huniq : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) z :=
      uniqueDiffOn_convex (convex_closedBall 0 1)
        (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) z
        (mem_closedBall_zero_iff.2 hz.le)
    by_contra hne
    have hdiff : DifferentiableAt ℝ (h ∘ j) z :=
      by_contra fun hn => hne (fderiv_zero_of_not_differentiableAt hn)
    exact hne (huniq.eq hdiff.hasFDerivAt.hasFDerivWithinAt (h1.congr
      (fun w hw => congrArg h (hje w (mem_closedBall_zero_iff.1 hw)).2.symm)
      (congrArg h hzj.symm)))
  obtain ⟨e₃, hs₃, hs₃', hdisc₃, hsides, hlevel, -, hrimeq⟩ :=
    exists_straightened_chart hh hs₂ hs₂' hdisc hin₂ hh₂ hne₂
  have htarget : ∀ p ∈ e₃.source,
      e₃ p ∈ O ∧ g (e₃ p) = (e₂.symm (e₃ p)).2 := fun p hp => by
    have hq := e₂.map_target (hlevel p hp).1
    set q := e₂.symm (e₃ p)
    have he : e₃ p = Φ (-ε) (e q) := (e₂.right_inv (hlevel p hp).1).symm
    obtain ⟨h1, h2⟩ := hsrc q hq
    rw [he]
    exact ⟨(hτO _ h2 _ hεabs.1).2, by rw [hgflow _ h2 _ (Or.inr rfl), heg q h1]⟩
  -- stretch the heights
  obtain ⟨δ, hδ, hδsrc⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_thickening_subset_open e₃.open_source hdisc₃
  let σ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun p => (p.1, δ / 10 * p.2), fun p => (p.1, p.2 / (δ / 10)),
      fun p => by simp [hδ.ne'], fun p => by simp [mul_div_cancel₀ _ (div_pos hδ
        (show (0 : ℝ) < 10 by norm_num)).ne']⟩,
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff,
      (contDiff_fst.prodMk (contDiff_snd.div_const _)).contMDiff⟩
  let κ : OpenPartialHomeomorph (ℂ × ℝ) N :=
    σ.toHomeomorph.toOpenPartialHomeomorph.trans e₃
  have hσ : ∀ p ∈ Alexander.cutBox (δ / 2), σ p ∈ e₃.source := fun p hp => hδsrc <| by
    obtain ⟨hp1, hp2, hp3⟩ := hp
    rw [mem_closedBall_zero_iff] at hp1
    set n : ℝ := max 1 ‖p.1‖
    have hn : 0 < n := lt_max_of_lt_left one_pos
    refine mem_thickening_iff.2 ⟨(n⁻¹ • p.1, 0), ⟨?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
        inv_mul_le_one₀ hn]
      exact le_max_right _ _
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · show dist p.1 (n⁻¹ • p.1) < δ
      rw [dist_eq_norm, show p.1 - n⁻¹ • p.1 = (1 - n⁻¹) • p.1 by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (le_max_left _ _))),
        sub_mul, one_mul]
      rcases le_total ‖p.1‖ 1 with h1 | h1
      · simp [max_eq_left h1, hδ]
      · simp only [max_eq_right h1]
        rw [inv_mul_cancel₀ (by linarith)]
        linarith
    · show dist (δ / 10 * p.2) 0 < δ
      rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have : |p.2| ≤ 5 := abs_le.2 ⟨by linarith, hp3⟩
      nlinarith
  have hbox : Alexander.cutBox (δ / 2) ⊆ κ.source := fun p hp => ⟨mem_univ _, hσ p hp⟩
  refine ⟨κ, δ / 2, half_pos hδ, ?_, ?_, hbox, ?_, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · exact (hs₃.comp σ.contDiff.contMDiff.contMDiffOn fun p hp => hp.2).congr fun p _ => rfl
  · exact (σ.symm.contDiff.contMDiff.comp_contMDiffOn
      (hs₃'.mono fun y hy => hy.1)).congr fun p _ => rfl
  · rintro _ ⟨p, hp, rfl⟩
    exact (htarget _ (hσ p hp)).1.2.2
  · exact (hO₀Z _ (htarget _ (hσ p hp)).1.2.1.1).trans (hsides _ (hσ p hp)).2
  · obtain ⟨h1, h2⟩ := htarget _ (hσ p hp)
    refine ((hgS _ h1.2.1.2).symm.trans ?_)
    show g (e₃ (σ p)) = 0 ↔ _
    rw [h2, (hlevel _ (hσ p hp)).2]
    exact mul_eq_zero_iff_left (div_pos hδ (by norm_num)).ne'
  · have hκ : κ '' Alexander.cylinder {0} = (fun z => e₃ (z, 0)) '' sphere 0 1 := by
      ext y
      constructor
      · rintro ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
        exact ⟨z, mem_sphere_zero_iff_norm.2 hz,
          congrArg e₃ (Prod.ext rfl (mul_zero (δ / 10)).symm)⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(z, 0), ⟨mem_sphere_zero_iff_norm.1 hz, rfl⟩,
          congrArg e₃ (Prod.ext rfl (mul_zero (δ / 10)))⟩
    rw [hκ, hrimeq]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz1 := mem_sphere_zero_iff_norm.1 hz
      show e₂ (z, 0) ∈ _
      have h0 := hh₂ z hz1
      rw [he₂, (hje z hz1.le).2] at h0 ⊢
      have hmem := hΔT₀ (hjΔ z)
      obtain ⟨w, hw, hwe⟩ := hOΔ _ (hτO _ hmem _ hεabs.1).2
        (by rw [hgflow _ hmem _ (Or.inr rfl)]; exact hΔS _ (hjΔ z)) h0.ge
      exact ⟨w, mem_sphere_zero_iff_norm.2 ((hrim w hw).1 (by rw [hwe]; exact h0)), hwe⟩
    · intro hy
      have hyΔ : y ∈ Δ := image_mono sphere_subset_closedBall hy
      have hh0 : h (Φ ε y) = ε := by
        rw [hhflow _ (hrimT₁ hy) _ (Or.inl rfl), hhrim y hy, zero_add]
      obtain ⟨z, hz⟩ : Φ ε y ∈ range j := hjr.superset ⟨(hτO _ (hΔT₀ hyΔ) _ hεabs.2.1).2,
        by rw [hgflow _ (hΔT₀ hyΔ) _ (Or.inl rfl)]; exact hΔS y hyΔ, by rw [hh0]; exact hε⟩
      have hz1 : ‖z‖ = 1 := (hjeq z).1 (by rw [hz, hh0])
      refine ⟨z, mem_sphere_zero_iff_norm.2 hz1, ?_⟩
      show e₂ (z, 0) = y
      rw [he₂, (hje z hz1.le).2, hz, ← hΦ.map_add, neg_add_cancel, hΦ.map_zero]

end CassonGordon
