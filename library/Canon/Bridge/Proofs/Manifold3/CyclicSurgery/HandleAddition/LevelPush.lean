/-
Part of a regular level may be removed from its side.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.MovingDisc
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# Removing part of a regular level

A compact set of the side of a regular level is pushed off a closed part of the level by finitely
many moves in charts that have the function as a coordinate.  So the side without that part has the
same loops up to homotopy, and stays path connected.

## Main results

* `CyclicSurgery.injective_map_diff_level`
* `CyclicSurgery.isPathConnected_diff_level`
-/

noncomputable section

open Set Metric Function Topology Canon
open scoped Manifold ContDiff unitInterval

namespace CyclicSurgery

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {V : Set N} {h : N → ℝ}

/-- A move near a point of the level that lifts it off the level. -/
theorem exists_lift_near (hV : IsOpen V) (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h V)
    (hreg : ∀ y ∈ V, h y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0)
    {x : {y // y ∈ V ∧ 0 ≤ h y}} (hx : h x = 0) :
    ∃ (O : Set {y // y ∈ V ∧ 0 ≤ h y})
      (φ : C(I × {y // y ∈ V ∧ 0 ≤ h y}, {y // y ∈ V ∧ 0 ≤ h y})), O ∈ 𝓝 x ∧
      (∀ y, φ (0, y) = y) ∧ (∀ s y, φ (s, y) = y ∨ 0 < h (φ (s, y))) ∧
      ∀ y ∈ O, 0 < h (φ (1, y)) := by
  classical
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v ≠ (0 : ℝ) := by
    by_contra! hall
    exact hreg x x.2.1 hx (ContinuousLinearMap.ext hall)
  obtain ⟨e, -, hxe, heV, he⟩ := exists_levelChart hV (contMDiffOn_spaceHalfCharts hh) x.2.1
    ⟨_, fun hb => absurd hb (by simp [boundary_halfSpaceChartedSpace (𝓡 3)
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))]),
      fun h' => hv ((mfderiv_spaceHalfCharts_apply hV hh x.2.1 v).trans h')⟩
  let c := (e x).val
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z : EuclideanHalfSpace 3, dist z.val c ≤ r → z ∈ e.target := by
    obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1 e.open_target
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hW.mem_nhds (hWeq.superset (e.map_source hxe)))
    exact ⟨r, hr, fun z hz => hWeq.subset (hsub hz : z.val ∈ W)⟩
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hu : ‖u‖ = 1 := by simp [u]
  let b : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => r / 2 * max 0 (1 - dist z c / (r / 2))
  have hb0 : ∀ z, 0 ≤ b z := fun z => by positivity
  have hble : ∀ z, b z ≤ r / 2 := fun z => by
    refine (mul_le_mul_of_nonneg_left (max_le zero_le_one ?_) (by positivity)).trans_eq (mul_one _)
    linarith [show 0 ≤ dist z c / (r / 2) by positivity]
  have hbout : ∀ z, r / 2 ≤ dist z c → b z = 0 := fun z hz => by
    have : 1 - dist z c / (r / 2) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul]; exact hz
    simp [b, max_eq_left this]
  let mv : I → EuclideanHalfSpace 3 → EuclideanHalfSpace 3 := fun s z =>
    ⟨z.val + ((s : ℝ) * b z.val) • u, by simp [u]; exact z.2⟩
  have hmv : ∀ s z, z ∈ e.target → mv s z ∈ e.target := fun s z hz => by
    by_cases hz' : r / 2 ≤ dist z.val c
    · rw [show mv s z = z from Subtype.ext (by simp [mv, hbout _ hz'])]
      exact hz
    refine hball _ ((dist_triangle (z.val + ((s : ℝ) * b z.val) • u) z.val c).trans ?_)
    have h1 : dist (z.val + ((s : ℝ) * b z.val) • u) z.val ≤ r / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (mul_nonneg s.2.1 (hb0 _))]
      exact (mul_le_of_le_one_left (hb0 _) s.2.2).trans (hble _)
    linarith [not_le.1 hz']
  have h2 : ∀ s z, (mv s z).val 2 = z.val 2 + (s : ℝ) * b z.val := fun s z => by simp [mv, u]
  let F : I × N → N := fun p => if p.2 ∈ e.source then e.symm (mv p.1 (e p.2)) else p.2
  have hF : ∀ s y, y ∈ e.source →
      F (s, y) ∈ e.source ∧ h (F (s, y)) = h y + (s : ℝ) * b (e y).val := fun s y hy => by
    have ht := hmv s _ (e.map_source hy)
    simp only [F, if_pos hy]
    refine ⟨e.map_target ht, ?_⟩
    rw [← he _ (e.map_target ht), e.right_inv ht, h2, he y hy]
  let K : Set N := e.symm '' (Subtype.val ⁻¹' closedBall c (r / 2))
  have hK : IsClosed K := by
    refine (IsCompact.image_of_continuousOn ?_ (e.continuousOn_symm.mono fun z hz =>
      hball z (le_trans (mem_closedBall.1 hz) (by linarith)))).isClosed
    exact IsClosedEmbedding.subtypeVal
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)) |>.isCompact_preimage
      (isCompact_closedBall c (r / 2))
  have hout : ∀ s y, y ∉ K → F (s, y) = y := fun s y hy => by
    by_cases hye : y ∈ e.source
    · have hd : r / 2 ≤ dist (e y).val c := by
        by_contra! hlt
        exact hy ⟨e y, mem_closedBall.2 hlt.le, e.left_inv hye⟩
      simp only [F, if_pos hye]
      rw [show mv s (e y) = e y from Subtype.ext (by simp [mv, hbout _ hd]), e.left_inv hye]
    · simp [F, hye]
  have hmvc : Continuous fun p : I × EuclideanHalfSpace 3 => mv p.1 p.2 :=
    Continuous.subtype_mk (by fun_prop) _
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun ⟨s, y⟩ => ?_
    by_cases hye : y ∈ e.source
    · have hin : ContinuousOn (fun p : I × N => e.symm (mv p.1 (e p.2))) (univ ×ˢ e.source) :=
        e.continuousOn_symm.comp (hmvc.comp_continuousOn (continuousOn_fst.prodMk
          (e.continuousOn.comp continuousOn_snd fun p hp => hp.2)))
          fun p hp => hmv p.1 _ (e.map_source hp.2)
      refine (hin.continuousAt ((isOpen_univ.prod e.open_source).mem_nhds ⟨trivial, hye⟩)).congr ?_
      filter_upwards [(isOpen_univ.prod e.open_source).mem_nhds
        (show (s, y) ∈ univ ×ˢ e.source from ⟨trivial, hye⟩)] with p hp
      simp [F, hp.2]
    · refine continuousAt_snd.congr ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds (x := (s, y))
        fun ⟨z, hz, hzy⟩ => hye ((show e.symm z = y from hzy) ▸ e.map_target
          (hball z (le_trans (mem_closedBall.1 hz) (by linarith))))] with p hp
      exact (hout p.1 p.2 hp).symm
  have hFX : ∀ s (y : {y // y ∈ V ∧ 0 ≤ h y}), F (s, y) ∈ V ∧ 0 ≤ h (F (s, y)) := fun s y => by
    by_cases hy : (y : N) ∈ e.source
    · refine ⟨heV (hF s _ hy).1, ?_⟩
      rw [(hF s _ hy).2]
      exact add_nonneg y.2.2 (mul_nonneg s.2.1 (hb0 _))
    · simpa [F, hy] using y.2
  refine ⟨Subtype.val ⁻¹' (e.source ∩ e ⁻¹' (Subtype.val ⁻¹' ball c (r / 2))),
    ⟨fun p => ⟨F (p.1, p.2), hFX p.1 p.2⟩, by fun_prop⟩, ?_, fun y => Subtype.ext ?_,
    fun s y => ?_, fun y hy => ?_⟩
  · exact ((e.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)).preimage
      continuous_subtype_val).mem_nhds ⟨hxe, mem_ball_self (by linarith)⟩
  · show F (0, (y : N)) = y
    by_cases hy : (y : N) ∈ e.source
    · simp only [F, if_pos hy]
      rw [show mv 0 (e (y : N)) = e y from Subtype.ext (by simp [mv]), e.left_inv hy]
    · simp [F, hy]
  · by_cases hy : (y : N) ∈ e.source
    · rcases (mul_nonneg s.2.1 (hb0 (e (y : N)).val)).lt_or_eq with hpos | hzero
      · exact .inr (show 0 < h (F (s, (y : N))) by rw [(hF s _ hy).2]; linarith [y.2.2])
      · refine .inl (Subtype.ext (show F (s, (y : N)) = y from ?_))
        simp only [F, if_pos hy]
        rw [show mv s (e (y : N)) = e y from Subtype.ext (by simp [mv, ← hzero]), e.left_inv hy]
    · exact .inl (Subtype.ext (show F (s, (y : N)) = y by simp [F, hy]))
  · show 0 < h (F (1, (y : N)))
    rw [(hF 1 _ hy.1).2, Icc.coe_one, one_mul]
    have hlt : dist (e (y : N)).val c / (r / 2) < 1 := by
      rw [div_lt_one (by positivity)]; exact hy.2
    have hpos : 0 < b (e (y : N)).val :=
      mul_pos (by positivity) (lt_max_of_lt_right (by linarith))
    linarith [y.2.2]

variable (hV : IsOpen V) (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h V)
  (hreg : ∀ y ∈ V, h y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) {Z : Set N}
  (hZ : ∀ y ∈ Z, h y = 0)
include hV hh hreg hZ

/-- A compact set is pushed off the part of the level, in moves that keep what is off it. -/
theorem exists_push_level {K : Set {y // y ∈ V ∧ 0 ≤ h y}} (hK : IsCompact K) :
    ∃ Φ : C(I × {y // y ∈ V ∧ 0 ≤ h y}, {y // y ∈ V ∧ 0 ≤ h y}),
      (∀ y, Φ (0, y) = y) ∧
      (∀ s (y : {y // y ∈ V ∧ 0 ≤ h y}), (y : N) ∉ Z → (Φ (s, y) : N) ∉ Z) ∧
      ∀ y ∈ K, (Φ (1, y) : N) ∉ Z := by
  classical
  suffices h' : ∃ Φ : C(I × {y // y ∈ V ∧ 0 ≤ h y}, {y // y ∈ V ∧ 0 ≤ h y}),
      (∀ y, Φ (0, y) = y) ∧ (∀ s y, Φ (s, y) = y ∨ (Φ (s, y) : N) ∉ Z) ∧
      ∀ y ∈ K, (Φ (1, y) : N) ∉ Z by
    obtain ⟨Φ, h0, h1, h2⟩ := h'
    exact ⟨Φ, h0, fun s y hy => (h1 s y).elim (fun e => by rwa [e]) id, h2⟩
  refine hK.induction_on ⟨⟨Prod.snd, continuous_snd⟩, fun y => rfl, fun _ _ => .inl rfl, by simp⟩
    (fun A B hAB ⟨Φ, h0, h1, h2⟩ => ⟨Φ, h0, h1, fun y hy => h2 y (hAB hy)⟩) ?_ ?_
  · rintro A B ⟨Φ, h0, h1, h2⟩ ⟨Ψ, g0, g1, g2⟩
    refine ⟨⟨fun p => Ψ (p.1, Φ p), by fun_prop⟩, fun y => (g0 _).trans (h0 y), fun s y => ?_,
      fun y hy => ?_⟩
    · show Ψ (s, Φ (s, y)) = y ∨ (Ψ (s, Φ (s, y)) : N) ∉ Z
      rcases g1 s (Φ (s, y)) with e | e
      · rw [e]; exact h1 s y
      · exact .inr e
    · show (Ψ (1, Φ (1, y)) : N) ∉ Z
      rcases g1 1 (Φ (1, y)) with e | e
      · rcases hy with hy | hy
        · rw [e]; exact h2 y hy
        · rcases h1 1 y with e' | e'
          · rw [e']; exact g2 y hy
          · rw [e]; exact e'
      · exact e
  · intro y _
    by_cases hy : h (y : N) = 0
    · obtain ⟨O, φ, hO, h0, h1, h2⟩ := exists_lift_near hV hh hreg hy
      exact ⟨O, mem_nhdsWithin_of_mem_nhds hO, φ, h0,
        fun s z => (h1 s z).imp id fun hp hz => hp.ne' (hZ _ hz),
        fun z hz hzZ => (h2 z hz).ne' (hZ _ hzZ)⟩
    · refine ⟨{z | h (z : N) ≠ 0}, mem_nhdsWithin_of_mem_nhds ?_, ⟨Prod.snd, continuous_snd⟩,
        fun _ => rfl, fun _ _ => .inl rfl, fun z hz hzZ => hz (hZ _ hzZ)⟩
      exact (hh.continuousOn.comp_continuous continuous_subtype_val fun z => z.2.1).continuousAt
        |>.preimage_mem_nhds (isOpen_ne.mem_nhds hy)

/-- The inclusion of the side without part of the level. -/
theorem injective_map_diff_level
    (x : {y // y ∈ V \ Z ∧ 0 ≤ h y}) :
    Injective (FundamentalGroup.map
      (⟨fun y => ⟨y, y.2.1.1, y.2.2⟩, by fun_prop⟩ :
        C({y // y ∈ V \ Z ∧ 0 ≤ h y}, {y // y ∈ V ∧ 0 ≤ h y})) x) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  let i : C({y // y ∈ V \ Z ∧ 0 ≤ h y}, {y // y ∈ V ∧ 0 ≤ h y}) :=
    ⟨fun y => ⟨y, y.2.1.1, y.2.2⟩, by fun_prop⟩
  induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
  have hnull : (l.map i.continuous).Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1 hg
  obtain ⟨y₀, ⟨H⟩⟩ := (nullhomotopic_circleCurve hnull : _)
  obtain ⟨Φ, h0, h1, h2⟩ := exists_push_level hV hh hreg hZ
    (isCompact_range H.continuous_toFun)
  let j : C(Circle, {y // y ∈ V \ Z ∧ 0 ≤ h y}) :=
    ⟨fun z => ⟨Φ (1, i (l.circleCurve z)),
      ⟨(Φ _).2.1, h1 1 _ (l.circleCurve z).2.1.2⟩, (Φ _).2.2⟩, by fun_prop⟩
  have h3 : l.circleCurve.Homotopic j := ⟨
    { toFun := fun p => ⟨Φ (p.1, i (l.circleCurve p.2)),
        ⟨(Φ _).2.1, h1 p.1 _ (l.circleCurve p.2).2.1.2⟩, (Φ _).2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (show (Φ (0, i (l.circleCurve z)) : N) = _ by
        rw [h0]; rfl)
      map_one_left := fun z => rfl }⟩
  have hcomp : ∀ z, H (0, z) = i (l.circleCurve z) := fun z => by
    rw [H.apply_zero, ← comp_circleCurve_eq]; rfl
  have h4 : j.Homotopic (ContinuousMap.const Circle
      ⟨Φ (1, y₀), ⟨(Φ _).2.1, h2 _ ⟨(1, 1), H.apply_one 1⟩⟩, (Φ _).2.2⟩) := ⟨
    { toFun := fun p => ⟨Φ (1, H p), ⟨(Φ _).2.1, h2 _ (mem_range_self p)⟩, (Φ _).2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (congrArg (fun w => (Φ (1, w) : N)) (hcomp z))
      map_one_left := fun z => Subtype.ext (congrArg (fun w => (Φ (1, w) : N)) (H.apply_one z)) }⟩
  exact Path.Homotopic.Quotient.eq.2
    (homotopic_refl_of_nullhomotopic_circleCurve ⟨_, h3.trans h4⟩)

/-- The side without part of the level is path connected. -/
theorem isPathConnected_diff_level (hc : IsPathConnected {y | y ∈ V ∧ 0 ≤ h y})
    (hne : {y | y ∈ V \ Z ∧ 0 ≤ h y}.Nonempty) :
    IsPathConnected {y | y ∈ V \ Z ∧ 0 ≤ h y} := by
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, ha, fun {b} hb => ?_⟩
  obtain ⟨γ, hγ⟩ := hc.joinedIn a ⟨ha.1.1, ha.2⟩ b ⟨hb.1.1, hb.2⟩
  let γ' : C(I, {y // y ∈ V ∧ 0 ≤ h y}) := ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩
  obtain ⟨Φ, h0, h1, h2⟩ := exists_push_level hV hh hreg hZ (isCompact_range γ'.continuous)
  have hmove : ∀ y : {y // y ∈ V ∧ 0 ≤ h y}, (y : N) ∉ Z →
      JoinedIn {y | y ∈ V \ Z ∧ 0 ≤ h y} (y : N) (Φ (1, y)) := fun y hy =>
    ⟨⟨⟨fun s => (Φ (s, y) : N), by fun_prop⟩, congrArg Subtype.val (h0 y), rfl⟩,
      fun s => ⟨⟨(Φ _).2.1, h1 s y hy⟩, (Φ _).2.2⟩⟩
  have hmid : JoinedIn {y | y ∈ V \ Z ∧ 0 ≤ h y} (Φ (1, γ' 0) : N) (Φ (1, γ' 1)) :=
    ⟨⟨⟨fun t => (Φ (1, γ' t) : N), by fun_prop⟩, rfl, rfl⟩,
      fun t => ⟨⟨(Φ _).2.1, h2 _ (mem_range_self t)⟩, (Φ _).2.2⟩⟩
  have e0 : γ' 0 = ⟨a, ha.1.1, ha.2⟩ := Subtype.ext γ.source
  have e1 : γ' 1 = ⟨b, hb.1.1, hb.2⟩ := Subtype.ext γ.target
  rw [e0, e1] at hmid
  exact ((hmove _ ha.1.2).trans hmid).trans (hmove ⟨b, hb.1.1, hb.2⟩ hb.1.2).symm

end CyclicSurgery

end
