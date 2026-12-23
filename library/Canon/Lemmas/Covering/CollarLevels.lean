/-
Lifts of collar steps and separation, and subsets carrying the fundamental group.
-/
import Canon.Lemmas.Covering.LineStep

/-!
# Lifts of collar steps, and preimages in universal covers

A real lift of the step of a collar, less the jump at the middle, is locally constant off the
middle, so the middle separates points where the lift differs. Real functions of compact support on a covering are summed over the fibres. A
connected subset carrying the fundamental group has a simply connected preimage in a simply
connected covering.

## Main results

* `CrossingLine.exists_separation_of_lift`: points off the collar where a lift of the step
  differs are separated by the middle of the collar.
* `CrossingLine.exists_jump_function`: a lift of the step gives a locally constant function
  off the middle that grows by one across it.
* `IsCoveringMap.continuous_finsum_fiber`: the sum over the fibres of a compactly supported
  continuous function is continuous.
* `IsCoveringMap.simplyConnectedSpace_preimage_of_bijective`: the preimage of a subset carrying
  the fundamental group in a simply connected covering is simply connected.
-/

noncomputable section

open Set Function Topology Filter
open scoped Real unitInterval

namespace CrossingLine

variable {S Y : Type*} [TopologicalSpace S] [CompactSpace S]
  [TopologicalSpace Y] [T2Space Y] {c : S × Ioo (-1 : ℝ) 1 → Y} (hc : IsOpenEmbedding c)
  {ρ : C(ℝ, ℝ)} (h0 : ∀ t ≤ -(1 / 2 : ℝ), ρ t = 0) (h1 : ∀ t ≥ (1 / 2 : ℝ), ρ t = 1)
  {w : C(Y, ℝ)} (hw : ∀ z, Circle.exp (w (c z)) = Circle.exp (2 * π * ρ z.2))
  (hw' : ∀ y ∉ range c, Circle.exp (w y) = 1)

include hc h0 h1 hw hw' in
/-- **The jump function of a lift of a collar step**: locally constant off the middle of the
collar, it grows by one across the middle, and off the collar it is the lift over `2 π`. -/
theorem exists_jump_function :
    ∃ k : Y → ℤ, (∀ y ∉ c '' {z | (z.2 : ℝ) = 0}, ∀ᶠ u in 𝓝 y, k u = k y) ∧
      (∀ s : S, ∀ᶠ z in 𝓝 (s, (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1)),
        k (c z) = k (c (s, ⟨0, by norm_num⟩)) + if (0 : ℝ) < z.2 then 1 else 0) ∧
      ∀ y ∉ c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}, w y = 2 * π * k y := by
  classical
  set Z := c '' {z | (z.2 : ℝ) = 0}
  set K := c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}
  let jump : S × Ioo (-1 : ℝ) 1 → ℝ := fun z =>
    2 * π * (ρ z.2 - if (0 : ℝ) < z.2 then 1 else 0)
  let v : Y → ℝ := fun y => w y - extend c jump 0 y
  have hvc : ∀ z, v (c z) = w (c z) - jump z := fun z => by
    show w (c z) - _ = _
    rw [hc.injective.extend_apply]
  have hoff : ∀ y ∉ K, v y = w y := fun y hy => by
    show w y - _ = w y
    rw [sub_eq_self]
    by_cases h : ∃ z, c z = y
    · obtain ⟨z, rfl⟩ := h
      rw [hc.injective.extend_apply]
      have hz : (1 / 2 : ℝ) < z.2 ∨ (z.2 : ℝ) < -(1 / 2) := by
        by_contra h
        push Not at h
        exact hy ⟨z, ⟨h.2, h.1⟩, rfl⟩
      rcases hz with hz | hz
      · simp [jump, h1 _ hz.le, show (0 : ℝ) < z.2 by linarith]
      · simp [jump, h0 _ hz.le, show ¬ (0 : ℝ) < z.2 by linarith]
    · exact extend_apply' _ _ _ h
  have hexp : ∀ y, ∃ k : ℤ, v y = k * (2 * π) := fun y => Circle.exp_eq_one.1 <| by
    by_cases hy : y ∈ range c
    · obtain ⟨z, rfl⟩ := hy
      rw [hvc, Circle.exp_sub, hw]
      by_cases h : (0 : ℝ) < z.2
      · simp [jump, h, mul_sub, Circle.exp_sub]
      · simp [jump, h]
    · rw [hoff y fun h => hy (image_subset_range _ _ h), hw' y hy]
  choose k hk using hexp
  have hclose : ∀ {u y}, |v u - v y| < 2 * π → k u = k y := fun {u y} h => by
    rw [hk, hk, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos,
      mul_lt_iff_lt_one_left Real.two_pi_pos] at h
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h))
  have hcont : ∀ y ∉ Z, ContinuousAt v y := fun y hy => by
    by_cases hyc : y ∈ range c
    · obtain ⟨z, rfl⟩ := hyc
      refine hc.continuousAt_iff.1 ?_
      rw [show v ∘ c = fun z => w (c z) - jump z from funext hvc]
      refine ((w.continuous.comp hc.continuous).continuousAt).sub ?_
      have hz : (z.2 : ℝ) ≠ 0 := fun h => hy ⟨z, h, rfl⟩
      have hval : Continuous fun u : S × Ioo (-1 : ℝ) 1 => (u.2 : ℝ) := by fun_prop
      rcases lt_or_gt_of_ne hz with hz | hz
      · refine ContinuousAt.congr (f := fun u : S × Ioo (-1 : ℝ) 1 => 2 * π * (ρ u.2 - 0))
          (by fun_prop) ?_
        filter_upwards [hval.continuousAt.eventually_lt continuousAt_const hz] with u hu
        simp [jump, not_lt.2 hu.le]
      · refine ContinuousAt.congr (f := fun u : S × Ioo (-1 : ℝ) 1 => 2 * π * (ρ u.2 - 1))
          (by fun_prop) ?_
        filter_upwards [continuousAt_const.eventually_lt hval.continuousAt hz] with u hu
        simp [jump, hu]
    · have hK : IsClosed K := (isCompact_core hc.continuous).isClosed
      exact w.continuous.continuousAt.congr (eventually_of_mem
        (hK.isOpen_compl.mem_nhds fun h => hyc (image_subset_range _ _ h))
        fun u hu => (hoff u hu).symm)
  refine ⟨k, fun y hy => ?_, fun s => ?_, fun y hy => ?_⟩
  · filter_upwards [(hcont y hy).eventually (Metric.ball_mem_nhds _ Real.two_pi_pos)] with u hu
    exact hclose hu
  · -- across the middle the lift follows the step
    let z₀ : S × Ioo (-1 : ℝ) 1 := (s, ⟨0, by norm_num⟩)
    have hd : Continuous fun z : S × Ioo (-1 : ℝ) 1 => w (c z) - 2 * π * ρ z.2 :=
      (w.continuous.comp hc.continuous).sub (by fun_prop)
    filter_upwards [hd.continuousAt.eventually
      (Metric.ball_mem_nhds _ Real.two_pi_pos : _ ∈ 𝓝 (w (c z₀) - 2 * π * ρ z₀.2))] with z hz
    have hz' : |w (c z) - 2 * π * ρ z.2 - (w (c z₀) - 2 * π * ρ z₀.2)| < 2 * π := hz
    have e₀ : w (c z₀) - 2 * π * ρ z₀.2 = k (c z₀) * (2 * π) := by
      rw [← hk, hvc]; simp [jump, z₀]
    have e : w (c z) - 2 * π * ρ z.2 =
        (k (c z) - (if (0 : ℝ) < z.2 then 1 else 0 : ℤ) : ℤ) * (2 * π) := by
      rw [Int.cast_sub, sub_mul, ← hk, hvc]
      split_ifs with h <;> simp [jump, h] <;> ring
    rw [e, e₀, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos,
      mul_lt_iff_lt_one_left Real.two_pi_pos] at hz'
    have := sub_eq_zero.1 (Int.abs_lt_one_iff.1
      (show |k (c z) - (if (0 : ℝ) < z.2 then 1 else 0 : ℤ) - k (c z₀)| < 1 by
        exact_mod_cast hz'))
    linarith
  · rw [← hoff y hy, hk]
    ring

include hc h0 h1 hw hw' in
/-- **The middle of a collar separates the points off the collar where a lift of its step has
distinct values.** -/
theorem exists_separation_of_lift {y₀ : Y}
    (hy₀ : y₀ ∉ c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}) :
    ∃ A B : Set Y, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      A ∪ B = (c '' {z | (z.2 : ℝ) = 0})ᶜ ∧
      (∀ y, y ∉ c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} →
        (w y = w y₀ → y ∈ A) ∧ (w y ≠ w y₀ → y ∈ B)) := by
  classical
  obtain ⟨k, hloc, -, hw₀⟩ := exists_jump_function hc h0 h1 hw hw'
  set Z := c '' {z | (z.2 : ℝ) = 0}
  have hZ : IsClosed Z := by
    refine (IsCompact.image ?_ hc.continuous).isClosed
    have he : {z : S × Ioo (-1 : ℝ) 1 | (z.2 : ℝ) = 0} = univ ×ˢ {⟨0, by norm_num⟩} := by
      ext z; simp [Subtype.ext_iff]
    rw [he]
    exact isCompact_univ.prod isCompact_singleton
  have hopen : ∀ P : ℤ → Prop, IsOpen {y | y ∉ Z ∧ P (k y)} := fun P => isOpen_iff_mem_nhds.2
    fun y ⟨hy, hP⟩ => by
      filter_upwards [hZ.isOpen_compl.mem_nhds hy, hloc y hy] with u hu hu'
      exact ⟨hu, hu'.symm ▸ hP⟩
  refine ⟨{y | y ∉ Z ∧ k y = k y₀}, {y | y ∉ Z ∧ k y ≠ k y₀}, hopen (· = k y₀), hopen (· ≠ k y₀),
    disjoint_left.2 fun y hy hy' => hy'.2 hy.2, ?_, fun y hy => ?_⟩
  · ext y
    by_cases h : k y = k y₀ <;> simp [h]
  · have hyZ : y ∉ Z := fun ⟨z, hz, he⟩ => hy ⟨z, by
      show (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
      rw [show (z.2 : ℝ) = 0 from hz]; norm_num, he⟩
    rw [hw₀ y hy, hw₀ y₀ hy₀]
    exact ⟨fun h => ⟨hyZ, by exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h⟩,
      fun h => ⟨hyZ, fun e => h (by rw [e])⟩⟩

end CrossingLine

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **The sum over the fibres of a continuous function of compact support is continuous.** -/
theorem continuous_finsum_fiber [T2Space E] [T2Space X] (hp : IsCoveringMap p) {f : E → ℝ}
    (hf : Continuous f) {K : Set E} (hK : IsCompact K) (hfK : ∀ a ∉ K, f a = 0) :
    Continuous fun x => ∑ᶠ a ∈ p ⁻¹' {x}, f a := by
  classical
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hfin : (p ⁻¹' {x} ∩ K).Finite := by
    have hc := hK.inter_left (isClosed_singleton.preimage hp.continuous : IsClosed (p ⁻¹' {x}))
    exact hc.finite ((show IsDiscrete (p ⁻¹' {x}) from ⟨(hp x).1⟩).mono inter_subset_left)
  choose φ hφ hpφ using fun a => hp.isLocalHomeomorph a
  obtain ⟨O, hO, hOd⟩ := hfin.t2_separation
  set U : E → Set E := fun a => (φ a).source ∩ O a
  have hU : ∀ a, IsOpen (U a) ∧ a ∈ U a := fun a =>
    ⟨(φ a).open_source.inter (hO a).2, hφ a, (hO a).1⟩
  have hrest : IsClosed (p '' (K \ ⋃ a ∈ hfin.toFinset, U a)) :=
    ((hK.diff (isOpen_biUnion fun a _ => (hU a).1)).image hp.continuous).isClosed
  have hnhd : ∀ᶠ y in 𝓝 x, (y ∉ p '' (K \ ⋃ a ∈ hfin.toFinset, U a)) ∧
      ∀ a ∈ hfin.toFinset, y ∈ (φ a).target ∧ (φ a).symm y ∈ U a := by
    refine (hrest.isOpen_compl.eventually_mem ?_).and ((hfin.toFinset.eventually_all).2
      fun a ha => ?_)
    · rintro ⟨b, ⟨hbK, hbU⟩, hbx⟩
      exact hbU (mem_biUnion (hfin.mem_toFinset.2 ⟨hbx, hbK⟩) (hU b).2)
    · have hx : φ a a = x := (congrFun (hpφ a) a).symm.trans (hfin.mem_toFinset.1 ha).1
      have hxt : x ∈ (φ a).target := hx ▸ (φ a).map_source (hφ a)
      refine ((φ a).open_target.eventually_mem hxt).and ?_
      refine ((φ a).continuousAt_symm hxt).preimage_mem_nhds ((hU a).1.mem_nhds ?_)
      rw [← hx, (φ a).left_inv (hφ a)]
      exact (hU a).2
  have heq : (fun y => ∑ a ∈ hfin.toFinset, f ((φ a).symm y)) =ᶠ[𝓝 x]
      fun y => ∑ᶠ b ∈ p ⁻¹' {y}, f b := by
    filter_upwards [hnhd] with y hy
    have hinj : InjOn (fun a => (φ a).symm y) hfin.toFinset := fun a ha b hb hab => by
      by_contra hne
      exact (hOd (hfin.mem_toFinset.1 ha) (hfin.mem_toFinset.1 hb) hne).le_bot
        ⟨(hy.2 a ha).2.2, by
          rw [show (φ a).symm y = (φ b).symm y from hab]; exact (hy.2 b hb).2.2⟩
    have hpa : ∀ a ∈ hfin.toFinset, p ((φ a).symm y) = y := fun a ha => by
      rw [congrFun (hpφ a)]
      exact (φ a).right_inv (hy.2 a ha).1
    rw [← Finset.sum_image hinj]
    refine (finsum_mem_eq_sum_of_inter_support_eq _ (Subset.antisymm ?_ ?_)).symm
    · rintro b ⟨hb, hfb⟩
      refine ⟨?_, hfb⟩
      have hbK : b ∈ K := by_contra fun h => hfb (hfK b h)
      obtain ⟨a, ha, hba⟩ : ∃ a ∈ hfin.toFinset, b ∈ U a := by
        by_contra h
        push Not at h
        exact hy.1 ⟨b, ⟨hbK, by simpa using h⟩, hb⟩
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, ha, ?_⟩)
      rw [← show p b = y from hb, congrFun (hpφ a), (φ a).left_inv hba.1]
    · rintro b ⟨hb, hfb⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
      exact ⟨hpa a ha, hfb⟩
  refine ContinuousAt.congr ?_ heq
  refine tendsto_finsetSum _ fun a ha => ?_
  exact hf.continuousAt.comp ((φ a).continuousAt_symm (hnhd.self_of_nhds.2 a ha).1)

/-- **The preimage of a subset carrying the fundamental group in a simply connected covering is
simply connected.** -/
theorem simplyConnectedSpace_preimage_of_bijective [SimplyConnectedSpace E] (hp : IsCoveringMap p)
    (hps : Surjective p) {A : Set X} [PathConnectedSpace A]
    (hbij : ∀ a : A,
      Bijective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a)) :
    SimplyConnectedSpace (p ⁻¹' A) := by
  let i : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hq : IsCoveringMap (A.restrictPreimage p) := hp.restrictPreimage A
  obtain ⟨a⟩ : Nonempty A := inferInstance
  obtain ⟨e₀, he₀⟩ := hps a
  let e : p ⁻¹' A := ⟨e₀, show p e₀ ∈ A from he₀ ▸ a.2⟩
  have he : A.restrictPreimage p e = a := Subtype.ext he₀
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨⟨⟨e⟩, fun u u' => ?_⟩, fun u ℓ => ?_⟩
  · suffices h : ∀ u, Joined e u from (h u).symm.trans (h u')
    intro u
    let Γ : Path e₀ u.1 := PathConnectedSpace.somePath _ _
    let b := A.restrictPreimage p u
    let γ : Path a b := PathConnectedSpace.somePath a b
    let δ : Path (a : X) b := (Γ.map hp.continuous).cast he₀.symm rfl
    obtain ⟨γ', hγ'⟩ := (hbij a).2
      ((Path.Homotopic.Quotient.mk δ).trans (Path.Homotopic.Quotient.mk (γ.map i.continuous)).symm)
    induction γ' using Path.Homotopic.Quotient.ind with | mk γ' =>
    have hη : ((γ'.trans γ).map i.continuous).Homotopic δ := by
      refine Path.Homotopic.Quotient.eq.1 ?_
      rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans,
        show Path.Homotopic.Quotient.mk (γ'.map i.continuous) = _ from hγ',
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    let η := γ'.trans γ
    let L := hq.liftPath η e (η.source.trans he.symm)
    have hend : (L 1).1 = u.1 := by
      have h₁ := (hp.eq_liftPath_iff (γ := (η.map i.continuous : C(I, X))) (e := e₀)
        (by show ((η 0 : A) : X) = p e₀; rw [η.source, he₀])).2
        ⟨continuous_subtype_val.comp L.continuous, funext fun t =>
          congrArg Subtype.val (congrFun (hq.liftPath_lifts η e _) t),
          congrArg Subtype.val (hq.liftPath_zero η e _)⟩
      have h₂ := (hp.eq_liftPath_iff (γ := (δ : C(I, X))) (e := e₀) (by simp [he₀])).2
        ⟨Γ.continuous, funext fun t => rfl, Γ.source⟩
      exact ((congrFun h₁ 1).trans (hp.liftPath_apply_one_eq_of_homotopicRel hη e₀ _ _)).trans
        ((congrFun h₂ 1).symm.trans Γ.target)
    exact ⟨⟨L, hq.liftPath_zero .., Subtype.ext hend⟩⟩
  · -- a loop goes to a null class of the subset
    let q : C(p ⁻¹' A, A) := ⟨A.restrictPreimage p, hq.continuous⟩
    have hX : (Path.Homotopic.Quotient.mk ((ℓ.map q.continuous).map i.continuous)) =
        Path.Homotopic.Quotient.mk ((Path.refl (q u)).map i.continuous) := by
      have hE := SimplyConnectedSpace.paths_homotopic (ℓ.map continuous_subtype_val)
        (Path.refl (u : E))
      exact Path.Homotopic.Quotient.eq.2 (hE.map ⟨p, hp.continuous⟩)
    have hℓ : (ℓ.map q.continuous).Homotopic (Path.refl (q u)) :=
      Path.Homotopic.Quotient.eq.1 ((hbij (q u)).1 hX)
    exact (hq.homotopicRel_iff_comp (f₀ := ℓ.toContinuousMap)
      (f₁ := (Path.refl u).toContinuousMap) ⟨0, Set.mem_insert _ _, by simp⟩).2 hℓ

end IsCoveringMap
