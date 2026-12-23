/-
Complements of balls in connected and planar sets.
-/
import Canon.Bridge.Proofs.KneserMilnor.Planar
import Canon.Bridge.Proofs.KneserMilnor.Transport
import Canon.Lemmas.Manifold3.IrreduciblePrime

/-!
# Balls in connected and planar sets

* `KneserMilnor.isPreconnected_diff_image_ball`: a connected set minus a ball inside it.
* `KneserMilnor.exists_collar`, `KneserMilnor.exists_shellChart`: collars of coordinate spheres.
* `KneserMilnor.nonempty_homeomorph_sphere_of_isPlanar`: a compact connected space which is planar
  outside a ball is a sphere.
* `KneserMilnor.isPlanar_of_isPlanar_diff_ball`: a planar set stays planar with a ball filled in.
-/

open Set Metric Topology Function
open scoped Pointwise

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A set whose image under a map, open and injective near it, is planar is itself planar. -/
theorem IsPlanar.of_image {U P : Set X} (hU : IsOpen U) {j : X → Y}
    (hj : IsOpenEmbedding (U.domRestrict j)) (hPU : P ⊆ U) (h : IsPlanar (j '' P)) :
    IsPlanar P := by
  obtain ⟨W, hW, hPW, f, hf⟩ := h
  have hjc : ContinuousOn j U := continuousOn_iff_continuous_domRestrict.2 hj.continuous
  have hfc : ContinuousOn f W := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  refine ⟨U ∩ j ⁻¹' W, hjc.isOpen_inter_preimage hU hW,
    fun x hx ↦ ⟨hPU hx, hPW ⟨x, hx, rfl⟩⟩, f ∘ j, ?_⟩
  refine isOpenEmbedding_domRestrict (hjc.isOpen_inter_preimage hU hW)
    (hfc.comp (hjc.mono inter_subset_left) fun x hx ↦ hx.2) ?_ ?_
  · intro a ha b hb e
    have h1 : j a = j b :=
      congrArg Subtype.val (hf.injective (a₁ := ⟨j a, ha.2⟩) (a₂ := ⟨j b, hb.2⟩) e)
    exact congrArg Subtype.val (hj.injective (a₁ := ⟨a, ha.1⟩) (a₂ := ⟨b, hb.1⟩) h1)
  · intro V hV hVo
    rw [image_comp]
    refine isOpen_image_of_domRestrict hf ?_
      (isOpen_image_of_domRestrict hj (hV.trans inter_subset_left) hVo)
    rintro _ ⟨x, hx, rfl⟩
    exact (hV hx).2

/-- A set in the range of an open embedding of space is planar. -/
theorem isPlanar_of_subset_range {i : E3 → X} (hi : IsOpenEmbedding i) {P : Set X}
    (hP : P ⊆ range i) : IsPlanar P := by
  have hinv : ∀ y, invFun i (i y) = y := leftInverse_invFun hi.injective
  refine ⟨range i, hi.isOpen_range, hP, invFun i, ?_⟩
  have : (range i).domRestrict (invFun i) = hi.isEmbedding.toHomeomorph.symm := by
    funext z
    obtain ⟨_, y, rfl⟩ := z
    exact (hinv y).trans
      (hi.isEmbedding.toHomeomorph.symm_apply_apply y).symm
  rw [this]
  exact hi.isEmbedding.toHomeomorph.symm.isOpenEmbedding

section Balls

variable [T2Space X] {i : E3 → X}

/-- A preconnected set stays preconnected when an open ball inside it is removed. -/
theorem isPreconnected_diff_image_ball (hi : IsOpenEmbedding i) {C : Set X}
    (hC : IsPreconnected C) {R : ℝ} (hsub : i '' closedBall 0 R ⊆ C) :
    IsPreconnected (C \ i '' ball 0 R) := by
  have hS : IsPreconnected (i '' sphere 0 R) :=
    (isPreconnected_sphere one_lt_rank_space 0 R).image _ hi.continuous.continuousOn
  have hSD : i '' sphere 0 R ⊆ C \ i '' ball 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hsub ⟨x, sphere_subset_closedBall hx, rfl⟩, fun ⟨y, hy, e⟩ ↦ ?_⟩
    rw [hi.injective e, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hx] at hy
    exact lt_irrefl _ hy
  have hcb : IsClosed (i '' closedBall 0 R) :=
    ((isCompact_closedBall 0 R).image hi.continuous).isClosed
  have hbo : IsOpen (i '' ball 0 R) := hi.isOpenMap _ isOpen_ball
  have hsplit : ∀ x ∈ i '' closedBall 0 R, x ∉ i '' ball 0 R → x ∈ i '' sphere 0 R := by
    rintro _ ⟨y, hy, rfl⟩ hn
    refine ⟨y, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hy).antisymm
      (not_lt.1 fun h ↦ hn ⟨y, mem_ball_zero_iff.2 h, rfl⟩)), rfl⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv huv hd
  have key : ∀ u v : Set X, IsClosed u → IsClosed v → C \ i '' ball 0 R ⊆ u ∪ v →
      (C \ i '' ball 0 R) ∩ (u ∩ v) = ∅ → i '' sphere 0 R ⊆ u →
      C \ i '' ball 0 R ⊆ u ∨ C \ i '' ball 0 R ⊆ v := by
    intro u v hu hv huv hd hSu
    have hno : ∀ x ∈ C \ i '' ball 0 R, x ∈ u → x ∉ v := fun x hx h1 h2 ↦
      eq_empty_iff_forall_notMem.1 hd x ⟨hx, h1, h2⟩
    have hcov : C ⊆ u ∪ i '' closedBall 0 R ∪ v ∩ (i '' ball 0 R)ᶜ := fun x hx ↦ by
      by_cases hb : x ∈ i '' ball 0 R
      · exact Or.inl (Or.inr (image_mono ball_subset_closedBall hb))
      · exact (huv ⟨hx, hb⟩).imp Or.inl fun h ↦ ⟨h, hb⟩
    have hdis : C ∩ ((u ∪ i '' closedBall 0 R) ∩ (v ∩ (i '' ball 0 R)ᶜ)) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x ⟨hxC, hxu, hxv, hxb⟩ ↦ ?_
      rcases hxu with h | h
      · exact hno x ⟨hxC, hxb⟩ h hxv
      · exact hno x ⟨hxC, hxb⟩ (hSu (hsplit x h hxb)) hxv
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC _ _ (hu.union hcb)
        (hv.inter hbo.isClosed_compl) hcov hdis with h | h
    · refine Or.inl fun x hx ↦ ?_
      rcases h hx.1 with h' | h'
      · exact h'
      · exact hSu (hsplit x h' hx.2)
    · exact Or.inr fun x hx ↦ (h hx.1).1
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS u v hu hv (hSD.trans huv)
      (subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ hSD)) with h | h
  · exact key u v hu hv huv hd h
  · exact (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h).symm

/-- A preconnected set stays preconnected when a closed ball inside it is removed. -/
theorem isPreconnected_diff_image_closedBall (hi : IsOpenEmbedding i) {C : Set X}
    (hC : IsPreconnected C) {R R' : ℝ} (hR : 0 < R) (hRR : R < R')
    (hsub : i '' closedBall 0 R' ⊆ C) : IsPreconnected (C \ i '' closedBall 0 R) := by
  obtain ⟨p, hp⟩ := NormedSpace.sphere_nonempty (E := E3) (x := 0) |>.2 (hR.trans hRR).le
  have hsub' : ∀ r : Ioc R R', i '' closedBall 0 (r : ℝ) ⊆ C := fun r ↦
    (image_mono (closedBall_subset_closedBall r.2.2)).trans hsub
  rw [show C \ i '' closedBall 0 R = ⋃ r : Ioc R R', C \ i '' ball 0 (r : ℝ) from ?_]
  · refine isPreconnected_iUnion ⟨i p, mem_iInter.2 fun r ↦
      ⟨hsub ⟨p, sphere_subset_closedBall hp, rfl⟩, fun ⟨y, hy, e⟩ ↦ ?_⟩⟩ fun r ↦
      isPreconnected_diff_image_ball hi hC (hsub' r)
    rw [hi.injective e, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hp] at hy
    exact hy.not_ge r.2.2
  · ext x
    simp only [mem_sdiff, mem_iUnion]
    constructor
    · rintro ⟨hx, hn⟩
      by_cases hxR : x ∈ i '' ball 0 R'
      · obtain ⟨y, hy, rfl⟩ := hxR
        have hRy : R < ‖y‖ := not_le.1 fun h ↦ hn ⟨y, mem_closedBall_zero_iff.2 h, rfl⟩
        refine ⟨⟨‖y‖, hRy, (mem_ball_zero_iff.1 hy).le⟩, hx, fun ⟨z, hz, e⟩ ↦ ?_⟩
        rw [hi.injective e, mem_ball_zero_iff] at hz
        exact lt_irrefl _ hz
      · exact ⟨⟨R', hRR, le_rfl⟩, hx, hxR⟩
    · rintro ⟨r, hx, hn⟩
      exact ⟨hx, fun ⟨z, hz, e⟩ ↦
        hn ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt r.2.1), e⟩⟩

omit [T2Space X] in
/-- The collar of a coordinate sphere of radius two. -/
theorem exists_collar (hi : IsOpenEmbedding i) :
    ∃ c : S2 × Ioo (-1 : ℝ) 1 → X, IsOpenEmbedding c ∧ middle c = i '' sphere 0 2 ∧
      (∀ v (s : Ioo (-1 : ℝ) 1), (s : ℝ) ≤ 0 → c (v, s) ∈ i '' closedBall 0 2) ∧
      ∀ v (s : Ioo (-1 : ℝ) 1), 0 ≤ (s : ℝ) → c (v, s) ∈ i '' (closedBall 0 4 \ ball 0 2) := by
  obtain ⟨r, hr, hrf, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  let a : ℝ ≃ₜ ℝ := (Homeomorph.addRight 1).trans (Homeomorph.mulRight₀ _ hl.ne')
  refine ⟨fun p ↦ i (r (p.1, a p.2)), hi.comp (hr.comp (IsOpenEmbedding.id.prodMap
    (a.isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal))), ?_, ?_, ?_⟩
  · ext y
    simp only [middle, mem_range, mem_image, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, by simp [a, hrf, norm_smul, Real.exp_log], rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨(2⁻¹ : ℝ) • x, by simp [norm_smul, hx]⟩, ?_⟩
      simp [a, hrf, Real.exp_log, smul_smul]
  · intro v s hs
    refine ⟨_, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, hrf, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      Real.abs_exp]
    calc Real.exp (a (s : ℝ)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by
          show ((s : ℝ) + 1) * Real.log 2 ≤ _
          nlinarith)
      _ = 2 := Real.exp_log two_pos
  · intro v s hs
    have hn : ‖r (v, a (s : ℝ))‖ = Real.exp (((s : ℝ) + 1) * Real.log 2) := by
      rw [hrf, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.abs_exp]
      rfl
    refine ⟨r (v, a (s : ℝ)), ⟨?_, fun h ↦ ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff, hn,
        show (4 : ℝ) = Real.exp (Real.log 2 + Real.log 2) by
          rw [Real.exp_add, Real.exp_log two_pos]; norm_num, Real.exp_le_exp]
      nlinarith [s.2.2]
    · rw [mem_ball_zero_iff, hn] at h
      have : Real.exp (Real.log 2) ≤ Real.exp (((s : ℝ) + 1) * Real.log 2) :=
        Real.exp_le_exp.2 (by nlinarith)
      rw [Real.exp_log two_pos] at this
      linarith

omit [T2Space X] in
/-- A chart of `S² × ℝ` whose shells are the round shells between the radii a half and two. -/
theorem exists_shellChart (hi : IsOpenEmbedding i) :
    ∃ c : S2 × ℝ → X, IsOpenEmbedding c ∧ range c ⊆ i '' {0}ᶜ ∧
      c '' {p | |p.2| ≤ 1} = i '' {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} ∧
      c '' {p | |p.2| < 1} = i '' {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2} := by
  obtain ⟨r, hr, hrf, hrr⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  let a : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ _ hl.ne'
  let q : S2 × ℝ → E3 := fun p ↦ r (p.1, a p.2)
  have hq : ∀ p, ‖q p‖ = (2 : ℝ) ^ p.2 := fun p ↦ by
    simp [q, a, hrf, norm_smul, Real.rpow_def_of_pos, mul_comm]
  have hsurj : ∀ x : E3, x ≠ 0 → ∃ p, q p = x := fun x hx ↦ by
    obtain ⟨⟨v, t⟩, e⟩ : x ∈ range r := by rw [hrr]; exact hx
    exact ⟨(v, a.symm t), by simp [q, e]⟩
  have hh : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  refine ⟨i ∘ q, hi.comp (hr.comp (IsOpenEmbedding.id.prodMap a.isOpenEmbedding)), ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨q p, hrr.subset (mem_range_self _), rfl⟩
  all_goals
    rw [image_comp]
    congr 1
    ext x
    simp only [mem_image, mem_ofPred_eq, abs_le, abs_lt]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hq, hh]
      constructor <;> (first | apply (Real.rpow_le_rpow_left_iff one_lt_two).2 |
        apply (Real.rpow_lt_rpow_left_iff one_lt_two).2 | skip) <;>
        first | exact hp.1 | exact hp.2 | skip
      all_goals
        nth_rw 2 [← Real.rpow_one 2]
        first
        | exact (Real.rpow_le_rpow_left_iff one_lt_two).2 hp.2
        | exact (Real.rpow_lt_rpow_left_iff one_lt_two).2 hp.2
    · intro hx
      obtain ⟨p, rfl⟩ := hsurj x (fun h ↦ by norm_num [h] at hx)
      refine ⟨p, ?_, rfl⟩
      rw [hq, hh] at hx
      constructor <;> first
        | exact (Real.rpow_le_rpow_left_iff one_lt_two).1 hx.1
        | exact (Real.rpow_lt_rpow_left_iff one_lt_two).1 hx.1
        | exact (Real.rpow_le_rpow_left_iff one_lt_two).1 (hx.2.trans_eq (Real.rpow_one 2).symm)
        | exact (Real.rpow_lt_rpow_left_iff one_lt_two).1 (hx.2.trans_eq (Real.rpow_one 2).symm)

/-- A compact connected space which is planar outside a coordinate ball is a sphere. -/
theorem nonempty_homeomorph_sphere_of_isPlanar [CompactSpace X] [PreconnectedSpace X]
    (hi : IsOpenEmbedding i) (h : IsPlanar (i '' ball 0 2)ᶜ) :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨c, hc, hmid, -, -⟩ := exists_collar hi
  set A : Set X := (i '' ball 0 2)ᶜ with hA
  obtain ⟨U, hU, hAU, f, hf⟩ := h
  have hmidA : middle c ⊆ A := by
    rw [hmid]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    rw [hi.injective e, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hx] at hy
    exact lt_irrefl _ hy
  have hdiff : A \ middle c = (i '' closedBall 0 2)ᶜ := by
    rw [hA, hmid, sdiff_eq, ← compl_union, ← image_union, ball_union_sphere]
  have hconn : IsPreconnected (A \ middle c) := by
    rw [hdiff, compl_eq_univ_sdiff]
    exact isPreconnected_diff_image_closedBall hi isPreconnected_univ two_pos
      (show (2 : ℝ) < 3 by norm_num) (subset_univ _)
  obtain ⟨K, hK, hfr, hKc, -, ⟨φ, hφ⟩, hside⟩ :=
    exists_side_of_planar hc hmidA hconn hU hAU hf
  have hfi : InjOn f U := fun a ha b hb e ↦
    congrArg Subtype.val (hf.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) e)
  have hfc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  have hAc : IsCompact A := (hi.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  set V := f '' (A \ middle c) with hVdef
  have hVo : IsOpen V := by
    refine isOpen_image_of_domRestrict hf (sdiff_subset.trans hAU) ?_
    rw [hdiff]
    exact ((isCompact_closedBall 0 2).image hi.continuous).isClosed.isOpen_compl
  have hVne : V.Nonempty := by
    refine Nonempty.image _ ?_
    rw [hdiff]
    obtain ⟨p, hp⟩ := NormedSpace.sphere_nonempty (E := E3) (x := 0) |>.2 (zero_le_three (α := ℝ))
    refine ⟨i p, fun ⟨q, hq, e⟩ ↦ ?_⟩
    rw [hi.injective e, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 hp] at hq
    norm_num at hq
  have hfA : f '' A = V ∪ frontier K := by
    rw [hfr, hVdef, ← image_union, sdiff_union_of_subset hmidA]
  have hfAc : IsClosed (f '' A) := (hAc.image_of_continuousOn (hfc.mono hAU)).isClosed
  -- a connected set missing the rim meets `V` only if it lies in it
  have hclop : ∀ W : Set E3, IsPreconnected W → Disjoint W (frontier K) → V ⊆ W → W ⊆ V := by
    intro W hW hd hVW
    refine hW.subset_left_of_subset_union hVo hfAc.isOpen_compl
      (disjoint_left.2 fun x hx hn ↦ hn (hfA.superset (Or.inl hx))) (fun x hx ↦ ?_)
      (hVne.imp fun x hx ↦ ⟨hVW hx, hx⟩)
    by_cases hxA : x ∈ f '' A
    · rcases hfA.subset hxA with h | h
      · exact Or.inl h
      · exact absurd h (disjoint_left.1 hd hx)
    · exact Or.inr hxA
  rcases hside with hin | hout
  swap
  · exfalso
    have hcov : K ∪ f '' A = univ := eq_univ_of_forall fun x ↦ by
      by_cases hx : x ∈ K
      · exact Or.inl hx
      · exact Or.inr (hfA.superset (Or.inl (hclop Kᶜ hKc
          (disjoint_compl_left.mono_right hK.isClosed.frontier_subset) hout hx)))
    exact noncompact_univ E3 (hcov ▸ hK.union (hAc.image_of_continuousOn (hfc.mono hAU)))
  have hintp : IsPreconnected (interior K) := by
    have : interior K = Subtype.val '' (φ ⁻¹' {y | ‖(y : E3)‖ < 1}) := by
      ext x
      constructor
      · intro hx
        refine ⟨⟨x, interior_subset hx⟩, lt_of_le_of_ne
          (mem_closedBall_zero_iff.1 (φ _).2) fun h ↦ ?_, rfl⟩
        exact ((hφ _).1 h).2 hx
      · rintro ⟨y, hy, rfl⟩
        by_contra hn
        exact (ne_of_lt hy) ((hφ y).2 ⟨subset_closure y.2, hn⟩)
    rw [this]
    exact ((φ.isPreconnected_preimage.2
      (Manifold3.RoundSphere.isPreconnected_setOf_norm_lt_one E3))).image _
      continuous_subtype_val.continuousOn
  have hV : V = interior K :=
    hin.antisymm (hclop _ hintp (disjoint_left.2 fun x hx hf ↦ hf.2 hx) hin)
  have hfAK : f '' A = K := by
    rw [hfA, hV, ← closure_eq_interior_union_frontier, hK.isClosed.closure_eq]
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  let g : A → K := fun x ↦ ⟨f x, hfAK.subset ⟨x, x.2, rfl⟩⟩
  have hgb : Bijective g := by
    refine ⟨fun a b e ↦ Subtype.ext (hfi (hAU a.2) (hAU b.2) (congrArg Subtype.val e)),
      fun y ↦ ?_⟩
    obtain ⟨x, hx, e⟩ := hfAK.superset y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let G : A ≃ₜ K := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb)
    ((hfc.mono hAU).domRestrict.subtype_mk _)
  let ψ : closedBall (0 : E3) 1 → X := fun y ↦ (G.symm (φ.symm y) : X)
  have h2 : IsOpenEmbedding fun x : E3 ↦ i ((2 : ℝ) • x) :=
    hi.comp (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isOpenEmbedding
  have himg : ∀ s : Set E3, (fun x : E3 ↦ i ((2 : ℝ) • x)) '' s = i '' ((2 : ℝ) • s) := fun s ↦ by
    rw [← image_smul, image_image]
  refine Manifold3.nonempty_homeomorph_sphere_of_compl_image_ball h2 (φ := ψ)
    (IsEmbedding.subtypeVal.comp (φ.symm.trans G.symm).isEmbedding) ?_ ?_
  · rw [himg, _root_.smul_ball (two_ne_zero (α := ℝ)),
      show ψ = Subtype.val ∘ (φ.symm.trans G.symm) from rfl,
      range_comp, Homeomorph.range_coe, image_univ, Subtype.range_coe]
    simp [hA]
  · have key : ∀ y : closedBall (0 : E3) 1, ‖(y : E3)‖ = 1 ↔ ψ y ∈ middle c := fun y ↦ by
      have e : f (ψ y) = (φ.symm y : E3) :=
        congrArg Subtype.val (G.apply_symm_apply (φ.symm y))
      rw [← φ.apply_symm_apply y, hφ, φ.apply_symm_apply, ← e, hfr,
        hfi.mem_image_iff (hmidA.trans hAU) (hAU (G.symm (φ.symm y)).2)]
    rw [himg, smul_sphere' (two_ne_zero (α := ℝ)), show ((2 : ℝ) • (0 : E3)) = 0 from smul_zero _,
      show ‖(2 : ℝ)‖ * 1 = 2 by norm_num, ← hmid]
    ext x
    refine ⟨fun ⟨y, hy, e⟩ ↦ e ▸ (key y).1 hy, fun hx ↦ ⟨φ (G ⟨x, hmidA hx⟩), ?_⟩⟩
    have e : ψ (φ (G ⟨x, hmidA hx⟩)) = x := by simp [ψ]
    exact ⟨(key _).2 (e.symm ▸ hx), e⟩

/-- A planar set stays planar when a ball is filled in, if it does not become open. -/
theorem isPlanar_of_isPlanar_diff_ball [CompletelyNormalSpace X] (hi : IsOpenEmbedding i)
    {P : Set X} (hPc : IsClosed P) (hP : IsPreconnected P) (hnot : ¬IsOpen P)
    (hsub : i '' closedBall 0 4 ⊆ P) (h : IsPlanar (P \ i '' ball 0 2)) : IsPlanar P := by
  obtain ⟨c, hc, hmid, hneg, hpos⟩ := exists_collar hi
  have hsub2 : i '' closedBall 0 2 ⊆ P :=
    (image_mono (closedBall_subset_closedBall (by norm_num))).trans hsub
  have hU : i '' closedBall 0 2 ∪ P \ i '' ball 0 2 = P :=
    (union_subset hsub2 sdiff_subset).antisymm fun x hx ↦
      (em (x ∈ i '' ball 0 2)).imp (fun h ↦ image_mono ball_subset_closedBall h) fun h ↦ ⟨hx, h⟩
  have hcb : i '' closedBall 0 2 = i '' ball 0 2 ∪ i '' sphere 0 2 := by
    rw [← image_union, ball_union_sphere]
  rw [← hU] at hnot ⊢
  refine isPlanar_union_of_collar hc ((isCompact_closedBall 0 2).image hi.continuous).isClosed
    (hPc.sdiff (hi.isOpenMap _ isOpen_ball)) ?_ hneg ?_ ?_ ?_
    (isPlanar_of_subset_range hi (image_subset_range _ _)) h hnot
  · rintro x ⟨hx, -, hn⟩
    rw [hmid]
    exact (hcb.subset hx).resolve_left hn
  · intro v s hs
    obtain ⟨y, hy, e⟩ := hpos v s hs
    rw [← e]
    exact ⟨hsub ⟨y, hy.1, rfl⟩, fun ⟨z, hz, e'⟩ ↦ hy.2 (hi.injective e' ▸ hz)⟩
  · rw [hmid, hcb, union_sdiff_cancel_right]
    · exact (convex_ball _ _).isPreconnected.image _ hi.continuous.continuousOn
    · rintro x ⟨⟨y, hy, rfl⟩, z, hz, e⟩
      rw [hi.injective e, mem_sphere_zero_iff_norm] at hz
      rw [mem_ball_zero_iff, hz] at hy
      exact lt_irrefl _ hy
  · rw [hmid, sdiff_sdiff, ← hcb]
    exact isPreconnected_diff_image_closedBall hi hP two_pos (show (2 : ℝ) < 4 by norm_num) hsub

end Balls

end KneserMilnor
