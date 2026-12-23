/-
The ball with bridges over given arcs of the sphere is the body of the model with its axis.
-/
import Canon.Lemmas.BranchedCover.BridgeBall
import Canon.Lemmas.BranchedCover.BridgeModel.Body
import Canon.Lemmas.Jordan.ArcFamilyTransport

/-!
# Bridge tangles in the ball

Seen from the apex the intervals of the axis in the body of the model project injectively onto
disjoint arcs of a great circle, so in the ball they are bridges over these arcs.  As families of
disjoint arcs of the sphere differ by a homeomorphism, and bridges follow homeomorphisms of the
sphere whatever their heights, the closed ball with bridges over any `g + 1` disjoint arcs is the
body with its part of the axis.

## Main statement

* `BranchedCover.exists_homeomorph_body_bridges`: the homeomorphism of space.
-/

open Set Metric

noncomputable section

namespace BranchedCover

open BridgeModel

/-- **Bridges over disjoint arcs are the axis of the model.**  A homeomorphism carries the body
onto the closed ball, its open part onto the open ball and the axis in it onto the bridges over
the arcs `α i`, the `i`-th interval onto the `i`-th bridge with its ends on `a i` and `b i`. -/
theorem exists_homeomorph_body_bridges {g : ℕ}
    (α : Fin (g + 1) → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (a b : Fin (g + 1) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hα : ∀ i, Jordan.IsArc (α i) (a i) (b i)) (hd : Pairwise fun i j => Disjoint (α i) (α j))
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : ∀ i, p ∉ α i)
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hc : ContinuousOn h (Subtype.val '' ⋃ i, α i))
    (hrange : ∀ i, ∀ σ ∈ α i, h σ ∈ Ico (0 : ℝ) 1)
    (hzero : ∀ i, ∀ σ ∈ α i, h σ = 0 ↔ σ = a i ∨ σ = b i) :
    ∃ Ψ : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3),
      Ψ ⁻¹' closedBall 0 1 = body g ∧ Ψ ⁻¹' ball 0 1 = openBody g ∧
      (∀ i, Ψ '' ({q | q.1 = 0 ∧ q.2 ∈ Icc (leftEnd g i) (rightEnd g i)}) =
        bridgeSet h (Subtype.val '' α i)) ∧
      (∀ i, Ψ (0, leftEnd g i) = a i) ∧ (∀ i, Ψ (0, rightEnd g i) = b i) ∧
      Ψ '' ({q | q.1 = 0} ∩ body g) = bridgeSet h (Subtype.val '' ⋃ i, α i) := by
  obtain ⟨Φ, hK, hO, hray⟩ := exists_homeomorph_ball g
  set T := (centred g).trans Φ
  have hA : 0 < apex g := apex_pos g
  -- the axis seen from the apex
  set y : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => centred g (0, x)
  have hy0 : ∀ x, y x 0 = x := fun x => by simp [y, centred]
  have hy2 : ∀ x, y x 2 = -apex g := fun x => by simp [y, centred]
  have hy1 : ∀ x, y x 1 = 0 := fun x => by simp [y, centred]
  have hyne : ∀ x, y x ≠ 0 := fun x h0 => by
    have := hy2 x
    rw [h0] at this
    simp [hA.ne'] at this
  have hyc : Continuous y := (centred g).continuous.comp (continuous_const.prodMk continuous_id)
  set σ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x => Homeomorph.unitDir (y x) (hyne x)
  have hσc : Continuous σ :=
    Continuous.subtype_mk ((hyc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hyne x)).smul hyc) _
  have hσv : ∀ x, (σ x : EuclideanSpace ℝ (Fin 3)) = ‖y x‖⁻¹ • y x := fun _ => rfl
  have hproj : ∀ x, -apex g * (σ x : EuclideanSpace ℝ (Fin 3)) 0 /
      (σ x : EuclideanSpace ℝ (Fin 3)) 2 = x := fun x => by
    simp only [hσv, PiLp.smul_apply, smul_eq_mul, hy0, hy2]
    field_simp [norm_ne_zero_iff.2 (hyne x), hA.ne']
  have hσinj : Function.Injective σ := fun x x' e => by rw [← hproj x, e, hproj]
  -- the radius of the axis in the ball
  set r : ℝ → ℝ := fun x => ‖T (0, x)‖
  have hT : ∀ x, T (0, x) = r x • (σ x : EuclideanSpace ℝ (Fin 3)) := fun x => by
    rw [hσv, smul_smul]
    exact hray (y x)
  have hrpos : ∀ x, 0 < r x := fun x => norm_pos_iff.2 fun h0 => by
    have h1 : Φ (y x) = Φ 0 := by
      rw [show Φ (y x) = T (0, x) from rfl, h0, hray 0, smul_zero]
    exact hyne x (Φ.injective h1)
  have hin : ∀ i x, x ∈ Icc (leftEnd g i) (rightEnd g i) → r x ≤ 1 ∧
      (r x = 1 ↔ x = leftEnd g i ∨ x = rightEnd g i) := by
    intro i x hx
    have hb : ((0 : ℂ), x) ∈ body g := (axis_mem_body_iff g x).1.2 ⟨i, hx⟩
    rw [← hK, mem_preimage, mem_closedBall_zero_iff] at hb
    refine ⟨hb, fun e => ?_, fun e => ?_⟩
    · by_contra hne
      push Not at hne
      have := (axis_mem_body_iff g x).2.2 ⟨i, hx.1.lt_of_ne hne.1.symm, hx.2.lt_of_ne hne.2⟩
      rw [← hO, mem_preimage, mem_ball_zero_iff] at this
      exact this.ne e
    · refine hb.antisymm (not_lt.1 fun hlt => ?_)
      have : ((0 : ℂ), x) ∈ openBody g := by
        rw [← hO, mem_preimage, mem_ball_zero_iff]
        exact hlt
      obtain ⟨j, hj⟩ := (axis_mem_body_iff g x).2.1 this
      obtain rfl := eq_of_mem_interval hx (Ioo_subset_Icc_self hj)
      rcases e with rfl | rfl
      exacts [lt_irrefl _ hj.1, lt_irrefl _ hj.2]
  -- the arcs under the axis and the height of the axis
  set β : Fin (g + 1) → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun i =>
    σ '' Icc (leftEnd g i) (rightEnd g i)
  have hβ : ∀ i, Jordan.IsArc (β i) (σ (leftEnd g i)) (σ (rightEnd g i)) := fun i =>
    Jordan.IsArc.of_Icc (leftEnd_lt_rightEnd g i) hσc.continuousOn hσinj.injOn
  have hβd : Pairwise fun i j => Disjoint (β i) (β j) := fun i j hij =>
    (disjoint_image_iff hσinj).2 (disjoint_left.2 fun x hi hj => hij (eq_of_mem_interval hi hj))
  set h₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => 1 - r (-apex g * v 0 / v 2)
  have hh₀ : ∀ x, h₀ (σ x) = 1 - r x := fun x => by simp only [h₀, hproj]
  have hc₀ : ContinuousOn h₀ (Subtype.val '' ⋃ i, β i) := by
    have hr : Continuous r := (T.continuous.comp (continuous_const.prodMk continuous_id)).norm
    refine continuousOn_const.sub (hr.comp_continuousOn ((by fun_prop : Continuous
      fun v : EuclideanSpace ℝ (Fin 3) => -apex g * v 0).continuousOn.div (by fun_prop) ?_))
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨i, x, -, rfl⟩ := mem_iUnion.1 hτ
    simp [hσv, hy2, hA.ne', hyne]
  obtain ⟨q, hq⟩ : ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ i, q ∉ β i := by
    refine ⟨⟨EuclideanSpace.single 1 1, by simp⟩, fun i => ?_⟩
    rintro ⟨x, -, e⟩
    have := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (v : EuclideanSpace ℝ (Fin 3)) 1) e
    simp [hσv, hy1] at this
  obtain ⟨ψ, -, hψα, hψa, hψb⟩ :=
    Jordan.exists_homeomorph_sphere_image_arcs β α (fun i => σ (leftEnd g i))
      (fun i => σ (rightEnd g i)) a b hβ hα hβd hd hq hp
  have hψU : ψ '' ⋃ i, β i = ⋃ i, α i := by simp only [image_iUnion, hψα]
  obtain ⟨R, hR, hRs, -, hRpt, hRU⟩ := exists_homeomorph_bridgeSet (h := h₀) (h' := h) ψ
    (isCompact_iUnion fun i => (hβ i).isCompact) hc₀
    (fun τ hτ => by
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hτ
      rw [hh₀]
      exact ⟨sub_nonneg.2 (hin i x hx).1, sub_lt_self _ (hrpos x)⟩)
    (by rwa [hψU])
    (fun τ hτ => by
      obtain ⟨i, hτ⟩ := mem_iUnion.1 hτ
      exact hrange i _ (hψα i ▸ mem_image_of_mem ψ hτ))
    (fun τ hτ => by
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hτ
      rw [hh₀, sub_eq_zero, eq_comm (a := (1 : ℝ)), (hin i x hx).2,
        hzero i _ (hψα i ▸ mem_image_of_mem ψ (mem_image_of_mem σ hx)), ← hψa, ← hψb,
        ψ.injective.eq_iff, ψ.injective.eq_iff, hσinj.eq_iff, hσinj.eq_iff])
  set Ψ := T.trans R
  have hΨ : ∀ i x, x ∈ Icc (leftEnd g i) (rightEnd g i) →
      Ψ (0, x) = (1 - h (ψ (σ x))) • (ψ (σ x) : EuclideanSpace ℝ (Fin 3)) := fun i x hx => by
    rw [← hRpt (σ x) (mem_iUnion.2 ⟨i, x, hx, rfl⟩), hh₀, sub_sub_cancel, ← hT]
    rfl
  have himg : ∀ i, Ψ '' {q | q.1 = 0 ∧ q.2 ∈ Icc (leftEnd g i) (rightEnd g i)} =
      bridgeSet h (Subtype.val '' α i) := fun i => by
    rw [show {q : ℂ × ℝ | q.1 = 0 ∧ q.2 ∈ Icc (leftEnd g i) (rightEnd g i)} =
      (fun x => ((0 : ℂ), x)) '' Icc (leftEnd g i) (rightEnd g i) from ?_, bridgeSet, ← hψα,
      image_image, image_image, image_image, image_image]
    · exact image_congr fun x hx => hΨ i x hx
    · ext ⟨w, x⟩
      exact ⟨fun hq => ⟨x, hq.2, Prod.ext hq.1.symm rfl⟩,
        fun ⟨t, ht, e⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e; exact ⟨rfl, ht⟩⟩
  have hends : ∀ i, Ψ (0, leftEnd g i) = a i ∧ Ψ (0, rightEnd g i) = b i := fun i => by
    have hl : leftEnd g i ∈ Icc (leftEnd g i) (rightEnd g i) :=
      left_mem_Icc.2 (leftEnd_lt_rightEnd g i).le
    have hr : rightEnd g i ∈ Icc (leftEnd g i) (rightEnd g i) :=
      right_mem_Icc.2 (leftEnd_lt_rightEnd g i).le
    rw [hΨ i _ hl, hΨ i _ hr, hψa, hψb, (hzero i _ (hα i).left_mem).2 (Or.inl rfl),
      (hzero i _ (hα i).right_mem).2 (Or.inr rfl)]
    simp
  refine ⟨Ψ, ?_, ?_, himg, fun i => (hends i).1, fun i => (hends i).2, ?_⟩
  · rw [← hK]
    ext z
    simp only [mem_preimage, mem_closedBall_zero_iff]
    exact hR (T z)
  · rw [← hO]
    ext z
    simp only [mem_preimage, mem_ball_zero_iff, lt_iff_le_and_ne]
    exact and_congr (hR (T z)) (not_congr (hRs (T z)))
  · have hax : {q : ℂ × ℝ | q.1 = 0} ∩ body g =
        ⋃ i, {q | q.1 = 0 ∧ q.2 ∈ Icc (leftEnd g i) (rightEnd g i)} := by
      ext ⟨w, x⟩
      simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨rfl, hb⟩
        obtain ⟨i, hi⟩ := (axis_mem_body_iff g x).1.1 hb
        exact ⟨i, rfl, hi⟩
      · rintro ⟨i, rfl, hi⟩
        exact ⟨rfl, (axis_mem_body_iff g x).1.2 ⟨i, hi⟩⟩
    rw [hax, image_iUnion]
    simp only [himg, bridgeSet, image_iUnion]

end BranchedCover
