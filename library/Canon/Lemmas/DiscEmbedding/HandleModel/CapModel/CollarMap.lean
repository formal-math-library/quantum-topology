/-
The collar of a child of a cap filled by a moving rim.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.CapChild
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Face

/-!
# The map of a collared body

The collar of a child is the circle of the child times an interval times the fibre.  A moving
image of the child's rim over that interval, continuing an embedding of the rest of the twisted
handle and nowhere meeting it or itself again, embeds the rest with its collar.

## Main definitions

* `DiscEmbedding.CapModel.collarPlace`, `DiscEmbedding.CapModel.capCollar`: the collar.

## Main results

* `DiscEmbedding.CapModel.exists_collarMap`: the map of the collared body.
-/

open Set Metric Function Complex

noncomputable section

namespace DiscEmbedding

/-- A continuous function on a compact set descends along a map to a Hausdorff space with the
same fibres. -/
theorem exists_continuousOn_descend {α β X : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
    [TopologicalSpace X] [Nonempty α] {K : Set α} (hK : IsCompact K) {p : α → β} {f : α → X}
    (hp : ContinuousOn p K) (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, ∀ y ∈ K, p x = p y → f x = f y) :
    ∃ g : β → X, ContinuousOn g (p '' K) ∧ EqOn (g ∘ p) f K := by
  have he : EqOn ((f ∘ invFunOn p K) ∘ p) f K := fun x hx =>
    h _ (invFunOn_mem ⟨x, hx, rfl⟩) x hx (invFunOn_eq ⟨x, hx, rfl⟩)
  refine ⟨f ∘ invFunOn p K, continuousOn_iff_isClosed.2 fun t ht => ?_, he⟩
  obtain ⟨v, hv, hve⟩ := continuousOn_iff_isClosed.1 hf t ht
  refine ⟨p '' (v ∩ K), ((hK.inter_left hv).image_of_continuousOn
    (hp.mono inter_subset_right)).isClosed, ?_⟩
  rw [← hve, inter_eq_left.2 (image_mono inter_subset_right)]
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨(show f x ∈ t from he hx ▸ hy), hx⟩, rfl⟩
  · rintro ⟨x, ⟨hxt, hx⟩, rfl⟩
    exact ⟨((he hx).symm ▸ hxt : ((f ∘ invFunOn p K) ∘ p) x ∈ t), x, hx, rfl⟩

namespace CapModel

open StageHandle

/-- The collar of a child: a time in `[0, 4]`, an angle and a fibre. -/
def capCollar : Set (ℝ × ℝ × ℂ) :=
  Icc (0 : ℝ) 4 ×ˢ Icc (-Real.pi) Real.pi ×ˢ closedBall (0 : ℂ) 1

/-- The place of a point of the collar in the twisted child. -/
def collarPlace (q : ℝ × ℝ × ℂ) : ℂ × ℂ := ((1 - q.1 / 8 : ℝ) • loopPoint q.2.1, q.2.2)

theorem norm_collarPlace_fst {q : ℝ × ℝ × ℂ} (hq : q ∈ capCollar) :
    ‖(collarPlace q).1‖ = 1 - q.1 / 8 := by
  rw [collarPlace, norm_smul, norm_loopPoint, mul_one,
    Real.norm_of_nonneg (by linarith [hq.1.2])]

theorem collarPlace_mem {q : ℝ × ℝ × ℂ} (hq : q ∈ capCollar) :
    collarPlace q ∈ closedBall (0 : ℂ × ℂ) 1 :=
  mem_handle (by rw [norm_collarPlace_fst hq]; linarith [hq.1.1])
    (mem_closedBall_zero_iff.1 hq.2.2)

theorem loopPoint_eq (a : ℝ) :
    loopPoint a = I * (starRingEnd ℂ) (exp ((2 * Real.pi * (a / (2 * Real.pi)) : ℝ) * I)) := by
  rw [loopPoint, ← exp_conj, show 2 * Real.pi * (a / (2 * Real.pi)) = a by
    field_simp [Real.pi_ne_zero]]
  simp [mul_comm]

/-- Equal points of the collar have the same time and fibre and the same angle, up to the two
ends. -/
theorem eq_of_collarPlace_eq {q q' : ℝ × ℝ × ℂ} (hq : q ∈ capCollar) (hq' : q' ∈ capCollar)
    (h : collarPlace q = collarPlace q') : q.1 = q'.1 ∧ q.2.2 = q'.2.2 ∧
      (q.2.1 = q'.2.1 ∨ |q.2.1| = Real.pi ∧ |q'.2.1| = Real.pi) := by
  have h1 : q.1 = q'.1 := by
    have := congrArg (fun z : ℂ × ℂ => ‖z.1‖) h
    simp only [norm_collarPlace_fst hq, norm_collarPlace_fst hq'] at this
    linarith
  refine ⟨h1, (Prod.ext_iff.1 h).2, ?_⟩
  have hl : loopPoint q.2.1 = loopPoint q'.2.1 := by
    have := (Prod.ext_iff.1 h).1
    simp only [collarPlace, ← h1] at this
    exact smul_right_injective ℂ (by linarith [hq.1.2] : (1 - q.1 / 8 : ℝ) ≠ 0) this
  rw [loopPoint_eq, loopPoint_eq, mul_right_inj' I_ne_zero] at hl
  exact eq_or_ends_of_exp_eq (f := fun a => a / (2 * Real.pi))
    (fun a _ b _ hab => div_lt_div_of_pos_right hab Real.two_pi_pos)
    (by field_simp [Real.pi_ne_zero]; ring) hq.2.1 hq'.2.1 ((starRingEnd ℂ).injective hl)

/-- Every point of the collar has coordinates. -/
theorem exists_collarPlace_eq {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ × ℂ) 1)
    (h : 1 / 2 ≤ ‖z.1‖) : ∃ q ∈ capCollar, collarPlace q = z := by
  have hz0 : ‖z.1‖ ≠ 0 := by linarith
  obtain ⟨a, ha, he⟩ := exists_exp_eq_of_norm (f := fun a => a / (2 * Real.pi))
    (continuous_id.div_const _).continuousOn (by field_simp [Real.pi_ne_zero]; ring)
    (u := (starRingEnd ℂ) (-I * ((‖z.1‖⁻¹ : ℝ) • z.1))) (by
      rw [norm_conj, norm_mul, norm_neg, norm_I, one_mul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hz0])
  refine ⟨(8 * (1 - ‖z.1‖), a, z.2),
    ⟨⟨by linarith [(handle_bound hz).1], by linarith⟩, ha,
      mem_closedBall_zero_iff.2 (handle_bound hz).2⟩, Prod.ext ?_ rfl⟩
  show ((1 - 8 * (1 - ‖z.1‖) / 8 : ℝ)) • loopPoint a = z.1
  rw [loopPoint_eq, he, Complex.conj_conj, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul,
    smul_smul, show (1 - 8 * (1 - ‖z.1‖) / 8) * ‖z.1‖⁻¹ = 1 by field_simp; ring, one_smul]

variable {n : ℤ}

/-- A point of the collar is in the rest of the twisted handle at the time `0` only. -/
theorem levelKink_collar_mem_iff {q : ℝ × ℝ × ℂ} (hq : q ∈ capCollar) :
    levelKink n (collarPlace q) ∈ levelBody n ↔ q.1 = 0 := by
  rw [levelKink_mem_levelBody_iff (collarPlace_mem hq), norm_collarPlace_fst hq]
  constructor <;> intro h <;> linarith

/-- A point of the collared body is in the rest or on the collar. -/
theorem collaredBody_cases {w : ℂ × ℂ} (hw : w ∈ collaredBody n) :
    w ∈ levelBody n ∨ ∃ q ∈ capCollar, levelKink n (collarPlace q) = w :=
  hw.imp_right fun ⟨z, ⟨hz, hz1⟩, hzw⟩ => by
    obtain ⟨q, hq, rfl⟩ := exists_collarPlace_eq hz hz1
    exact ⟨q, hq, hzw⟩

/-- **The map of a collared body.** -/
theorem exists_collarMap (hn : n = 1 ∨ n = -1) {X : Type*} [TopologicalSpace X]
    {β : ℂ × ℂ → X} (hβc : ContinuousOn β (levelBody n)) (hβi : InjOn β (levelBody n))
    {G : ℝ × ℝ × ℂ → X} (hGc : ContinuousOn G capCollar)
    (hends : ∀ t ∈ Icc (0 : ℝ) 4, ∀ b ∈ closedBall (0 : ℂ) 1,
      G (t, -Real.pi, b) = G (t, Real.pi, b))
    (h0 : ∀ q ∈ capCollar, q.1 = 0 → G q = β (levelKink n (collarPlace q)))
    (hGi : ∀ q ∈ capCollar, ∀ q' ∈ capCollar, G q = G q' →
      collarPlace q = collarPlace q')
    (hmeet : ∀ q ∈ capCollar, ∀ w ∈ levelBody n, G q = β w → q.1 = 0) :
    ∃ B : ℂ × ℂ → X, ContinuousOn B (collaredBody n) ∧ InjOn B (collaredBody n) ∧
      EqOn B β (levelBody n) ∧ ∀ q ∈ capCollar, B (levelKink n (collarPlace q)) = G q := by
  classical
  have hKc : IsCompact capCollar :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hpc : ContinuousOn (fun q => levelKink n (collarPlace q)) capCollar :=
    (continuousOn_levelKink n).comp (by unfold collarPlace loopPoint; fun_prop)
      fun q hq => collarPlace_mem hq
  have hfib : ∀ q ∈ capCollar, ∀ q' ∈ capCollar,
      levelKink n (collarPlace q) = levelKink n (collarPlace q') → G q = G q' := by
    rintro ⟨t, a, b⟩ hq ⟨t', a', b'⟩ hq' he
    obtain ⟨rfl, rfl, rfl | ⟨h, h'⟩⟩ := eq_of_collarPlace_eq hq hq'
      ((isLevelled_levelKink hn).isHandleMap.injOn (collarPlace_mem hq) (collarPlace_mem hq') he)
    · rfl
    · have := hends t hq.1 b hq.2.2
      rcases (abs_eq Real.pi_pos.le).1 h with rfl | rfl <;>
        rcases (abs_eq Real.pi_pos.le).1 h' with rfl | rfl <;>
        first | rfl | exact this | exact this.symm
  obtain ⟨g, hgc, hg⟩ := exists_continuousOn_descend hKc hpc hGc hfib
  set Q := (fun q => levelKink n (collarPlace q)) '' capCollar with hQ
  let B : ℂ × ℂ → X := fun w => if w ∈ levelBody n then β w else g w
  have hBβ : EqOn B β (levelBody n) := fun w hw => if_pos hw
  have hBG : ∀ q ∈ capCollar, B (levelKink n (collarPlace q)) = G q := fun q hq => by
    simp only [B]
    split_ifs with h
    · exact (h0 q hq ((levelKink_collar_mem_iff hq).1 h)).symm
    · exact hg hq
  have hset : collaredBody n = levelBody n ∪ Q := subset_antisymm
    (fun w hw => (collaredBody_cases hw).imp_right fun ⟨q, hq, he⟩ => ⟨q, hq, he⟩)
    (union_subset subset_union_left (by
      rintro _ ⟨q, hq, rfl⟩
      exact Or.inr ⟨_, ⟨collarPlace_mem hq,
        show 1 / 2 ≤ ‖(collarPlace q).1‖ by
          rw [norm_collarPlace_fst hq]; linarith [hq.1.2]⟩, rfl⟩))
  refine ⟨B, ?_, ?_, hBβ, hBG⟩ <;> rw [hset]
  · refine (hβc.congr hBβ).union_of_isClosed (hgc.congr ?_) (isClosed_levelBody n)
      (hKc.image_of_continuousOn hpc).isClosed
    rintro _ ⟨q, hq, rfl⟩
    exact (hBG q hq).trans (hg hq).symm
  rintro w (hw | ⟨q, hq, rfl⟩) w' (hw' | ⟨q', hq', rfl⟩) he
  · rw [hBβ hw, hBβ hw'] at he
    exact hβi hw hw' he
  · rw [hBβ hw, hBG q' hq'] at he
    have h1 := hmeet q' hq' w hw he.symm
    exact hβi hw ((levelKink_collar_mem_iff hq').2 h1) (he.trans (h0 q' hq' h1))
  · rw [hBG q hq, hBβ hw'] at he
    have h1 := hmeet q hq w' hw' he
    exact hβi ((levelKink_collar_mem_iff hq).2 h1) hw' ((h0 q hq h1).symm.trans he)
  · rw [hBG q hq, hBG q' hq'] at he
    exact congrArg (levelKink n) (hGi q hq q' hq' he)

end CapModel

end DiscEmbedding
