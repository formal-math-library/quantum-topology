/-
The arcs of a bordered pointed Heegaard diagram closed up through the disc.
-/
import Canon.Lemmas.BorderedFloer.PointedDiagram.Closing
import Canon.Lemmas.BorderedFloer.PointedDiagram.Plane

/-!
# Loops through the disc

## Main results

* `BorderedFloer.FilledArcs.exists_loop`: an arc closed up by a segment.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace BorderedFloer

variable {F X : Type*} [TopologicalSpace F] [TopologicalSpace X]

/-- Two embedded arcs `c` with their ends at the ends of the axes of a plane `E`, otherwise outside
the unit disc. -/
structure FilledArcs (E : ℂ → X) (j : F → X) (c : Fin 2 → I → F) (τ : Fin 4 ≃ Fin 2 × Fin 2) :
    Prop where
  /-- The plane is open in the surface. -/
  isOpenEmbedding : IsOpenEmbedding E
  /-- The outside of the disc is embedded. -/
  isEmbedding : IsEmbedding j
  /-- It is the outside of the disc. -/
  range_eq : range j = (E '' ball 0 1)ᶜ
  /-- The arcs are embedded. -/
  arc : ∀ s, IsEmbedding (c s)
  /-- The arcs are disjoint. -/
  disjoint : Disjoint (range (c 0)) (range (c 1))
  /-- The ends of the arcs. -/
  apply_end : ∀ k, j (c (τ k).1 ((![0, 1] : Fin 2 → I) (τ k).2)) = E ((-Complex.I) ^ (k : ℕ))
  /-- The arcs follow the axes away from the disc. -/
  mem_iff : ∀ s z, 1 ≤ ‖z‖ → (E z ∈ j '' range (c s) ↔
    ∃ k, (τ k).1 = s ∧ z = ‖z‖ * (-Complex.I) ^ (k : ℕ))

/-- A chord of the unit disc has only its ends on the circle. -/
theorem eq_or_eq_of_mem_segment {v v' z : ℂ} (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) (hne : v ≠ v')
    (hz : z ∈ segment ℝ v v') (h1 : 1 ≤ ‖z‖) : z = v ∨ z = v' := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
  by_contra! h0
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [zero_add] at hpq
    exact h0.2 (by simp [hpq])
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [add_zero] at hpq
    exact h0.1 (by simp [hpq])
  exact h1.not_gt (norm_combo_lt_of_ne hv.le hv'.le hne (hp.lt_of_ne' hp0) (hq.lt_of_ne' hq0) hpq)

namespace FilledArcs

variable {E : ℂ → X} {j : F → X} {c : Fin 2 → I → F} {τ : Fin 4 ≃ Fin 2 × Fin 2}
  (h : FilledArcs E j c τ)
include h

/-- An arc from one end to the other. -/
theorem exists_path {k k' : Fin 4} (hk : k ≠ k') (hs : (τ k).1 = (τ k').1) :
    ∃ Q : ℝ → X, ContinuousOn Q (Icc (-1) 1) ∧ InjOn Q (Icc (-1) 1) ∧
      Q (-1) = E ((-Complex.I) ^ (k : ℕ)) ∧ Q 1 = E ((-Complex.I) ^ (k' : ℕ)) ∧
      Q '' Icc (-1) 1 = j '' range (c (τ k).1) := by
  have hi : (τ k).2 ≠ (τ k').2 := fun hi => hk (τ.injective (Prod.ext hs hi))
  obtain ⟨ε, hε, hk0, hk1⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (((![0, 1] : Fin 2 → I) (τ k).2 : I) : ℝ) = (1 - ε) / 2 ∧
      (((![0, 1] : Fin 2 → I) (τ k').2 : I) : ℝ) = (1 + ε) / 2 := by
    generalize (τ k).2 = i, (τ k').2 = i' at hi
    fin_cases i <;> fin_cases i'
    exacts [absurd rfl hi, ⟨1, .inl rfl, by norm_num, by norm_num⟩,
      ⟨-1, .inr rfl, by norm_num, by norm_num⟩, absurd rfl hi]
  let q : ℝ → I := fun x => projIcc 0 1 zero_le_one ((1 + ε * x) / 2)
  have hq : ∀ x ∈ Icc (-1 : ℝ) 1, (q x : ℝ) = (1 + ε * x) / 2 := fun x hx => by
    have : (1 + ε * x) / 2 ∈ Icc (0 : ℝ) 1 := by
      rcases hε with rfl | rfl <;> constructor <;> linarith [hx.1, hx.2]
    simp only [q, projIcc_of_mem _ this]
  have hqc : Continuous q := continuous_projIcc.comp (by fun_prop)
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨fun x => j (c (τ k).1 (q x)), (h.isEmbedding.continuous.comp
    ((h.arc _).continuous.comp hqc)).continuousOn, fun x hx y hy hxy => ?_, ?_, ?_, ?_⟩
  · have := congrArg Subtype.val ((h.arc _).injective (h.isEmbedding.injective hxy))
    rw [hq x hx, hq y hy] at this
    exact mul_left_cancel₀ hε0 (by linarith)
  · rw [← h.apply_end]
    refine congrArg j (congrArg (c _) (Subtype.ext ?_))
    rw [hq _ (by norm_num), hk0]
    ring
  · rw [← h.apply_end, ← hs]
    refine congrArg j (congrArg (c _) (Subtype.ext ?_))
    rw [hq _ (by norm_num), hk1]
    ring
  · ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      have ht : ε * (2 * t - 1) ∈ Icc (-1 : ℝ) 1 := by
        have := t.2
        rcases hε with rfl | rfl <;> constructor <;> linarith [this.1, this.2]
      refine ⟨_, ht, ?_⟩
      refine congrArg j (congrArg (c _) (Subtype.ext ?_))
      rw [hq _ ht]
      linear_combination (2 * (t : ℝ) - 1) / 2 * hε2

/-- **An arc closed up by a segment** in the disc. -/
theorem exists_loop [T2Space X] {k k' : Fin 4} (hk : k ≠ k') (hs : (τ k).1 = (τ k').1) :
    ∃ γ : Circle → X, IsEmbedding γ ∧ range γ =
        E '' segment ℝ ((-Complex.I) ^ (k : ℕ)) ((-Complex.I) ^ (k' : ℕ)) ∪ j '' range (c (τ k).1) ∧
      (∀ y, j y ∈ range γ ↔ y ∈ range (c (τ k).1)) ∧ ∀ w : Circle, 0 ≤ (w : ℂ).re →
        γ w = E (((1 - (w : ℂ).im) / 2 : ℝ) • (-Complex.I) ^ (k : ℕ) +
          ((1 + (w : ℂ).im) / 2 : ℝ) • (-Complex.I) ^ (k' : ℕ)) := by
  obtain ⟨Q, hQc, hQi, hQ0, hQ1, hQr⟩ := h.exists_path hk hs
  have hn : ∀ k : ℕ, ‖(-Complex.I) ^ k‖ = 1 := fun k => by simp
  have hne : (-Complex.I) ^ (k : ℕ) ≠ (-Complex.I) ^ (k' : ℕ) := fun he => by
    have h0 : (-1 : ℝ) = 1 := hQi (by norm_num) (by norm_num) (by rw [hQ0, hQ1, he])
    norm_num at h0
  set v := (-Complex.I) ^ (k : ℕ)
  set v' := (-Complex.I) ^ (k' : ℕ)
  let L : ℝ → ℂ := fun x => ((1 - x) / 2 : ℝ) • v + ((1 + x) / 2 : ℝ) • v'
  have hLc : Continuous L := by fun_prop
  have hLi : Function.Injective L := fun x y hxy => by
    have h0 : ((x - y) / 2 : ℝ) • (v' - v) = 0 := by
      have : L x - L y = 0 := sub_eq_zero.2 hxy
      simp only [L] at this
      rw [← this]
      module
    rcases smul_eq_zero.1 h0 with h0 | h0
    · linarith
    · exact absurd (sub_eq_zero.1 h0).symm hne
  have hL0 : L (-1) = v := by simp [L]
  have hL1 : L 1 = v' := by simp [L]
  have hseg : L '' Icc (-1) 1 = segment ℝ v v' := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, _, by linarith [hx.2], by linarith [hx.1], by ring, rfl⟩
    · rintro ⟨p, q, hp, hq, hpq, rfl⟩
      refine ⟨q - p, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [L]
      congr 2 <;> linarith
  obtain ⟨h1, h2⟩ := isEmbedding_closeUp (P := E ∘ L)
    (h.isOpenEmbedding.continuous.comp hLc).continuousOn
    hQc ((h.isOpenEmbedding.injective.comp hLi).injOn) hQi
    (by rw [hQ1, Function.comp_apply, hL1]) (by rw [hQ0, Function.comp_apply, hL0])
    fun x hx y hy hxy => by
      have hy' : Q y ∈ (E '' ball 0 1)ᶜ := h.range_eq.subset (image_subset_range _ _
        (hQr.subset ⟨y, hy, rfl⟩))
      have h1 : 1 ≤ ‖L x‖ := not_lt.1 fun hlt => hy' ⟨_, mem_ball_zero_iff.2 hlt, hxy⟩
      rcases eq_or_eq_of_mem_segment (hn k) (hn k') hne (hseg.subset ⟨x, hx, rfl⟩) h1 with h2 | h2
      exacts [.inr (hLi (h2.trans hL0.symm)), .inl (hLi (h2.trans hL1.symm))]
  rw [image_comp, hseg, hQr] at h2
  refine ⟨_, h1, h2, fun y => ⟨fun hy => ?_, fun hy => h2 ▸ Or.inr ⟨y, hy, rfl⟩⟩,
    fun w hw => if_pos hw⟩
  rcases h2.subset hy with ⟨z, hz, hzy⟩ | hy
  swap
  · exact h.isEmbedding.injective.mem_set_image.1 hy
  have hz1 : 1 ≤ ‖z‖ := not_lt.1 fun hlt =>
    h.range_eq.subset (mem_range_self y) ⟨z, mem_ball_zero_iff.2 hlt, hzy⟩
  rw [← h.isEmbedding.injective.mem_set_image, ← hQr, ← hzy]
  rcases eq_or_eq_of_mem_segment (hn k) (hn k') hne hz hz1 with rfl | rfl
  exacts [⟨-1, by norm_num, hQ0⟩, ⟨1, by norm_num, hQ1⟩]

end FilledArcs

end BorderedFloer
