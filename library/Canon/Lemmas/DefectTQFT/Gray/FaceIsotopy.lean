/-
Piecewise linear rigidity of a face with markers.
-/
import Canon.Lemmas.DefectTQFT.Gray.Blend
import Canon.Lemmas.DefectTQFT.Gray.Comparable
import Canon.Lemmas.DefectTQFT.Gray.MarkerMap

/-!
# Deforming a face map that keeps markers to the identity

A face with levels `s` and markers `p 0 s ≤ … ≤ p N s` along each level has self maps
`(x, s) ↦ (a (x, s), b s)` that are increasing in `x` and in `s` and carry markers to markers.
Such a map is joined to the identity by a piecewise affine family of maps of the same kind: the
levels follow the blend of `s` and `b s`, the markers are moved along by interpolation, and what
remains fixes every marker and is blended with the identity.

## Main results

* `DefectTQFT.levelBlend`: the path of levels.
* `DefectTQFT.IsFacePath`: a family joining a face map to the identity over this path.
* `DefectTQFT.exists_face_isotopy`.
-/

open Set

namespace DefectTQFT

/-- The level of `s` at time `t` on the way to `b s`, in coordinates `(s, t)`. -/
noncomputable def levelBlend (b : ℝ → ℝ) (e : Fin 2 → ℝ) : ℝ := blend 1 (e 1) (e 0) (b (e 0))

/-- A self map of a face that keeps markers, with everything outside the unit square fixed. -/
structure FaceSymmetry (N : ℕ) (p : ℕ → ℝ → ℝ) (a : ℝ × ℝ → ℝ) (b : ℝ → ℝ) : Prop where
  pa_marker : ∀ k ≤ N, IsPiecewiseAffine (p k)
  marker_clamp : ∀ k ≤ N, ∀ s, p k (max 0 (min 1 s)) = p k s
  marker_zero : ∀ s, p 0 s = 0
  marker_last : ∀ s, p N s = 1
  marker_mono : ∀ k < N, ∀ s, p k s ≤ p (k + 1) s
  pa_fst : IsPiecewiseAffine a
  pa_snd : IsPiecewiseAffine b
  strictMono_fst : ∀ s, StrictMono fun x => a (x, s)
  strictMono_snd : StrictMono b
  fst_outside : ∀ x s, x ≤ 0 ∨ 1 ≤ x → a (x, s) = x
  snd_outside : ∀ s, s ≤ 0 ∨ 1 ≤ s → b s = s
  keeps_marker : ∀ k ≤ N, ∀ s, a (p k s, s) = p k (b s)
  keeps_gap : ∀ k < N, ∀ s, ∀ s' ∈ uIcc s (b s), p k s = p (k + 1) s ↔ p k s' = p (k + 1) s'

/-- A piecewise affine family of increasing maps of the interval, over the path of levels, from
the identity to the map `(x, s) ↦ (a (x, s), b s)` of the face, blended straight at both ends. -/
structure IsFacePath (a : ℝ × ℝ → ℝ) (b : ℝ → ℝ) (A : ℝ × (Fin 2 → ℝ) → ℝ) : Prop where
  pa_fst : IsPiecewiseAffine A
  strictMono_fst : ∀ e, StrictMono fun x => A (x, e)
  surjective_fst : ∀ e, Function.Surjective fun x => A (x, e)
  fst_outside : ∀ x e, x ≤ 0 ∨ 1 ≤ x → A (x, e) = x
  fst_zero : ∀ x s, A (x, ![s, 0]) = x
  fst_one : ∀ x s, A (x, ![s, 1]) = a (x, s)
  fst_edge : ∀ x e, e 0 ≤ 0 ∨ 1 ≤ e 0 → A (x, e) = blend 1 (e 1) x (a (x, e 0))
  pa_snd : IsPiecewiseAffine b
  strictMono_snd : StrictMono b
  snd_outside : ∀ s, s ≤ 0 ∨ 1 ≤ s → b s = s

variable {N : ℕ} {p : ℕ → ℝ → ℝ} {a : ℝ × ℝ → ℝ} {b : ℝ → ℝ}

/-- An increasing map of the line that fixes everything outside the unit interval moves no point
by more than one. -/
theorem abs_sub_le_one_of_fixed_outside {f : ℝ → ℝ} (hf : StrictMono f)
    (h : ∀ s, s ≤ 0 ∨ 1 ≤ s → f s = s) (s : ℝ) : |s - f s| ≤ 1 := by
  by_cases hs : s ≤ 0 ∨ 1 ≤ s
  · rw [h s hs, sub_self, abs_zero]; exact zero_le_one
  · rw [not_or, not_le, not_le] at hs
    have h0 := hf hs.1
    have h1 := hf hs.2
    rw [h 0 (.inl le_rfl)] at h0
    rw [h 1 (.inr le_rfl)] at h1
    rw [abs_le]; constructor <;> linarith

/-- The level map moves no point by more than one. -/
theorem FaceSymmetry.abs_snd_sub (h : FaceSymmetry N p a b) (s : ℝ) : |s - b s| ≤ 1 :=
  abs_sub_le_one_of_fixed_outside h.strictMono_snd h.snd_outside s

/-- The path of levels is piecewise affine. -/
theorem isPiecewiseAffine_levelBlend (hb : IsPiecewiseAffine b) :
    IsPiecewiseAffine (levelBlend b) :=
  IsPiecewiseAffine.blend 1 (IsPiecewiseAffine.id.apply 1) (IsPiecewiseAffine.id.apply 0)
    (hb.comp (IsPiecewiseAffine.id.apply 0))

/-- The markers along the path of levels depend only on the point clamped into the square. -/
theorem FaceSymmetry.marker_levelBlend_clamp (h : FaceSymmetry N p a b) {k : ℕ} (hk : k ≤ N)
    (e : Fin 2 → ℝ) :
    p k (levelBlend b (fun i => max 0 (min 1 (e i)))) = p k (levelBlend b e) := by
  have ht : levelBlend b (fun i => max 0 (min 1 (e i))) =
      levelBlend b ![max 0 (min 1 (e 0)), e 1] := by
    simp only [levelBlend, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases le_total (e 1) 0 with h0 | h0
    · rw [max_eq_left ((min_le_right _ _).trans h0), blend_zero (h.abs_snd_sub _), blend_eq_left]
      exact (h.abs_snd_sub _).trans (by linarith)
    rcases le_total 1 (e 1) with h1 | h1
    · rw [min_eq_left h1, max_eq_right zero_le_one]
      simp only [blend]
      rw [max_eq_right (show (1 : ℝ) * (1 - 1) ≤ 0 by linarith),
        max_eq_right (show (1 : ℝ) * (1 - e 1) ≤ 0 by linarith)]
    · rw [min_eq_right h1, max_eq_right h0]
  rw [ht]
  simp only [levelBlend, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hs : e 0 ≤ 0 ∨ 1 ≤ e 0
  · have hc : max 0 (min 1 (e 0)) ≤ 0 ∨ 1 ≤ max 0 (min 1 (e 0)) := by
      rcases hs with hs | hs
      · exact .inl (max_le le_rfl ((min_le_right _ _).trans hs))
      · exact .inr (le_max_of_le_right (le_min le_rfl hs))
    rw [h.snd_outside _ hc, h.snd_outside _ hs, blend_self, blend_self, h.marker_clamp k hk]
  · rw [not_or, not_le, not_le] at hs
    rw [min_eq_right hs.2.le, max_eq_right hs.1.le]

/-- The gaps along the path of levels are comparable to those at the start. -/
theorem FaceSymmetry.exists_markerPair (h : FaceSymmetry N p a b) :
    ∃ ε M : ℝ, MarkerPair N (fun k e => p k (e 0)) (fun k e => p k (levelBlend b e)) ε M ∧
      MarkerPair N (fun k (e : Fin 2 → ℝ) => p k (e 0)) (fun k e => p k (e 0)) ε M := by
  classical
  have main : ∀ k : Fin N, ∃ M : ℝ, 0 < M ∧ ∀ e : Fin 2 → ℝ,
      (p (k + 1) (levelBlend b e) - p k (levelBlend b e) ≤
          M * (p (k + 1) (e 0) - p k (e 0))) ∧
        p (k + 1) (e 0) - p k (e 0) ≤
          M * (p (k + 1) (levelBlend b e) - p k (levelBlend b e)) := by
    intro k
    have hk := k.2
    have hl := isPiecewiseAffine_levelBlend h.pa_snd
    have hg : IsPiecewiseAffine fun e : Fin 2 → ℝ =>
        p (k + 1) (levelBlend b e) - p k (levelBlend b e) :=
      ((h.pa_marker _ hk).comp hl).sub ((h.pa_marker _ hk.le).comp hl)
    have hg₀ : IsPiecewiseAffine fun e : Fin 2 → ℝ => p (k + 1) (e 0) - p k (e 0) :=
      ((h.pa_marker _ hk).comp (IsPiecewiseAffine.id.apply 0)).sub
        ((h.pa_marker _ hk.le).comp (IsPiecewiseAffine.id.apply 0))
    have hiff : ∀ e : Fin 2 → ℝ,
        (p k (e 0) = p (k + 1) (e 0) ↔ p k (levelBlend b e) = p (k + 1) (levelBlend b e)) :=
      fun e => h.keeps_gap k hk _ _ (blend_mem_uIcc _ _ _ _)
    obtain ⟨M₁, hM₁, h₁⟩ := exists_le_mul_of_zero_imp hg hg₀ (l := 0) (u := 1)
      (fun e _ => sub_nonneg.2 (h.marker_mono k hk _))
      (fun e _ he => sub_eq_zero.2 ((hiff e).1 (sub_eq_zero.1 he).symm).symm)
    obtain ⟨M₂, hM₂, h₂⟩ := exists_le_mul_of_zero_imp hg₀ hg (l := 0) (u := 1)
      (fun e _ => sub_nonneg.2 (h.marker_mono k hk _))
      (fun e _ he => sub_eq_zero.2 ((hiff e).2 (sub_eq_zero.1 he).symm).symm)
    refine ⟨M₁ + M₂, by linarith, fun e => ?_⟩
    have hmem : (fun i => max 0 (min 1 (e i))) ∈ Icc (0 : Fin 2 → ℝ) 1 :=
      ⟨fun i => le_max_left _ _, fun i => max_le zero_le_one (min_le_left _ _)⟩
    have c₁ := h₁ _ hmem
    have c₂ := h₂ _ hmem
    simp only [h.marker_levelBlend_clamp hk, h.marker_levelBlend_clamp hk.le,
      h.marker_clamp _ hk, h.marker_clamp _ hk.le] at c₁ c₂
    have n₁ : (0 : ℝ) ≤ p (k + 1) (e 0) - p k (e 0) := sub_nonneg.2 (h.marker_mono k hk _)
    have n₂ : (0 : ℝ) ≤ p (k + 1) (levelBlend b e) - p k (levelBlend b e) :=
      sub_nonneg.2 (h.marker_mono k hk _)
    constructor <;> nlinarith
  choose M hM hbound using main
  set B : ℝ := 1 + ∑ k, M k with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => (hM k).le)
  have hMB : ∀ k, M k ≤ B := fun k =>
    (Finset.single_le_sum (fun j _ => (hM j).le) (Finset.mem_univ k)).trans (by linarith)
  refine ⟨B⁻¹, B, ?_, ?_⟩
  · refine ⟨by positivity, by linarith, fun k hk e => h.marker_mono k hk _, fun k hk e => ?_,
      fun k hk e => ?_⟩
    · have hb2 := (hbound ⟨k, hk⟩ e).2
      have n₂ : (0 : ℝ) ≤ p (k + 1) (levelBlend b e) - p k (levelBlend b e) :=
        sub_nonneg.2 (h.marker_mono k hk _)
      show B⁻¹ * (p (k + 1) (e 0) - p k (e 0)) ≤
        p (k + 1) (levelBlend b e) - p k (levelBlend b e)
      rw [inv_mul_le_iff₀ (by linarith)]
      exact hb2.trans (mul_le_mul_of_nonneg_right (hMB _) n₂)
    · have n₁ : (0 : ℝ) ≤ p (k + 1) (e 0) - p k (e 0) := sub_nonneg.2 (h.marker_mono k hk _)
      exact (hbound ⟨k, hk⟩ e).1.trans (mul_le_mul_of_nonneg_right (hMB _) n₁)
  · refine ⟨by positivity, by linarith, fun k hk e => h.marker_mono k hk _, fun k hk e => ?_,
      fun k hk e => ?_⟩
    · have n₁ : (0 : ℝ) ≤ p (k + 1) (e 0) - p k (e 0) := sub_nonneg.2 (h.marker_mono k hk _)
      exact mul_le_of_le_one_left n₁ (inv_le_one_of_one_le₀ hB1)
    · have n₁ : (0 : ℝ) ≤ p (k + 1) (e 0) - p k (e 0) := sub_nonneg.2 (h.marker_mono k hk _)
      exact le_mul_of_one_le_left n₁ hB1

/-- A marker keeping map of the face is joined to the identity by a piecewise affine family of
maps keeping markers, each strictly increasing and onto along every level, the levels following
the blend, everything outside the interval staying fixed. -/
theorem exists_face_isotopy (h : FaceSymmetry N p a b) :
    ∃ A : ℝ × (Fin 2 → ℝ) → ℝ, IsPiecewiseAffine A ∧
      (∀ e, StrictMono fun x => A (x, e)) ∧ (∀ e, Function.Surjective fun x => A (x, e)) ∧
      (∀ x e, x ≤ 0 ∨ 1 ≤ x → A (x, e) = x) ∧
      (∀ x s, A (x, ![s, 0]) = x) ∧ (∀ x s, A (x, ![s, 1]) = a (x, s)) ∧
      (∀ k ≤ N, ∀ e, A (p k (e 0), e) = p k (levelBlend b e)) ∧
      ∀ x e, b (e 0) = e 0 → A (x, e) = blend 1 (e 1) x (a (x, e 0)) := by
  obtain ⟨ε, M, hq, hp⟩ := h.exists_markerPair
  set P : ℕ → (Fin 2 → ℝ) → ℝ := fun k e => p k (e 0) with hP
  set Q : ℕ → (Fin 2 → ℝ) → ℝ := fun k e => p k (levelBlend b e) with hQ
  have hPa : ∀ k ≤ N, IsPiecewiseAffine (P k) :=
    fun k hk => (h.pa_marker k hk).comp (IsPiecewiseAffine.id.apply 0)
  have hQa : ∀ k ≤ N, IsPiecewiseAffine (Q k) :=
    fun k hk => (h.pa_marker k hk).comp (isPiecewiseAffine_levelBlend h.pa_snd)
  set G₀ := markerMap N P P ε M
  set G₁ := markerMap N P Q ε M
  have g₀ := isPiecewiseAffine_markerMap hp hPa hPa
  have g₁ := isPiecewiseAffine_markerMap hq hPa hQa
  have m₀ : ∀ e, StrictMono fun x => G₀ (x, e) := strictMono_markerMap hp
  have m₁ : ∀ e, StrictMono fun x => G₁ (x, e) := strictMono_markerMap hq
  have s₀ : ∀ e, Function.Surjective fun x => G₀ (x, e) :=
    surjective_markerMap hp g₀.continuous
  have s₁ : ∀ e, Function.Surjective fun x => G₁ (x, e) :=
    surjective_markerMap hq g₁.continuous
  have i₀ := isPiecewiseAffine_fibreInverse g₀ m₀ s₀
  have i₁ := isPiecewiseAffine_fibreInverse g₁ m₁ s₁
  -- the interpolating family, equal to the identity at the start
  set Φ : ℝ × (Fin 2 → ℝ) → ℝ := fun z => G₁ (fibreInverse G₀ z, z.2)
  have hΦ : IsPiecewiseAffine Φ := g₁.comp (i₀.prodMk IsPiecewiseAffine.snd)
  -- what remains at the end, fixing every marker
  set r : ℝ × (Fin 2 → ℝ) → ℝ := fun z =>
    G₀ (fibreInverse G₁ (a (z.1, z.2 0), ![z.2 0, 1]), ![z.2 0, 1])
  have he₁ : IsPiecewiseAffine fun z : ℝ × (Fin 2 → ℝ) => (![z.2 0, 1] : Fin 2 → ℝ) := by
    refine IsPiecewiseAffine.pi fun i => ?_
    fin_cases i
    · exact IsPiecewiseAffine.snd.apply 0
    · exact IsPiecewiseAffine.const (1 : ℝ)
  have hr : IsPiecewiseAffine r :=
    g₀.comp ((i₁.comp ((h.pa_fst.comp (IsPiecewiseAffine.fst.prodMk
      (IsPiecewiseAffine.snd.apply 0))).prodMk he₁)).prodMk he₁)
  have mr : ∀ e, StrictMono fun x => r (x, e) := fun e x y hxy => by
    refine m₀ _ ((m₁ ![e 0, 1]).lt_iff_lt.1 ?_)
    simp only [apply_fibreInverse s₁]
    exact h.strictMono_fst _ hxy
  have r_out : ∀ x e, x ≤ 0 ∨ 1 ≤ x → r (x, e) = x := by
    intro x e hx
    have key : ∀ (q : ℕ → (Fin 2 → ℝ) → ℝ) (hq' : MarkerPair N P q ε M),
        (∀ e, q 0 e = 0) → (∀ e, q N e = 1) → ∀ e, markerMap N P q ε M (x, e) = x := by
      intro q hq' h0 hN e
      rcases hx with hx | hx
      · rw [markerMap_of_le hq' (by rw [hP]; exact hx.trans_eq (h.marker_zero _).symm), h0]
        simp [hP, h.marker_zero]
      · rw [markerMap_of_ge hq' (by rw [hP]; exact (h.marker_last _).trans_le hx), hN]
        simp [hP, h.marker_last]
    have k₁ := key Q hq (fun e => h.marker_zero _) (fun e => h.marker_last _)
    have k₀ := key P hp (fun e => h.marker_zero _) (fun e => h.marker_last _)
    have hi : fibreInverse G₁ (x, ![e 0, 1]) = x := by
      conv_lhs => rw [← k₁ ![e 0, 1]]
      exact fibreInverse_apply m₁ x _
    simp only [r, h.fst_outside x _ hx, hi]
    exact k₀ _
  refine ⟨fun z => Φ (blend 1 (z.2 1) z.1 (r z), z.2),
    hΦ.comp ((IsPiecewiseAffine.blend 1 (IsPiecewiseAffine.snd.apply 1) IsPiecewiseAffine.fst
      hr).prodMk IsPiecewiseAffine.snd), fun e x y hxy => ?_, fun e => ?_, fun x e hx => ?_,
    fun x s => ?_, fun x s => ?_, fun k hk e => ?_, fun x e he => ?_⟩
  · refine m₁ e ((m₀ e).lt_iff_lt.1 ?_)
    simp only [apply_fibreInverse s₀]
    exact blend_lt_blend hxy (mr e hxy)
  · intro y
    have hc : Continuous fun x => blend 1 (e 1) x (r (x, e)) :=
      ((IsPiecewiseAffine.blend 1 (IsPiecewiseAffine.snd.apply 1) IsPiecewiseAffine.fst
        hr).continuous.comp (continuous_id.prodMk continuous_const) : _)
    set w := G₀ (fibreInverse G₁ (y, e), e)
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hc.continuousOn (a := min w 0) (b := max w 1)
      (Icc_subset_uIcc (show w ∈ Icc _ _ from
        ⟨by rw [r_out _ _ (.inl (min_le_right w 0)), blend_self]; exact min_le_left _ _,
          by rw [r_out _ _ (.inr (le_max_right w 1)), blend_self]; exact le_max_left _ _⟩))
    refine ⟨x, ?_⟩
    simp only at hx ⊢
    simp only [Φ, hx, w, fibreInverse_apply m₀, apply_fibreInverse s₁]
  · simp only [r_out x e hx, blend_self]
    have k : ∀ (q : ℕ → (Fin 2 → ℝ) → ℝ) (hq' : MarkerPair N P q ε M),
        (∀ e, q 0 e = 0) → (∀ e, q N e = 1) → markerMap N P q ε M (x, e) = x := by
      intro q hq' h0 hN
      rcases hx with hx | hx
      · rw [markerMap_of_le hq' (by rw [hP]; exact hx.trans_eq (h.marker_zero _).symm), h0]
        simp [hP, h.marker_zero]
      · rw [markerMap_of_ge hq' (by rw [hP]; exact (h.marker_last _).trans_le hx), hN]
        simp [hP, h.marker_last]
    have hi : fibreInverse G₀ (x, e) = x := by
      conv_lhs => rw [← k P hp (fun e => h.marker_zero _) (fun e => h.marker_last _)]
      exact fibreInverse_apply m₀ x _
    show G₁ (fibreInverse G₀ (x, e), e) = x
    rw [hi]
    exact k Q hq (fun e => h.marker_zero _) (fun e => h.marker_last _)
  · have hbl : blend 1 0 x (r (x, ![s, 0])) = x := by
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · refine blend_zero ?_
        have h0 := (mr ![s, 0]).monotone hx.1.le
        have h1 := (mr ![s, 0]).monotone hx.2.le
        simp only [r_out 0 _ (.inl le_rfl), r_out 1 _ (.inr le_rfl)] at h0 h1
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      · have hx' : x ≤ 0 ∨ 1 ≤ x := by
          by_contra hc
          rw [not_or, not_le, not_le] at hc
          exact hx ⟨hc.1, hc.2⟩
        rw [r_out x _ hx', blend_self]
    have hG : ∀ y, G₁ (y, ![s, 0]) = G₀ (y, ![s, 0]) := by
      have hlev : ∀ k, Q k ![s, 0] = P k ![s, 0] := fun k => by
        simp only [hP, hQ, levelBlend, Matrix.cons_val_zero, Matrix.cons_val_one,
          blend_zero (h.abs_snd_sub s)]
      intro y
      have hpart : ∀ k, markerPart P Q ε M k (y, ![s, 0]) = markerPart P P ε M k (y, ![s, 0]) :=
        fun k => by
          induction k with
          | zero => simp only [markerPart, hlev]
          | succ k ih => simp only [markerPart, ih, hlev]
      simp only [G₀, G₁, markerMap, hpart, hlev]
    simp only [Φ, Matrix.cons_val_one, Matrix.cons_val_zero, hbl, hG]
    exact apply_fibreInverse s₀ x _
  · simp only [Φ, Matrix.cons_val_one, Matrix.cons_val_zero, blend_one, r,
      fibreInverse_apply m₀, apply_fibreInverse s₁]
  · have hlev : levelBlend b ![e 0, 1] = b (e 0) := by
      simp [levelBlend, blend_one]
    have hr1 : r (p k (e 0), e) = p k (e 0) := by
      simp only [r, h.keeps_marker k hk]
      have h1 : G₁ (P k ![e 0, 1], ![e 0, 1]) = p k (b (e 0)) := by
        exact (markerMap_marker hq hk _).trans (by simp only [hQ, hlev])
      conv_lhs => rw [← h1, fibreInverse_apply m₁]
      simp only [G₀, markerMap_marker hp hk]
      simp [hP]
    have hi : fibreInverse G₀ (p k (e 0), e) = p k (e 0) := by
      have : G₀ (P k e, e) = p k (e 0) := markerMap_marker hp hk e
      conv_lhs => rw [← this, fibreInverse_apply m₀]
    simp only [hr1, blend_self, Φ, hi]
    exact markerMap_marker hq hk e
  · have hG : ∀ e : Fin 2 → ℝ, b (e 0) = e 0 → ∀ y, G₁ (y, e) = G₀ (y, e) := by
      intro e he y
      have hlev : ∀ k, Q k e = P k e := fun k => by
        simp only [hP, hQ, levelBlend, he, blend_self]
      have hpart : ∀ k, markerPart P Q ε M k (y, e) = markerPart P P ε M k (y, e) :=
        fun k => by
          induction k with
          | zero => simp only [markerPart, hlev]
          | succ k ih => simp only [markerPart, ih, hlev]
      simp only [G₀, G₁, markerMap, hpart, hlev]
    have hr' : r (x, e) = a (x, e 0) := by
      have := hG ![e 0, 1] (by simpa using he) (fibreInverse G₁ (a (x, e 0), ![e 0, 1]))
      simp only [r, ← this, apply_fibreInverse s₁]
    simp only [Φ, hG e he, apply_fibreInverse s₀, hr']

end DefectTQFT
