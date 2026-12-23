/-
Transport of orientations for maps that are near an operator with one more unknown.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.PinchedMaps

/-!
# Transport near operators with one more unknown

Maps of other sections are near a path of operators with one more unknown `x` and one more equation
`m u = κ x`.  Where `κ` is large `x` is small, so the maps are near the path itself and transport
as it does.  While `κ` grows from zero they transport with the sign of `m z`, where `z` is the
solution along which `x` acts.

## Main result

* `FloerAnalysis.Orientation.Realisation.exists_forall_transportSign_pinched`
-/

open Set SingularInstanton SkeinCount
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

universe u₁ u₂ u₃ u₄

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- If `κ` is large, a number `x` with `κ x` close to a bounded number is small. -/
private theorem exists_forall_abs_le {M X η : ℝ} (hM : 0 ≤ M) (hX : 0 ≤ X) (hη : 0 < η) :
    ∃ κ₁ > 0, ∃ ε₁ > 0, ∀ κ ≥ κ₁, ∀ ε ∈ Ioc 0 ε₁, ∀ n ≥ 0, ∀ s ≥ 0, ∀ x y : ℝ, |y| ≤ M * n →
      |y - κ * x| ≤ ε * (1 + κ) * (n + |x| + s) → |x| * X + ε * (n + |x| + s) ≤ η * (n + s) := by
  refine ⟨max 1 (4 * M * (X + 1) / η), by positivity, min (1 / 4) (η / (2 * (4 * (X + 1) + 1))),
    by positivity, fun κ hκ ε hε n hn s hs x y hy h => ?_⟩
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  have h1 : 4 * M * (X + 1) ≤ η * κ := by
    have := (le_max_right _ _).trans hκ
    rwa [div_le_iff₀' hη] at this
  have h2 : ε ≤ 1 / 4 := hε.2.trans (min_le_left _ _)
  have h3 : ε * (2 * (4 * (X + 1) + 1)) ≤ η :=
    (le_div_iff₀ (by positivity)).1 (hε.2.trans (min_le_right _ _))
  have hε0 := hε.1
  have h4 : κ * |x| ≤ M * n + ε * (1 + κ) * (n + |x| + s) := by
    calc κ * |x| = |κ * x| := by rw [abs_mul, abs_of_pos hκ0]
      _ = |y - (y - κ * x)| := by rw [sub_sub_cancel]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hy h)
  have h5 : κ * |x| ≤ 2 * (M + 2 * ε * κ) * (n + s) := by
    have h6 : ε * (1 + κ) * (n + |x| + s) ≤ ε * (2 * κ) * (n + |x| + s) := by gcongr; linarith
    have h7 : ε * (κ * |x|) ≤ 1 / 4 * (κ * |x|) := by gcongr
    have h8 : 0 ≤ M * s := by positivity
    linarith
  have h6 : κ * |x| * (X + ε) ≤ 2 * (M + 2 * ε * κ) * (n + s) * (X + 1) := by
    gcongr
    linarith
  have h7 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ n + s by positivity)
  have h8 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ κ * (n + s) by positivity)
  refine le_of_mul_le_mul_left ?_ hκ0
  linarith

/-- The solutions `(u, x)` of the equations `L u + x L z = c L u₀` and `m u = 0`, up to a small
error. -/
private theorem exists_forall_start (L : W ≃L[ℝ] E) {m : W →L[ℝ] ℝ} {z u₀ : W} (hz : m z ≠ 0)
    (hu₀ : m u₀ ≠ 0) : ∃ ε > 0, ∀ (u : W) (x c y : ℝ),
      ‖L u + x • L z - c • L u₀‖ ≤ ε * (‖u‖ + |x| + |c|) → |m u| ≤ ε * (‖u‖ + |x| + |c|) →
      |y - x| ≤ ε * (‖u‖ + |x| + |c|) →
        (c = 0 → u = 0 ∧ x = 0) ∧ (c = 1 → 0 < y * m z * m u₀) := by
  set A := ‖(L.symm : E →L[ℝ] W)‖
  set B := ‖m ∘L (L.symm : E →L[ℝ] W)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hz' : 0 < |m z| := abs_pos.2 hz
  set C := (1 + ‖z‖) * (|m u₀| / |m z|) + (1 + ‖u₀‖)
  set C' := A + (1 + ‖z‖) * ((1 + B) / |m z|)
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_mul_lt one_half_pos C'
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_mul_lt (abs_pos.2 hu₀) ((|m z| + 1 + B) * (2 * C))
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u x c y h3 h4 h5 => ?_⟩
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have h6 : C' * ε ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans h1.le
  have h7 : (|m z| + 1 + B) * (2 * C) * ε < |m u₀| :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_lt h2
  set N := ‖u‖ + |x| + |c| with hN
  set r := L u + x • L z - c • L u₀ with hr
  have hr' : L.symm r = u + x • z - c • u₀ := by simp [r]
  have h8 : ‖u‖ ≤ A * (ε * N) + |x| * ‖z‖ + |c| * ‖u₀‖ := by
    calc ‖u‖ = ‖L.symm r - x • z + c • u₀‖ := by rw [hr']; congr 1; abel
      _ ≤ ‖L.symm r‖ + ‖x • z‖ + ‖c • u₀‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        exact ((L.symm : E →L[ℝ] W).le_opNorm r).trans (mul_le_mul_of_nonneg_left h3 hA)
  have h9 : |x * m z - c * m u₀| ≤ (1 + B) * (ε * N) := by
    have h10 : |m (L.symm r)| ≤ B * (ε * N) :=
      ((m ∘L (L.symm : E →L[ℝ] W)).le_opNorm r).trans (mul_le_mul_of_nonneg_left h3 hB)
    calc |x * m z - c * m u₀| = |m (L.symm r) - m u| := by
          rw [hr']; congr 1; simp; ring
      _ ≤ |m (L.symm r)| + |m u| := abs_sub _ _
      _ ≤ _ := by linarith
  have h10 : |x| ≤ (1 + B) / |m z| * (ε * N) + |m u₀| / |m z| * |c| := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hz', ← abs_mul]
    have := abs_sub_abs_le_abs_sub (x * m z) (c * m u₀)
    rw [abs_mul c] at this
    linarith
  have h11 : N ≤ 2 * C * |c| := by
    have h12 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 1 + ‖z‖ by positivity)
    have h13 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ N by positivity)
    simp only [C, C'] at h13 ⊢
    linarith
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [hN, abs_zero, mul_zero, add_zero] at h11
    have := norm_nonneg u
    have := abs_nonneg x
    exact ⟨norm_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
  · rintro rfl
    rw [abs_one, mul_one] at h11
    rw [one_mul] at h9
    have h12 : |y * m z - m u₀| < |m u₀| := by
      calc |y * m z - m u₀| = |(y - x) * m z + (x * m z - m u₀)| := by congr 1; ring
        _ ≤ |y - x| * |m z| + |x * m z - m u₀| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ ε * N * |m z| + (1 + B) * (ε * N) := by gcongr
        _ = (|m z| + 1 + B) * ε * N := by ring
        _ ≤ (|m z| + 1 + B) * ε * (2 * C) := by gcongr
        _ = (|m z| + 1 + B) * (2 * C) * ε := by ring
        _ < _ := h7
    rcases lt_or_gt_of_ne hu₀ with h13 | h13
    · rw [abs_of_neg h13] at h12
      exact mul_pos_of_neg_of_neg (by linarith [(abs_lt.1 h12).2]) h13
    · rw [abs_of_pos h13] at h12
      exact mul_pos (by linarith [(abs_lt.1 h12).1]) h13

section

variable {U' T' : Type*} [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']
  {R : Realisation U0 T0 Q0 W E} {L : W →L[ℝ] E} {F F' : Finset T0} {G G' : Finset (U → ℝ)}
  {ε ε' : ℝ} {χ : E} {m : W →L[ℝ] ℝ} {κ : ℝ} {D' : U' → T'} {U0' : Submodule ℝ U'} {Ψ : T → T'}
  {Θ : (U → ℝ) → U' → ℝ} {ℓ : U' → ℝ}

/-- Fewer vectors and functions. -/
private theorem IsPinchedAt.mono (h : IsPinchedAt R L F G ε χ m κ D' U0' Ψ Θ ℓ) (hF : F' ⊆ F)
    (hG : G' ⊆ G) : IsPinchedAt R L F' G' ε χ m κ D' U0' Ψ Θ ℓ := by
  classical
  intro w hw c hD
  have h1 : F ∩ F' = F' := Finset.inter_eq_right.2 hF
  obtain ⟨u, x, h2⟩ := h w hw (fun f => if f ∈ F' then c f else 0) (by simpa [ite_smul, h1])
  simp only [ite_smul, zero_smul, apply_ite abs, abs_zero, Finset.sum_ite_mem, h1] at h2
  obtain ⟨h2, h3, h4, h5, h6⟩ := h2
  exact ⟨u, x, h2, h3, h4, fun q hq => h5 q (hG hq), fun hu hx hc => h6 hu hx fun f _ =>
    ite_eq_right_iff.2 (hc f)⟩

/-- Where `κ` is large, the maps are near the operator `L`. -/
private theorem IsPinchedAt.isNearAt (h : IsPinchedAt R L F G ε χ m κ D' U0' Ψ Θ ℓ) (hε : 0 < ε)
    (hκ : ∀ n ≥ 0, ∀ s ≥ 0, ∀ x y : ℝ, |y| ≤ ‖m‖ * n → |y - κ * x| ≤ ε * (1 + κ) * (n + |x| + s) →
      |x| * ‖χ‖ + ε * (n + |x| + s) ≤ ε' * (n + s)) : IsNearAt R L F G ε' D' U0' Ψ Θ := by
  intro w hw c hD
  obtain ⟨u, x, h1, h2, -, h3, h4⟩ := h w hw c hD
  have hs : 0 ≤ ∑ f ∈ F, |c f| := Finset.sum_nonneg fun f _ => abs_nonneg _
  have h5 := hκ _ (norm_nonneg (R.emb u)) _ hs x _ (m.le_opNorm _) h2
  refine ⟨u, ?_, fun q hq => ?_, fun hu hc => ?_⟩
  · calc ‖L (R.emb u) - ∑ f ∈ F, c f • R.tgt f‖
        = ‖L (R.emb u) + x • χ - ∑ f ∈ F, c f • R.tgt f - x • χ‖ := by congr 1; abel
      _ ≤ ε * (‖R.emb u‖ + |x| + ∑ f ∈ F, |c f|) + |x| * ‖χ‖ :=
        (norm_sub_le _ _).trans (add_le_add h1 (norm_smul _ _).le)
      _ ≤ _ := (add_comm _ _).trans_le h5
  · exact (h3 q hq).trans ((le_add_of_nonneg_left (by positivity)).trans h5)
  · refine h4 hu ?_ hc
    have h6 : ∑ f ∈ F, |c f| = 0 := Finset.sum_eq_zero fun f hf => by rw [hc f hf, abs_zero]
    rw [hu, map_zero, norm_zero, h6] at h5
    have h7 : 0 ≤ |x| * ‖χ‖ := by positivity
    by_contra hx
    have h8 := mul_pos hε (abs_pos.2 hx)
    linarith

end

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- The border without unknowns and equations, for other sections. -/
private theorem carryBorder_noBorder {U' T' : Type*} (Ψ : T → T') (Θ : (U → ℝ) → U' → ℝ) :
    carryBorder Ψ Θ (noBorder : Border U T) = noBorder :=
  Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun j : Fin 0 => j.elim0)
    (Prod.ext (funext fun _ => funext fun i : Fin 0 => i.elim0) rfl)))))

/-- An operator is bijective if its map is framed by the border without unknowns and equations. -/
private theorem Realisation.bijective_of_noBorder [CompleteSpace W] [CompleteSpace E]
    (R : Realisation U0 T0 Q0 W E) {D : U → T} {L : W →L[ℝ] E} (hR : R.Realises D L)
    (hL : IsFredholm L) (h : (noBorder : Border U T).IsFraming D U0 T0 Q0) :
    Function.Bijective L := by
  have h1 := isFraming_noBorder_iff.1 h
  refine ⟨(injective_iff_map_eq_zero L).2 fun w hw => ?_, range_eq_univ.1 (univ_subset_iff.1 ?_)⟩
  · obtain ⟨u, rfl⟩ := hR.regular w 0 (hw.trans (map_zero _).symm)
    have h2 := R.tgt_injective ((hR.comm u).symm.trans (hw.trans (map_zero _).symm))
    have h3 := (h1 0 T0.zero_mem).unique ⟨u.2, congrArg Subtype.val h2⟩
      ⟨U0.zero_mem, hR.isLinearMap.map_zero⟩
    rw [show u = 0 from Subtype.ext h3, map_zero]
  · refine R.denseRange_tgt.closure_eq.symm.trans_le (closure_minimal ?_ hL.isClosed_range)
    rintro - ⟨f, rfl⟩
    obtain ⟨w, ⟨hw, hD⟩, -⟩ := h1 f f.2
    exact ⟨R.emb ⟨w, hw⟩, (hR.comm _).trans (congrArg R.tgt (Subtype.ext hD))⟩

/-- **Transport near operators with one more unknown.**  Let the maps `D' (t, s)` be near the
operators `L s` with one more unknown and the equation `m u = t κ x`, for `s = 0` or `t = 1`.  If
`κ` is large, they transport along these two edges with the sign of the path `L`, times the sign of
`m z`, where `L 0 z` is the vector of the unknown. -/
theorem Realisation.exists_forall_transportSign_pinched [CompleteSpace W] [CompleteSpace E]
    (R : Realisation U0 T0 Q0 W E) {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t)) (hL : ∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L t))
    (hc : ContinuousOn L (Icc 0 1)) {T1 : Submodule ℝ T} (hT : T1 ≤ T0) {Q1 : Set (U → ℝ)}
    (hQ : Q1 ⊆ Q0) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b : Border U T, b.IsFraming (D t) U0 T0 Q0 ∧
      (∀ j, b.ψ j ∈ T1) ∧ ∀ i, (fun u => b.Q u i) ∈ Q1)
    {g : Border U T} (hg : (∀ j, g.ψ j ∈ T1) ∧ ∀ i, (fun u => g.Q u i) ∈ Q1) {σ : ℤˣ}
    (h : TransportSign D U0 T0 Q0 noBorder g σ) (m : W →L[ℝ] ℝ) {z : W} (hz : m z ≠ 0) {u₀ : U0}
    (hu₀ : D 0 u₀ ∈ T1) (hm : m (R.emb u₀) ≠ 0) :
    ∃ (F : Finset T0) (G : Finset (U → ℝ)) (ε κ₀ : ℝ), (∀ f ∈ F, f.1 ∈ T1) ∧ ↑G ⊆ Q1 ∧ 0 < ε ∧
      ∀ {U' : Type u₁} {T' : Type u₂} {W' : Type u₃} {E' : Type u₄} [AddCommGroup U'] [Module ℝ U']
        [AddCommGroup T'] [Module ℝ T'] [NormedAddCommGroup W'] [NormedSpace ℝ W']
        [CompleteSpace W'] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
        {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {Q0' : Set (U' → ℝ)}
        (R' : Realisation U0' T0' Q0' W' E') {D' : ℝ × ℝ → U' → T'} {L' : ℝ × ℝ → W' →L[ℝ] E'},
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, R'.Realises (D' p) (L' p) ∧ IsFredholm (L' p) ∧
          (L' p).toLinearMap.index = 0) →
        ContinuousOn L' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) → ∀ {κ : ℝ}, κ₀ ≤ κ →
        ∀ {Ψ : T → T'} {Θ : (U → ℝ) → U' → ℝ}, (∀ f ∈ F, Ψ f ∈ T0') → (∀ q ∈ G, Θ q ∈ Q0') →
        ∀ ℓ ∈ Q0', (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.2 = 0 ∨ p.1 = 1 →
          IsPinchedAt R (L p.2) F G ε (L 0 z) m (p.1 * κ) (D' p) U0' Ψ Θ ℓ) →
          TransportSign (fun s => D' (min 1 (2 * s), max 0 (2 * s - 1))) U0' T0' Q0' noBorder
            (carryBorder Ψ Θ g) (σ * (SignType.sign (m z) : ℤ)) := by
  classical
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hf0 := (h.isFraming σ.ne_zero).1
  have hbij := R.bijective_of_noBorder (hR 0 i0) (hL 0 i0) hf0
  have hnb : (∀ j, (noBorder : Border U T).ψ j ∈ T1) ∧
      ∀ i, (fun u => (noBorder : Border U T).Q u i) ∈ Q1 := ⟨fun j => j.elim0, fun i => i.elim0⟩
  have hind (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (L t).toLinearMap.index = 0 := by
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    exact (isFredholm_index_eq_of_preconnected (continuousOn_iff_continuous_domRestrict.1 hc)
      (fun t => ⟨(hL t t.2).finite_ker, (hL t t.2).isClosed_range⟩) (t₀ := ⟨0, i0⟩) (hL 0 i0)
        ⟨t, ht⟩).2.trans (LinearEquiv.index_eq_zero (e := .ofBijective _ hbij))
  -- the two paths with a large coefficient
  have h0 : TransportSign (fun _ => D 0) U0 T0 Q0 noBorder noBorder (1 : ℤˣ) := by
    have h0 := FarFloer.Taubes.transportSign_const (hR 0 i0).isLinearMap (b := noBorder) hf0
    rwa [relSign_self hf0 U0.zero_mem T0.zero_mem (hR 0 i0).isLinearMap.map_zero] at h0
  obtain ⟨F₁, G₁, ε₁, hF₁, hG₁, hε₁, h1⟩ := R.exists_forall_transportSign (fun _ _ => hR 0 i0)
    (fun _ _ => hL 0 i0) continuousOn_const hT hQ (fun _ _ => hb 0 i0) hnb hnb h0
  obtain ⟨F₂, G₂, ε₂, hF₂, hG₂, hε₂, h2⟩ := R.exists_forall_transportSign hR hL hc hT hQ hb hnb hg h
  obtain ⟨κ₁, hκ₁, ε₃, hε₃, h3⟩ := exists_forall_abs_le (norm_nonneg m) (norm_nonneg (L 0 z)) hε₁
  obtain ⟨κ₂, hκ₂, ε₄, hε₄, h4⟩ := exists_forall_abs_le (norm_nonneg m) (norm_nonneg (L 0 z)) hε₂
  -- the path where the coefficient grows from zero
  let A : W ≃L[ℝ] E := .ofBijective (L 0) (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  have hA (w : W) : A.symm (L 0 w) = w := A.symm_apply_apply w
  set κ₀ := max (max κ₁ κ₂) (|m z| + 1)
  obtain ⟨ε₅, hε₅, h5⟩ := exists_forall_start A hz hm
  obtain ⟨ε₆, hε₆, h6⟩ := exists_forall_transportSign_noBorder A (χ := L 0 z)
    (ψ := L 0 (R.emb u₀)) (m := m) (κ := κ₀) (by rwa [hA])
    (by rw [hA]; exact (lt_add_one _).trans_le (le_max_right _ _))
  have hκ₀ : 0 < κ₀ := hκ₁.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  let f₀ : T0 := ⟨D 0 u₀, (hR 0 i0).mapsTo u₀⟩
  obtain ⟨ε, hε, e3, e4, e5, e6⟩ : ∃ ε > 0, ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ ε ≤ ε₅ ∧ ε * (1 + κ₀) ≤ ε₆ :=
    ⟨min (min ε₃ ε₄) (min ε₅ (ε₆ / (1 + κ₀))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨insert f₀ (F₁ ∪ F₂), G₁ ∪ G₂, ε, κ₀, ?_, ?_, hε, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_union]
    rintro f (rfl | hf | hf)
    exacts [hu₀, hF₁ f hf, hF₂ f hf]
  · rw [Finset.coe_union]
    exact union_subset hG₁ hG₂
  intro U' T' W' E' _ _ _ _ _ _ _ _ _ _ U0' T0' Q0' R' D' L' hR' hL' κ hκ Ψ Θ hΨ hΘ ℓ hℓ hP
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  -- the square of the coefficients
  let S (p : ℝ × ℝ) : ℝ := p.1 * (κ₀ / κ) * (1 - p.2) + p.2
  have hκ' : κ₀ / κ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hκ0).2 hκ⟩
  have hS (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      (S p, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    have h7 := convex_Icc (0 : ℝ) 1 (unitInterval.mul_mem hp.1 hκ') i1 (sub_nonneg.2 hp.2.2) hp.2.1
      (sub_add_cancel 1 p.2)
    refine ⟨?_, i0⟩
    simpa [S, mul_comm] using h7
  have hcS : ContinuousOn (fun p => L' (S p, 0)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hL'.comp (by fun_prop) hS
  -- the coefficient is large
  have t1 : TransportSign (fun τ => D' (S (1, τ), 0)) U0' T0' Q0' noBorder noBorder (1 : ℤˣ) := by
    have h7 := h1 R' (D' := fun τ => D' (S (1, τ), 0)) (L' := fun τ => L' (S (1, τ), 0))
      (fun τ hτ => (hR' _ (hS _ ⟨i1, hτ⟩)).1) (fun τ hτ => ⟨(hR' _ (hS _ ⟨i1, hτ⟩)).2.1,
        (hR' _ (hS _ ⟨i1, hτ⟩)).2.2.trans (hind 0 i0).symm⟩)
      (hcS.comp (f := fun τ => (1, τ)) (by fun_prop) fun τ hτ => ⟨i1, hτ⟩) (Ψ := Ψ) (Θ := Θ)
      (fun f hf => hΨ f (by simp [hf])) (fun q hq => hΘ q (by simp [hq])) fun τ hτ => ?_
    · simpa only [carryBorder_noBorder] using h7
    · refine ((hP _ (hS _ ⟨i1, hτ⟩) (.inl rfl)).mono (fun f hf => by simp [hf])
        fun q hq => by simp [hq]).isNearAt hε (h3 _ ?_ _ ⟨hε, e3⟩)
      have h8 : κ₀ / κ ≤ S (1, τ) := by
        have h9 := mul_nonneg hτ.1 (sub_nonneg.2 hκ'.2)
        simp only [S]
        linarith
      exact ((le_max_left _ _).trans (le_max_left _ _)).trans ((div_le_iff₀ hκ0).1 h8)
  have t2 : TransportSign (fun τ => D' (1, τ)) U0' T0' Q0' noBorder (carryBorder Ψ Θ g) σ := by
    have h7 := h2 R' (D' := fun τ => D' (1, τ)) (L' := fun τ => L' (1, τ))
      (fun τ hτ => (hR' _ ⟨i1, hτ⟩).1)
      (fun τ hτ => ⟨(hR' _ ⟨i1, hτ⟩).2.1, (hR' _ ⟨i1, hτ⟩).2.2.trans (hind τ hτ).symm⟩)
      (hL'.comp (f := fun τ => (1, τ)) (by fun_prop) fun τ hτ => ⟨i1, hτ⟩) (Ψ := Ψ) (Θ := Θ)
      (fun f hf => hΨ f (by simp [hf])) (fun q hq => hΘ q (by simp [hq])) fun τ hτ => ?_
    · simpa only [carryBorder_noBorder] using h7
    · refine ((hP _ ⟨i1, hτ⟩ (.inr rfl)).mono (fun f hf => by simp [hf])
        fun q hq => by simp [hq]).isNearAt hε (h4 _ ?_ _ ⟨hε, e4⟩)
      rw [one_mul]
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans hκ
  -- the coefficient grows from zero
  have hψ : Ψ (D 0 u₀) ∈ T0' := hΨ f₀ (by simp)
  have h7 (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (w : U') (hw : w ∈ U0') (c : ℝ)
      (hD : D' (S (τ, 0), 0) w = c • Ψ (D 0 u₀)) : ∃ (u : U0) (x : ℝ),
      ‖L 0 (R.emb u) + x • L 0 z - c • L 0 (R.emb u₀)‖ ≤ ε * (‖R.emb u‖ + |x| + |c|) ∧
      |m (R.emb u) - τ * κ₀ * x| ≤ ε * (1 + τ * κ₀) * (‖R.emb u‖ + |x| + |c|) ∧
      |ℓ w - x| ≤ ε * (‖R.emb u‖ + |x| + |c|) ∧ (u = 0 → x = 0 → c = 0 → w = 0) := by
    obtain ⟨u, x, h8, h9, h10, -, h11⟩ := (hP _ (hS _ ⟨hτ, i0⟩) (.inl rfl)).mono (F' := {f₀})
      (G' := ∅) (by simp) (by simp) w hw (fun _ => c) (by simpa using hD)
    have h12 : S (τ, 0) * κ = τ * κ₀ := by
      simp only [S]
      field_simp
      ring
    rw [Finset.sum_singleton] at h8 h9 h10
    rw [Finset.sum_singleton, ← (hR 0 i0).comm] at h8
    rw [h12] at h9
    exact ⟨u, x, h8, h9, h10, fun hu hx hc => h11 hu hx fun _ _ => hc⟩
  have h8 (w : U') (hw : w ∈ U0') (c : ℝ) (hD : D' (S (0, 0), 0) w = c • Ψ (D 0 u₀)) :
      (c = 0 → w = 0) ∧ (c = 1 → 0 < ℓ w * m z * m (R.emb u₀)) := by
    obtain ⟨u, x, h9, h10, h11, h12⟩ := h7 0 i0 w hw c hD
    rw [zero_mul, zero_mul, sub_zero, add_zero, mul_one] at h10
    have h13 : 0 ≤ ‖R.emb u‖ + |x| + |c| := by positivity
    have h14 := h5 (R.emb u) x c (ℓ w) (h9.trans (by gcongr)) (h10.trans (by gcongr))
      (h11.trans (by gcongr))
    refine ⟨fun hc => ?_, h14.2⟩
    obtain ⟨hu, hx⟩ := h14.1 hc
    exact h12 (R.emb_injective (hu.trans (map_zero _).symm)) hx hc
  have hR0 := hR' _ (hS (0, 0) ⟨i0, i0⟩)
  have hf0' : (noBorder : Border U' T').IsFraming (D' (S (0, 0), 0)) U0' T0' Q0' := by
    refine R'.isFraming_of_injective hR0.1 hR0.2.1 (fun j => j.elim0) (fun i => i.elim0) ?_
      fun w hw p hp => ⟨(h8 w hw 0 ?_).1 rfl, funext fun j => j.elim0⟩
    · rw [hR0.2.2]
      rfl
    · have h9 : D' (S (0, 0), 0) w + ∑ j : Fin 0, _ = 0 := congrArg Prod.fst hp
      simpa using h9
  have t3 : TransportSign (fun τ => D' (S (τ, 0), 0)) U0' T0' Q0' noBorder noBorder
      (SignType.sign (m z) : ℤ) := by
    obtain ⟨w, ⟨hw, hD⟩, -⟩ := isFraming_noBorder_iff.1 hf0' _ hψ
    rw [← one_smul ℝ (Ψ _)] at hD
    have h9 := (h8 w hw 1 hD).2 rfl
    have h10 : ℓ w ≠ 0 := by
      intro h10
      simp [h10] at h9
    have h11 := h6 R' (D' := fun τ => D' (S (τ, 0), 0)) (L' := fun τ => L' (S (τ, 0), 0))
      (fun τ hτ => (hR' _ (hS (τ, 0) ⟨hτ, i0⟩)).1) (fun τ hτ => (hR' _ (hS (τ, 0) ⟨hτ, i0⟩)).2)
      (hcS.comp (f := fun τ => (τ, 0)) (by fun_prop) fun τ hτ => ⟨hτ, i0⟩) _ hψ ℓ hℓ
      (fun τ hτ w hw c hD => ?_) w hw 1 hD (by rwa [one_mul])
    · have h12 : SignType.sign (ℓ w * m (R.emb u₀)) * SignType.sign (m z) = 1 := by
        rw [← sign_mul, mul_right_comm, sign_pos h9]
      rw [one_mul, hA] at h11
      rwa [(by decide : ∀ a b : SignType, a * b = 1 → a = b) _ _ h12] at h11
    · obtain ⟨u, x, h12, h13, h14, h15⟩ := h7 τ hτ w hw c hD
      have h16 : 0 ≤ ‖R.emb u‖ + |x| + |c| := by positivity
      have h17 : ε * (1 + τ * κ₀) ≤ ε₆ := (by gcongr; exact mul_le_of_le_one_left hκ₀.le hτ.2 :
        ε * (1 + τ * κ₀) ≤ ε * (1 + κ₀)).trans e6
      have h18 : ε ≤ ε₆ := (le_mul_of_one_le_right hε.le (by linarith)).trans e6
      exact ⟨R.emb u, x, h12.trans (by gcongr), h13.trans (by gcongr), h14.trans (by gcongr),
        fun hu => h15 (R.emb_injective (hu.trans (map_zero _).symm))⟩
  -- the three paths together
  obtain ⟨s, t4⟩ := R'.exists_transportSign (Dt := fun τ => D' (S (0, τ), 0))
    (Lt := fun τ => L' (S (0, τ), 0)) (fun τ hτ => (hR' _ (hS _ ⟨i0, hτ⟩)).1)
    (fun τ hτ => (hR' _ (hS _ ⟨i0, hτ⟩)).2.1)
    (hcS.comp (f := fun τ => (0, τ)) (by fun_prop) fun τ hτ => ⟨i0, hτ⟩) noBorder noBorder
  obtain ⟨hf1, hf2⟩ := t1.isFraming (Units.ne_zero 1)
  have h9 := R'.transportSign_eq_mul (D := fun p => D' (S p, 0)) (fun p hp => (hR' _ (hS p hp)).1)
    (fun p hp => (hR' _ (hS p hp)).2.1) hcS hf0' hf1 (fun τ hτ => by simpa [S] using hf2) t3 t1 t4
  have h10 (τ : ℝ) : S (0, τ) = τ := by simp [S]
  simp only [h10] at t4
  convert TransportSign.trans (hR' (1, 0) ⟨i1, i0⟩).1.isLinearMap rfl (by simpa [S] using hf2) t4 t2
    using 1
  · funext τ
    split_ifs with hτ
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [h9, Units.val_one, mul_one, mul_comm]

end FloerAnalysis.Orientation

end
