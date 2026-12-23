/-
The reflection of a vacuum circle.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCovariance
import Canon.Lemmas.ConformalNet.Dual.Turned

/-!
# The reflection of the vacuum circle

The modular conjugation of the arc `[0, 2]` of a vacuum representation carries each arc onto its
mirror image about `0`: its transpose turns the action of an arc into that of the reflected arc.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.exists_reflection`: this antiunitary involution.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable {A : Net}

namespace CircleRep

variable {C : CircleRep A}

/-- The transpose of the action of an arc is the action of its mirror image. -/
private def Reflects (Θ : C.space ≃ₗᵢ⋆[ℂ] C.space) (J : Interval) : Prop :=
  ∀ (hJ : J.hi - J.lo < 4) {J' : Interval} (hJ' : J'.hi - J'.lo < 4) (f : Interval.Emb J J'),
    (∀ t, (f t : ℝ) = -t) → ∀ x, transpose Θ (C.act J' hJ' (A.map f x)) = C.act J hJ x

/-- It suffices to know it for the exact mirror image. -/
private theorem reflects_of_exact {Θ : C.space ≃ₗᵢ⋆[ℂ] C.space} {J : Interval}
    (h : ∀ (hJ : J.hi - J.lo < 4) (hN : -J.lo - -J.hi < 4) (x : (A.alg J).Elements),
      transpose Θ (C.act ⟨-J.hi, -J.lo, neg_lt_neg J.lt⟩ hN
        (A.map (Interval.Emb.reflect 0 (by simp) (by simp)) x)) = C.act J hJ x) :
    Reflects Θ J := by
  intro hJ J' hJ' f hf x
  have hN : -J.lo - -J.hi < 4 := by linarith
  let N : Interval := ⟨-J.hi, -J.lo, neg_lt_neg J.lt⟩
  let i : Interval.Emb N J' := Interval.Emb.incl
    ((f ⟨J.hi, J.hi_mem⟩).2.1.trans_eq (hf _)) ((hf _).ge.trans (f ⟨J.lo, J.lo_mem⟩).2.2)
  let f₀ : Interval.Emb J N := Interval.Emb.reflect 0 (by simp [N]) (by simp [N])
  rw [A.map_congr (g := i.comp f₀) (fun t => (hf t).trans (zero_sub (t : ℝ)).symm) x, A.map_comp,
    C.act_incl hN hJ' i fun _ => rfl]
  exact h hJ hN x

/-- **The reflection of the vacuum circle.** -/
theorem IsVacuum.exists_reflection (hC : C.IsVacuum) (hA : A.IsConformal) :
    ∃ Θ : C.space ≃ₗᵢ⋆[ℂ] C.space, (∀ v, Θ (Θ v) = v) ∧
      ∀ {J J' : Interval} (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4)
        (f : Interval.Emb J J'), (∀ t, (f t : ℝ) = -t) → ∀ x,
          transpose Θ (C.act J hJ x) = C.act J' hJ' (A.map f x) := by
  have hΦ : IsCircleDiffeo fun t : ℝ => t + 1 :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, fun t => by ring⟩
  obtain ⟨S, U, hU, hR⟩ := hC.exists_unitary_reflected hA hΦ
  let Θ : C.space ≃ₗᵢ⋆[ℂ] C.space := (U.symm.trans S.J).trans U
  have hΘ : ∀ v, Θ v = U (S.J (U.symm v)) := fun _ => rfl
  have hinv : ∀ v, Θ (Θ v) = v := fun v => by
    rw [hΘ, hΘ, U.symm_apply_apply, S.J_J, U.apply_symm_apply]
  let P₀ : Interval := ⟨0, 2, by norm_num⟩
  let P₁ : Interval := ⟨2, 4, by norm_num⟩
  have h₀ : P₀.hi - P₀.lo < 4 := by norm_num [P₀]
  have h₁ : P₁.hi - P₁.lo < 4 := by norm_num [P₁]
  let φ : Interval.Emb upperHalf P₀ :=
    Interval.Emb.shift 1 (by norm_num [upperHalf, P₀]) (by norm_num [upperHalf, P₀])
  let ψ : Interval.Emb upperHalf P₁ :=
    Interval.Emb.reflect 3 (by norm_num [upperHalf, P₁]) (by norm_num [upperHalf, P₁])
  have hbase : ∀ y, transpose Θ (C.act P₁ h₁ (A.map ψ y)) = C.act P₀ h₀ (A.map φ y) := fun y => by
    have h : transpose Θ (C.act P₀ h₀ (A.map φ y)) = C.act P₁ h₁ (A.map ψ y) := by
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨w, rfl⟩ := U.surjective v
      rw [transpose_apply, hΘ, hΘ, U.symm_apply_apply, ← StarHomClass.map_star, ← A.map_star,
        ← hU h₀ φ (fun _ => rfl), U.symm_apply_apply, ← S.right_apply,
        hR h₁ ψ (fun t => show (3 : ℝ) - t = 2 - t + 1 by ring)]
    rw [← h, transpose_transpose hinv]
  -- the arcs inside a turn of `[0, 2]`
  have even : ∀ (i : ℤ) (J : Interval), 4 * (i : ℝ) ≤ J.lo → J.hi ≤ 4 * (i : ℝ) + 2 →
      Reflects Θ J := by
    intro i J hlo hhi
    refine reflects_of_exact fun hJ hN x => ?_
    let e : Interval.Emb J upperHalf := Interval.Emb.shift (-(4 * (i : ℝ) + 1))
      (show (-1 : ℝ) ≤ J.lo + _ by linarith) (show J.hi + _ ≤ (1 : ℝ) by linarith)
    let N : Interval := ⟨-J.hi, -J.lo, neg_lt_neg J.lt⟩
    let f₀ : Interval.Emb J N := Interval.Emb.reflect 0 (by simp [N]) (by simp [N])
    let s : Interval.Emb N P₁ := Interval.Emb.shift (4 * (i : ℝ) + 4)
      (show (2 : ℝ) ≤ -J.hi + _ by linarith) (show -J.lo + _ ≤ (4 : ℝ) by linarith)
    have e₀ : C.act P₀ h₀ (A.map φ (A.map e x)) = C.act J hJ x := by
      rw [← A.map_comp]
      exact C.act_translate_int hJ h₀ (-i) _ (fun t => by
        show (t : ℝ) + -(4 * (i : ℝ) + 1) + 1 = _
        push_cast; ring) x
    have e₁ : C.act P₁ h₁ (A.map ψ (A.map e x)) = C.act N hN (A.map f₀ x) := by
      rw [← A.map_comp, A.map_congr (g := s.comp f₀) (fun t => by
        show 3 - ((t : ℝ) + -(4 * (i : ℝ) + 1)) = 0 - (t : ℝ) + (4 * (i : ℝ) + 4)
        ring) x, A.map_comp]
      exact C.act_translate_int hN h₁ (i + 1) s (fun t => by
        show (t : ℝ) + (4 * (i : ℝ) + 4) = _
        push_cast; ring) _
    rw [← e₀, ← hbase, e₁]
  -- the arcs inside a turn of `[2, 4]`
  have odd : ∀ (i : ℤ) (J : Interval), 4 * (i : ℝ) + 2 ≤ J.lo → J.hi ≤ 4 * (i : ℝ) + 4 →
      Reflects Θ J := by
    intro i J hlo hhi
    refine reflects_of_exact fun hJ hN x => ?_
    let N : Interval := ⟨-J.hi, -J.lo, neg_lt_neg J.lt⟩
    let f₀ : Interval.Emb J N := Interval.Emb.reflect 0 (by simp [N]) (by simp [N])
    let f₁ : Interval.Emb N J := Interval.Emb.reflect 0 (by simp [N]) (by simp [N])
    have h := even (-i - 1) N (show _ ≤ -J.hi by push_cast; linarith)
      (show -J.lo ≤ _ by push_cast; linarith) hN hJ f₁ (fun t => zero_sub (t : ℝ)) (A.map f₀ x)
    rw [← A.map_comp, A.map_congr (g := Interval.Emb.id J)
      (fun t => sub_sub_cancel (0 : ℝ) (t : ℝ)), A.map_id] at h
    exact (congrArg (transpose Θ) h).symm.trans (transpose_transpose hinv _)
  have cut : ∀ (J : Interval) (m : ℝ) (h₁ : J.lo < m) (h₂ : m < J.hi),
      Reflects Θ (J.initial h₁) → Reflects Θ (J.final h₂) → Reflects Θ J := by
    intro J m h₁ h₂ hl hr hJ J' hJ' f hf x
    have hfp : ¬ f.IsPreserving := fun h => by
      have h' := h (show (⟨J.lo, J.lo_mem⟩ : J.carrier) < ⟨J.hi, J.hi_mem⟩ from J.lt)
      change (f ⟨J.lo, _⟩ : ℝ) < f ⟨J.hi, _⟩ at h'
      rw [hf, hf] at h'
      linarith [J.lt, show -J.lo < -J.hi from h']
    let i₁ : Interval.Emb (J.initial h₁) J := Interval.Emb.incl (le_refl J.lo) h₂.le
    let i₂ : Interval.Emb (J.final h₂) J := Interval.Emb.incl h₁.le (le_refl J.hi)
    have hJ₁ : (J.initial h₁).hi - (J.initial h₁).lo < 4 := by show m - J.lo < 4; linarith
    have hJ₂ : (J.final h₂).hi - (J.final h₂).lo < 4 := by show J.hi - m < 4; linarith
    refine congrFun (congrArg DFunLike.coe (hA.rep_ext i₁ i₂ ?_
      (transposedHom hinv (C.act J' hJ') (A.map f) (A.isOrientedHom f) hfp) (C.act J hJ)
      (isNormalMap_transposedHom hinv _ _ _ hfp (C.act_normal J' hJ')) (C.act_normal J hJ)
      (fun y => ?_) fun y => ?_)) x
    · rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc h₁.le h₂.le
    · show transpose Θ (C.act J' hJ' (A.map f (A.map i₁ y))) = _
      rw [← A.map_comp, C.act_incl hJ₁ hJ i₁ fun _ => rfl]
      exact hl hJ₁ hJ' _ (fun t => hf (i₁ t)) y
    · show transpose Θ (C.act J' hJ' (A.map f (A.map i₂ y))) = _
      rw [← A.map_comp, C.act_incl hJ₂ hJ i₂ fun _ => rfl]
      exact hr hJ₂ hJ' _ (fun t => hf (i₂ t)) y
  have all : ∀ J : Interval, J.hi - J.lo < 4 → Reflects Θ J := by
    intro J hJ
    set i : ℤ := ⌊J.lo / 4⌋ with hi
    have hi₁ := Int.floor_le (J.lo / 4)
    have hi₂ := Int.lt_floor_add_one (J.lo / 4)
    rw [← hi] at hi₁ hi₂
    have win : ∀ (k : ℤ) (K : Interval), 4 * (k : ℝ) ≤ K.lo → K.hi ≤ 4 * (k : ℝ) + 4 →
        Reflects Θ K := by
      intro k K a b
      rcases le_or_gt K.hi (4 * (k : ℝ) + 2) with h | h
      · exact even k K a h
      rcases le_or_gt (4 * (k : ℝ) + 2) K.lo with h' | h'
      · exact odd k K h' b
      · exact cut K _ h' h (even k _ a le_rfl) (odd k _ le_rfl b)
    rcases le_or_gt J.hi (4 * (i : ℝ) + 4) with h | h
    · exact win i J (by linarith) h
    · refine cut J (4 * (i : ℝ) + 4) (by linarith) h (win i _ ?_ le_rfl) (win (i + 1) _ ?_ ?_)
      · show 4 * (i : ℝ) ≤ J.lo
        linarith
      · show 4 * ((i + 1 : ℤ) : ℝ) ≤ 4 * (i : ℝ) + 4
        push_cast; linarith
      · show J.hi ≤ 4 * ((i + 1 : ℤ) : ℝ) + 4
        push_cast; linarith
  refine ⟨Θ, hinv, fun {J J'} hJ hJ' f hf x => ?_⟩
  rw [← all J hJ hJ hJ' f hf x, transpose_transpose hinv]

end CircleRep

end Net

end ConformalNet
