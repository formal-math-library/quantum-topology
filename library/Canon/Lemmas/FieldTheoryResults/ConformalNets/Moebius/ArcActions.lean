/-
The actions of the intervals on the vacuum sector, seen on the vacuum circle.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Moebius.Implementers

/-!
# The actions of intervals on the vacuum circle

A representation of the Möbius group on the standard form moves the actions of the intervals of the
circle exactly when it implements the Möbius transformations on the vacuum circle.

## Main results

* `FieldTheoryResults.ConformalNets.forall_isArcAction_iff`: the equivalence.
* `FieldTheoryResults.ConformalNets.isSqueezeUnitary_of_implements`: such a representation acts by canonical
  unitaries on what keeps the upper half.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A : Net} {C : Net.CircleRep A} {S : StandardForm (A.alg upperHalf).alg}
  {R : S.space ≃ₗᵢ[ℂ] C.space} {Φ : ℝ → ℝ}

/-- The action of an interval placed on the circle, on the vacuum circle. -/
theorem apply_of_isArcAction (hR : IsVacuumCircle C S R) (hΦ : IsCircleDiffeo Φ) {K J : Interval}
    {x : (A.alg K).Elements} {a : S.space →L[ℂ] S.space} (h : IsArcAction S Φ x a)
    (hJ : J.hi - J.lo < 4) (k : Interval.Emb K J) (hk : ∀ t, (k t : ℝ) = Φ t) (v : S.space) :
    R (a v) = C.act J hJ (A.map k x) (R v) := by
  -- the image of the interval
  let L : Interval := ⟨Φ K.lo, Φ K.hi, hΦ.strictMono K.lt⟩
  let l : Interval.Emb K L := Interval.Emb.ofFun Φ hΦ.contDiff (fun t _ => (hΦ.deriv_pos t).ne')
    fun t ht => ⟨hΦ.strictMono.monotone ht.1, hΦ.strictMono.monotone ht.2⟩
  have h₁ : J.lo ≤ L.lo := (k ⟨K.lo, K.lo_mem⟩).2.1.trans_eq (hk _)
  have h₂ : L.hi ≤ J.hi := (hk ⟨K.hi, K.hi_mem⟩).symm.trans_le (k ⟨K.hi, K.hi_mem⟩).2.2
  have hL : L.hi - L.lo < 4 := by linarith
  have e : C.act J hJ (A.map k x) = C.act L hL (A.map l x) := by
    rw [← C.act_incl hL hJ (Interval.Emb.incl h₁ h₂) (fun _ => rfl), ← A.map_comp,
      A.map_congr fun t => ?_]
    exact hk t
  rw [e]
  obtain ⟨k₀, n, ⟨hk₀, rfl⟩ | ⟨hk₀, rfl⟩⟩ := h
  · rw [hR.1]
    let s : Interval.Emb L upperHalf := Interval.Emb.shift (4 * (n : ℝ))
      ((k₀ ⟨K.lo, K.lo_mem⟩).2.1.trans_eq (hk₀ _)) ((hk₀ ⟨K.hi, K.hi_mem⟩).symm.trans_le
        (k₀ ⟨K.hi, K.hi_mem⟩).2.2)
    rw [← C.act_translate_int hL Net.upperHalf_length n s (fun _ => rfl), ← A.map_comp,
      A.map_congr fun t => ?_]
    exact hk₀ t
  · rw [hR.2]
    have a₁ := (k₀ ⟨K.lo, K.lo_mem⟩).2.2
    have a₂ := (k₀ ⟨K.hi, K.hi_mem⟩).2.1
    rw [hk₀] at a₁ a₂
    change _ ≤ (1 : ℝ) at a₁
    change (-1 : ℝ) ≤ _ at a₂
    let s : Interval.Emb L Net.lowerHalf := Interval.Emb.shift (4 * ((-n : ℤ) : ℝ))
      (show (1 : ℝ) ≤ Φ K.lo + _ by push_cast; linarith)
      (show Φ K.hi + _ ≤ (3 : ℝ) by push_cast; linarith)
    rw [← C.act_translate_int hL Net.lowerHalf_length (-n) s (fun _ => rfl), ← A.map_comp,
      ← A.map_comp, A.map_congr fun t => ?_]
    show 2 - (k₀ t : ℝ) = Φ t + 4 * ((-n : ℤ) : ℝ)
    rw [hk₀]
    push_cast
    ring

/-- An interval that a diffeomorphism places in a half has an action. -/
theorem exists_isArcAction (hΦ : IsCircleDiffeo Φ) {K : Interval} {j : ℤ}
    (h₁ : 2 * (j : ℝ) - 1 ≤ Φ K.lo) (h₂ : Φ K.hi ≤ 2 * (j : ℝ) + 1) (x : (A.alg K).Elements) :
    ∃ a, IsArcAction S Φ x a := by
  have hd : ∀ t, deriv Φ t ≠ 0 := fun t => (hΦ.deriv_pos t).ne'
  rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
  · push_cast at h₁ h₂
    exact ⟨_, Interval.Emb.ofFun (fun t => Φ t + 4 * ((-i : ℤ) : ℝ))
      (hΦ.contDiff.add contDiff_const) (fun t _ => by rw [deriv_add_const]; exact hd t) fun t ht =>
        ⟨show (-1 : ℝ) ≤ _ by push_cast; linarith [hΦ.strictMono.monotone ht.1],
          show _ ≤ (1 : ℝ) by push_cast; linarith [hΦ.strictMono.monotone ht.2]⟩, -i,
      .inl ⟨fun _ => rfl, rfl⟩⟩
  · push_cast at h₁ h₂
    exact ⟨_, Interval.Emb.ofFun (fun t => 2 - Φ t + 4 * (i : ℝ))
      ((contDiff_const.sub hΦ.contDiff).add contDiff_const)
      (fun t _ => by rw [deriv_add_const, deriv_const_sub, neg_ne_zero]; exact hd t) fun t ht =>
        ⟨show (-1 : ℝ) ≤ _ by linarith [hΦ.strictMono.monotone ht.2],
          show _ ≤ (1 : ℝ) by linarith [hΦ.strictMono.monotone ht.1]⟩, i,
      .inr ⟨fun _ => rfl, rfl⟩⟩

/-- The operators of the standard form are those of the vacuum circle. -/
def onCircleEquiv (R : S.space ≃ₗᵢ[ℂ] C.space) :
    (S.space ≃ₗᵢ[ℂ] S.space) ≃* unitary (C.space →L[ℂ] C.space) where
  toFun := onCircle R
  invFun V := R.trans ((Unitary.linearIsometryEquiv V).trans R.symm)
  left_inv G := LinearIsometryEquiv.ext fun v => by
    show R.symm (R (G (R.symm (R v)))) = G v
    rw [R.symm_apply_apply, R.symm_apply_apply]
  right_inv V := Subtype.ext (ContinuousLinearMap.ext fun v => by
    show R (R.symm ((V : C.space →L[ℂ] C.space) (R (R.symm v)))) = _
    rw [R.apply_symm_apply, R.apply_symm_apply])
  map_mul' G G' := (onCircle_mul G G').symm

/-- **A representation moves the actions of the intervals if it implements on the vacuum
circle.** -/
theorem forall_isArcAction_iff (hA : A.IsConformal) (hR : IsVacuumCircle C S R)
    {U : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)} :
    (∀ (σ : moebiusCover) {K : Interval} (x : (A.alg K).Elements) (a b : S.space →L[ℂ] S.space),
      IsArcAction S id x a → IsArcAction S σ.1 x b → ∀ v, U σ (a v) = b (U σ v)) ↔
        ∀ σ, C.Implements (onCircle R (U σ)) σ.1 := by
  have hRU : ∀ σ v, (onCircle R (U σ) : C.space →L[ℂ] C.space) (R v) = R (U σ v) := fun σ v =>
    congrArg (fun z => R (U σ z)) (R.symm_apply_apply v)
  refine ⟨fun h σ => ?_, fun h σ K x a b ha hb v => R.injective ?_⟩
  · have hσ := isCircleDiffeo_coe σ
    obtain ⟨V, hV⟩ := C.exists_implements hA hσ
    suffices hT : CommutesWithArcs C ((star V * onCircle R (U σ) :
        unitary (C.space →L[ℂ] C.space)) : C.space →L[ℂ] C.space) by
      have h₁ : C.Implements (V * (star V * onCircle R (U σ))) σ.1 := implements_mul_commutant hV hT
      rwa [← mul_assoc, Unitary.mul_star_self, one_mul] at h₁
    -- it is enough to look at intervals that lie with their images in halves
    intro J hJ
    refine Net.induction_halves J (P := fun K => ∀ hK : K.hi - K.lo < 4, ∀ x,
      Commute ((star V * onCircle R (U σ) : unitary (C.space →L[ℂ] C.space)) :
        C.space →L[ℂ] C.space) (C.act K hK x)) (fun K j _ _ h₁ h₂ => ?_)
      (fun K m h₁ h₂ _ _ ih₁ ih₂ hK => Net.CircleRep.commute_act_of_halves hA K hK h₁ h₂
        (by show m - K.lo < 4; linarith) (by show K.hi - m < 4; linarith) (ih₁ _) (ih₂ _)) hJ
    refine Net.induction_halves ⟨σ.1 K.lo, σ.1 K.hi, hσ.strictMono K.lt⟩
      (P := fun L => ∀ K : Interval, σ.1 K.lo = L.lo → σ.1 K.hi = L.hi →
        ∀ hK : K.hi - K.lo < 4, ∀ x, Commute ((star V * onCircle R (U σ) :
          unitary (C.space →L[ℂ] C.space)) : C.space →L[ℂ] C.space) (C.act K hK x))
      (fun L i l₁ l₂ l₃ l₄ K' e₁ e₂ hK' x => ?_)
      (fun L m l₁ l₂ _ _ ih₁ ih₂ K' e₁ e₂ hK' => ?_) K rfl rfl
    · rw [← e₁] at l₁ l₃
      rw [← e₂] at l₂ l₄
      obtain ⟨a, ha⟩ := exists_isArcAction (S := S) (Φ := id) IsCircleDiffeo.refl
        (h₁.trans (σ.1.le_iff_le.1 l₁)) ((σ.1.le_iff_le.1 l₂).trans h₂) x
      obtain ⟨b, hb⟩ := exists_isArcAction (S := S) hσ l₃ l₄ x
      obtain ⟨J', hJ', k, hk⟩ := exists_imageEmb hσ K' hK'
      have hW : (onCircle R (U σ) : C.space →L[ℂ] C.space) * C.act K' hK' x =
          C.act J' hJ' (A.map k x) * (onCircle R (U σ) : C.space →L[ℂ] C.space) := by
        refine ContinuousLinearMap.ext fun v => ?_
        obtain ⟨u, rfl⟩ := R.surjective v
        have q := apply_of_isArcAction hR IsCircleDiffeo.refl ha hK' (Interval.Emb.id _)
          (fun _ => rfl) u
        rw [A.map_id] at q
        show (onCircle R (U σ) : C.space →L[ℂ] C.space) (C.act K' hK' x (R u)) =
          C.act J' hJ' (A.map k x) ((onCircle R (U σ) : C.space →L[ℂ] C.space) (R u))
        rw [← q, hRU, hRU, h σ x a b ha hb, apply_of_isArcAction hR hσ hb hJ' k hk]
      have hV' : star (V : C.space →L[ℂ] C.space) * C.act J' hJ' (A.map k x) =
          C.act K' hK' x * star (V : C.space →L[ℂ] C.space) := by
        rw [← hV hK' hJ' k hk x, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem V.2,
          one_mul]
      show _ = _
      rw [Submonoid.coe_mul, Unitary.coe_star, mul_assoc, hW, ← mul_assoc, hV', mul_assoc]
    · have l₁' : K'.lo < σ.1.symm m := by rwa [← σ.1.lt_iff_lt, σ.1.apply_symm_apply, e₁]
      have l₂' : σ.1.symm m < K'.hi := by rwa [← σ.1.lt_iff_lt, σ.1.apply_symm_apply, e₂]
      exact Net.CircleRep.commute_act_of_halves hA K' hK' l₁' l₂'
        (by show σ.1.symm m - K'.lo < 4; linarith) (by show K'.hi - σ.1.symm m < 4; linarith)
        (ih₁ (K'.initial l₁') e₁ (σ.1.apply_symm_apply m) _)
        (ih₂ (K'.final l₂') (σ.1.apply_symm_apply m) e₂ _)
  · have hK : K.hi - K.lo < 4 := by
      obtain ⟨k₀, n, ⟨hk₀, -⟩ | ⟨hk₀, -⟩⟩ := ha
      all_goals
        have a₁ := (k₀ ⟨K.lo, K.lo_mem⟩).2.1
        have a₂ := (k₀ ⟨K.lo, K.lo_mem⟩).2.2
        have a₃ := (k₀ ⟨K.hi, K.hi_mem⟩).2.1
        have a₄ := (k₀ ⟨K.hi, K.hi_mem⟩).2.2
        rw [hk₀] at a₁ a₂ a₃ a₄
        simp only [id, upperHalf] at a₁ a₂ a₃ a₄
        linarith
    obtain ⟨J, hJ, k, hk⟩ := exists_imageEmb (isCircleDiffeo_coe σ) K hK
    have q := apply_of_isArcAction hR IsCircleDiffeo.refl ha hK (Interval.Emb.id _) (fun _ => rfl) v
    rw [A.map_id] at q
    rw [← hRU, q, apply_of_isArcAction hR (isCircleDiffeo_coe σ) hb hJ k hk, ← hRU]
    exact DFunLike.congr_fun (implements_mul (h σ) hK hJ k hk x) (R v)

/-- **A representation that implements acts by canonical unitaries on what keeps the upper
half.** -/
theorem isSqueezeUnitary_of_implements (hA : A.IsConformal) (hR : IsVacuumCircle C S R)
    {U : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)} (h : ∀ σ, C.Implements (onCircle R (U σ)) σ.1)
    {σ : moebiusCover} (hσ : IsSqueeze σ.1) : IsSqueezeUnitary S σ.1 (U σ) := by
  obtain ⟨V, hV, hG⟩ := exists_moebiusAction hA hR
  obtain ⟨G, hσG⟩ := exists_isSqueezeUnitary S hσ
  have e := moebiusAction_unique hA hR (U := (onCircleEquiv R).toMonoidHom.comp U) h hV
  rwa [show U σ = G from
    (onCircleEquiv R).injective ((DFunLike.congr_fun e σ).trans (hG σ G hσ hσG))]

end FieldTheoryResults.ConformalNets
