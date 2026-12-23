import Canon.Bridge.Proofs.Knot.Movie.Exist.Cut
import Canon.Bridge.Proofs.Knot.Movie.Exist.Holds
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MoveEvent

/-!
# Stretches that have a closed property

A stretch of time of a surface has a property of cobordisms between frames when every part of
the surface during it holds it. Such stretches follow one another at still times in general
position, an isotopy of a window inside a stretch keeps them, and near a time in general position
an isotopy of a window makes the surface still, by a change of time.

## Main definitions

* `Canon.LinkCobordism.HoldsBetween`.

## Main results

* `Canon.LinkCobordism.HoldsBetween.trans`, `Canon.LinkCobordism.HoldsBetween.of_window`.
* `Canon.LinkCobordism.exists_stillWindow`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.LinkCobordism

open _root_.Knot (IsMovieClosed Holds)

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁}
  {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X) (G : Knot.Frame Y),
    Knot.LinkCobordism F.link G.link → Prop} {deaths : Prop}
  {a b c : ℝ}

/-- Every part of the surface during the stretch holds the property. -/
def HoldsBetween (P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)
      (G : Knot.Frame Y), Knot.LinkCobordism F.link G.link → Prop)
    (T : LinkCobordism L₀ L₁) (a b : ℝ) : Prop :=
  ∀ (n₀ n₁ : ℕ) (A₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
    (A₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁)
    (S : Knot.LinkCobordism A₀ A₁), S.toSlab.IsPart T a b → Holds P S

/-- The property of a stretch depends only on the surface there. -/
theorem HoldsBetween.congr (h : T.HoldsBetween P a b) (hab : a ≤ b)
    (hT : ∀ p u v, p.2 ∈ Icc a b → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v)) :
    T'.HoldsBetween P a b := fun _ _ _ _ S hS =>
  h _ _ _ _ S (hS.congr_right hab fun p u v hp => (hT p u v hp).symm)

/-- Stretches follow one another at a still time in general position. -/
theorem HoldsBetween.trans (h : T.HoldsBetween P a b) (h' : T.HoldsBetween P b c)
    (hP : IsMovieClosed P deaths) (hab : a < b) (hbc : b < c) (ha : 0 ≤ a) (hc : c ≤ 1) {B : Link}
    (hB : T.IsStillAt b B) (hgen : T.IsGenericOver b univ) : T.HoldsBetween P a c := by
  intro n₀ n₁ A₀ A₁ S hS
  obtain ⟨δ, hδ, hstill⟩ := hB
  have hac : 0 < c - a := by linarith
  have hs : (b - a) / (c - a) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hac, (div_lt_one hac).2 (by linarith)⟩
  let M := Knot.Link.ofPeriodOne B (Equiv.refl _)
  have hM : M.toPeriodOne = B := Knot.Link.toPeriodOne_ofPeriodOne B
  have hS' : S.toSlab.IsStillAt ((b - a) / (c - a)) M.toPeriodOne := by
    refine ⟨δ / (c - a), div_pos hδ hac, fun τ hτ hτb => ?_⟩
    rw [hS.isSliceAt_iff (hab.trans hbc) hτ, hM]
    have hm := IsPart.mem_Icc_of_mem_Icc (hab.trans hbc).le hτ
    refine hstill _ ⟨ha.trans hm.1, hm.2.trans hc⟩ ?_
    rw [show a + τ * (c - a) - b = (τ - (b - a) / (c - a)) * (c - a) by field_simp; ring,
      abs_mul, abs_of_pos hac]
    exact (le_div_iff₀ hac).1 hτb
  obtain ⟨S₁, S₂, hS₁, hS₂, hiso⟩ := S.exists_cut hs hS'
  obtain ⟨D, hD⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne (L := M)
    ((hM.symm ▸ hstill b ⟨by linarith, by linarith⟩ (by simpa using hδ.le) :
      T.IsSliceAt b M.toPeriodOne).isGeneric hgen)
  have e : a + (b - a) / (c - a) * (c - a) = b := by rw [div_mul_cancel₀ _ hac.ne']; ring
  have h₁ := hS₁.trans hS hs.1.le le_rfl hs.2.le
  have h₂ := hS₂.trans hS hs.2.le hs.1.le le_rfl
  rw [zero_mul, add_zero, e] at h₁
  rw [one_mul, add_sub_cancel, e] at h₂
  exact hP.holds_isotopicB hiso.symm
    (hP.holds_stack hD (h _ _ _ _ S₁ h₁) (h' _ _ _ _ S₂ h₂))

/-- An isotopy of a window inside a stretch keeps the property of the stretch. -/
theorem HoldsBetween.of_window {T' : LinkCobordism L₀ L₁} (h : T'.HoldsBetween P a b)
    (hP : IsMovieClosed P deaths) {F : ℝ → SpaceTime ≃ SpaceTime} {a' b' : ℝ}
    (hF : IsWindowIsotopy a' b' F) (ha' : a < a') (hb' : b' < b) (hab : a < b)
    (hcar : T'.carrier = F 1 '' T.carrier)
    (hfr : ∀ p u v, T.IsPositiveFrame p u v →
      T'.IsPositiveFrame (F 1 p) (fderiv ℝ (F 1) p u) (fderiv ℝ (F 1) p v)) :
    T.HoldsBetween P a b := by
  intro n₀ n₁ A₀ A₁ S hS
  have hba : 0 < b - a := sub_pos.2 hab
  let A : SpaceTime ≃ SpaceTime := (Knot.timeAffine (b - a) a hba.ne').toEquiv
  let G : ℝ → SpaceTime ≃ SpaceTime := fun s => (A.trans (F s)).trans A.symm
  have hA : ContDiff ℝ ∞ A := Knot.contDiff_timeAffine _ _ _
  have hA' : ContDiff ℝ ∞ A.symm := Knot.contDiff_timeAffine_symm _ _ _
  have hAc : ∀ t, (b - a) * t + a = a + t * (b - a) := fun t => by ring
  have hG : IsWindowIsotopy ((a' - a) / (b - a)) ((b' - a) / (b - a)) G := by
    refine ⟨hA'.comp (hF.contDiff.comp (contDiff_fst.prodMk (hA.comp contDiff_snd))),
      hA'.comp (hF.contDiff_symm.comp (contDiff_fst.prodMk (hA.comp contDiff_snd))),
      by simp [G, hF.map_zero], fun s p => ?_, fun s p hp => ?_⟩
    · show ((F s (A p)).2 - a) / (b - a) = p.2
      rw [hF.snd_eq]
      exact Knot.affine_cancel_left hba.ne' a p.2
    · show A.symm (F s (A p)) = p
      rw [hF.eq_self s (A p) fun hm => hp ?_, Equiv.symm_apply_apply]
      obtain ⟨h₁, h₂⟩ : a' < (b - a) * p.2 + a ∧ (b - a) * p.2 + a < b' := hm
      exact ⟨(div_lt_iff₀ hba).2 (by linarith), (lt_div_iff₀ hba).2 (by linarith)⟩
  obtain ⟨Φ, hΦ⟩ := hG.exists_map (L₀ := A₀.toPeriodOne) (L₁ := A₁.toPeriodOne)
    (div_pos (by linarith) hba) ((div_lt_one hba).2 (by linarith))
  obtain ⟨himg, hpush, hrel, -⟩ := hΦ S.toSlab
  obtain ⟨S', hiso, hS'⟩ := S.exists_isotopicB_toSlab_eq hrel
  refine hP.holds_isotopicB hiso.symm (h _ _ _ _ S' ?_)
  rw [hS']
  intro p u v hp
  have hGd := (contDiff_apply_one hG.contDiff).differentiable (by simp)
  have hGd' := (contDiff_symm_apply_one hG.contDiff_symm).differentiable (by simp)
  have hFd := (contDiff_apply_one hF.contDiff).differentiable (by simp)
  have hFd' := (contDiff_symm_apply_one hF.contDiff_symm).differentiable (by simp)
  rw [isPositiveFrame_image_iff hGd hGd' himg hpush, isPositiveFrame_image_iff hFd hFd' hcar hfr,
    hS _ _ _ (by rwa [hG.snd_symm_eq])]
  -- both sides read the frames of `T` at one point
  have hsymm : ⇑(G 1).symm = A.symm ∘ (F 1).symm ∘ A := funext fun z => rfl
  have hd : ∀ z, fderiv ℝ (G 1).symm p z =
      Knot.timeScale (b - a)⁻¹ (fderiv ℝ (F 1).symm (A p) (Knot.timeScale (b - a) z)) := fun z => by
    have e₁ := (hA.differentiable (by simp) p).hasFDerivAt
    have e₂ := ((hFd' (A p)).hasFDerivAt).comp p e₁
    have e₃ := (hA'.differentiable (by simp) ((F 1).symm (A p))).hasFDerivAt.comp p e₂
    rw [← hsymm] at e₃
    rw [e₃.fderiv, show fderiv ℝ A p = Knot.timeScale (b - a) from Knot.fderiv_timeAffine ..,
      show fderiv ℝ A.symm ((F 1).symm (A p)) = Knot.timeScale (b - a)⁻¹ from
        Knot.fderiv_timeAffine_symm ..]
    rfl
  have hpt : (((G 1).symm p).1, a + ((G 1).symm p).2 * (b - a)) = (F 1).symm (A p) := by
    conv_rhs => rw [← A.apply_symm_apply ((F 1).symm (A p))]
    exact Prod.ext rfl (hAc _).symm
  have hAp : A p = (p.1, a + p.2 * (b - a)) := Prod.ext rfl (hAc p.2)
  rw [hpt, hd u, hd v, ← hAp]
  simp [Knot.timeScale_apply, hba.ne']

/-- Near a time in general position an isotopy of an arbitrarily small window makes the surface
still at it, in general position on the whole window; it only changes the times of the slices,
towards that time. -/
theorem exists_stillWindow {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hgen : T.IsGenericOver t univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (H : ℝ → SpaceTime ≃ SpaceTime) (L : Link), 0 < η ∧ 2 * η < ε ∧
      Icc (t - 2 * η) (t + 2 * η) ⊆ Ioo 0 1 ∧
      IsWindowIsotopy (t - 2 * η) (t + 2 * η) H ∧
      ∀ T' : LinkCobordism L₀ L₁, T'.carrier = H 1 '' T.carrier →
        (∀ p u v, T.IsPositiveFrame p u v →
          T'.IsPositiveFrame (H 1 p) (fderiv ℝ (H 1) p u) (fderiv ℝ (H 1) p v)) →
        T'.IsStillAt t L ∧ (∀ τ ∈ Icc (t - 2 * η) (t + 2 * η), T'.IsGenericOver τ univ) ∧
          ∀ τ, ∃ τ' ∈ uIcc τ t, (τ ∉ Ioo (t - 2 * η) (t + 2 * η) → τ' = τ) ∧
            ∀ x, (x, τ) ∈ T'.carrier ↔ (x, τ') ∈ T.carrier := by
  obtain ⟨D, L, hL, -⟩ := T.exists_drawing_of_isGenericOver (Ioo_subset_Icc_self ht) hgen
  obtain ⟨R, hR⟩ := T.isCompact.bddAbove_image
    (f := fun z : SpaceTime => ‖z.1‖ ^ 2) (by fun_prop)
  let κ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => Real.smoothTransition (R + 1 - ‖x‖ ^ 2)
  have hκ : ∀ z ∈ T.carrier, κ z.1 = 1 := fun z hz => Real.smoothTransition.one_of_one_le
    (by linarith [hR (mem_image_of_mem (fun z : SpaceTime => ‖z.1‖ ^ 2) hz)])
  have hκs : ContDiff ℝ ∞ κ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hκc : HasCompactSupport κ := HasCompactSupport.intro
    (isCompact_closedBall 0 (Real.sqrt (|R| + 1))) fun x hx => by
      by_contra hne
      refine hx (mem_closedBall_zero_iff.2 ((Real.le_sqrt (norm_nonneg _) (by positivity)).2 ?_))
      by_contra hlt
      exact hne (Real.smoothTransition.zero_of_nonpos
        (by linarith [not_le.1 hlt, le_abs_self R]))
  have hκ01 : ∀ x, κ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hgenρ := T.eventually_isGenericOver_retiming isClosed_univ hgen (ρ := fun _ => (0 : ℝ))
    contDiff_const (HasCompactSupport.intro isCompact_empty fun _ _ => rfl)
    fun _ => ⟨le_rfl, zero_le_one⟩
  have hnear : ∀ᶠ τ in 𝓝 t, τ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ p ∈ T.carrier, p.2 = τ → ¬ T.IsCriticalPoint p := by
    obtain ⟨η, hη, hg⟩ := ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin).and
        hgenρ).exists
    have hη' : 0 < η := hη
    filter_upwards [isOpen_Ioo.mem_nhds ht,
      Icc_mem_nhds (show t - 2 * η < t by linarith) (show t < t + 2 * η by linarith)] with τ h₁ h₂
    exact ⟨h₁, fun p hp hpτ => ((hg (fun _ => 0) contDiff_const
      (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ h => absurd rfl h) T (by simp) τ h₂).1 p
        ⟨hp, hpτ, mem_univ _⟩).1⟩
  obtain ⟨η, hη, hηε, hη0, hη1, hret, hsta⟩ :=
    ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin).and
      (((eventually_lt_nhds (half_pos hε)).filter_mono nhdsWithin_le_nhds).and
        (((eventually_lt_nhds (half_pos ht.1)).filter_mono nhdsWithin_le_nhds).and
          (((eventually_lt_nhds (half_pos (sub_pos.2 ht.2))).filter_mono nhdsWithin_le_nhds).and
            ((T.eventually_exists_retiming hnear hκs hκc hκ01).and hgenρ))))).exists
  let φ : ContDiffBump t := ⟨η, 2 * η, hη, by linarith⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hφ01 : ∀ τ, φ τ ∈ Icc (0 : ℝ) 1 := fun _ => ⟨φ.nonneg, φ.le_one⟩
  have hφ₀ : ∀ τ, φ τ ≠ 0 → τ ∈ Ioo (t - 2 * η) (t + 2 * η) := fun τ hτ => by
    have hτ' : τ ∈ Metric.ball t (2 * η) := φ.support_eq ▸ mem_support.2 hτ
    rwa [Real.ball_eq_Ioo] at hτ'
  have hφ₁ : ∀ τ, |τ - t| ≤ η → φ τ = 1 := fun τ hτ =>
    φ.one_of_mem_closedBall (Metric.mem_closedBall.2 hτ)
  obtain ⟨H, hwin, hfix, himg⟩ := hret φ hφ hφ01 hφ₀
  have himg' : H 1 '' T.carrier =
      {z : SpaceTime | (z.1, z.2 + φ z.2 * (1 - (0 : ℝ)) * (t - z.2)) ∈ T.carrier} := by
    rw [himg]
    ext z
    simp only [mem_ofPred_eq, sub_zero, mul_one]
    constructor <;> intro hz
    · rwa [hκ (z.1, _) hz, mul_one] at hz
    · rw [show κ z.1 = 1 from hκ (z.1, z.2 + φ z.2 * (t - z.2)) hz, mul_one]
      exact hz
  refine ⟨η, H, L, hη, by linarith, fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hwin,
    fun T' hT' hfr => ?_⟩
  rw [himg'] at hT'
  refine ⟨⟨η / 2, half_pos hη, fun τ hτ hτt => ?_⟩, hsta φ hφ hφ01 hφ₀ T' hT', fun τ =>
    ⟨τ + φ τ * (t - τ), ?_, fun hne => ?_, fun x => by simp [hT']⟩⟩
  rotate_left
  · obtain ⟨h0, h1⟩ := hφ01 τ
    rw [mem_uIcc]
    rcases le_total τ t with h | h
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · rw [by_contra fun h => hne (hφ₀ τ h), zero_mul, add_zero]
  have hmem : ∀ x, ∀ σ ∈ Ioo (t - η) (t + η) ∩ Icc 0 1,
      ((x, σ) ∈ T'.carrier ↔ x ∈ L.image) := fun x σ hσ => by
    rw [hT', mem_ofPred_eq, hφ₁ σ (abs_le.2 ⟨by linarith [hσ.1.1], by linarith [hσ.1.2]⟩), ← hL.1]
    simp
  have hT't : T'.IsSliceAt t L := by
    refine ⟨Set.ext fun x => hmem x t ⟨⟨by linarith, by linarith⟩, Ioo_subset_Icc_self ht⟩,
      fun i s => ?_⟩
    obtain ⟨w, hw, hpos⟩ := hL.2 i s
    have h1 := hfr _ _ _ hpos
    have hHd := (contDiff_apply_one hwin.contDiff).differentiable (by simp)
    rw [hfix _ (Or.inl rfl), EndFixed.fderiv_horizontal (hHd _)
      (fun y => hfix (y, t) (Or.inl rfl))] at h1
    refine ⟨fderiv ℝ (H 1) (L.curve i s, t) w, ?_, h1⟩
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := H 1 (L.curve i s, t))).comp (L.curve i s, t)
      (hHd (L.curve i s, t)).hasFDerivAt
    rw [show Prod.snd ∘ (H 1 : SpaceTime → SpaceTime) = Prod.snd from funext (hwin.snd_eq 1)] at h2
    have := congrArg (fun f : SpaceTime →L[ℝ] ℝ => f w) (h2.unique hasFDerivAt_snd)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at this
    rwa [this]
  have hτ' : τ ∈ Ioo (t - η) (t + η) ∩ Icc 0 1 :=
    ⟨by rw [abs_le] at hτt; constructor <;> linarith [hτt.1, hτt.2], hτ⟩
  have hprod := T'.isProductAt_of_open (L := L) isOpen_Ioo
    (I := Ioo (t - η) (t + η) ∩ Icc 0 1) (ordConnected_Ioo.inter ordConnected_Icc).isPreconnected
    subset_rfl hmem
    (t₀ := t) ⟨⟨by linarith, by linarith⟩, Ioo_subset_Icc_self ht⟩ hT't hτ'
  refine ⟨Set.ext fun x => hprod.mem_iff x, fun i s => ⟨(0, 1), one_pos, ?_⟩⟩
  refine (hprod.pos_iff _ _ _).2 ⟨L.mem_image_curve i s,
    (hprod.mem_span_iff _ (L.mem_image_curve i s) _).2 ⟨0, by simp⟩,
    (hprod.mem_span_iff _ (L.mem_image_curve i s) _).2 ⟨1, by simp [L.velocityAt_curve]⟩, ?_⟩
  rw [Product.form_apply]
  simpa [L.velocityAt_curve] using real_inner_self_pos.2 (L.deriv_ne_zero i s)

end Canon.LinkCobordism

end
