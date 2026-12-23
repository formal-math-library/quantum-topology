/-
The critical points of a Morse height on the annulus of a concordance.
-/
import Canon.Lemmas.Bordism.CoveringEuler
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Knot.Concordance.AnnulusSlicing
import Canon.Lemmas.Knot.Concordance.Perturbation

/-!
# Minima, maxima and saddles of a height on the annulus

The height of a concordance is a function on an annulus that is the coordinate of the collars near
the two ends.  If all its critical points are non-degenerate, its minima and maxima are together as
many as its saddles: the Euler characteristic of the annulus is zero.  The critical values need not
be different.

## Main results

* `Checks.AnnulusHeightCount.encard_isMinAt_add_encard_isMaxAt`
-/

open Set Filter Topology Manifold Knot BordismB
open scoped ContDiff Manifold

noncomputable section

namespace Checks.AnnulusHeightCount

/-- An increasing change of the values which turns the height of the cylinder into the coordinate
of its collars near both ends. -/
theorem exists_collar_reparam :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ u, 0 < deriv κ u) ∧ κ 0 = 0 ∧ κ 1 = 1 ∧
      ∃ δ > 0, ∀ s : ℝ, 0 ≤ s → s < δ →
        κ (collarProfile s) = s ∧ κ (1 - collarProfile s) = 1 - s := by
  have h₁ : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (fun u : ℝ => 0 + u / (1 - 2 * u)) u ∧
      0 < deriv (fun u : ℝ => 0 + u / (1 - 2 * u)) u := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    exact contDiffAt_add_collarProfileInv 0 hu
  have h₂ : ∀ᶠ v in 𝓝 (1 : ℝ), ContDiffAt ℝ ∞ (fun v : ℝ => 1 - (1 - v) / (2 * v - 1)) v ∧
      0 < deriv (fun v : ℝ => 1 - (1 - v) / (2 * v - 1)) v := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with v hv
    exact contDiffAt_sub_collarProfileInv 1 hv
  obtain ⟨κ, hκ, hpos, he₁, he₂⟩ :=
    MorseModel.exists_contDiff_deriv_pos_eventuallyEq zero_lt_one h₁ h₂ (by simp)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.1 he₁
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.1 he₂
  refine ⟨κ, hκ, hpos, by simpa using he₁.eq_of_nhds, by simpa using he₂.eq_of_nhds,
    min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hsδ => ?_⟩
  have h1 : (0 : ℝ) < 1 + 2 * s := by linarith
  have hle : collarProfile s ≤ s := by
    unfold collarProfile
    rw [div_le_iff₀ h1]
    nlinarith
  have hnn := collarProfile_nonneg hs
  have heq : collarProfile s / (1 - 2 * collarProfile s) = s := by
    unfold collarProfile
    field_simp
    ring
  constructor
  · refine (hb₁ ?_).trans ?_
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      exact hle.trans_lt (hsδ.trans_le (min_le_left _ _))
    · show 0 + collarProfile s / (1 - 2 * collarProfile s) = s
      rw [zero_add, heq]
  · refine (hb₂ ?_).trans ?_
    · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg hnn]
      exact hle.trans_lt (hsδ.trans_le (min_le_right _ _))
    · show 1 - (1 - (1 - collarProfile s)) / (2 * (1 - collarProfile s) - 1) = 1 - s
      rw [sub_sub_cancel, show 2 * (1 - collarProfile s) - 1 = 1 - 2 * collarProfile s by ring, heq]

variable {g : ℝ × ℝ → ℝ} {κ : ℝ → ℝ}

/-- The derivative of a function after a change of its values. -/
theorem fderiv_comp_reparam (hκ : ContDiff ℝ ∞ κ) (hg : ContDiff ℝ ∞ g) :
    fderiv ℝ (κ ∘ g) = fun p => deriv κ (g p) • fderiv ℝ g p := funext fun p =>
  ((hκ.differentiable (by simp) (g p)).hasDerivAt.comp_hasFDerivAt p
    (hg.differentiable (by simp) p).hasFDerivAt).fderiv

/-- At a critical point a change of the values multiplies the second derivative by a number. -/
theorem fderiv_fderiv_comp_reparam (hκ : ContDiff ℝ ∞ κ) (hg : ContDiff ℝ ∞ g) {p : ℝ × ℝ}
    (h0 : fderiv ℝ g p = 0) :
    fderiv ℝ (fderiv ℝ (κ ∘ g)) p = deriv κ (g p) • fderiv ℝ (fderiv ℝ g) p := by
  rw [fderiv_comp_reparam hκ hg]
  have hd1 : DifferentiableAt ℝ (fun z => deriv κ (g z)) p :=
    ((contDiff_infty_iff_deriv.1 hκ).2.comp hg).differentiable (by simp) p
  have hd2 : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  rw [(hd1.hasFDerivAt.fun_smul hd2.hasFDerivAt).fderiv, h0]
  simp

/-- A change of the values keeps the critical points of a function on the annulus. -/
theorem isCriticalPoint_comp_reparam_iff (hκ : ContDiff ℝ ∞ κ) (hpos : ∀ u, 0 < deriv κ u)
    (hg : IsAnnulusHeight g) (x : (cylinder circle).carrier) :
    IsCriticalPoint (𝓡∂ 2) (annulusFun (κ ∘ g)) x ↔
      ∃ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 ∧ annulusPoint p = x ∧ fderiv ℝ g p = 0 := by
  have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (annulusFun g) x :=
    (hg.contMDiff_annulusFun x).mdifferentiableAt (by simp)
  have hκd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) κ (annulusFun g x) :=
    (hκ.differentiable (by simp) _).mdifferentiableAt
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (annulusFun (κ ∘ g)) x =
      deriv κ (annulusFun g x) • mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (annulusFun g) x := by
    rw [show annulusFun (κ ∘ g) = κ ∘ annulusFun g from rfl, mfderiv_comp x hκd hd,
      mfderiv_eq_fderiv, (hκ.differentiable (by simp) _).hasDerivAt.hasFDerivAt.fderiv]
    ext v
    exact mul_comm (G := ℝ) _ _
  constructor
  · rintro ⟨-, h0⟩
    rw [h1] at h0
    exact hg.exists_of_isCriticalPoint ⟨hd, (smul_eq_zero.1 h0).resolve_left (hpos _).ne'⟩
  · rintro ⟨p, hp, rfl, h0⟩
    refine ⟨hκd.comp _ hd, ?_⟩
    rw [h1, ((hg.isCriticalPoint_annulusFun_annulusPoint_iff hp).2 h0).2]
    exact ContinuousLinearMap.ext fun v => mul_zero (M₀ := ℝ) _

/-- The height of a concordance with non-degenerate critical points, its values changed near the
ends, is a Morse function on the annulus. -/
theorem isMorseOn_annulusFun (hκ : ContDiff ℝ ∞ κ) (hpos : ∀ u, 0 < deriv κ u) (hκ0 : κ 0 = 0)
    (hκ1 : κ 1 = 1) {δ : ℝ} (hδ : 0 < δ) (hend : ∀ s : ℝ, 0 ≤ s → s < δ →
      κ (collarProfile s) = s ∧ κ (1 - collarProfile s) = 1 - s)
    (hg : IsAnnulusHeight g)
    (hnd : ∀ p, fderiv ℝ g p = 0 → Function.Injective (fderiv ℝ (fderiv ℝ g) p)) :
    IsMorseOn (cylinder circle) (annulusFun (κ ∘ g)) 0 1 := by
  have hmono : StrictMono κ := strictMono_of_deriv_pos hpos
  obtain ⟨ε₀, hε₀, h0⟩ := hg.exists_annulusFun_eq_of_lt
  obtain ⟨ε₁, hε₁, h1⟩ := hg.exists_annulusFun_eq_of_gt
  have hle : ∀ s : ℝ, 0 ≤ s → collarProfile s ≤ s := fun s hs => by
    unfold collarProfile
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hcomp : annulusFun (κ ∘ g) = κ ∘ annulusFun g := rfl
  rw [hcomp]
  refine ⟨hκ.contMDiff.comp hg.contMDiff_annulusFun, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · refine ⟨min δ ε₀, lt_min hδ hε₀, fun p hp => ?_⟩
    have hs : 0 ≤ halfLineCoord p.1 := halfLineCoord_nonneg p.1
    have hp' : halfLineCoord p.1 < min δ ε₀ := hp
    have e := h0 ((cylinder circle).inCollar p) (by
      rw [cylinderHeight_inCollar]
      exact (hle _ hs).trans_lt (hp'.trans_le (min_le_right _ _)))
    show κ (annulusFun g _) = _
    rw [e, cylinderHeight_inCollar, (hend _ hs (hp'.trans_le (min_le_left _ _))).1, zero_add]
    rfl
  · refine ⟨min δ ε₁, lt_min hδ hε₁, fun p hp => ?_⟩
    have hs : 0 ≤ halfLineCoord p.1 := halfLineCoord_nonneg p.1
    have hp' : halfLineCoord p.1 < min δ ε₁ := hp
    have e := h1 ((cylinder circle).outCollar p) (by
      rw [cylinderHeight_outCollar]
      linarith [hle _ hs, hp'.trans_le (min_le_right _ _)])
    show κ (annulusFun g _) = _
    rw [e, cylinderHeight_outCollar, (hend _ hs (hp'.trans_le (min_le_left _ _))).2]
    rfl
  · intro x hx
    have hx' : cylinderHeight circle x ∈ Ioo (0 : ℝ) 1 :=
      (isInteriorPoint_iff_cylinderHeight_mem_Ioo x).1
        (((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right hx)
    obtain ⟨l, u⟩ := hg.annulusFun_mem_Ioo hx'
    exact ⟨by rw [← hκ0]; exact hmono l, by rw [← hκ1]; exact hmono u⟩
  · intro x hx
    obtain ⟨p, hp, rfl, h0⟩ := (isCriticalPoint_comp_reparam_iff hκ hpos hg x).1 hx
    have hslit := annulusAngle_annulusPoint_mul_inv_mem_slitPlane p
    have hlift := annulusLift_fst_annulusPoint (Ioo_subset_Icc_self hp)
    have hint : cylinderHeight circle (annulusPoint p) ∈ Ioo (0 : ℝ) 1 := by
      rw [cylinderHeight_annulusPoint (Ioo_subset_Icc_self hp)]
      exact hp
    have hf : annulusFun (κ ∘ g) = (κ ∘ g) ∘ annulusLift p.1 := funext fun w' =>
      congrArg κ (hg.annulusFun_eq _ w')
    refine Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp (ι := annulusLift p.1)
      (g := κ ∘ g) ((isInteriorPoint_iff_cylinderHeight_mem_Ioo _).2 hint)
      ((contMDiffAt_annulusLift p.1 hslit).of_le (by norm_cast))
      (bijective_mfderiv_annulusLift p.1 hslit hint)
      ((hκ.comp hg.contDiff).contDiffAt.of_le (by norm_cast)) ?_ ?_
      (Eventually.of_forall fun w' => congrFun hf w')
    · rw [hlift, fderiv_comp_reparam hκ hg.contDiff]
      simp [h0]
    · rw [hlift, fderiv_fderiv_comp_reparam hκ hg.contDiff h0]
      intro w hw
      by_contra hne
      push Not at hne
      refine hw (hnd p h0 ?_)
      rw [map_zero]
      refine ContinuousLinearMap.ext fun w' => ?_
      exact (mul_eq_zero.1 (hne w')).resolve_left (hpos _).ne'

/-- The kinds of the critical points are the indices of the Morse function on the annulus. -/
theorem morseIndex_annulusFun (hκ : ContDiff ℝ ∞ κ) (hpos : ∀ u, 0 < deriv κ u)
    (hg : IsAnnulusHeight g) {p : ℝ × ℝ} :
    (IsMinAt g p → morseIndexB (𝓡∂ 2) (annulusFun (κ ∘ g)) (annulusPoint p) = 0) ∧
      (IsMaxAt g p → morseIndexB (𝓡∂ 2) (annulusFun (κ ∘ g)) (annulusPoint p) = 2) ∧
      (IsSaddleAt g p → morseIndexB (𝓡∂ 2) (annulusFun (κ ∘ g)) (annulusPoint p) = 1) := by
  have key : fderiv ℝ g p = 0 → fderiv ℝ (κ ∘ g) p = 0 ∧
      (∀ v, fderiv ℝ (fderiv ℝ (κ ∘ g)) p v v = deriv κ (g p) * fderiv ℝ (fderiv ℝ g) p v v) ∧
      morseIndexB (𝓡∂ 2) (annulusFun (κ ∘ g)) (annulusPoint p) =
        sigNeg (LinearMap.BilinMap.toQuadraticMap
          (fderiv ℝ (fderiv ℝ (κ ∘ g)) p).toLinearMap₁₂) := by
    intro h0
    have hp := hg.snd_mem_Ioo_of_fderiv_eq_zero h0
    have hslit := annulusAngle_annulusPoint_mul_inv_mem_slitPlane p
    have hlift := annulusLift_fst_annulusPoint (Ioo_subset_Icc_self hp)
    have hint : cylinderHeight circle (annulusPoint p) ∈ Ioo (0 : ℝ) 1 := by
      rw [cylinderHeight_annulusPoint (Ioo_subset_Icc_self hp)]
      exact hp
    have hf : annulusFun (κ ∘ g) = (κ ∘ g) ∘ annulusLift p.1 := funext fun w' =>
      congrArg κ (hg.annulusFun_eq _ w')
    have h1 : fderiv ℝ (κ ∘ g) p = 0 := by
      rw [fderiv_comp_reparam hκ hg.contDiff]
      simp [h0]
    refine ⟨h1, fun v => ?_, ?_⟩
    · rw [fderiv_fderiv_comp_reparam hκ hg.contDiff h0]
      rfl
    · have h2 := Manifold.morseIndex_of_eventuallyEq_comp (I := 𝓡∂ 2) (f := annulusFun (κ ∘ g))
        (ι := annulusLift p.1) (g := κ ∘ g) (x := annulusPoint p)
        ((isInteriorPoint_iff_cylinderHeight_mem_Ioo _).2 hint)
        ((contMDiffAt_annulusLift p.1 hslit).of_le (by norm_cast))
        (bijective_mfderiv_annulusLift p.1 hslit hint)
        ((hκ.comp hg.contDiff).contDiffAt.of_le (by norm_cast))
        (by rw [hlift]; exact h1) (Eventually.of_forall fun w' => congrFun hf w')
      rw [h2, hlift]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> obtain ⟨h1, h2, h3⟩ := key h.1 <;> rw [h3]
  · exact IsMinAt.sigNeg_eq ⟨h1, fun v hv => by
      rw [h2]; exact mul_pos (hpos _) (h.2 v hv)⟩
  · exact IsMaxAt.sigNeg_eq ⟨h1, fun v hv => by
      rw [h2]; exact mul_neg_of_pos_of_neg (hpos _) (h.2 v hv)⟩
  · obtain ⟨-, ⟨v, hv⟩, w, hw⟩ := h
    exact IsSaddleAt.sigNeg_eq ⟨h1, ⟨v, by rw [h2]; exact mul_neg_of_pos_of_neg (hpos _) hv⟩,
      w, by rw [h2]; exact mul_pos (hpos _) hw⟩

/-- **Minima plus maxima equal saddles.**  If the critical points of the height of a concordance
are non-degenerate, its minima and maxima in one period are together as many as its saddles. -/
theorem encard_isMinAt_add_encard_isMaxAt (hg : IsAnnulusHeight g)
    (hnd : ∀ p, fderiv ℝ g p = 0 → Function.Injective (fderiv ℝ (fderiv ℝ g) p)) :
    {r : ℝ × ℝ | r.1 ∈ Ico 0 (2 * Real.pi) ∧ IsMinAt g r}.encard +
        {r : ℝ × ℝ | r.1 ∈ Ico 0 (2 * Real.pi) ∧ IsMaxAt g r}.encard =
      {r : ℝ × ℝ | r.1 ∈ Ico 0 (2 * Real.pi) ∧ IsSaddleAt g r}.encard := by
  obtain ⟨κ, hκ, hpos, hκ0, hκ1, δ, hδ, hend⟩ := exists_collar_reparam
  have h := isMorseOn_annulusFun hκ hpos hκ0 hκ1 hδ hend hg hnd
  set f := annulusFun (κ ∘ g) with hf
  -- the count on the annulus
  have hcount : {x ∈ criticalSet (cylinder circle) f | morseIndexB (𝓡∂ 2) f x = 0}.encard +
      {x ∈ criticalSet (cylinder circle) f | morseIndexB (𝓡∂ 2) f x = 2}.encard =
      {x ∈ criticalSet (cylinder circle) f | morseIndexB (𝓡∂ 2) f x = 1}.encard := by
    obtain ⟨f', h', hC, hinj, hidx⟩ := h.exists_injOn_morseIndex
    obtain ⟨a, rfl⟩ := h'.exists_adaptedMorseFunction hinj
    have hfin : Finite (ConnectedComponents circle.carrier) :=
      Nat.finite_of_card_ne_zero (by rw [card_connectedComponents_circle]; exact one_ne_zero)
    obtain ⟨s⟩ := a.nonempty_slicing
      (Finite.equivFinOfCardEq card_connectedComponents_circle).symm
      (Finite.equivFinOfCardEq card_connectedComponents_circle).symm
    have key := s.card_index_zero_add_card_index_two
    have hcard : ∀ k : ℕ, ((Nat.card {i : Fin s.slabs //
        ∃ x, IsCriticalPoint (𝓡∂ 2) a.toFun x ∧
          a.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          morseIndexB (𝓡∂ 2) a.toFun x = k} : ℕ) : ℕ∞) =
        {x ∈ criticalSet (cylinder circle) f | morseIndexB (𝓡∂ 2) f x = k}.encard := by
      intro k
      rw [s.card_slab_index_eq k, ← ((h.finite_criticalSet).subset (sep_subset _ _)).cast_ncard_eq,
        ← Nat.card_coe_set_eq]
      congr 1
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      constructor
      · rintro ⟨hx, hk⟩
        have hx' : x ∈ criticalSet _ f := (Set.ext_iff.1 hC x).1 hx
        exact ⟨hx', (hidx x hx').symm.trans hk⟩
      · rintro ⟨hx, hk⟩
        exact ⟨(Set.ext_iff.1 hC x).2 hx, (hidx x hx).trans hk⟩
    rw [← hcard 0, ← hcard 2, ← hcard 1, ← key]
    push_cast
    rfl
  -- the points of the annulus and their parameters
  have hset : ∀ (T : ℝ × ℝ → Prop) (k : ℕ), (∀ p, T p → fderiv ℝ g p = 0) →
      (∀ p (m : ℤ), T p → T (p + deck m)) →
      (∀ p, fderiv ℝ g p = 0 → (T p ↔ morseIndexB (𝓡∂ 2) f (annulusPoint p) = k)) →
      {r : ℝ × ℝ | r.1 ∈ Ico 0 (2 * Real.pi) ∧ T r}.encard =
        {x ∈ criticalSet (cylinder circle) f | morseIndexB (𝓡∂ 2) f x = k}.encard := by
    intro T k hT0 hTd hTk
    rw [← InjOn.encard_image (f := annulusPoint)]
    · congr 1
      ext x
      constructor
      · rintro ⟨r, ⟨-, hr⟩, rfl⟩
        have h0 := hT0 r hr
        exact ⟨(isCriticalPoint_comp_reparam_iff hκ hpos hg _).2
          ⟨r, hg.snd_mem_Ioo_of_fderiv_eq_zero h0, rfl, h0⟩, (hTk r h0).1 hr⟩
      · rintro ⟨hx, hk⟩
        obtain ⟨p, -, rfl, h0⟩ := (isCriticalPoint_comp_reparam_iff hκ hpos hg _).1 hx
        obtain ⟨m, hm⟩ := exists_add_deck_mem_Ico p
        exact ⟨p + deck m, ⟨hm, hTd p m ((hTk p h0).2 hk)⟩, annulusPoint_add_deck p m⟩
    · rintro p ⟨hp, hTp⟩ q ⟨hq, hTq⟩ hpq
      obtain ⟨m, rfl⟩ := exists_eq_add_deck_of_annulusPoint_eq
        (Ioo_subset_Icc_self (hg.snd_mem_Ioo_of_fderiv_eq_zero (hT0 p hTp)))
        (Ioo_subset_Icc_self (hg.snd_mem_Ioo_of_fderiv_eq_zero (hT0 q hTq))) hpq
      have h1 : q.1 + m * (2 * Real.pi) ∈ Ico (0 : ℝ) (2 * Real.pi) := by simpa [deck_fst] using hp
      have h2 : (m : ℝ) < 1 := by
        by_contra hm
        rw [not_lt] at hm
        nlinarith [h1.2, hq.1, Real.pi_pos]
      have h3 : (-1 : ℝ) < m := by
        by_contra hm
        rw [not_lt] at hm
        nlinarith [h1.1, hq.2, Real.pi_pos]
      have h4 : m = 0 := by
        have h5 : m < 1 := by exact_mod_cast h2
        have h6 : -1 < m := by exact_mod_cast h3
        omega
      rw [h4, deck_zero, add_zero]
  have hd1 : ∀ (p : ℝ × ℝ) (m : ℤ), fderiv ℝ g (p + deck m) = fderiv ℝ g p := hg.fderiv_add_deck
  have hd2 : ∀ (p : ℝ × ℝ) (m : ℤ),
      fderiv ℝ (fderiv ℝ g) (p + deck m) = fderiv ℝ (fderiv ℝ g) p :=
    fderiv_add_deck_of_forall fun p => hg.fderiv_add_deck p 1
  have hidx : ∀ p, fderiv ℝ g p = 0 →
      (IsMinAt g p ↔ morseIndexB (𝓡∂ 2) f (annulusPoint p) = 0) ∧
        (IsMaxAt g p ↔ morseIndexB (𝓡∂ 2) f (annulusPoint p) = 2) ∧
        (IsSaddleAt g p ↔ morseIndexB (𝓡∂ 2) f (annulusPoint p) = 1) := by
    intro p h0
    obtain ⟨i0, i2, i1⟩ := morseIndex_annulusFun hκ hpos hg (p := p)
    rw [← hf] at i0 i1 i2
    rcases isMinAt_or_isMaxAt_or_isSaddleAt hg.contDiff h0 (hnd p h0) with h | h | h
    · have h' : ¬ IsSaddleAt g p := fun h' => h'.not_isMinAt h
      simp [i0 h, h, h.not_isMaxAt, h']
    · have h' : ¬ IsMinAt g p := fun h' => h'.not_isMaxAt h
      have h'' : ¬ IsSaddleAt g p := fun h' => h'.not_isMaxAt h
      simp [i2 h, h, h', h'']
    · simp [i1 h, h, h.not_isMinAt, h.not_isMaxAt]
  rw [hset (IsMinAt g) 0 (fun p h => h.1) (fun p m h => by
      unfold IsMinAt at h ⊢; rwa [hd1, hd2]) fun p h => (hidx p h).1,
    hset (IsMaxAt g) 2 (fun p h => h.1) (fun p m h => by
      unfold IsMaxAt at h ⊢; rwa [hd1, hd2]) fun p h => (hidx p h).2.1,
    hset (IsSaddleAt g) 1 (fun p h => h.1) (fun p m h => by
      unfold IsSaddleAt at h ⊢; rwa [hd1, hd2]) fun p h => (hidx p h).2.2, hcount]

end Checks.AnnulusHeightCount
