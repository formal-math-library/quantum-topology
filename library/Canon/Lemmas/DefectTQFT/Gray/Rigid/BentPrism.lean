import Canon.Lemmas.DefectTQFT.Gray.Cells.Switch
import Canon.Lemmas.DefectTQFT.Gray.Engine.MarkPieces
import Canon.Lemmas.DefectTQFT.Gray.Rigid.StraightSeat
import Canon.Lemmas.DefectTQFT.Gray.ZorroStraightening

/-!
# The prism over a straightening keeps the orientations

A homeomorphism of the plane straightens a diagram with bends when it carries each of its points to
one of the same stratum, with the surfaces reversed on the middle leg, where it also reverses the
middle coordinate along them. Its prism then keeps the orientations of the product picture, as
soon as the marks of the diagram are locally constant on surfaces off the creases.

## Main results

* `DefectTQFT.SurfaceWord.keepsMarks_prismMap_of_bentOn`,
  `DefectTQFT.SurfaceWord.keepsMarks_prismMap_of_bent`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

/-- Near a point of the open interval between the legs, or beside it, one stays there; at an end one
stays on the two neighbouring legs. -/
theorem eventually_leg_side {L : ℝ → ℝ} (hL : ContinuousAt L 0) :
    (L 0 < 1 → ∀ᶠ t in 𝓝 0, L t < 1) ∧ (2 < L 0 → ∀ᶠ t in 𝓝 0, 2 < L t) ∧
      (L 0 ∈ Ioo 1 2 → ∀ᶠ t in 𝓝 0, L t ∈ Ioo 1 2) ∧
      (L 0 = 1 → ∀ᶠ t in 𝓝 0, L t < 2) ∧ (L 0 = 2 → ∀ᶠ t in 𝓝 0, 1 < L t) :=
  ⟨fun h => hL.eventually (Iio_mem_nhds h), fun h => hL.eventually (Ioi_mem_nhds h),
    fun h => hL.eventually (Ioo_mem_nhds h.1 h.2),
    fun h => hL.eventually (Iio_mem_nhds (h.trans_lt one_lt_two)),
    fun h => hL.eventually (Ioi_mem_nhds (one_lt_two.trans_eq h.symm))⟩

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  (f : SurfaceWord A.data a b)

namespace SurfaceWord

variable {d : ℝ → ℝ → Mark D.Label} {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {leg : ℝ × ℝ → ℝ}

/-- Along one surface of the straight picture the marks of the bent diagram have the sign of the
direction of the middle coordinate. -/
theorem units_mul_pos_of_bent (hlegc : Continuous leg)
    (hbent : ∀ p ∈ unitSquare, IsBentMark (d p.1 p.2) (f.drawing (θ p).1) (leg p))
    (hlegs : IsLegwiseIncreasing f.letters.length θ leg)
    {P : ℝ → ℝ × ℝ} (hP : Continuous P) {x x' : D.Label 2 × ℤˣ} {Y Y' : ℝ}
    (hPy : ∀ t, (P t).2 = (P 0).2 + t * Y) (hY : Y ≠ 0)
    (hmem : ∀ᶠ t in 𝓝 0, P t ∈ unitSquare ∧ f.drawing (θ (P t)).1 = .surface x' ∧
      (θ (P t)).1 = (θ (P 0)).1 ∧ (θ (P t)).2 = (θ (P 0)).2 + t * Y' ∧
      d (P t).1 (P t).2 = .surface x) (hc : (θ (P 0)).1 ∈ levels f) :
    0 < ((x.2 : ℤ) : ℝ) * Y * (((x'.2 : ℤ) : ℝ) * Y') := by
  obtain ⟨i, hi, hspot⟩ := Finset.mem_image.1 hc
  rw [Finset.mem_range] at hi
  have mark : ∀ t, P t ∈ unitSquare → f.drawing (θ (P t)).1 = .surface x' →
      d (P t).1 (P t).2 = .surface x →
        if 1 < leg (P t) ∧ leg (P t) < 2 then x = (x'.1, -x'.2) else x = x' := by
    intro t h1 h2 h3
    have h := hbent _ h1
    rw [h2, h3] at h
    rcases h with h | ⟨y, hy, -⟩
    · split_ifs at h ⊢ <;> simpa using h
    · simp at hy
  have hsq : ∀ u : ℤˣ, (((u : ℤ) : ℝ)) * ((u : ℤ) : ℝ) = 1 := fun u => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  obtain ⟨l1, l2, l12, le1, le2⟩ :=
    eventually_leg_side (L := fun t => leg (P t)) (hlegc.comp hP).continuousAt
  have hne : ∀ u : ℤˣ, u ≠ -u := by decide
  -- a second point further up on the same legs
  have pick : ∀ {p : ℝ → Prop}, (∀ᶠ t in 𝓝 0, p t) → ∃ t, p t ∧ 0 < t * Y := fun {p} hp => by
    have : ∀ᶠ s in 𝓝[>] (0 : ℝ), p (s * Y) ∧ 0 < s := by
      have ht : Tendsto (fun s : ℝ => s * Y) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun s : ℝ => s * Y := by fun_prop
        exact tendsto_nhdsWithin_of_tendsto_nhds (this.tendsto' 0 0 (zero_mul Y))
      exact (ht.eventually hp).and eventually_mem_nhdsWithin
    obtain ⟨s, hs, hs0⟩ := this.exists
    exact ⟨s * Y, hs, by rw [mul_assoc]; exact mul_pos hs0 (mul_self_pos.2 hY)⟩
  obtain ⟨h0sq, h0f, -, -, h0d⟩ := hmem.self_of_nhds
  have m0 := mark 0 h0sq h0f h0d
  have finish : ∀ t, P t ∈ unitSquare → (θ (P t)).1 = (θ (P 0)).1 →
      (θ (P t)).2 = (θ (P 0)).2 + t * Y' → 0 < t * Y →
      ((leg (P 0) ≤ 1 ∧ leg (P t) ≤ 1 ∨ 2 ≤ leg (P 0) ∧ 2 ≤ leg (P t)) → 0 < Y * Y') ∧
        (leg (P 0) ∈ Icc 1 2 → leg (P t) ∈ Icc 1 2 → Y * Y' < 0) := by
    intro t hsq ht1 ht2 htY
    have h := hlegs i hi (P 0) h0sq (P t) hsq hspot.symm (ht1.trans hspot.symm)
      (by rw [hPy t]; linarith)
    refine ⟨fun hl => ?_, fun h0 h1 => ?_⟩
    · have hh := h.1 hl
      rw [ht2] at hh
      have e : (t * Y) * (t * Y') = t ^ 2 * (Y * Y') := by ring
      exact pos_of_mul_pos_right (e ▸ mul_pos htY (by linarith)) (sq_nonneg t)
    · have hh := h.2 h0 h1
      rw [ht2] at hh
      have e : (t * Y) * (-(t * Y')) = t ^ 2 * (-(Y * Y')) := by ring
      linarith [pos_of_mul_pos_right (e ▸ mul_pos htY (by linarith)) (sq_nonneg t)]
  have same : x = x' → 0 < Y * Y' → 0 < ((x.2 : ℤ) : ℝ) * Y * (((x'.2 : ℤ) : ℝ) * Y') := by
    rintro rfl h
    linear_combination h - Y * Y' * hsq x.2
  have opposite : x = (x'.1, -x'.2) → Y * Y' < 0 →
      0 < ((x.2 : ℤ) : ℝ) * Y * (((x'.2 : ℤ) : ℝ) * Y') := by
    rintro rfl h
    push_cast
    linear_combination h + Y * Y' * hsq x'.2
  rcases lt_trichotomy (leg (P 0)) 1 with hl | hl | hl
  · obtain ⟨t, ⟨⟨hsq, -, ht1, ht2, -⟩, ht⟩, htY⟩ := pick (hmem.and (l1 hl))
    rw [if_neg fun h => lt_asymm hl h.1] at m0
    exact same m0 ((finish t hsq ht1 ht2 htY).1 (.inl ⟨hl.le, ht.le⟩))
  · obtain ⟨t, ⟨⟨hsq, htf, ht1, ht2, htd⟩, ht⟩, htY⟩ := pick (hmem.and (le1 hl))
    rw [if_neg fun h => h.1.ne' hl] at m0
    have mt := mark t hsq htf htd
    by_cases h1 : 1 < leg (P t)
    · rw [if_pos ⟨h1, ht⟩, m0] at mt
      exact absurd (congrArg Prod.snd mt) (hne _)
    · exact same m0 ((finish t hsq ht1 ht2 htY).1 (.inl ⟨hl.le, not_lt.1 h1⟩))
  rcases lt_trichotomy (leg (P 0)) 2 with hl' | hl' | hl'
  · obtain ⟨t, ⟨⟨hsq, -, ht1, ht2, -⟩, ht⟩, htY⟩ := pick (hmem.and (l12 ⟨hl, hl'⟩))
    rw [if_pos ⟨hl, hl'⟩] at m0
    exact opposite m0 ((finish t hsq ht1 ht2 htY).2 ⟨hl.le, hl'.le⟩ ⟨ht.1.le, ht.2.le⟩)
  · obtain ⟨t, ⟨⟨hsq, htf, ht1, ht2, htd⟩, ht⟩, htY⟩ := pick (hmem.and (le2 hl'))
    rw [if_neg fun h => h.2.ne hl'] at m0
    have mt := mark t hsq htf htd
    by_cases h1 : leg (P t) < 2
    · rw [if_pos ⟨ht, h1⟩, m0] at mt
      exact absurd (congrArg Prod.snd mt) (hne _)
    · exact same m0 ((finish t hsq ht1 ht2 htY).1 (.inr ⟨hl'.ge, not_lt.1 h1⟩))
  · obtain ⟨t, ⟨⟨hsq, -, ht1, ht2, -⟩, ht⟩, htY⟩ := pick (hmem.and (l2 hl'))
    rw [if_neg fun h => lt_asymm hl' h.2] at m0
    exact same m0 ((finish t hsq ht1 ht2 htY).1 (.inr ⟨hl'.le, ht.le⟩))

/-- The prism over a straightening of a diagram with bends keeps the marks and orientations of
its product picture on a set, when it keeps the orientation of space and the marks are locally
constant on surfaces off the creases. -/
theorem keepsMarks_prismMap_of_bentOn {X : Set (Fin 3 → ℝ)} (hθ : IsPiecewiseAffine θ)
    (hθ' : IsPiecewiseAffine θ.symm)
    (hdet : ∀ q : Fin 4 → Fin 3 → ℝ,
      (∀ w ∈ stdSimplex ℝ (Fin 4), prismMap θ (∑ a, w a • q a) = ∑ a, w a • prismMap θ (q a)) →
      (Matrix.of fun a : Fin 3 => q a.succ - q 0).det ≠ 0 →
      0 < (Matrix.of fun a : Fin 3 => q a.succ - q 0).det *
        (Matrix.of fun a : Fin 3 => prismMap θ (q a.succ) - prismMap θ (q 0)).det)
    (hstr : ∀ v ∈ X, (f.drawing (θ (v 0, v 1)).1).stratum = (d (v 0) (v 1)).stratum)
    (hsq : ∀ v ∈ X, v 1 ∈ Icc (0 : ℝ) 1 → (θ (v 0, v 1)).1 ∈ levels f →
      (v 0, v 1) ∈ unitSquare)
    (hout : ∀ v ∈ X, v 1 ∉ Icc (0 : ℝ) 1 →
      θ (v 0, v 1) = (v 0, v 1) ∧ d (v 0) (v 1) = f.drawing (v 0))
    (hlegc : Continuous leg)
    (hbent : ∀ p ∈ unitSquare, IsBentMark (d p.1 p.2) (f.drawing (θ p).1) (leg p))
    (hlegs : IsLegwiseIncreasing f.letters.length θ leg)
    (hsteady : ∀ q : Fin 3 → ℝ, ∀ x, d (q 0) (q 1) = .surface x → ∀ᶠ r in 𝓝 q,
      (d (r 0) (r 1)).stratum = (d (q 0) (q 1)).stratum → d (r 0) (r 1) = d (q 0) (q 1)) :
    KeepsMarks (prismMap θ) X (fun q => d (q 0) (q 1)) fun q => f.drawing (q 0) where
  isPiecewiseAffine := isPiecewiseAffine_prismMap hθ
  isPiecewiseAffine_symm := by
    rw [← prismMap_symm]
    exact isPiecewiseAffine_prismMap hθ'
  stratum_eq v hv := hstr v hv
  pos := by
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    set m := ∑ a, ((k : ℝ) + 1)⁻¹ • q a with hm
    obtain ⟨hmX, hσ, hTm⟩ := hq _ he
    simp only [markVolume, List.append_nil] at h0 ⊢
    rw [← hm] at h0 hσ hTm ⊢
    rw [← hTm]
    show 0 < _ * (f.drawing (θ (m 0, m 1)).1).orientValue _
    rcases drawing_cases f (θ (m 0, m 1)).1 with ⟨-, u, hu⟩ | ⟨hlev, x', hx'⟩
    · -- the bulk
      have hs := hstr m hmX
      rw [← hu] at hs ⊢
      cases hd : d (m 0) (m 1) with
      | bulk u' =>
        rw [hd] at h0
        rcases k with _ | _ | _ | _ | k <;>
          first | (simp [Mark.orientValue, List.ofFn_succ] at h0; done) | skip
        have hval : ∀ (v : D.Label 3) (F : Fin 3 → Fin 3 → ℝ),
            Mark.orientValue (.bulk v) (List.ofFn F) = (Matrix.of F).det := fun v F => by
          simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue]
          congr 2
          funext i
          fin_cases i <;> rfl
        rw [hval] at h0 ⊢
        rw [hval]
        exact hdet q (fun w hw => (hq w hw).2.2) h0
      | _ => rw [hd] at hs; simp [Mark.stratum] at hs
    -- a surface
    have hs := hstr m hmX
    rw [← hx'] at hs ⊢
    cases hd : d (m 0) (m 1) with
    | surface x =>
      rw [hd] at h0
      rcases k with _ | _ | _ | k <;>
        first | (simp [Mark.orientValue, List.ofFn_succ] at h0; done) | skip
      have hsum : ∀ F : Fin (0 + 1 + 1 + 1) → ℝ, ∑ a, F a = F 0 + F 1 + F 2 := Fin.sum_univ_three
      let β : Fin 3 → ℝ := ![(q 2 2 - q 0 2) - (q 1 2 - q 0 2), -(q 2 2 - q 0 2), q 1 2 - q 0 2]
      have hβ : ∑ b, β b = 0 := by simp [hsum, β]
      have hβz : ∑ b, β b * q b 2 = 0 := by simp [hsum, β]; ring
      set Y := ∑ b, β b * q b 1 with hYdef
      set Y' := ∑ b, β b * prismMap θ (q b) 1 with hY'def
      have hz : ∀ v, prismMap θ v 2 = v 2 := fun v => by simp [prismMap]
      have hvY : (q 1 - q 0) 2 * (q 2 - q 0) 1 - (q 1 - q 0) 1 * (q 2 - q 0) 2 = Y := by
        simp [Y, hsum, β]; ring
      have hvY' : (prismMap θ (q 1) - prismMap θ (q 0)) 2 * (prismMap θ (q 2) - prismMap θ (q 0)) 1
          - (prismMap θ (q 1) - prismMap θ (q 0)) 1 * (prismMap θ (q 2) - prismMap θ (q 0)) 2 =
            Y' := by
        simp [Y', hsum, β, hz]; ring
      simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue,
        show (Fin.succ 0 : Fin 3) = 1 from rfl,
        show (Fin.succ 0 : Fin 2).succ = (2 : Fin 3) from rfl, hvY, hvY'] at h0 ⊢
      have hY : Y ≠ 0 := right_ne_zero_of_mul h0
      -- points of the hull beside the barycentre, at its height
      let e : Fin (0 + 1 + 1 + 1) → ℝ := fun _ => (((0 + 1 + 1 : ℕ) : ℝ) + 1)⁻¹
      let w : ℝ → Fin (0 + 1 + 1 + 1) → ℝ := fun t b => e b + t * β b
      have hw : ∀ᶠ t in 𝓝 0, w t ∈ stdSimplex ℝ (Fin (0 + 1 + 1 + 1)) := by
        have hpos : ∀ b, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < w t b := fun b =>
          ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simp [w, e]; positivity)
        filter_upwards [eventually_all.2 hpos] with t ht
        refine ⟨fun b => (ht b).le, ?_⟩
        simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hβ, mul_zero, add_zero]
        exact he.2
      let M : ℝ → Fin 3 → ℝ := fun t => ∑ b, w t b • q b
      have hM : ∀ t i, M t i = m i + t * ∑ b, β b * q b i := fun t i => by
        simp [M, w, e, m, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hMc : Continuous M := by fun_prop
      have hM0 : M 0 = m := funext fun i => by simp [hM]
      have hTM : ∀ᶠ t in 𝓝 0, prismMap θ (M t) 1 = prismMap θ m 1 + t * Y' := by
        filter_upwards [hw] with t ht
        rw [(hq _ ht).2.2, hTm]
        simp [w, e, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, Y']
      have hstr2 : ∀ v, v ∈ stdSimplex ℝ (Fin (0 + 1 + 1 + 1)) →
          (θ ((∑ b, v b • q b) 0, (∑ b, v b • q b) 1)).1 ∈ levels f := fun v hv => by
        refine mem_levels_of_stratum_eq f ?_ hlev
        rw [hstr _ (hq v hv).1, hstr _ hmX]
        exact (hq v hv).2.1.trans hσ.symm
      have hconst : ∀ v ∈ stdSimplex ℝ (Fin (0 + 1 + 1 + 1)),
          (θ ((∑ b, v b • q b) 0, (∑ b, v b • q b) 1)).1 = (θ (m 0, m 1)).1 := by
        intro v hv
        let F : (Fin (0 + 1 + 1 + 1) → ℝ) → ℝ := fun v =>
          (θ ((∑ b, v b • q b) 0, (∑ b, v b • q b) 1)).1
        have hconn : IsPreconnected (F '' stdSimplex ℝ (Fin (0 + 1 + 1 + 1))) :=
          (convex_stdSimplex ℝ _).isPreconnected.image _ (Continuous.continuousOn (by fun_prop))
        have hsub : F '' stdSimplex ℝ (Fin (0 + 1 + 1 + 1)) ⊆ levels f := by
          rintro _ ⟨y, hy, rfl⟩
          exact hstr2 y hy
        by_contra hne
        rcases lt_or_gt_of_ne (show F v ≠ F _ from hne) with h | h
        · exact (Icc_infinite h) ((levels f).finite_toSet.subset
            ((hconn.Icc_subset ⟨v, hv, rfl⟩ ⟨_, he, rfl⟩).trans hsub))
        · exact (Icc_infinite h) ((levels f).finite_toSet.subset
            ((hconn.Icc_subset ⟨_, he, rfl⟩ ⟨v, hv, rfl⟩).trans hsub))
      have hst := hsteady m x hd
      have hdm : ∀ᶠ t in 𝓝 0, (d (M t 0) (M t 1)).stratum = (d (m 0) (m 1)).stratum →
          d (M t 0) (M t 1) = d (m 0) (m 1) :=
        (hMc.tendsto' 0 m hM0).eventually hst
      by_cases hin : m 1 ∈ Ioo (0 : ℝ) 1
      swap
      · -- beyond the sides nothing moves
        let good : ℝ → Prop := fun t => w t ∈ stdSimplex ℝ (Fin (0 + 1 + 1 + 1)) ∧
          prismMap θ (M t) 1 = prismMap θ m 1 + t * Y' ∧ d (M t 0) (M t 1) = d (m 0) (m 1)
        have hgood : ∀ᶠ t in 𝓝 0, good t := by
          filter_upwards [hw, hTM, hdm] with t ht ht1 ht3
          exact ⟨ht, ht1, ht3 (((hq _ ht).2.1).trans hσ.symm)⟩
        obtain ⟨t, ht0, hgt, hy, hgt2, hy2⟩ : ∃ t, t ≠ 0 ∧ good t ∧ M t 1 ∉ Icc (0 : ℝ) 1 ∧
            good (2 * t) ∧ M (2 * t) 1 ∉ Icc (0 : ℝ) 1 := by
          obtain ⟨s, hs0, hlr⟩ : ∃ s : ℝ, s ≠ 0 ∧ ∀ r > 0, M (r * s) 1 ∉ Icc (0 : ℝ) 1 := by
            rcases not_and_or.1 hin with h | h
            · refine ⟨-Y, neg_ne_zero.2 hY, fun r hr hc => ?_⟩
              have := hc.1
              rw [hM] at this
              nlinarith [mul_pos hr (mul_self_pos.2 hY), not_lt.1 h]
            · refine ⟨Y, hY, fun r hr hc => ?_⟩
              have := hc.2
              rw [hM] at this
              nlinarith [mul_pos hr (mul_self_pos.2 hY), not_lt.1 h]
          have key : ∀ c : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), good (c * (r * s)) := fun c =>
            (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul (continuous_id.mul
              continuous_const) : Continuous fun r : ℝ => c * (r * s)).tendsto' 0 0
                (by simp))).eventually hgood
          obtain ⟨r, ⟨h1, h2⟩, hr⟩ := (((key 1).and (key 2)).and eventually_mem_nhdsWithin).exists
          refine ⟨r * s, mul_ne_zero (ne_of_gt hr) hs0, one_mul (r * s) ▸ h1, hlr r hr, h2, ?_⟩
          rw [← mul_assoc]
          exact hlr (2 * r) (mul_pos two_pos hr)
        obtain ⟨hw1, ht1, hd1⟩ := hgt
        obtain ⟨hw2, ht2, -⟩ := hgt2
        obtain ⟨hf1, hd1'⟩ := hout _ (hq _ hw1).1 hy
        obtain ⟨hf2, -⟩ := hout _ (hq _ hw2).1 hy2
        have e1 : prismMap θ (M t) 1 = M t 1 := congrArg Prod.snd hf1
        have e2 : prismMap θ (M (2 * t)) 1 = M (2 * t) 1 := congrArg Prod.snd hf2
        have hsame : x = x' := by
          have h := hd1.trans hd
          rw [show d (M t 0) (M t 1) = _ from hd1'] at h
          have hc := hconst _ hw1
          rw [show ((∑ b, w t b • q b) 0, (∑ b, w t b • q b) 1) = (M t 0, M t 1) from rfl,
            hf1] at hc
          rw [show (∑ b, w t b • q b) 0 = (θ (m 0, m 1)).1 from hc, ← hx'] at h
          exact (Mark.surface.inj h).symm
        have hYY : Y' = Y := by
          rw [e1, hM] at ht1
          rw [e2, hM] at ht2
          exact mul_left_cancel₀ ht0 (by linarith)
        rw [hsame] at h0 ⊢
        rw [hYY]
        exact mul_self_pos.2 h0
      refine units_mul_pos_of_bent f hlegc hbent hlegs (P := fun t => (M t 0, M t 1)) (Y := Y)
        (by fun_prop) (fun t => by simp [hM, Y]) hY ?_ (by rw [hM0]; exact hlev)
      have hev : ∀ᶠ t in 𝓝 0, M t 1 ∈ Ioo (0 : ℝ) 1 :=
        (((continuous_apply 1).comp hMc).tendsto' 0 (m 1) (congrFun hM0 1)).eventually
          (isOpen_Ioo.mem_nhds hin)
      filter_upwards [hw, hTM, hev, hdm] with t ht ht1 ht2 ht3
      have hstr3 := hconst _ ht
      have hd3 := ht3 (((hq _ ht).2.1).trans hσ.symm)
      refine ⟨hsq _ (hq _ ht).1 (Ioo_subset_Icc_self ht2) (hstr2 _ ht), ?_, ?_, ?_, hd3.trans hd⟩
      · rw [show (θ (M t 0, M t 1)).1 = (θ (m 0, m 1)).1 from hstr3, hx']
      · rw [hM0]; exact hstr3
      · rw [hM0]; exact ht1
    | crease x => rw [hd] at h0; simp [Mark.orientValue] at h0
    | _ => rw [hd] at hs; simp [Mark.stratum] at hs

/-- The prism over a straightening fixed outside the square keeps the marks and orientations of
its product picture, when these are locally constant on surfaces off the creases. -/
theorem keepsMarks_prismMap_of_bent (hθ : IsPiecewiseAffine θ) (hθ' : IsPiecewiseAffine θ.symm)
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ p = p)
    (hout : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → d p.1 p.2 = f.drawing p.1)
    (hlegc : Continuous leg)
    (hbent : ∀ p ∈ unitSquare, IsBentMark (d p.1 p.2) (f.drawing (θ p).1) (leg p))
    (hlegs : IsLegwiseIncreasing f.letters.length θ leg)
    (hsteady : ∀ q : Fin 3 → ℝ, ∀ x, d (q 0) (q 1) = .surface x → ∀ᶠ r in 𝓝 q,
      (d (r 0) (r 1)).stratum = (d (q 0) (q 1)).stratum → d (r 0) (r 1) = d (q 0) (q 1)) :
    KeepsMarks (prismMap θ) univ (fun q => d (q 0) (q 1)) fun q => f.drawing (q 0) := by
  refine keepsMarks_prismMap_of_bentOn f hθ hθ'
    (fun q hq h => det_pos_of_eqOn_open (isPiecewiseAffine_prismMap hθ) (prismMap θ).injective
      (isOpen_lt continuous_const (continuous_apply 0))
      ⟨fun _ => 2, show (1 : ℝ) < 2 from one_lt_two⟩
      (fun v (hv : (1 : ℝ) < v 0) => by
        show ![(θ (v 0, v 1)).1, (θ (v 0, v 1)).2, v 2] = v
        rw [hfix (v 0, v 1) (.inl fun h => lt_asymm hv h.2)]
        funext i
        fin_cases i <;> rfl) q hq h)
    (fun v _ => ?_) (fun v _ hv1 hlev => ⟨?_, hv1⟩)
    (fun v _ hv => ⟨hfix (v 0, v 1) (.inr fun h => hv (Ioo_subset_Icc_self h)),
      hout (v 0, v 1) (.inr fun h => hv (Ioo_subset_Icc_self h))⟩) hlegc hbent hlegs hsteady
  · by_cases hv : v 0 ∈ Ioo (0 : ℝ) 1 ∧ v 1 ∈ Ioo (0 : ℝ) 1
    · exact (hbent (v 0, v 1)
        ⟨Ioo_subset_Icc_self hv.1, Ioo_subset_Icc_self hv.2⟩).stratum_eq.symm
    · rw [hfix (v 0, v 1) (not_and_or.1 hv), hout (v 0, v 1) (not_and_or.1 hv)]
  · by_contra hn
    rw [hfix (v 0, v 1) (.inl fun h => hn (Ioo_subset_Icc_self h))] at hlev
    exact hn (Ioo_subset_Icc_self (levels_subset f hlev))

end SurfaceWord

end DefectTQFT

end
