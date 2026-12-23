/-
The map of the pairs is a bijection onto a disc times the sums.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# The image of the map of the pairs

The map of the pairs is injective: two pairs deep in the neck by the injectivity of the blend, two
pairs out of it as the coordinate tells pairs apart, and one of each by the size of the values.
Its image is the unit disc times the sums: large values are split pairs, small ones are values of
the coordinate, and those between are reached by a contraction.

## Main results

* `FloerAnalysis.PairBlend.injOn_pairMap`: it is injective.
* `FloerAnalysis.PairBlend.image_pairMap`: its image.
-/

open Filter Topology Set Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Real NNReal

noncomputable section

namespace FloerAnalysis.PairBlend

open FloerAnalysis.Stab FloerAnalysis.PairFunction

/-- The set off the periods is symmetric. -/
theorem neg_mem_offLattice {δ : ℝ} {z : ℂ} (hz : z ∈ offLattice torusPeriods δ) :
    -z ∈ offLattice torusPeriods δ :=
  mem_offLattice.2 fun m hm => by
    have := mem_offLattice.1 hz (-m) (neg_mem hm)
    rwa [show -z - m = -(z - -m) by ring, norm_neg]

/-- The lift of a projection differs from the point by a period. -/
theorem centredLift_centredProj_sub (z : ℂ) :
    centredLift (centredProj z) - z ∈ torusPeriods.lattice :=
  (centredProj_eq_iff _ _).1 (centredProj_centredLift _).symm

/-- The lift of the projection of a point off the periods is as far. -/
theorem le_norm_centredLift_centredProj {δ : ℝ} {z : ℂ} (hz : z ∈ offLattice torusPeriods δ) :
    δ ≤ ‖centredLift (centredProj z)‖ := by
  have := mem_offLattice.1 (sub_mem_offLattice hz (neg_mem (centredLift_centredProj_sub z))) 0
    (zero_mem _)
  simpa using this

variable {B ε M l r : ℝ} {β : ℂ → ℝ} (h : IsPairScale B ε M l r β) {C : Set AngleTorus}
  (hC : ∀ y ∈ C, centredLift y ∈ offLattice torusPeriods 2)
include h

/-- A pair away from the neck lies off the periods by the quotient. -/
theorem offLattice_of_far {y : AngleTorus} {δ : ℝ} (hδ : δ ≤ ε) (hy : δ ≤ ‖centredLift y‖) :
    centredLift y ∈ offLattice torusPeriods δ :=
  norm_centredLift_le_norm_sub (by linarith [h.range.le_quarter, Real.pi_gt_three]) hy

include hC

/-- Near a pole the first value is within `l` of the point of the neck. -/
theorem norm_pairMap_sub_le {p : Fin (1 + 1) → AngleTorus}
    (hp : SymmetricProductSpace.mk p ∈ neckPairs l β C) (h0 : ‖centredLift (p 0)‖ < ε) :
    ‖(pairMap l ε β (SymmetricProductSpace.mk p)).1 - l / centredLift (p 0)‖ ≤ l ∧
      (β (l / centredLift (p 0)) = 0 →
        (pairMap l ε β (SymmetricProductSpace.mk p)).1 = l / centredLift (p 0)) := by
  obtain ⟨-, -, hl⟩ := squeezeSum_mk hC hp
  obtain ⟨-, he, -⟩ := far_of_near h hC hp h0
  have hn : 0 < ‖centredLift (p 0)‖ := h.pos.trans (hl 0)
  have hζ : (l : ℂ) / centredLift (p 0) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.2 h.pos.ne') (norm_pos_iff.1 hn)
  have hsmall : l ≤ ε * ‖(l : ℂ) / centredLift (p 0)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le, ← mul_div_assoc,
      le_div_iff₀ hn, mul_comm ε]
    exact mul_le_mul_of_nonneg_left h0.le h.pos.le
  rw [pairMap_eq_blend h hC hp h0]
  refine ⟨?_, fun hβ => by rw [torusBlend_of_eq_zero l hβ]⟩
  conv_lhs => rw [← centredProj_centredLift (p 1)]
  rw [torusBlend_centredProj]
  exact (h.range.close l β _ _ h.pos hζ hsmall he (h.cutoff.mem_Icc _)
    (h.differentiableAt_cutoff _).1 (h.differentiableAt_cutoff _).2).1

/-- The coordinate of a pair away from the centre by `δ`. -/
theorem norm_pairMap_le_of_far {p : Fin (1 + 1) → AngleTorus}
    (hp : SymmetricProductSpace.mk p ∈ neckPairs l β C) {R : ℝ} (hR : 0 < R) (hRr : r ≥ R)
    (hRε : l / R ≤ ε) (hfar : ∀ i, l / R ≤ ‖centredLift (p i)‖) :
    ‖(pairMap l ε β (SymmetricProductSpace.mk p)).1‖ ≤ R + M * l := by
  have hfar' : ∀ i, l / r ≤ ‖centredLift (p i)‖ := fun i =>
    (div_le_div_of_nonneg_left h.pos.le hR hRr).trans (hfar i)
  obtain ⟨-, hs, -⟩ := squeezeSum_mk hC hp
  rw [squeezeLift_of_le h (hfar' 0), squeezeLift_of_le h (hfar' 1)] at hs
  rw [pairMap_eq_coordinate h hC hp hfar']
  refine (h.range.values l R h.pos hR hRε _ hs).1 _ (offLattice_of_far h hRε (hfar 0)) ?_
  rw [sub_add_cancel_left]
  exact neg_mem_offLattice (offLattice_of_far h hRε (hfar 1))

/-- Away from the neck the map tells pairs apart. -/
theorem eq_of_pairMap_eq_of_far {p q : Fin (1 + 1) → AngleTorus}
    (hp : SymmetricProductSpace.mk p ∈ neckPairs l β C)
    (hq : SymmetricProductSpace.mk q ∈ neckPairs l β C)
    (hpf : ∀ i, l / r ≤ ‖centredLift (p i)‖) (hqf : ∀ i, l / r ≤ ‖centredLift (q i)‖)
    (he : pairMap l ε β (SymmetricProductSpace.mk p) = pairMap l ε β (SymmetricProductSpace.mk q)) :
    (SymmetricProductSpace.mk p : SymmetricProductSpace AngleTorus (1 + 1)) =
      SymmetricProductSpace.mk q := by
  obtain ⟨-, hs, hlp⟩ := squeezeSum_mk hC hp
  obtain ⟨-, -, hlq⟩ := squeezeSum_mk hC hq
  rw [squeezeLift_of_le h (hpf 0), squeezeLift_of_le h (hpf 1)] at hs
  rw [pairMap_eq_coordinate h hC hp hpf, pairMap_eq_coordinate h hC hq hqf] at he
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  have hm := (centredProj_eq_iff _ _).1 h2
  set s := centredLift (p 0) + centredLift (p 1) with hsdef
  set m : torusPeriods.lattice := ⟨_, hm⟩
  have hsq : centredLift (q 0) + centredLift (q 1) = s + m := by simp [m]
  have hne : ∀ y : AngleTorus, l < ‖centredLift y‖ → centredLift y ∉ torusPeriods.lattice :=
    fun y hy => centredLift_notMem (norm_pos_iff.1 (h.pos.trans hy))
  have hp1 : centredLift (p 0) - s ∉ torusPeriods.lattice := by
    rw [hsdef, sub_add_cancel_left]
    exact fun hh => hne _ (hlp 1) (neg_mem_iff.1 hh)
  have hq1 : centredLift (q 0) - s ∉ torusPeriods.lattice := by
    intro hh
    refine hne _ (hlq 1) ?_
    have : centredLift (q 1) = (m : ℂ) - (centredLift (q 0) - s) := by linear_combination hsq
    rw [this]
    exact sub_mem m.2 hh
  have hs0 : s ∉ torusPeriods.lattice := notMem_of_mem_offLattice two_pos hs
  rw [hsq, coordinate_add_coe_left hs0 (hne _ (hlq 0)) hq1] at h1
  have h1' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne') h1
  have hproj : ∀ a b : AngleTorus, centredLift a - centredLift b ∈ torusPeriods.lattice → b = a := by
    intro a b hab
    rw [← centredProj_centredLift a, ← centredProj_centredLift b]
    exact (centredProj_eq_iff _ _).2 hab
  rcases (coordinate_eq_iff hs0 (hne _ (hlp 0)) hp1 (hne _ (hlq 0)) hq1).1 h1' with hh | hh
  · have a0 := hproj _ _ hh
    have a1 : p 1 = q 1 := hproj _ _ (by
      have : centredLift (q 1) - centredLift (p 1) =
          (m : ℂ) - (centredLift (q 0) - centredLift (p 0)) := by linear_combination hsq + hsdef
      rw [this]
      exact sub_mem m.2 hh)
    exact congrArg _ (funext fun i => by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> assumption)
  · have a0 : p 1 = q 0 := hproj _ _ (by
      rwa [show centredLift (q 0) - centredLift (p 1) =
        centredLift (q 0) + centredLift (p 0) - s by rw [hsdef]; ring])
    have a1 : p 0 = q 1 := hproj _ _ (by
      have : centredLift (q 1) - centredLift (p 0) =
          (m : ℂ) - (centredLift (q 0) + centredLift (p 0) - s) := by linear_combination hsq
      rw [this]
      exact sub_mem m.2 hh)
    rw [show p = ![p 0, p 1] from funext fun i => by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> rfl, mk_swap]
    exact congrArg _ (funext fun i => by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp [a0, a1])

/-- **The map of the pairs is injective.** -/
theorem injOn_pairMap : InjOn (pairMap l ε β) (neckPairs l β C) := by
  intro P hP Q hQ he
  have hmix : ∀ p q : Fin (1 + 1) → AngleTorus,
      SymmetricProductSpace.mk p ∈ neckPairs l β C →
      SymmetricProductSpace.mk q ∈ neckPairs l β C →
      ‖centredLift (p 0)‖ < ε → (∀ i, ε ≤ ‖centredLift (q i)‖) →
      pairMap l ε β (SymmetricProductSpace.mk p) = pairMap l ε β (SymmetricProductSpace.mk q) →
      (SymmetricProductSpace.mk p : SymmetricProductSpace AngleTorus (1 + 1)) =
        SymmetricProductSpace.mk q := by
    intro p q hp hq h0 hqf he'
    obtain ⟨h1, -, -⟩ := far_of_near h hC hp h0
    have hq' : ∀ i, l / r ≤ ‖centredLift (q i)‖ := fun i => by
      linarith [hqf i, h.div_le, h.range.pos]
    rcases le_or_gt (l / r) ‖centredLift (p 0)‖ with hd | hd
    · refine eq_of_pairMap_eq_of_far h hC hp hq (fun i => ?_) hq' he'
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · exact hd
      · linarith [h.div_le, h.range.le_quarter]
    exfalso
    obtain ⟨-, -, hlp⟩ := squeezeSum_mk hC hp
    have hn : 0 < ‖centredLift (p 0)‖ := h.pos.trans (hlp 0)
    have hbig : r < ‖(l : ℂ) / centredLift (p 0)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le, lt_div_iff₀ hn]
      rw [lt_div_iff₀ h.r_pos] at hd
      linarith
    have hG := (norm_pairMap_sub_le h hC hp h0).1
    have hRr : l / ε ≤ r := by
      have h4 := h.div_le
      rw [div_le_iff₀ h.r_pos] at h4
      rw [div_le_iff₀ h.range.pos]
      nlinarith [h.range.pos, h.r_pos, h.pos]
    have hup := norm_pairMap_le_of_far h hC hq (R := l / ε) (div_pos h.pos h.range.pos) hRr
      (by rw [div_div_cancel₀ h.pos.ne']) fun i => by rw [div_div_cancel₀ h.pos.ne']; exact hqf i
    rw [← he'] at hup
    have hsplit : l / ε + M * l + l = (ε⁻¹ + M + 1) * l := by
      rw [div_eq_inv_mul]; ring
    linarith [norm_le_norm_add_norm_sub' ((l : ℂ) / centredLift (p 0))
        (pairMap l ε β (SymmetricProductSpace.mk p)).1,
      norm_sub_rev ((l : ℂ) / centredLift (p 0)) (pairMap l ε β (SymmetricProductSpace.mk p)).1,
      h.add_mul_le, h.r_pos]
  obtain ⟨p, rfl, hp⟩ := exists_near_or_far ε P
  obtain ⟨q, rfl, hq⟩ := exists_near_or_far ε Q
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · obtain ⟨-, -, hlp⟩ := squeezeSum_mk hC hP
    obtain ⟨-, -, hlq⟩ := squeezeSum_mk hC hQ
    have hmem : ∀ w : Fin (1 + 1) → AngleTorus, SymmetricProductSpace.mk w ∈ neckPairs l β C →
        ‖centredLift (w 0)‖ < ε → ((l : ℂ) / centredLift (w 0), w 1) ∈
          {z : ℂ × AngleTorus | z.1 ≠ 0 ∧ l ≤ ε * ‖z.1‖ ∧
            centredLift z.2 ∈ offLattice torusPeriods 1} := by
      intro w hw h0
      obtain ⟨-, -, hl⟩ := squeezeSum_mk hC hw
      have hn : 0 < ‖centredLift (w 0)‖ := h.pos.trans (hl 0)
      refine ⟨div_ne_zero (Complex.ofReal_ne_zero.2 h.pos.ne') (norm_pos_iff.1 hn), ?_,
        (far_of_near h hC hw h0).2.1⟩
      show l ≤ ε * ‖(l : ℂ) / centredLift (w 0)‖
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le, ← mul_div_assoc,
        le_div_iff₀ hn, mul_comm ε]
      exact mul_le_mul_of_nonneg_left h0.le h.pos.le
    rw [pairMap_eq_blend h hC hP hp, pairMap_eq_blend h hC hQ hq] at he
    obtain ⟨e1, e2⟩ := Prod.mk.inj (h.range.injOn l β h.pos h.cutoff.mem_Icc
      (fun z _ => h.differentiableAt_cutoff z) (hmem p hP hp) (hmem q hQ hq) he)
    have e0 : centredLift (p 0) = centredLift (q 0) := by
      have := congrArg (fun z => (l : ℂ) / z) e1
      simpa [div_div_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne')] using this
    have e0' : p 0 = q 0 := by
      rw [← centredProj_centredLift (p 0), e0, centredProj_centredLift]
    exact congrArg _ (funext fun i => by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> assumption)
  · exact hmix p q hP hQ hp hq he
  · exact (hmix q p hQ hP hq hp he.symm).symm
  · exact eq_of_pairMap_eq_of_far h hC hP hQ (fun i => by linarith [hp i, h.div_le, h.range.pos])
      (fun i => by linarith [hq i, h.div_le, h.range.pos]) he

omit hC in
/-- The middle values are reached by a contraction. -/
theorem exists_blend_eq {G σ : ℂ} (hG : r / 2 ≤ ‖G‖) (hG' : ‖G‖ ≤ 2 * r)
    (hσ : σ ∈ offLattice torusPeriods 2) :
    ∃ ζ e : ℂ, ‖ζ‖ < 1 ∧ ζ ≠ 0 ∧ l ≤ ε * ‖ζ‖ ∧ l < ‖(l : ℂ) / ζ‖ ∧
      e ∈ offLattice torusPeriods 1 ∧ blend torusPeriods l β (ζ, e) = (G, σ) := by
  set R : ℝ := ‖G‖ with hRdef
  have hR : 0 < R := lt_of_lt_of_le (by linarith [h.r_pos]) hG
  have hR1 : R ≤ 1 / 4 := hG'.trans (by linarith [h.le_eighth])
  set b : ℂ × ℂ := (G / R, σ) with hb
  set F : ℂ × ℂ → ℂ × ℂ := fun u =>
    ((blend torusPeriods l β ((R : ℂ) * u.1, u.2)).1 / R,
      (blend torusPeriods l β ((R : ℂ) * u.1, u.2)).2) with hF
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hb1 : ‖b.1‖ = 1 := by
    simp [hb, Complex.norm_real, hRdef, (hRdef ▸ hR).ne']
  have hin : ∀ u ∈ closedBall b (1 / 4), 3 / 4 ≤ ‖u.1‖ ∧ ‖u.1‖ ≤ 5 / 4 ∧
      l ≤ ε * ‖(R : ℂ) * u.1‖ ∧ u.2 ∈ offLattice torusPeriods 1 := by
    intro u hu
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm] at hu
    have h34 : 3 / 4 ≤ ‖u.1‖ := by
      linarith [norm_le_norm_add_norm_sub' b.1 u.1, norm_sub_rev b.1 u.1, hu.1]
    refine ⟨h34, by linarith [norm_le_norm_add_norm_sub' u.1 b.1, hu.1], ?_,
      offLattice_mono (by norm_num) (mem_offLattice_of_norm_sub_le hσ hu.2)⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have h4 := h.div_le
    rw [div_le_iff₀ h.r_pos] at h4
    calc l ≤ ε / 4 * r := h4
      _ ≤ ε * ((r / 2) * (3 / 4)) := by nlinarith [h.range.pos, h.r_pos]
      _ ≤ ε * (R * ‖u.1‖) := by gcongr; exact h.range.pos.le
  have hderiv : ∀ u ∈ closedBall b (1 / 4), ∃ A : ℂ × ℂ →L[ℝ] ℂ × ℂ,
      HasFDerivWithinAt F A (closedBall b (1 / 4)) u ∧
        ‖A - ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ 1 / 4 := by
    intro u hu
    obtain ⟨hu1, hu2, hul, hue⟩ := hin u hu
    have hζ : (R : ℂ) * u.1 ≠ 0 := mul_ne_zero hRc (norm_pos_iff.1 (by linarith))
    obtain ⟨-, -, D, -, hD, hDle⟩ := h.range.close l β _ _ h.pos hζ hul hue (h.cutoff.mem_Icc _)
      (h.differentiableAt_cutoff _).1 (h.differentiableAt_cutoff _).2
    set S : ℂ × ℂ →L[ℝ] ℂ × ℂ := ((R : ℂ) • ContinuousLinearMap.id ℝ ℂ).prodMap
      (ContinuousLinearMap.id ℝ ℂ) with hS
    set S' : ℂ × ℂ →L[ℝ] ℂ × ℂ := ((R : ℂ)⁻¹ • ContinuousLinearMap.id ℝ ℂ).prodMap
      (ContinuousLinearMap.id ℝ ℂ) with hS'
    refine ⟨S'.comp ((ContinuousLinearMap.id ℝ (ℂ × ℂ) + D).comp S), ?_, ?_⟩
    · have hS1 : HasFDerivAt (fun w : ℂ × ℂ => ((R : ℂ) * w.1, w.2)) S u := by
        exact S.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun w => by
          refine Prod.ext ?_ ?_ <;> simp [hS])
      have := S'.hasFDerivAt.comp u (hD.comp u hS1)
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).hasFDerivWithinAt
      refine Prod.ext ?_ ?_ <;> simp [hF, hS', div_eq_inv_mul]
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      have hv : (S'.comp ((ContinuousLinearMap.id ℝ (ℂ × ℂ) + D).comp S) -
          ContinuousLinearMap.id ℝ (ℂ × ℂ)) v = S' (D (S v)) := by
        refine Prod.ext ?_ ?_ <;> simp [hS, hS', inv_mul_cancel_left₀ hRc]
      rw [hv]
      have hd := hDle (S v)
      obtain ⟨hd1, hd2⟩ := max_le_iff.1 hd
      have hζn : ‖(R : ℂ) * u.1‖ = R * ‖u.1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      have hsv : scaledNorm ‖(R : ℂ) * u.1‖ (S v) ≤ 4 / 3 * ‖v‖ := by
        refine max_le ?_ ?_
        · have he : (S v).1 = (R : ℂ) * v.1 := by simp [hS]
          rw [he, hζn, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
            mul_div_mul_left _ _ hR.ne', div_le_iff₀ (by linarith)]
          calc ‖v.1‖ ≤ ‖v‖ * 1 := by rw [mul_one]; exact norm_fst_le v
            _ ≤ ‖v‖ * (4 / 3 * ‖u.1‖) := by gcongr; linarith
            _ = 4 / 3 * ‖v‖ * ‖u.1‖ := by ring
        · have he : (S v).2 = v.2 := by simp [hS]
          rw [he]
          linarith [norm_snd_le v, norm_nonneg v]
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · have he : (S' (D (S v))).1 = (R : ℂ)⁻¹ * (D (S v)).1 := by simp [hS']
        rw [he, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
        rw [div_le_iff₀ (norm_pos_iff.2 hζ)] at hd1
        set N := scaledNorm ‖(R : ℂ) * u.1‖ (S v) with hN
        have hsn : 0 ≤ N := le_max_of_le_right (norm_nonneg _)
        rw [hζn] at hd1
        calc R⁻¹ * ‖(D (S v)).1‖ ≤ R⁻¹ * (1 / 8 * N * (R * ‖u.1‖)) := by gcongr
          _ = 1 / 8 * N * ‖u.1‖ := by field_simp
          _ ≤ 1 / 8 * (4 / 3 * ‖v‖) * (5 / 4) := by gcongr
          _ ≤ 1 / 4 * ‖v‖ := by linarith [norm_nonneg v]
      · have he : (S' (D (S v))).2 = (D (S v)).2 := by simp [hS']
        rw [he]
        linarith [norm_nonneg v]
  choose! A hA hA' using hderiv
  have happrox : ApproximatesLinearOn F (ContinuousLinearMap.id ℝ (ℂ × ℂ)) (closedBall b (1 / 4))
      (1 / 4 : ℝ≥0) := by
    intro x hx y hy
    simpa using (convex_closedBall b (1 / 4)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := ContinuousLinearMap.id ℝ (ℂ × ℂ)) hA hA' hy hx
  let finv : (ContinuousLinearMap.id ℝ (ℂ × ℂ)).NonlinearRightInverse :=
    { toFun := id, nnnorm := 1, bound' := fun y => by simp, right_inv' := fun y => rfl }
  have hsurj := happrox.surjOn_closedBall_of_nonlinearRightInverse finv (b := b)
    (ε := 1 / 4) (by norm_num) subset_rfl
  have hbin : b ∈ closedBall b (1 / 4) := mem_closedBall_self (by norm_num)
  obtain ⟨-, -, hbl, hbe⟩ := hin b hbin
  have hbG : (R : ℂ) * b.1 = G := by simp [hb, mul_div_cancel₀ _ hRc]
  rw [hbG] at hbl
  have hGne : G ≠ 0 := norm_pos_iff.1 hR
  obtain ⟨hc1, hc2, -⟩ := h.range.close l β G σ h.pos hGne hbl hbe (h.cutoff.mem_Icc _)
    (h.differentiableAt_cutoff _).1 (h.differentiableAt_cutoff _).2
  have hlR : l / R ≤ 1 / 8 := by
    rw [div_le_iff₀ hR]
    have h4 := h.div_le
    rw [div_le_iff₀ h.r_pos] at h4
    nlinarith [h.range.le_quarter, h.r_pos, h.range.pos]
  have hmem : b ∈ closedBall (F b) ((((finv.nnnorm : ℝ))⁻¹ - ((1 / 4 : ℝ≥0) : ℝ)) * (1 / 4)) := by
    rw [mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    have e1 : (F b).1 = (blend torusPeriods l β (G, σ)).1 / R := by simp only [hF, hbG]; rfl
    have e2 : (F b).2 = (blend torusPeriods l β (G, σ)).2 := by simp only [hF, hbG]; rfl
    rw [e1, e2]
    norm_num [finv]
    constructor
    · rw [show b.1 - (blend torusPeriods l β (G, σ)).1 / (R : ℂ) =
        -(((blend torusPeriods l β (G, σ)).1 - G) / R) by simp [hb]; ring, norm_neg, norm_div,
        Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]
      rw [div_le_iff₀ hR] at hlR
      linarith
    · rw [show b.2 = σ from rfl, norm_sub_rev]
      linarith
  obtain ⟨u, hu, hFu⟩ := hsurj hmem
  obtain ⟨hu1, hu2, hul, hue⟩ := hin u hu
  have hζ : (R : ℂ) * u.1 ≠ 0 := mul_ne_zero hRc (norm_pos_iff.1 (by linarith))
  have hn1 : ‖(R : ℂ) * u.1‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith
  refine ⟨(R : ℂ) * u.1, u.2, hn1, hζ, hul, ?_, hue, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le,
      lt_div_iff₀ (norm_pos_iff.2 hζ)]
    exact mul_lt_of_lt_one_right h.pos hn1
  · obtain ⟨f1, f2⟩ := Prod.mk.inj (hFu : F u = (G / R, σ))
    refine Prod.ext ?_ f2
    rwa [div_left_inj' hRc] at f1

/-- **The image of the map of the pairs.** -/
theorem image_pairMap : pairMap l ε β '' neckPairs l β C = ball (0 : ℂ) 1 ×ˢ C := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨P, hP, rfl⟩
    refine ⟨?_, ?_⟩
    swap
    · rw [pairMap_snd h hC hP]
      exact hP.2
    obtain ⟨p, rfl, hp | hp⟩ := exists_near_or_far ε P
    · obtain ⟨hle, h0⟩ := norm_pairMap_sub_le h hC hP hp
      obtain ⟨-, -, hl⟩ := squeezeSum_mk hC hP
      rw [mem_ball_zero_iff]
      rcases le_or_gt (2 * r) ‖(l : ℂ) / centredLift (p 0)‖ with hbig | hbig
      · rw [h0 (h.cutoff.eq_zero _ hbig), norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le,
          div_lt_one (h.pos.trans (hl 0))]
        exact hl 0
      · linarith [norm_le_norm_add_norm_sub' (pairMap l ε β (SymmetricProductSpace.mk p)).1
          ((l : ℂ) / centredLift (p 0)), h.le_eighth, h.lt_small]
    · have hfar : ∀ i, l / r ≤ ‖centredLift (p i)‖ := fun i => by
        linarith [hp i, h.div_le, h.range.pos]
      rw [mem_ball_zero_iff]
      have := norm_pairMap_le_of_far h hC hP h.r_pos le_rfl
        (by linarith [h.div_le, h.range.pos]) hfar
      nlinarith [h.add_mul_le, h.le_eighth, h.pos, inv_pos.2 h.range.pos, h.range.bound_nonneg]
  rintro ⟨G, y⟩ ⟨hG, hy⟩
  rw [mem_ball_zero_iff] at hG
  have hσ := hC y hy
  have hpi : ε < π := by linarith [h.range.le_quarter, Real.pi_gt_three]
  have hl1 : l < 1 := by linarith [h.lt_small, h.le_eighth]
  rcases lt_or_ge ‖G‖ (r - M * l) with hsmall | hsmall
  · -- small values are values of the coordinate
    have hlr : l / r ≤ ε := by linarith [h.div_le, h.range.pos]
    obtain ⟨η, hη, hη', hval⟩ := (h.range.values l r h.pos h.r_pos hlr _ hσ).2 G hsmall
    set p : Fin (1 + 1) → AngleTorus := ![centredProj η, centredProj (centredLift y - η)]
    have h1' : centredLift y - η ∈ offLattice torusPeriods (l / r) := by
      simpa using neg_mem_offLattice hη'
    have hfar : ∀ i, l / r ≤ ‖centredLift (p i)‖ := fun i => by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      exacts [le_norm_centredLift_centredProj hη, le_norm_centredLift_centredProj h1']
    have hl : l < l / r := by
      rw [lt_div_iff₀ h.r_pos]
      exact mul_lt_of_lt_one_right h.pos (by linarith [h.le_eighth])
    set m₀ := centredLift_centredProj_sub η
    set m₁ := centredLift_centredProj_sub (centredLift y - η)
    have hsum : centredLift (p 0) + centredLift (p 1) - centredLift y ∈ torusPeriods.lattice := by
      have := add_mem m₀ m₁
      convert this using 1
      show centredLift (centredProj η) + centredLift (centredProj (centredLift y - η)) - _ = _
      ring
    have hproj : centredProj (centredLift (p 0) + centredLift (p 1)) = y := by
      conv_rhs => rw [← centredProj_centredLift y]
      exact (centredProj_eq_iff _ _).2 (by simpa [sub_eq_add_neg, add_comm] using neg_mem hsum)
    have hmem : SymmetricProductSpace.mk p ∈ neckPairs l β C := by
      refine ⟨fun z hz => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := mem_points_mk.1 hz
        exact hl.trans_le (hfar i)
      · rw [squeezeSum, torusSum_mk_centredProj (π' := fun y => centredProj (squeezeLift l β y))
          (η := fun k => squeezeLift l β (p k)) fun k => rfl, Fin.sum_univ_two,
          squeezeLift_of_le h (hfar 0), squeezeLift_of_le h (hfar 1), hproj]
        exact hy
    refine ⟨_, hmem, ?_⟩
    rw [pairMap_eq_coordinate h hC hmem hfar, hproj]
    refine Prod.ext ?_ rfl
    show (l : ℂ) * coordinate torusPeriods (centredLift (p 0) + centredLift (p 1))
      (centredLift (p 0)) = G
    have hs0 : centredLift y ∉ torusPeriods.lattice := notMem_of_mem_offLattice two_pos hσ
    set a := centredLift (p 0)
    have ha : a - η ∈ torusPeriods.lattice := m₀
    have hpos : 0 < l / r := div_pos h.pos h.r_pos
    have ha0 : a ∉ torusPeriods.lattice := fun hh =>
      notMem_of_mem_offLattice hpos hη (by simpa using sub_mem hh ha)
    have ha1 : a - centredLift y ∉ torusPeriods.lattice := fun hh =>
      notMem_of_mem_offLattice hpos hη' (by
        have := sub_mem hh ha
        rwa [show a - centredLift y - (a - η) = η - centredLift y by ring] at this)
    rw [show a + centredLift (p 1) = centredLift y + (⟨_, hsum⟩ : torusPeriods.lattice) by
        simp [a], coordinate_add_coe_left hs0 ha0 ha1,
      show coordinate torusPeriods (centredLift y) a = coordinate torusPeriods (centredLift y) η by
        rw [← coordinate_add_coe torusPeriods _ η ⟨_, ha⟩]
        simp]
    exact hval
  -- the pair of a point of the neck and a point of the torus
  suffices hb : ∃ ζ e : ℂ, ζ ≠ 0 ∧ ‖(l : ℂ) / ζ‖ < ε ∧ l < ‖(l : ℂ) / ζ‖ ∧
      e ∈ offLattice torusPeriods 1 ∧ blend torusPeriods l β (ζ, e) = (G, centredLift y) by
    obtain ⟨ζ, e, hζ, hsm, hll, he, hbl⟩ := hb
    set p : Fin (1 + 1) → AngleTorus := ![centredProj (l / ζ), centredProj e]
    have hlift : centredLift (p 0) = (l : ℂ) / ζ := centredLift_centredProj (hsm.trans hpi)
    have h1 : 1 ≤ ‖centredLift (p 1)‖ := le_norm_centredLift_centredProj he
    have hsum : squeezeSum l β (SymmetricProductSpace.mk p) = y := by
      rw [squeezeSum, torusSum_mk_centredProj (π' := fun y => centredProj (squeezeLift l β y))
        (η := fun k => squeezeLift l β (p k)) fun k => rfl, Fin.sum_univ_two,
        squeezeLift_of_le h (y := p 1) (by linarith [h.div_le, h.range.le_quarter, h.range.pos])]
      conv_rhs => rw [← centredProj_centredLift y]
      refine (centredProj_eq_iff _ _).2 ?_
      have h2 : e + β ζ * (l / ζ) = centredLift y := congrArg Prod.snd hbl
      rw [squeezeLift, hlift, div_div_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne'),
        ← h2]
      have := neg_mem (centredLift_centredProj_sub e)
      convert this using 1
      show e + _ - (_ + centredLift (centredProj e)) = _
      ring
    have hmem : SymmetricProductSpace.mk p ∈ neckPairs l β C := by
      refine ⟨fun z hz => ?_, hsum ▸ hy⟩
      obtain ⟨i, rfl⟩ := mem_points_mk.1 hz
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · rw [hlift]; exact hll
      · linarith
    refine ⟨_, hmem, ?_⟩
    rw [pairMap_eq_blend h hC hmem (by rwa [hlift]), hlift,
      div_div_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne'), show p 1 = centredProj e from rfl,
      torusBlend_centredProj, hbl]
    exact Prod.ext rfl (centredProj_centredLift y)
  rcases lt_or_ge (2 * r) ‖G‖ with hbig | hbig
  · -- large values are split pairs
    have hG0 : G ≠ 0 := norm_pos_iff.1 (by linarith [h.r_pos])
    refine ⟨G, centredLift y, hG0, ?_, ?_, offLattice_mono one_le_two hσ,
      blend_of_eq_zero l (h.cutoff.eq_zero _ hbig.le)⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le,
        div_lt_iff₀ (norm_pos_iff.2 hG0)]
      have h4 := h.div_le
      rw [div_le_iff₀ h.r_pos] at h4
      nlinarith [h.range.pos, h.r_pos]
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le,
        lt_div_iff₀ (norm_pos_iff.2 hG0)]
      exact mul_lt_of_lt_one_right h.pos hG
  · have hMl : M * l ≤ r / 2 := by
      nlinarith [h.add_mul_le, h.pos, inv_pos.2 h.range.pos, h.r_pos]
    obtain ⟨ζ, e, -, hζ, hlζ, hll, he, hbl⟩ := exists_blend_eq h (by linarith) hbig hσ
    rcases eq_or_lt_of_le hlζ with heq | hlt
    · refine absurd heq ?_
      intro heq
      have h1 : ‖(ζ : ℂ)‖ ≤ ‖G‖ + l := by
        obtain ⟨hc, -, -⟩ := h.range.close l β ζ e h.pos hζ hlζ he (h.cutoff.mem_Icc _)
          (h.differentiableAt_cutoff _).1 (h.differentiableAt_cutoff _).2
        rw [hbl] at hc
        linarith [norm_le_norm_add_norm_sub' ζ G, norm_sub_rev ζ G]
      have h2 : ‖G‖ ≤ ‖ζ‖ + l := by
        obtain ⟨hc, -, -⟩ := h.range.close l β ζ e h.pos hζ hlζ he (h.cutoff.mem_Icc _)
          (h.differentiableAt_cutoff _).1 (h.differentiableAt_cutoff _).2
        rw [hbl] at hc
        linarith [norm_le_norm_add_norm_sub' G ζ]
      have h4 := h.div_le
      rw [div_le_iff₀ h.r_pos] at h4
      nlinarith [h.lt_small, h.range.pos]
    refine ⟨ζ, e, hζ, ?_, hll, he, hbl⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le,
      div_lt_iff₀ (norm_pos_iff.2 hζ)]
    exact hlt

end FloerAnalysis.PairBlend
