/-
A Seifert fibration over the projective plane with one exceptional fibre.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.RegularBand
import Canon.Bridge.Proofs.Manifold3.SeifertProjective.Base
import Canon.Bridge.Proofs.Manifold.OrientationLoop
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Bridge.Proofs.Manifold3.SeifertFibred.HoleModel
import Canon.Lemmas.Manifold3.SeifertFibred.TubeAdapt
import Canon.Lemmas.Topology.SolidTorusExtension

/-!
# A band and a solid torus

An oriented closed 3-manifold with a Seifert fibration over the projective plane with at most one
irregular point is a fibred solid torus together with the oriented circle bundle over the Möbius
band, the quotient of `S¹ × [-1, 1] × S¹` by `(σ, t, v) ↦ (-σ, -t, v⁻¹)`.

## Main results

* `Manifold3.SeifertFibration.exists_band_and_tube`.
-/

open Set Function Metric Topology
open scoped Manifold
open Canon (RealProjectivePlane)
open SolidTorusExtension (circleToDisc)

noncomputable section

namespace Manifold3

/-- An oriented 3-manifold with a Seifert fibration over the projective plane with at most one
irregular point is a fibred solid torus and a circle bundle over the Möbius band. -/
theorem SeifertFibration.exists_band_and_tube {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (S : SeifertFibration M) (o : Manifold.Orientation (𝓡 3) M)
    (hB : Nonempty (Quotient S.fibres ≃ₜ RealProjectivePlane))
    (hle : S.regularPartᶜ.encard ≤ 1) :
    ∃ (p : ℤ) (q : ℕ) (φ : closedBall (0 : ℂ) 1 × Circle → M)
      (P : (Circle × ℝ) × Circle → M),
      q ≠ 0 ∧ IsCoprime p (q : ℤ) ∧ IsClosedEmbedding φ ∧ Continuous P ∧
      (∀ σ t v, P ((-σ, -t), v⁻¹) = P ((σ, t), v)) ∧
      (∀ x y : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 → |y.1.2| ≤ 1 → P x = P y →
        y = x ∨ y = ((-x.1.1, -x.1.2), x.2⁻¹)) ∧
      (∀ m, m ∈ range φ ∨ ∃ x : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 ∧ P x = m) ∧
      (∀ a (x : (Circle × ℝ) × Circle), |x.1.2| ≤ 1 → φ a = P x →
        ‖(a.1 : ℂ)‖ = 1 ∧ |x.1.2| = 1) ∧
      (∀ z w : Circle, ∃ v, φ (circleToDisc z, w) = P ((z ^ q * w ^ (-p), 1), v)) ∧
      ∀ u v, P ((u, 1), v) ∈ range φ := by
  obtain ⟨h₀⟩ := hB
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  obtain ⟨b₀, hreg⟩ : ∃ b₀, ∀ b, b ≠ b₀ → b ∈ S.regularPart := by
    rw [encard_le_one_iff] at hle
    rcases eq_empty_or_nonempty S.regularPartᶜ with h | ⟨b, hb⟩
    · exact ⟨h₀.symm (RealProjectivePlane.mk Canon.Witnesses.ProjectiveBand.pole),
        fun b _ => compl_empty_iff.1 h ▸ mem_univ b⟩
    · exact ⟨b, fun b' hb' => by_contra fun hn => hb' (hle b' b hn hb)⟩
  obtain ⟨h, hpole⟩ := exists_homeomorph_projectivePlane_eq h₀ b₀
  obtain ⟨p, q, φ, ρ, hρ, hφ, hφp⟩ :=
    S.exists_adapted_tube hM (h.symm.isOpenEmbedding.comp isOpenEmbedding_projectiveDisc)
  simp only [Function.comp_apply] at hφp
  set r : ℝ := ρ * (√2)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hru : ∀ u : Circle, discMap 0 ρ (u : ℂ) = (r : ℂ) * u := fun u => by
    simp only [discMap, zero_add, Circle.norm_coe, hr]
    norm_num
  have hr1 : ∀ v, ‖discMap 0 ρ v‖ ≤ r ↔ ‖v‖ ≤ 1 := fun v => by
    have e : r = ‖discMap 0 ρ ((1 : Circle) : ℂ)‖ := by
      rw [hru]; simp [abs_of_pos hr0]
    rw [e, norm_discMap_zero_le_iff hρ, Circle.norm_coe]
  -- the band
  obtain ⟨w, hwc, hwflip, hwinj, hwpole, hwcov, hwmeet, hwu⟩ := exists_projective_band hr0
  let f : ℝ × ℝ → Quotient S.fibres := fun b => h.symm (w (Circle.exp (Real.pi * b.1), b.2))
  have hf : Continuous f := h.symm.continuous.comp
    (hwc.comp ((Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).prodMk
      continuous_snd))
  have hπ : ∀ s : ℝ, Circle.exp (Real.pi * (s + 1)) = -Circle.exp (Real.pi * s) := fun s => by
    ext
    simp [mul_add, Circle.exp_add]
  have hper : ∀ s t, f (s + 1, -t) = f (s, t) := fun s t => by simp only [f, hπ, hwflip]
  obtain ⟨J, P, hJ, hPc, hPp, hPJ, hPi, hPs⟩ :=
    exists_twisted_param_involutive (p := S.fibreMk) continuous_neg neg_neg hper fun b => by
      obtain ⟨A, hA, Φ, Ψ, hΨ⟩ := S.exists_isTrivialPullback_nhds (hreg (f b) fun hb => hwpole _ (by
        rw [← hpole, ← hb]
        exact (h.apply_symm_apply _).symm))
      exact ⟨_, hf.continuousAt.preimage_mem_nhds hA, _, _, hΨ.comp hf⟩
  rcases hJ with rfl | rfl
  · -- the identity would reverse the orientation along the core of the band
    exfalso
    let τ : ℝ → ℝ := fun y => y / (4 * (1 + |y|))
    have hτi : ∀ y z, τ y = τ z → y = z := by
      intro y z h
      simp only [τ, div_eq_div_iff (show 4 * (1 + |y|) ≠ 0 by positivity)
        (show 4 * (1 + |z|) ≠ 0 by positivity)] at h
      rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz <;>
        simp only [abs_of_nonneg, abs_of_nonpos, hy, hz] at h <;> nlinarith
    have hτb : ∀ y, |τ y| < 1 / 4 := fun y => by
      simp only [τ, abs_div, abs_of_pos (show 0 < 4 * (1 + |y|) by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hτn : ∀ y, τ (-y) = -τ y := fun y => by simp [τ, neg_div]
    have hτc : Continuous τ := continuous_id.div (by fun_prop) fun y => by positivity
    let F : unitInterval × EuclideanSpace ℝ (Fin 3) → M := fun x =>
      P (((x.1 : ℝ) + τ (x.2 0), τ (x.2 1)), Circle.exp (τ (x.2 2)))
    refine o.false_of_reflected_loop F (hPc.comp (by fun_prop)) (fun u x y hxy => ?_)
      (SphereDegree.coordReflection (1 : Fin 3)).toLinearIsometry.toContinuousLinearMap
      (lt_of_eq_of_lt (SphereDegree.det_coordReflection (1 : Fin 3)) (by norm_num)) fun x => ?_
    · simp only [F] at hxy
      have h0 := congrArg S.fibreMk hxy
      rw [hPp, hPp] at h0
      have hb := fun y => abs_lt.1 (hτb y)
      have hone : ∀ i, |τ (x i)| ≤ 1 := fun i => (hτb _).le.trans (by norm_num)
      have hone' : ∀ i, |τ (y i)| ≤ 1 := fun i => (hτb _).le.trans (by norm_num)
      rcases hwinj _ _ (hone 1) (hone' 1) (h.symm.injective h0) with e | e <;>
        rw [Prod.mk.injEq] at e
      · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e.1
        have hm' : τ (y 0) - τ (x 0) = 2 * m := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
        have : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hb (x 0), hb (y 0)],
          by linarith [hb (x 0), hb (y 0)]⟩
        obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
        have e0 : x 0 = y 0 := hτi _ _ (by simp at hm'; linarith)
        have e1 : x 1 = y 1 := hτi _ _ e.2.symm
        rw [e0, e1] at hxy
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hPi _ hxy)
        have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith [hb (x 2), hb (y 2), Real.two_le_pi],
          by nlinarith [hb (x 2), hb (y 2), Real.two_le_pi]⟩
        obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
        have e2 : x 2 = y 2 := hτi _ _ (by simpa using hn)
        ext i
        fin_cases i <;> assumption
      · exfalso
        rw [← hπ] at e
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e.1
        have hm' : τ (y 0) - τ (x 0) = 2 * m + 1 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
        have h1 : (m : ℝ) < 0 := by linarith [hb (x 0), hb (y 0)]
        have h2 : (-1 : ℝ) < m := by linarith [hb (x 0), hb (y 0)]
        have h1' : m < 0 := by exact_mod_cast h1
        have h2' : -1 < m := by exact_mod_cast h2
        omega
    · simp only [F, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, SphereDegree.coordReflection_apply,
        Set.Icc.coe_zero, Set.Icc.coe_one, if_neg (show ¬(0 : Fin 3) = 1 by decide),
        if_neg (show ¬(2 : Fin 3) = 1 by decide), if_true, zero_add, hτn]
      rw [add_comm (1 : ℝ), show τ (x 1) = -(-τ (x 1)) by rw [neg_neg], hPJ, neg_neg, id_eq]
  obtain ⟨e, hec, hee⟩ := exists_descend_annulus
    (P := fun x => P ((2 * x.1.1, x.1.2), x.2)) (hPc.comp (by fun_prop)) fun s t v => by
      show P ((2 * (s + 1), t), v) = P ((2 * s, t), v)
      rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring]
      rw [← neg_neg t, hPJ, hPJ]
      simp
  have heP : ∀ s t v, e ((Circle.exp (Real.pi * s), t), v) = P ((s, t), v) := fun s t v => by
    have := hee (s / 2) t v
    rwa [show 2 * Real.pi * (s / 2) = Real.pi * s by ring,
      show 2 * (s / 2) = s by ring] at this
  have hsurj : ∀ σ : Circle, ∃ s, Circle.exp (Real.pi * s) = σ := fun σ => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective σ
    exact ⟨x / Real.pi, by field_simp⟩
  have heproj : ∀ x : (Circle × ℝ) × Circle, S.fibreMk (e x) = h.symm (w x.1) := by
    rintro ⟨⟨σ, t⟩, v⟩
    obtain ⟨s, rfl⟩ := hsurj σ
    rw [heP, hPp]
  have hesurj : ∀ b m, S.fibreMk m = h.symm (w b) → ∃ v, e (b, v) = m := by
    rintro ⟨σ, t⟩ m hm
    obtain ⟨s, rfl⟩ := hsurj σ
    obtain ⟨v, hv⟩ := hPs (s, t) m hm
    exact ⟨v, (heP s t v).trans hv⟩
  have heinj : ∀ b, Injective fun v => e (b, v) := by
    rintro ⟨σ, t⟩ v v' hv
    obtain ⟨s, rfl⟩ := hsurj σ
    simp only [heP] at hv
    exact hPi _ hv
  have heflip : ∀ σ t v, e ((-σ, -t), v⁻¹) = e ((σ, t), v) := fun σ t v => by
    obtain ⟨s, rfl⟩ := hsurj σ
    rw [← hπ, heP, heP, hPJ]
    simp
  -- the points of the tube
  have hdisc : ∀ a : ℂ × Circle, ‖discMap 0 ρ (tubeProj p q a)‖ ≤ r ↔ ‖a.1‖ ≤ 1 := fun a => by
    rw [hr1, norm_tubeProj, pow_le_one_iff_of_nonneg (norm_nonneg _) hφ.ne_zero]
  have hmem : ∀ m v, ‖v‖ ≤ r → S.fibreMk m = h.symm (projectiveDisc v) →
      ∃ a : ℂ × Circle, ‖a.1‖ ≤ 1 ∧ φ a = m := by
    intro m v hv hm
    have hvb : v ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (hv.trans_lt (by
      rw [hr]
      refine mul_lt_of_lt_one_right hρ (inv_lt_one_of_one_lt₀ ?_)
      rw [Real.lt_sqrt zero_le_one]
      norm_num))
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hρ] at hvb
    obtain ⟨a, ha⟩ := tubeProj_surjective (p := p) hφ.ne_zero
      ((OpenPartialHomeomorph.univBall (0 : ℂ) ρ).symm v)
    have hav : discMap 0 ρ (tubeProj p q a) = v := by
      rw [ha, discMap_eq_univBall 0 hρ]
      exact OpenPartialHomeomorph.right_inv _ hvb
    obtain ⟨a', rfl⟩ := hφ.mem_range a (x := m) (S.fibreMk_eq_iff.mp (by rw [hφp, hav, hm]))
    refine ⟨a', (hdisc a').1 ?_, rfl⟩
    rw [isOpenEmbedding_projectiveDisc.injective (h.symm.injective ((hφp a').symm.trans hm))]
    exact hv
  let ι : closedBall (0 : ℂ) 1 × Circle → ℂ × Circle := fun a => ((a.1 : ℂ), a.2)
  have hιc : Continuous ι := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hι : Injective ι := fun a b hab =>
    Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (congrArg Prod.snd hab :)
  have hmemr : ∀ m v, ‖v‖ ≤ r → S.fibreMk m = h.symm (projectiveDisc v) →
      m ∈ range (φ ∘ ι) := fun m v hv hm => by
    obtain ⟨⟨z, c⟩, hz, rfl⟩ := hmem m v hv hm
    exact ⟨(⟨z, mem_closedBall_zero_iff.2 hz⟩, c), rfl⟩
  refine ⟨p, q, φ ∘ ι, e, hφ.ne_zero, hφ.isCoprime,
    (hφ.isOpenEmbedding.continuous.comp hιc).isClosedEmbedding
      (hφ.isOpenEmbedding.injective.comp hι), hec, heflip, ?_, fun m => ?_, ?_, fun z c => ?_,
    fun u v => ?_⟩
  · rintro ⟨b, v⟩ ⟨b', v'⟩ hb hb' hxy
    have h0 := congrArg S.fibreMk hxy
    rw [heproj, heproj] at h0
    rcases hwinj b b' hb hb' (h.symm.injective h0) with rfl | rfl
    · exact Or.inl (by rw [heinj _ hxy])
    · right
      rw [← heflip b.1 b.2 v] at hxy
      rw [heinj _ hxy]
  · rcases hwcov (h (S.fibreMk m)) with ⟨b, hb, hbm⟩ | ⟨v, hv, hvm⟩
    · right
      obtain ⟨v, hv⟩ := hesurj b m (by rw [hbm, h.symm_apply_apply])
      exact ⟨(b, v), hb, hv⟩
    · exact Or.inl (hmemr m v hv (by rw [hvm, h.symm_apply_apply]))
  · rintro a x hx hax
    have h0 := congrArg S.fibreMk hax
    rw [heproj, comp_apply, hφp] at h0
    have hle' := mem_closedBall_zero_iff.1 a.1.2
    obtain ⟨h1, h2⟩ := hwmeet x.1 _ hx ((hdisc _).2 hle') (h.symm.injective h0).symm
    refine ⟨le_antisymm hle' (not_lt.1 fun hlt => ?_), h1⟩
    have e : ‖discMap 0 ρ ((1 : Circle) : ℂ)‖ = r := by rw [hru]; simp [abs_of_pos hr0]
    have h3 := (norm_discMap_zero_le_iff hρ _ _).1 (e.trans h2.symm).le
    rw [Circle.norm_coe, norm_tubeProj] at h3
    exact absurd h3 (not_le.2 (pow_lt_one₀ (norm_nonneg _) hlt hφ.ne_zero))
  · obtain ⟨v, hv⟩ := hesurj (z ^ q * c ^ (-p), 1) (φ ((z : ℂ), c)) (by
      rw [hφp, ← hwu, ← hru]
      simp [tubeProj])
    exact ⟨v, hv.symm⟩
  · refine hmemr _ ((r : ℂ) * u) (by simp [abs_of_pos hr0, Circle.norm_coe]) ?_
    rw [heproj, hwu]

end Manifold3

end
