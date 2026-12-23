/-
The energy of thick forms that tend to cylinders over closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.NarrowTubes
import Canon.Lemmas.EmbeddedContact.Flat.TubeExistence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscFamily
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.TubeBox

/-!
# The energy of cylinders

Thick forms that tend to cylinders over closed orbits live in thin tubes about these. There the
contact form is nearly the form `dt` of the tube, and the integral of its product with a thick form
is the period times the number of intersections with a disc across the orbit. So the energies tend
to the action of the orbits.

## Main results

* `EmbeddedContact.Flat.IsContactTube.eventually_eq_tubeBox`: intersections with discs across an
  orbit.
* `EmbeddedContact.exists_tubeForm`: the one-form `dt` of a tube.
* `EmbeddedContact.tendsto_slabEnergy`: the energies tend to the action.
-/

open Complex Filter Manifold Manifold3 MeasureTheory Metric Module Set Topology FarFloer.Taubes
open EmbeddedContact.Flat
open scoped ContDiff Manifold NNReal RealInnerProductSpace

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

namespace Flat.IsContactTube

variable {T ρ r : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ} (h : IsContactTube α T ρ Ψ H)
include h

/-- The cylinders over an orbit set in a narrow tube. -/
theorem cylinderWeight_ne_zero_iff {q : Set M →₀ ℕ} (hC : range (fun t => Ψ (t, 0)) ∈ q.support)
    (hrρ : r < ρ) (hne : ∀ C ∈ q.support, C ≠ range (fun t => Ψ (t, 0)) → ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r →
      Ψ p ∉ C) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ r) (s : ℝ) : cylinderWeight q (s, Ψ p) ≠ 0 ↔ p.2 = 0 := by
  rw [EmbeddedContact.cylinderWeight_ne_zero_iff]
  refine ⟨fun ⟨C, hC', hpC⟩ => ?_, fun hp0 => ⟨_, hC, p.1, congrArg Ψ (Prod.ext rfl hp0.symm)⟩⟩
  by_cases h1 : C = range fun t => Ψ (t, 0)
  · obtain ⟨t, ht⟩ := h1 ▸ hpC
    exact ((h.eq_iff (t, 0) p (by simpa using h.radius_pos) (hp.trans_lt hrρ)).1 ht).1.symm
  · exact (hne C hC' h1 p hp hpC).elim

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α)
  (hr : 0 < r) {ϕ : ℝ → M → M} (hϕ : IsReebFlow α ϕ)
include hα hr hϕ

/-- The discs of the tube are positive. -/
theorem intersectionSign_tubeBox {D : ℂ → ℝ × M} {w₀ : ℂ}
    (hD : D =ᶠ[𝓝 0] fun z => tubeBox Ψ r (w₀, z)) :
    intersectionSign α (leafMap ϕ (tubeBox Ψ r (w₀, 0))) D 0 0 = 1 := by
  have h0 : ‖r • ((w₀, (0 : ℂ)).2)‖ < ρ := by simpa using h.radius_pos
  let L : ℝ × ℂ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (w₀.im, r • 0)
  have h1 (v : ℂ) : pairDeriv D 0 v = (0, L (0, r • v)) := by
    have h2 : HasFDerivAt (fun z : ℂ => (w₀, z)) _ 0 := hasFDerivAt_prodMk_right (𝕜 := ℝ) w₀ 0
    have h3 := curveDeriv_planeMap_comp (isOpen_lt (by fun_prop) continuous_const)
      (h.contMDiffOn_tubeBox r) (F := fun z => (w₀, z)) h0 h2.differentiableAt
    rw [h2.fderiv] at h3
    rw [pairDeriv_congr hD]
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ × Space => L v) h3).trans (h.boxDeriv_tubeBox h0 _)
  obtain ⟨R, hR, h2⟩ := exists_curveDeriv_leafMap hϕ (tubeBox Ψ r (w₀, 0)) 0
  have h3 (v : ℂ) : pairDeriv (leafMap ϕ (tubeBox Ψ r (w₀, 0))) 0 v = (v.re, v.im • R) := h2 v
  have hx : (leafMap ϕ (tubeBox Ψ r (w₀, 0)) 0).2 = Ψ (w₀.im, r • 0) := by
    rw [leafMap_zero hϕ]
    rfl
  have h4 := h.extDeriv_apply (p := (w₀.im, r • 0)) h0 (hα.1.differentiableWithinAt _) (0, r • 1)
    (0, r • I)
  have h5 : volume α (Ψ (w₀.im, r • 0)) ![(1, 0), (0, R), (0, L (0, r • 1)), (0, L (0, r • I))] =
      r ^ 2 := by
    refine (volume_line _ _ _ _).trans ((Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := M)
      (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) (Ψ (w₀.im, r • 0)) R
        (L (0, r • 1)) (L (0, r • I))).trans ?_)
    have h6 : IsReebVector α (Ψ (w₀.im, r • 0)) R := by
      have h7 : ϕ (im 0) (tubeBox Ψ r (w₀, 0)).2 = Ψ (w₀.im, r • 0) := hϕ.2.1 _
      rwa [h7] at hR
    let a : Space [⋀^Fin 1]→L[ℝ] ℝ := α (Ψ (w₀.im, r • 0))
    let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α (Ψ (w₀.im, r • 0))
    have h7 : a ![R] = 1 := (congrArg a (Matrix.vec_single_eq_const R)).trans h6.1
    have h8 (w : Space) : η ![R, w] = 0 := h6.2 w
    have h9 : η ![L (0, r • 1), L (0, r • I)] = r ^ 2 := h4.trans (by simp [Complex.inner, pow_two])
    change a ![R] * η ![L (0, r • 1), L (0, r • I)] - a ![L (0, r • 1)] * η ![R, L (0, r • I)] +
      a ![L (0, r • I)] * η ![R, L (0, r • 1)] = _
    rw [h7, h8, h8, h9]
    ring
  rw [intersectionSign, h1, h1, h3, h3, hx]
  simp only [one_re, one_im, I_re, I_im, zero_smul, one_smul]
  rw [h5, sign_pos (by positivity)]
  rfl

/-- **Intersections with the discs of the tube.** -/
theorem eventually_eq_tubeBox [T2Space M] {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : IsTamedStructure α X) {q : Set M →₀ ℕ} (hq : IsOrbitSet α q)
    (hC : range (fun t => Ψ (t, 0)) ∈ q.support) (hrρ : r < ρ)
    (hne : ∀ C ∈ q.support, C ≠ range (fun t => Ψ (t, 0)) → ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → Ψ p ∉ C)
    {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}
    (hZ : TendstoCurve α X univ Z c a (cylinderWeight q)) {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) {w₀ : ℂ}
    (hDΨ : EqOn D (fun z => tubeBox Ψ r (w₀, z)) (closedBall 0 1)) :
    ∀ᶠ n in atTop, c n (fun z => raise (a n) (D z)) = q (range fun t => Ψ (t, 0)) := by
  have h1 := h.intersectionSign_tubeBox hα hr hϕ (D := D) (w₀ := w₀)
    (hDΨ.eventuallyEq_of_mem (closedBall_mem_nhds 0 one_pos))
  have h2 : D 0 = tubeBox Ψ r (w₀, 0) := hDΨ (mem_closedBall_self zero_le_one)
  have h3 : (tubeBox Ψ r (w₀, 0)).2 ∈ range fun t => Ψ (t, 0) := ⟨w₀.im, by simp [tubeBox]⟩
  have h4 := fun (U : Set ℂ) (hU : U ∈ 𝓝 (0 : ℂ)) =>
    eventually_exists_leafMap_eq_of_cylinderWeight hα hϕ hq hC h3 0 hU
  have h5 := isHolomorphicMap_leafMap hα hX hϕ (tubeBox Ψ r (w₀, 0))
  have h6 : cylinderWeight q (leafMap ϕ (tubeBox Ψ r (w₀, 0)) 0) = q (range fun t => Ψ (t, 0)) := by
    rw [leafMap_zero hϕ]
    exact cylinderWeight_eq hα hq (hq _ hC) h3
  have h7 := hZ.eventually_eq (leafMap ϕ (tubeBox Ψ r (w₀, 0))) D
    ⟨h5.1.mono (subset_univ _), fun z _ => h5.2 z (mem_univ z)⟩ hD (fun _ _ => mem_univ _)
    (h2.trans (leafMap_zero hϕ _).symm) (fun U hU => ?_) (fun z hz => ?_) (by simp [h1])
  · simpa [h1, h6] using h7
  · rw [h6]
    exact h4 U hU
  · have hz1 : ‖r • z‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
    rw [hDΨ hz]
    refine (h.cylinderWeight_ne_zero_iff hC hrρ hne (p := (w₀.im, r • z)) hz1 _).trans ?_
    simp [hr.ne']

end Flat.IsContactTube

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {he : IsLocalFrameOn (𝓡 3) Space ∞ e univ}
  {o : Manifold.Orientation (𝓡 3) M} (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
  (hα : IsContactForm o α) {X : M → ℝ × Space →L[ℝ] ℝ × Space} (hX : IsTamedStructure α X)
include ho hα hX

/-- **The one-form** `dt` of a tube about an orbit: it is the contact form on the orbit, vanishes on
the other orbits, and its integrals are the period times the multiplicity of the cylinder. -/
theorem exists_tubeForm {q : Set M →₀ ℕ} (hq : IsOrbitSet α q) {C : Set M}
    (hC : C ∈ q.support) :
    ∃ (γ : ℝ → M) (T : ℝ) (σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      IsReebOrbit α γ T ∧ range γ = C ∧ IsSmoothForm (𝓡 3) σ ∧ (∀ x ∈ C, σ x = α x) ∧
      (∀ C' ∈ q.support, C' ≠ C → ∀ x ∈ C', σ x = 0) ∧
      ∀ (Z : ℕ → Set (ℝ × M)) (c : ℕ → (ℂ → ℝ × M) → ℤ)
        (τ : ℕ → ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ) (a : ℕ → ℝ),
        (∀ n, IsCountingForm (Z n) (c n) (τ n)) →
        TendstoCurve α X univ Z c a (cylinderWeight q) → ∀ᶠ n in atTop,
          ∫ p in Ioc 0 1 ×ˢ univ, sliceProduct e σ (fun p => τ n (raise (a n) p)) p
            ∂(MeasureTheory.volume.prod (frameVolume e)) = T * q C := by
  obtain ⟨ϕ, hϕ⟩ := Reeb.exists_isReebFlow hα
  obtain ⟨γ, T, hγ, rfl⟩ := hq C hC
  obtain ⟨ρ₀, Ψ, H, h₀, hΨ⟩ := exists_isContactTube hα hϕ hγ
  obtain rfl : (fun t => Ψ (t, 0)) = γ := funext hΨ
  have hT : 0 < T := hγ.1
  obtain ⟨ρ₁, hρ₁, h1⟩ := exists_pos hT h₀.contDiff h₀.periodic h₀.apply_zero h₀.fderiv_zero
  have hU : IsOpen {x : M | ∀ C' ∈ q.support, C' ≠ range (fun t => Ψ (t, 0)) → x ∉ C'} := by
    refine isOpen_iff_mem_nhds.2 fun x hx => (Finset.eventually_all _).2 fun C' hC' => ?_
    by_cases hne : C' = range fun t => Ψ (t, 0)
    · exact .of_forall fun _ h => (h hne).elim
    · filter_upwards [(isCompact_of_mem_reebOrbits hα (hq C' hC')).isClosed.isOpen_compl.mem_nhds
        (hx C' hC' hne)] with y hy _ using hy
  obtain ⟨ρ, hρ, hρ0, hρ1⟩ := ((h₀.eventually_image_subset hT hU fun t C' hC' hne ht =>
    hne (eq_of_mem_reebOrbits hα (hq C' hC') (hq _ hC) ht ⟨t, rfl⟩)).and
      (Ioo_mem_nhdsGT (lt_min h₀.radius_pos hρ₁))).exists
  have h := h₀.mono hρ0 (hρ1.le.trans (min_le_left _ _))
  have hpos (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) :
      0 < 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2 :=
    (h1 p (hp.trans (hρ1.trans_le (min_le_right _ _)))).1
  have hb {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ) : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p) :=
    h.bijective_mfderiv hp (hα.1.differentiableWithinAt _) (hpos p hp).ne'
  obtain ⟨r, hr, hrρ⟩ : ∃ r, 0 < r ∧ 5 * r < ρ := ⟨ρ / 6, by positivity, by linarith⟩
  have hne (C' : Set M) (hC' : C' ∈ q.support) (hCC' : C' ≠ range fun t => Ψ (t, 0)) (p : ℝ × ℂ)
      (hp : ‖p.2‖ ≤ 2 * r) : Ψ p ∉ C' := hρ ⟨p, show ‖p.2‖ < ρ by linarith, rfl⟩ C' hC' hCC'
  obtain ⟨σ, hσ, hσ1, hσ0⟩ := h.exists_isSmoothForm hT (r := 2 * r) (by positivity) (by linarith)
    (fun p hp => hb (by linarith)) (f := fun p => 1 - cutoff r p.2)
    (contDiff_const.sub ((contDiff_cutoff r).comp contDiff_snd)) (fun _ _ => rfl) fun p hp => by
      rw [cutoff_eq_one hr hp.le, sub_self]
  have hσr (p v : ℝ × ℂ) (hp : ‖p.2‖ ≤ r) :
      σ (Ψ p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p v] = v.1 := by
    rw [hσ1 p v (by linarith), cutoff_eq_zero hr hp, sub_zero, one_mul]
  refine ⟨_, T, σ, hγ, rfl, hσ, ?_, fun C' hC' hCC' x hx => hσ0 x ?_, fun Z c τ a hτ hZ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ContinuousAlternatingMap.ext fun v => ?_
    obtain ⟨w, hw⟩ := (hb (p := (t, 0)) (by simpa using h.radius_pos)).2 (v 0)
    have h2 : v = ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) w] := by
      funext i
      fin_cases i
      exact hw.symm
    have h3 := h.form_apply (t, 0) w (by simpa using h.radius_pos)
    rw [h2]
    refine (hσr (t, 0) w (by simpa using hr.le)).trans ?_
    rw [Matrix.vec_single_eq_const, h3, h.apply_zero]
    simp
  · rintro ⟨p, hp, rfl⟩
    exact hne C' hC' hCC' p hp hx
  · let K : Set (ℝ × M) := Icc 0 1 ×ˢ (Ψ '' (Icc 0 T ×ˢ (closedBall 0 (2 * r) \ ball 0 r)))
    have hK : IsCompact K := by
      refine isCompact_Icc.prod ((isCompact_Icc.prod ((isCompact_closedBall _ _).diff
        isOpen_ball)).image_of_continuousOn (h.contMDiffOn.continuousOn.mono fun p hp => ?_))
      have := mem_closedBall_zero_iff.1 hp.2.1
      exact this.trans_lt (by linarith)
    have hKq (p : ℝ × M) (hp : p ∈ K) : cylinderWeight q p = 0 := by
      obtain ⟨s, x⟩ := p
      obtain ⟨-, p, hp, rfl⟩ := hp
      by_contra hp0
      have h2 := (h.cylinderWeight_ne_zero_iff hC (by linarith) hne
        (mem_closedBall_zero_iff.1 hp.2.1) s).1 hp0
      exact hp.2.2 (h2 ▸ mem_ball_self hr)
    have hr1 {z : ℂ} (hz : z ∈ closedBall 0 1) : ‖r • z‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
    obtain ⟨g, hg, hgρ, hg1⟩ := exists_contDiff_eventuallyEq_id (W := {z : ℂ | ‖r • z‖ < ρ})
      (isOpen_lt (by fun_prop) continuous_const) fun z hz => (hr1 hz).trans_lt (by linarith)
    let w₀ : ℂ := ⟨1, T⟩
    let D (z : ℂ) : ℝ × M := tubeBox Ψ r (w₀, g z)
    have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D :=
      contMDiffOn_univ.1 ((h.contMDiffOn_tubeBox r).comp
        (contDiff_const.prodMk hg).contMDiff.contMDiffOn fun z _ => hgρ z)
    have hDΨ : EqOn D (fun z => tubeBox Ψ r (w₀, z)) (closedBall 0 1) := fun z hz =>
      congrArg (fun z => tubeBox Ψ r (w₀, z)) (hg1 z (mem_closedBall_zero_iff.1 hz)).eq_of_nhds
    filter_upwards [hZ.eventually_notMem K hK (subset_univ _) hKq,
      h.eventually_eq_tubeBox hα hr hϕ hX hq hC (by linarith)
        (fun C' hC' hCC' p hp => hne C' hC' hCC' p (by linarith)) hZ hD hDΨ] with n hn hcn
    have h2 := h.setIntegral_image_tubeBox hα hpos hr ho hT (by linarith) hσ hσr
      ((hτ n).comp_raise (a n)) (fun w hw z hz => hn _ ?_) hD (w₀ := w₀)
      ⟨by simp [w₀], by simp [w₀, hT]⟩ hDΨ
    · rw [hcn, Int.cast_natCast] at h2
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioc.prod MeasurableSet.univ) ?_ fun x hx => ?_).trans h2
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨hp.1.1, mem_univ _⟩
      · obtain ⟨s, x⟩ := x
        by_cases hx0 : x ∈ Ψ '' {p | ‖p.2‖ ≤ 2 * r}
        · obtain ⟨p, hp, rfl⟩ := hx0
          have hp : ‖p.2‖ ≤ 2 * r := hp
          obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc hT p.1 0
          rw [zero_add, zsmul_eq_mul] at hk
          have h3 : Ψ p = Ψ (p.1 + k * T, p.2) :=
            (h.eq_iff p (_, p.2) (by linarith) (by linarith)).2 ⟨rfl, k, rfl⟩
          rw [h3] at hx ⊢
          by_cases hpr : ‖p.2‖ < r
          · refine (hx.2 ⟨(⟨s, p.1 + k * T⟩, r⁻¹ • p.2), ⟨⟨hx.1.1, hk⟩, ?_⟩, ?_⟩).elim
            · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
              rwa [inv_mul_lt_one₀ hr]
            · exact Prod.ext rfl (congrArg Ψ (Prod.ext rfl (smul_inv_smul₀ hr.ne' _)))
          · have h4 := (hτ n).eq_zero _ (hn (s, Ψ (p.1 + k * T, p.2)) ⟨Ioc_subset_Icc_self hx.1.1,
              (p.1 + k * T, p.2), ⟨Ioc_subset_Icc_self hk, mem_closedBall_zero_iff.2 hp,
                fun h5 => hpr (mem_ball_zero_iff.1 h5)⟩, rfl⟩)
            simp [sliceProduct, h4]
        · have h3 : σ x = 0 := hσ0 x hx0
          simp [sliceProduct, h3]
    · have h3 : ‖r • z‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hz, mul_one]
      refine ⟨hw.1, (w.im, r • z), ⟨hw.2, ?_, ?_⟩, rfl⟩
      · rw [mem_closedBall_zero_iff, h3]
        linarith
      · rw [mem_ball_zero_iff, h3]
        exact lt_irrefl r

/-- **The energy of cylinders** is the action of the orbits. -/
theorem tendsto_slabEnergy {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
    {τ : ℕ → ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ} (hτ : ∀ n, IsCountingForm (Z n) (c n) (τ n))
    {a : ℕ → ℝ} (h : ∀ x, IsThickFormAt X Z τ a x) {q : Set M →₀ ℕ} (hq : IsOrbitSet α q)
    (hZ : TendstoCurve α X univ Z c a (cylinderWeight q)) :
    Tendsto (fun n => slabEnergy e α (τ n) (a n)) atTop (𝓝 (action α q)) := by
  choose γ T σ hγ hγC hσ hσα hσ0 hσq using fun C : q.support => exists_tubeForm ho hα hX hq C.2
  obtain ⟨C, hC⟩ := exists_lintegral_apply_le he h 1
  let b (k : Fin 3) (x : M) : ℝ := (α x fun _ => e k x) - ∑ C : q.support, σ C x fun _ => e k x
  have hb (k : Fin 3) : Continuous (b k) := by
    have hE := contMDiff_totalSpace_of_isLocalFrameOn he k
    have h1 {σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hσ : IsSmoothForm (𝓡 3) σ) :
        Continuous fun y => σ y fun _ => e k y := by
      have := (hσ.contMDiff_apply_vectorField hE).continuous
      simpa only [Matrix.vec_single_eq_const] using this
    exact (h1 hα.1).sub (continuous_finsetSum _ fun C _ => h1 (hσ C))
  have hb0 (k : Fin 3) (x : M) (C : Set M) (hC : C ∈ q.support) (hx : x ∈ C) : b k x = 0 := by
    refine sub_eq_zero.2 ((Finset.sum_eq_single (⟨C, hC⟩ : q.support) (fun C' _ hne => ?_)
      fun h => (h (Finset.mem_univ _)).elim).trans ?_).symm
    · rw [hσ0 C' C hC (fun h => hne (Subtype.ext h.symm)) x hx]
      rfl
    · rw [hσα ⟨C, hC⟩ x hx]
  have haction : action α q = ∑ C : q.support, T C * q C := by
    rw [action, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun C _ => ?_
    have h1 := sInf_period_eq hα (hγ C)
    rw [hγC C] at h1
    rw [h1, mul_comm]
  rw [haction]
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ 3 * ε * C < δ := by
    have h1 : 0 < δ / (3 * C + 1) := by positivity
    refine ⟨⟨_, h1.le⟩, h1, ?_⟩
    change 3 * (δ / (3 * C + 1)) * C < δ
    rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  let K : Set (ℝ × M) := Icc 0 1 ×ˢ {x | ∃ k, (ε : ℝ) ≤ |b k x|}
  have hK : IsCompact K := by
    refine isCompact_Icc.prod (IsClosed.isCompact ?_)
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite fun k => isClosed_le continuous_const (hb k).abs
  have hKq (p : ℝ × M) (hp : p ∈ K) : cylinderWeight q p = 0 := by
    by_contra hne
    obtain ⟨C, hC, hpC⟩ := cylinderWeight_ne_zero_iff.1 hne
    obtain ⟨k, hk⟩ := hp.2
    rw [hb0 k p.2 C hC hpC, abs_zero] at hk
    exact hε.not_ge hk
  filter_upwards [hC, hZ.eventually_notMem K hK (subset_univ _) hKq,
    eventually_all.2 fun C : q.support => hσq C Z c τ a hτ hZ] with n hCn hKn hσn
  let τ' (p : ℝ × M) := τ n (raise (a n) p)
  let G (p : ℝ × M) : ℝ := ∑ k, b k p.2 * τ' p ![(0, e (k + 1) p.2), (0, e (k + 2) p.2)]
  have hG (p : ℝ × M) :
      sliceProduct e α τ' p = G p + ∑ C : q.support, sliceProduct e (σ C) τ' p := by
    simp only [sliceProduct, G, b]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_mul, Finset.sum_mul, sub_add_cancel]
  have := isLocallyFiniteMeasure_frameVolume he
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hE (l : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he l
  have hτ' := (hτ n).comp_raise (a n)
  have hτc (k : Fin 3) : Continuous fun p => τ' p ![(0, e (k + 1) p.2), (0, e (k + 2) p.2)] :=
    (hτ'.contMDiff_apply 0 0 (hE (k + 1)) (hE (k + 2))).continuous
  have hint {f : ℝ × M → ℝ} (hf : Continuous f) : IntegrableOn f (Ioc 0 1 ×ˢ univ)
      (MeasureTheory.volume.prod (frameVolume e)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  have h1 : slabEnergy e α (τ n) (a n) - ∑ C : q.support, T C * q C =
      ∫ p in Ioc 0 1 ×ˢ univ, G p ∂(MeasureTheory.volume.prod (frameVolume e)) := by
    rw [slabEnergy_eq_setIntegral he hα.1 (hτ n)]
    refine sub_eq_of_eq_add ((integral_congr_ae (.of_forall hG)).trans ?_)
    have h2 (C : q.support) := hint (continuous_sliceProduct he (hσ C) hτ')
    have h3 : Continuous G := continuous_finsetSum _ fun k _ =>
      ((hb k).comp continuous_snd).mul (hτc k)
    refine (integral_add (hint h3) (integrable_finsetSum _ fun C _ => h2 C)).trans ?_
    rw [integral_finsetSum _ fun C _ => h2 C]
    exact congrArg _ (Finset.sum_congr rfl fun C _ => hσn C)
  classical
  let b' (k : Fin 3) (x : M) : ℝ := if |b k x| ≤ ε then b k x else 0
  have h2 : ‖∫ p in Ioc 0 1 ×ˢ univ, G p ∂(MeasureTheory.volume.prod (frameVolume e))‖ₑ ≤
      (3 * ε * C : ℝ≥0) := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_
      (lintegral_sum_mul_le (b := b') (fun k => (k + 1).succ) (fun k => (k + 2).succ)
        (A := ε) (fun k y => ?_) hτc hCn))
    · refine (setLIntegral_mono' (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_).trans
        (lintegral_mono_set (prod_mono_left fun t ht => ⟨by linarith [ht.1], ht.2⟩))
      refine (congrArg _ (Finset.sum_congr rfl fun k _ => ?_)).le
      by_cases hk : |b k p.2| ≤ ε
      · exact congrArg (· * _) (if_pos hk).symm
      · have h3 : τ' p = 0 :=
          (hτ n).eq_zero _ (hKn p ⟨Ioc_subset_Icc_self hp.1, k, (not_le.1 hk).le⟩)
        rw [h3]
        exact (mul_zero _).trans (mul_zero _).symm
    · rw [enorm_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
      by_cases hk : |b k y| ≤ ε <;> simp [b', hk]
  rw [Real.dist_eq, h1]
  refine lt_of_le_of_lt ?_ hεδ
  rwa [enorm_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs] at h2

end EmbeddedContact
