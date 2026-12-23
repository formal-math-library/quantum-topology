/-
Squeezing the standard tubes onto their cores.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.RadialSqueeze
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.StandardArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squeezing the standard tubes

A diffeomorphism of the three-sphere, supported in any open set that contains the standard tubes,
squeezes each tube into a given neighbourhood of its core.  It moves points along the discs only,
so it keeps the outside of the cube outside.

## Main results

* `FiniteTypeFoundations.exists_tubeSqueeze`.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- A point is in the closed unit ball when its squeezed image is in the closed ball whose radius
is smaller by the factor `√2`. -/
private theorem norm_univBall_sub_le_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) {r : ℝ} (hr : 0 < r) (v : E) :
    ‖OpenPartialHomeomorph.univBall c r v - c‖ ≤ r / √2 ↔ ‖v‖ ≤ 1 := by
  have hb : OpenPartialHomeomorph.univBall c r v = r • ((√(1 + ‖v‖ ^ 2))⁻¹ • v) +ᵥ c := by
    rw [OpenPartialHomeomorph.univBall, dif_pos hr]
    rfl
  have h1 : 0 < √(1 + ‖v‖ ^ 2) := by positivity
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [hb, vadd_eq_add, add_sub_cancel_right, norm_smul, norm_smul, norm_inv,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg h1.le, div_eq_mul_inv r,
    mul_le_mul_iff_of_pos_left hr, inv_mul_eq_div, div_le_iff₀ h1, inv_mul_eq_div,
    le_div_iff₀ h2]
  constructor <;> intro h
  · have := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)] at this
    nlinarith [norm_nonneg v]
  · refine le_of_pow_le_pow_left₀ two_ne_zero h1.le ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
    nlinarith [norm_nonneg v]

/-- Space as the parameter along a tube and the disc coordinate. -/
private def lineDisc : Space ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, ⟨x 1, x 2⟩)
      map_add' := fun x y => Prod.ext rfl (Complex.ext rfl rfl)
      map_smul' := fun c x => Prod.ext rfl (Complex.ext (by simp) (by simp))
      invFun := fun p => !₂[p.1, p.2.re, p.2.im]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by simp }

/-- The parameters squeezed so that `[-1, 1]` times the unit disc goes onto `[0, 1]` times the
unit disc and everything stays where the standard tubes are embedded. -/
private def squeezeParams : PartialEquiv (ℝ × ℂ) (ℝ × ℂ) :=
  (OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / √2)).toPartialEquiv.prod
    (OpenPartialHomeomorph.univBall (0 : ℂ) √2).toPartialEquiv

/-- The parameters of the standard tubes in the coordinates of space. -/
private def tubeParam (x : Space) : ℝ × ℂ :=
  squeezeParams (lineDisc x)

/-- The ball around a standard tube. -/
private def tubeBall (a : ArcIndex g f) (x : Space) : Canon.SphereThree :=
  Canon.toSphereThree (standardArc a (tubeParam x))

private theorem one_div_sqrt_two_pos : (0 : ℝ) < 1 / √2 := by positivity

private theorem squeezeParams_target :
    squeezeParams.target = ball (1 / 2 : ℝ) (1 / √2) ×ˢ ball (0 : ℂ) √2 := by
  show (OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / √2)).target ×ˢ
    (OpenPartialHomeomorph.univBall (0 : ℂ) √2).target = _
  rw [OpenPartialHomeomorph.univBall_target _ one_div_sqrt_two_pos,
    OpenPartialHomeomorph.univBall_target _ (by positivity)]

private theorem tubeParam_mem (x : Space) :
    (tubeParam x).1 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) ∧ ‖(tubeParam x).2‖ ≤ 2 := by
  have h := squeezeParams.map_source (x := lineDisc x) (by simp [squeezeParams])
  rw [squeezeParams_target] at h
  obtain ⟨h1, h3⟩ := h
  rw [mem_ball, Real.dist_eq, abs_lt] at h1
  have h2 : (0 : ℝ) < √2 := by positivity
  have h4 : 1 / √2 ≤ 1 := by
    rw [div_le_one h2]
    exact Real.one_le_sqrt.2 one_le_two
  have h5 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
  refine ⟨?_, (mem_ball_zero_iff.1 h3).le.trans h5⟩
  show (squeezeParams (lineDisc x)).1 ∈ _
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

private theorem isLocalDiffeomorph_tubeBall (a : ArcIndex g f) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (tubeBall a) := fun x => by
  have h12 := one_div_sqrt_two_pos
  have h2 : (0 : ℝ) < √2 := by positivity
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (ℝ × ℂ) ∞ :=
    { toPartialEquiv := squeezeParams
      open_source := (OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / √2)).open_source.prod
        (OpenPartialHomeomorph.univBall (0 : ℂ) √2).open_source
      open_target := (OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / √2)).open_target.prod
        (OpenPartialHomeomorph.univBall (0 : ℂ) √2).open_target
      contMDiffOn_toFun := ((OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk
        (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        rw [squeezeParams_target]
        exact (ContDiffOn.prodMk (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp
          contDiffOn_fst fun q hq => hq.1) (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp
            contDiffOn_snd fun q hq => hq.2)).contMDiffOn }
  have hΦ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ squeezeParams (lineDisc x) :=
    ⟨Φ, by simp [Φ, squeezeParams], fun _ _ => rfl⟩
  have hK : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (standardArc a) (tubeParam x) :=
    Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (contDiff_standardArc a).contMDiff.contMDiffOn (mem_univ _) (by
        rw [mfderiv_eq_fderiv]
        exact bijective_fderiv_standardArc a _ (tubeParam_mem x).2)
  exact (((lineDisc.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓘(ℝ, ℝ × ℂ)) (P := ℝ × ℂ)
    hΦ).comp (K := 𝓡 3) (P := Space) hK).comp (K := 𝓡 3) (P := Canon.SphereThree)
      (Canon.isLocalDiffeomorphAt_toSphereThree _)

private theorem tubeBall_injective {a b : ArcIndex g f} {x y : Space}
    (e : tubeBall a x = tubeBall b y) : a = b ∧ x = y := by
  have h := injOn_standardArc (x₁ := (a, tubeParam x)) (tubeParam_mem x)
    (x₂ := (b, tubeParam y)) (tubeParam_mem y) (Canon.toSphereThree_injective e)
  obtain ⟨rfl, hxy⟩ := Prod.mk.inj h
  exact ⟨rfl, lineDisc.injective (squeezeParams.injOn (by simp [squeezeParams])
    (by simp [squeezeParams]) hxy)⟩

private theorem tubeParam_fst_mem_Icc (x : Space) :
    (tubeParam x).1 ∈ Icc (0 : ℝ) 1 ↔ |x 0| ≤ 1 := by
  have h := norm_univBall_sub_le_iff (1 / 2 : ℝ) one_div_sqrt_two_pos (x 0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, div_div, Real.mul_self_sqrt zero_le_two, abs_le] at h
  rw [← h]
  show OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / √2) (x 0) ∈ Icc (0 : ℝ) 1 ↔ _
  simp only [mem_Icc]
  constructor <;> intro ⟨u, v⟩ <;> constructor <;> linarith

private theorem norm_tubeParam_snd (x : Space) :
    ‖(tubeParam x).2‖ ≤ 1 ↔ x 1 ^ 2 + x 2 ^ 2 ≤ 1 := by
  have hn : ‖(⟨x 1, x 2⟩ : ℂ)‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  have h := norm_univBall_sub_le_iff (0 : ℂ) (Real.sqrt_pos.2 two_pos) (⟨x 1, x 2⟩ : ℂ)
  rw [sub_zero, div_self (Real.sqrt_pos.2 two_pos).ne'] at h
  rw [← hn, sq_le_one_iff₀ (norm_nonneg _)]
  exact h

private theorem exists_tubeBall_eq (a : ArcIndex g f) {t : ℝ} {w : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hw : ‖w‖ ≤ 1) : ∃ x : Space, |x 0| ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧
      tubeBall a x = Canon.toSphereThree (standardArc a (t, w)) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hmem : (t, w) ∈ squeezeParams.target := by
    rw [squeezeParams_target]
    refine ⟨?_, mem_ball_zero_iff.2 (hw.trans_lt (Real.lt_sqrt zero_le_one |>.2 (by norm_num)))⟩
    rw [mem_ball, Real.dist_eq]
    have : (1 / 2 : ℝ) < 1 / √2 :=
      one_div_lt_one_div_of_lt h2 (Real.sqrt_lt' two_pos |>.2 (by norm_num))
    exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) this
  have e : tubeParam (lineDisc.symm (squeezeParams.symm (t, w))) = (t, w) := by
    rw [tubeParam, lineDisc.apply_symm_apply, squeezeParams.right_inv hmem]
  refine ⟨lineDisc.symm (squeezeParams.symm (t, w)), 
    (tubeParam_fst_mem_Icc _).1 (by rw [e]; exact ht),
    (norm_tubeParam_snd _).1 (by rw [e]; exact hw), ?_⟩
  rw [tubeBall, e]

/-- The factor of one arc. -/
private theorem exists_tubeSqueeze_one {P W : Set Canon.SphereThree} (hP : IsOpen P)
    (hW : IsOpen W) (a : ArcIndex g f)
    (harc : ∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
      Canon.toSphereThree (standardArc i (t, w)) ∈ P)
    (hcore : ∀ (i : ArcIndex g f), ∀ t ∈ Icc (0 : ℝ) 1,
      Canon.toSphereThree (standardArc i (t, 0)) ∈ W) :
    ∃ (s : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree) (C : Set Canon.SphereThree),
      IsCompact C ∧ C ⊆ P ∧ C ⊆ range (tubeBall a) ∧ (∀ q ∉ C, s q = q) ∧
      (∀ o : Manifold.Orientation (𝓡 3) Canon.SphereThree, o.Preserves o s) ∧
      MapsTo s (Canon.toSphereThree '' openCube)ᶜ (Canon.toSphereThree '' openCube)ᶜ ∧
      ∀ x : Space, |x 0| ≤ 1 → x 1 ^ 2 + x 2 ^ 2 ≤ 1 →
        s (tubeBall a x) ∈ W ∧ s (tubeBall a x) ∈ range (tubeBall a) := by
  let box : ℝ → ℝ → Set Space := fun b c => {x | x 0 ^ 2 ≤ b ∧ x 1 ^ 2 + x 2 ^ 2 ≤ c}
  have hbox : ∀ b c, IsCompact (box b c) := fun b c => by
    refine Metric.isCompact_of_isClosed_isBounded 
      ((isClosed_le (f := fun x : Space => x 0 ^ 2) (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun x : Space => x 1 ^ 2 + x 2 ^ 2) (by fun_prop) continuous_const)) ?_
    refine (isBounded_closedBall (x := (0 : Space)) (r := √(b + c))).subset ?_
    rintro x ⟨hx, hx'⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcont : Continuous (tubeBall a) := (isLocalDiffeomorph_tubeBall a).contMDiff.continuous
  have hbadP : ∀ x ∈ box 2 2 ∩ tubeBall a ⁻¹' Pᶜ, (1 : ℝ) < max (x 0 ^ 2) (x 1 ^ 2 + x 2 ^ 2) := by
    rintro x ⟨-, hxP⟩
    by_contra! h
    rw [max_le_iff, sq_le_one_iff_abs_le_one] at h
    exact hxP (harc a _ _ ((tubeParam_fst_mem_Icc x).2 h.1) ((norm_tubeParam_snd x).2 h.2))
  obtain ⟨m, hm, hmle⟩ := ((hbox 2 2).inter_right
    (hP.isClosed_compl.preimage hcont)).exists_forall_le' (by fun_prop) hbadP
  set η := min 1 ((m - 1) / 2) with hηd
  have hη : 0 < η := lt_min one_pos (by linarith)
  have hηm : 1 + η < m := by linarith [min_le_right (1 : ℝ) ((m - 1) / 2)]
  have hbadW : ∀ x ∈ box 1 1 ∩ tubeBall a ⁻¹' Wᶜ, (0 : ℝ) < x 1 ^ 2 + x 2 ^ 2 := by
    rintro x ⟨⟨hx, -⟩, hxW⟩
    by_contra! h
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h3 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    refine hxW ?_
    have hz : (tubeParam x).2 = 0 := by
      show OpenPartialHomeomorph.univBall (0 : ℂ) √2 ⟨x 1, x 2⟩ = 0
      rw [show (⟨x 1, x 2⟩ : ℂ) = 0 from Complex.ext h1 h3,
        OpenPartialHomeomorph.univBall_apply_zero]
    show Canon.toSphereThree (standardArc a ((tubeParam x).1, (tubeParam x).2)) ∈ W
    rw [hz]
    exact hcore a _ ((tubeParam_fst_mem_Icc x).2 ((sq_le_one_iff_abs_le_one _).1 hx))
  obtain ⟨m', hm', hm'le⟩ := ((hbox 1 1).inter_right
    (hW.isClosed_compl.preimage hcont)).exists_forall_le' (by fun_prop) hbadW
  set ε := min (1 : ℝ) (m' / 2) with hεd
  have hε : 0 < ε := lt_min one_pos (by linarith)
  have hεm : ε ^ 2 < m' := by
    nlinarith [min_le_left (1 : ℝ) (m' / 2), min_le_right (1 : ℝ) (m' / 2)]
  let θ : ℝ → ℝ := fun r => Real.smoothTransition ((1 + η - r) / η)
  have hθ : ∀ r, 0 ≤ θ r ∧ θ r ≤ 1 := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let μ : Space → ℝ := fun x => 1 - (1 - ε) * θ (x 0 ^ 2) * θ (x 1 ^ 2 + x 2 ^ 2)
  let π : Space →L[ℝ] Space := ContinuousLinearMap.id ℝ Space -
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1)
  have hπc : ∀ (y : Space) (i : Fin 3), π y i = if i = 0 then 0 else y i := fun y i => by
    simp only [π, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.proj]
    fin_cases i <;> simp
  have hμs : ContDiff ℝ ∞ μ := by
    have hs : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : Space => x i ^ 2 := fun i =>
      (contDiff_euclidean.1 contDiff_id i).pow 2
    exact contDiff_const.sub ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (hs 0)).div_const _))).mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub ((hs 1).add (hs 2))).div_const _)))
  have hμpos : ∀ x, 0 < μ x := fun x => by
    have h1 := hθ (x 0 ^ 2)
    have h2 := hθ (x 1 ^ 2 + x 2 ^ 2)
    have h3 : θ (x 0 ^ 2) * θ (x 1 ^ 2 + x 2 ^ 2) ≤ 1 := mul_le_one₀ h1.2 h2.1 h2.2
    have h4 : 0 ≤ θ (x 0 ^ 2) * θ (x 1 ^ 2 + x 2 ^ 2) := mul_nonneg h1.1 h2.1
    have h5 : ε ≤ 1 := min_le_left _ _
    show 0 < 1 - (1 - ε) * θ (x 0 ^ 2) * θ (x 1 ^ 2 + x 2 ^ 2)
    nlinarith
  obtain ⟨h, hh⟩ := exists_diffeomorph_radial π
    (fun y => PiLp.ext fun i => by simp only [hπc]; split_ifs <;> simp_all) hμs hμpos
    (hbox (1 + η) (1 + η)) (fun x hx => by
      have hz : ∀ r, 1 + η ≤ r → θ r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
      rcases not_and_or.1 hx with h | h <;>
        simp [μ, hz _ (not_le.1 h).le])
    (fun y s (hs : 0 < s) t _ hst => by
      have hc : ∀ r : ℝ, ∀ i : Fin 3, (y + (r - 1) • π y) i = if i = 0 then y i else r * y i :=
        fun r i => by
          rw [PiLp.add_apply, PiLp.smul_apply, hπc, smul_eq_mul]
          split_ifs <;> ring
      have hle : (s * y 1) ^ 2 + (s * y 2) ^ 2 ≤ (t * y 1) ^ 2 + (t * y 2) ^ 2 := by
        have : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.le hst 2
        nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
      simp only [μ, hc, if_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        if_false]
      refine sub_le_sub_left (mul_le_mul_of_nonneg_left
        (Real.smoothTransition.monotone ?_) ?_) 1
      · exact div_le_div_of_nonneg_right (by linarith) hη.le
      · exact mul_nonneg (sub_nonneg.2 (min_le_left _ _)) (hθ _).1)
  have h0 : ∀ x, h x 0 = x 0 := fun x => by simp [hh, hπc]
  obtain ⟨s, hso, hsι, hsfix⟩ := Manifold.exists_diffeomorph_extend_ball
    (isLocalDiffeomorph_tubeBall a)
    (fun x y e => (tubeBall_injective e).2) h (hbox (1 + η) (1 + η)) fun v hv => by
      have hμ1 : μ v = 1 := by
        have hz : ∀ r, 1 + η ≤ r → θ r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
        rcases not_and_or.1 hv with h | h <;> simp [μ, hz _ (not_le.1 h).le]
      simp [hh, hμ1]
  refine ⟨s, tubeBall a '' box (1 + η) (1 + η), (hbox _ _).image hcont, ?_, image_subset_range _ _,
    hsfix, hso, fun q hq => ?_, fun x hx hx' => ⟨?_, hsι x ▸ mem_range_self _⟩⟩
  · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    by_contra hn
    have hη1 : η ≤ 1 := min_le_left _ _
    have := hmle x ⟨⟨by linarith, by linarith⟩, hn⟩
    rw [le_max_iff] at this
    rcases this with h | h <;> linarith
  · by_cases hr : q ∈ tubeBall a '' box (1 + η) (1 + η)
    · obtain ⟨x, -, rfl⟩ := hr
      rw [hsι]
      have ht : (tubeParam (h x)).1 = (tubeParam x).1 :=
        congrArg (OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / √2)) (h0 x)
      have hx : (tubeParam x).1 ∉ Ioo (0 : ℝ) 1 := fun hh' =>
        hq ⟨_, standardArc_mem_openCube hh' (tubeParam_mem x).2, rfl⟩
      rintro ⟨z, hz, hze⟩
      rw [Canon.toSphereThree_injective hze] at hz
      exact standardArc_notMem_openCube (t := (tubeParam (h x)).1) (by rwa [ht]) _ hz
    · rwa [hsfix q hr]
  · rw [hsι]
    by_contra hn
    have hμ1 : μ x = ε := by
      have h1 : ∀ r, r ≤ 1 → θ r = 1 := fun r hr => Real.smoothTransition.one_of_one_le
        ((one_le_div hη).2 (by linarith))
      simp [μ, h1 _ hx', h1 _ ((sq_le_one_iff_abs_le_one _).2 hx)]
    have hc : ∀ i : Fin 3, h x i = if i = 0 then x i else ε * x i := fun i => by
      rw [hh, hμ1, PiLp.add_apply, PiLp.smul_apply, hπc, smul_eq_mul]
      split_ifs <;> ring
    have h' : h x 1 ^ 2 + h x 2 ^ 2 ≤ ε ^ 2 := by
      simp only [hc, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, if_false]
      nlinarith
    have hε1 : ε ^ 2 ≤ 1 := by nlinarith [min_le_left (1 : ℝ) (m' / 2)]
    have := hm'le (h x) ⟨⟨by rw [h0]; exact (sq_le_one_iff_abs_le_one _).2 hx, by linarith⟩, hn⟩
    linarith

/-- **Squeezing the tubes.** A diffeomorphism supported in `P` moves each standard tube into `W`
and keeps the outside of the cube outside. -/
theorem exists_tubeSqueeze {P W : Set Canon.SphereThree} (hP : IsOpen P) (hW : IsOpen W)
    (harc : ∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
      Canon.toSphereThree (standardArc i (t, w)) ∈ P)
    (hcore : ∀ (i : ArcIndex g f), ∀ t ∈ Icc (0 : ℝ) 1,
      Canon.toSphereThree (standardArc i (t, 0)) ∈ W) :
    ∃ (s : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree) (C : Set Canon.SphereThree),
      IsCompact C ∧ C ⊆ P ∧ (∀ q ∉ C, s q = q) ∧
      (∀ o : Manifold.Orientation (𝓡 3) Canon.SphereThree, o.Preserves o s) ∧
      MapsTo s (Canon.toSphereThree '' openCube)ᶜ (Canon.toSphereThree '' openCube)ᶜ ∧
      ∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
        s (Canon.toSphereThree (standardArc i (t, w))) ∈ W := by
  classical
  suffices key : ∀ G : Finset (ArcIndex g f),
      ∃ (s : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree) (C : Set Canon.SphereThree),
      IsCompact C ∧ C ⊆ P ∧ (∀ q ∉ C, s q = q) ∧
      (∀ o : Manifold.Orientation (𝓡 3) Canon.SphereThree, o.Preserves o s) ∧
      MapsTo s (Canon.toSphereThree '' openCube)ᶜ (Canon.toSphereThree '' openCube)ᶜ ∧
      (∀ b ∉ G, ∀ x, s (tubeBall b x) = tubeBall b x) ∧
      ∀ b ∈ G, ∀ x : Space, |x 0| ≤ 1 → x 1 ^ 2 + x 2 ^ 2 ≤ 1 → s (tubeBall b x) ∈ W by
    obtain ⟨s, C, hC, hCP, hfix, hso, hOut, -, hin⟩ := key Finset.univ
    refine ⟨s, C, hC, hCP, hfix, hso, hOut, fun a t w ht hw => ?_⟩
    obtain ⟨x, hx, hx', e⟩ := exists_tubeBall_eq a ht hw
    exact e ▸ hin a (Finset.mem_univ a) x hx hx'
  intro G
  induction G using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl _ _ _, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl,
      fun o => Manifold.Orientation.preserves_iff_forall_preservesAt.2 o.preservesAt_id,
      fun _ h => h, fun _ _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a G ha ih =>
    obtain ⟨s, C, hC, hCP, hfix, hso, hOut, hout', hin⟩ := ih
    obtain ⟨u, D, hD, hDP, hDr, hufix, huo, huOut, huW⟩ := exists_tubeSqueeze_one hP hW a harc hcore
    have hoff : ∀ b ≠ a, ∀ x, u (tubeBall b x) = tubeBall b x := fun b hb x => hufix _ fun hm => by
      obtain ⟨y, hy⟩ := hDr hm
      exact hb (tubeBall_injective hy).1.symm
    refine ⟨u.trans s, C ∪ D, hC.union hD, union_subset hCP hDP, fun q hq => ?_, fun o => ?_,
      fun q hq => hOut (huOut hq), fun b hb x => ?_, fun b hb x hx hx' => ?_⟩
    · show s (u q) = q
      rw [hufix q fun h => hq (Or.inr h), hfix q fun h => hq (Or.inl h)]
    · exact (hso o).comp (huo o) (s.contMDiff.mdifferentiable (by simp))
        (u.contMDiff.mdifferentiable (by simp))
    · show s (u (tubeBall b x)) = _
      rw [hoff b (fun h => hb (h ▸ Finset.mem_insert_self a G)) x,
        hout' b (fun h => hb (Finset.mem_insert_of_mem h)) x]
    · show s (u (tubeBall b x)) ∈ W
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · obtain ⟨h1, y, hy⟩ := huW x hx hx'
        rwa [← hy, hout' _ ha, hy]
      · rw [hoff b (fun h => ha (h ▸ hb')) x]
        exact hin b hb' x hx hx'

end FiniteTypeFoundations

end
