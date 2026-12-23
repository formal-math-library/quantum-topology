/-
A twist pair is isotopic to one in standard position.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.Chart
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.RingFraming
import Canon.Lemmas.FiniteTypeFoundations.Topology.RelativeKirby.ShrinkSupport
import Canon.Other.Proofs.Lemmas.Manifold.FullTwist

/-!
# Twist pairs with affine charts

A diffeomorphism with compact support in the box makes the chart of a twist pair affine; before
that the framing of the circle is deformed to the standard one.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsTwistPair.exists_standard`
-/

open Set Filter Topology Function Real
open Canon (twistCylinder twistWall fullTwist)
open Canon.HopfPair (horizontalCircle)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

open StatementNotions.BlowDown

/-- The affine chart is onto and injective, with a smooth inverse. -/
theorem cylinderChart_spec {x₀ r z₀ d : ℝ} (hr : r ≠ 0) (hd : d ≠ 0) :
    Injective (cylinderChart x₀ r z₀ d) ∧ ContDiff ℝ ∞ (cylinderChart x₀ r z₀ d) ∧
      ∃ g : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ g ∧
        ∀ p, cylinderChart x₀ r z₀ d (g p) = p := by
  refine ⟨fun p q e => ?_, by unfold cylinderChart; fun_prop,
    fun p => !₂[(p.1 - x₀) / r, p.2.1 / r, (p.2.2 - z₀) / d],
    contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop, fun p => ?_⟩
  · simp [cylinderChart, hr, hd] at e
    ext j; fin_cases j <;> [exact e.1; exact e.2.1; exact e.2.2]
  · simp [cylinderChart, mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hd]

/-- The wall of the cylinder in the affine chart. -/
theorem image_cylinderChart_twistWall {x₀ r z₀ d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    cylinderChart x₀ r z₀ d '' twistWall = ringWall x₀ r z₀ d := by
  ext q
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp only [cylinderChart, add_sub_cancel_left]
    · linear_combination r ^ 2 * h1
    · rw [abs_mul, abs_of_pos hd]
      exact mul_le_of_le_one_right hd.le h2
  · rintro ⟨h1, h2⟩
    refine ⟨!₂[(q.1 - x₀) / r, q.2.1 / r, (q.2.2 - z₀) / d], ⟨?_, ?_⟩, ?_⟩
    · show ((q.1 - x₀) / r) ^ 2 + (q.2.1 / r) ^ 2 = 1
      rw [div_pow, div_pow, ← add_div, h1, div_self (by positivity)]
    · show |(q.2.2 - z₀) / d| ≤ 1
      rwa [abs_div, abs_of_pos hd, div_le_one hd]
    · simp [cylinderChart, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hd.ne']

/-- The full twist read in the affine chart. -/
theorem chartTwist_cylinderChart {x₀ r z₀ d : ℝ} (hr : 0 < r) (hd : 0 < d) (n : ℤ) :
    chartTwist (cylinderChart x₀ r z₀ d) n = ringTwist x₀ r z₀ d n := by
  funext q
  obtain ⟨hi, -, -⟩ := cylinderChart_spec (x₀ := x₀) (z₀ := z₀) hr.ne' hd.ne'
  obtain ⟨p, rfl⟩ : ∃ p, cylinderChart x₀ r z₀ d p = q :=
    ⟨!₂[(q.1 - x₀) / r, q.2.1 / r, (q.2.2 - z₀) / d], by
      simp [cylinderChart, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hd.ne']⟩
  rw [chartTwist_apply (subset_univ _) hi.injOn n (mem_univ _), fullTwist]
  have e : (cylinderChart x₀ r z₀ d p).1 - x₀ = r * p 0 := add_sub_cancel_left _ _
  have hp : ((cylinderChart x₀ r z₀ d p).1 - x₀) ^ 2 + (cylinderChart x₀ r z₀ d p).2.1 ^ 2 =
      r ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by
    rw [e]
    show (r * p 0) ^ 2 + (r * p 1) ^ 2 = _
    ring
  split_ifs with h
  · rw [ringTwist_of_inside n (by rw [hp]; exact mul_lt_of_lt_one_right (by positivity) h)]
    have hφ : twistPhase n z₀ d (z₀ + d * p 2) = 2 * π * n * smoothTransition ((p 2 + 1) / 2) := by
      rw [twistPhase, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
    simp only [cylinderChart, turnAbout, hφ, Canon.rotateVertical, add_sub_cancel_left,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.mk.injEq]
    refine ⟨?_, ?_, trivial⟩ <;> ring
  · rw [ringTwist_of_le_radius n (by
      rw [hp]; exact le_mul_of_one_le_right (by positivity) (not_lt.1 h))]

variable {a k : ℕ}

/-- **Standard position.** A twist pair is isotopic to one in standard position. -/
theorem IsTwistPair.exists_standard {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k}
    (h : IsTwistPair S S') :
    ∃ (S₁ : FramedTangleB a (k + 1)) (S₁' : FramedTangleB a k) (j : Fin (k + 1)) (ε : ℤ)
      (x₀ r z₀ d : ℝ), S.FixedEndIsotopic S₁ ∧ S'.FixedEndIsotopic S₁' ∧
      IsStandardTwist S₁ S₁' j ε x₀ r z₀ d := by
  obtain ⟨j, ε, c, W, K, i₀, hε, hW, hWc, hc, hinj, hmap, hdet, hK, hKn, hcirc, hsw, hsh, harc,
    hcir⟩ := h
  have hmem : ∀ t, horizontalCircle t ∈ W := fun t =>
    hWc ⟨by simp [horizontalCircle, cos_sq_add_sin_sq], by simp [horizontalCircle]⟩
  have hcd : ∀ x ∈ W, DifferentiableAt ℝ c x := fun x hx =>
    (hc.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hci : ∀ x ∈ W, Injective (fderiv ℝ c x) := fun x hx v w e => by
    have hb := (LinearMap.equivOfDetNeZero _ (hdet x hx).ne').injective
    apply hb
    show fderiv ℝ (fun y => TangleB.toSpace (c y)) x v =
      fderiv ℝ (fun y => TangleB.toSpace (c y)) x w
    rw [show (fun y => TangleB.toSpace (c y)) = spaceEquiv ∘ c from rfl,
      spaceEquiv.comp_fderiv]
    simp [e]
  -- the framing of the circle
  have hKv : Canon.IsFraming horizontalCircle (K.framing i₀) := hK ▸ K.isFraming i₀
  have hKl : Canon.HasPushOffLinking horizontalCircle (K.framing i₀) ε :=
    hKn ▸ hK ▸ K.hasPushOffLinking_framingNumber i₀
  obtain ⟨F, hF, hFf, hF0, hF1⟩ := areFramingsHomotopic_turningField hKv hKl hε
  set C : Fin (k + 1) → ℝ → ℝ → ℝ × ℝ × ℝ := fun l u t => if l = j then
    fderiv ℝ c (horizontalCircle t) (F u t) else S.circleFrame l t with hCdef
  have hcurve : S.circle j = fun t => c (horizontalCircle t) := funext fun t => by
    rw [(hcirc t).1, hK]
  have hid : S.toTangleB.IsCarriedBy id :=
    { contDiff := contDiff_id
      injOn := injOn_id _
      fderiv_ne_zero := fun q hq e => S.toTangleB.snd_ne_zero_of_mem_orientedCarrier hq
        (by simpa using e)
      mem_openBox := fun _ _ h => h
      arc_zero := fun _ => rfl
      arc_one := fun _ => rfl }
  obtain ⟨S₀, hS₀, hS₀a, hS₀c, hiso₀⟩ := S.exists_fixedEndIsotopic_of_isCarriedBy
    (H := fun _ => id) contDiff_snd (fun _ _ => rfl) (fun _ _ => hid)
    (A := fun i _ t => S.arcFrame i t) (C := C)
    (fun i => (S.arcFrame_contDiff i).comp contDiff_snd)
    (fun l => by
      simp only [hCdef]
      split_ifs with hl
      · refine contDiff_iff_contDiffAt.2 fun p => ?_
        exact (((hc.contDiffAt (hW.mem_nhds (hmem _))).fderiv_right (m := ∞) (by simp)).comp p
          ((show ContDiff ℝ ∞ horizontalCircle from contDiff_euclidean.2 fun n => by
            fin_cases n <;> simp [horizontalCircle] <;> fun_prop).comp contDiff_snd).contDiffAt
          ).clm_apply hF.contDiffAt
      · exact (S.circleFrame_contDiff l).comp contDiff_snd)
    (fun l u _ t => by
      simp only [hCdef]
      split_ifs with hl
      · simp only [Canon.HopfPair.periodic_horizontalCircle t, (hFf u).periodic t]
      · exact S.circleFrame_periodic l t)
    (fun i t _ => rfl) (fun l t => by
      simp only [hCdef]
      split_ifs with hl
      · subst hl; rw [hF0, (hcirc t).2, hK]
      · rfl)
    (fun i _ _ => S.arcFrame_zero i) (fun i _ _ => S.arcFrame_one i)
    (fun i u _ t ht r => by simpa using S.arcFrame_not_tangent i t ht r)
    fun l u _ t r => by
      simp only [hCdef, fderiv_id, ContinuousLinearMap.id_apply]
      split_ifs with hl
      · subst hl
        rw [hcurve, show deriv (fun t => c (horizontalCircle t)) t =
          fderiv ℝ c (horizontalCircle t) (deriv horizontalCircle t) from
            fderiv_comp_deriv t (hcd _ (hmem t))
              (Canon.HopfPair.contDiff_horizontalCircle.differentiable one_ne_zero t), ← map_smul]
        exact fun e => (hFf u).ne_smul_deriv t r (hci _ (hmem t) e)
      · exact S.circleFrame_not_tangent l t r
  -- the affine chart
  set x₀ := S.width / 2 with hx₀
  set r := min (1 / 2) (S.width / 4) with hr
  set z₀ := S.height / 2 with hz₀
  set d := S.height / 4 with hd
  have hw := S.width_pos
  have hh := S.height_pos
  have hr0 : 0 < r := lt_min one_half_pos (by positivity)
  have hd0 : 0 < d := by positivity
  have hr1 : r < 1 := (min_le_left _ _).trans_lt one_half_lt_one
  have hrw : r ≤ S.width / 4 := min_le_right _ _
  obtain ⟨Θ, hΘ, hΘA⟩ := exists_supportedFamily_straightChart hw hh hW hWc hc hinj hmap hdet
    (x₀ := x₀) (z₀ := z₀) (d := d) hr0 hr1 (by linarith) (by linarith) hd0
    (by linarith) (by linarith)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, Q, hQ, hQb, hQid⟩ := id hΘ
  obtain ⟨hA, hAs, -⟩ := cylinderChart_spec (x₀ := x₀) (z₀ := z₀) hr0.ne' hd0.ne'
  set A := cylinderChart x₀ r z₀ d
  set Φ := Θ 1
  have hsw₀ : S₀.width = S.width ∧ S₀.height = S.height := by rw [hS₀]; exact ⟨rfl, rfl⟩
  obtain ⟨hS₁, hiso₁⟩ := exists_fixedEndIsotopic_image_of_support S₀ (hΘ.contDiff 1)
    (hΘ'.contDiff 1) (fun x => (hinv 1 x).1) hQ (by rwa [hsw₀.1, hsw₀.2]) (hQid 1)
  obtain ⟨hS₁', hiso₁'⟩ := exists_fixedEndIsotopic_image_of_support S' (hΘ.contDiff 1)
    (hΘ'.contDiff 1) (fun x => (hinv 1 x).1) hQ (by rwa [hsw, hsh]) (hQid 1)
  have hΦi : Injective Φ := (hΘ.bijective 1).1
  have hΦc : ∀ x ∈ twistCylinder, Φ (c x) = A x := fun x hx => hΘA.self_of_nhdsSet x hx
  have hcyl : ∀ x, (fullTwist (-ε) x ∈ twistCylinder ↔ x ∈ twistCylinder) := fun x => by
    simp [twistCylinder, Canon.fullTwist_radius, Canon.fullTwist_apply_two]
  have hwall : ∀ p, p ∉ c '' twistWall → Φ p ∉ A '' twistWall := by
    rintro p hp ⟨x, hx, e⟩
    exact hp ⟨x, hx, hΦi ((hΦc x ⟨hx.1.le, hx.2⟩).trans e)⟩
  have htw : ∀ p, chartTwist c (-ε) p = Θ' 1 (chartTwist A (-ε) (Φ p)) := fun p => by
    by_cases hp : p ∈ c '' twistCylinder
    · obtain ⟨x, hx, rfl⟩ := hp
      rw [chartTwist_apply hWc hinj _ (hWc hx), hΦc x hx,
        chartTwist_apply (subset_univ _) hA.injOn _ (mem_univ _),
        ← hΦc _ ((hcyl x).2 hx), (hinv 1 _).1]
    · rw [chartTwist_of_notMem _ hp, chartTwist_of_notMem _ fun ⟨x, hx, e⟩ =>
        hp ⟨x, hx, hΦi ((hΦc x hx).trans e)⟩, (hinv 1 _).1]
  have hval : ∀ p, Φ (chartTwist c (-ε) p) = chartTwist A (-ε) (Φ p) := fun p => by
    rw [htw]; exact (hinv 1 _).2
  have hder : ∀ p, p ∉ c '' twistWall → ∀ v, fderiv ℝ Φ (chartTwist c (-ε) p)
      (fderiv ℝ (chartTwist c (-ε)) p v) =
      fderiv ℝ (chartTwist A (-ε)) (Φ p) (fderiv ℝ Φ p v) := fun p hp v => by
    have hΦd : Differentiable ℝ Φ := (hΘ.contDiff 1).differentiable (by simp)
    have hA' : DifferentiableAt ℝ (chartTwist A (-ε)) (Φ p) := by
      have h := hwall p hp
      rw [image_cylinderChart_twistWall hr0 hd0] at h
      rw [chartTwist_cylinderChart hr0 hd0]
      exact (contDiffAt_ringTwist hd0 _ h).differentiableAt (by simp)
    have hC' : DifferentiableAt ℝ (chartTwist c (-ε)) p := by
      rw [funext htw]
      exact ((hΘ'.contDiff 1).differentiable (by simp) _).comp p (hA'.comp p (hΦd p))
    have e := congrArg (fun g => fderiv ℝ g p v) (funext hval)
    rwa [show (fun x => Φ (chartTwist c (-ε) x)) = Φ ∘ chartTwist c (-ε) from rfl,
      show (fun x => chartTwist A (-ε) (Φ x)) = chartTwist A (-ε) ∘ Φ from rfl,
      fderiv_comp p (hΦd _) hC', fderiv_comp p hA' (hΦd p)] at e
  refine ⟨hS₁.image, hS₁'.image, j, ε, x₀, r, z₀, d, hiso₀.trans hiso₁, hiso₁',
    ⟨hε, ⟨hr0, hr1, hd0⟩, ?_, fun t => ?_, fun t => ?_, ?_, fun i t ht => ?_,
      fun l t => ?_⟩⟩
  · show r < x₀ ∧ x₀ + r < S₀.width ∧ d < z₀ ∧ z₀ + d < S₀.height
    rw [hsw₀.1, hsw₀.2]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · show Φ (S₀.circle j t) = _
    rw [show S₀.circle j t = S.circle j t by rw [hS₀]; rfl, hcurve, hΦc _ ⟨by
      simp [horizontalCircle, cos_sq_add_sin_sq], by simp [horizontalCircle]⟩]
    simp [A, cylinderChart, ringPoint, horizontalCircle]
  · show fderiv ℝ Φ (S₀.circle j t) (S₀.circleFrame j t) = _
    rw [show S₀.circle j t = S.circle j t by rw [hS₀]; rfl, hS₀c, hcurve]
    simp only [hCdef, if_pos, hF1]
    have he : (fun x => Φ (c x)) =ᶠ[𝓝 (horizontalCircle t)] A :=
      eventually_nhdsSet_iff_forall.1 hΘA _ ⟨by simp [horizontalCircle, cos_sq_add_sin_sq],
        by simp [horizontalCircle]⟩
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _
      ((hΘ.contDiff 1).differentiable (by simp) _) (hcd _ (hmem t)),
      show Φ ∘ c = fun x => Φ (c x) from rfl, he.fderiv_eq]
    have hl := ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
      (x := horizontalCircle t)).const_smul r).const_add x₀).prodMk
      ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
        (x := horizontalCircle t)).const_smul r).prodMk
        ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
          (x := horizontalCircle t)).const_smul d).const_add z₀))
    rw [show fderiv ℝ A (horizontalCircle t) = _ from hl.fderiv]
    simp [turningField, ringField, mul_assoc]
  · show S'.width = S₀.width ∧ S'.height = S₀.height
    rw [hsw₀.1, hsw₀.2]
    exact ⟨hsw, hsh⟩
  · obtain ⟨h1, h2, h3⟩ := harc i t ht
    rw [← image_cylinderChart_twistWall hr0 hd0, ← chartTwist_cylinderChart hr0 hd0]
    show Φ (S₀.arc i t) ∉ _ ∧ Φ (S'.arc i t) = chartTwist A (-ε) (Φ (S₀.arc i t)) ∧
      fderiv ℝ Φ (S'.arc i t) (S'.arcFrame i t) =
        fderiv ℝ (chartTwist A (-ε)) (Φ (S₀.arc i t))
          (fderiv ℝ Φ (S₀.arc i t) (S₀.arcFrame i t))
    rw [show S₀.arc i t = S.arc i t by rw [hS₀]; rfl, hS₀a, h2, h3]
    exact ⟨hwall _ h1, hval _, hder _ h1 _⟩
  · obtain ⟨h1, h2, h3⟩ := hcir l t
    rw [← image_cylinderChart_twistWall hr0 hd0, ← chartTwist_cylinderChart hr0 hd0]
    show Φ (S₀.circle _ t) ∉ _ ∧ Φ (S'.circle l t) = chartTwist A (-ε) (Φ (S₀.circle _ t)) ∧
      fderiv ℝ Φ (S'.circle l t) (S'.circleFrame l t) =
        fderiv ℝ (chartTwist A (-ε)) (Φ (S₀.circle _ t))
          (fderiv ℝ Φ (S₀.circle _ t) (S₀.circleFrame (j.succAbove l) t))
    rw [show S₀.circle (j.succAbove l) t = S.circle (j.succAbove l) t by rw [hS₀]; rfl, hS₀c,
      show C (j.succAbove l) 1 t = S.circleFrame (j.succAbove l) t from
        if_neg (Fin.succAbove_ne j l), h2, h3]
    exact ⟨hwall _ h1, hval _, hder _ h1 _⟩

end FiniteTypeFoundations.RelativeKirby

end
