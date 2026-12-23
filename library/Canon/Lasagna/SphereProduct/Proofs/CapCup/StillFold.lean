/-
A fold over a segment at rest is a death followed by a birth.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Arches
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Targets
import Canon.Lemmas.Lasagna.Twist.Base.Rescale

/-!
# Folds at rest

A fold caps a pair of parallels off by an annulus over an arc between them and bears it anew by
another one.  Over the straight segment between neighbouring parallels the annuli are drawn by
arches, once the radii between `1/2` and `1` are changed to those of a picture of depth `2`, so the
fold has the map of the death followed by the birth.

## Main results

* `FoamCat.KirbyColour.exists_levelChange`: the change of the radii.
* `FoamCat.KirbyColour.isArch_foldArch`: the annuli of a fold are arches.
* `FoamCat.KirbyColour.totalMap_fold`: the map of a fold at rest.
* `FoamCat.KirbyColour.targetMap_comp_capCup`: a death followed by a birth at a target.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)
open Lasagna.Shape

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {j : ℕ}

/-- **Levels as functions of the radii between `1/2` and `1`**: a change of the radius takes the
radii of the levels of a picture of depth `2` to those. -/
theorem exists_levelChange : ∃ (Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (κ l : ℝ → ℝ), Lasagna.IsRadialChange (1 / 4) (1 / 2) Θ κ ∧
      (∀ ρ, 0 < ρ → ContDiffAt ℝ ∞ l ρ) ∧ (∀ ρ ∈ Icc (1 / 2 : ℝ) 1, 0 < deriv l ρ) ∧
      l (1 / 2) = 0 ∧ l 1 = 2 ∧
      ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, l ρ ∈ Icc (0 : ℝ) 2 ∧ κ (levelRadius 2 (l ρ)) = ρ := by
  obtain ⟨Θ, Θ', κ, κ', h, h', -, e, -⟩ := Lasagna.exists_isRadialChange (a := 1 / 2)
    (b := 1 / 4) (by norm_num) (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, 0 < κ ρ := fun ρ hρ => by
    linarith [(h.mapsTo hρ).1]
  have hne : ∀ ρ, 0 < ρ → κ ρ ≠ 0 := fun ρ hρ h0 => by
    have he : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
    have h1 := h.apply_smul ρ hρ.le _ he
    rw [h0, zero_smul, ← (h.apply_of_le 0 (by simp)).trans (smul_zero _)] at h1
    exact (smul_ne_zero hρ.ne' (norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)))
      ((h.supported.bijective 1).1 h1)
  have hL : ∀ {ρ x}, κ ρ = levelRadius 2 x → 2 + Real.log (κ ρ) / Real.log 2 = x :=
    fun {ρ x} h => by
      rw [h, levelRadius, Real.log_exp, mul_div_cancel_right₀ _ h2.ne']
      ring
  refine ⟨Θ', κ', fun ρ => 2 + Real.log (κ ρ) / Real.log 2, h', fun ρ hρ => ?_, fun ρ hρ => ?_, ?_,
    ?_, fun ρ hρ => ?_⟩
  · exact contDiffAt_const.add ((h.contDiff_radius.contDiffAt.log (hne ρ hρ)).div_const _)
  · have hd := (((h.contDiff_radius.differentiable (by simp) ρ).hasDerivAt.log
      (hpos ρ hρ).ne').div_const (Real.log 2)).const_add 2
    rw [hd.deriv]
    exact div_pos (div_pos (h.deriv_pos (by norm_num) (by norm_num) (by norm_num) ρ hρ)
      (hpos ρ hρ)) h2
  · exact hL (h.map_radius.trans levelRadius_two_zero.symm)
  · exact hL (h.map_one.trans (levelRadius_self 2).symm)
  · have hm := h.mapsTo hρ
    have hr : levelRadius 2 (2 + Real.log (κ ρ) / Real.log 2) = κ ρ := by
      rw [levelRadius, add_sub_cancel_left, div_mul_cancel₀ _ h2.ne', Real.exp_log (hpos ρ hρ)]
    refine ⟨⟨(levelRadius_strictMono 2).le_iff_le.1 ?_, (levelRadius_strictMono 2).le_iff_le.1 ?_⟩,
      by rw [hr, e ρ hρ]⟩
    · rw [levelRadius_two_zero, hr]
      exact hm.1
    · rw [levelRadius_self, hr]
      exact hm.2

/-- The radius of a fold is symmetric. -/
theorem foldRadius_one_sub (b : Bool) (u : ℝ) : foldRadius b (1 - u) = foldRadius b u := by
  rw [foldRadius_eq, foldRadius_eq, mul_sub, mul_one, Real.sin_pi_sub]

/-- The profiles of the annuli of a fold, by the level `l` of the radius. -/
def foldArch (l : ℝ → ℝ) (b : Bool) (w : ℝ) : ℝ :=
  if b then 2 - l (foldRadius false ((1 + w) / 2)) else l (foldRadius true ((1 + w) / 2))

/-- **The annuli of a fold are arches** over levels that grow with the radius. -/
theorem isArch_foldArch {l : ℝ → ℝ} (hl : ∀ ρ, 0 < ρ → ContDiffAt ℝ ∞ l ρ)
    (hd : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, 0 < deriv l ρ) (h0 : l (1 / 2) = 0) (h1 : l 1 = 2) :
    (∀ b, IsArch (foldArch l b)) ∧ 2 < foldArch l false 0 + foldArch l true 0 := by
  have hmono : StrictMonoOn l (Icc (1 / 2) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun ρ hρ => (hl ρ (by linarith [hρ.1])).continuousAt.continuousWithinAt)
    fun ρ hρ => hd ρ (interior_subset hρ)
  have hs : ∀ b, ContDiff ℝ ∞ fun w => foldRadius b ((1 + w) / 2) := fun b => by
    simp only [foldRadius_eq]
    exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul
      ((contDiff_const.add contDiff_id).div_const 2))))
  have hp : ∀ b u, 0 < foldRadius b u := fun b u => by
    have := Real.neg_one_le_sin (Real.pi * u)
    have := Real.sin_le_one (Real.pi * u)
    rw [foldRadius_eq]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith
  have hc : ∀ b, ContDiff ℝ ∞ fun w => l (foldRadius b ((1 + w) / 2)) := fun b =>
    contDiff_iff_contDiffAt.2 fun w => ContDiffAt.comp (f := fun w => foldRadius b ((1 + w) / 2)) w
      (hl _ (hp b _)) (hs b).contDiffAt
  have he : ∀ b w, foldRadius b ((1 + -w) / 2) = foldRadius b ((1 + w) / 2) := fun b w => by
    rw [← foldRadius_one_sub]
    ring_nf
  have hder : ∀ b w, HasDerivAt (fun w => l (foldRadius b ((1 + w) / 2)))
      (deriv l (foldRadius b ((1 + w) / 2)) * ((if b then -(1 / 4) else 1 / 8) *
        (Real.pi * Real.cos (Real.pi * ((1 + w) / 2))) * (1 / 2))) w := fun b w => by
    have h2 : HasDerivAt (fun w : ℝ => (1 + w) / 2) (1 / 2) w :=
      ((hasDerivAt_id w).const_add 1).div_const 2
    exact HasDerivAt.comp (h := fun w => foldRadius b ((1 + w) / 2)) w
      ((hl _ (hp b _)).differentiableAt (by simp)).hasDerivAt
      (HasDerivAt.comp (h := fun w : ℝ => (1 + w) / 2) w (hasDerivAt_foldRadius b _) h2)
  have hcos : ∀ w ∈ Ioc (0 : ℝ) 1, Real.pi * Real.cos (Real.pi * ((1 + w) / 2)) < 0 := fun w hw =>
    mul_neg_of_pos_of_neg Real.pi_pos (Real.cos_neg_of_pi_div_two_lt_of_lt
      (by nlinarith [Real.pi_pos, hw.1]) (by nlinarith [Real.pi_pos, hw.2]))
  have hm : ∀ b, ∀ w ∈ Ioc (0 : ℝ) 1, 0 < deriv l (foldRadius b ((1 + w) / 2)) := fun b w hw =>
    hd _ (foldLevel_mem_Icc (σ := Empty) (dir := Empty.elim) (fun a => a.elim) (.inr b)
      ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hend : ∀ b, foldRadius b 1 = if b then 1 else 1 / 2 := fun b => by
    rw [foldRadius_eq, mul_one, Real.sin_pi, mul_zero, add_zero]
  have hmid : foldRadius false (1 / 2) = 5 / 8 ∧ foldRadius true (1 / 2) = 3 / 4 := by
    simp only [foldRadius_eq, mul_one_div, Real.sin_pi_div_two]
    norm_num
  have hf : foldArch l true = fun w => 2 - l (foldRadius false ((1 + w) / 2)) := rfl
  have ht : foldArch l false = fun w => l (foldRadius true ((1 + w) / 2)) := rfl
  rw [Bool.forall_bool, hf, ht]
  refine ⟨⟨⟨hc true, fun w => by rw [he], ?_, ?_, fun w hw => ?_⟩,
    ⟨contDiff_const.sub (hc false), fun w => by rw [he], ?_, ?_, fun w hw => ?_⟩⟩, ?_⟩
  · rw [add_zero, hmid.2, ← h0]
    exact hmono (by norm_num) (by norm_num) (by norm_num)
  · rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, hend, if_pos rfl, h1]
  · rw [(hder true w).deriv]
    refine mul_pos (hm true w hw) ?_
    rw [if_pos rfl]
    linarith [hcos w hw]
  · rw [add_zero, hmid.1, sub_pos, ← h1]
    exact hmono (by norm_num) (by norm_num) (by norm_num)
  · rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, hend, if_neg (by simp), h0, sub_zero]
  · rw [((hder false w).const_sub 2).deriv, ← mul_neg]
    refine mul_pos (hm false w hw) ?_
    rw [if_neg (by simp)]
    linarith [hcos w hw]
  · have := hmono (a := 5 / 8) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    simp only [add_zero, hmid.1, hmid.2]
    linarith

/-- The segment between the new places, from the lower one. -/
theorem cupSegment_orient (j : ℕ) (t : ℝ) : cupSegment j (orient j t) =
    copyRadius j + (copyRadius (j + 1) - copyRadius j) * t := by
  have hp := parallelSign_posNumber j
  rcases posNumber_cases j with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at hp
  · rw [cupSegment, e, e', orient, hp.1]
    ring
  · have : parallelSign j = -1 := by rw [← e', hp.2]
    rw [cupSegment, e, e', orient, this]
    ring

theorem foldTime_orient (b : Bool) (j : ℕ) (u : ℝ) :
    foldTime b (orient j u) = orient j (foldTime b u) := by
  rcases parallelSign_eq_one_or j with t | t
  · simp [orient, t]
  · rw [show orient j u = 1 - u by rw [orient, t]; ring, foldTime_one_sub, orient, t]
    ring

/-- **Parallels beside a pair at rest** are a motion with a moving arc. -/
theorem isBornMotion_rest (i : Fin n) (j : ℕ) :
    IsBornMotion (fun a : Parallel m => a.1) (fun a => parallelSign a.2)
      (fun a _ => (copyRadius (newNumber i j a) : ℂ)) i (fun _ t => (cupSegment j t : ℂ)) 0 := by
  have h := (isBornMotion_cup (i := i) (j := j) one_pos (isTarget_sortTarget m)).comp
    (by norm_num) (φ := fun _ => 1 / 2) contDiff_const fun _ _ => by norm_num
  have e : cupArcAt (halves m) i j 1 (1 / 2) = fun t => (cupSegment j t : ℂ) :=
    funext fun t => (cupArcAt_ends t).1
  simpa only [(cupPath_ends _).2.1, e] using h

theorem foldRadius_orient (b : Bool) (j : ℕ) (u : ℝ) :
    foldRadius b (orient j u) = foldRadius b u := by
  rcases parallelSign_eq_one_or j with t | t
  · simp [orient, t]
  · rw [show orient j u = 1 - u by rw [orient, t]; ring, foldRadius_one_sub]

/-- The places along the arches are those of the annuli of a fold. -/
theorem archPlace_arcParam (j : ℕ) (u : ℝ) :
    archPlace j (arcParam j u) = cupSegment j (foldTime true u) ∧
      archPlace j (arcParam j (1 - u)) = cupSegment j (foldTime false u) := by
  have h : ∀ v, archPlace j (arcParam j v) = cupSegment j (foldTime false (1 - v)) := fun v => by
    rw [archPlace, ← cupSegment_orient, arcParam, add_sub_cancel,
      mul_div_cancel_left₀ _ two_ne_zero, ← foldTime_orient, orient_succ, orient_orient]
  refine ⟨?_, by rw [h, sub_sub_cancel]⟩
  rw [h, foldTime, foldTime]
  norm_num
  ring_nf

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {R : Type} [CommRing R] {N : ℕ}
  {A : Lasagna.Theory.{0} R N} {T : Knot.Tube L}

/-- The points of a picture with changed radii. -/
theorem mem_image_carrier_planarShape {κ : Type} {comp : κ → Fin n} {c : κ → ℝ → ℝ × ℝ}
    {a b d : ℝ} {Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {k : ℝ → ℝ}
    (h : Lasagna.IsRadialChange a b Θ k) {y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ Θ 1 '' carrier T.toSphere (planarShape d comp c) ↔
      ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, ∃ t : ℝ, y = Lasagna.shellMap T.toSphere (comp α)
        (k (levelRadius d (c α u).1), t, ((c α u).2 : ℂ)) := by
  have e : ∀ α u (t : ℝ), Θ 1 (Lasagna.shellMap T.toSphere (comp α)
      ((stripCurve (radialCurve d (c α)) 0 u).1, t, (stripCurve (radialCurve d (c α)) 0 u).2)) =
      Lasagna.shellMap T.toSphere (comp α) (k (levelRadius d (c α u).1), t, ((c α u).2 : ℂ)) :=
    fun α u t => by
      refine (h.apply_smul _ (levelRadius_pos _ _).le _
        (Lasagna.BraidShell.norm_chart _ _ _)).trans ?_
      simp [Lasagna.shellMap, stripCurve, radialCurve]
  constructor
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨α, u, hu, t, rfl⟩ := mem_carrier_ofCurves.1 hx
    exact ⟨α, u, hu, t, e α u t⟩
  · rintro ⟨α, u, hu, t, rfl⟩
    exact ⟨_, mem_carrier_ofCurves.2 ⟨α, u, hu, t, rfl⟩, e α u t⟩

/-- **The points of a fold over a segment at rest** are those of the death below the birth along
its arches. -/
theorem carrier_fold_rest {Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {k l : ℝ → ℝ} (h : Lasagna.IsRadialChange (1 / 4) (1 / 2) Θ k)
    (hk : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, l ρ ∈ Icc (0 : ℝ) 2 ∧ k (levelRadius 2 (l ρ)) = ρ) :
    Θ 1 '' carrier T.toSphere
        (planarShape 2 (twoPairComp (m := m) i i) (archCurve i j (foldArch l))) =
      carrier T.toSphere (ofCurves (pairComp (fun a : Parallel m => a.1) i)
        (foldCurve (fun a _ => (copyRadius (newNumber i j a) : ℂ)) (fun a => parallelSign a.2)
          (fun _ t => (cupSegment j t : ℂ)) fun _ => 0)) := by
  set C := foldCurve (fun (a : Parallel m) _ => (copyRadius (newNumber i j a) : ℂ))
    (fun a => parallelSign a.2) (fun _ t => (cupSegment j t : ℂ)) fun _ => 0 with hC
  have harc : ∀ b, ∀ u ∈ Icc (0 : ℝ) 1, C (.inr b) u =
      (k (levelRadius 2 (archCurve (m := m) i j (foldArch l) (.inr !b) u).1),
        ((archCurve (m := m) i j (foldArch l) (.inr !b) u).2 : ℂ)) := fun b u hu => by
    have hr := (hk _ (foldLevel_mem_Icc (σ := Empty) (dir := Empty.elim) (fun a => a.elim) (.inr b)
      hu)).2
    have hw : ∀ v, (1 + arcParam j v) / 2 = orient (j + 1) v := fun v => by
      rw [arcParam, add_sub_cancel, mul_div_cancel_left₀ _ two_ne_zero]
    cases b <;> apply Prod.ext
    · simp only [Bool.not_false, archCurve, flipCurve, riseCurve, foldArch, if_true, sub_sub_cancel,
        hw, foldRadius_orient, foldRadius_one_sub]
      exact hr.symm
    · simp [hC, foldCurve, foldPlace, archCurve, flipCurve, riseCurve, (archPlace_arcParam j u).2]
    · simp only [Bool.not_true, archCurve, riseCurve, foldArch, Bool.false_eq_true, if_false, hw,
        foldRadius_orient]
      exact hr.symm
    · simp [hC, foldCurve, foldPlace, archCurve, riseCurve, (archPlace_arcParam j u).1]
  have hpar : ∀ (a : Parallel m) u, C (.inl a) u =
      ((1 + orient a.2 u) / 2, (copyRadius (newNumber i j a) : ℂ)) := fun a u => by
    refine Prod.ext ?_ rfl
    simp only [hC, foldCurve, foldLevel, Sum.elim_inl, motionRadius, orient]
    ring
  have hstr : ∀ (a : Parallel m) u, archCurve i j (foldArch l) (.inl a) u =
      (2 * orient a.2 u, copyRadius (newNumber i j a)) := fun a u => by
    rw [← orient_congr (parallelSign_newNumber i j a)]
    rfl
  refine Set.ext fun y => ?_
  rw [mem_image_carrier_planarShape h, mem_carrier_ofCurves]
  constructor
  · rintro ⟨a | b, u, hu, t, rfl⟩
    · have hm := h.mapsTo (x := levelRadius 2 (2 * orient a.2 u)) (by
        rw [← levelRadius_two_zero, ← levelRadius_self 2]
        exact ⟨(levelRadius_strictMono 2).monotone (by linarith [(orient_mem a.2 hu).1]),
          (levelRadius_strictMono 2).monotone (by linarith [(orient_mem a.2 hu).2])⟩)
      refine ⟨.inl a, orient a.2 (2 * k (levelRadius 2 (2 * orient a.2 u)) - 1),
        orient_mem _ ⟨by linarith [hm.1], by linarith [hm.2]⟩, t, ?_⟩
      rw [hpar, hstr, orient_orient, add_sub_cancel, mul_div_cancel_left₀ _ two_ne_zero]
      rfl
    · refine ⟨.inr !b, u, hu, t, ?_⟩
      rw [harc _ u hu, Bool.not_not]
      cases b <;> rfl
  · rintro ⟨a | b, u, hu, t, rfl⟩
    · obtain ⟨hl, hr⟩ := hk ((1 + orient a.2 u) / 2)
        ⟨by linarith [(orient_mem a.2 hu).1], by linarith [(orient_mem a.2 hu).2]⟩
      refine ⟨.inl a, orient a.2 (l ((1 + orient a.2 u) / 2) / 2),
        orient_mem _ ⟨by linarith [hl.1], by linarith [hl.2]⟩, t, ?_⟩
      rw [hpar, hstr, orient_orient, mul_div_cancel₀ _ two_ne_zero, hr]
      rfl
    · refine ⟨.inr !b, u, hu, t, ?_⟩
      rw [harc b u hu]
      cases b <;> rfl

/-- **A fold over a segment at rest is a death followed by a birth**, if the theory ignores the
framings of links. -/
theorem totalMap_fold (hI : ∀ K : Lasagna.SphereLink, A.IgnoresFraming K) (hj : j ≤ m i)
    {W : Parallel m → ℝ → ℂ} {Γ : ℝ → ℝ → ℂ} {s : ℝ}
    (hW : ∀ a, W a s = (copyRadius (newNumber i j a) : ℂ))
    (hΓ : Γ s = fun t => (cupSegment j t : ℂ))
    (F : Lasagna.Diagram (fun _ : Unit => framedCable T (addPair m i))
      (framedCable T (addPair m i)))
    (hb : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (F.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hF : F.surface.carrier = carrier T.toSphere (ofCurves (pairComp (fun a : Parallel m => a.1) i)
      (foldCurve W (fun a => parallelSign a.2) Γ fun _ => s))) :
    A.totalMap F = birthMap A T hj rfl ∘ₗ deathMap A T hj rfl := by
  obtain ⟨Θ, κ, l, h, hl, hd, h0, h1, hκ⟩ := exists_levelChange
  obtain ⟨ha, hsep⟩ := isArch_foldArch hl hd h0 h1
  obtain ⟨hP, hmap⟩ := exists_isPlanar_arch A T hj ha hsep
  obtain ⟨D, hbD, hD⟩ := hP.exists_diagram T two_pos
  obtain ⟨D', Φ, hΦ, hb', hΦo, hball, hsph, hG⟩ := D.exists_carried_radialChange h (r := 1 / 4)
    (by norm_num) fun p _ => (hbD p).trans (by rw [levelRadius_two_zero])
  have hb2 : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D'.ball ()).toFun x = (1 / 2 : ℝ) • x := fun x hx => by rw [hb' x hx]; norm_num
  have e1 : A.totalMap D' = A.totalMap D :=
    A.totalMap_eq_of_carried D D' Φ hΦo hball (fun p hp => hsph ⟨p, hp⟩) (fun p hp => by
      rw [hbD, levelRadius_two_zero, hb2 p hp, hΦ, h.apply_of_le _ ?_, smul_smul]
      · norm_num
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [mem_closedBall_zero_iff.1 hp]) hG.1 hG.2.1 hG.2.2.1
  rw [← hmap, ← hP.map_eq A T two_pos D hbD hD, ← e1]
  refine A.totalMap_eq_of_foldPoints (T := T.toSphere) hI (isBornMotion_rest (m := m) i j)
    (isSchedule_const (x := 0) (by simp)) D' F hb2 hb ?_ (hF.trans ?_)
  · rw [← hG.1, hD.carrier_eq, image_congr fun x _ => hΦ x, carrier_fold_rest h hκ]
  · congr 2
    funext α u
    rcases α with a | b
    · simp [foldCurve, foldPlace, hW]
    · simp [foldCurve, foldPlace, hΓ]

/-- **A death followed by a birth at a target** is the cobordism `⌣ ∘ ⌢` of the last pair of the
sorted cable. -/
theorem targetMap_comp_capCup {F : Type} [Field F] {A : Lasagna.Theory.{0} F 2}
    {k : (Fin n → ℕ) × (Fin n → ℕ)} {f : Parallel m ≃ Lasagna.Strand k}
    (hI : ∀ K : Lasagna.SphereLink, A.IgnoresFraming K)
    (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q) (hj : j ≤ m i) (hf : IsTarget f)
    {E : Lasagna.Diagram (fun _ : Unit => Lasagna.cable T.toSphere (Lasagna.addPair k i))
      (Lasagna.cable T.toSphere (Lasagna.addPair k i))}
    (hE : StatementNotions.IsCapCup T.toSphere i E) :
    (targetMap T hfac ((isExtendedTarget_extendTarget hj f).isTarget hf)).toLinearMap ∘ₗ
        (birthMap A T hj rfl ∘ₗ deathMap A T hj rfl) =
      A.totalMap E ∘ₗ
        (targetMap T hfac ((isExtendedTarget_extendTarget hj f).isTarget hf)).toLinearMap := by
  obtain ⟨F, hb, hF⟩ := exists_stillFold T hj
  rw [← totalMap_fold (A := A) hI hj (W := fun a _ => (copyRadius (newNumber i j a) : ℂ))
    (Γ := fun _ t => (cupSegment j t : ℂ)) (s := 0) (fun _ => rfl) rfl F hb hF]
  exact targetMap_comp_fold hI hfac hj hf (W := fun a _ => (copyRadius (newNumber i j a) : ℂ))
    (Γ := fun _ t => (cupSegment j t : ℂ)) (s := 0) (fun _ => rfl) rfl hb hF hE

end FoamCat.KirbyColour

end
