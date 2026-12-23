/-
Surgery on the Y-tree turns the three loops through its disk-leaves into Borromean rings, which
are not equivalent to the three loops.
-/
import Canon.Lemmas.Clasper.NodeBorromean
import Canon.Lemmas.Clasper.YTreeLinking
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Knot.CurveFamily

/-!
# Surgery on the Y-tree gives Borromean rings

The surgery map of the Y-tree carries the loop through the `d`-th disk-leaf to a knot in the zone
of the clasp at slot `d`, and this knot moves by an isotopy in the zone to the core at the node
in slot `d`.  So the result of the surgery is equivalent to the link of the three cores at the
node.  In that link the first component does not shrink in the complement of the other two,
while the first of the three loops does.  So the two links are not equivalent.

## Main definitions and results

* `Clasper.nodeRings`: the link of the three cores at a node.
* `Clasper.equivalent_nodeRings_of_eq`: a link with the parametrisations of the surgery result of
  the Y-tree is equivalent to it.
* `Clasper.not_equivalent_nodeRings_yLoops`: it is not equivalent to the three loops.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Clasper

/-- The rotation to a slot preserves non-zero velocities. -/
theorem deriv_slotRot_comp_ne_zero (k : Fin 3) {g : ℝ → ℝ × ℂ} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) (h : deriv g t ≠ 0) :
    deriv (fun s => slotRot k (g s)) t ≠ 0 := by
  have h2 : HasDerivAt (fun s => (g s).1) (deriv g t).1 t :=
    (hasFDerivAt_fst (p := g t)).comp_hasDerivAt t hg.hasDerivAt
  have h3 : HasDerivAt (fun s => (g s).2) (deriv g t).2 t :=
    (hasFDerivAt_snd (p := g t)).comp_hasDerivAt t hg.hasDerivAt
  have h1 : HasDerivAt (fun s => slotRot k (g s)) (slotRot k (deriv g t)) t :=
    h2.prodMk (h3.const_mul (slotDir k))
  rw [h1.deriv]
  intro h0
  refine h (slotRot_injective k (h0.trans ?_))
  simp [slotRot, Prod.ext_iff]

/-- Along the homotopy `loopHomotopy` the velocity does not vanish. -/
theorem deriv_loopHomotopy_ne_zero {b ρ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hρ : 0 < ρ) (t : ℝ) :
    deriv (loopHomotopy b ρ) t ≠ 0 := by
  have hX : HasDerivAt (fun t => (1 - b) * (2 * Real.sin t) + b * (ρ * Real.sin t))
      (((1 - b) * 2 + b * ρ) * Real.cos t) t := by
    refine ((((Real.hasDerivAt_sin t).const_mul 2).const_mul (1 - b)).add
      (((Real.hasDerivAt_sin t).const_mul ρ).const_mul b)).congr_deriv ?_
    ring
  have he : HasDerivAt (fun t => expNegInvGlue (1 / 2 - Real.cos t))
      (deriv expNegInvGlue (1 / 2 - Real.cos t) * Real.sin t) t := by
    have h1 : HasDerivAt (fun t : ℝ => 1 / 2 - Real.cos t) (Real.sin t) t := by
      exact ((Real.hasDerivAt_cos t).const_sub (1 / 2)).congr_deriv (neg_neg _)
    exact HasDerivAt.comp (h := fun t : ℝ => 1 / 2 - Real.cos t) (h₂ := expNegInvGlue) t
      ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt h1
  have hZ : HasDerivAt
      (fun t => -1 + (1 - b) * (1 - 10 * expNegInvGlue (1 / 2 - Real.cos t)) +
        b * (ρ * Real.cos t))
      (-((1 - b) * (10 * deriv expNegInvGlue (1 / 2 - Real.cos t)) + b * ρ) * Real.sin t) t := by
    refine (((((he.const_mul 10).const_sub 1).const_mul (1 - b)).const_add (-1)).add
      (((Real.hasDerivAt_cos t).const_mul ρ).const_mul b)).congr_deriv ?_
    ring
  have hA : 0 < (1 - b) * 2 + b * ρ := by
    rcases eq_or_lt_of_le hb0 with h | h
    · rw [← h]
      norm_num
    · have := mul_pos h hρ
      linarith
  have hfun : loopHomotopy b ρ = fun t =>
      ((1 - b) * (2 * Real.sin t) + b * (ρ * Real.sin t),
        ((-1 + (1 - b) * (1 - 10 * expNegInvGlue (1 / 2 - Real.cos t)) +
          b * (ρ * Real.cos t) : ℝ) : ℂ)) := rfl
  rw [hfun, (hX.prodMk hZ.ofReal_comp).deriv]
  intro h0
  rw [Prod.mk_eq_zero, Complex.ofReal_eq_zero] at h0
  have hc : Real.cos t = 0 := (mul_eq_zero.1 h0.1).resolve_left hA.ne'
  have hs : Real.sin t ≠ 0 := fun hs => by
    have := Real.sin_sq_add_cos_sq t
    rw [hs, hc] at this
    norm_num at this
  have hd : 0 < deriv expNegInvGlue (1 / 2 - Real.cos t) := by
    rw [hc, sub_zero]
    exact lt_of_le_of_ne (expNegInvGlue.monotone.deriv_nonneg)
      deriv_expNegInvGlue_half_ne_zero.symm
  have h3 : 0 < (1 - b) * (10 * deriv expNegInvGlue (1 / 2 - Real.cos t)) + b * ρ := by
    rcases eq_or_lt_of_le hb0 with h | h
    · rw [← h]
      linarith
    · have := mul_nonneg (sub_nonneg.2 hb1) (le_of_lt hd)
      have := mul_pos h hρ
      nlinarith
  rcases mul_eq_zero.1 h0.2 with h4 | h4
  · linarith
  · exact hs h4

/-- Along the homotopy `loopHomotopy` the loop is injective up to its period. -/
theorem exists_int_of_loopHomotopy_eq {b ρ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hρ : 0 < ρ)
    {s t : ℝ} (h : loopHomotopy b ρ s = loopHomotopy b ρ t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rcases eq_or_lt_of_le hb0 with hb | hb
  · rw [← hb, loopHomotopy_zero, loopHomotopy_zero] at h
    exact exists_int_of_leafLoop_eq h
  have h1 : Real.sin s = Real.sin t := by
    have h1 := congrArg Prod.fst h
    rw [loopHomotopy_fst, loopHomotopy_fst] at h1
    have hA : 0 < (1 - b) * 2 + b * ρ := by nlinarith [mul_pos hb hρ]
    refine mul_left_cancel₀ hA.ne' ?_
    linear_combination h1
  have h2 : Real.cos s = Real.cos t := by
    have h2 := congrArg (fun p : ℝ × ℂ => p.2.re) h
    simp only [loopHomotopy_snd_re] at h2
    have key : ∀ x y : ℝ, Real.cos x < Real.cos y →
        -1 + (1 - b) * (1 - 10 * expNegInvGlue (1 / 2 - Real.cos x)) + b * (ρ * Real.cos x) <
        -1 + (1 - b) * (1 - 10 * expNegInvGlue (1 / 2 - Real.cos y)) + b * (ρ * Real.cos y) := by
      intro x y hxy
      have hm : expNegInvGlue (1 / 2 - Real.cos y) ≤ expNegInvGlue (1 / 2 - Real.cos x) :=
        expNegInvGlue.monotone (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.2 hb1),
        mul_lt_mul_of_pos_left hxy (mul_pos hb hρ)]
    rcases lt_trichotomy (Real.cos s) (Real.cos t) with hlt | heq | hlt
    · exact absurd h2 (key s t hlt).ne
    · exact heq
    · exact absurd h2 (key t s hlt).ne'
  have h3 : ((s : Real.Angle)) = (t : Real.Angle) := Real.Angle.cos_sin_inj h2 h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h3
  exact ⟨k, by rw [hk]; ring⟩

/-- The family `claspLoopFamily`, run by the smooth step, is smooth. -/
theorem contDiff_top_claspLoopFamily :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => claspLoopFamily (Real.smoothTransition p.1) p.2 := by
  have hin : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      stdFlip false (loopHomotopy (Real.smoothTransition p.1) (1 / 8000) p.2) :=
    contDiff_stdFlip_false.comp (contDiff_loopHomotopy contDiff_smoothTransition_fst _)
  exact contDiff_iff_contDiffAt.2 fun p =>
    (smoothPosAt_claspSurgery (stdFlip_loopHomotopy_notMem_claspCores
      (ρ := 1 / 8000) (Real.smoothTransition.nonneg p.1) (Real.smoothTransition.le_one p.1)
      (by norm_num) (by norm_num) p.2)).1.comp (g := claspSurgery)
      (f := fun p : ℝ × ℝ => stdFlip false
        (loopHomotopy (Real.smoothTransition p.1) (1 / 8000) p.2)) p hin.contDiffAt

/-- The velocity of the family `claspLoopFamily` does not vanish. -/
theorem deriv_claspLoopFamily_ne_zero {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (t : ℝ) :
    deriv (claspLoopFamily b) t ≠ 0 := by
  have hl : DifferentiableAt ℝ (loopHomotopy b (1 / 8000)) t :=
    ((contDiff_loopHomotopy (b := fun _ => b) contDiff_const (1 / 8000)).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable (by simp) t
  have h1 : HasDerivAt (fun s => stdFlip false (loopHomotopy b (1 / 8000) s))
      ((deriv (loopHomotopy b (1 / 8000)) t).1, -(deriv (loopHomotopy b (1 / 8000)) t).2) t := by
    have h2 : HasDerivAt (fun s => (loopHomotopy b (1 / 8000) s).1)
        (deriv (loopHomotopy b (1 / 8000)) t).1 t :=
      (hasFDerivAt_fst (p := loopHomotopy b (1 / 8000) t)).comp_hasDerivAt t hl.hasDerivAt
    have h3 : HasDerivAt (fun s => (loopHomotopy b (1 / 8000) s).2)
        (deriv (loopHomotopy b (1 / 8000)) t).2 t :=
      (hasFDerivAt_snd (p := loopHomotopy b (1 / 8000) t)).comp_hasDerivAt t hl.hasDerivAt
    have h := h2.prodMk (h3.const_sub (26 / 5 : ℂ))
    have e : (fun s => stdFlip false (loopHomotopy b (1 / 8000) s)) = fun s =>
        ((loopHomotopy b (1 / 8000) s).1, (26 / 5 : ℂ) - (loopHomotopy b (1 / 8000) s).2) :=
      funext fun s => stdFlip_false_apply _
    rw [e]
    exact h
  have hq := stdFlip_loopHomotopy_notMem_claspCores (ρ := 1 / 8000) hb0 hb1 (by norm_num)
    (by norm_num) t
  obtain ⟨hc, hdet⟩ := smoothPosAt_claspSurgery hq
  have h2 := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : deriv (claspLoopFamily b) t = _ := h2.deriv
  rw [h3]
  intro h0
  refine deriv_loopHomotopy_ne_zero hb0 hb1 (ρ := 1 / 8000) (by norm_num) t ?_
  have h4 := (LinearMap.equivOfDetNeZero (fderiv ℝ claspSurgery
    (stdFlip false (loopHomotopy b (1 / 8000) t)) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) hdet.ne').injective
    (h0.trans (map_zero _).symm)
  have h5 := congrArg Prod.fst h4
  have h6 := congrArg Prod.snd h4
  simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h5 h6
  exact Prod.ext h5 h6

/-- A parallel of the core is a smooth curve. -/
theorem contDiff_claspParallel_const (c : ℝ) : ContDiff ℝ ∞ (claspParallel c) :=
  contDiff_stdTube.comp ((contDiff_id.add contDiff_const).prodMk contDiff_const)

/-- The velocity of a parallel of the core does not vanish. -/
theorem deriv_claspParallel_ne_zero {c : ℝ} (hc : -40 < c) (t : ℝ) :
    deriv (claspParallel c) t ≠ 0 := by
  have hd : DifferentiableAt ℝ (claspParallel c) t :=
    (contDiff_claspParallel_const c).differentiable (by simp) t
  have h2 : HasDerivAt (fun s => (claspParallel c s).2)
      (((2 + (c : ℂ).re / 20 : ℝ) : ℂ) *
        (Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I) * (1 * Complex.I))) t := by
    have h : HasDerivAt (fun s : ℝ => ((s + Real.pi : ℝ) : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).add_const Real.pi).ofReal_comp
    have h3 := (((h.mul_const Complex.I).cexp.const_mul
      ((2 + (c : ℂ).re / 20 : ℝ) : ℂ))).const_add (1 : ℂ)
    exact h3
  intro h0
  have h3 : HasDerivAt (fun s => (claspParallel c s).2) (deriv (claspParallel c) t).2 t :=
    (hasFDerivAt_snd (p := claspParallel c t)).comp_hasDerivAt t hd.hasDerivAt
  rw [h0] at h3
  have h4 := h2.unique h3
  rw [Prod.snd_zero, mul_eq_zero] at h4
  rcases h4 with h4 | h4
  · rw [Complex.ofReal_eq_zero, Complex.ofReal_re] at h4
    linarith
  · simp [Complex.exp_ne_zero] at h4

/-- Two points of the parallels at one value in `[0, 2]` of the disc coordinate at the three
slots of a node are the same point of the same parallel. -/
theorem slotRot_claspParallel_inj {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 2) {i j : Fin 3} {s t : ℝ}
    (h : slotRot i (claspParallel c s) = slotRot j (claspParallel c t)) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hn : ‖(c : ℂ)‖ ≤ 2 := by rwa [Complex.norm_real, Real.norm_of_nonneg hc0]
  have hij : i = j := by_contra fun hne => slotRot_stdTube_ne_of_ne hne _ _ hn hn h
  subst hij
  refine ⟨rfl, ?_⟩
  obtain ⟨-, m, hm⟩ := exists_int_of_stdTube_eq (by rw [Complex.ofReal_re]; linarith)
    (by rw [Complex.ofReal_re]; linarith) (slotRot_injective i h)
  exact ⟨-m, by push_cast; linarith⟩

/-- The link of the parallels at the value `c` of the disc coordinate at the three slots of a
node. -/
def parallelRings (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 2) :
    Knot.Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) 3 :=
  Knot.Link.ofContDiff (fun k t => slotRot k (claspParallel c t))
    (fun k => (contDiff_slotRot k).comp (contDiff_claspParallel_const c))
    (fun k t => congrArg (slotRot k) (claspParallel_periodic c t))
    (fun k t => deriv_slotRot_comp_ne_zero k
      ((contDiff_claspParallel_const c).differentiable (by simp) t)
      (deriv_claspParallel_ne_zero (by linarith) t))
    fun i j s t h => slotRot_claspParallel_inj hc0 hc h

/-- The link of the three cores at a node of the standard model: Borromean rings. -/
def nodeRings : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3 :=
  Link.ofLink (parallelRings 0 le_rfl (by norm_num))

/-- The components of the link of the cores at a node. -/
theorem nodeRings_toFun (k : Fin 3) (t : ℝ) :
    nodeRings.toFun k t = slotRot k (stdTube (t + Real.pi, 0)) := by
  show slotRot k (claspParallel 0 t) = _
  rw [claspParallel, Complex.ofReal_zero]

/-- **The result of surgery on the Y-tree is the Borromean rings**: a link whose components are
the images of the three loops under the surgery maps of the clasps is equivalent to the link of
the three cores at the node. -/
theorem equivalent_nodeRings_of_eq
    {γ : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3}
    (h : ∀ k s, γ.toFun k s = slotRot k (claspSurgery (stdFlip false (leafLoop s)))) :
    γ.Equivalent nodeRings := by
  refine Link.equivalent_iff_isotopic_toLink.2 ?_
  have hσ : ∀ u, 0 ≤ Real.smoothTransition u ∧ Real.smoothTransition u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have s1 : γ.toLink.IsotopicB (parallelRings (1 / 80) (by norm_num) (by norm_num)) := by
    refine Knot.Link.isotopic_of_curveFamily _ _
      (fun u k t => slotRot k (claspLoopFamily (Real.smoothTransition u) t))
      (fun k => (contDiff_slotRot k).comp contDiff_top_claspLoopFamily)
      (fun u _ k t => congrArg (slotRot k) (claspLoopFamily_periodic _ t))
      (fun u _ k t => deriv_slotRot_comp_ne_zero k ?_
        (deriv_claspLoopFamily_ne_zero (hσ u).1 (hσ u).2 t))
      (fun u _ i j s t he => ?_) (fun k t => ?_) fun k t => ?_
    · exact (contDiff_top_claspLoopFamily.comp
        ((contDiff_const (c := u)).prodMk contDiff_id)).differentiable (by simp) t
    · have hij : i = j := by_contra fun hne => slotRot_claspZone_ne hne
        (claspLoopFamily_mem_claspZone (hσ u).1 (hσ u).2 s)
        (claspLoopFamily_mem_claspZone (hσ u).1 (hσ u).2 t) he
      subst hij
      refine ⟨rfl, exists_int_of_loopHomotopy_eq (hσ u).1 (hσ u).2 (ρ := 1 / 8000) (by norm_num)
        ((Function.Involutive.injective stdFlip_false_involutive) (injOn_claspSurgery ?_ ?_ (slotRot_injective i he)))⟩
      · exact stdFlip_loopHomotopy_notMem_claspCores (hσ u).1 (hσ u).2 (by norm_num)
          (by norm_num) s
      · exact stdFlip_loopHomotopy_notMem_claspCores (hσ u).1 (hσ u).2 (by norm_num)
          (by norm_num) t
    · show slotRot k (claspLoopFamily (Real.smoothTransition 0) t) = γ.toFun k t
      rw [Real.smoothTransition.zero, claspLoopFamily_zero, h]
    · show slotRot k (claspLoopFamily (Real.smoothTransition 1) t) = _
      rw [Real.smoothTransition.one, claspLoopFamily_one]
      rfl
  refine s1.trans ?_
  refine Knot.Link.isotopic_of_curveFamily _ _
    (fun u k t => slotRot k (claspParallel ((1 - Real.smoothTransition u) / 80) t))
    (fun k => (contDiff_slotRot k).comp (contDiff_claspParallel
      (c := fun p => (1 - Real.smoothTransition p.1) / 80)
      ((contDiff_const.sub contDiff_smoothTransition_fst).div_const _)))
    (fun u _ k t => congrArg (slotRot k) (claspParallel_periodic _ t))
    (fun u _ k t => deriv_slotRot_comp_ne_zero k ?_
      (deriv_claspParallel_ne_zero (by linarith [(hσ u).2]) t))
    (fun u _ i j s t he => slotRot_claspParallel_inj (by linarith [(hσ u).2])
      (by linarith [(hσ u).1]) he)
    (fun k t => ?_) fun k t => ?_
  · exact (contDiff_claspParallel_const _).differentiable (by simp) t
  · show slotRot k (claspParallel ((1 - Real.smoothTransition 0) / 80) t) = _
    rw [Real.smoothTransition.zero, sub_zero]
    rfl
  · show slotRot k (claspParallel ((1 - Real.smoothTransition 1) / 80) t) = _
    rw [Real.smoothTransition.one, sub_self, zero_div]
    rfl

/-- The first of the three loops shrinks to a point without meeting the other two. -/
theorem yLoop_shrink {d : Fin 3} (hd : d ≠ 0) (u s t : ℝ) :
    (1 - u) • yLoop 0 s + u • ((0, 10) : ℝ × ℂ) ≠ yLoop d t := by
  intro h
  rw [yLoop_eq, yLoop_eq] at h
  have h2 : slotDir 0 * (((1 - u) * yLoopRadius s + u * 10 : ℝ) : ℂ) =
      slotDir d * (yLoopRadius t : ℂ) := by
    have := congrArg Prod.snd h
    simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul, slotDir_zero, one_mul] at this
    rw [slotDir_zero, one_mul, ← this]
    push_cast
    ring
  have h3 := (re_eq_of_slotDir_mul_eq hd.symm h2).2 (Complex.ofReal_im _)
  have := le_yLoopRadius t
  linarith

/-- **Borromean rings are not three loops**: the link of the three cores at a node is not
equivalent to a link with the three loops through the disk-leaves of the Y-tree as components. -/
theorem not_equivalent_nodeRings_yLoops
    {γ : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3}
    (hγ : ∀ d s, γ.toFun d s = yLoop d s) : ¬ nodeRings.Equivalent γ := by
  rintro ⟨ψ, -, -, -, -, hc⟩
  obtain ⟨φ, hφ, hψ⟩ := hc 0
  -- the shrinking of the first loop, carried back by the ambient diffeomorphism
  refine not_exists_shrinking_core Real.pi
    ⟨fun p => (ψ 1).symm ((1 - p.1) • yLoop 0 (φ.symm p.2) + p.1 • ((0, 10) : ℝ × ℂ)),
      ?_, ?_, ?_, ?_, ?_⟩
  · exact (ψ 1).symm.continuous.comp (((continuous_const.sub continuous_fst).smul
      ((contDiff_yLoop 0).continuous.comp (φ.symm.continuous.comp continuous_snd))).add
      (continuous_fst.smul continuous_const))
  · intro u t
    have e : φ.symm (t + 2 * Real.pi) = φ.symm t + 2 * Real.pi := by
      refine φ.injective ?_
      show φ (φ.symm (t + 2 * Real.pi)) = φ (φ.symm t + 2 * Real.pi)
      rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply]
    show (ψ 1).symm ((1 - u) • yLoop 0 (φ.symm (t + 2 * Real.pi)) + _) = _
    rw [e, yLoop_periodic 0 _]
  · intro u _ t
    have key : ∀ d : Fin 3, d ≠ 0 → ∀ r : ℝ, slotRot d (stdTube (r, 0)) ≠
        (ψ 1).symm ((1 - u) • yLoop 0 (φ.symm t) + u • ((0, 10) : ℝ × ℂ)) := by
      intro d hd r heq
      obtain ⟨φd, -, hψd⟩ := hc d
      have e1 := congrArg (ψ 1) heq
      rw [(ψ 1).apply_symm_apply, show r = φd (φd.symm (r - Real.pi)) + Real.pi by
        rw [φd.apply_symm_apply]; ring, ← nodeRings_toFun, ← hψd, hγ] at e1
      exact yLoop_shrink hd u _ _ e1.symm
    constructor <;>
    · intro h0
      obtain ⟨r, hr⟩ := (wallLevel_false_eq_zero_iff _ _).1 h0
      exact key _ (by decide) r hr
  · intro t
    show (ψ 1).symm ((1 - (0 : ℝ)) • yLoop 0 (φ.symm t) + (0 : ℝ) • _) = _
    rw [sub_zero, one_smul, zero_smul, add_zero, ← hγ, hψ, (ψ 1).symm_apply_apply,
      φ.apply_symm_apply, nodeRings_toFun, slotRot_zero]
  · intro t
    show (ψ 1).symm ((1 - (1 : ℝ)) • yLoop 0 (φ.symm t) + (1 : ℝ) • _) =
      (ψ 1).symm ((1 - (1 : ℝ)) • yLoop 0 (φ.symm 0) + (1 : ℝ) • _)
    simp

end Clasper
