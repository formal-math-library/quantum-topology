/-
The linking integrals of the cores of the standard solid tori of a graph clasper: the two cores
of an edge, two cores at a node, and a core with its parallel.
-/
import Canon.Lemmas.Clasper.ClaspLinking

/-!
# Linking integrals of the cores of the standard solid tori

The framed link associated with a graph clasper is given, in the standard model, by the solid
torus `Clasper.stdTube`, its images under the rotations `Clasper.slotRot k` to the three slots of
a node, and its image under the half turn `Clasper.stdFlip false` of the band.  This file
computes the Gauss linking integrals (`Clasper.modelLinking`, `4π` times the linking number) of
the cores of these solid tori.

## Main results

* `Clasper.modelLinking_stdTube_stdFlip`: the two cores of an edge, the core of `stdTube` and
  its image under the half turn of the band, have linking integral `-4π`; they form a Hopf link
  of linking number `-1`.
* `Clasper.modelLinking_slotRot_stdTube`: the cores at two distinct slots of a node have linking
  integral `0`.
* `Clasper.modelLinking_stdTube_parallel`: the core of `stdTube` and its parallel
  `t ↦ stdTube (t, c)`, `c > 0` real, have linking integral `0`: the framing of the core is the
  one of the flat surface.
* `Clasper.modelLinking_stdTube_meridian`: the core and a small meridian circle have linking
  integral `4π`.
* `Clasper.modelLinking_eq_zero_of_shrink`: two closed curves one of which shrinks to a point
  without meeting the other have linking integral `0`.

The linking integral is constant along families of pairs of disjoint closed curves
(`Clasper.modelLinking_eq_of_family`).  The second core of an edge is, in the coordinates
`Clasper.claspXi` around the first core, the circle `v = 4`, which moves to a small meridian
circle without meeting the first core.  At a node the core at a slot passes over the core at the
next slot, so it can be lifted off.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### Curves that can be pulled apart -/

/-- If the second of two closed curves of the model space shrinks to a point along straight lines
without meeting the first curve, then their linking integral vanishes. -/
theorem modelLinking_eq_zero_of_shrink {α β : ℝ → ℝ × ℂ} (hα : ContDiff ℝ 2 α)
    (hβ : ContDiff ℝ 2 β) (hpα : Function.Periodic α (2 * Real.pi))
    (hpβ : Function.Periodic β (2 * Real.pi)) (x : ℝ × ℂ)
    (hne : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ s t, α s ≠ (1 - a) • β t + a • x) :
    modelLinking α β = 0 := by
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    contDiff_smoothTransition_fst.of_le (by norm_cast)
  have key := modelLinking_eq_of_family (g₁ := fun _ s => α s)
    (g₂ := fun u t => (1 - Real.smoothTransition u) • β t + Real.smoothTransition u • x)
    (hα.comp contDiff_snd)
    (((contDiff_const.sub hσ).smul (hβ.comp contDiff_snd)).add (hσ.smul contDiff_const))
    (fun _ => hpα) (fun u t => by simp only [hpβ t])
    (fun u s t => hne _ (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u) s t)
    0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul,
    zero_smul, add_zero, sub_self, zero_add] at key
  rw [key]
  exact modelLinking_const_right _ _

/-- Running the second curve backwards changes the sign of the linking integral. -/
theorem modelLinking_comp_neg_right (α : ℝ → ℝ × ℂ) {β : ℝ → ℝ × ℂ}
    (hp : Function.Periodic β (2 * Real.pi)) :
    modelLinking α (fun t => β (-t)) = -modelLinking α β :=
  Knot.linkingIntegral_comp_neg_right _ (c₂ := fun t => modelToEuclidean (β t))
    fun t => congrArg modelToEuclidean (hp t)

/-! ### Two cores at a node -/

/-- The core of the standard solid torus is smooth. -/
theorem contDiff_stdTube_core : ContDiff ℝ ∞ fun s : ℝ => stdTube (s, 0) :=
  contDiff_stdTube.comp (contDiff_id.prodMk contDiff_const)

/-- The core of the standard solid torus has period `2π`. -/
theorem stdTube_core_periodic : Function.Periodic (fun s : ℝ => stdTube (s, 0)) (2 * Real.pi) :=
  fun s => stdTube_add_two_pi s 0

/-- The height of the core of the standard solid torus is at most `1/4` in absolute value. -/
theorem abs_stdTube_core_fst_le (s : ℝ) : |(stdTube (s, 0)).1| ≤ 1 / 4 := by
  rw [(stdTube_coords s 0).1, abs_le]
  have h1 := Real.sin_le_one (3 * s)
  have h2 := Real.neg_one_le_sin (3 * s)
  simp only [Complex.zero_im, zero_div, sub_zero]
  constructor <;> linarith

/-- Where the plane projections of the cores at a slot of a node and at the next slot cross, the
first core is at the height `1/8` at least and the second at the height `-1/8` at most: the core
at a slot passes over the core at the next slot. -/
theorem slotRot_stdTube_core_height {k k' : Fin 3}
    (hk : slotDir k' = slotDir k * ⟨-1 / 2, Real.sqrt 3 / 2⟩) {t t' : ℝ}
    (h : (slotRot k (stdTube (t, 0))).2 = (slotRot k' (stdTube (t', 0))).2) :
    1 / 8 ≤ (stdTube (t, 0)).1 ∧ (stdTube (t', 0)).1 ≤ -(1 / 8) := by
  obtain ⟨hρ1, hρ2, -⟩ := stdTube_radius_mem (w := 0) (by simp)
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t 0
  obtain ⟨b1, b2, b3⟩ := stdTube_coords t' 0
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have e1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have e2 : Real.cos t' ^ 2 + Real.sin t' ^ 2 = 1 := Real.cos_sq_add_sin_sq t'
  have hsnd : slotDir k * (stdTube (t, 0)).2 = slotDir k' * (stdTube (t', 0)).2 := h
  have hk0 : slotDir k ≠ 0 := Complex.exp_ne_zero _
  rw [hk, mul_assoc] at hsnd
  have hz := mul_left_cancel₀ hk0 hsnd
  have hR := congrArg Complex.re hz
  have hI := congrArg Complex.im hz
  rw [Complex.mul_re, a2, b2, b3] at hR
  rw [Complex.mul_im, a3, b2, b3] at hI
  have h1 := node_core e1 e2 hr hr0 hρ1 hρ2 hρ1 hρ2 (by linarith) (by linarith)
  have h2 := node_core' e1 e2 hr hr0 hρ1 hρ2 hρ1 hρ2 (by linarith) (by linarith)
  rw [a1, b1, Real.sin_three_mul, Real.sin_three_mul]
  simp only [Complex.zero_im, zero_div, sub_zero]
  constructor <;> linarith

/-- The cores at a slot of a node and at the next slot have linking integral `0`: the first core
is lifted off the second, and then the second shrinks to a point below it. -/
theorem modelLinking_slotRot_stdTube_succ {k k' : Fin 3}
    (hk : slotDir k' = slotDir k * ⟨-1 / 2, Real.sqrt 3 / 2⟩) :
    modelLinking (fun s => slotRot k (stdTube (s, 0))) (fun t => slotRot k' (stdTube (t, 0))) =
      0 := by
  have hc : ∀ j : Fin 3, ContDiff ℝ 2 fun s : ℝ => slotRot j (stdTube (s, 0)) := fun j =>
    ((contDiff_slotRot j).comp contDiff_stdTube_core).of_le (by norm_cast)
  have hp : ∀ j : Fin 3, Function.Periodic (fun s : ℝ => slotRot j (stdTube (s, 0)))
      (2 * Real.pi) := fun j s => congrArg (slotRot j) (stdTube_core_periodic s)
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    contDiff_smoothTransition_fst.of_le (by norm_cast)
  have key := modelLinking_eq_of_family
    (g₁ := fun u s => ((Real.smoothTransition u, 0) : ℝ × ℂ) + slotRot k (stdTube (s, 0)))
    (g₂ := fun _ t => slotRot k' (stdTube (t, 0)))
    ((hσ.prodMk contDiff_const).add ((hc k).comp contDiff_snd)) ((hc k').comp contDiff_snd)
    (fun u s => by
      show _ + slotRot k (stdTube (s + 2 * Real.pi, 0)) = _ + slotRot k (stdTube (s, 0))
      rw [stdTube_add_two_pi])
    (fun _ => hp k')
    (fun u s t h => by
      have h2 : (slotRot k (stdTube (s, 0))).2 = (slotRot k' (stdTube (t, 0))).2 := by
        have := congrArg Prod.snd h
        simpa using this
      obtain ⟨b1, b2⟩ := slotRot_stdTube_core_height hk h2
      have h1 : Real.smoothTransition u + (stdTube (s, 0)).1 = (stdTube (t, 0)).1 :=
        congrArg Prod.fst h
      linarith [Real.smoothTransition.nonneg u]) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, Prod.mk_zero_zero,
    zero_add] at key
  rw [key]
  refine modelLinking_eq_zero_of_shrink ?_ (hc k') ?_ (hp k') 0 ?_
  · exact contDiff_const.add (hc k)
  · intro s
    show _ + slotRot k (stdTube (s + 2 * Real.pi, 0)) = _ + slotRot k (stdTube (s, 0))
    rw [stdTube_add_two_pi]
  · intro a ha0 ha1 s t h
    have h1 : 1 + (stdTube (s, 0)).1 = (1 - a) * (stdTube (t, 0)).1 := by
      have := congrArg Prod.fst h
      simpa [slotRot] using this
    have b1 := abs_le.1 (abs_stdTube_core_fst_le s)
    have b2 := abs_le.1 (abs_stdTube_core_fst_le t)
    nlinarith [b1.1, b2.2]

/-- The cores of the standard solid tori at two distinct slots of a node have linking
integral `0`. -/
theorem modelLinking_slotRot_stdTube {k k' : Fin 3} (h : k ≠ k') :
    modelLinking (fun s => slotRot k (stdTube (s, 0))) (fun t => slotRot k' (stdTube (t, 0))) =
      0 := by
  rcases slotDir_eq_mul_of_ne h with hk | hk
  · exact modelLinking_slotRot_stdTube_succ hk
  · have hc : ∀ j : Fin 3, ContDiff ℝ 1 fun s : ℝ => slotRot j (stdTube (s, 0)) := fun j =>
      ((contDiff_slotRot j).comp contDiff_stdTube_core).of_le (by norm_cast)
    rw [modelLinking_symm (hc k) (hc k')
      fun s t => slotRot_stdTube_ne_of_ne h s t (by simp) (by simp)]
    refine modelLinking_slotRot_stdTube_succ ?_
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hω : (⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) * ⟨-1 / 2, Real.sqrt 3 / 2⟩ = 1 := by
      apply Complex.ext
      · simp
        nlinarith
      · simp
        ring
    rw [hk, mul_assoc, hω, mul_one]

/-! ### A core and its parallel -/

/-- The plane projections of the core of the standard solid torus and of a parallel are
concentric circles of different radii. -/
theorem stdTube_core_snd_ne_parallel {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    (stdTube (s, 0)).2 ≠ (stdTube (t, (c : ℂ))).2 := by
  intro h
  obtain ⟨-, a2, a3⟩ := stdTube_coords s 0
  obtain ⟨-, b2, b3⟩ := stdTube_coords t (c : ℂ)
  have hR := congrArg Complex.re h
  have hI := congrArg Complex.im h
  rw [a2, b2] at hR
  rw [a3, b3] at hI
  simp only [Complex.zero_re, zero_div, add_zero, Complex.ofReal_re] at hR hI
  have e1 := Real.sin_sq_add_cos_sq s
  have e2 := Real.sin_sq_add_cos_sq t
  have h4 : (2 * Real.cos s) ^ 2 + (2 * Real.sin s) ^ 2 = 4 := by nlinarith
  have hR' : 2 * Real.cos s = (2 + c / 20) * Real.cos t := by linarith
  rw [hR', hI] at h4
  have h5 : (2 + c / 20) ^ 2 = 4 := by nlinarith
  nlinarith

/-- The core of the standard solid torus and its parallel `t ↦ stdTube (t, c)`, for a real
`c > 0`, have linking integral `0`: the parallel is the one of the surface, which is flat.  The
parallel is lifted off the core and then shrinks to a point above it. -/
theorem modelLinking_stdTube_parallel {c : ℝ} (hc : 0 < c) :
    modelLinking (fun s => stdTube (s, 0)) (fun t => stdTube (t, (c : ℂ))) = 0 := by
  have hpar : ContDiff ℝ 2 fun t : ℝ => stdTube (t, (c : ℂ)) :=
    (contDiff_stdTube.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_cast)
  have hcore : ContDiff ℝ 2 fun s : ℝ => stdTube (s, 0) :=
    contDiff_stdTube_core.of_le (by norm_cast)
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    contDiff_smoothTransition_fst.of_le (by norm_cast)
  have key := modelLinking_eq_of_family (g₁ := fun _ s => stdTube (s, 0))
    (g₂ := fun u t => ((Real.smoothTransition u, 0) : ℝ × ℂ) + stdTube (t, (c : ℂ)))
    (hcore.comp contDiff_snd) ((hσ.prodMk contDiff_const).add (hpar.comp contDiff_snd))
    (fun _ => stdTube_core_periodic)
    (fun u t => by
      show _ + stdTube (t + 2 * Real.pi, (c : ℂ)) = _ + stdTube (t, (c : ℂ))
      rw [stdTube_add_two_pi])
    (fun u s t h => by
      refine stdTube_core_snd_ne_parallel hc s t ?_
      have := congrArg Prod.snd h
      simpa using this) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, Prod.mk_zero_zero,
    zero_add] at key
  rw [key]
  refine modelLinking_eq_zero_of_shrink hcore (contDiff_const.add hpar) stdTube_core_periodic
    ?_ (1, 1) ?_
  · intro t
    show _ + stdTube (t + 2 * Real.pi, (c : ℂ)) = _ + stdTube (t, (c : ℂ))
    rw [stdTube_add_two_pi]
  · intro a ha0 ha1 s t h
    have h1 : (stdTube (s, 0)).1 = 1 - a + (1 - a) * (stdTube (t, (c : ℂ))).1 + a := by
      have := congrArg Prod.fst h
      simpa using this
    have b1 := abs_le.1 (abs_stdTube_core_fst_le s)
    have b2 : -(1 / 4) ≤ (stdTube (t, (c : ℂ))).1 := by
      rw [(stdTube_coords t (c : ℂ)).1, Complex.ofReal_im]
      linarith [Real.sin_le_one (3 * t)]
    nlinarith [b1.2]

/-! ### The two cores of an edge -/

/-- In the coordinates `claspXi` the circle `v = 1/2` is a small meridian circle of the first
core, run clockwise. -/
theorem claspXi_half (t : ℝ) :
    claspXi (t, ((1 / 2 : ℝ) : ℂ)) =
      stdTube (0, ((1 / 2 : ℝ) : ℂ) * Complex.exp (-((t : ℂ) * Complex.I))) := by
  have hn : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [claspXi_eq_polar (by show ‖((1 / 2 : ℝ) : ℂ)‖ < 21 / 20; rw [hn]; norm_num)]
  show stdTube (Complex.arg ((1 / 2 : ℝ) : ℂ),
    (‖((1 / 2 : ℝ) : ℂ)‖ : ℂ) * Complex.exp (-((t : ℂ) * Complex.I))) = _
  rw [Complex.arg_ofReal_of_nonneg (by norm_num), hn]

/-- The second core of an edge has the same linking integral with the first core as a small
meridian circle of the first core, run clockwise: in the coordinates `claspXi` around the first
core the second core is the circle `v = 4`, which moves to the circle `v = 1/2` without meeting
the first core. -/
theorem modelLinking_stdTube_stdFlip_eq :
    modelLinking (fun s => stdTube (s, 0)) (fun t => stdFlip false (stdTube (t, 0))) =
      modelLinking (fun s => stdTube (s, 0))
        (fun t => stdTube (0, ((1 / 2 : ℝ) : ℂ) * Complex.exp (-((t : ℂ) * Complex.I)))) := by
  have hcore : ContDiff ℝ 2 fun p : ℝ × ℝ => stdTube (p.2, 0) :=
    (contDiff_stdTube_core.comp contDiff_snd).of_le (by norm_cast)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    contDiff_smoothTransition_fst
  -- the change of the parameter of the second core by a half turn
  have key1 := modelLinking_eq_of_family (g₁ := fun _ s => stdTube (s, 0))
    (g₂ := fun u t => stdFlip false (stdTube (t + Real.smoothTransition u * Real.pi, 0)))
    hcore
    ((contDiff_stdFlip_false.comp (contDiff_stdTube.comp
      ((contDiff_snd.add (hσ.mul contDiff_const)).prodMk contDiff_const))).of_le (by norm_cast))
    (fun _ => stdTube_core_periodic)
    (fun u t => by
      show stdFlip false (stdTube (t + 2 * Real.pi + Real.smoothTransition u * Real.pi, 0)) = _
      rw [show t + 2 * Real.pi + Real.smoothTransition u * Real.pi =
        t + Real.smoothTransition u * Real.pi + 2 * Real.pi by ring, stdTube_add_two_pi])
    (fun u s t => stdTube_ne_stdFlip_stdTube false s _ (by simp) (by simp)) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero,
    one_mul] at key1
  -- the move along the bridge
  have hv : ∀ u : ℝ, 1 / 2 ≤ 4 - 7 / 2 * Real.smoothTransition u ∧
      4 - 7 / 2 * Real.smoothTransition u ≤ 4 := fun u =>
    ⟨by linarith [Real.smoothTransition.le_one u], by linarith [Real.smoothTransition.nonneg u]⟩
  have hdom : ∀ u t : ℝ,
      ((t, ((4 - 7 / 2 * Real.smoothTransition u : ℝ) : ℂ)) : ℝ × ℂ) ∈ claspDom := by
    intro u t
    obtain ⟨h1, h2⟩ := hv u
    refine ⟨?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · show ((4 - 7 / 2 * Real.smoothTransition u : ℝ) : ℂ) ≠ 0
      rw [Ne, Complex.ofReal_eq_zero]
      linarith
    · show -(19 / 20) < (((4 - 7 / 2 * Real.smoothTransition u : ℝ) : ℂ)).re
      rw [Complex.ofReal_re]
      linarith
    · show (((4 - 7 / 2 * Real.smoothTransition u : ℝ) : ℂ)).re < 53 / 10
      rw [Complex.ofReal_re]
      linarith
    · show |(((4 - 7 / 2 * Real.smoothTransition u : ℝ) : ℂ)).im| < 1 / 20
      rw [Complex.ofReal_im]
      norm_num
  have hin : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((p.2, ((4 - 7 / 2 * Real.smoothTransition p.1 : ℝ) : ℂ)) : ℝ × ℂ) :=
    contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul hσ)))
  have key2 := modelLinking_eq_of_family (g₁ := fun _ s => stdTube (s, 0))
    (g₂ := fun u t => claspXi (t, ((4 - 7 / 2 * Real.smoothTransition u : ℝ) : ℂ)))
    hcore
    (by
      refine contDiff_iff_contDiffAt.2 fun p => ?_
      have h1 := (smoothPosAt_claspXi (hdom p.1 p.2)).1
      have h2 := ContDiffAt.comp (g := claspXi) (f := fun p : ℝ × ℝ =>
        ((p.2, ((4 - 7 / 2 * Real.smoothTransition p.1 : ℝ) : ℂ)) : ℝ × ℂ)) p h1 hin.contDiffAt
      have h3 : ContDiffAt ℝ 2 (claspXi ∘ fun p : ℝ × ℝ =>
          ((p.2, ((4 - 7 / 2 * Real.smoothTransition p.1 : ℝ) : ℂ)) : ℝ × ℂ)) p :=
        h2.of_le (by norm_cast)
      exact h3)
    (fun _ => stdTube_core_periodic)
    (fun u t => by
      have := claspXi_add_int t ((4 - 7 / 2 * Real.smoothTransition u : ℝ) : ℂ) 1
      simpa using this)
    (fun u s t h => claspXi_ne_core (hdom u t) s h.symm) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, mul_zero, sub_zero,
    mul_one] at key2
  have e4 : (fun t : ℝ => claspXi (t, (((4 : ℝ) : ℝ) : ℂ))) =
      fun t : ℝ => stdFlip false (stdTube (t + Real.pi, 0)) := by
    funext t
    have := claspXi_four t
    rw [add_comm] at this
    rw [← this]
    norm_num
  have e5 : (fun t : ℝ => claspXi (t, (((4 - 7 / 2 : ℝ) : ℝ) : ℂ))) =
      fun t : ℝ => stdTube (0, ((1 / 2 : ℝ) : ℂ) * Complex.exp (-((t : ℂ) * Complex.I))) := by
    funext t
    rw [← claspXi_half]
    norm_num
  rw [key1, ← e4, key2, e5]

/-- The first core of an edge links its small meridian circle once: the linking integral is
`4π`. -/
theorem modelLinking_stdTube_meridian :
    modelLinking (fun s => stdTube (s, 0))
      (fun t => stdTube (0, ((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
      4 * Real.pi := by
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    contDiff_smoothTransition_fst
  have hpos : ∀ u : ℝ, 0 < (1 + Real.smoothTransition u) / 2 ∧
      (1 + Real.smoothTransition u) / 2 ≤ 1 := fun u =>
    ⟨by linarith [Real.smoothTransition.nonneg u], by linarith [Real.smoothTransition.le_one u]⟩
  have key := modelLinking_eq_of_family
    (g₁ := fun u s => stdTube (s + Real.smoothTransition u * Real.pi, 0))
    (g₂ := fun u t => stdTube (Real.smoothTransition u * Real.pi,
      (((1 + Real.smoothTransition u) / 2 : ℝ) : ℂ) *
        Complex.exp (((t + Real.smoothTransition u * Real.pi : ℝ) : ℂ) * Complex.I)))
    ((contDiff_stdTube.comp
      ((contDiff_snd.add (hσ.mul contDiff_const)).prodMk contDiff_const)).of_le (by norm_cast))
    ((contDiff_stdTube.comp ((hσ.mul contDiff_const).prodMk
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.add hσ).div_const 2)).mul
        ((Complex.ofRealCLM.contDiff.comp
          (contDiff_snd.add (hσ.mul contDiff_const))).mul contDiff_const).cexp))).of_le
      (by norm_cast))
    (fun u s => by
      show stdTube (s + 2 * Real.pi + Real.smoothTransition u * Real.pi, 0) = _
      rw [show s + 2 * Real.pi + Real.smoothTransition u * Real.pi =
        s + Real.smoothTransition u * Real.pi + 2 * Real.pi by ring, stdTube_add_two_pi])
    (fun u t => by
      have e : Complex.exp (((t + 2 * Real.pi + Real.smoothTransition u * Real.pi : ℝ) : ℂ) *
          Complex.I) = Complex.exp (((t + Real.smoothTransition u * Real.pi : ℝ) : ℂ) *
          Complex.I) := by
        rw [show t + 2 * Real.pi + Real.smoothTransition u * Real.pi =
          t + Real.smoothTransition u * Real.pi + 2 * Real.pi by ring]
        push_cast
        rw [add_mul _ (2 * (Real.pi : ℂ)), Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      show stdTube (_, _ * Complex.exp (((t + 2 * Real.pi + Real.smoothTransition u * Real.pi :
        ℝ) : ℂ) * Complex.I)) = _
      rw [e])
    (fun u s t h => by
      obtain ⟨h1, h2⟩ := hpos u
      have hn := norm_ofReal_mul_exp h1 (t + Real.smoothTransition u * Real.pi)
      have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hn.le)
      obtain ⟨e1, -⟩ := exists_int_of_stdTube_eq (by norm_num) (by linarith [hre.1]) h
      rw [← e1, norm_zero] at hn
      linarith) 0 1
  have e0 : (fun s : ℝ => stdTube (s + Real.smoothTransition 0 * Real.pi, 0)) =
      fun s : ℝ => stdTube (s, 0) := by
    funext s
    rw [Real.smoothTransition.zero, zero_mul, add_zero]
  have e0' : (fun t : ℝ => stdTube (Real.smoothTransition 0 * Real.pi,
      (((1 + Real.smoothTransition 0) / 2 : ℝ) : ℂ) *
        Complex.exp (((t + Real.smoothTransition 0 * Real.pi : ℝ) : ℂ) * Complex.I))) =
      fun t : ℝ => stdTube (0, ((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    funext t
    rw [Real.smoothTransition.zero, zero_mul, add_zero, add_zero]
  have e1 : (fun s : ℝ => stdTube (s + Real.smoothTransition 1 * Real.pi, 0)) =
      claspParallel 0 := by
    funext s
    rw [Real.smoothTransition.one, one_mul]
    rfl
  have e1' : (fun t : ℝ => stdTube (Real.smoothTransition 1 * Real.pi,
      (((1 + Real.smoothTransition 1) / 2 : ℝ) : ℂ) *
        Complex.exp (((t + Real.smoothTransition 1 * Real.pi : ℝ) : ℂ) * Complex.I))) =
      fun t : ℝ => stdTube (Real.pi, -Complex.exp ((t : ℂ) * Complex.I)) := by
    funext t
    rw [Real.smoothTransition.one, one_mul]
    congr 2
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [e0, e0', e1, e1'] at key
  rw [key]
  exact modelLinking_claspParallel_meridian

/-- **The two cores of an edge form a Hopf link.**  The cores of the standard solid torus and of
its image under the half turn of the band have linking integral `-4π`: their linking number
is `-1`. -/
theorem modelLinking_stdTube_stdFlip :
    modelLinking (fun s => stdTube (s, 0)) (fun t => stdFlip false (stdTube (t, 0))) =
      -(4 * Real.pi) := by
  rw [modelLinking_stdTube_stdFlip_eq, ← modelLinking_stdTube_meridian]
  have hper : Function.Periodic (fun t : ℝ =>
      stdTube (0, ((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) (2 * Real.pi) := by
    intro t
    show stdTube (0, _ * Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) = _
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [← modelLinking_comp_neg_right _ hper]
  congr 1
  funext t
  congr 3
  push_cast
  ring_nf

end Clasper
