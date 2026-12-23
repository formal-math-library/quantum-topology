/-
The Hopf link as an unknot with a meridian.
-/
import Canon.Aarhus.Proofs.RationalSurgery.HopfClosure
import Canon.Lemmas.Braid.ClosedBraid.TorusReading
import Canon.Lemmas.Manifold3.SlamDunk.MeridianHopf

/-!
# The Hopf link as an unknot with a meridian

The closed braid of `σ₁²` is, by the homotopy of loops of configurations that reads the torus
braid, a pair of circles on the Clifford torus, and these move to the two circles of the complex
Hopf link.  So every unknot with a meridian added is isotopic to this closed braid, and its
framed Kontsevich integral with framings zero is the closure known for the Hopf link.

## Main results

* `Aarhus.isotopicB_hopfLink_of_hasMeridian`: an unknot with a meridian is the Hopf link.
* `Aarhus.framedLinkIntegral_hasMeridian_unknot_mem_closurePairs`: its integral.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Aarhus

open Real Braid Braid.ClosedBraid Kontsevich

/-- The monodromy of the torus loop of two strands with two twists. -/
theorem finRotate_two_sq : finRotate 2 ^ 2 = Braid.strandPerm hopfWord := by decide

/-- The radii in the two complex lines of the circles that move from the Clifford torus to the
complex Hopf link. -/
def cliffordRadius (u : ℝ) : Fin 2 → ℝ × ℝ :=
  ![(cos ((1 - u) * (π / 4)), sin ((1 - u) * (π / 4))),
    (sin ((1 - u) * (π / 4)), cos ((1 - u) * (π / 4)))]

/-- The phases in the two complex lines of these circles. -/
def cliffordPhase (u : ℝ) : Fin 2 → ℝ × ℝ :=
  ![(0, 0), (-(u * π), π - u * π)]

/-- The circles that move from the Clifford torus to the complex Hopf link. -/
def cliffordFamily (u : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  Knot.torusPoint (cliffordRadius u i).1 (cliffordRadius u i).2 (t + (cliffordPhase u i).1)
    (t + (cliffordPhase u i).2)

theorem cliffordRadius_sq (u : ℝ) (i : Fin 2) :
    (cliffordRadius u i).1 ^ 2 + (cliffordRadius u i).2 ^ 2 = 1 := by
  fin_cases i <;> simp [cliffordRadius]

theorem cliffordFamily_injective (u : ℝ) (i j : Fin 2) (s t : ℝ)
    (h : cliffordFamily u i s = cliffordFamily u j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hcross : ∀ s t : ℝ, cliffordFamily u 0 s ≠ cliffordFamily u 1 t := by
    intro s t h
    simp only [cliffordFamily, cliffordRadius, cliffordPhase, Matrix.cons_val_zero,
      Matrix.cons_val_one, Knot.euclidean_four_ext_iff, Knot.torusPoint.apply_zero,
      Knot.torusPoint.apply_one, Knot.torusPoint.apply_two, Knot.torusPoint.apply_three] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    rw [show t + (π - u * π) = t + -(u * π) + π by ring, cos_add_pi] at h2
    rw [show t + (π - u * π) = t + -(u * π) + π by ring, sin_add_pi] at h3
    simp only [add_zero] at h0 h1 h2 h3
    set c := cos ((1 - u) * (π / 4))
    set w := sin ((1 - u) * (π / 4))
    have hw : w ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
    have hc : cos s = 0 := by linear_combination c * h0 + w * h2 - cos s * hw
    have hs : sin s = 0 := by linear_combination c * h1 + w * h3 - sin s * hw
    have h4 := sin_sq_add_cos_sq s
    rw [hc, hs] at h4
    norm_num at h4
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  rotate_left 1
  · exact fun h => absurd h (hcross s t)
  · exact fun h => absurd h.symm (hcross t s)
  all_goals
    intro h
    refine ⟨rfl, ?_⟩
    obtain ⟨h1, h2⟩ := Knot.torusPoint.eq_iff.1 h
    rcases h1 with h1 | ⟨k, hk⟩
    · rcases h2 with h2 | ⟨k, hk⟩
      · have := cliffordRadius_sq u
        simp_all [Fin.forall_fin_two]
      · exact ⟨k, by linarith⟩
    · exact ⟨k, by linarith⟩

theorem contDiff_cliffordFamily (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => cliffordFamily p.1 i p.2 := by
  unfold cliffordFamily cliffordRadius cliffordPhase
  fin_cases i <;> simp <;> apply Knot.torusPoint.contDiff <;> fun_prop

/-- **The closed braid of `σ₁²` is the complex Hopf link**, seen in the 3-sphere. -/
theorem isotopicB_hopfLink_complexHopf : hopfLink.toSphere.IsotopicB Kirby.complexHopf := by
  have hc := isConfLoop_torus (p := 2) (q := 2) two_pos two_pos (le_refl (0 : ℝ)) zero_lt_one 0
  have hid : ∀ k : Fin 2, ∃! c : Fin 2, (finRotate 2 ^ 2).SameCycle (id c) k := by
    rw [finRotate_two_sq]
    exact existsUnique_sameCycle_hopfWord
  have hper : ∀ k : Fin 2, Function.minimalPeriod (Braid.strandPerm hopfWord) k = 1 := fun k => by
    rw [strandPerm_hopfWord, Equiv.Perm.coe_one, Function.minimalPeriod_id]
  set C := strandLink (finRotate 2 ^ 2)
    (fun k θ => (torusRadius 2 2 0 0 k θ, torusHeight 2 2 0 0 k θ)) id hid
    (fun k => (hc.contDiff_r k).prodMk (hc.contDiff_z k))
    (fun k θ => Prod.ext (hc.shift_r k θ) (hc.shift_z k θ))
    (fun θ k k' hkk => hc.inj θ k k' (congrArg Prod.fst hkk) (congrArg Prod.snd hkk))
    (fun k θ => hc.pos k θ) with hC
  have hbraid : hopfLink.IsotopicB C := by
    have ha0 := trackParam_nonneg (torusWidth_pos two_pos).le (torusWidth_le two_pos)
    have ha1 := trackParam_lt_one (torusWidth_pos two_pos) (torusWidth_le two_pos)
    have hhom := (confHomotopic_torus (q := 2) two_pos two_pos ha0 ha1 0).trans
      (confHomotopic_torus_phase two_pos two_pos ha0 ha1)
    obtain ⟨W, hW, hstep⟩ := exists_readsOn_torus_step (p := 2) (q := 2) le_rfl two_pos
    have hW' : W = [((0 : Fin (2 - 1)), true)] := by
      refine List.map_injective_iff.2 (fun x y hxy => ?_) hW
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (Fin.ext hxy.1) hxy.2
    subst hW'
    have hread := readsOn_torus_steps two_pos two_pos hstep one_le_two
    rw [mul_div_assoc, div_self (Nat.cast_ne_zero.2 two_ne_zero), mul_one] at hread
    rw [finRotate_two_sq] at hhom
    change ReadsOn _ _ hopfWord _ _ _ at hread
    have hconf := hhom.isConfLoop_right
    obtain ⟨Φ, hΦ, hΦs, hhom₂⟩ :=
      ReadsOn.confHomotopic hconf (isConfLoop_strandPos hopfWord) hread (readsOn_strandPos hopfWord)
    have hall := (hhom.trans hhom₂).trans
      (ConfHomotopic.comp_reparam (isConfLoop_strandPos hopfWord) hΦ hΦs).symm
    refine (isotopic_of_confHomotopic hall id existsUnique_sameCycle_hopfWord C hopfLink
      (fun c t => ?_) fun c t => ?_).symm
    · rw [← finRotate_two_sq]
      rfl
    · rfl
  refine hbraid.toSphere.trans ?_
  have h2 : sin (π / 4) = 1 / √2 ∧ cos (π / 4) = 1 / √2 := by
    rw [sin_pi_div_four, cos_pi_div_four]
    constructor <;> · field_simp; simp
  refine Knot.Link.isotopic_of_sphereCurveFamily _ _ cliffordFamily contDiff_cliffordFamily
    (fun u _ i t => Knot.torusPoint.mem_sphere _ _ (cliffordRadius_sq u i)) ?_ ?_
    (fun u _ => cliffordFamily_injective u) (fun i t => ?_) fun i t => ?_
  · intro u _ i t
    simp only [cliffordFamily]
    refine Eq.trans ?_ (Knot.torusPoint.add_int_mul_two_pi _ _ _ _ 1 1)
    congr 1 <;> push_cast <;> ring
  · intro u _ i t
    refine Knot.torusPoint.deriv_ne_zero ((hasDerivAt_id t).add_const _)
      ((hasDerivAt_id t).add_const _) ?_
    by_contra h
    push Not at h
    have := cliffordRadius_sq u i
    simp only [mul_one] at h
    rw [h.1, h.2] at this
    norm_num at this
  · rw [Knot.Link.toSphere_apply]
    have hC' : C i t = cyl (trackRadius 0 (torusAngle 2 2 0 i (1 * t)),
        trackHeight 0 (torusAngle 2 2 0 i (1 * t))) (1 * t) := by
      rw [← Nat.cast_one, ← hper i, ← finRotate_two_sq]
      rfl
    rw [hC', one_mul, stereoInv_cyl_track]
    fin_cases i <;>
      simp [cliffordFamily, cliffordRadius, cliffordPhase, torusAngle, h2.1, h2.2]
    congr 1
    ring
  · fin_cases i
    · simp [cliffordFamily, cliffordRadius, cliffordPhase, Kirby.coe_complexHopf_zero,
        Knot.euclidean_four_ext_iff]
    · simp [cliffordFamily, cliffordRadius, cliffordPhase, Kirby.coe_complexHopf_one,
        Knot.euclidean_four_ext_iff]

/-- **An unknot with a meridian added is the Hopf link.** -/
theorem isotopicB_hopfLink_of_hasMeridian {K : Link3 1} {H : Link3 2} (h : K.HasMeridian 0 H)
    (hK : K.IsotopicB Knot.unknot) : H.IsotopicB hopfLink :=
  Knot.Link.isotopic_of_isotopic_toSphere
    ((h.isotopicB_complexHopf hK).trans isotopicB_hopfLink_complexHopf.symm)

/-- **The integral of an unknot with a meridian added**, with framings zero, is the closure of
the exponential of the chord times the parallels of `ν`. -/
theorem framedLinkIntegral_hasMeridian_unknot_mem_closurePairs {K : Link3 1}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) (h : K.HasMeridian 0 L.toLink)
    (hK : K.IsotopicB Knot.unknot) (h0 : ∀ c, L.framing c = 0) (d : ℕ) :
    (GradedCompletion.component _ d (chordExp * parallelNu 2),
      (framedLinkIntegral L d : ChordDiagram.Space ℂ 2)) ∈ closurePairs 2 :=
  framedLinkIntegral_hopfLink_mem_closurePairs L (isotopicB_hopfLink_of_hasMeridian h hK) h0 d

end Aarhus

end
