/-
A simple `C_1`-move on the trivial string link with two strands in the thickened plane that
changes its isotopy class.
-/
import Canon.Lemmas.Clasper.ArcWinding
import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Clasper.PuncturedClasp
import Canon.Lemmas.Clasper.StringLinkClosure
import Canon.Lemmas.Clasper.VerticalSurgery
import Canon.Lemmas.Tangle.FramingClass

/-!
# The clasp of two vertical strands

Surgery on the standard edge between two vertical strands in the thickened plane leaves the
first strand in place and turns the second once around it.  The Gauss linking integral of the
closures of the two strands is then that of the full twist, so that the result is not isotopic
to the trivial string link.

## Main results

* `Clasper.StringLinkClosure.linking_eq_twist_of_winding`: a string link in the thickened plane
  whose first strand is vertical over the origin and whose second strand winds once around it
  links as the twist does.
* `Clasper.exists_isSurgery_trivial_plane_not_isotopic`: the simple `C_1`-move.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Clasper

/-- The coordinates `z ↦ (re z, im z)` from `ℂ` to the Euclidean plane. -/
def planeCoords : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

theorem planeCoords_apply (z : ℂ) : planeCoords z = !₂[z.re, z.im] := by
  ext i
  exact congrFun (Complex.orthonormalBasisOneI_repr_apply z) i

theorem planeCoords_exp_ne_zero (w : ℂ) : planeCoords (Complex.exp w) ≠ 0 := fun h =>
  Complex.exp_ne_zero w (planeCoords.map_eq_zero_iff.1 h)

namespace StringLinkClosure

/-- The linking integral with the axis is constant along a family of closed curves given by
their coordinates in the plane, off the origin, and their heights. -/
theorem linkingIntegral_axis_eq_of_family {g : ℝ × ℝ → (EuclideanSpace ℝ (Fin 2))} {k : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) {ε : ℝ} (hε : 0 < ε)
    (hper : ∀ u t, |t| < ε → g (u, t + 1) = g (u, t) ∧ k (u, t + 1) = k (u, t) + 1)
    (h0 : ∀ u t, g (u, t) ≠ 0) (u u' : ℝ) :
    Knot.linkingIntegral (closure twist 0)
        (fun θ => wrap (g (u, Int.fract (θ / (2 * π)))) (k (u, Int.fract (θ / (2 * π))))) =
      Knot.linkingIntegral (closure twist 0)
        (fun θ => wrap (g (u', Int.fract (θ / (2 * π)))) (k (u', Int.fract (θ / (2 * π))))) := by
  have e0 : closure twist 0 = Knot.unknotCurve := funext closure_twist_zero
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ => wrap (g q) (k q) := contDiff_wrap hg hk
  have key := contDiff_comp_fract hw hε fun s t ht => by
    obtain ⟨h1, h2⟩ := hper s t ht
    show wrap (g (s, t + 1)) (k (s, t + 1)) = wrap (g (s, t)) (k (s, t))
    rw [h1, h2, wrap_add_one]
  exact Knot.linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => closure twist 0 s)
    (g₂ := fun v θ => wrap (g (v, Int.fract (θ / (2 * π)))) (k (v, Int.fract (θ / (2 * π)))))
    (by rw [e0]; exact (Knot.contDiff_unknotCurve.comp contDiff_snd).of_le ENat.LEInfty.out)
    ((key.comp (contDiff_fst.prodMk (contDiff_snd.div_const (2 * π)))).of_le ENat.LEInfty.out)
    (fun _ => periodic_closure twist 0)
    (fun v θ => by
      have hπ := Real.pi_pos
      have h : (θ + 2 * π) / (2 * π) = θ / (2 * π) + 1 := by field_simp
      show wrap (g (v, Int.fract ((θ + 2 * π) / (2 * π))))
        (k (v, Int.fract ((θ + 2 * π) / (2 * π)))) = _
      rw [h, Int.fract_add_one])
    (fun v s t h => by
      obtain ⟨hp, -⟩ := eq_of_wrap_eq h
      exact h0 _ _ ((twist_strand_zero _).symm.trans hp).symm) u u'

/-- The circle `a ↦ (cos a, sin a)` is deformed into the loop of the twist off the origin. -/
theorem loopBlend_ne_zero {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (a : ℝ) :
    (1 - v) • planeCoords (Complex.exp ((a : ℂ) * Complex.I)) + v • twistLoop a ≠ 0 := by
  intro h
  have e0 : (1 - v) * Real.cos a + v * Real.log (1 + 1 / 2 * Real.cos a) = 0 := by
    simpa [twistLoop, planeCoords_apply, Complex.exp_ofReal_mul_I_re] using
      congrArg (fun w : (EuclideanSpace ℝ (Fin 2)) => w 0) h
  have e1 : (1 - v) * Real.sin a + v * (1 / 2 * Real.sin a) = 0 := by
    simpa [twistLoop, planeCoords_apply, Complex.exp_ofReal_mul_I_im] using
      congrArg (fun w : (EuclideanSpace ℝ (Fin 2)) => w 1) h
  have hs : Real.sin a = 0 := by
    have : (1 - v / 2) * Real.sin a = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hc | hc <;> rw [hc] at e0
  · have hl : 0 < Real.log (1 + 1 / 2 * (1 : ℝ)) := Real.log_pos (by norm_num)
    rcases h0.eq_or_lt with hv | hv
    · subst hv
      linarith
    · nlinarith [mul_pos hv hl]
  · have hl : Real.log (1 + 1 / 2 * (-1 : ℝ)) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rcases h0.eq_or_lt with hv | hv
    · subst hv
      linarith
    · nlinarith [mul_neg_of_pos_of_neg hv hl]

/-- A closed curve whose plane coordinate is `R exp (l t)` for a smooth logarithm `l` that grows
by `2πi` over the period links the axis as the second strand of the twist does. -/
theorem linkingIntegral_axis_eq_twist {R : ℝ} (hR : 0 < R) {l : ℝ → ℂ} {k : ℝ → ℝ}
    (hl : ContDiff ℝ ∞ l) (hk : ContDiff ℝ ∞ k) {ε : ℝ} (hε : 0 < ε)
    (hper : ∀ t, |t| < ε → l (t + 1) = l t + 2 * π * Complex.I ∧ k (t + 1) = k t + 1) :
    Knot.linkingIntegral (closure twist 0)
        (fun θ => wrap (planeCoords ((R : ℂ) * Complex.exp (l (Int.fract (θ / (2 * π))))))
          (k (Int.fract (θ / (2 * π))))) = linking twist 0 1 := by
  have hramp : ∀ t, |t| < 1 / 4 → TorusStrand.ramp (t + 1) = TorusStrand.ramp t + 1 :=
    fun t ht => by
      rw [TorusStrand.ramp_of_ge (by linarith [(abs_lt.1 ht).1]),
        TorusStrand.ramp_of_le (by linarith [(abs_lt.1 ht).2]), zero_add]
  -- first the logarithm is straightened
  let A : ℝ × ℝ → ℂ := fun q => ((1 - q.1 : ℝ) : ℂ) * ((Real.log R : ℂ) + l q.2) +
    ((q.1 * (2 * π * TorusStrand.ramp q.2) : ℝ) : ℂ) * Complex.I
  let g₁ : ℝ × ℝ → (EuclideanSpace ℝ (Fin 2)) := fun q => planeCoords (Complex.exp (A q))
  let k₁ : ℝ × ℝ → ℝ := fun q => (1 - q.1) * k q.2 + q.1 * q.2
  have hA : ContDiff ℝ ∞ A := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((1 - q.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1 * (2 * π * TorusStrand.ramp q.2) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
        (contDiff_const.mul (TorusStrand.contDiff_ramp.comp contDiff_snd)))
    exact (h1.mul (contDiff_const.add (hl.comp contDiff_snd))).add (h2.mul contDiff_const)
  have s1 := linkingIntegral_axis_eq_of_family (g := g₁) (k := k₁)
    (planeCoords.contDiff.comp hA.cexp)
    (((contDiff_const.sub contDiff_fst).mul (hk.comp contDiff_snd)).add
      (contDiff_fst.mul contDiff_snd))
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4))
    (fun u t ht => by
      obtain ⟨h1, h2⟩ := hper t (ht.trans_le (min_le_left _ _))
      refine ⟨?_, ?_⟩
      · show planeCoords (Complex.exp (A (u, t + 1))) = planeCoords (Complex.exp (A (u, t)))
        have e : A (u, t + 1) = A (u, t) + 2 * π * Complex.I := by
          simp only [A, h1, hramp t (ht.trans_le (min_le_right _ _))]
          push_cast
          ring
        rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · show (1 - u) * k (t + 1) + u * (t + 1) = (1 - u) * k t + u * t + 1
        rw [h2]
        ring)
    (fun u t => planeCoords_exp_ne_zero _) 0 1
  -- then the circle is deformed into the loop of the twist
  let v : ℝ → ℝ := Real.smoothTransition
  let g₂ : ℝ × ℝ → (EuclideanSpace ℝ (Fin 2)) := fun q =>
    (1 - v q.1) • planeCoords (Complex.exp (((2 * π * TorusStrand.ramp q.2 : ℝ) : ℂ) * Complex.I))
      + v q.1 • twistLoop (2 * π * TorusStrand.ramp q.2)
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * π * TorusStrand.ramp q.2 :=
    contDiff_const.mul (TorusStrand.contDiff_ramp.comp contDiff_snd)
  have hv : ContDiff ℝ ∞ fun q : ℝ × ℝ => v q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have s2 := linkingIntegral_axis_eq_of_family (g := g₂) (k := fun q => q.2)
    (((contDiff_const.sub hv).smul (planeCoords.contDiff.comp
      ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const).cexp)).add
      (hv.smul (contDiff_twistLoop.comp ha)))
    contDiff_snd (by norm_num : (0 : ℝ) < 1 / 4)
    (fun u t ht => by
      refine ⟨?_, rfl⟩
      simp only [g₂, TorusStrand.ramp_of_ge (by linarith [(abs_lt.1 ht).1] : 3 / 4 ≤ t + 1),
        TorusStrand.ramp_of_le (by linarith [(abs_lt.1 ht).2] : t ≤ 1 / 4), mul_one, mul_zero,
        twistLoop_two_pi, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
        Complex.ofReal_one, mul_one,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero])
    (fun u t => loopBlend_ne_zero (Real.smoothTransition.nonneg u)
      (Real.smoothTransition.le_one u) _) 0 1
  have b0 : (fun θ => wrap (g₁ (0, Int.fract (θ / (2 * π)))) (k₁ (0, Int.fract (θ / (2 * π))))) =
      fun θ => wrap (planeCoords ((R : ℂ) * Complex.exp (l (Int.fract (θ / (2 * π))))))
        (k (Int.fract (θ / (2 * π)))) := by
    funext θ
    simp only [g₁, k₁, A, sub_zero, Complex.ofReal_one, one_mul, zero_mul, Complex.ofReal_zero,
      add_zero, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR, Complex.exp_zero, mul_one]
  have b1 : (fun θ => wrap (g₁ (1, Int.fract (θ / (2 * π)))) (k₁ (1, Int.fract (θ / (2 * π))))) =
      fun θ => wrap (g₂ (0, Int.fract (θ / (2 * π)))) (Int.fract (θ / (2 * π))) := by
    funext θ
    simp [g₁, k₁, g₂, A, v]
  have b2 : (fun θ => wrap (g₂ (1, Int.fract (θ / (2 * π)))) (Int.fract (θ / (2 * π)))) =
      closure twist 1 := by
    funext θ
    simp [g₂, v, closure, twist_strand_one, twist_height]
  rw [← b0, s1, b1, s2, b2]
  rfl

/-- A string link with two strands in the thickened plane whose first strand is the vertical arc
over the origin and whose second strand, seen from that arc, turns by `2π`, has the linking
integral of the twist. -/
theorem linking_eq_twist_of_winding {x : Fin 2 ↪
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).interior (EuclideanSpace ℝ (Fin 2))}
    (γ : VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) {R : ℝ} (hR : 0 < R)
    (hx1 : (x 1 : (EuclideanSpace ℝ (Fin 2))) = planeCoords R)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, γ.strand 0 t = 0 ∧ γ.height 0 t = t) {β : ℝ → ℝ}
    (hβ : Continuous β) (hdir : ∀ s : unitInterval,
      Jordan.dir (planeCoords.symm (γ.strand 1 s)) = Circle.exp (β s))
    (hturn : β 1 - β 0 = 2 * π) : linking γ 0 1 = linking twist 0 1 := by
  obtain ⟨ε, hε, hε2, hcol⟩ := γ.exists_collar
  -- the second strand avoids the first
  have hne : ∀ t, planeCoords.symm (γ.strand 1 t) ≠ 0 := by
    intro t ht
    have ht' : γ.strand 1 t = 0 := planeCoords.symm.map_eq_zero_iff.1 ht
    by_cases hI : t ∈ Icc (0 : ℝ) 1
    · have hh : γ.height 1 t ∈ Icc (0 : ℝ) 1 := γ.height_mem_Icc 1 hI
      exact absurd (γ.eq_of_eq (ht'.trans (h0 _ hh).1.symm) (h0 _ hh).2.symm).1 (by decide)
    · have hout : t ≤ 0 ∨ 1 ≤ t := by
        rcases le_or_gt t 0 with h | h
        · exact Or.inl h
        · exact Or.inr (not_lt.1 fun h1 => hI ⟨h.le, h1.le⟩)
      have hx : γ.strand 1 t = x 1 := by
        rcases hout with h | h
        exacts [γ.strand_of_nonpos 1 h, γ.strand_of_one_le 1 h]
      rw [hx, hx1] at ht'
      exact hR.ne' (by exact_mod_cast planeCoords.map_eq_zero_iff.1 ht')
  have hz : ContDiff ℝ ∞ fun t => planeCoords.symm (γ.strand 1 t) :=
    planeCoords.symm.contDiff.comp (contMDiff_iff_contDiff.1 (γ.contMDiff_strand 1))
  obtain ⟨l, hl, hl0, hlz⟩ := TangleB.Curve.exists_contDiff_log hz hne
  have hz0 : planeCoords.symm (γ.strand 1 0) = R := by
    rw [γ.strand_of_nonpos 1 le_rfl, hx1, ContinuousLinearEquiv.symm_apply_apply]
  simp only [hz0] at hlz
  have hdirl : ∀ t, Jordan.dir (planeCoords.symm (γ.strand 1 t)) = Circle.exp (l t).im := by
    intro t
    have e : planeCoords.symm (γ.strand 1 t) =
        ((R * Real.exp (l t).re : ℝ) : ℂ) * (Circle.exp (l t).im : ℂ) := by
      rw [hlz, Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
        ← Complex.exp_add, Complex.re_add_im]
    rw [e]
    exact Jordan.dir_ofReal_mul (mul_pos hR (Real.exp_pos _)) _
  have hlc : Continuous l := hl.continuous
  have h1 : (l 1).im - (l 0).im = 2 * π := by
    rw [← hturn]
    exact SameAngle.refl id (fun s : unitInterval => Circle.exp (l s).im) _ _
      (Complex.continuous_im.comp hlc) hβ (fun _ => rfl) fun s => (hdirl s).symm.trans (hdir s)
  -- near the ends the logarithm jumps by `2πi`
  have hper : ∀ t, |t| < ε → l (t + 1) = l t + 2 * π * Complex.I ∧
      γ.height 1 (t + 1) = γ.height 1 t + 1 := by
    intro t ht
    have hend : ∀ r, |r| < ε → planeCoords.symm (γ.strand 1 r) = R ∧
        planeCoords.symm (γ.strand 1 (r + 1)) = R := by
      intro r hr
      rw [(hcol 1 r (Or.inl (by linarith [(abs_lt.1 hr).2]))).1,
        (hcol 1 (r + 1) (Or.inr (by linarith [(abs_lt.1 hr).1]))).1, hx1,
        ContinuousLinearEquiv.symm_apply_apply]
      exact ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · have hexp : ∀ r, planeCoords.symm (γ.strand 1 r) = R →
          Complex.exp (l r) = 1 := fun r hr => by
        rw [hlz] at hr
        exact (mul_eq_left₀ (by exact_mod_cast hR.ne')).1 hr
      have hre : ∀ r, planeCoords.symm (γ.strand 1 r) = R → (l r).re = 0 := fun r hr => by
        simpa [Complex.norm_exp] using congrArg norm (hexp r hr)
      have him : (l (t + 1)).im - (l t).im = 2 * π := by
        have key := SameAngle.refl id (fun _ : unitInterval => (1 : Circle))
          (fun s => (l (s * t + 1)).im - (l (s * t)).im) (fun _ => 0)
          ((Complex.continuous_im.comp (hlc.comp (by fun_prop))).sub
            (Complex.continuous_im.comp (hlc.comp (by fun_prop)))) continuous_const
          (fun s => by
            have hs : |(s : ℝ) * t| < ε := by
              rw [abs_mul, abs_of_nonneg s.2.1]
              exact (mul_le_of_le_one_left (abs_nonneg t) s.2.2).trans_lt ht
            obtain ⟨a, b⟩ := hend _ hs
            show (1 : Circle) = Circle.exp _
            rw [Circle.exp_sub, ← hdirl, ← hdirl, a, b, div_self'])
          (fun _ => Circle.exp_zero.symm)
        simp only [one_mul, zero_mul, zero_add] at key
        linarith
      apply Complex.ext
      · simp [hre _ (hend t ht).1, hre _ (hend t ht).2]
      · simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
        linarith
    · rw [(hcol 1 t (Or.inl (by linarith [(abs_lt.1 ht).2]))).2,
        (hcol 1 (t + 1) (Or.inr (by linarith [(abs_lt.1 ht).1]))).2]
  rw [← linkingIntegral_axis_eq_twist hR hl (γ.contDiff_height 1) hε hper, linking]
  congr 1
  · funext θ
    obtain ⟨hs, hh⟩ := h0 (Int.fract (θ / (2 * π)))
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    simp only [closure, hs, hh, twist_strand_zero, twist_height]
  · funext θ
    simp only [closure, ← hlz, ContinuousLinearEquiv.apply_symm_apply]

end StringLinkClosure

/-- In the thickened plane, surgery on a simple strict tree clasper of degree one carries the
trivial string link on two strands to a string link in vertical position which is not isotopic
to it: the two strands are clasped. -/
theorem exists_isSurgery_trivial_plane_not_isotopic :
    ∃ (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      (x : Fin 2 ↪ (𝓡 2).interior (EuclideanSpace ℝ (Fin 2))) (γ : VerticalStringLink (𝓡 2) x)
      (G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1))
        (VerticalStringLink.trivial x).toStringLink.carrier),
      G.IsTree ∧ G.IsStrict ∧ G.IsSimple ∧ G.degree = 1 ∧
        (VerticalStringLink.trivial x).toStringLink.IsSurgery G γ.toStringLink ∧
        ¬ γ.Isotopic (VerticalStringLink.trivial x) := by
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ planeCoords :=
    planeCoords.toDiffeomorph.isLocalDiffeomorph
  obtain ⟨o, hor⟩ : ∃ o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      PlanarDomain.planeOrientation.Preserves o planeCoords := by
    have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) planeCoords 0) :=
      ((hloc 0).mfderivToContinuousLinearEquiv (by simp)).bijective
    rcases Manifold.Orientation.preservesAt_or_neg PlanarDomain.planeOrientation
      (Manifold.Orientation.euclidean 2) hbij with h | h <;>
      exact ⟨_, fun z => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ (fun y _ => hloc y) (mem_univ 0) (mem_univ z)⟩
  have hinj : Function.Injective planeCoords := planeCoords.injective
  have hint : ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ (𝓡 2).interior (EuclideanSpace ℝ (Fin 2)) := StringLinkClosure.mem_interior_plane
  let x : Fin 2 ↪ (𝓡 2).interior (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun i => ⟨cylinderPoints planeCoords i, hint _⟩,
      fun i j h => injective_cylinderPoints hinj (congrArg Subtype.val h)⟩
  -- the clasper with one edge, between the two vertical strands
  have hmem : ∀ p, cylinderMap planeCoords p ∈
      (VerticalStringLink.trivial x).toStringLink.carrier ↔ p ∈ stdLines := fun p => by
    rw [← cylinderMap_mem_carrier_iff (I := 𝓡 2) hinj p, Link.mem_carrier, Link.mem_carrier]
    simp only [trivialStringLink_arc, VerticalStringLink.toStringLink_trivial_arc]
    exact Iff.rfl
  have hd0 : ∀ p ∈ diskLeafDomain, p ∈ stdLines ↔ p.2 = 0 := fun p hp =>
    (mem_stdLines_iff_of_mem_diskLeafDomain hp).1
  have hd1 : ∀ p ∈ diskLeafDomain, stdFlip false p ∈ stdLines ↔ p.2 = 0 := fun p hp =>
    (mem_stdLines_iff_of_mem_diskLeafDomain hp).2
  have hf₀ : stdTree.IsSurgeryMap claspSurgery :=
    .of_isTubeRegluing (isSurgeryTube_edgeTree _ _)
      ⟨claspSurgery_spec.1, isTubeRegluing_of_t2 claspSurgery_spec.2⟩
  have hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡∂ 1)) ∞ (cylinderMap planeCoords) :=
    contMDiff_cylinderMap planeCoords.contDiff.contMDiff
  have hjinj := injective_cylinderMap hinj
  have hjint := cylinderMap_mem_interior (I := 𝓡 2) (e := planeCoords) fun ζ => hint _
  have hjor := preserves_cylinderMap (I := 𝓡 2) planeCoords.contDiff.contMDiff hor
  let G := stdTree.map (o.prod (Manifold.Orientation.icc 0 1))
    (VerticalStringLink.trivial x).toStringLink.carrier (cylinderMap planeCoords) hj hjinj
    hjor hjint hmem
  obtain ⟨γ, hs, harc⟩ := (VerticalStringLink.trivial x).exists_isSurgery_of_isSurgeryMap
    (hf₀.map hj hjinj hjor hjint hmem)
  refine ⟨o, x, γ, G,
    (isTree_edgeTree _ _).map _ _ _ _ _
      (isEmbedding_cylinderMap planeCoords.toHomeomorph.isEmbedding),
    (isStrict_edgeTree _ _).map _ _ _ _ _, (isSimple_edgeTree hd0 hd1).map _ _ _ _ _, rfl, hs,
    fun hiso => ?_⟩
  -- the arcs of the result at the levels in between
  have hmid : ∀ (i : Fin 2) (t : unitInterval) (c : ℂ), planeCoords c = (x i : _) →
      0 < (t : ℝ) → (t : ℝ) < 1 → γ.toStringLink.arc i t =
        cylinderMap planeCoords (claspSurgery (Real.tan (π * ((t : ℝ) - 1 / 2)), c)) := by
    intro i t c hc h0 h1
    have e : (VerticalStringLink.trivial x).toStringLink.arc i t =
        cylinderMap planeCoords (Real.tan (π * ((t : ℝ) - 1 / 2)), c) := by
      rw [VerticalStringLink.toStringLink_trivial_arc, ← hc, cylinderMap, cylHeight_tan h0 h1]
    rw [harc, e, hjinj.extend_apply]
    rfl
  have hx0 : (x 0 : EuclideanSpace ℝ (Fin 2)) = 0 := map_zero planeCoords
  have hx1 : (x 1 : EuclideanSpace ℝ (Fin 2)) = planeCoords ((26 / 5 : ℝ) : ℂ) := by
    show planeCoords (26 / 5) = _
    push_cast
    rfl
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, γ.strand 0 t = 0 ∧ γ.height 0 t = t := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h
      exact ⟨(γ.strand_of_nonpos 0 le_rfl).trans hx0, γ.height_of_nonpos 0 le_rfl⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · subst h1
      exact ⟨(γ.strand_of_one_le 0 le_rfl).trans hx0, γ.height_of_one_le 0 le_rfl⟩
    have e := hmid 0 ⟨t, ht⟩ 0 rfl h h1
    rw [claspSurgery_eq_self_of_norm_lt (by simp), cylinderMap, cylHeight_tan (s := ⟨t, ht⟩) h h1]
      at e
    exact ⟨(congrArg Prod.fst e).trans (map_zero planeCoords),
      (γ.coe_toStringLink_arc_snd 0 ⟨t, ht⟩).symm.trans
        (congrArg (fun q : EuclideanSpace ℝ (Fin 2) × unitInterval => (q.2 : ℝ)) e)⟩
  -- the turn of the second strand
  obtain ⟨θ, hθc, hθ, hθ1⟩ := exists_angle_claspStrand
  let c : ℝ → ℝ := fun s => Real.tan (π * (max (1 / 4) (min (3 / 4) s) - 1 / 2))
  have hc : Continuous c := by
    refine Real.continuousOn_tan_Ioo.comp_continuous (by fun_prop) fun s => ?_
    have a1 : (1 : ℝ) / 4 ≤ max (1 / 4) (min (3 / 4) s) := le_max_left _ _
    have a2 : max (1 / 4) (min (3 / 4) s) ≤ (3 : ℝ) / 4 :=
      max_le (by norm_num) (min_le_left _ _)
    constructor <;> nlinarith [Real.pi_pos]
  have c0 : ∀ s ≤ (1 / 4 : ℝ), c s = -1 := fun s hs => by
    simp only [c]
    rw [min_eq_right (hs.trans (by norm_num)), max_eq_left hs,
      show π * ((1 : ℝ) / 4 - 1 / 2) = -(π / 4) by ring, Real.tan_neg, Real.tan_pi_div_four]
  have c1 : ∀ s, (3 / 4 : ℝ) ≤ s → c s = 1 := fun s hs => by
    simp only [c]
    rw [min_eq_left hs, max_eq_right (by norm_num),
      show π * ((3 : ℝ) / 4 - 1 / 2) = π / 4 by ring, Real.tan_pi_div_four]
  have hstrand : ∀ s : unitInterval,
      planeCoords.symm (γ.strand 1 s) = claspStrand (c s) := by
    intro s
    have hbase : ∀ h : ℝ, 1 ≤ |h| → claspStrand h = planeCoords.symm (x 1 : _) := fun h hh => by
      rw [claspStrand_of_one_le_abs hh, hx1, ContinuousLinearEquiv.symm_apply_apply]
      push_cast
      rfl
    rcases s.2.1.eq_or_lt with h | h
    · rw [← h, γ.strand_of_nonpos 1 le_rfl, c0 0 (by norm_num), hbase _ (by simp)]
    rcases s.2.2.eq_or_lt with h1 | h1
    · rw [h1, γ.strand_of_one_le 1 le_rfl, c1 1 (by norm_num), hbase _ (by simp)]
    have e : γ.strand 1 s =
        planeCoords (claspStrand (Real.tan (π * ((s : ℝ) - 1 / 2)))) :=
      congrArg Prod.fst (hmid 1 s (26 / 5) rfl h h1)
    rw [e, ContinuousLinearEquiv.symm_apply_apply]
    rcases lt_or_ge (s : ℝ) (1 / 4) with hlo | hlo
    · rw [c0 _ hlo.le]
      have ht : Real.tan (π * ((s : ℝ) - 1 / 2)) ≤ -1 := by
        rw [show (-1 : ℝ) = Real.tan (-(π / 4)) by rw [Real.tan_neg, Real.tan_pi_div_four]]
        exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).le
      rw [hbase _ (by rw [abs_of_nonpos (by linarith)]; linarith), hbase _ (by simp)]
    rcases lt_or_ge (3 / 4 : ℝ) s with hhi | hhi
    · rw [c1 _ hhi.le]
      have ht : 1 ≤ Real.tan (π * ((s : ℝ) - 1 / 2)) := by
        refine Real.tan_pi_div_four.symm.trans_le ?_
        exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).le
      rw [hbase _ (by rw [abs_of_nonneg (by linarith)]; exact ht), hbase _ (by simp)]
    simp only [c]
    rw [min_eq_right hhi, max_eq_right hlo]
  have key := StringLinkClosure.linking_eq_twist_of_winding γ (R := 26 / 5) (by norm_num) hx1
    h0 (β := fun s => θ (c s)) (hθc.comp hc) (fun s => by rw [hstrand]; exact hθ _)
    (by show θ (c 1) - θ (c 0) = _; rw [c1 1 (by norm_num), c0 0 (by norm_num)]; exact hθ1)
  have h2 := StringLinkClosure.linking_eq_of_isotopic hiso (i := 0) (j := 1) (by decide)
  have h3 : StringLinkClosure.linking (VerticalStringLink.trivial x) 0 1 = 0 := by
    refine StringLinkClosure.linking_eq_zero_of_coplanar _ (k := 0) (fun _ => ?_) fun _ => ?_
    · show (x 0 : EuclideanSpace ℝ (Fin 2)) 1 = 0
      rw [hx0]
      rfl
    · show (x 1 : EuclideanSpace ℝ (Fin 2)) 1 = 0
      rw [hx1, planeCoords_apply]
      simp
  rw [key, h3] at h2
  exact StringLinkClosure.linking_twist_neg.ne h2

end Clasper
