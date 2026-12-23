/-
Orientation-preserving homeomorphisms of the plane on circles.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.CircleCompare
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Lemmas.Topology.PlanarSign

/-!
# Orientation-preserving homeomorphisms of the plane on circles

An orientation-preserving homeomorphism of the plane which carries a round circle onto a round
circle, lowest point to lowest point, is an increasing lift there.  In the other case, corrected
to fix the circle pointwise and glued with the identity outside, it would give an injective map of
the plane whose local degree changes.

## Main result

* `BordismPresentation.GenusZero.exists_circleLift_of_homeomorph`.
-/

open Set Metric Filter
open scoped Topology ComplexConjugate

noncomputable section

namespace BordismPresentation.GenusZero

/-- The inverse of an orientation-preserving homeomorphism of the plane preserves orientation. -/
theorem isOrientationPreservingAt_symm {T : ℂ ≃ₜ ℂ} (hT : ∀ z, IsOrientationPreservingAt T z)
    (w : ℂ) : IsOrientationPreservingAt T.symm w := by
  have := (hT (T.symm w)).of_leftInverse (k := T.symm) (T.symm_apply_apply _)
    (Eventually.of_forall fun _ => T.symm.continuous.continuousAt)
    (Eventually.of_forall fun _ => T.apply_symm_apply _)
  rwa [T.apply_symm_apply] at this

/-- An affine map of the complex line with nonzero slope preserves orientation. -/
theorem isOrientationPreservingAt_affine {c : ℂ} (hc : c ≠ 0) (d u : ℂ) :
    IsOrientationPreservingAt (fun z : ℂ => c * z + d) u := by
  have h := Complex.isOrientationPreservingAt_of_family (p := u) (R := 1)
    (H := fun q : ℝ × ℂ => Complex.exp ((q.1 : ℂ) * Complex.log c) * q.2 + (q.1 : ℂ) * d) one_pos
    (Continuous.continuousOn (by fun_prop))
    (fun t _ a _ b _ hab => mul_left_cancel₀ (Complex.exp_ne_zero _) (add_right_cancel hab))
    ((isOrientationPreservingAt_id u).congr (Eventually.of_forall fun z => by simp))
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp [Complex.exp_log hc]

/-- A homeomorphism of the plane which fixes a circle pointwise keeps its open disc. -/
theorem mapsTo_ball_of_fixes_sphere {a : ℂ} {r : ℝ} (hr : 0 < r) (h : ℂ ≃ₜ ℂ)
    (hfix : ∀ z ∈ sphere a r, h z = z) : MapsTo h (ball a r) (ball a r) := by
  have hpre : ∀ z, h z ∈ sphere a r → z ∈ sphere a r := fun z hz => by
    rwa [h.injective (hfix (h z) hz)] at hz
  have hcover : ∀ T : Set ℂ, IsPreconnected T → Disjoint T (sphere a r) →
      T ⊆ ball a r ∨ T ⊆ (closedBall a r)ᶜ := fun T hT hd =>
    isPreconnected_iff_subset_of_disjoint.1 hT (ball a r) (closedBall a r)ᶜ isOpen_ball
      isClosed_closedBall.isOpen_compl
      (fun z hz => (lt_or_ge (dist z a) r).imp id fun h' h'' =>
        disjoint_left.1 hd hz (le_antisymm h'' h'))
      (by
        rw [eq_empty_iff_forall_notMem]
        rintro z ⟨-, h1, h2⟩
        exact h2 (ball_subset_closedBall h1))
  have hd : Disjoint (h '' ball a r) (sphere a r) := disjoint_left.2 fun _ ⟨z, hz, e⟩ hs => by
    have := hpre z (e ▸ hs)
    rw [mem_sphere] at this
    exact (mem_ball.1 hz).ne this
  rcases hcover _ ((convex_ball a r).isPreconnected.image h h.continuous.continuousOn) hd
    with h1 | h1
  · exact fun z hz => h1 (mem_image_of_mem h hz)
  exfalso
  -- otherwise a bounded set would cover the outside
  have hd' : Disjoint (h '' (closedBall a r)ᶜ) (sphere a r) :=
    disjoint_left.2 fun _ ⟨z, hz, e⟩ hs => hz (sphere_subset_closedBall (hpre z (e ▸ hs)))
  obtain ⟨z₀, hz₀⟩ := h.surjective a
  have hz₀' : z₀ ∈ (closedBall a r)ᶜ := by
    intro hz
    rcases (mem_closedBall.1 hz).lt_or_eq with hlt | heq
    · exact h1 (mem_image_of_mem h hlt) (by rw [hz₀]; exact mem_closedBall_self hr.le)
    · have := hfix z₀ heq
      rw [hz₀] at this
      subst this
      rw [dist_self] at heq
      exact hr.ne heq
  have hout : IsPreconnected (closedBall a r)ᶜ :=
    Jordan.isPreconnected_compl_closedBall a r
  have h2 : h '' (closedBall a r)ᶜ ⊆ ball a r :=
    (hcover _ (hout.image h h.continuous.continuousOn) hd').resolve_right fun h' =>
      h' (mem_image_of_mem h hz₀') (by rw [hz₀]; exact mem_closedBall_self hr.le)
  have hb : Bornology.IsBounded (univ : Set ℂ) :=
    (((isCompact_closedBall a r).image h.continuous).isBounded.union isBounded_ball).subset
      fun w _ => by
        obtain ⟨z, rfl⟩ := h.surjective w
        by_cases hz : z ∈ closedBall a r
        · exact .inl (mem_image_of_mem h hz)
        · exact .inr (h2 (mem_image_of_mem h hz))
  exact NormedSpace.unbounded_univ ℝ ℂ hb

/-- An orientation-reversing homeomorphism of the plane fixes no circle pointwise. -/
theorem not_fixes_sphere_of_reversing {a : ℂ} {r : ℝ} (hr : 0 < r) (h : ℂ ≃ₜ ℂ)
    (hfix : ∀ z ∈ sphere a r, h z = z)
    (hrev : IsOrientationPreservingAt (fun z => conj (h z)) a) : False := by
  classical
  have hm := mapsTo_ball_of_fixes_sphere hr h hfix
  let F : ℂ → ℂ := fun z => if dist z a ≤ r then h z else z
  have hF : Continuous F := h.continuous.if_le continuous_id (by fun_prop) continuous_const
    fun z hz => hfix z hz
  have hFm : ∀ z, dist z a ≤ r → dist (F z) a ≤ r := fun z hz => by
    simp only [F, if_pos hz]
    rcases hz.lt_or_eq with hlt | heq
    · exact (mem_ball.1 (hm hlt)).le
    · rw [hfix z heq]
      exact hz
  have hFi : InjOn F univ := fun z _ w _ e => by
    by_cases hz : dist z a ≤ r <;> by_cases hw : dist w a ≤ r
    · simp only [F, if_pos hz, if_pos hw] at e
      exact h.injective e
    · have := hFm z hz
      rw [e, show F w = w from if_neg hw] at this
      exact absurd this hw
    · have := hFm w hw
      rw [← e, show F z = z from if_neg hz] at this
      exact absurd this hz
    · simpa [F, hz, hw] using e
  -- far out the glued map is the identity
  have hp : F =ᶠ[𝓝 (a + (r + 1 : ℝ))] id := by
    filter_upwards [(isClosed_closedBall (x := a) (ε := r)).isOpen_compl.mem_nhds
      (show a + ((r + 1 : ℝ) : ℂ) ∈ (closedBall a r)ᶜ by
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith)] with z hz
    exact if_neg hz
  have hpres : IsOrientationPreservingAt F a :=
    LocalDegree.isOrientationPreservingAt_of_isPreconnected (by rw [Complex.finrank_real_complex])
      isOpen_univ hF.continuousOn hFi isPreconnected_univ Subset.rfl (mem_univ _) (mem_univ _)
      ((isOrientationPreservingAt_id _).congr hp.symm)
  refine Complex.not_isOrientationPreservingAt_conj hpres (hrev.congr ?_)
  filter_upwards [ball_mem_nhds a hr] with z hz
  simp [F, (mem_ball.1 hz).le]

/-- **Orientation-preserving homeomorphisms act on circles through increasing lifts.** -/
theorem exists_circleLift_of_homeomorph (g : ℂ ≃ₜ ℂ) (hg : ∀ z, IsOrientationPreservingAt g z)
    {a b : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (himg : g '' sphere a r = sphere b s)
    (h0 : g (circlePoint a r 0) = circlePoint b s 0) :
    ∃ G : CircleLift, ∀ x, g (circlePoint a r x) = circlePoint b s (G.toFun x) := by
  obtain ⟨G, h | h⟩ := exists_circleLift_compare (f := id) (g := g) hs hr continuousOn_id
    (injOn_id _) g.continuous.continuousOn g.injective.injOn (by rw [himg, image_id]) h0.symm
  · exact ⟨G, h⟩
  exfalso
  obtain ⟨R, hR, hRn, -, -, hRc⟩ := exists_circle_reparam a G (B := fun _ => 1) continuous_const
    (r := r) (ε := r / 2) (by linarith) hr le_rfl
  -- the reflection of the image circle onto the source circle
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let κ : ℂ ≃ₜ ℂ :=
    { toFun := fun w => a - (r / s : ℝ) * conj (w - b)
      invFun := fun w => b - (s / r : ℝ) * conj (w - a)
      left_inv := fun w => by
        simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]
        push_cast
        field_simp
        ring
      right_inv := fun w => by
        simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]
        push_cast
        field_simp
        ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine not_fixes_sphere_of_reversing (a := a) hr ((g.trans κ).trans R.symm) (fun z hz => ?_) ?_
  · obtain ⟨x, rfl⟩ := (range_circlePoint a hr.le).symm.subset hz
    simp only [Homeomorph.trans_apply, h, id_eq]
    rw [R.symm_apply_eq]
    refine Eq.trans ?_ (hRc x).symm
    show a - (r / s : ℝ) * conj (circlePoint b s (-G.toFun x) - b) = _
    rw [circlePoint, add_sub_cancel_left, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [show ((2 * Real.pi * -G.toFun x - Real.pi / 2 : ℝ) : ℂ) * -Complex.I =
        ((2 * Real.pi * G.toFun x - Real.pi / 2 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast
    field_simp
    ring
  · -- conjugating it gives a composite of three orientation-preserving maps
    have hRs : IsOrientationPreservingAt R.symm (κ (g a)) := isOrientationPreservingAt_symm hR _
    have hconj : IsOrientationPreservingAt (fun z => conj (R.symm (conj z))) (conj (κ (g a))) := by
      have := hRs.conj Complex.conjCLE
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp [Complex.conjCLE.symm_apply_eq.2 (Complex.conj_conj z).symm]
    have haff : IsOrientationPreservingAt (fun z => conj (κ z)) (g a) := by
      refine (isOrientationPreservingAt_affine (c := -((r / s : ℝ) : ℂ))
        (by simp [hr.ne', hs.ne']) (conj a + (r / s : ℝ) * b) (g a)).congr
        (Eventually.of_forall fun z => ?_)
      show _ = conj (a - (r / s : ℝ) * conj (z - b))
      simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      ring
    refine (IsOrientationPreservingAt.comp (g := fun z => conj (κ (g z))) hconj
      (haff.comp (hg a))).congr (Eventually.of_forall fun z => ?_)
    simp

end BordismPresentation.GenusZero
