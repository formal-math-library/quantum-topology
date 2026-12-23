/-
Rotations of the levels of a surface which is a product of the interval and the circle.
-/
import Canon.Lemmas.Bordism.DehnTwistClass

/-!
# Rotations of levels

Let the surface of a bordism, with any ends, be identified with the product of the interval and
the circle, the collars lying in levels.  An isomorphism of the bordism which rotates the level
`u` by an angle `d u`, for a smooth `d` which vanishes on the levels met by small collars, is
isotopic to the identity relative to the collars.

## Main results

* `BordismPresentation.CollarDiffeo.ofDiffeo_eq_id_of_levelRotation`: its class is the identity.
-/

open Set Filter BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismPresentation

open TwoBordism (Class)

/-- An isomorphism of a surface identified with `[0, 1] × S¹` which rotates the level `u` by the
angle `d u`, for a smooth `d` which vanishes on the levels of all small collars, has the class of
the identity: the rotations by multiples of `d` are an isotopy which fixes the collars. -/
theorem CollarDiffeo.ofDiffeo_eq_id_of_levelRotation {M N : ClosedOrientedManifold 1}
    {S : BordismB M N}
    (c : (Icc (0 : ℝ) 1 × Circle) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier)
    {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) {ε : ℝ} (hε : 0 < ε)
    (hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, Manifold.halfLineCoord p.1 < ε →
      d ((c.symm (S.inCollar p)).1 : ℝ) = 0)
    (hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, Manifold.halfLineCoord p.1 < ε →
      d ((c.symm (S.outCollar p)).1 : ℝ) = 0)
    (q : CollarDiffeo S S)
    (hq : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), q (c (u, w)) = c (u, Circle.exp (d u) * w)) :
    Class.ofDiffeo q = Class.id S := by
  let ρ : ℝ → ℝ := fun v => Real.smoothTransition (3 * v - 1)
  have hρ0 : ∀ v, v ≤ 1 / 3 → ρ v = 0 := fun v hv =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hρ1 : ∀ v, 2 / 3 ≤ v → ρ v = 1 := fun v hv =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => -(ρ p.1 * d p.2) :=
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub
      contDiff_const)).mul (hd.comp contDiff_snd)).neg
  let C : (Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × Circle)) ≃ₘ^∞⟮(𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ (Icc (0 : ℝ) 1 × S.carrier) :=
    { toEquiv := (_root_.Equiv.refl _).prodCongr c.toEquiv
      contMDiff_toFun := contMDiff_fst.prodMk (c.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (c.symm.contMDiff.comp contMDiff_snd) }
  let Ψ : (Icc (0 : ℝ) 1 × S.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      (Icc (0 : ℝ) 1 × S.carrier) :=
    C.symm.trans ((rotationFamilyDiffeomorph hh).trans C)
  have hval : ∀ v u (w : Circle),
      Ψ (v, c (u, w)) = (v, c (u, Circle.exp (-(ρ (v : ℝ) * d (u : ℝ))) * w)) :=
    fun v u w => congrArg (fun z => (v, c (rotationFamily (fun p => -(ρ p.1 * d p.2)) (v, z)).2))
      (c.symm_apply_apply (u, w))
  have hfix : ∀ (v : Icc (0 : ℝ) 1) (p : S.carrier), d ((c.symm p).1 : ℝ) = 0 →
      Ψ (v, p) = (v, p) := fun v p h => by
    obtain ⟨⟨u, w⟩, rfl⟩ : ∃ x, c x = p := c.surjective p
    rw [c.symm_apply_apply] at h
    rw [hval, h, mul_zero, neg_zero, Circle.exp_zero, one_mul]
  have hlow : ∀ (v : Icc (0 : ℝ) 1) p, (v : ℝ) ≤ 1 / 3 → Ψ (v, p) = (v, p) := fun v p hv => by
    obtain ⟨⟨u, w⟩, rfl⟩ : ∃ x, c x = p := c.surjective p
    rw [hval, hρ0 _ hv, zero_mul, neg_zero, Circle.exp_zero, one_mul]
  have hhigh : ∀ (v : Icc (0 : ℝ) 1) p, 2 / 3 ≤ (v : ℝ) → Ψ (v, p) = (v, q.symm p) :=
    fun v p hv => by
      obtain ⟨⟨u, w⟩, rfl⟩ : ∃ x, c x = p := c.surjective p
      have e : q (c (u, Circle.exp (-(d (u : ℝ))) * w)) = c (u, w) := by
        rw [hq, ← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
      refine (hval v u w).trans (congrArg (Prod.mk v) ?_)
      rw [hρ1 _ hv, one_mul]
      exact (q.symm_apply_apply _).symm.trans (congrArg q.symm e)
  have hprof : ∀ t : EuclideanHalfSpace 1, t.1 0 < min ε 1 →
      collarProfile (Manifold.halfLineCoord t) ≤ 1 / 3 := fun t ht => by
    have h0 : 0 ≤ Manifold.halfLineCoord t := Manifold.halfLineCoord_nonneg t
    have : Manifold.halfLineCoord t < 1 := ht.trans_le (min_le_right _ _)
    unfold collarProfile
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [← Class.ofDiffeo_refl]
  refine Class.ofDiffeo_eq_of_forget (Eq.symm
    (Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2
      ⟨Ψ, min ε 1, lt_min hε one_pos, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
        fun p hp => ?_⟩))
  · exact hlow _ _ ((cylinderInCollar_fst p).le.trans (hprof p.1 hp))
  · refine hhigh _ _ (le_trans ?_ (cylinderOutCollar_fst p).ge)
    linarith [hprof p.1 hp]
  · have key : ∀ (v : Icc (0 : ℝ) 1) y, Ψ (v, S.inCollar (p.1, y)) = (v, S.inCollar (p.1, y)) :=
      fun v y => hfix v _ (hin _ (lt_of_lt_of_le hp (min_le_left _ _)))
    exact key _ _
  · have key : ∀ (v : Icc (0 : ℝ) 1) y,
        Ψ (v, S.outCollar (p.1, y)) = (v, S.outCollar (p.1, y)) :=
      fun v y => hfix v _ (hout _ (lt_of_lt_of_le hp (min_le_left _ _)))
    exact key _ _

end BordismPresentation
