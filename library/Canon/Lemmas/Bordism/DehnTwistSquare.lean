/-
The square of a Dehn twist is not the identity.
-/
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.DehnTwistClass
import Canon.Lemmas.Bordism.TwistExclusion

/-!
# The square of a Dehn twist

* `BordismB.TwoBordism.Class.IsDehnTwist.vcomp_self_ne_id`: the class of a Dehn twist is not its own
  inverse, as its square winds twice.
-/

open Set

namespace BordismB.TwoBordism.Class

/-- The class of a Dehn twist is not its own inverse. -/
theorem IsDehnTwist.vcomp_self_ne_id {M : ClosedOrientedManifold 1} {S : BordismB M M}
    {a : Class S S} (ha : a.IsDehnTwist) : vcomp a a ≠ id S := by
  obtain ⟨ψ, hψ, r, f, c, g, ⟨rfl, hr⟩, hc, hg, h0, h1, hrψ⟩ := ha
  obtain rfl := eq_of_heq hr
  obtain ⟨P, hP, rfl⟩ := hψ.exists_eq_ofDiffeo
  rw [vcomp_ofDiffeo]
  intro h
  have hz : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  let v : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  have hv : Continuous fun t => 2 * Real.pi * g (v t) :=
    continuous_const.mul (hg.continuous.comp (continuous_subtype_val.comp continuous_projIcc))
  have h := CollarDiffeo.lift_sub_eq_of_ofDiffeo_eq_id h
    ⟨fun x => (c.symm x).2, continuous_snd.comp c.symm.continuous⟩
    ⟨fun t => c (v t, (1 : Circle)), c.continuous.comp (continuous_projIcc.prodMk continuous_const)⟩
    ⟨(1 : Circle), (hc.2.1 _ _ _ (by simp [v, hz])).symm⟩
    ⟨f (1 : Circle), (hc.2.2 _ _ _ (by simp [v, hz])).symm⟩
    (L₀ := fun _ => 0) (L₁ := fun t => 2 * Real.pi * g (v t) + 2 * Real.pi * g (v t))
    continuous_const (hv.add hv)
    (fun t => Circle.exp_zero.trans
      (congrArg Prod.snd (c.symm_apply_apply (v t, (1 : Circle)))).symm)
    (fun t => ?_)
  · simp [v, h0.self_of_nhds, h1.self_of_nhds] at h
  · have key : P (P (c (v t, (1 : Circle)))) =
        c (v t, Circle.exp (2 * Real.pi * g (v t) + 2 * Real.pi * g (v t))) := by
      rw [hP, hP]
      refine (congrArg ψ (hrψ _ _)).trans ((hrψ _ _).trans (congrArg (fun z => c (v t, z)) ?_))
      change Circle.exp _ * (Circle.exp _ * 1) = _
      rw [mul_one, ← Circle.exp_add]
    exact ((congrArg (fun x => (c.symm x).2) key).trans
      (congrArg Prod.snd (c.symm_apply_apply _))).symm

end BordismB.TwoBordism.Class
