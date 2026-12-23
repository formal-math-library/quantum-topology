/-
A character of order three of the double branched cover of the trefoil.
-/
import Canon.Lemmas.CassonGordon.Trefoil.SurgeryModel
import Canon.Lemmas.CassonGordon.ZeroSurgery.Homology

/-!
# A character of the double cover

The homology of the surgery splits off the meridian, on which the character of the bundle
vanishes, so this character comes from one of the cover, which is not zero: the loop that carries
the fibre to its translate by the cusp has the value one.

## Main results

* `Knot.CassonGordon.Hex.exists_bundleCharacter_eq_one`.
* `Knot.CassonGordon.Hex.exists_coverCharacter`: the character of the cover.
-/

open Set AlgebraicTopology SingularHomology
open Knot.IsZeroSurgeryOfLift
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- **The character of the bundle takes the value one.** -/
theorem exists_bundleCharacter_eq_one : ∃ x : integralH1 Bundle, bundleCharacter x = 1 := by
  obtain ⟨c, hc⟩ := Manifold.FlatTorus.proj_surjective (d := 2) cusp
  let Γ : C(unitInterval, FlatTorus 3) :=
    ⟨fun t => proj (WithLp.toLp 2 ![(t : ℝ) * c 0, (t : ℝ) * c 1, 0]),
      Manifold.FlatTorus.continuous_proj.comp (by fun_prop)⟩
  have hg : Γ 1 = deck₃ (1, 0) (Γ 0) := by
    show proj (WithLp.toLp 2 ![((1 : unitInterval) : ℝ) * c 0, ((1 : unitInterval) : ℝ) * c 1, 0]) =
      deck₃ (1, 0) (proj (WithLp.toLp 2
        ![((0 : unitInterval) : ℝ) * c 0, ((0 : unitInterval) : ℝ) * c 1, 0]))
    rw [deck₃, fibre_proj₃]
    simp only [deck, ZMod.val_one, one_nsmul, ZMod.val_zero, Function.iterate_zero, id, ← hc]
    rw [← Manifold.FlatTorus.proj_add]
    funext i
    fin_cases i <;> simp [join₃, proj, pick]
  have hend : toBundle (Γ 1) = toBundle (Γ 0) := toBundle_eq_iff.2 ⟨(1, 0), hg.symm⟩
  -- the loop on the circle
  let f : ℝ → Bundle := fun t => toBundle (proj (WithLp.toLp 2 ![t * c 0, t * c 1, 0]))
  have hf : Continuous f := contMDiff_toBundle.continuous.comp
    (Manifold.FlatTorus.continuous_proj.comp (by fun_prop))
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let γ : C(Circle, Bundle) := ⟨fun v => AddCircle.liftIco 1 0 f (e.symm v),
    (AddCircle.liftIco_continuous
      (show f 0 = f (0 + 1) by rw [zero_add]; exact hend.symm) hf.continuousOn).comp
        e.symm.continuous⟩
  refine ⟨chainClass (Finsupp.single (circleSimplex γ) 1), ?_⟩
  refine bundleCharacter_circleSimplex (Γ := Γ) (fun t => ?_) hg
  show f t = AddCircle.liftIco 1 0 f (e.symm (Circle.exp (2 * π * t)))
  have he : e.symm (Circle.exp (2 * π * t)) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      div_one]
  rw [he]
  rcases (unitInterval.le_one t).eq_or_lt with h1 | h1
  · rw [h1, AddCircle.coe_period, ← QuotientAddGroup.mk_zero,
      AddCircle.liftIco_coe_apply (by simp)]
    exact hend
  · rw [AddCircle.liftIco_coe_apply ⟨t.2.1, by simpa using h1⟩]

/-- **A nonzero character of the cover.** -/
theorem exists_coverCharacter {o : Manifold.Orientation (𝓡 3) Cover}
    (h : IsSmoothCyclicBranchedCover 2 knot o coverProj) {oN : Manifold.Orientation (𝓡 3) Bundle}
    {μ : integralH1 Bundle} (hN : IsLiftMeridian knot o coverProj oN surgeryInclusion μ)
    (hμ : bundleCharacter μ = 0) :
    ∃ χ : integralH1 Cover →+ ZMod 3, χ ≠ 0 ∧
      ∀ x, χ (integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ x) =
        bundleCharacter (integralH1.map surgeryInclusion x) := by
  obtain ⟨Φ, hΦμ, hΦ⟩ := h.exists_addEquiv_zeroSurgery hN
  let χ : integralH1 Cover →+ ZMod 3 :=
    bundleCharacter.comp (Φ.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  have hsplit : ∀ z, χ (Φ z).1 = bundleCharacter z := fun z => by
    have hz : ((Φ z).1, (0 : ℤ)) = Φ (z - (Φ z).2 • μ) := by
      rw [map_sub, map_zsmul, hΦμ]
      exact Prod.ext (by simp [zsmul_zero]) (by simp)
    show bundleCharacter (Φ.symm ((Φ z).1, 0)) = _
    rw [hz, Φ.symm_apply_apply, map_sub, map_zsmul, hμ, smul_zero, sub_zero]
  refine ⟨χ, fun h0 => ?_, fun x => ?_⟩
  · obtain ⟨z, hz⟩ := exists_bundleCharacter_eq_one
    have := hsplit z
    rw [h0, hz] at this
    exact zero_ne_one this
  · rw [← hΦ x, hsplit]

end Knot.CassonGordon.Hex

end
