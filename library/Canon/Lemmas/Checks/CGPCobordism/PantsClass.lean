/-
The cohomology class of the three-dimensional pants is zero exactly at the odd levels.
-/
import Canon.Lemmas.CGP.Pants.ClassUnique

/-!
# The class of the pants

The only condition on the class of a three-dimensional pants, besides its vanishing on the southern
paths, comes from the ribbons coloured by `V_0`, whose degree is the class of `r - 1` modulo `2`.
So the class is zero exactly when the level `r` is odd.

## Main results

* `Checks.PantsClass.cohomologyClass_eq_zero_iff`: the class of a pants is zero exactly for odd `r`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP CGP.DecoratedCobordism QuantumGroup.UnrolledSl2 RibbonGraphB Set

namespace Checks.PantsClass

variable {r : ℕ} [NeZero r] {k l j : ℤ} {h : j = k + l}
  {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)}

/-- The degree of `V_0` is zero exactly for odd `r`. -/
theorem hasDegree_zero_iff : WeightModuleB.hasDegree r 0 (typicalModule r 0) ↔ Odd r := by
  refine ⟨fun h => ?_, hasDegree_zero_typicalModule_zero⟩
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff _).1
    ((hasDegree_typicalModule_iff r 0 0).1 h).symm
  have h1 : ((k * 2 : ℤ) : ℂ) = ((r - 1 : ℤ) : ℂ) := by
    simpa [zsmul_eq_mul] using hk
  have h2 : k * 2 = (r : ℤ) - 1 := by exact_mod_cast h1
  have h3 : Odd (r : ℤ) := ⟨k, by omega⟩
  exact_mod_cast h3

/-- **The class of a pants is zero exactly at the odd levels.** -/
theorem cohomologyClass_eq_zero_iff (hM : M.IsPants k l j h) :
    M.cohomologyClass = 0 ↔ Odd r := by
  obtain ⟨ι, hι, ⟨ε, hε, hcol⟩, hfig, hsouth, -⟩ := hM
  -- around each segment of the axis the class takes the opposite of the degree of `V_0`
  have key : ∀ x₀ ∈ ({-7 / 2, 0, 7 / 2} : Set ℝ), ∃ f : C(Circle, ↥(M.graph.support)ᶜ),
      (∀ z, ι (f z).1 = segCircle x₀ z) ∧ ∃ (z : Circle) (δ : Path z z),
        Circle.fundamentalGroupEquiv z
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
          Multiplicative.ofAdd (-1) ∧
        WeightModuleB.hasDegree r (-relativeCohomology.evalLoop ℤ
          (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ (δ.map f.continuous) M.cohomologyClass)
          (typicalModule r 0) := fun x₀ hx₀ => by
    obtain ⟨f, hf, ρ, hcolρ, hdisc⟩ := exists_circle_of_pants hι hε hcol hfig hx₀
    obtain ⟨hn, p, u, v, y, ζ, h1, h2, h3, hdeg⟩ := M.compatible ρ
    obtain ⟨z, δ, hδ, heval⟩ := hdisc hn p u v y ζ h1 h2 h3
    exact ⟨f, hf, z, δ, hδ, by rwa [← heval, ← hcolρ]⟩
  constructor
  · intro h0
    obtain ⟨f, -, z, δ, -, hdeg⟩ := key 0 (by simp)
    rw [h0, map_zero, neg_zero] at hdeg
    exact hasDegree_zero_iff.1 hdeg
  · intro hr
    refine (cohomologyClass_eq_of_pants_of_circles hι hε hcol hfig hsouth 0
      (fun _ _ _ _ _ _ => map_zero _) fun x₀ hx₀ g hg z δ hδ => ?_).symm
    obtain ⟨f, hf, w, ζ, hζ, hdeg⟩ := key x₀ hx₀
    obtain rfl : g = f :=
      ContinuousMap.ext fun w => Subtype.ext (hι.2.1 ((hg w).trans (hf w).symm))
    have h1 := (hasDegree_typicalModule_iff r 0 _).1 hdeg
    have h2 := (hasDegree_typicalModule_iff r 0 0).1 (hasDegree_zero_typicalModule_zero hr)
    rw [map_zero, puncturedDisc.evalLoop_map_circle_eq_of_winding_eq _ g δ ζ (hδ.trans hζ.symm)]
    exact (neg_eq_zero.1 (h1.trans h2.symm)).symm

end Checks.PantsClass
