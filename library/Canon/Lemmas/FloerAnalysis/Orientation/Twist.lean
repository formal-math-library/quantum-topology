/-
A coherent system of orientations twisted by a character of the classes of disks.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Twists of coherent systems

A sign for every class of disks that multiplies under gluing and does not change when spheres are
spliced in acts on coherent systems: this is how a difference in `Hom(H¹(Y; ℤ), ℤ/2)` is realised.

## Main definitions

* `FloerAnalysis.Orientation.twist o χ`: the system `o` times `χ`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- The system `o` multiplied by the signs `χ`, which are unchanged by sums with spheres and
multiply on representatives glued at a length beyond which the pieces are static, their frames
agreeing where they meet. -/
def twist (o : CoherentOrientation 𝒥 Tα Tβ)
    (χ : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄, WhitneyClass Tα Tβ (x : X) y → ℤˣ)
    (hglue : ∀ ⦃x y z : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
      (φ' : WhitneyClass Tα Tβ (y : X) z) (ψ : WhitneyClass Tα Tβ (x : X) z)
      (r r' : StripRep d X) (R T : ℝ), r.IsOver φ → r'.IsOver φ' → r.IsStaticBeyond R →
      r'.IsStaticBeyond R → (∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) →
      |R| ≤ T → (r.glue r' T).IsOver ψ → χ ψ = χ φ * χ φ')
    (hsphere : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ φ' : WhitneyClass Tα Tβ (x : X) y)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (n : ℕ)
      (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
      (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ),
      r.IsOver φ → r'.IsOver φ' → r.IsSphereSum J r' M p v → χ φ' = χ φ) :
    CoherentOrientation 𝒥 Tα Tβ where
  sign x y φ J r b := χ φ * o.sign φ J r b
  sign_eq_one_or x y φ J r b hJ hr hb := by
    rcases o.sign_eq_one_or φ J r b hJ hr hb with h | h <;>
      rcases Int.units_eq_one_or (χ φ) with h' | h' <;> simp [h, h']
  sign_mul_relSign x y φ J r b b' hJ hr hb hb' := by
    rw [o.sign_mul_relSign φ J r b b' hJ hr hb hb', mul_assoc]
  sign_transport := by
    intros
    rw [mul_left_comm]
    refine congrArg (_ * ·) ?_
    apply o.sign_transport <;> assumption
  sign_reframe := by
    intros
    refine congrArg (_ * ·) ?_
    apply o.sign_reframe <;> assumption
  sign_glue x y z φ φ' J r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8 := by
    obtain ⟨T₀, h⟩ := o.sign_glue φ φ' J r r' b b' R h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨max T₀ |R|, fun T hT ψ hψ => ?_⟩
    rw [h T ((le_max_left _ _).trans hT) ψ hψ,
      hglue φ φ' ψ r r' R T h2 h3 h4 h5 h6 ((le_max_right _ _).trans hT) hψ, Units.val_mul]
    simp only [StripRep.gluingSign]
    split_ifs <;> ring
  sign_sphereSum x y φ φ' J r r' b n M p v Q h1 h2 h3 h4 h5 h6 h7 := by
    rw [hsphere φ φ' J r r' n M p v h2 h3 h4,
      o.sign_sphereSum φ φ' J r r' b n M p v Q h1 h2 h3 h4 h5 h6 h7]

end FloerAnalysis.Orientation
