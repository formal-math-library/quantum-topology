/-
Homomorphisms to the integers on the boundary torus of a 3-manifold.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertSlopes
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SlopeClass

/-!
# Homomorphisms to the integers on the boundary torus

In a compact oriented 3-manifold bounded by one torus any two homomorphisms to `ℤ` restrict to
dependent functionals on the classes of the torus: the intersection form of the torus vanishes on
restricted classes.

## Main results

* `Manifold3.CyclicSurgery.det_toAdd_torusClassHom_eq_zero`
-/

noncomputable section

open Set Topology AlgebraicTopology Module
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

namespace Manifold3.CyclicSurgery

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [ConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **Isotropy for one torus.** In a compact oriented 3-manifold bounded by one torus, two
homomorphisms to `ℤ` have determinant zero on the classes of that torus. -/
theorem det_toAdd_torusClassHom_eq_zero (hor : Manifold.IsOrientableB (𝓡∂ 3) X)
    (T : BoundaryTori X 1) (τ : C(Circle × Circle, X)) (hτ : ∀ z, T.torus 0 z = τ z)
    (φ φ' : FundamentalGroup X (τ (1, 1)) →* Multiplicative ℤ) :
    (φ (torusClassHom τ (.ofAdd (1, 0)))).toAdd * (φ' (torusClassHom τ (.ofAdd (0, 1)))).toAdd -
      (φ (torusClassHom τ (.ofAdd (0, 1)))).toAdd * (φ' (torusClassHom τ (.ofAdd (1, 0)))).toAdd =
        0 := by
  obtain ⟨o⟩ := hor
  have hX : TopManifold.IsTopologicalManifold 3 X :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have := hX.pathConnectedSpace
  obtain ⟨u, hu⟩ := T.exists_signs_sum_periodForm_eq_zero o
  obtain ⟨s, hs0, hs⟩ := exists_periodForm_map_flatTorusCircles
  set e := singularCohomologyOneTorusEquiv ℚ ℚ
  -- the class of a homomorphism has its values as periods
  have hclass : ∀ χ : FundamentalGroup X (τ (1, 1)) →* Multiplicative ℤ,
      ∃ a, e (singularCohomologyB.map ℚ ℚ 1 τ a) =
        ((((χ (torusClassHom τ (.ofAdd (1, 0)))).toAdd : ℤ) : ℚ),
          (((χ (torusClassHom τ (.ofAdd (0, 1)))).toAdd : ℤ) : ℚ)) := by
    intro χ
    set a := (singularCohomologyOneEquivHom ℚ X ℚ (τ (1, 1))).symm
      ((Int.castAddHom ℚ).comp (MonoidHom.toAdditiveLeft χ)) with ha
    have key : ∀ t : ℤ × ℤ, (t.1 : ℚ) * (e (singularCohomologyB.map ℚ ℚ 1 τ a)).1 +
        (t.2 : ℚ) * (e (singularCohomologyB.map ℚ ℚ 1 τ a)).2 =
          (((χ (torusClassHom τ (.ofAdd t))).toAdd : ℤ) : ℚ) := by
      intro t
      obtain ⟨p⟩ : Nonempty (Path (τ (1, 1)) (τ.comp (circlesCurve t.1 t.2) (Circle.exp 0))) :=
        PathConnectedSpace.joined _ _
      have h1 := singularCohomologyOneEquivHom_conj (τ (1, 1)) a p
      rw [ha, LinearEquiv.apply_symm_apply, ← ha, singularCohomologyB.map_comp,
        LinearMap.comp_apply, singularCohomologyOneCircle_map_circlesCurve] at h1
      refine h1.symm.trans (congrArg (fun w : Multiplicative ℤ => ((w.toAdd : ℤ) : ℚ)) ?_)
      refine (map_conj_loop_eq τ t (Path.refl _) χ p).trans (congrArg χ ?_)
      rw [Path.refl_symm, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
      rfl
    exact ⟨a, Prod.ext (by simpa using key (1, 0)) (by simpa using key (0, 1))⟩
  obtain ⟨a, ha⟩ := hclass φ
  obtain ⟨b, hb⟩ := hclass φ'
  have h := hu a b
  rw [Fin.sum_univ_one, show T.flatMap 0 = τ.comp
      (flatTorusCircles : C(Manifold.FlatTorus 2, Circle × Circle)) from
    ContinuousMap.ext fun z => hτ (flatTorusCircles z), singularCohomologyB.map_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, hs, ha, hb] at h
  have h' := ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left
    (Int.cast_ne_zero.2 (u 0).ne_zero))).resolve_left hs0)
  dsimp only at h'
  exact_mod_cast h'

end Manifold3.CyclicSurgery
