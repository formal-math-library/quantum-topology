/-
The skein algebra of genus two is the genus two spherical DAHA at equal parameters.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.Assembly
import Canon.Bridge.Proofs.Skein.GenusTwo.Classification
import Canon.DAHA.GenusTwo.Statements

/-!
# The skein algebra of genus two as the spherical DAHA at `q = t = A⁴`
-/

open scoped Manifold ContDiff

noncomputable section

namespace GenusTwoDAHA

/-- The skein algebra of a closed surface of genus two at `q = t = A⁴` is the genus two spherical
DAHA.

Route: four curves of a standard system form a full chain and the other two are determined by them,
so the skein algebra is that of the standard surface
(`GenusTwoDAHA.IsStandardLoopSystem.exists_algEquiv_model`). There the classes of the six curves
generate (`GenusTwoDAHA.IsStandardLoopSystem.adjoin_curveClass_eq_top`), because the twists about
five of them generate the mapping class group (`Skein.GenusTwo.adjoin_humphriesCurves_eq_top`;
Santharoubane and Humphries in the source), and they act on the skein module of the handlebody as
minus the six operators (`GenusTwoDAHA.exists_algHom_sphericalDAHA`), which gives the isomorphism
(`GenusTwoDAHA.IsStandardLoopSystem.exists_algEquiv_sphericalDAHA_of_modelEquiv`). The formulas of
Arthamonov and Shakirov for their operators on a basis are
`GenusTwoDAHA.isPieriModel_restrictedOperator`. In place of Le's theorem, that the action is
faithful, stands `Canon.StandardSurface.eq_zero_of_forall_apply_empty_twists`. Departures: the
source compares the two actions on the theta basis, by its formulas for the loops, found by
recoupling, and by the function `α` that changes the basis; here the operators are found from their
q-Serre relations and values on the cores, and faithfulness is detected at `A = -1` after twists. -/
theorem exists_skeinAlgebra_algEquiv_sphericalDAHA_proved {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    (Sg : Surface.ClosedOriented S 2) {C : Loop → Set S} (hC : IsStandardLoopSystem Sg C) :
    ∃ Φ : Skein.SkeinModule (Skein.thickenedOrientation Sg.orientation) (RatFunc ℚ)
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero) ≃ₐ[RatFunc ℚ]
        sphericalDAHA (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero),
      ∀ l : Loop, ∀ h : symmetricPolynomials (RatFunc ℚ),
        (((Φ (Skein.curveClass Sg.orientation (RatFunc ℚ)
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (C l))) :
            Module.End (RatFunc ℚ) (symmetricPolynomials (RatFunc ℚ))) h : RatFun (RatFunc ℚ)) =
          -knotOperator (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (Units.mk0 RatFunc.X RatFunc.X_ne_zero) l h := by
  obtain ⟨Ψ, hΨ⟩ := hC.exists_algEquiv_model (RatFunc ℚ) Canon.StandardSurface.ratVariable
  exact hC.exists_algEquiv_sphericalDAHA_of_modelEquiv Ψ hΨ

end GenusTwoDAHA
