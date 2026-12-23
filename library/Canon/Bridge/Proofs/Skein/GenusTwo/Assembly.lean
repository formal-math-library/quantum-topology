/-
The skein algebra of a surface of genus two from that of the standard surface.
-/
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.GenusTwo.Generation
import Canon.Bridge.Proofs.Skein.GenusTwo.Model

/-!
# The skein algebra of a surface of genus two as the spherical DAHA

An isomorphism of skein algebras from the standard surface that carries the six model curves to
a standard system of six curves carries generation back to the model, so the skein algebra of
the surface is the spherical DAHA at `q = t = A⁴`.

## Main results

* `GenusTwoDAHA.IsStandardLoopSystem.exists_algEquiv_sphericalDAHA_of_modelEquiv`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace GenusTwoDAHA.IsStandardLoopSystem

open Canon.StandardSurface (ratVariable modelLoop ModelSkein modelClass isGeneric_variable)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {Sg : Surface.ClosedOriented S 2} {C : Loop → Set S}

/-- **From the standard surface to a standard system.**  An isomorphism of skein algebras from
the standard surface that carries the model curves to the six curves gives the isomorphism with
the spherical DAHA. -/
theorem exists_algEquiv_sphericalDAHA_of_modelEquiv (hC : IsStandardLoopSystem Sg C)
    (Ψ : Skein.SkeinModule (Skein.thickenedOrientation
        (Manifold.Orientation.ofOther (Canon.StandardCollar.orientation 2))) (RatFunc ℚ)
        ratVariable ≃ₐ[RatFunc ℚ]
      Skein.SkeinModule (Skein.thickenedOrientation Sg.orientation) (RatFunc ℚ) ratVariable)
    (hΨ : ∀ l, Ψ (Skein.curveClass (Manifold.Orientation.ofOther
        (Canon.StandardCollar.orientation 2)) (RatFunc ℚ) ratVariable (modelLoop l).range) =
      Skein.curveClass Sg.orientation (RatFunc ℚ) ratVariable (C l)) :
    ∃ Φ : Skein.SkeinModule (Skein.thickenedOrientation Sg.orientation) (RatFunc ℚ) ratVariable
        ≃ₐ[RatFunc ℚ] sphericalDAHA ratVariable ratVariable,
      ∀ l : Loop, ∀ h : symmetricPolynomials (RatFunc ℚ),
        (((Φ (Skein.curveClass Sg.orientation (RatFunc ℚ) ratVariable (C l))) :
            Module.End (RatFunc ℚ) (symmetricPolynomials (RatFunc ℚ))) h : RatFun (RatFunc ℚ)) =
          -knotOperator ratVariable ratVariable l h := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2))
    (Canon.HandlebodyProfile.Surface 2)
  let o := Manifold.Orientation.ofOther (Canon.StandardCollar.orientation 2)
  let e : ModelSkein ≃ₐ[RatFunc ℚ]
      Skein.SkeinModule (Skein.thickenedOrientation o) (RatFunc ℚ) ratVariable :=
    Skein.OtherBridge.skeinAlgebraEquiv (RatFunc ℚ) ratVariable o finrank_euclideanSpace_fin
  let Θ := e.trans Ψ
  have hΘ : ∀ l, Θ (modelClass (modelLoop l).flatLift) =
      Skein.curveClass Sg.orientation (RatFunc ℚ) ratVariable (C l) := fun l =>
    (congrArg Ψ (Skein.OtherBridge.algEquivOfThickens_skein o _
      (Skein.OtherBridge.skeinModuleEquiv_mk (Skein.thickenedOrientation o)
        (Skein.OtherBridge.finrank_thickening finrank_euclideanSpace_fin) (RatFunc ℚ) ratVariable)
      (modelLoop l))).trans (hΨ l)
  have hA : IsUnit ((ratVariable : RatFunc ℚ) ^ 2 - (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2) := by
    refine isUnit_iff_ne_zero.2 fun e => isGeneric_variable.bracket_ne_zero 1 0 zero_le_one le_rfl
      one_pos ?_
    simp only [qtBracket, zpow_one, zpow_zero, mul_one]
    rw [← e, Units.val_inv_eq_inv_val, inv_pow]
  have hgen : Algebra.adjoin (RatFunc ℚ)
      (range fun l => modelClass (modelLoop l).flatLift) = ⊤ := by
    refine Subalgebra.map_injective (f := Θ.toAlgHom) Θ.injective ?_
    rw [AlgHom.map_adjoin, ← range_comp,
      show Θ.toAlgHom ∘ (fun l => modelClass (modelLoop l).flatLift) =
        fun l => Skein.curveClass Sg.orientation (RatFunc ℚ) ratVariable (C l) from funext hΘ,
      hC.adjoin_curveClass_eq_top hA, Algebra.map_top]
    exact (AlgHom.range_eq_top _).2 Θ.surjective |>.symm
  obtain ⟨Φ, hΦ⟩ := Canon.StandardSurface.exists_algEquiv_sphericalDAHA hgen
  refine ⟨Θ.symm.trans Φ, fun l h => ?_⟩
  rw [← hΘ l, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hΦ l]
  rfl

end GenusTwoDAHA.IsStandardLoopSystem

end
