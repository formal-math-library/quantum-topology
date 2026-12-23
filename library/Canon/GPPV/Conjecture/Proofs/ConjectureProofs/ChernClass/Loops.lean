/-
Classes of loops and characters of first homology, for the Chern class of a charge.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.Setup
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.SingularHomology.LoopChain
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Divisible

/-!
# Loops and characters

The class in `H₁(M; ℤ)` of the simplex that runs once around a closed curve, its agreement with
the class of the curve in the other part of the library, and characters that separate `H₁`.
-/

open AlgebraicTopology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace ConjectureProofs.GPPV

variable {M : Type} [TopologicalSpace M]

/-- The class of the simplex that runs once around a closed curve. -/
def circleClass (γ : C(Circle, M)) : H1 M :=
  cycleClass ℤ (singularChainComplexB ℤ M) 1
    (singularChainComplexB.ofSimplex ℤ 1 (γ.comp Circle.loopSimplex))

/-- The loop simplex in the second barycentric coordinate. -/
theorem loopSimplex_coe (s : stdSimplex ℝ (Fin 2)) :
    (Circle.loopSimplex s : ℂ) =
      Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I) := by
  rw [Circle.loopSimplex_apply, Circle.coe_exp]
  push_cast
  rfl

/-- The two first homology groups are isomorphic, compatibly with the classes of curves. -/
theorem exists_otherHom [PathConnectedSpace M] :
    ∃ f : Canon.singularHomology 1 M →+ H1 M,
      ∀ γ : C(Circle, M), f (Canon.loopHomologyClass γ) = circleClass γ := by
  let x₀ : M := Classical.arbitrary M
  let e := AddEquiv.ofBijective _ (Canon.hurewiczHom_bijective x₀)
  refine ⟨(Canon.abelianizedHomologyEquiv x₀).toAddMonoidHom.comp e.symm.toAddMonoidHom,
    fun γ => ?_⟩
  let q : Path (γ 1) x₀ := PathConnectedSpace.somePath _ _
  set g := fundamentalGroupMulEquivOfPath q (Canon.curveClass γ) with hg
  have h1 : Canon.loopHomologyClass γ = e (Canon.abelianizedClass g) := by
    show Canon.hurewiczHom (γ 1) (Canon.abelianizedClass (Canon.curveClass γ)) =
      Canon.hurewiczHom x₀ (Canon.abelianizedClass g)
    rw [Canon.hurewiczHom_eq_loopClass, Canon.hurewiczHom_eq_loopClass]
    exact (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ q _).symm
  have hrep : RepresentsLoop g γ := by
    refine (representsLoop_mulEquivOfPath_iff q).2 ?_
    exact representsLoop_fromPath _ γ fun t => rfl
  rw [h1]
  show Canon.abelianizedHomologyEquiv x₀ (e.symm (e _)) = _
  rw [e.symm_apply_apply, circleClass, ← symm_loopChain, cycleClass_loopChain hrep]
  exact Hurewicz.hurewiczAddEquiv_apply _ x₀ g

/-- Every homomorphism on first homology is a first cohomology class with the same values on
closed curves. -/
theorem exists_class_of_hom [PathConnectedSpace M] {G : Type} [AddCommGroup G]
    (χ : H1 M →+ G) :
    ∃ c : singularCohomologyB ℤ M G 1, ∀ γ : C(Circle, M),
      singularCohomologyB.evalLoop ℤ G (circleLoop γ) c = χ (circleClass γ) := by
  let x₀ : M := Classical.arbitrary M
  let h : Additive (FundamentalGroup M x₀) →+ G :=
    χ.comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x₀)
  refine ⟨(singularCohomologyOneEquivHom ℤ M G x₀).symm h, fun γ => ?_⟩
  have hrep : RepresentsLoop (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (γ 1) x₀)
      (Canon.curveClass γ)) γ := (representsLoop_mulEquivOfPath_iff _).2
    (representsLoop_fromPath _ γ fun t => rfl)
  rw [Manifold3.evalLoop_circleLoop_eq_of_representsLoop _ hrep]
  erw [LinearEquiv.apply_symm_apply]
  show χ _ = χ _
  rw [circleClass, ← symm_loopChain, cycleClass_loopChain hrep]

/-- Characters with values in `ℂ / ℤ` separate the elements of an abelian group. -/
theorem eq_of_forall_character {A : Type*} [AddCommGroup A] {a b : A}
    (h : ∀ χ : A →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ), χ a = χ b) : a = b := by
  by_contra hne
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (sub_ne_zero.2 hne)
  let j : AddCircle (1 : ℚ) →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ) :=
    QuotientAddGroup.map _ _ (Rat.castHom ℂ).toAddMonoidHom
      (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_comap.2
        (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by simp⟩)))
  have hj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun q => by
    induction q using QuotientAddGroup.induction_on with | _ q
    intro hq
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hq)
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩)
    simp only [zsmul_eq_mul, mul_one, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
      Rat.coe_castHom] at hn ⊢
    exact_mod_cast hn
  exact hχ ((map_eq_zero_iff j hj).1 (by
    rw [map_sub, map_sub]
    exact sub_eq_zero.2 (h (j.comp χ))))

end ConjectureProofs.GPPV
