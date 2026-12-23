import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.ClassicalLanglands.Fourier.InducedSections
import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerMap
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.AffineResolution

/-!
# Recognition of induced D-modules

A map `f : M ⟶ N` of a quasi-coherent module to a left D-module presents `N` as `D ⊗ M` as soon as,
near every point, the monomials in the operators of a frame applied to `f` present the sections of
`N` on affine opens as copies of those of `M`.  So the direct image of a line bundle with a
connection is induced from the part without fibre coordinates.

## Main results

* `ClassicalLanglands.isIso_induceAction_adjunct_of_monomials`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

attribute [local instance] sectionsAlgebra

/-- **Monomials present an induced module.**  If every point has a basis of affine opens with a
frame whose monomials applied to `f` make the sections of `N` copies of those of `M`, the
adjunct `D ⊗ M ⟶ N` of `f` is invertible. -/
theorem isIso_induceAction_adjunct_of_monomials {M : X.left.Modules} [M.IsQuasicoherent]
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ (forgetAction X).obj N)
    (h : ∀ (x : X.left) (W : X.left.Opens), x ∈ W → ∃ U : X.left.Opens,
      (IsAffineOpen U ∧ ∃ (n : ℕ)
        (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
        (_ : ∀ r, Φ.coeff r = mulOn X U r),
        Function.Bijective (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
          AddMonoidHom.mk' (fun m : Γ(M, U) => operatorSMul N (Φ.opMonomial α) (f.app U m))
            fun m m' => (congrArg (operatorSMul N _) (map_add (f.app U).hom m m')).trans
              (operatorSMul_add N _ _ _))) ∧
      x ∈ U ∧ U ≤ W) :
    IsIso (((induceActionAdjunction X).homEquiv M N).symm f) := by
  let ψ := ((induceActionAdjunction X).homEquiv M N).symm f
  suffices IsIso ((forgetAction X).map ψ) from isIso_of_reflects_iso ψ (forgetAction X)
  refine Scheme.Modules.isIso_of_bijective_app_affine _ _ h ?_
  rintro U ⟨hU, n, Φ, hΦ, hb⟩
  have hi : Function.Bijective (inductionOfFrame Φ hΦ M) :=
    ⟨Function.LeftInverse.injective (inductionToFrame_inductionOfFrame Φ hΦ M), fun z =>
      ⟨inductionToFrame Φ hΦ M z, inductionToFrame_injective Φ hΦ M
        (inductionToFrame_inductionOfFrame Φ hΦ M _)⟩⟩
  let c := (((bijective_inductionSection M hU).comp hi).comp (Φ.bijective_tmul_opMonomial Γ(M, U)))
  refine (Function.Bijective.of_comp_iff _ c).1 (Eq.mp (congrArg Function.Bijective ?_) hb)
  refine funext fun y => ?_
  let g : Γ((forgetAction X).obj ((induceAction X).obj M), U) →+ _ :=
    (((forgetAction X).map ψ).app U).hom
  let s := (inductionSection M U).comp (inductionOfFrame Φ hΦ M)
  refine DFunLike.congr_fun (?_ : _ = (g.comp s).comp (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
    (TensorProduct.mk Γ(X.left, U) Φ.RightModule Γ(M, U)
      (Φ.toRight (Φ.opMonomial α))).toAddMonoidHom)) y
  refine Finsupp.addHom_ext fun α m => ?_
  refine (Finsupp.liftAddHom_apply_single _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (g.comp s) (Finsupp.liftAddHom_apply_single _ _ _).symm)
  exact (homEquiv_symm_app f (Φ.opMonomial α) m).symm

end ClassicalLanglands

end
