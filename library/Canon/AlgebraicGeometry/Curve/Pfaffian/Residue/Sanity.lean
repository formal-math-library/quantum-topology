import Canon.AlgebraicGeometry.Curve.Pfaffian.Residue

/-!
# Tests for the residue of a cover of a curve
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.DetCohomology
open ClassicalLanglands.CurveBridge ClassicalLanglands.DetCohomology.Lattice

namespace ComplementaryLemmas

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

/-- Every smooth projective curve over an algebraically closed field of characteristic zero has a
cover with a residue.
Catalogue: rt-def-pfaffian-line-bundle-2. -/
theorem nonempty_residueCover : Nonempty (ResidueCover f) := by
  have := ClassicalLanglands.CurveBridge.isIntegral f
  obtain ⟨C⟩ := nonempty_twoChartCover f
  let _ : ∀ U : X.Opens, Algebra k Γ(X, U) := fun U => (constants f U).toAlgebra
  let _ : ∀ U : X.Opens, Module k Γ(Scheme.canonicalBundle f, U) := fun U =>
    Module.compHom _ (constants f U)
  obtain ⟨v, i₀, i₁, w₀, w₁, P, hv, hi₀, hi₁, hw₀, hw₁, hP, ⟨n, F, hF⟩, -⟩ :=
    ClassicalLanglands.DetCohomology.exists_curveDuality C
  refine ⟨{
    minus := C.U₀
    plus := C.U₁
    isAffineOpen_minus := C.isAffineOpen₀
    isAffineOpen_plus := C.isAffineOpen₁
    isAffineOpen_inf := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
    sup_eq_top := C.sup_eq_top
    residue := (P.B 1).toAddMonoidHom
    residue_smul := fun c w => (P.B 1).map_smul c w
    residue_minus := fun w => ?_
    residue_plus := fun w => ?_
    residue_ne_zero := fun h => ?_ }⟩
  · have := (P.perp₀ (w₀ w)).2 ⟨w, rfl⟩ 1
    rwa [hw₀, AlgHom.toLinearMap_apply, map_one] at this
  · have := (P.perp₁ (w₁ w)).2 ⟨w, rfl⟩ 1
    rwa [hw₁, AlgHom.toLinearMap_apply, map_one] at this
  · have := C.nonempty_inf
    have : Nontrivial Γ(X, C.U₀ ⊓ C.U₁) := inferInstance
    refine one_ne_zero (α := Γ(X, C.U₀ ⊓ C.U₁)) ?_
    have h₁ : F.c 1 = 0 := Finsupp.ext fun p =>
      (P.form_dualVec F p 1).symm.trans (DFunLike.congr_fun h (P.dualVec F p))
    have := F.sum_eq 1
    rwa [h₁, map_zero, eq_comm] at this

end ComplementaryLemmas
