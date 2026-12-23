import Canon.Lemmas.ComplementaryLemmas.DirectImage.Line
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

/-!
# The dual of the functions on the line

The functions on the line are the differential operators modulo the left multiples of `∂`. So their
only group of extensions by the operators lies in degree one: the operators modulo the right
multiples of `∂`. With the exchange of left and right modules `∂ ↦ -∂` this is the module of
functions again (`nonempty_dualityCohomology_line_iso`, `isZero_dualityCohomology_line`).
-/

noncomputable section

open CategoryTheory MulOpposite Polynomial

universe u

namespace ComplementaryLemmas.DirectImage

section value

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] (s : Algebra.SideChange k A)

/-- The exchange of right and left modules in the duality functor. -/
abbrev dualityRestrict : ModuleCat.{u} (End (operatorModule k A)) ⥤
    ModuleCat.{u} (Algebra.diffOp k A) :=
  ModuleCat.restrictScalars ((ModuleCat.endRingEquiv _).symm.toRingHom.comp
    ((RingEquiv.moduleEndSelf (Algebra.diffOp k A)).toRingHom.comp s.adjoint.symm.toRingHom))

variable {s} in
/-- The value at one of an endomorphism of the module of operators. -/
def endValue (φ : operatorModule k A ⟶ operatorModule k A) : Algebra.diffOp k A :=
  φ.hom (1 : Algebra.diffOp k A)

theorem endValue_mulRight (P : Algebra.diffOp k A) : endValue (mulRight k A P) = P := one_mul P

theorem mulRight_endValue (φ : operatorModule k A ⟶ operatorModule k A) :
    mulRight k A (endValue φ) = φ :=
  ModuleCat.hom_ext (LinearMap.ext fun P : Algebra.diffOp k A =>
    (φ.hom.map_smul P (1 : Algebra.diffOp k A)).symm.trans (congrArg φ.hom (mul_one P)))

/-- An endomorphism of the module of operators is a right multiplication. Its transpose, applied to
one, is a function. -/
def transposeValue : (dualityRestrict s).obj
    ((preadditiveYonedaObj (operatorModule k A)).obj (.op (operatorModule k A))) ⟶
      functionModule k A :=
  ModuleCat.ofHom (X := (dualityRestrict s).obj
    ((preadditiveYonedaObj (operatorModule k A)).obj (.op (operatorModule k A))))
    { toFun := fun φ => (s.adjoint (op (endValue φ))).1 1
      map_add' := fun φ ψ => by
        have h1 : endValue (φ + ψ) = endValue φ + endValue ψ := rfl
        have h2 := congrArg (fun P => P.1 1) (map_add s.adjoint (op (endValue φ)) (op (endValue ψ)))
        exact h2
      map_smul' := fun Q φ => by
        have h1 : s.adjoint (op (endValue φ * (s.adjoint.symm Q).unop)) =
            Q * s.adjoint (op (endValue φ)) := by
          rw [op_mul, map_mul, op_unop, AlgEquiv.apply_symm_apply]
        exact congrArg (fun P => P.1 1) h1 }

end value

section line

instance (k : Type u) [Field k] : Injective (lineSequence k).op.X₂ :=
  inferInstanceAs (Injective (Opposite.op (lineSequence k).X₂))

instance (k : Type u) [Field k] : Injective (lineSequence k).op.X₃ :=
  inferInstanceAs (Injective (Opposite.op (lineSequence k).X₁))

variable {k : Type u} [Field k] {s : Algebra.SideChange k k[X]}
  (hs : s.adjoint (op (lineDeriv k)) = -lineDeriv k)

/-- Composition with the multiplication by `∂` from the right. -/
abbrev precompDeriv (k : Type u) [Field k] :
    (preadditiveYonedaObj (operatorModule k k[X])).obj (.op (operatorModule k k[X])) ⟶
      (preadditiveYonedaObj (operatorModule k k[X])).obj (.op (operatorModule k k[X])) :=
  (preadditiveYonedaObj (operatorModule k k[X])).map (mulRight k k[X] (lineDeriv k)).op

theorem endValue_precompDeriv (φ : operatorModule k k[X] ⟶ operatorModule k k[X]) :
    endValue ((precompDeriv k).hom φ) = lineDeriv k * endValue φ := by
  exact (congrArg φ.hom ((one_mul (lineDeriv k)).trans (mul_one (lineDeriv k)).symm)).trans
    (φ.hom.map_smul (lineDeriv k) (1 : Algebra.diffOp k k[X]))

include hs

theorem precompDeriv_comp_transposeValue :
    (dualityRestrict s).map (precompDeriv k) ≫ transposeValue s = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun φ => by
    have h1 : s.adjoint (op (lineDeriv k * endValue φ)) =
        s.adjoint (op (endValue φ)) * -lineDeriv k := by
      rw [op_mul, map_mul, hs]
    refine (congrArg (fun P => (s.adjoint (op P)).1 1) (endValue_precompDeriv φ)).trans ?_
    rw [h1]
    change (s.adjoint (op (endValue φ))).1 (-derivative 1) = 0
    rw [derivative_one, neg_zero, map_zero]

theorem exact_transposeValue [CharZero k] :
    (ShortComplex.mk _ _ (precompDeriv_comp_transposeValue hs)).Exact :=
  (ShortComplex.moduleCat_exact_iff _).2 fun φ hφ => by
    obtain ⟨Q, hQ⟩ := exists_eq_funOp_add k (s.adjoint (op (endValue φ)))
    have h1 : (s.adjoint (op (endValue φ))).1 1 = 0 := hφ
    have h2 : funOp k (0 : k[X]) = 0 := Subtype.ext (map_zero (Algebra.lmul k k[X]))
    rw [h1, h2, zero_add] at hQ
    have h3 : lineDeriv k * -s.adjoint (op Q) = endValue φ := by
      rw [← s.adjoint_adjoint (endValue φ), hQ, op_mul, map_mul, hs]
      exact Subtype.ext (LinearMap.ext fun a => derivative_neg ((s.adjoint (op Q)).1 a))
    have h4 : endValue ((precompDeriv k).hom (mulRight k k[X] (-s.adjoint (op Q)))) =
        endValue φ := by
      rw [endValue_precompDeriv, endValue_mulRight, h3]
    exact ⟨mulRight k k[X] (-s.adjoint (op Q)), (mulRight_endValue _).symm.trans
      ((congrArg (mulRight k k[X]) h4).trans (mulRight_endValue φ))⟩

/-- The first right derived duality functor takes the functions on the line to themselves. -/
theorem nonempty_dualityCohomology_line_iso [CharZero k] :
    Nonempty ((Algebra.dualityCohomology s 1).obj (.op (functionModule k k[X])) ≅
      functionModule k k[X]) := by
  let F := preadditiveYonedaObj (operatorModule k k[X])
  have e₁ : (F.rightDerived 1).obj (lineSequence k).op.X₁ ≅
      Limits.cokernel (F.map (lineSequence k).op.g) :=
    rightDerivedOneIso F (shortExact_lineSequence k).op
  have e₂ : (F.rightDerived 1).obj (.op (functionModule k k[X])) ≅
      Limits.cokernel (precompDeriv k) := e₁
  have : Epi (transposeValue s) := (ModuleCat.epi_iff_surjective _).2 fun p =>
    ⟨mulRight k k[X] (funOp k p), by
      have h1 : s.adjoint (op (funOp k p)) = funOp k p := s.adjoint_of_mul p _ fun _ => rfl
      refine (congrArg (fun P => (s.adjoint (op P)).1 1) (endValue_mulRight _)).trans ?_
      rw [h1]
      exact mul_one (M := k[X]) p⟩
  exact ⟨(dualityRestrict s).mapIso e₂ ≪≫ Limits.PreservesCokernel.iso _ _ ≪≫
    (Limits.cokernelIsCokernel _).coconePointUniqueUpToIso (exact_transposeValue hs).gIsCokernel⟩

/-- No operator on the line is killed by `∂` on the left, so no nonzero map takes functions to
operators. -/
theorem isZero_hom_functionModule [CharZero k] :
    Limits.IsZero ((preadditiveYonedaObj (operatorModule k k[X])).obj
      (.op (functionModule k k[X]))) := by
  have h (φ : functionModule k k[X] ⟶ operatorModule k k[X]) : φ = 0 := by
    let P : Algebra.diffOp k k[X] := φ.hom (1 : k[X])
    have h1 : lineDeriv k * P = 0 := (φ.hom.map_smul (lineDeriv k) (1 : k[X])).symm.trans
      ((congrArg φ.hom derivative_one).trans (map_zero φ.hom))
    have h2 : s.adjoint (op P) * -lineDeriv k = 0 := by
      rw [← hs, ← map_mul, ← op_mul, h1, op_zero, map_zero]
    have h3 : s.adjoint (op P) = 0 := Subtype.ext <| LinearMap.ext fun p => by
      obtain ⟨q, rfl⟩ := exists_derivative_eq p
      have h4 : (s.adjoint (op P)).1 (-derivative q) = 0 := congrArg (fun P => P.1 q) h2
      rw [map_neg, neg_eq_zero] at h4
      exact h4
    have h5 : P = 0 := by rw [← s.adjoint_adjoint P, h3, op_zero, map_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun p : k[X] => ?_)
    have h6 := φ.hom.map_smul (funOp k p) (1 : k[X])
    exact (congrArg φ.hom (mul_one p).symm).trans
      (h6.trans ((congrArg (funOp k p • ·) h5).trans (smul_zero _)))
  exact @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun φ ψ => (h φ).trans (h ψ).symm⟩

/-- The other right derived duality functors take the functions on the line to zero. -/
theorem isZero_dualityCohomology_line [CharZero k] {j : ℕ} (hj : j ≠ 1) :
    Limits.IsZero ((Algebra.dualityCohomology s j).obj (.op (functionModule k k[X]))) := by
  let F := preadditiveYonedaObj (operatorModule k k[X])
  refine (dualityRestrict s).map_isZero ?_
  match j with
  | 0 => exact (isZero_hom_functionModule hs).of_iso (F.rightDerivedZeroIsoSelf.app _)
  | 1 => exact absurd rfl hj
  | j + 2 =>
    have h : Limits.IsZero ((F.rightDerived (j + 2)).obj (lineSequence k).op.X₁) :=
      isZero_rightDerived_add_two F (shortExact_lineSequence k).op j
    exact h

end line

end ComplementaryLemmas.DirectImage
