/-
Equivariant sheaves on the affine line with the coordinate of weight one.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Basic
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Point
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.WeightOneLine
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Free

/-!
# Equivariant sheaves on the affine line with the coordinate of weight one

The equivariant morphisms from the origin and to a point, and the sections of the origin as a
cokernel of twisted structure sheaves.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.weightOneLineOrigin`, `weightOneLineToPoint`
* `originSheaf`, `shortExact_originSheaf`
-/

open CategoryTheory Limits LaurentPolynomial LaurentCoaction CategoryTheory.Linear

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

/-- The value at the origin of a function of weight `d` has weight `d`. -/
theorem aeval_zero_mem_piece {d : ℤ} {f : Polynomial ℂ}
    (hf : f ∈ LaurentCoaction.piece weightOneCoaction d) :
    Algebra.ofId ℂ ℂ[T;T⁻¹] ((Polynomial.aeval (0 : ℂ)) f) =
      LaurentPolynomial.C ((Polynomial.aeval (0 : ℂ)) f) * T d := by
  by_cases h0 : d = 0
  · subst h0
    simp [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply]
  · have h : (Polynomial.aeval (0 : ℂ)) f = 0 := by
      rw [mem_piece_weightOneLine.1 hf]
      split_ifs with hd
      · rw [Polynomial.aeval_monomial, zero_pow (by omega), mul_zero]
      · exact map_zero _
    rw [h]
    simp

/-- The origin of the line. -/
def weightOneLineOrigin : Map point weightOneLine where
  base _ := PUnit.unit
  base_monotone := monotone_const
  app _ := Polynomial.aeval (0 : ℂ)
  natural _ _ := rfl
  equivariant U f := equivariant_of_piece (X := point) (Y := weightOneLine) (U := U)
    (V := PUnit.unit) (Polynomial.aeval (0 : ℂ))
    (fun _ _ hf => (mem_piece _).2 (aeval_zero_mem_piece hf)) f

/-- The constant functions have weight zero. -/
theorem algebraMap_mem_piece_weightOneLine {d : ℤ} {r : ℂ} (h : d ≠ 0 → r = 0) :
    Polynomial.C r ∈ LaurentCoaction.piece weightOneCoaction d := by
  refine mem_piece_weightOneLine.2 ?_
  by_cases h0 : d = 0
  · subst h0; simp
  · rw [h h0]; simp

/-- The line to a point. -/
def weightOneLineToPoint : Map weightOneLine point where
  base _ := PUnit.unit
  base_monotone := monotone_const
  app _ := Algebra.ofId ℂ (Polynomial ℂ)
  natural _ _ := rfl
  equivariant U f := equivariant_of_piece (X := weightOneLine) (Y := point) (U := U)
    (V := PUnit.unit) (Algebra.ofId ℂ (Polynomial ℂ)) (fun d (f : ℂ) hf =>
      algebraMap_mem_piece_weightOneLine fun h0 =>
        pointScalar_eq_zero (A := ⟨PUnit.unit, 0⟩) (B := ⟨PUnit.unit, d⟩) (Ne.symm h0)
          ⟨f, by rw [sub_zero]; exact hf, fun h => absurd le_rfl h⟩) f

/-- The coordinate is injective on twisted structure sheaves. -/
theorem mono_corepMap_coordHom (a : ℤ) :
    Mono (RightModule.corepMap ℂ (coordHom a)) := by
  refine ⟨fun g g' e => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext ?_⟩
  have h := congrArg (fun φ => φ.hom.app B x) e
  have h' : (Polynomial.X * (g.hom.app B x).1 : Polynomial ℂ) =
      Polynomial.X * (g'.hom.app B x).1 :=
    (coordHom_comp_val (g.hom.app B x)).symm.trans
      ((congrArg (fun z : lineAt a ⟶ B => z.1) h).trans (coordHom_comp_val (g'.hom.app B x)))
  exact mul_left_cancel₀ Polynomial.X_ne_zero h'

/-- The sections of the origin: functions modulo the coordinate. -/
abbrev originSheaf : weightOneLine.Modules :=
  cokernel (RightModule.corepMap ℂ (coordHom 0))

/-- The origin is cut out by the coordinate. -/
theorem shortExact_originSheaf :
    (ShortComplex.mk (RightModule.corepMap ℂ (coordHom 0)) (cokernel.π _)
      (cokernel.condition _)).ShortExact :=
  have := mono_corepMap_coordHom 0
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

end AlgebraicGeometry.GradedRingDiagram
