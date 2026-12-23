import Canon.AlgebraicGeometry.Group.Algebraic.AdjointRepresentation
import Canon.Models.HeisenbergForm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational

noncomputable section

namespace AlgebraicGroup.DefinedOverExample

open CategoryTheory MonoidalCategory TensorProduct HeisenbergForm
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.LieBracket

/-- The `ε`-part of the image of `(3 + ε) ⊗ 2` is `2`: the map keeps `ε` (a map through the
constant part would give `0`).
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2 (sequence before Lemma
8.2.1; Remark 8.2.4); Kirillov, Introduction to Lie Groups and Lie Algebras, Example 4.8.
Catalogue: nt-def-adjoint-representation. -/
theorem epsPart_dualTensorToBase_three_add_eps :
    epsPart (CommAlgCat.of ℝ ℝ) ((dualTensorToBase ℚ (CommAlgCat.of ℝ ℝ)).hom
      (((TrivSqZeroExt.inl 3 : DualNumber ℚ) + DualNumber.eps) ⊗ₜ[ℚ]
        (2 : (CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ)))) = 2 := by
  rw [epsPart_dualTensorToBase]
  erw [epsPart_tmul]
  change (TrivSqZeroExt.snd ((TrivSqZeroExt.inl 3 : DualNumber ℚ) + DualNumber.eps)) • (2 : ℝ) = 2
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, DualNumber.snd_eps, zero_add]
  exact one_smul _ _

/-- The constant part of the image of `(3 + ε) ⊗ 2` is `6`.
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2 (sequence before Lemma
8.2.1; Remark 8.2.4).
Catalogue: nt-def-adjoint-representation. -/
theorem constPart_dualTensorToBase_three_add_eps :
    ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom ℝ ℝ ℝ) ▷ CommAlgCat.of ℝ ℝ) ≫
      (λ_ (CommAlgCat.of ℝ ℝ)).hom).hom ((dualTensorToBase ℚ (CommAlgCat.of ℝ ℝ)).hom
      (((TrivSqZeroExt.inl 3 : DualNumber ℚ) + DualNumber.eps) ⊗ₜ[ℚ]
        (2 : (CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ)))) = 6 := by
  have h := congrArg (fun φ => φ.hom (((TrivSqZeroExt.inl 3 : DualNumber ℚ) + DualNumber.eps) ⊗ₜ[ℚ]
      (2 : (CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ))))
    (dualTensorToBase_comp_constPart ℚ (CommAlgCat.of ℝ ℝ))
  refine h.trans ?_
  erw [constPart_tmul]
  change (TrivSqZeroExt.fst ((TrivSqZeroExt.inl 3 : DualNumber ℚ) + DualNumber.eps)) • (2 : ℝ) = 6
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, DualNumber.fst_eps, add_zero]
  refine (Algebra.smul_def (R := ℚ)
    (A := (CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ)) 3 2).trans ?_
  change (algebraMap ℚ ℝ 3 * 2 : ℝ) = 6
  rw [map_ofNat]
  norm_num

/-- The image of `(0, ε ⊗ 2, 0)` in `𝔤(ℝ)` has middle coordinate `ε ⊗ 2` in `ℝ[ε] ⊗_ℝ ℝ`.
See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem lieFormMap_xR :
    (show Heis (DualNumber ℝ ⊗[ℝ] ℝ) from (lieFormMap heisForm (CommAlgCat.of ℝ ℝ) xR).1).2.1 =
      (DualNumber.eps : DualNumber ℝ) ⊗ₜ[ℝ] (2 : ℝ) := by
  change (dualTensorToBase ℚ (CommAlgCat.of ℝ ℝ)).hom ((DualNumber.eps : DualNumber ℚ) ⊗ₜ[ℚ]
    (2 : (CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ))) = _
  have hε : @id (DualNumber ℝ) ((dualNumberToBase (K := ℝ) ℚ).hom DualNumber.eps) =
      DualNumber.eps := by
    rw [dualNumberToBase_apply]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  rw [dualTensorToBase_tmul]
  erw [hε]
  rfl

/-- `lieFormMap_adjointAt` at the Heisenberg group: `Φ(Ad₀(g₀) x) = Ad(g₀)(Φ x)` for
`g₀ = (1, 0, 0)` (not central) and `x = (0, ε ⊗ 2, 0)`.
See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem lieFormMap_adjointAt_heis :
    lieFormMap heisForm (CommAlgCat.of ℝ ℝ) (adjointAt heisForm.form _ g0R xR) =
      adjointAt (heis ℝ) (CommAlgCat.of ℝ ℝ) ((heisForm.hom.app (CommAlgCat.of ℝ ℝ)).hom g0R)
        (lieFormMap heisForm (CommAlgCat.of ℝ ℝ) xR) :=
  lieFormMap_adjointAt heisForm (CommAlgCat.of ℝ ℝ) g0R xR

/-- `Ad₀(1, 0, 0)` moves `(0, ε ⊗ 2, 0)`: its third coordinate is `ε ⊗ 2`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointAt_g0R_xR :
    (show Heis (DualNumber ℚ ⊗[ℚ]
        ((CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ))) from
      (adjointAt heisForm.form _ g0R xR).1).2.2 =
      (DualNumber.eps : DualNumber ℚ) ⊗ₜ[ℚ]
        (2 : (CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ)) := by
  rw [adjointAt_val]
  have key : ∀ g x : Heis (DualNumber ℚ ⊗[ℚ]
      ((CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ))),
      g.1 = 1 → g.2.1 = 0 → g.2.2 = 0 → x.1 = 0 → (g * x * g⁻¹).2.2 = x.2.2 + x.2.1 := by
    intro g x h1 h2 h3 hx
    change g.2.2 + x.2.2 + g.1 * x.2.1 + (-g.2.2 + g.1 * g.2.1) + (g.1 + x.1) * -g.2.1 = _
    rw [h1, h2, h3, hx]
    ring
  let hφ := (CommAlgCat.Hom.hom
    ((λ_ ((CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ))).inv ≫
      (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ) ▷
        (CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ))))
  refine (key _ _ (map_one hφ) (map_zero hφ) (map_zero hφ) rfl).trans ?_
  exact zero_add _

/-- The tie at the Heisenberg group: `r ⊗ x₀ ∈ 𝔤₀(ℝ)` goes to `r ⊗ e(1 ⊗ x₀) ∈ 𝔤(ℝ)`, for `r = 2`
and `x₀ = (0, ε, 0)`.
See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem lieFormMap_tie_heis :
    lieFormMap heisForm (CommAlgCat.of ℝ ℝ) (Additive.toMul
      ((lieVecAtEquiv ((CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ))
        (isAlgebraicGroup_form heisForm (isAlgebraicGroup_heis ℝ))).symm
        ((2 : (CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ)) ⊗ₜ[ℚ] toVec x0H))) =
      Additive.toMul ((lieVecAtEquiv (CommAlgCat.of ℝ ℝ) (isAlgebraicGroup_heis ℝ)).symm
        ((@id ℝ 2) ⊗ₜ[ℝ] lieBaseChangeEquiv heisForm (isAlgebraicGroup_heis ℝ)
          ((1 : ℝ) ⊗ₜ[ℚ] toVec x0H))) :=
  lieFormMap_lieVecAtEquiv_symm_tmul heisForm (isAlgebraicGroup_heis ℝ) _ 2 (toVec x0H)

/-- The adjoint representation is defined over `ℚ`, for the Heisenberg group over `ℝ` with its
`ℚ`-form: the square relating `Ad₀` on the `ℚ`-form and `Ad` on the group commutes.
See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRep_isDefinedOver_heis :
    Functor.whiskerLeft (CommAlgCat.restrictScalarsToBase ℚ)
        (adjointRep (isAlgebraicGroup_form heisForm (isAlgebraicGroup_heis ℝ))) ≫
        (glLieRationalStructure ℚ heisForm (isAlgebraicGroup_heis ℝ)).hom =
      heisForm.hom ≫ adjointRep (isAlgebraicGroup_heis ℝ) :=
  adjointRep_isDefinedOver heisForm (isAlgebraicGroup_heis ℝ)

/-- The square expressing that the adjoint representation is defined over `ℚ`, at the
`ℂ`-point `(i, 0, 0)`: `Ad(i, 0, 0)` on `ℂ ⊗ g` is the base change of `Ad₀(i, 0, 0)` on
`ℂ ⊗_ℚ g(ℚ)` (beyond `k`-points).
See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRep_isDefinedOver_heis_I :
    ((Functor.whiskerLeft (CommAlgCat.restrictScalarsToBase ℚ)
        (adjointRep (isAlgebraicGroup_form heisForm (isAlgebraicGroup_heis ℝ))) ≫
        (glLieRationalStructure ℚ heisForm (isAlgebraicGroup_heis ℝ)).hom).app
          (CommAlgCat.of ℝ ℂ)).hom gI =
      ((heisForm.hom ≫ adjointRep (isAlgebraicGroup_heis ℝ)).app (CommAlgCat.of ℝ ℂ)).hom gI :=
  congrArg (fun α => (α.app (CommAlgCat.of ℝ ℂ)).hom gI) adjointRep_isDefinedOver_heis

/-- The adjoint representation is defined over `ℚ`, stated in the library's words
(`RationalStructure.IsDefinedOver`) at the Heisenberg group.
See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRep_isDefinedOver'_heis :
    (rationalStructureOfGroup heisForm).IsDefinedOver
      (rationalStructureOfGroup (glLieRationalStructure ℚ heisForm (isAlgebraicGroup_heis ℝ)))
      (Functor.whiskerRight (adjointRep (isAlgebraicGroup_heis ℝ)) (forget GrpCat)) :=
  adjointRep_isDefinedOver' heisForm (isAlgebraicGroup_heis ℝ)

/-- The theorem `adjointRepresentation` at the Heisenberg group over `ℝ`, with its `ℚ`-form:
clauses (2) and (3).
See more: clay-harmonic-analysis-trace-formula, §3.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRepresentation_heis :
    (∀ x₀ : lieAlgebra heisForm.form,
      (ofVec (lieBaseChangeEquiv heisForm (isAlgebraicGroup_heis ℝ) ((1 : ℝ) ⊗ₜ[ℚ] toVec x₀))).1 =
        (heisForm.hom.app (CommAlgCat.of ℝ (DualNumber ℝ))).hom
          ((heisForm.form.map (dualNumberToBase ℚ)).hom x₀.1)) ∧
      (rationalStructureOfGroup heisForm).IsDefinedOver
        (rationalStructureOfGroup (glLieRationalStructure ℚ heisForm (isAlgebraicGroup_heis ℝ)))
        (Functor.whiskerRight (adjointRep (isAlgebraicGroup_heis ℝ)) (forget GrpCat)) :=
  (adjointRepresentation (isAlgebraicGroup_heis ℝ)).2.2 ℚ heisForm

/-- The theorem `adjointRepresentation` at the Heisenberg group over `ℝ`, clause (0): the target
`GL(g)` is an algebraic group.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRepresentation_heis_target :
    @IsAlgebraicGroup ℝ _ (Module.generalLinearGroupFunctor ℝ (LieVec (heis ℝ)))
      (isCorepresentable_glLieVec (isAlgebraicGroup_heis ℝ)) :=
  (adjointRepresentation (isAlgebraicGroup_heis ℝ)).1

/-- `GL_ℚ(ℚ²)` (on `ℚ × ℚ`) is an algebraic group.
See more: getz-hahn, Examples 2.4–2.5, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem isAlgebraicGroup_gl_rat_prod :
    @IsAlgebraicGroup ℚ _ (Module.generalLinearGroupFunctor ℚ (ℚ × ℚ))
      (isCorepresentable_gl_of_finite ℚ (ℚ × ℚ)) :=
  isAlgebraicGroup_gl_of_finite ℚ (ℚ × ℚ)

/-- The theorem `adjointRepresentation` at the Heisenberg group over `ℝ`, clause (1): the component
of `Ad` at `ℝ` is `Ad g = d(Int_g)` (the standing `adjoint`) on `1 ⊗ x`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRepresentation_heis_real :
    ∀ (g : (heis ℝ).obj (CommAlgCat.of ℝ ℝ)) (x : lieAlgebra (heis ℝ)),
      Units.val (α := Module.End ℝ (ℝ ⊗[ℝ] LieVec (heis ℝ)))
          (((adjointRep (isAlgebraicGroup_heis ℝ)).app (CommAlgCat.of ℝ ℝ)).hom g)
          ((1 : ℝ) ⊗ₜ[ℝ] toVec x) =
        (1 : ℝ) ⊗ₜ[ℝ] toVec (adjoint (heis ℝ) g x) :=
  (adjointRepresentation (isAlgebraicGroup_heis ℝ)).2.1

/-- The theorem `adjointRepresentation` at the Heisenberg group over `ℝ`, a value: `Ad(1, 0, 0)`
sends `1 ⊗ (0, ε, 0)` to `1 ⊗ (0, ε, ε)` (clause (1), then `g x g⁻¹` computed; a trivial `Ad`
would keep the third coordinate `0`, conjugation by `g⁻¹` would give `-ε`).
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRepresentation_heis_value :
    Units.val (α := Module.End ℝ (ℝ ⊗[ℝ] LieVec (heis ℝ)))
        (((adjointRep (isAlgebraicGroup_heis ℝ)).app (CommAlgCat.of ℝ ℝ)).hom gRe)
        ((1 : ℝ) ⊗ₜ[ℝ] toVec xRe) =
      (1 : ℝ) ⊗ₜ[ℝ] toVec (adjoint (heis ℝ) gRe xRe) ∧
    (show Heis (DualNumber ℝ) from (adjoint (heis ℝ) gRe xRe).1) =
      ((0, DualNumber.eps, DualNumber.eps) : DualNumber ℝ × DualNumber ℝ × DualNumber ℝ) := by
  refine ⟨(adjointRepresentation (isAlgebraicGroup_heis ℝ)).2.1 gRe xRe, ?_⟩
  rw [adjoint_val_eq_conj]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change algebraMap ℝ (DualNumber ℝ) 1 + 0 + -algebraMap ℝ (DualNumber ℝ) 1 = 0
    simp
  · change algebraMap ℝ (DualNumber ℝ) 0 + DualNumber.eps + -algebraMap ℝ (DualNumber ℝ) 0 =
      DualNumber.eps
    simp
  · change algebraMap ℝ (DualNumber ℝ) 0 + 0 + algebraMap ℝ (DualNumber ℝ) 1 * DualNumber.eps +
        (-algebraMap ℝ (DualNumber ℝ) 0 + algebraMap ℝ (DualNumber ℝ) 1 *
          algebraMap ℝ (DualNumber ℝ) 0) +
        (algebraMap ℝ (DualNumber ℝ) 1 + 0) * -algebraMap ℝ (DualNumber ℝ) 0 = DualNumber.eps
    simp

/-- `Int_g` of the Heisenberg group over `ℝ` at `g = (1, 0, 0)` (not central) is an automorphism,
with inverse `Int_{g⁻¹}`: the two composites `Int_g ≫ Int_{g⁻¹}` and `Int_{g⁻¹} ≫ Int_g` are the
identity.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem innerAut_heis_iso :
    innerAut (heis ℝ) gRe ≫ innerAut (heis ℝ) gRe⁻¹ = 𝟙 (heis ℝ) ∧
      innerAut (heis ℝ) gRe⁻¹ ≫ innerAut (heis ℝ) gRe = 𝟙 (heis ℝ) :=
  innerAut_comp_innerAut_inv gRe

/-- `(1, 0, 0)` is a `ℚ`-rational point of the Heisenberg group over `ℝ` for the underlying
`ℚ`-structure.
See more: clay-harmonic-analysis-trace-formula, §1, pdf p. 391 (k-structures).
Catalogue: nt-def-adjoint-representation. -/
theorem one_mem_rationalPoints :
    (show Heis ℝ from (1, 0, 0)) ∈ (rationalStructureOfGroup heisForm).rationalPoints :=
  ⟨show Heis ℚ from (1, 0, 0), Prod.ext (map_one (algebraMap ℚ ℝ))
    (Prod.ext (map_zero (algebraMap ℚ ℝ)) (map_zero (algebraMap ℚ ℝ)))⟩

/-- `(√2, 0, 0)` is not a `ℚ`-rational point of the Heisenberg group over `ℝ` for the underlying
`ℚ`-structure (a structure that kept all real points would fail this).
See more: clay-harmonic-analysis-trace-formula, §1, pdf p. 391 (k-structures).
Catalogue: nt-def-adjoint-representation. -/
theorem sqrt_two_not_mem_rationalPoints :
    (show Heis ℝ from (Real.sqrt 2, 0, 0)) ∉
      (rationalStructureOfGroup heisForm).rationalPoints := by
  rintro ⟨x, hx⟩
  have h1 : algebraMap ℚ ℝ (show Heis ℚ from x).1 = Real.sqrt 2 :=
    congrArg (fun y : Heis ℝ => y.1) hx
  exact irrational_sqrt_two ⟨(show Heis ℚ from x).1, h1⟩

/-- Evaluation at the unit `U = 2` of `1 × 1` matrices over `ℚ` sends `x + y` to `2 + 1/2`: `x`
goes to `U`, `y` to `U⁻¹` (a reading that sent both to `U` would give `4`).
See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinEval_two :
    glFinEval ℚ 1 (Units.map (Matrix.scalar (Fin 1) : ℚ →+* Matrix (Fin 1) (Fin 1) ℚ).toMonoidHom
        (Units.mk0 (2 : ℚ) two_ne_zero))
      (MvPolynomial.X (false, 0, 0) + MvPolynomial.X (true, 0, 0)) = 5 / 2 := by
  simp [glFinEval]
  norm_num

/-- The generic matrices `X` and `Y` are different (a reading with one generic matrix fails).
See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinMat_false_ne_true : glFinMat ℚ 1 false ≠ glFinMat ℚ 1 true := by
  intro h
  have h1 := congrFun (congrFun h 0) 0
  simp [glFinMat] at h1

/-- In the coordinate ring of `GL₁` over `ℚ`, `x y = 1`: the relations make `y` the inverse of `x`.
See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinRing_x_mul_y :
    (Ideal.Quotient.mk _ (MvPolynomial.X (false, 0, 0)) *
      Ideal.Quotient.mk _ (MvPolynomial.X (true, 0, 0)) : glFinRing ℚ 1) = 1 := by
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  refine Ideal.subset_span (Or.inl ⟨(0, 0), ?_⟩)
  simp [glFinMat, Matrix.mul_apply]

/-- The coordinate ring of `GL₁` over `ℚ` is not zero (the relations do not hold `1`): the point
`U = 2` is an algebra map from it to `ℚ`.
See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinRing_one_ne_zero : (1 : glFinRing ℚ 1) ≠ 0 := by
  intro h
  have h1 := congrArg ((glFinPoints ℚ 1 ℚ).symm (Units.map
    (Matrix.scalar (Fin 1) : ℚ →+* Matrix (Fin 1) (Fin 1) ℚ).toMonoidHom
      (Units.mk0 (2 : ℚ) two_ne_zero))) h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

/-- The algebra map out of the coordinate ring of `GL₁` at the point `U = 2` sends `y` to `1/2`.
See more: getz-hahn, Example 2.4, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinPoints_symm_two_y :
    (glFinPoints ℚ 1 ℚ).symm (Units.map
        (Matrix.scalar (Fin 1) : ℚ →+* Matrix (Fin 1) (Fin 1) ℚ).toMonoidHom
        (Units.mk0 (2 : ℚ) two_ne_zero))
      (Ideal.Quotient.mk _ (MvPolynomial.X (true, 0, 0))) = 1 / 2 := by
  simp [glFinPoints, glFinEval]

/-- The matrix of the automorphism `2` of `ℚ ⊗_ℚ ℚ¹` is `2` (a reading through the inverse would
give `1/2`).
See more: getz-hahn, Example 2.5, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinMatEquiv_two :
    ((glFinMatEquiv ℚ 1 ℚ (Units.map
        (algebraMap ℚ (Module.End ℚ (ℚ ⊗[ℚ] (Fin 1 → ℚ)))).toMonoidHom
        (Units.mk0 (2 : ℚ) two_ne_zero)) : (Matrix (Fin 1) (Fin 1) ℚ)ˣ) :
      Matrix (Fin 1) (Fin 1) ℚ) 0 0 = 2 := by
  rw [glFinMatEquiv_apply]
  simp [Algebra.algebraMap_eq_smul_one, TensorProduct.piScalarRightHom_tmul]

/-- The point of `GL₁` over `ℚ` that the corepresentation gives to the algebra map at `U = 2` has
matrix `2` (not `1/2`, the value at `y`).
See more: getz-hahn, Examples 2.4–2.5, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem glFinCorep_two :
    ((glFinMatEquiv ℚ 1 ℚ ((glFinCorep ℚ 1).homEquiv (Y := CommAlgCat.of ℚ ℚ)
        (CommAlgCat.ofHom ((glFinPoints ℚ 1 ℚ).symm (Units.map
          (Matrix.scalar (Fin 1) : ℚ →+* Matrix (Fin 1) (Fin 1) ℚ).toMonoidHom
          (Units.mk0 (2 : ℚ) two_ne_zero))))) : (Matrix (Fin 1) (Fin 1) ℚ)ˣ) :
      Matrix (Fin 1) (Fin 1) ℚ) 0 0 = 2 := by
  change ((glFinMatEquiv ℚ 1 ℚ ((glFinMatEquiv ℚ 1 ℚ).symm (glFinPoints ℚ 1 ℚ
    ((glFinPoints ℚ 1 ℚ).symm _))) : (Matrix (Fin 1) (Fin 1) ℚ)ˣ) :
      Matrix (Fin 1) (Fin 1) ℚ) 0 0 = 2
  rw [MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp

/-- `GL_ℚ(ℚ²)` (on the space `ℚ × ℚ`, no chosen basis) is corepresentable.
See more: getz-hahn, Example 2.5, pdf p. 7.
Catalogue: nt-def-adjoint-representation. -/
theorem isCorepresentable_gl_rat_prod :
    (Module.generalLinearGroupFunctor ℚ (ℚ × ℚ) ⋙ forget GrpCat).IsCorepresentable :=
  isCorepresentable_gl_of_finite ℚ (ℚ × ℚ)

/-- `GL(g(ℚ))`, `g(ℚ)` the Lie algebra of the Heisenberg group over `ℚ`, is corepresentable,
obtained from `isCorepresentable_glLie` alone (no previously registered instance is used).
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem isCorepresentable_glLie_heis :
    (Module.generalLinearGroupFunctor ℚ (LieVec heisForm.form) ⋙
      forget GrpCat).IsCorepresentable :=
  isCorepresentable_glLie heisForm (isAlgebraicGroup_heis ℝ)

/-- `GL(g)`, `g` the Lie algebra of the Heisenberg group over `ℝ`, is corepresentable.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
Catalogue: nt-def-adjoint-representation. -/
theorem isCorepresentable_glLieVec_heis :
    (Module.generalLinearGroupFunctor ℝ (LieVec (heis ℝ)) ⋙ forget GrpCat).IsCorepresentable :=
  isCorepresentable_glLieVec (isAlgebraicGroup_heis ℝ)

end AlgebraicGroup.DefinedOverExample
