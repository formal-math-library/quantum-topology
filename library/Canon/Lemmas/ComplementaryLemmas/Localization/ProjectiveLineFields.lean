import Canon.Lemmas.ComplementaryLemmas.Localization.ProjectiveLine

/-!
# The vector fields of sl₂ on the projective line

On the affine line with coordinate `z` in the projective line, the elements `e`, `f` and `h` of
`sl₂` act as the vector fields `∂_z`, `-z² ∂_z` and `-2z ∂_z`.

## Main results

* `ComplementaryLemmas.Localization.bijective_lineCoordinate`: the functions on the affine line.
* `ComplementaryLemmas.Localization.actsOnLine_projectiveLineHom`: the action on the coordinate.
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry LieAlgebra.SpecialLinear
  MvPolynomial

namespace ComplementaryLemmas.Localization

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency.types false

section Proj

variable (k : Type u) [CommRing k]

/-- The affine line in the projective line where the first variable is invertible. -/
abbrev affineLine : (Proj (homogeneousSubmodule (Fin 2) k)).Opens :=
  Proj.basicOpen (homogeneousSubmodule (Fin 2) k) (X 0)

/-- The coordinate `x₁ / x₀` on the affine line. -/
def lineCoordinate : Γ(Proj (homogeneousSubmodule (Fin 2) k), affineLine k) :=
  (Proj.awayToSection (homogeneousSubmodule (Fin 2) k) (X 0)).hom
    (HomogeneousLocalization.mk ⟨1, ⟨X 1, isHomogeneous_X k 1⟩, ⟨X 0, isHomogeneous_X k 0⟩,
      Submonoid.mem_powers _⟩)

/-- The values of the coordinate on the affine line. -/
theorem evalAt_lineCoordinate (x : affineLine k) : evalAt x (lineCoordinate k) =
    HomogeneousLocalization.mk ⟨1, ⟨X 1, isHomogeneous_X k 1⟩, ⟨X 0, isHomogeneous_X k 0⟩, x.2⟩ :=
  rfl

/-- The coordinate times the first variable is the second variable. -/
theorem mul_val_lineCoordinate (x : affineLine k) :
    algebraMap (MvPolynomial (Fin 2) k) _ (X 0) * (evalAt x (lineCoordinate k)).val =
      algebraMap (MvPolynomial (Fin 2) k) _ (X 1) := by
  rw [evalAt_lineCoordinate, HomogeneousLocalization.val_mk]
  exact algebraMap_mul_mk _ _ _

/-- The action of a matrix on the coordinate. -/
theorem sectionDerivation_lineCoordinate (A : Matrix (Fin 2) (Fin 2) k)
    {a b : MvPolynomial (Fin 2) k} (ha : matrixDerivation A (X 0) = a)
    (hb : matrixDerivation A (X 1) = b)
    (p : Γ(Proj (homogeneousSubmodule (Fin 2) k), affineLine k))
    (hp : ∀ x : affineLine k, algebraMap (MvPolynomial (Fin 2) k) _ b =
      algebraMap (MvPolynomial (Fin 2) k) _ a * (evalAt x (lineCoordinate k)).val +
        algebraMap (MvPolynomial (Fin 2) k) _ (X 0) * (evalAt x p).val) :
    sectionDerivation (matrixHom k (Fin 2) A) (affineLine k) (lineCoordinate k) = p :=
  section_ext fun x ↦ HomogeneousLocalization.val_injective _ <| by
    have h := congrArg (localDerivation _ (matrixDerivation A)) (mul_val_lineCoordinate k x)
    rw [Derivation.leibniz, localDerivation_algebraMap, localDerivation_algebraMap, ha, hb,
      hp x] at h
    rw [evalAt_sectionDerivation, val_fractionDerivation,
      show (matrixHom k (Fin 2) A).1 = matrixDerivation A from rfl]
    refine (IsLocalization.map_units (M := x.1.asHomogeneousIdeal.toIdeal.primeCompl) _
      ⟨X 0, x.2⟩).mul_left_cancel ?_
    simp only [smul_eq_mul] at h
    linear_combination h

/-- The element `e` of `sl₂` acts on the coordinate as `∂_z`. -/
theorem e_lineCoordinate : sectionDerivation (matrixHom k (Fin 2) (.single 0 1 1)) (affineLine k)
    (lineCoordinate k) = 1 :=
  sectionDerivation_lineCoordinate k _ (a := 0) (b := X 0)
    (by simp [matrixDerivation_single])
    (by simp [matrixDerivation_single]) _ fun x ↦ by
      rw [map_zero, zero_mul, zero_add, map_one, HomogeneousLocalization.val_one, mul_one]

/-- The element `f` of `sl₂` acts on the coordinate as `-z² ∂_z`. -/
theorem f_lineCoordinate : sectionDerivation (matrixHom k (Fin 2) (.single 1 0 1)) (affineLine k)
    (lineCoordinate k) = -(lineCoordinate k * lineCoordinate k) :=
  sectionDerivation_lineCoordinate k _ (a := X 1) (b := 0)
    (by simp [matrixDerivation_single])
    (by simp [matrixDerivation_single]) _ fun x ↦ by
      rw [map_zero, map_neg, map_mul, HomogeneousLocalization.val_neg,
        HomogeneousLocalization.val_mul, ← mul_val_lineCoordinate k x]
      ring

/-- The element `h` of `sl₂` acts on the coordinate as `-2z ∂_z`. -/
theorem h_lineCoordinate : sectionDerivation
    (matrixHom k (Fin 2) (.single 0 0 1 - .single 1 1 1)) (affineLine k) (lineCoordinate k) =
      -(lineCoordinate k + lineCoordinate k) :=
  sectionDerivation_lineCoordinate k _ (a := X 0) (b := - X 1)
    (by simp [matrixDerivation_sub, matrixDerivation_single])
    (by simp [matrixDerivation_sub, matrixDerivation_single]) _ fun x ↦ by
      rw [map_neg, map_neg, map_add, HomogeneousLocalization.val_neg,
        HomogeneousLocalization.val_add, ← mul_val_lineCoordinate k x]
      ring

/-- The functions on the affine line are the polynomials in the coordinate. -/
theorem bijective_lineCoordinate : Function.Bijective (Polynomial.eval₂RingHom
    ((restrict le_top).comp (functionsOver (projStructureMap (homogeneousSubmodule (Fin 2) k))))
    (lineCoordinate k)) := by
  have h : Polynomial.eval₂RingHom ((restrict le_top).comp
      (functionsOver (projStructureMap (homogeneousSubmodule (Fin 2) k)))) (lineCoordinate k) =
    (Proj.awayToSection (homogeneousSubmodule (Fin 2) k) (X 0)).hom.comp
      ((projectiveLine.chartHom k 0).comp (Polynomial.eval₂RingHom C (X 0))) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, projectiveLine.chartHom, eval₂Hom_C]
      refine section_ext fun x ↦ HomogeneousLocalization.val_injective _ ?_
      rw [RingHom.comp_apply, evalAt_restrict]
      exact val_evalAt_functionsOver _ c ⟨x.1, trivial⟩
    · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, projectiveLine.chartHom, eval₂Hom_X',
        lineCoordinate]
      refine congrArg _ (HomogeneousLocalization.val_injective _ ?_)
      rw [val_coordinateFraction, HomogeneousLocalization.val_mk]
      rfl
  have h₁ : Polynomial.eval₂RingHom C (X 0) =
      ((MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm : Polynomial k →+* MvPolynomial (Fin 1) k) :=
    Polynomial.ringHom_ext (fun c ↦ by simp) (by simp)
  have : IsIso (Proj.awayToSection (homogeneousSubmodule (Fin 2) k) (X 0)) := by
    rw [← Proj.basicOpenIsoAway_hom _ _ (isHomogeneous_X k 0) one_pos]
    infer_instance
  rw [h, h₁]
  exact (ConcreteCategory.bijective_of_isIso
    (Proj.awayToSection (homogeneousSubmodule (Fin 2) k) (X 0))).comp
      ((projectiveLine.chartEquiv k 0).bijective.comp
        (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.bijective)

end Proj

variable {k : Type u} [CommRing k]

/-- The Lie algebra `sl₂` acts on an affine line in `X` with coordinate `z` by the vector fields
`∂_z` for `e`, `-z² ∂_z` for `f` and `-2z ∂_z` for `h`. -/
def ActsOnLine {X : Scheme.{u}} {ι : k →+* Γ(X, ⊤)}
    (φ : UniversalEnvelopingAlgebra k (sl (Fin 2) k) →+* (Scheme.diffOpSheaf X ι).obj.obj (op ⊤)) :
    Prop :=
  ∃ (W : X.affineOpens) (z : Γ(X, W.1)),
    Function.Bijective (Polynomial.eval₂RingHom ((restrict le_top).comp ι) z) ∧
    ∃ E F H : Scheme.diffOpFamilies X ι ⊤,
      (φ (.ι k (single 0 1 zero_ne_one 1)) = familyToSection ι ⊤ E ∧ E.1 ⟨W, le_top⟩ z = 1) ∧
      (φ (.ι k (single 1 0 one_ne_zero 1)) = familyToSection ι ⊤ F ∧
        F.1 ⟨W, le_top⟩ z = -(z * z)) ∧
      (φ (.ι k (singleSubSingle 0 1 1)) = familyToSection ι ⊤ H ∧ H.1 ⟨W, le_top⟩ z = -(z + z))

/-- The action of `sl₂` on the homogeneous spectrum of the polynomial ring in two variables. -/
theorem actsOnLine_projHom : ActsOnLine (projHom (homogeneousSubmodule (Fin 2) k)
    ((matrixHom k (Fin 2)).comp (sl (Fin 2) k).incl)) := by
  obtain ⟨E, hE, hE'⟩ := exists_projHom_ι _ ((matrixHom k (Fin 2)).comp (sl (Fin 2) k).incl)
    (single 0 1 zero_ne_one 1)
  obtain ⟨F, hF, hF'⟩ := exists_projHom_ι _ ((matrixHom k (Fin 2)).comp (sl (Fin 2) k).incl)
    (single 1 0 one_ne_zero 1)
  obtain ⟨H, hH, hH'⟩ := exists_projHom_ι _ ((matrixHom k (Fin 2)).comp (sl (Fin 2) k).incl)
    (singleSubSingle 0 1 1)
  refine ⟨⟨affineLine k, Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X k 0) one_pos⟩,
    lineCoordinate k, bijective_lineCoordinate k, E, F, H, ⟨hE, ?_⟩, ⟨hF, ?_⟩, ⟨hH, ?_⟩⟩
  · rw [hE']
    exact e_lineCoordinate k
  · rw [hF']
    exact f_lineCoordinate k
  · rw [hH']
    exact h_lineCoordinate k

/-- The action of `sl₂` on a scheme that is this homogeneous spectrum. -/
theorem actsOnLine_overHom {P : Over (Spec (.of k))}
    (hP : P = Over.mk (projStructureMap (homogeneousSubmodule (Fin 2) k))) :
    ActsOnLine (overHom hP ((matrixHom k (Fin 2)).comp (sl (Fin 2) k).incl)) := by
  subst hP
  exact actsOnLine_projHom

/-- The action of `sl₂` on the projective line. -/
theorem actsOnLine_projectiveLineHom : ActsOnLine (projectiveLineHom k) := actsOnLine_overHom _

end ComplementaryLemmas.Localization
