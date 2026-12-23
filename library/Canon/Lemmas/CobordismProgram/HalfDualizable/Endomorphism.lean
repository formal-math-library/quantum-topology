import Canon.CobordismProgram.HalfDualizable
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The invertible endomorphism of a half dualizable object

A morphism from the unit to `x ⊗ y`, for `y` dual to `x`, is the coevaluation followed by exactly
one endomorphism of `x`.  So half dualizability, where the coevaluation followed by some
automorphism `S ⊗ 1` is right adjoint to the evaluation, says that a right adjoint of the
evaluation has invertible endomorphism, or that some coevaluation is right adjoint to some
evaluation.

## Main results

* `CobordismProgram.coevaluation_comp_whiskerRight_mate`: a morphism from the unit out of its
  endomorphism.
* `CobordismProgram.isHalfDualizable_iff_mate`: a right adjoint with invertible endomorphism.
* `CobordismProgram.isHalfDualizable_iff_coevaluation`: some coevaluation is right adjoint to
  some evaluation.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

namespace CobordismProgram

section

universe v u
variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {x y : D}

/-- The morphism with endomorphism `g` is the coevaluation followed by `g`. -/
theorem coevaluation_comp_whiskerRight (p : ExactPairing x y) (g : x ⟶ x) :
    tensorRightHomEquiv (𝟙_ D) x y x ((λ_ x).hom ≫ g) = p.coevaluation' ≫ g ▷ y := by
  simp [tensorRightHomEquiv, ExactPairing.coevaluation, unitors_equal]

/-- A morphism from the unit is the coevaluation followed by its endomorphism of the first
object. -/
theorem coevaluation_comp_whiskerRight_mate (p : ExactPairing x y) (f : 𝟙_ D ⟶ x ⊗ y) :
    p.coevaluation' ≫ ((λ_ x).inv ≫ (tensorRightHomEquiv (𝟙_ D) x y x).symm f) ▷ y = f := by
  rw [← coevaluation_comp_whiskerRight, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

/-- A morphism from the unit is a coevaluation exactly when its endomorphism of the first object
is invertible. -/
theorem isIso_mate_iff_exists_coevaluation (p : ExactPairing x y) (f : 𝟙_ D ⟶ x ⊗ y) :
    IsIso ((λ_ x).inv ≫ (tensorRightHomEquiv (𝟙_ D) x y x).symm f) ↔
      ∃ q : ExactPairing x y, q.coevaluation' = f := by
  constructor
  · intro h
    exact ⟨@exactPairingCongrLeft _ _ _ x x y p
      (asIso ((λ_ x).inv ≫ (tensorRightHomEquiv (𝟙_ D) x y x).symm f)).symm,
      coevaluation_comp_whiskerRight_mate p f⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, q.coevaluation' ≫ T ▷ y = p.coevaluation' :=
      ⟨_, coevaluation_comp_whiskerRight_mate q p.coevaluation'⟩
    have hS := coevaluation_comp_whiskerRight_mate p q.coevaluation'
    set S := (λ_ x).inv ≫ (tensorRightHomEquiv (𝟙_ D) x y x).symm q.coevaluation' with hS'
    have inj : ∀ (r : ExactPairing x y) {g g' : x ⟶ x},
        r.coevaluation' ≫ g ▷ y = r.coevaluation' ≫ g' ▷ y → g = g' := fun r g g' h => by
      rw [← coevaluation_comp_whiskerRight r, ← coevaluation_comp_whiskerRight r] at h
      exact (cancel_epi (λ_ x).hom).1 ((tensorRightHomEquiv (𝟙_ D) x y x).injective h)
    exact ⟨T, inj p (by rw [comp_whiskerRight, reassoc_of% hS, hT, id_whiskerRight,
        Category.comp_id]),
      inj q (by rw [comp_whiskerRight, reassoc_of% hT, hS, id_whiskerRight, Category.comp_id])⟩

end

/-- An object is half dualizable exactly when, for some dual, an evaluation has a right adjoint
whose endomorphism of the object under the duality is invertible. -/
theorem isHalfDualizable_iff_mate {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) :=
      hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (_ : ExactPairing x' y)
        (f : 𝟙_ _ ⟶ x' ⊗ y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ ε_ x' y) f ∧
          IsIso ((λ_ x').inv ≫ (tensorRightHomEquiv (𝟙_ _) x' y x').symm f) := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  intro x'
  constructor
  · rintro ⟨y, p, S, hf⟩
    refine ⟨y, p, _, hf, ?_⟩
    refine (congrArg IsIso (?_ : _ = S.hom)).mpr S.isIso_hom
    rw [Iso.inv_comp_eq, Equiv.symm_apply_eq]
    exact (coevaluation_comp_whiskerRight p S.hom).symm
  · rintro ⟨y, p, f, hf, hs⟩
    refine ⟨y, p, asIso ((λ_ _).inv ≫ (tensorRightHomEquiv (𝟙_ _) _ y _).symm f), ?_⟩
    exact (congrArg (IsRightAdjointHom (C.obj (1 : ℕ)) _)
      (coevaluation_comp_whiskerRight_mate p f)).mpr hf

/-- **An evaluation adjoint to a coevaluation.** An object is half dualizable exactly when, for
some dual, some coevaluation is right adjoint to some evaluation turned around by the braiding;
the two need not satisfy the triangle identities with each other. -/
theorem isHalfDualizable_iff_coevaluation {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) :=
      hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p q : ExactPairing x' y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation') q.coevaluation' := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  refine (isHalfDualizable_iff_mate hC x).trans ?_
  constructor
  · rintro ⟨y, p, f, hf, hs⟩
    obtain ⟨q, rfl⟩ := (isIso_mate_iff_exists_coevaluation p f).1 hs
    exact ⟨y, p, q, hf⟩
  · rintro ⟨y, p, q, hf⟩
    exact ⟨y, p, _, hf, (isIso_mate_iff_exists_coevaluation p _).2 ⟨q, rfl⟩⟩

end CobordismProgram
