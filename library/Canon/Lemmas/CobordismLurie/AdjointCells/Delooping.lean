import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable

/-!
# Adjoints in the delooping of a symmetric monoidal Segal space

In the delooping of a symmetric monoidal Segal space the 1-morphisms are the objects, composed by
the tensor product, and the 2-morphisms are the morphisms.  So a 1-morphism has a right adjoint,
and likewise a left one, exactly when it is dualizable in the homotopy category.

## Main results

* `CobordismLurie.DeloopingAdjoints.exists_right_iff`, `exists_left_iff`.
-/

namespace CobordismLurie.DeloopingAdjoints

universe u

open CategoryTheory HigherCat
open CobordismLow CobordismLow.DualLink

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hC : IsSymmetricMonoidal C)

/-- An exact pairing of two objects makes an adjoint pair of the delooping. -/
theorem isAdjointPair_of_exactPairing {a b : (C.obj (1 : ℕ)).Obj}
    (h : letI : MonoidalCategory (hoCat (C.obj (1 : ℕ))) :=
        (segalDiagram_hoDiagram hC).monoidalCategory
      Nonempty (ExactPairing (hoCat.mk a) (hoCat.mk b))) :
    AdmitsAdjoints.IsAdjointPair ((deloopingSpace C).cells 1)
      (deloopingArrow C a) (deloopingArrow C b) :=
  (isAdjointPair_deloopingSpace_iff hC a b).2
    (exists_adjunctionData_of_exactPairing (segalDiagram_hoDiagram hC) _ _ h)

/-- A 1-morphism of the delooping has a right adjoint exactly when the object is dualizable. -/
theorem exists_right_iff (x : (C.obj (1 : ℕ)).Obj) :
    (∃ r, AdmitsAdjoints.IsAdjointPair ((deloopingSpace C).cells 1) (deloopingArrow C x) r) ↔
      IsDualizable hC x := by
  let m : MonoidalCategory (hoCat (C.obj (1 : ℕ))) :=
    (segalDiagram_hoDiagram hC).monoidalCategory
  refine ⟨fun ⟨r, hr⟩ => ?_, fun hx => ?_⟩
  · obtain ⟨y, rfl⟩ := deloopingArrow_surjective C r
    exact isDualizable_of_isAdjointPair hC hr
  · obtain ⟨d⟩ := (isDualizable_iff_hasRightDual hC x).1 hx
    obtain ⟨r, hr⟩ := hoCat.mk_bijective.2 d.rightDual
    exact ⟨_, isAdjointPair_of_exactPairing hC ⟨hr ▸ d.exact⟩⟩

/-- A 1-morphism of the delooping has a left adjoint exactly when the object is dualizable. -/
theorem exists_left_iff (x : (C.obj (1 : ℕ)).Obj) :
    (∃ l, AdmitsAdjoints.IsAdjointPair ((deloopingSpace C).cells 1) l (deloopingArrow C x)) ↔
      IsDualizable hC x := by
  let m : MonoidalCategory (hoCat (C.obj (1 : ℕ))) :=
    (segalDiagram_hoDiagram hC).monoidalCategory
  let s : SymmetricCategory (hoCat (C.obj (1 : ℕ))) :=
    (segalDiagram_hoDiagram hC).symmetricCategory
  refine ⟨fun ⟨l, hl⟩ => ?_, fun hx => ?_⟩
  · obtain ⟨y, rfl⟩ := deloopingArrow_surjective C l
    obtain ⟨W, ⟨c⟩, -, ⟨j⟩⟩ := (isAdjointPair_deloopingSpace_iff hC y x).1 hl
    obtain ⟨p⟩ := nonempty_exactPairing_of_adjunctionData (segalDiagram_hoDiagram hC) c
    exact (isDualizable_iff_hasRightDual hC x).2
      ((@nonempty_hasRightDual_congr (hoCat (C.obj (1 : ℕ))) inferInstance m _ _ j).1
        ((@nonempty_hasRightDual_iff_hasLeftDual (hoCat (C.obj (1 : ℕ))) inferInstance m
          inferInstance _).2 ⟨@HasLeftDual.mk _ _ m _ _ p⟩))
  · obtain ⟨d⟩ := (nonempty_hasRightDual_iff_hasLeftDual (hoCat.mk x)).1
      ((isDualizable_iff_hasRightDual hC x).1 hx)
    obtain ⟨l, hl⟩ := hoCat.mk_bijective.2 d.leftDual
    exact ⟨_, isAdjointPair_of_exactPairing hC ⟨hl ▸ d.exact⟩⟩

end CobordismLurie.DeloopingAdjoints
