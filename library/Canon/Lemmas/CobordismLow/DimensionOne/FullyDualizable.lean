import Canon.HigherCat.DualizableCore
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.CobordismLow.DimensionOne.BarPairing
import Canon.Lemmas.CobordismLow.DimensionOne.DualizableSub
import Canon.Lemmas.CobordismLow.DimensionOne.HoDiagram

/-!
# The dualizable objects are the fully dualizable ones

For a symmetric monoidal Segal space, an object has a dual in the homotopy category exactly when
it is fully dualizable, that is, comes from a symmetric monoidal Segal space with duals. One
direction pushes a dual along the map; for the other the full part on the dualizable objects has
duals, as an exact pairing is an adjunction in the bar construction.

## Main results

* `CobordismLow.DualLink.hasDuals_iff_forall_isDualizable`
* `CobordismLow.DualLink.isDualizable_iff_isFullyDualizable`
* `CobordismLow.DualLink.dualizableCore_eq_fullyDualizableCore`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace CobordismLow.DualLink

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}

/-- A left adjoint in the bar construction is dualizable, its right adjoint a dual. -/
theorem isDualizable_of_isAdjointPair (hC : IsSymmetricMonoidal C) {x y : (C.obj (1 : ℕ)).Obj}
    (h : AdmitsAdjoints.IsAdjointPair ((deloopingSpace C).cells 1)
      (deloopingArrow C x) (deloopingArrow C y)) : IsDualizable hC x := by
  obtain ⟨W, ⟨c⟩, ⟨i⟩, -⟩ := (isAdjointPair_deloopingSpace_iff hC x y).1 h
  let m : MonoidalCategory (hoCat (C.obj (1 : ℕ))) :=
    (segalDiagram_hoDiagram hC).monoidalCategory
  obtain ⟨p⟩ := nonempty_exactPairing_of_adjunctionData (segalDiagram_hoDiagram hC) c
  exact (isDualizable_iff_hasRightDual hC x).2
    ((@nonempty_hasRightDual_congr (hoCat (C.obj (1 : ℕ))) inferInstance m _ _ i).1
      ⟨@HasRightDual.mk _ _ m _ _ p⟩)

/-- A symmetric monoidal Segal space has duals exactly when all its objects are dualizable. -/
theorem hasDuals_iff_forall_isDualizable (hC : IsSymmetricMonoidal C) :
    HasDuals C ↔ ∀ x, IsDualizable hC x := by
  let m : MonoidalCategory (hoCat (C.obj (1 : ℕ))) :=
    (segalDiagram_hoDiagram hC).monoidalCategory
  let s : SymmetricCategory (hoCat (C.obj (1 : ℕ))) :=
    (segalDiagram_hoDiagram hC).symmetricCategory
  constructor
  · intro h x
    obtain ⟨r, hr⟩ := (h.1 (deloopingArrow C x)).2
    obtain ⟨y, rfl⟩ := deloopingArrow_surjective C r
    exact isDualizable_of_isAdjointPair hC hr
  · refine fun h => ⟨fun f => ?_, fun j hj hj' => absurd hj' (by omega)⟩
    obtain ⟨x, rfl⟩ := deloopingArrow_surjective C f
    have key : ∀ a b : (C.obj (1 : ℕ)).Obj,
        Nonempty (ExactPairing (hoCat.mk a) (hoCat.mk b)) →
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace C).cells 1)
          (deloopingArrow C a) (deloopingArrow C b) := fun a b hab =>
      (isAdjointPair_deloopingSpace_iff hC a b).2
        (exists_adjunctionData_of_exactPairing (segalDiagram_hoDiagram hC) _ _ hab)
    have hx := (isDualizable_iff_hasRightDual hC x).1 (h x)
    obtain ⟨d'⟩ := (nonempty_hasRightDual_iff_hasLeftDual (hoCat.mk x)).1 hx
    obtain ⟨d⟩ := hx
    obtain ⟨r, hr⟩ := hoCat.mk_bijective.2 d.rightDual
    obtain ⟨l, hl⟩ := hoCat.mk_bijective.2 d'.leftDual
    exact ⟨⟨_, key l x ⟨hl ▸ d'.exact⟩⟩, ⟨_, key x r ⟨hr ▸ d.exact⟩⟩⟩

/-- In a symmetric monoidal Segal space the dualizable objects are the fully dualizable ones. -/
theorem isDualizable_iff_isFullyDualizable (hC : IsSymmetricMonoidal C)
    (x : (C.obj (1 : ℕ)).Obj) : IsDualizable hC x ↔ IsFullyDualizable C x := by
  constructor
  · intro hx
    obtain ⟨D, ι, hD, hfull, hfaith, hmem, himage⟩ := exists_dualizableSub hC
    obtain ⟨d, rfl⟩ := himage x hx
    exact ⟨D, ι, d, hD, (hasDuals_iff_forall_isDualizable hD).2 fun d' =>
        isDualizable_of_objMap hD hC ι hfull hfaith himage (hmem d'),
      isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.id _⟩⟩
  · rintro ⟨D, F, d, hD, hd, he⟩
    obtain ⟨i⟩ := nonempty_iso_of_isEquivalentObj he
    let _ := (hoSymmMonoidal hC).1
    exact (nonempty_hasRightDual_congr (C := hoCat (C.obj (1 : ℕ))) i).1
      (isDualizable_objMap hD hC F ((hasDuals_iff_forall_isDualizable hD).1 hd d))

/-- The space of dualizable objects is the space of fully dualizable objects. -/
theorem dualizableCore_eq_fullyDualizableCore (hC : IsSymmetricMonoidalComplete C) :
    dualizableCore hC = fullyDualizableCore C hC := by
  ext Δ s
  exact forall_congr' fun v => isDualizable_iff_isFullyDualizable hC.1 _

end CobordismLow.DualLink
