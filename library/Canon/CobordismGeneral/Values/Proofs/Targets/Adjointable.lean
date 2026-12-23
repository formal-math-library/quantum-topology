import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismGeneral.Values.Proofs.Targets.LastTwo

/-!
# Morphisms of every dimension of a target with adjoints are adjointable

In a complete n-fold Segal space with adjoints for `i`-morphisms, every `i`-morphism lies in the
set of all of them, each a left and a right adjoint up to paths, as invertible 2-cells are paths
by completeness. So it is adjointable, also in a diagram levelwise equivalent to the space, such
as a model read in its last three directions.

## Main results

* `CobordismGeneral.Values.isAdjointable_cells`
* `CobordismGeneral.Values.isAdjointable_lastThree`
-/

open CategoryTheory Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart

namespace CobordismGeneral.Values

variable {N : ℕ} {X X' : NUpleSimplicialSpace.{0} N}

/-- With adjoints for `i`-morphisms every `i`-morphism of a complete space is adjointable. -/
theorem isAdjointable_cells (hX : IsCompleteNFoldSegal X) {i : ℕ} (hiN : i < N)
    (hA : AdmitsAdjoints i X) (f : levelPoint (X.cells i) 1) : IsAdjointable (X.cells i) f := by
  refine ⟨Set.univ, trivial, fun g _ ↦ ?_⟩
  have hc := fun a ↦ DualPart.isCompleteSegalSpace_cells_row hiN (hX.2.2 ⟨i, hiN⟩) a
  have path : ∀ {x : HoArrow ((X.cells i).obj (op (.mk 1)))}, x.IsIso →
      SSet.π₀.mk x.src = SSet.π₀.mk x.tgt := fun hx ↦ π₀_eq_of_isIso_arrow (hc _) _ hx
  obtain ⟨⟨l, ω, hω, -, e, he, hs, ht⟩, ⟨r, ω', hω', ⟨e', he', hs', ht'⟩, -⟩⟩ := hA g
  have h := path he
  have h' := path he'
  rw [hs, ht] at h
  rw [hs', ht'] at h'
  exact ⟨⟨ω', hω', h'.symm, trivial⟩, ω, hω, h.symm, trivial⟩

/-- The same in a space that is levelwise equivalent to one with adjoints. -/
theorem isAdjointable_cells_of_levelwise (hX : IsCompleteNFoldSegal X) (F : X ⟶ X')
    (hF : ∀ k, HigherCat.IsWeakEquivalence (F.app k)) {i : ℕ} (hiN : i < N)
    (hA : AdmitsAdjoints i X) (f : levelPoint (X'.cells i) 1) :
    IsAdjointable (X'.cells i) f := by
  obtain ⟨u, hu⟩ :=
    (hF (op ((cellIndexFunctor i N).obj ((.mk 1), (.mk 0))))).bijective_mapπ₀.2 (SSet.π₀.mk f)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective u
  rw [SSet.mapπ₀_mk] at hu
  exact ((isAdjointable_cells hX hiN hA t).map (cellsMap i F)).congr hu

/-- **In the last three directions the morphisms of both kinds are adjointable** when the target
has adjoints. -/
theorem isAdjointable_lastThree {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
    (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ))) {i : ℕ} (hi : 0 < i)
    (hi3 : i < 3)
    (f : levelPoint (NUpleSimplicialSpace.cells i
      ((Functor.curry.obj (lastThree j ⋙ Local.model C)).obj (1 : ℕ))) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells i
      ((Functor.curry.obj (lastThree j ⋙ Local.model C)).obj (1 : ℕ))) f := by
  let F : C ⟶ Functor.curry.obj (Local.model C) :=
    Functor.currying.unitIso.hom.app C ≫
      Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  refine isAdjointable_cells_of_levelwise
    ((isSymmetricMonoidalComplete_lastThreeTarget j hC).2 (1 : ℕ))
    (((lastThreeTarget j).map F ≫ eqToHom (curry_lastThree j _).symm).app (1 : ℕ)) (fun k ↦ ?_)
    hi3 (hasAdjoints_lastThreeTarget j hA i hi hi3) f
  rw [NatTrans.comp_app, NatTrans.comp_app]
  refine (isWeakEquivalence_lastThreeTarget_map j F (fun m k ↦ ?_) _ k).comp
    (isWeakEquivalence_of_isIso _)
  exact (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, k)))

end CobordismGeneral.Values
