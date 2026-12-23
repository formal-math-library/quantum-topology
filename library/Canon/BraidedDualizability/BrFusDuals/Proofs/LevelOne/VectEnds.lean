/-
Adjoints of all 1-morphisms of a presented space from those at the category of vector spaces.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.UnitEnds
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.MarkedLevels

/-!
# Adjoints of 1-morphisms of a presented space from those at `Vect`

The unit of a presented space is the category of vector spaces. So all its 1-morphisms have
adjoints when every object has a dual and the 1-morphisms out of and into `Vect` have adjoints in
the homotopy bicategory.

## Main results

* `BraidedDualizability.admitsAdjointCells_one_of_vectEnds`
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace BraidedDualizability

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

/-- The levels over `⟨0⟩` of a symmetric monoidal Segal space are connected. -/
theorem subsingleton_π₀_obj_zero {n : ℕ} {T : SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
    (hT : IsSymmetricMonoidal T) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Subsingleton (SSet.π₀ ((T.obj (0 : ℕ)).obj K)) := by
  refine ⟨fun x y => (hT.2 0 K).bijective_mapπ₀.1 ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective ?_)
  exact Limits.Pi.hom_ext _ _ fun i => i.elim0

variable {k : Type u} [Field k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S B)

/-- **Adjoints of 1-morphisms from those at `Vect`.** -/
theorem admitsAdjointCells_one_of_vectEnds
    (dual : letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
      ∀ x : gammaLevel (hoPointsDiagram P.monoidal.1) 1, ∃ y, Nonempty (ExactPairing x y))
    (hOut : ∀ {Y : S.Obj}
      (f : oneBicatObj P ⟨BrTensCat.vect k, S.obj_vect⟩ ⟶ oneBicatObj P Y),
        (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f))
    (hIn : ∀ {X : S.Obj}
      (f : oneBicatObj P X ⟶ oneBicatObj P ⟨BrTensCat.vect k, S.obj_vect⟩),
        (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f)) :
    AdmitsAdjointCells ((B.obj (1 : ℕ)).cells 1) := by
  refine admitsAdjointCells_one_of_unitEnds P.monoidal dual fun c ⟨t, ht⟩ => ?_
  let V : S.Obj := ⟨BrTensCat.vect k, S.obj_vect⟩
  have hu : SSet.π₀.mk (mapPoint ((B ⋙ cellsFunctor 1 4).map (SegalGamma.unitHom (1 : ℕ))) t) =
      SSet.π₀.mk (levelObject (P.obj V)) := by
    obtain ⟨-, e, he⟩ := P.obj_vect
    refine (π₀_mk_app_eq _ ((subsingleton_π₀_obj_zero P.monoidal.1 _).elim (SSet.π₀.mk t)
      (SSet.π₀.mk (levelObject e)))).trans ?_
    refine Eq.trans ?_ (π₀_mk_degeneracy_congr
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he) _)
    exact congrArg SSet.π₀.mk (congrArg
      (fun u : (B.obj (0 : ℕ)).obj (op (zeroIndex 4)) ⟶
          (B.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 4).obj (⦋0⦌, ⦋0⦌))) => u.app (op ⦋0⦌) e)
      ((B.map (SegalGamma.unitHom (1 : ℕ))).naturality
        (toZero ((cellIndexFunctor 1 4).obj (⦋0⦌, ⦋0⦌))).op))
  have hR : ∀ x, ∃ r ∈ Set.range P.obj, IsEquivalentObj (B.obj (1 : ℕ)) r x :=
    fun x => (P.obj_essSurj x).elim fun X e => ⟨_, ⟨X, rfl⟩, e⟩
  have h₀ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 :=
    SimplexCategory.eq_const_of_zero _
  have h₁ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
    SimplexCategory.eq_const_of_zero _
  rcases ht with hs | he
  · obtain ⟨_, ⟨Y, rfl⟩, ey⟩ := exists_levelObject_π₀_eq P.complete (Set.range P.obj) hR
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) c)
    exact hasAdjointCells_of_ends P.complete
      ((congrArg (fun θ => SSet.π₀.mk (levelMap θ c)) h₀.symm).trans (hs.trans hu)) ey hOut
  · obtain ⟨_, ⟨X, rfl⟩, ex⟩ := exists_levelObject_π₀_eq P.complete (Set.range P.obj) hR
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) c)
    exact hasAdjointCells_of_ends P.complete ex
      ((congrArg (fun θ => SSet.π₀.mk (levelMap θ c)) h₁.symm).trans (he.trans hu)) hIn

end BraidedDualizability
