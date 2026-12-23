/-
The counit of a coend algebra as the counit of the coend of `X ⊗ X∨`.
-/
import Canon.CategoryTheory.Monoidal.Module.CoendCounit
import Canon.Lemmas.CategoryTheory.AdjointMate
import Canon.Lemmas.CategoryTheory.KaroubiLeftRigid
import Canon.Lemmas.CoendAlgebra.Closed
import Canon.TensorCat.ThreeModular

/-!
# Two forms of a coend, one counit

Let `A` be a braided category in which every object `X` has a left dual `X∨`, and let `F` be its
coend algebra `∫ V* ⊗ V`. As `(X∨)* = X`, the maps of the objects `V = X∨` make `F` the coend
`∫ X ⊗ X∨`, and the counits of the two coends are the same morphisms.

* `Checks.DualCoendCounit.leg F X`: the map `X ⊗ X∨ ⟶ F`.
* `Checks.DualCoendCounit.isDualCoend_leg`: with these maps `F` is the coend `∫ X ⊗ X∨`.
* `Checks.DualCoendCounit.isCoendCounit_iff`: a map of algebras from `F` to the unit object is the
  counit of the one coend exactly when it is that of the other.
-/

universe v u

namespace Checks.DualCoendCounit

open CategoryTheory MonoidalCategory BraidedCategory TensorCat
open CategoryTheory.LeftRigidCategory (leftDual)

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  [LeftRigidCategory A] (F : CoendAlgebra A)

/-- The map `X ⊗ X∨ ⟶ F` to the coend algebra: the one of `V = X∨`, whose right dual is `X`. -/
def leg (X : A) : X ⊗ (ᘁX : A) ⟶ F.X :=
  F.ι (ᘁX : A)

/-- The comparison of an object `V` that has a right dual with the chosen left dual of `V*`. -/
def toLeftDual (V : A) [HasRightDual V] : V ⟶ (leftDual (Vᘁ : A)).leftDual :=
  @leftAdjointMate A _ _ (Vᘁ : A) (Vᘁ : A) (leftDual _) ⟨V⟩ (𝟙 _)

omit [BraidedCategory A] in
/-- The comparison carries one evaluation to the other. -/
theorem toLeftDual_evaluation (V : A) [HasRightDual V] :
    (Vᘁ : A) ◁ toLeftDual V ≫ (leftDual (Vᘁ : A)).exact.evaluation = ε_ V (Vᘁ : A) := by
  refine (@leftAdjointMate_comp_evaluation A _ _ (Vᘁ : A) (Vᘁ : A) (leftDual _) ⟨V⟩ (𝟙 _)).trans ?_
  rw [id_whiskerRight, Category.id_comp]
  rfl

omit [BraidedCategory A] in
/-- The comparison is natural. -/
theorem comp_toLeftDual {V W : A} [HasRightDual V] [HasRightDual W] (f : V ⟶ W) :
    f ≫ toLeftDual W =
      toLeftDual V ≫ @leftAdjointMate A _ _ (Wᘁ : A) (Vᘁ : A) (leftDual _) (leftDual _) (fᘁ) := by
  have h₁ := @comp_leftAdjointMate A _ _ (Wᘁ : A) (Wᘁ : A) (Vᘁ : A) (leftDual _) ⟨W⟩ ⟨V⟩ (𝟙 _) (fᘁ)
  have h₂ := @comp_leftAdjointMate A _ _ (Wᘁ : A) (Vᘁ : A) (Vᘁ : A) (leftDual _) (leftDual _) ⟨V⟩
    (fᘁ) (𝟙 _)
  rw [Category.id_comp] at h₁
  rw [Category.comp_id] at h₂
  exact (congrArg (· ≫ toLeftDual W) (leftAdjointMate_rightAdjointMate f).symm).trans
    (h₁.symm.trans h₂)

/-- The map of an object `V` that has a right dual is that of the left dual of `V*`. -/
theorem ι_eq (V : A) [HasRightDual V] :
    F.ι V = (Vᘁ : A) ◁ toLeftDual V ≫ leg F (Vᘁ : A) := by
  have h := @CoendAlgebra.dinatural A _ _ _ F V (leftDual (Vᘁ : A)).leftDual _
    (@hasRightDualLeftDual A _ _ (Vᘁ : A) (leftDual _)) (toLeftDual V)
  have h' : @rightAdjointMate A _ _ V (leftDual (Vᘁ : A)).leftDual _
      (@hasRightDualLeftDual A _ _ (Vᘁ : A) (leftDual _)) (toLeftDual V) = 𝟙 (Vᘁ : A) :=
    @rightAdjointMate_leftAdjointMate A _ _ (Vᘁ : A) (Vᘁ : A) (leftDual _) ⟨V⟩ (𝟙 _)
  rw [h'] at h
  exact ((congrArg (· ≫ F.ι V) (id_whiskerRight (Vᘁ : A) V)).trans
    (Category.id_comp _)).symm.trans h

/-- The coend algebra, with the maps of the left duals, is the coend `∫ X ⊗ X∨`. -/
theorem isDualCoend_leg : IsDualCoend (𝟭 A) F.X (leg F) := by
  refine ⟨fun X Y f => ?_, fun Z g hg => ?_⟩
  · have h := F.dinatural (ᘁY : A) (ᘁX : A) (ᘁf)
    rwa [rightAdjointMate_leftAdjointMate] at h
  · obtain ⟨h, hh, hu⟩ := F.universal Z (fun V _ => (Vᘁ : A) ◁ toLeftDual V ≫ g (Vᘁ : A))
      fun V W _ _ f => by
        have h := hg (fᘁ)
        dsimp only [Functor.id_map, Functor.id_obj] at h
        rw [← whisker_exchange_assoc, h, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, comp_toLeftDual]
    refine ⟨h, fun L => ?_, fun h' hh' => hu h' fun V _ => ?_⟩
    · refine (hh (ᘁL : A)).trans ?_
      have h₁ : toLeftDual (ᘁL : A) = 𝟙 (ᘁL : A) := leftAdjointMate_id
      rw [h₁]
      exact (congrArg (· ≫ g L) (MonoidalCategory.whiskerLeft_id L (ᘁL : A))).trans
        (Category.id_comp _)
    · rw [ι_eq, Category.assoc, hh']

/-- **The counits agree.** A map of algebras from the coend algebra to the unit object is its
counit exactly when it is the counit of the coend `∫ X ⊗ X∨`. -/
theorem isCoendCounit_iff (ε : F.toMon ⟶ Mon.trivial A) :
    IsCoendCounit (𝟭 A) F.X (leg F) ε.hom ↔ F.IsCounit ε := by
  have he (X : A) : (𝟭 A).map (ε_ (ᘁX : A) X) ≫ Functor.OplaxMonoidal.η (𝟭 A) =
      ε_ (ᘁX : A) X := Category.comp_id _
  refine ⟨fun h V _ => ?_, fun h => ⟨isDualCoend_leg F, fun X => (h (ᘁX : A)).trans (he X).symm⟩⟩
  rw [ι_eq, ← toLeftDual_evaluation]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((h.2 (Vᘁ : A)).trans (he _)))

end Checks.DualCoendCounit
