/-
The closure theorem from the partners of vectors and the dimensions.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Assembly
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Main

/-!
# The closure theorem from its two inputs

A modular category is idempotent complete, so the categorical conclusions hold, and dual graphs
have the figures of their systems.  The closure theorem in the form in which it is stated thus
follows from two inputs: the vectors of a state sum have partners with the same closings, and the
spaces of the model surfaces are no bigger than those of the state sum.

## Main results

* `FieldTheoryResults.Orbifold.isReshetikhinTuraev_of_partners`: the theorem from the two inputs.
* `FieldTheoryResults.Orbifold.finrank_le_of_closed_values`: the second input in characteristic zero.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (monoidalCategory braidedCategory
  rightRigidCategory)

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

/-- **In characteristic zero equal closed values bound the dimensions** of the spaces of the
theory of the bimodules with crossings. -/
theorem finrank_le_of_closed_values {k : Type v} [Field k] [CharZero k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C]
    {θ : 𝟭 C ≅ 𝟭 C} {s : k} {D : SpecialOrbifoldDatum k θ} (Z' : RTTheory k (orbifoldTwist D) s)
    {obj : BordismB.ExtendedSurface → ModuleCat.{v} k}
    {map : ∀ {S T : BordismB.ExtendedSurface}, BordismB.ExtendedBordismB S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : BordismB.ExtendedSurface, obj S ⊗ obj T ≅ obj (S.sum T)}
    {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj BordismB.ExtendedSurface.empty}
    (H : IsPlainTheory obj map μ unit)
    (heq : ∀ X, unit.hom ≫ map X ≫ unit.inv =
      Z'.unit.hom ≫ Z'.map (plainBordism X) ≫ Z'.unit.inv) (S : BordismB.ExtendedSurface) :
    Module.finrank k (Z'.obj (DecoratedSurface.ofExtended S)) ≤ Module.finrank k (obj S) :=
  (finrank_eq_of_closed_values H (isPlainTheory_plainBordism Z') heq S).2.ge

/-- **The closure theorem from its two inputs**, with the hypotheses of its statement. -/
theorem isReshetikhinTuraev_of_partners {k : Type v} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (θ : 𝟭 C ≅ 𝟭 C) (hC : TensorCat.IsModular k θ) (r : k)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (D : SpecialOrbifoldDatum k θ) (hD : D.IsSimple)
    (hpartners : ∀ [IsIdempotentComplete C] (Z : RTTheory k θ r) (V : StateValues D Z)
      (hV : IsStateSum D Z V),
      (∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
        (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
        (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
        ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ') →
      ∀ Z' : RTTheory k (orbifoldTwist D) (D.sqrtDim r), HasPartners hV Z')
    (hdim : ∀ [IsIdempotentComplete C] (Z : RTTheory k θ r) (V : StateValues D Z)
      (hV : IsStateSum D Z V) (Z' : RTTheory k (orbifoldTwist D) (D.sqrtDim r)),
      (∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
        (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
        (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
        ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ') →
      IsPlainTheory hV.imageSpace (fun {_ _} W => hV.imageMap W) hV.imageTensor hV.imageUnit →
      (∀ X, hV.imageUnit.hom ≫ hV.imageMap X ≫ hV.imageUnit.inv =
        Z'.unit.hom ≫ Z'.map (plainBordism X) ≫ Z'.unit.inv) →
      ∀ g, Module.finrank k (Z'.obj (DecoratedSurface.ofExtended (atomSurface g))) ≤
        Module.finrank k (hV.imageSpace (atomSurface g))) :
    ∃ (_ : MonoidalCategory D.CrossingObject) (_ : BraidedCategory D.CrossingObject)
      (_ : RightRigidCategory D.CrossingObject) (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
      (L : (SpecialOrbifoldDatum.CrossingObject.forget D).LaxMonoidal),
      D.IsCanonicalStructure θ' L ∧ TensorCat.IsModular k θ' ∧
      D.sqrtDim r ≠ 0 ∧ D.sqrtDim r ^ 2 = TensorCat.premodularDim k θ' ∧
      Nonempty (RTTheory k θ r) ∧ Nonempty (RTTheory k θ' (D.sqrtDim r)) ∧
      ∀ (Z : RTTheory k θ r) (Z' : RTTheory k θ' (D.sqrtDim r)),
        Nonempty (OrbifoldRTTheory D Z) ∧ ∀ O : OrbifoldRTTheory D Z,
          (∀ S, Module.Finite k (O.obj S)) ∧ O.IsMonoidallyIsomorphic Z' := by
  have := hC.1.1
  have : IsIdempotentComplete C := by
    let := TensorCat.IsLocallyFinite.toAbelian k C
    infer_instance
  exact closure_of_inputs hC hr hD (fun Z => Rigidity.hasFigures Z hC hr)
    fun Z V hV hcomp Z' => ⟨hpartners Z V hV hcomp Z', hdim Z V hV Z' hcomp⟩

end FieldTheoryResults.Orbifold

end
