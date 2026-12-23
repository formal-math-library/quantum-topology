import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.DerivedGeometry.StableSheaves.TensorSuspension
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension

/-!
# Stability of a symmetric monoidal infinity-category whose unit is a suspension

## Main result

* `InfinityCat.isStableCategory_of_suspension_unit`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- **A pointed symmetric monoidal infinity-category whose tensor product preserves small colimits
is stable when its unit is a suspension.** -/
theorem isStableCategory_of_suspension_unit (C : SymmetricMonoidalInfinityCategory.{u})
    (hco : SSet.IsCocomplete.{w} (underlying C.proj : SSet.{u}))
    (h₀ : ∃ v, IsZeroVertex (underlying C.proj : SSet.{u}) v)
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    (hTc : PreservesColimitsInEachVariable.{w} T)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u}))
    (hs₁ : IsZeroVertex _ (s.app _ (unitSquareVertex 0 1)))
    (hs₂ : IsZeroVertex _ (s.app _ (unitSquareVertex 1 0)))
    (hs : IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s))
    (hu : C.IsUnitObject (s.app _ (unitSquareVertex 1 1))) :
    IsStableCategory (underlying C.proj : SSet.{u}) := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre _ _
  have hzero : ∀ {F : (underlying C.proj : SSet.{u}) ⟶ (underlying C.proj : SSet.{u})},
      SSet.PreservesSmallColimits.{w} F → ∀ {v}, IsZeroVertex _ v → IsZeroVertex _ (F.app _ v) :=
    fun hF v hv => isZeroVertex_of_isStronglyInitial h₀
      (isStronglyInitial_of_isHomInitial (isHomInitial_app_of_preservesSmallColimits hF hv.1))
  have hsh : ∀ {F : (underlying C.proj : SSet.{u}) ⟶ (underlying C.proj : SSet.{u})},
      SSet.PreservesSmallColimits.{w} F → PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F :=
    fun hF => (preservesSmallColimits_iff _).1 hF _ fun _ => inferInstance
  refine isStableCategory_of_tensor_suspension h₀
    (hasColimitsOfShape_of_isCocomplete hco fun _ => inferInstance) T
    (fun x => hsh (hTc.2 x)) (fun x v hv => ?_) s hs₁ hs₂ hs (hsh (hTc.1 _)) (fun v hv => ?_)
    (FoundationalLemmas.areNaturallyEquivalent_tensor_const hT hu)
  · have e : (lift (SSet.const x) (𝟙 _) ≫ T).app (op ⦋0⦌) v = T.app _ (x, v) :=
      congrArg (T.app _) (Prod.ext (SSet.const_app_vertex x v) rfl)
    exact e ▸ hzero (hTc.2 x) hv
  · have e : (lift (𝟙 _) (SSet.const (s.app _ (unitSquareVertex 0 0))) ≫ T).app (op ⦋0⦌) v =
        T.app _ (v, s.app _ (unitSquareVertex 0 0)) :=
      congrArg (T.app _) (Prod.ext rfl (SSet.const_app_vertex (s.app _ (unitSquareVertex 0 0)) v))
    exact e ▸ hzero (hTc.1 _) hv

end InfinityCat

end
