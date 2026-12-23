import Canon.InfinityCat.Rigid
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.Proofs.TensorInvariance
import Canon.Lemmas.InfinityCat.UnitObjectExists
import Canon.Lemmas.Supplements.AlgebrasUnder.InvertibleObjects

/-!
# The functors to a tensor square preserve colimits

The two symmetric monoidal functors `a ↦ a ⊠ 1` and `a ↦ 1 ⊠ a` to a tensor square preserve small
colimits: they are the exterior product with one variable fixed at the unit.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsSelfTensorSquare.preservesSmallColimits`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.SymmetricMonoidalInfinityCategory.IsSelfTensorSquare

variable {A B : SymmetricMonoidalInfinityCategory.{u}} {i : Fin 2 → (A.total ⟶ B.total)}

/-- **The functors to a tensor square preserve small colimits.** -/
theorem preservesSmallColimits (h : A.IsSelfTensorSquare.{w} B i) (hi : ∀ k, i k ≫ B.proj = A.proj)
    (k : Fin 2) : SSet.PreservesSmallColimits.{w} (underlyingMap (i k) (hi k)) := by
  obtain ⟨⟨⟨⟨_, hB⟩, -⟩, -⟩, hm, T, hT, hP⟩ := h
  obtain ⟨x, hx⟩ := A.exists_unit_object
  have hx' (k : Fin 2) : B.IsUnitObject ((underlyingMap (i k) (hi k)).app _ x) :=
    Supplements.AlgebrasUnder.isUnitObject_underlyingMap (hm k) hx
  have hc : PreservesColimitsInEachVariable.{w}
      ((underlyingMap (i 0) (hi 0) ⊗ₘ underlyingMap (i 1) (hi 1)) ≫ T) := hP.2.2.1
  have hcol (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) :
      HasColimitsOfShape K (underlying B.proj : SSet.{u}) := hB.hasColimitsOfShape hK
  fin_cases k
  · refine preservesSmallColimits_of_areNaturallyEquivalent hcol (hc.1 x) ?_
    have e := (FoundationalLemmas.areNaturallyEquivalent_tensor_const hT (hx' 1)).comp_left
      (underlyingMap (i 0) (hi 0))
    rw [Category.comp_id, ← Category.assoc, comp_lift, Category.comp_id, comp_const] at e
    rwa [lift_map_assoc, Category.id_comp, SSet.const_comp]
  · refine preservesSmallColimits_of_areNaturallyEquivalent hcol (hc.2 x) ?_
    have e := (FoundationalLemmas.areNaturallyEquivalent_const_tensor hT (hx' 0)).comp_left
      (underlyingMap (i 1) (hi 1))
    rw [Category.comp_id, ← Category.assoc, comp_lift, Category.comp_id, comp_const] at e
    rwa [lift_map_assoc, Category.id_comp, SSet.const_comp]

end InfinityCat.SymmetricMonoidalInfinityCategory.IsSelfTensorSquare
