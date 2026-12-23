import Canon.DefectTQFT.RTDefect.Data
import Canon.DefectTQFT.RTDefect.Data.Witnesses.OneCategory

/-!
# The defect data of one category among those of a family

The defect data of one ribbon category are mapped to those of a family with this member.

* `DefectTQFT.RTDefect.categoryDefectMap`: this map.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory FurtherTheory.RTDefect
  FurtherNotions.RTDefect

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open StratifiedComplex

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
  [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)) (h : ∀ i, IsRibbon (θ i))
  (r : ι) (hP : Function.Injective (algebraWall P h r))

/-- The defect data of a region as a part of those of its family. -/
def categoryDefectMap : DefectMap (categoryData (regionCat (k := k) r (h r)))
    (rtDefectData P E (some (Set.range (algebraWall P h r)))) where
  label := categoryPart P E h r hP
  mk_mapLabel i x ε _ hS := Class.mapLabel_injective (fun _ => Subtype.val_injective)
    ((congrArg (fun K => (Class.mapLabel _ K).mapLabel _) hS).trans ((mapLabel_mapLabel _ _ _).trans
      ((mapLabel_categoryPart P E h r hP i x ε).trans
        ((rtDefectData P E).mapLabel_restrictedAdjacency (adjacency_mem_range_labelsWith P E
          (Set.range (algebraWall P h r))) i _ ε).symm)))

end DefectTQFT.RTDefect

end
