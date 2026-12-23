/-
Deep pure braids are removable when the braid of the linear tree is removable from strands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.Fold
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.StrandsToBands
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.TreeBraids

/-!
# Deep pure braids are removable

When framed rings are twists and the Brunnian braid of a degree may be removed from parallel
strands, every pure braid of that term of the lower central series may be removed from all bands.

## Main results

* `FiniteTypeFoundations.LinkedRings.mem_removable_of_mem_lowerCentralSeries`.
-/

open CategoryTheory MonoidalCategory
open Canon (BraidGroup BraidWord)
open Canon.BraidGroup (ofWord pureBraidGroup)

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α} {s s' : C}

/-- **Deep pure braids are removable.** -/
theorem mem_removable_of_mem_lowerCentralSeries {η : 𝟙_ C ⟶ s ⊗ s'} {ev : s ⊗ s' ⟶ 𝟙_ C}
    {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ∀ X Y : C, θ.hom.app (X ⊗ Y) =
      Pivotal.monodromy X Y ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y))
    (hrib : ∀ e, η ≫ twistSign θ e s ▷ s' = η ≫ s ◁ twistSign θ e s')
    (hring : ∀ e σ X, SlotEq Ψ (closeLoop η ev (clasp σ X s ≫ X ◁ twistSign θ e s))
      (twistSign θ (!e) X))
    {n : ℕ} (hn : 1 ≤ n)
    (hB : SlotEq Ψ (pureMap (ofWord (BraidWord.brunnianWord n)) (List.replicate (n + 2) s))
      (𝟙 _))
    {m : ℕ} {g : pureBraidGroup m}
    (hg : g ∈ (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries n) :
    (g : BraidGroup m) ∈ removable Ψ m :=
  Canon.BraidGroup.mem_of_mem_lowerCentralSeries (isFoldClosed_removable η ev hθ hring)
    (fun _ h _ hx => inclusion_mem_removable h
      (treeSubgroup_le_removable
        (mem_removable_of_replicate (linkedPair_slotEq η ev hθ hrib hring)
          (toPerm_brunnian n) hB) hn _
        (Canon.BraidGroup.ofWord_mem_treeSubgroup hx))) hg

end FiniteTypeFoundations.LinkedRings

end
