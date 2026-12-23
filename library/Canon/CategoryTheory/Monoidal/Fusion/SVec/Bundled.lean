import Canon.CategoryTheory.Monoidal.Fusion.SVec
import Canon.CategoryTheory.Monoidal.Fusion.Witt

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory
open scoped PointedFusion.HMat PointedFusion.GMat

namespace PointedFusion

namespace SVecFD

theorem braiding_odd : (β_ odd odd).hom = -𝟙 (odd ⊗ odd) := by
  refine Subtype.ext ?_
  rw [GMat.braiding_hom_val, GMat.neg_val, GMat.id_val]
  refine HMat.hom_ext fun ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ => ?_
  have hc : GMat.bc superSign 1 1 = -1 := by simp only [GMat.bc, superSign]; norm_num
  change _ = -((𝟙 (odd ⊗ odd).X : (odd ⊗ odd).X ⟶ (odd ⊗ odd).X) _ _)
  simp [HMat.wperm, HMat.id_apply, hc]

theorem twist_odd : (BalancedCategory.twist odd).hom = -𝟙 odd := by
  refine Subtype.ext ?_
  rw [GMat.twist_hom_val, GMat.neg_val, GMat.id_val]
  refine HMat.hom_ext fun ⟨⟩ ⟨⟩ => ?_
  have hc : GMat.bc superSign 1 1 = -1 := by simp only [GMat.bc, superSign]; norm_num
  change _ = -((𝟙 odd.X : odd.X ⟶ odd.X) _ _)
  simp [HMat.wperm, HMat.id_apply, hc]

theorem odd_not_iso_unit : IsEmpty (odd ≅ 𝟙_ SVecFD) := ⟨fun e => by
  have := GMat.deg_eq_of_iso (Y := GMat.simpleObj superSign 0) e PUnit.unit PUnit.unit
  revert this; decide⟩

theorem simple_iso (X : SVecFD) [Simple X] : Nonempty (X ≅ 𝟙_ SVecFD) ∨ Nonempty (X ≅ odd) := by
  obtain ⟨g, ⟨e⟩⟩ := GMat.exists_iso_simpleObj X
  have hc : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide
  rcases hc g with rfl | rfl
  · exact Or.inl ⟨e⟩
  · exact Or.inr ⟨e⟩

end SVecFD

namespace RepZ2FD

theorem braiding_odd : (β_ odd odd).hom = 𝟙 (odd ⊗ odd) := by
  refine Subtype.ext ?_
  rw [GMat.braiding_hom_val, GMat.id_val]
  refine HMat.hom_ext fun ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ => ?_
  simp [HMat.wperm, HMat.id_apply, GMat.bc, trivialSign]

end RepZ2FD

end PointedFusion
