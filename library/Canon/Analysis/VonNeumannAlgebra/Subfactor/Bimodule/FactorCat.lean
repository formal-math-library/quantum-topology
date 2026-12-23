import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule
import Canon.Analysis.VonNeumannAlgebra.Factor

universe u

open CategoryTheory

structure FactorAlgCat where
  toVonNeumannAlgCat : VonNeumannAlgCat.{u}
  isFactor : toVonNeumannAlgCat.alg.IsFactor

namespace FactorAlgCat

noncomputable instance morBicategory : Bicategory.{u, u} FactorAlgCat.{u} where
  Hom P Q := P.toVonNeumannAlgCat ⟶ Q.toVonNeumannAlgCat
  id P := 𝟙 P.toVonNeumannAlgCat
  comp ρ σ := ρ ≫ σ
  homCategory P Q := inferInstanceAs (Category (P.toVonNeumannAlgCat ⟶ Q.toVonNeumannAlgCat))
  whiskerLeft ρ _ _ t := Bicategory.whiskerLeft ρ t
  whiskerRight s σ := Bicategory.whiskerRight s σ
  associator ρ σ τ := Bicategory.associator ρ σ τ
  leftUnitor ρ := Bicategory.leftUnitor ρ
  rightUnitor ρ := Bicategory.rightUnitor ρ
  whiskerLeft_id f g := Bicategory.whiskerLeft_id f g
  whiskerLeft_comp f _ _ _ η θ := Bicategory.whiskerLeft_comp f η θ
  id_whiskerLeft η := Bicategory.id_whiskerLeft η
  comp_whiskerLeft f g _ _ η := Bicategory.comp_whiskerLeft f g η
  id_whiskerRight f g := Bicategory.id_whiskerRight f g
  comp_whiskerRight η θ i := Bicategory.comp_whiskerRight η θ i
  whiskerRight_id η := Bicategory.whiskerRight_id η
  whiskerRight_comp η g h := Bicategory.whiskerRight_comp η g h
  whisker_assoc f _ _ η h := Bicategory.whisker_assoc f η h
  whisker_exchange η θ := Bicategory.whisker_exchange η θ
  pentagon f g h i := Bicategory.pentagon f g h i
  triangle f g := Bicategory.triangle f g

end FactorAlgCat
