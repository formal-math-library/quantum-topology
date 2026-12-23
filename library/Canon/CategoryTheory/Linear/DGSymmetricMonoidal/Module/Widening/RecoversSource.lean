import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Module.Sanity


universe w v u
namespace CategoryTheory.DGSMModuleSanity
open ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct
open DualObj
section RightDictionary
variable {R : Type w} [CommRing R] {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

theorem rightModule_hom_twist_app_act {P Q : RightModule R A} (φ : RightModule.Hom P Q)
    {X Y : A} {p q : ℤ} {f : X ⟶ Y} {m : P.obj Y} (_hf : f ∈ homDeg X Y p)
    (hm : m ∈ P.deg Y q) :
    φ.app Y m ∈ Q.deg Y q ∧
      φ.app X ((p * q).negOnePow • P.act f m) = (p * q).negOnePow • Q.act f (φ.app Y m) :=
  ⟨φ.app_mem hm, by rw [linearMap_units_smul, φ.app_act]⟩

end RightDictionary
end CategoryTheory.DGSMModuleSanity
