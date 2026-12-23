import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

def tensorPowHomLeftFirst (S : TensorAssociator B) (U : TensorUnit S) :
    {n : ℕ} → {x y : Fin n → B} → (∀ i, x i ⟶ y i) → (tensorPow S U x ⟶ tensorPow S U y)
  | 0, _, _, _ => 𝟙 U.unit
  | _ + 1, _, _, f =>
    S.tensorHom (f 0) (𝟙 _) ≫ S.tensorHom (𝟙 _) (tensorPowHomLeftFirst S U fun i => f i.succ)

variable (B) in
structure OneCellPredicate where
  mem : ∀ {a b : B}, (a ⟶ b) → Prop
  id_mem (a : B) : mem (𝟙 a)
  comp_mem {a b c : B} {f : a ⟶ b} {g : b ⟶ c} : mem f → mem g → mem (f ≫ g)

structure PredicateSubbicategory (P : OneCellPredicate B) where
  as : B

namespace PredicateSubbicategory

variable {P : OneCellPredicate B}

instance : CategoryStruct (PredicateSubbicategory P) where
  Hom a b := {f : a.as ⟶ b.as // P.mem f}
  id a := ⟨𝟙 a.as, P.id_mem a.as⟩
  comp f g := ⟨f.1 ≫ g.1, P.comp_mem f.2 g.2⟩

instance homCategory (a b : PredicateSubbicategory P) : Category (a ⟶ b) where
  Hom f g := f.1 ⟶ g.1
  id f := 𝟙 f.1
  comp η θ := η ≫ θ

def isoMk {a b : PredicateSubbicategory P} {f g : a ⟶ b} (e : f.1 ≅ g.1) : f ≅ g :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

instance : Bicategory (PredicateSubbicategory P) where
  whiskerLeft f _ _ η := f.1 ◁ η
  whiskerRight η h := η ▷ h.1
  associator f g h := isoMk (α_ f.1 g.1 h.1)
  leftUnitor f := isoMk (λ_ f.1)
  rightUnitor f := isoMk (ρ_ f.1)
  whiskerLeft_id f g := Bicategory.whiskerLeft_id f.1 g.1
  whiskerLeft_comp f _ _ _ η θ := Bicategory.whiskerLeft_comp f.1 η θ
  id_whiskerLeft η := Bicategory.id_whiskerLeft η
  comp_whiskerLeft f g _ _ η := Bicategory.comp_whiskerLeft f.1 g.1 η
  id_whiskerRight f g := Bicategory.id_whiskerRight f.1 g.1
  comp_whiskerRight η θ i := Bicategory.comp_whiskerRight η θ i.1
  whiskerRight_id η := Bicategory.whiskerRight_id η
  whiskerRight_comp η g h := Bicategory.whiskerRight_comp η g.1 h.1
  whisker_assoc f _ _ η h := Bicategory.whisker_assoc f.1 η h.1
  whisker_exchange η θ := Bicategory.whisker_exchange η θ
  pentagon f g h i := Bicategory.pentagon f.1 g.1 h.1 i.1
  triangle f g := Bicategory.triangle f.1 g.1

end PredicateSubbicategory

variable (B) in
def equivalenceClass : OneCellPredicate B where
  mem {a b} f := ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b)
  id_mem a := ⟨𝟙 a, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  comp_mem := by
    rintro _ _ _ f f' ⟨g, ⟨η⟩, ⟨ε⟩⟩ ⟨g', ⟨η'⟩, ⟨ε'⟩⟩
    exact ⟨g' ≫ g, ⟨η ≪≫ whiskerLeftIso f ((λ_ g).symm ≪≫ whiskerRightIso η' g ≪≫
      α_ f' g' g) ≪≫ (α_ f f' (g' ≫ g)).symm⟩, ⟨α_ g' g (f ≫ f') ≪≫ whiskerLeftIso g'
      ((α_ g f f').symm ≪≫ whiskerRightIso ε f' ≪≫ λ_ f') ≪≫ ε'⟩⟩

variable (B) in
abbrev UnderlyingTwoGroupoid : Type u := Pith (PredicateSubbicategory (equivalenceClass B))

variable (B) in
def adjointChainClass : OneCellPredicate B where
  mem {a b} f := ∃ (s : ℤ → (a ⟶ b)) (t : ℤ → (b ⟶ a)), s 0 = f ∧
    ∀ n, Nonempty (t n ⊣ s n) ∧ Nonempty (s n ⊣ t (n + 1))
  id_mem a := ⟨fun _ => 𝟙 a, fun _ => 𝟙 a, rfl, fun _ => ⟨⟨Adjunction.id a⟩, ⟨Adjunction.id a⟩⟩⟩
  comp_mem := by
    rintro _ _ _ _ _ ⟨s, t, rfl, h⟩ ⟨s', t', rfl, h'⟩
    exact ⟨fun n => s n ≫ s' n, fun n => t' n ≫ t n, rfl, fun n =>
      ⟨⟨(h' n).1.some.comp (h n).1.some⟩, ⟨(h n).2.some.comp (h' n).2.some⟩⟩⟩

variable (B) in
abbrev MaxAdjointSubbicategory : Type u := PredicateSubbicategory (adjointChainClass B)

end CategoryTheory.Bicategory
