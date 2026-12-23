import Canon.CategoryTheory.Monoidal.Frobenius

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj

namespace CategoryTheory

universe w v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]

class IsKnowledgeable (A C : 𝒞) [FrobeniusObj A] [FrobeniusObj C] (ι : C ⟶ A) (ιStar : A ⟶ C) :
    Prop extends IsMonHom ι where
  knowledge : ι ▷ A ≫ μ[A] = ι ▷ A ≫ (β_ A A).hom ≫ μ[A]
  duality : C ◁ ιStar ≫ μ[C] ≫ ε[C] = ι ▷ A ≫ μ[A] ≫ ε[A]
  cardy : Δ[A] ≫ (β_ A A).hom ≫ μ[A] = ιStar ≫ ι

variable (𝒞) in
structure KnowledgeableFrobenius where
  A : 𝒞
  C : 𝒞
  [frobA : FrobeniusObj A]
  [symmA : IsSymmetricFrobeniusObj A]
  [frobC : FrobeniusObj C]
  [commC : IsCommMonObj C]
  ι : C ⟶ A
  ιStar : A ⟶ C
  [isKnowledgeable : IsKnowledgeable A C ι ιStar]

attribute [instance] KnowledgeableFrobenius.frobA KnowledgeableFrobenius.symmA
  KnowledgeableFrobenius.frobC KnowledgeableFrobenius.commC KnowledgeableFrobenius.isKnowledgeable

@[ext]
structure KnowledgeableFrobenius.Hom (P Q : KnowledgeableFrobenius 𝒞) where
  homA : P.A ⟶ Q.A
  homC : P.C ⟶ Q.C
  [isFrobeniusHomA : IsFrobeniusHom homA]
  [isFrobeniusHomC : IsFrobeniusHom homC]
  ι_comm : P.ι ≫ homA = homC ≫ Q.ι
  ιStar_comm : P.ιStar ≫ homC = homA ≫ Q.ιStar

attribute [instance] KnowledgeableFrobenius.Hom.isFrobeniusHomA
  KnowledgeableFrobenius.Hom.isFrobeniusHomC

instance KnowledgeableFrobenius.category : Category (KnowledgeableFrobenius 𝒞) where
  Hom := KnowledgeableFrobenius.Hom
  id P := ⟨𝟙 P.A, 𝟙 P.C, by simp only [Category.comp_id, Category.id_comp],
    by simp only [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.homA ≫ g.homA, f.homC ≫ g.homC,
    by simp only [reassoc_of% f.ι_comm, g.ι_comm, Category.assoc],
    by simp only [reassoc_of% f.ιStar_comm, g.ιStar_comm, Category.assoc]⟩
  id_comp f := KnowledgeableFrobenius.Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := KnowledgeableFrobenius.Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := KnowledgeableFrobenius.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

section

universe v₀ u₀ v' u'

structure IsFreeSymmetricMonoidalOnKnowledgeableFrobenius {X : Type u₀}
    [Category.{v₀} X] [MonoidalCategory X] [SymmetricCategory X]
    (P : KnowledgeableFrobenius X) : Prop where
  exists_functor (V : Type u') [Category.{v'} V] [MonoidalCategory V] [SymmetricCategory V]
    (Q : KnowledgeableFrobenius V) : ∃ (F : X ⥤ V) (_ : F.Braided) (eA : F.obj P.A ≅ Q.A)
      (eC : F.obj P.C ≅ Q.C), IsMonHom eA.hom ∧ IsComonHom eA.hom ∧ IsMonHom eC.hom ∧
      IsComonHom eC.hom ∧ F.map P.ι ≫ eA.hom = eC.hom ≫ Q.ι ∧
      F.map P.ιStar ≫ eC.hom = eA.hom ≫ Q.ιStar
  existsUnique_natTrans (V : Type u') [Category.{v'} V] [MonoidalCategory V]
    [SymmetricCategory V] (F G : X ⥤ V) [F.Braided] [G.Braided] (gA : F.obj P.A ⟶ G.obj P.A)
    (gC : F.obj P.C ⟶ G.obj P.C) [IsMonHom gA] [IsComonHom gA] [IsMonHom gC] [IsComonHom gC]
    (hι : F.map P.ι ≫ gA = gC ≫ G.map P.ι) (hιStar : F.map P.ιStar ≫ gC = gA ≫ G.map P.ιStar) :
    ∃! θ : F ⟶ G, NatTrans.IsMonoidal θ ∧ θ.app P.A = gA ∧ θ.app P.C = gC

end

variable (𝒞) (S : Type w) in
structure ColouredKnowledgeableFrobenius where
  A : S → S → 𝒞
  C : 𝒞
  [frobC : FrobeniusObj C]
  [commC : IsCommMonObj C]
  mul (a b c : S) : A a b ⊗ A b c ⟶ A a c
  one (a : S) : 𝟙_ 𝒞 ⟶ A a a
  comul (a b c : S) : A a c ⟶ A a b ⊗ A b c
  counit (a : S) : A a a ⟶ 𝟙_ 𝒞
  ι (a : S) : C ⟶ A a a
  ιStar (a : S) : A a a ⟶ C
  mul_assoc (a b c d : S) :
    mul a b c ▷ A c d ≫ mul a c d = (α_ _ _ _).hom ≫ A a b ◁ mul b c d ≫ mul a b d
  one_mul (a b : S) : one a ▷ A a b ≫ mul a a b = (λ_ _).hom
  mul_one (a b : S) : A a b ◁ one b ≫ mul a b b = (ρ_ _).hom
  comul_assoc (a b c d : S) :
    comul a b d ≫ A a b ◁ comul b c d = comul a c d ≫ comul a b c ▷ A c d ≫ (α_ _ _ _).hom
  counit_comul (a b : S) : comul a a b ≫ counit a ▷ A a b = (λ_ _).inv
  comul_counit (a b : S) : comul a b b ≫ A a b ◁ counit b = (ρ_ _).inv
  mul_comul (a b c d : S) :
    mul a b c ≫ comul a d c = comul a d b ▷ A b c ≫ (α_ _ _ _).hom ≫ A a d ◁ mul d b c
  mul_comul' (a b c d : S) :
    mul a b c ≫ comul a d c = A a b ◁ comul b d c ≫ (α_ _ _ _).inv ≫ mul a b d ▷ A d c
  braiding_mul_counit (a b : S) :
    (β_ (A a b) (A b a)).hom ≫ mul b a b ≫ counit b = mul a b a ≫ counit a
  mul_ι (a : S) : μ[C] ≫ ι a = (ι a ⊗ₘ ι a) ≫ mul a a a
  one_ι (a : S) : η[C] ≫ ι a = one a
  knowledge (a b : S) : ι a ▷ A a b ≫ mul a a b = (β_ C (A a b)).hom ≫ A a b ◁ ι b ≫ mul a b b
  duality (a : S) : C ◁ ιStar a ≫ μ[C] ≫ ε[C] = ι a ▷ A a a ≫ mul a a a ≫ counit a
  cardy (a b : S) : comul b a b ≫ (β_ (A b a) (A a b)).hom ≫ mul a b a = ιStar b ≫ ι a

attribute [instance] ColouredKnowledgeableFrobenius.frobC ColouredKnowledgeableFrobenius.commC

namespace ColouredKnowledgeableFrobenius

variable {S : Type w}

@[ext]
structure Hom (P Q : ColouredKnowledgeableFrobenius 𝒞 S) where
  homA (a b : S) : P.A a b ⟶ Q.A a b
  homC : P.C ⟶ Q.C
  [isFrobeniusHomC : IsFrobeniusHom homC]
  mul_hom (a b c : S) : P.mul a b c ≫ homA a c = (homA a b ⊗ₘ homA b c) ≫ Q.mul a b c
  one_hom (a : S) : P.one a ≫ homA a a = Q.one a
  hom_comul (a b c : S) : homA a c ≫ Q.comul a b c = P.comul a b c ≫ (homA a b ⊗ₘ homA b c)
  hom_counit (a : S) : homA a a ≫ Q.counit a = P.counit a
  ι_comm (a : S) : P.ι a ≫ homA a a = homC ≫ Q.ι a
  ιStar_comm (a : S) : P.ιStar a ≫ homC = homA a a ≫ Q.ιStar a

attribute [instance] Hom.isFrobeniusHomC

instance category : Category (ColouredKnowledgeableFrobenius 𝒞 S) where
  Hom := Hom
  id P :=
    { homA := fun _ _ => 𝟙 _, homC := 𝟙 _
      mul_hom := by
        simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp, implies_true]
      one_hom := by simp only [Category.comp_id, implies_true]
      hom_comul := by
        simp only [Category.id_comp, tensorHom_id, id_whiskerRight, Category.comp_id, implies_true]
      hom_counit := by simp only [Category.id_comp, implies_true]
      ι_comm := by simp only [Category.comp_id, Category.id_comp, implies_true]
      ιStar_comm := by simp only [Category.comp_id, Category.id_comp, implies_true] }
  comp f g :=
    { homA := fun a b => f.homA a b ≫ g.homA a b, homC := f.homC ≫ g.homC
      mul_hom := fun _ _ _ => by
        simp only [reassoc_of% f.mul_hom, g.mul_hom, tensorHom_comp_tensorHom_assoc]
      hom_comul := fun _ _ _ => by
        simp only [Category.assoc, g.hom_comul, reassoc_of% f.hom_comul, tensorHom_comp_tensorHom]
      one_hom := fun _ => by simp only [reassoc_of% f.one_hom, g.one_hom]
      hom_counit := fun _ => by simp only [Category.assoc, g.hom_counit, f.hom_counit]
      ι_comm := fun _ => by simp only [reassoc_of% f.ι_comm, g.ι_comm, Category.assoc]
      ιStar_comm := fun _ => by
        simp only [reassoc_of% f.ιStar_comm, g.ιStar_comm, Category.assoc] }
  id_comp f := Hom.ext (funext₂ fun _ _ => Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (funext₂ fun _ _ => Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (funext₂ fun _ _ => Category.assoc _ _ _) (Category.assoc _ _ _)

end ColouredKnowledgeableFrobenius

end CategoryTheory
