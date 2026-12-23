/-
Separable monads of finite semisimple categories split through their algebras.
-/
import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Canon.CategoryTheory.Bicategory.Monad.SeparableMonad
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.HomCategory
import Canon.Lemmas.TensorCat.Dual.MonadAlgebra

/-!
# Separable monads on finite semisimple categories split

Let `T` be a separable linear monad on a finite semisimple category over an algebraically closed
field.  The section `c` of the multiplication gives every algebra `A` a natural section
`A ⟶ T A` of its action, so every morphism of algebras is regular and the algebras form a finite
semisimple category, in which the free and forgetful functors split `T` through an adjunction
whose counit has a section.

## Main results

* `CategoryTheory.FinSemisimpleLinCat.exists_monadSplitting`
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.FinSemisimpleLinCat

section Monad

variable {K : Type*} [Category K] (T : Monad K) (δ : T.toFunctor ⟶ T.toFunctor ⋙ T.toFunctor)

/-- For `δ : T ⟶ T T` that commutes with the multiplication on both sides, `η ≫ δ ≫ T a` is a
morphism from the algebra `(A, a)` to the free algebra on `A`. -/
theorem monad_section_isHom
    (hright : ∀ X, T.μ.app X ≫ δ.app X = δ.app (T.obj X) ≫ T.map (T.μ.app X))
    (hleft : ∀ X, T.μ.app X ≫ δ.app X = T.map (δ.app X) ≫ T.μ.app (T.obj X)) (A : T.Algebra) :
    T.map (T.η.app A.A ≫ δ.app A.A ≫ T.map A.a) ≫ T.μ.app A.A =
      A.a ≫ T.η.app A.A ≫ δ.app A.A ≫ T.map A.a := by
  have hμ : T.map (T.map A.a) ≫ T.μ.app A.A = T.μ.app (T.obj A.A) ≫ T.map A.a :=
    T.μ.naturality A.a
  have hη : A.a ≫ T.η.app A.A = T.η.app (T.obj A.A) ≫ T.map A.a := T.η.naturality A.a
  have hδ : T.map A.a ≫ δ.app A.A = δ.app (T.obj A.A) ≫ T.map (T.map A.a) := δ.naturality A.a
  have hA : T.map (T.map A.a) ≫ T.map A.a = T.map (T.μ.app A.A) ≫ T.map A.a := by
    rw [← Functor.map_comp, ← Functor.map_comp, A.assoc]
  calc _ = T.map (T.η.app A.A) ≫ T.map (δ.app A.A) ≫ T.map (T.map A.a) ≫ T.μ.app A.A := by
        simp only [Functor.map_comp, Category.assoc]
    _ = δ.app A.A ≫ T.map A.a := by
        rw [hμ, ← reassoc_of% hleft A.A]
        exact T.right_unit_assoc A.A _
    _ = T.η.app (T.obj A.A) ≫ δ.app (T.obj A.A) ≫ T.map (T.map A.a) ≫ T.map A.a := by
        rw [hA, ← reassoc_of% hright A.A]
        exact (T.left_unit_assoc A.A _).symm
    _ = _ := by rw [reassoc_of% hη, reassoc_of% hδ]

/-- For `δ : T ⟶ T T` the morphisms `η ≫ δ ≫ T a` are natural in the algebra. -/
theorem monad_section_natural {A B : T.Algebra} (f : A ⟶ B) :
    f.f ≫ T.η.app B.A ≫ δ.app B.A ≫ T.map B.a =
      (T.η.app A.A ≫ δ.app A.A ≫ T.map A.a) ≫ T.map f.f := by
  have hη : f.f ≫ T.η.app B.A = T.η.app A.A ≫ T.map f.f := T.η.naturality f.f
  have hδ : T.map f.f ≫ δ.app B.A = δ.app A.A ≫ T.map (T.map f.f) := δ.naturality f.f
  have hf : T.map (T.map f.f) ≫ T.map B.a = T.map A.a ≫ T.map f.f := by
    rw [← Functor.map_comp, ← Functor.map_comp, f.h]
  rw [reassoc_of% hη, reassoc_of% hδ, hf]
  simp only [Category.assoc]

end Monad

variable {k : Type w} [Field k] {C : FinSemisimpleLinCat.{w, v, u} k} (p : C ⟶ C) [MonObj p]

/-- Equal 2-morphisms have equal components. -/
theorem app_eq_of_eq {D : FinSemisimpleLinCat.{w, v, u} k} {F G : C ⟶ D} {α β : F ⟶ G}
    (h : α = β) (X : C) : NatTrans.app α X = NatTrans.app β X := h ▸ rfl

/-- A monad in the bicategory of finite semisimple categories, as a monad on a category. -/
def toMonad : Monad C.carrier where
  toFunctor := p.functor
  η := monadUnit p
  μ := monadMul p
  assoc X := by
    have h := app_eq_of_eq (MonObj.mul_assoc p) X
    exact h.trans (Category.id_comp _)
  left_unit X := app_eq_of_eq (MonObj.mul_one p) X
  right_unit X := app_eq_of_eq (MonObj.one_mul p) X

instance : ((toMonad p : Monad C.carrier) : C.carrier ⥤ C.carrier).Additive :=
  inferInstanceAs p.functor.Additive

instance : Functor.Linear k ((toMonad p : Monad C.carrier) : C.carrier ⥤ C.carrier) :=
  inferInstanceAs (p.functor.Linear k)

instance : (toMonad p).free.Additive where
  map_add := Monad.Algebra.Hom.ext (Functor.map_add _)

attribute [local instance] TensorCat.MonadAlgebra.linear

instance : Functor.Linear k (toMonad p).free :=
  ⟨fun _ _ => Monad.Algebra.Hom.ext (p.functor.map_smul _ _)⟩

/-- The algebras of a monad on an idempotent complete category are idempotent complete. -/
theorem isIdempotentComplete_algebra : IsIdempotentComplete (toMonad p).Algebra := ⟨fun A e he => by
  obtain ⟨Z, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split A.A e.f
    (congrArg Monad.Algebra.Hom.f he)
  have hie : i ≫ e.f = i := by rw [← hqi, ← Category.assoc, hiq, Category.id_comp]
  have heq : e.f ≫ q = q := by rw [← hqi, Category.assoc, hiq, Category.comp_id]
  let B : (toMonad p).Algebra :=
    { A := Z
      a := (toMonad p).map i ≫ A.a ≫ q
      unit := by
        have hn : (toMonad p).η.app Z ≫ (toMonad p).map i = i ≫ (toMonad p).η.app A.A :=
          ((toMonad p).η.naturality i).symm
        rw [reassoc_of% hn, reassoc_of% A.unit, hiq]
      assoc := by
        have hn : (toMonad p).μ.app Z ≫ (toMonad p).map i =
            (toMonad p).map ((toMonad p).map i) ≫ (toMonad p).μ.app A.A :=
          ((toMonad p).μ.naturality i).symm
        rw [reassoc_of% hn, reassoc_of% A.assoc, Functor.map_comp, Functor.map_comp,
          Category.assoc, Category.assoc, ← Functor.map_comp_assoc _ q i, hqi, reassoc_of% e.h,
          heq] }
  exact ⟨B, ⟨i, by
    change (toMonad p).map i ≫ A.a = ((toMonad p).map i ≫ A.a ≫ q) ≫ i
    rw [Category.assoc, Category.assoc, hqi, ← e.h, ← Functor.map_comp_assoc, hie]⟩, ⟨q, by
    change (toMonad p).map q ≫ (toMonad p).map i ≫ A.a ≫ q = A.a ≫ q
    rw [← Functor.map_comp_assoc, hqi, reassoc_of% e.h, heq]⟩,
    Monad.Algebra.Hom.ext hiq, Monad.Algebra.Hom.ext hqi⟩⟩

/-- The algebras of a linear monad on a finite semisimple category have finite biproducts. -/
theorem hasFiniteBiproducts_algebra : HasFiniteBiproducts (toMonad p).Algebra := by
  have : HasFiniteProducts (toMonad p).Algebra :=
    ⟨fun _ => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (toMonad p).forget⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

section Separable

variable {p} (c : p ⟶ p ≫ p)
  (hdom : monadMul p ≫ c = p ◁ c ≫ (α_ p p p).inv ≫ monadMul p ▷ p)
  (hcod : monadMul p ≫ c = c ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p)
  (hsec : c ≫ monadMul p = 𝟙 p)

/-- The separability 2-morphism as a natural transformation of the monad to its square. -/
def separabilityNatTrans : (toMonad p).toFunctor ⟶ (toMonad p).toFunctor ⋙ (toMonad p).toFunctor :=
  c

include hdom in
/-- The separability natural transformation commutes with the multiplication on the right. -/
theorem separabilityNatTrans_right (X : C) :
    (toMonad p).μ.app X ≫ (separabilityNatTrans c).app X =
      (separabilityNatTrans c).app ((toMonad p).obj X) ≫ (toMonad p).map ((toMonad p).μ.app X) :=
  (app_eq_of_eq hdom X).trans (congrArg (_ ≫ ·) (Category.id_comp _))

include hcod in
/-- The separability natural transformation commutes with the multiplication on the left. -/
theorem separabilityNatTrans_left (X : C) :
    (toMonad p).μ.app X ≫ (separabilityNatTrans c).app X =
      (toMonad p).map ((separabilityNatTrans c).app X) ≫ (toMonad p).μ.app ((toMonad p).obj X) :=
  (app_eq_of_eq hcod X).trans (congrArg (_ ≫ ·) (Category.id_comp _))

include hsec in
/-- The separability natural transformation is a section of the multiplication. -/
theorem separabilityNatTrans_section (X : C) :
    (separabilityNatTrans c).app X ≫ (toMonad p).μ.app X = 𝟙 _ :=
  app_eq_of_eq hsec X

/-- The section `η ≫ c ≫ T a` of the action of an algebra `(A, a)`. -/
def algebraSection (A : (toMonad p).Algebra) : A.A ⟶ (toMonad p).obj A.A :=
  (toMonad p).η.app A.A ≫ (separabilityNatTrans c).app A.A ≫ (toMonad p).map A.a

include hdom hcod in
/-- The section of the action is a morphism from an algebra to the free algebra on it. -/
theorem algebraSection_isHom (A : (toMonad p).Algebra) :
    (toMonad p).map (algebraSection c A) ≫ (toMonad p).μ.app A.A = A.a ≫ algebraSection c A :=
  monad_section_isHom (toMonad p) (separabilityNatTrans c)
    (separabilityNatTrans_right c hdom) (separabilityNatTrans_left c hcod) A

/-- The section of the action is natural. -/
theorem algebraSection_natural {A B : (toMonad p).Algebra} (f : A ⟶ B) :
    f.f ≫ algebraSection c B = algebraSection c A ≫ (toMonad p).map f.f :=
  monad_section_natural (toMonad p) (separabilityNatTrans c) f

include hsec in
/-- The section followed by the action is the identity. -/
theorem algebraSection_action (A : (toMonad p).Algebra) : algebraSection c A ≫ A.a = 𝟙 A.A := by
  simp only [algebraSection, Category.assoc]
  rw [← A.assoc, reassoc_of% separabilityNatTrans_section c hsec A.A, A.unit]

include hdom hcod hsec in
/-- The algebras of a separable linear monad on a finite semisimple category over an algebraically
closed field form a finite semisimple category. -/
theorem isFiniteSemisimpleCategory_algebra [IsAlgClosed k] :
    IsFiniteSemisimpleCategory (toMonad p).Algebra k := by
  have := isIdempotentComplete_algebra p
  have := hasFiniteBiproducts_algebra p
  obtain ⟨I, _, X, -, -, -, hd⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  refine isFiniteSemisimpleCategory_of_regular k (fun {A B} f => ?_)
    (fun A B => haveI : Module.Finite k (A.A ⟶ B.A) :=
      IsFiniteSemisimpleCategory.finiteDimensional_hom _ _
      TensorCat.MonadAlgebra.finite_hom k _ A B)
    (fun i => (toMonad p).free.obj (X i)) fun A hA => ?_
  · obtain ⟨g, hg⟩ := IsFiniteSemisimpleCategory.exists_regular (C := C) k f.f
    let s : B ⟶ (toMonad p).free.obj B.A :=
      ⟨algebraSection c B, algebraSection_isHom c hdom hcod B⟩
    let act : (toMonad p).free.obj A.A ⟶ A := ⟨A.a, A.assoc.symm⟩
    refine ⟨s ≫ (toMonad p).free.map g ≫ act, Monad.Algebra.Hom.ext ?_⟩
    change f.f ≫ (algebraSection c B ≫ (toMonad p).map g ≫ A.a) ≫ f.f = f.f
    have hns := algebraSection_natural c f
    simp only [Category.assoc, reassoc_of% hns]
    rw [← f.h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hg, f.h,
      reassoc_of% algebraSection_action c hsec A]
  · obtain ⟨d⟩ := hd A.A
    obtain ⟨a, ha⟩ : ∃ a, d.ι a ≠ 0 := by
      by_contra! h
      refine hA (Monad.Algebra.Hom.ext ?_)
      exact d.total.symm.trans (Finset.sum_eq_zero fun a _ => by rw [h, comp_zero])
    let φ : (toMonad p).free.obj (X (d.idx a)) ⟶ A :=
      (toMonad p).free.map (d.ι a) ≫ ⟨A.a, A.assoc.symm⟩
    refine ⟨d.idx a, φ, fun h => ha ?_⟩
    have h' : (toMonad p).map (d.ι a) ≫ A.a = 0 := congrArg Monad.Algebra.Hom.f h
    have hn : (toMonad p).η.app (X (d.idx a)) ≫ (toMonad p).map (d.ι a) =
        d.ι a ≫ (toMonad p).η.app A.A := ((toMonad p).η.naturality (d.ι a)).symm
    rw [← Category.comp_id (d.ι a), ← A.unit, ← reassoc_of% hn, h', comp_zero]

end Separable

/-- The zigzag of a unit and counit through the associator. -/
theorem leftZigzag_eq {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag η ε = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by
  simp only [leftZigzag]; bicategory

/-- The other zigzag of a unit and counit through the associator. -/
theorem rightZigzag_eq {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag η ε = g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g := by
  simp only [rightZigzag]; bicategory

attribute [local instance] TensorCat.MonadAlgebra.linear

/-- In the bicategory of finite semisimple categories over an algebraically closed field a
separable monad is that of an adjunction whose counit has a section. -/
theorem exists_monadSplitting [IsAlgClosed k] (C : FinSemisimpleLinCat.{w, v, max u v} k)
    (p : C ⟶ C) [MonObj p] (hp : IsSeparableMonad p) :
    ∃ (b : FinSemisimpleLinCat.{w, v, max u v} k) (l : C ⟶ b) (r : b ⟶ C)
      (S : MonadSplitting p l r), IsSplitEpi S.adj.counit := by
  obtain ⟨c, hdom, hcod, hsec⟩ := hp
  let E : FinSemisimpleLinCat.{w, v, max u v} k :=
    { carrier := (toMonad p).Algebra
      homFinite := ⟨(isFiniteSemisimpleCategory_algebra c hdom hcod hsec).finiteDimensional_hom⟩
      finiteSemisimple := isFiniteSemisimpleCategory_algebra c hdom hcod hsec }
  have := TensorCat.MonadAlgebra.forget_linear k (toMonad p)
  let l : C ⟶ E := { functor := (toMonad p).free }
  let r : E ⟶ C := { functor := (toMonad p).forget }
  let adj : Bicategory.Adjunction l r :=
    { unit := ofNatTrans
        { app := fun X => (toMonad p).η.app X
          naturality := fun _ _ f => (toMonad p).η.naturality f }
      counit := ofNatTrans
        { app := fun A => ⟨A.a, A.assoc.symm⟩
          naturality := fun _ _ f => Monad.Algebra.Hom.ext f.h }
      left_triangle := by
        rw [leftZigzag_eq]
        refine hom₂_ext fun X => Monad.Algebra.Hom.ext ?_
        change p.functor.map ((toMonad p).η.app X) ≫ 𝟙 _ ≫ (toMonad p).μ.app X = 𝟙 _ ≫ 𝟙 _
        exact ((congrArg (p.functor.map ((toMonad p).η.app X) ≫ ·) (Category.id_comp _)).trans
          ((toMonad p).right_unit X)).trans (Category.id_comp _).symm
      right_triangle := by
        rw [rightZigzag_eq]
        refine hom₂_ext fun A => ?_
        change (toMonad p).η.app A.A ≫ 𝟙 _ ≫ A.a = 𝟙 _ ≫ 𝟙 _
        exact (congrArg ((toMonad p).η.app A.A ≫ ·) (Category.id_comp A.a)).trans
          (A.unit.trans (Category.id_comp _).symm) }
  let S : MonadSplitting p l r :=
    { adj := adj
      ψ := Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      unit_ψ := hom₂_ext fun X => Category.comp_id _
      mul_ψ := hom₂_ext fun X => by
        change 𝟙 _ ≫ 𝟙 _ ≫ (toMonad p).μ.app X ≫ 𝟙 _ ≫ 𝟙 _ =
          p.functor.map (𝟙 _) ≫ 𝟙 _ ≫ (toMonad p).μ.app X
        rw [p.functor.map_id]
        exact congrArg (fun t => 𝟙 _ ≫ 𝟙 _ ≫ t)
          ((congrArg ((toMonad p).μ.app X ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)) }
  exact ⟨E, l, r, S, IsSplitEpi.mk' ⟨ofNatTrans
    { app := fun A => ⟨algebraSection c A, algebraSection_isHom c hdom hcod A⟩
      naturality := fun _ _ f => Monad.Algebra.Hom.ext (algebraSection_natural c f) },
    hom₂_ext fun A => Monad.Algebra.Hom.ext (algebraSection_action c hsec A)⟩⟩

end CategoryTheory.FinSemisimpleLinCat
