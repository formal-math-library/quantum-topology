import Canon.CategoryTheory.Collage
import Canon.Lemmas.CategoryTheory.CollageComposite
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Join.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Sums.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Order.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of the objects of the collage

They are the disjoint union of the objects of the two categories.  As a category, the collage lies
over the arrow category with the two given categories as its parts, and every category over the
arrow category is such a collage.  It is the join if every value of the profunctor is a point, and
the disjoint union if all are empty.  The morphisms of one category give its cylinder, and two
elements between two points the parallel pair.

The functors between two collages over both categories are the maps of profunctors, so that functors
embed fully faithfully, and two functors are adjoint if and only if their collages agree.  The
collage of a composite of profunctors is the pushout of the two collages without the objects of the
middle category.
-/

namespace Canon.CollageTests

open CategoryTheory Limits Opposite

universe v u u'

section General

variable {M : Type u} [Category.{v} M] {N : Type u'} [Category.{v} N]

/-- Every object of the collage comes from exactly one object of one of the two categories. -/
theorem bijective_sumElim (P : Mᵒᵖ ⥤ N ⥤ Type v) :
    Function.Bijective (Sum.elim (Collage.left : M → Collage P) Collage.right) := by
  refine ⟨?_, ?_⟩
  · rintro (a | b) (a' | b') h <;> simp_all
  · rintro (a | b)
    exacts [⟨.inl a, rfl⟩, ⟨.inr b, rfl⟩]

/-- Between the ordinals `[m]` and `[n]` the collage has as many objects as `[m + n + 1]`, which is
their join, whatever the profunctor is. -/
theorem natCard_ordinals (m n : ℕ) (P : (Fin (m + 1))ᵒᵖ ⥤ Fin (n + 1) ⥤ Type) :
    Nat.card (Collage P) = m + n + 2 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_sumElim P)), Nat.card_sum, Nat.card_fin,
    Nat.card_fin]
  omega

/-- The morphisms are those of the two categories, the elements of the profunctor from the first to
the second, and none back. -/
theorem hom_equiv (P : Mᵒᵖ ⥤ N ⥤ Type v) (a a' : M) (b b' : N) :
    Nonempty (((.left a : Collage P) ⟶ .left a') ≃ (a ⟶ a')) ∧
      Nonempty (((.right b : Collage P) ⟶ .right b') ≃ (b ⟶ b')) ∧
      Nonempty (((.left a : Collage P) ⟶ .right b) ≃ (P.obj (op a)).obj b) ∧
      IsEmpty ((.right b : Collage P) ⟶ .left a) :=
  ⟨⟨.refl _⟩, ⟨.refl _⟩, ⟨.refl _⟩, ⟨fun f => PEmpty.elim f⟩⟩

/-- If every value of the profunctor has exactly one element, the collage is the join. -/
theorem equivalence_join (P : Mᵒᵖ ⥤ N ⥤ Type v)
    (h : ∀ a b, Nonempty (Unique ((P.obj (op a)).obj b))) : Nonempty (Collage P ≌ Join M N) := by
  let G : Collage P ⥤ Join M N := Collage.mkFunctor (Join.inclLeft M N) (Join.inclRight M N)
    (fun a b _ => Join.edge a b) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  have : G.Full := ⟨by
    rintro (a | b) (a' | b') f
    · exact ⟨f.down, rfl⟩
    · obtain ⟨u⟩ := h a b'
      exact ⟨u.default, rfl⟩
    · exact PEmpty.elim f
    · exact ⟨f.down, rfl⟩⟩
  have : G.Faithful := ⟨by
    rintro (a | b) (a' | b') f g e
    · exact congrArg ULift.down e
    · obtain ⟨u⟩ := h a b'
      exact (u.uniq f).trans (u.uniq g).symm
    · exact PEmpty.elim f
    · exact congrArg ULift.down e⟩
  have : G.EssSurj := ⟨by
    rintro (x | x)
    · exact ⟨.left x, ⟨Iso.refl _⟩⟩
    · exact ⟨.right x, ⟨Iso.refl _⟩⟩⟩
  have : G.IsEquivalence := {}
  exact ⟨G.asEquivalence⟩

/-- There is just one functor from the collage to the arrow category with the first category over
`0` and the second over `1`. -/
theorem existsUnique_toArrow (P : Mᵒᵖ ⥤ N ⥤ Type v) :
    ∃! F : Collage P ⥤ Fin 2, (∀ a, F.obj (.left a) = 0) ∧ ∀ b, F.obj (.right b) = 1 := by
  refine ⟨Collage.mkFunctor ((Functor.const M).obj 0) ((Functor.const N).obj 1)
    (fun _ _ _ => homOfLE (Fin.zero_le _)) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ _ => Subsingleton.elim _ _), ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro F ⟨h0, h1⟩
  refine CategoryTheory.Functor.ext ?_ fun _ _ _ => Subsingleton.elim _ _
  rintro (a | b)
  exacts [h0 a, h1 b]

end General

section Arrow

variable {E : Type u} [Category.{v} E] (F : E ⥤ Fin 2)

/-- The part of a category over an object of the arrow category. -/
abbrev Part (i : Fin 2) : Type u := ObjectProperty.FullSubcategory fun x : E => F.obj x = i

/-- The morphisms from the part over `0` to that over `1`. -/
abbrev across : (Part F 0)ᵒᵖ ⥤ Part F 1 ⥤ Type v :=
  (ObjectProperty.ι _).op ⋙ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (ObjectProperty.ι _)

/-- Every category over the arrow category is the collage of the morphisms from its part over `0` to
its part over `1`. -/
theorem equivalence_of_toArrow : Nonempty (Collage (across F) ≌ E) := by
  let G : Collage (across F) ⥤ E := Collage.mkFunctor (ObjectProperty.ι _) (ObjectProperty.ι _)
    (fun _ _ x => x) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  have : G.Full := ⟨by
    rintro (a | b) (a' | b') f
    · exact ⟨(ObjectProperty.ι _).preimage f, (ObjectProperty.ι _).map_preimage f⟩
    · exact ⟨f, rfl⟩
    · have h := leOfHom (F.map f)
      rw [show F.obj (G.obj (.right b)) = 1 from b.property,
        show F.obj (G.obj (.left a')) = 0 from a'.property] at h
      exact absurd h (by decide)
    · exact ⟨(ObjectProperty.ι _).preimage f, (ObjectProperty.ι _).map_preimage f⟩⟩
  have : G.Faithful := ⟨by
    rintro (a | b) (a' | b') f g h
    · exact (ObjectProperty.ι _).map_injective h
    · exact h
    · exact PEmpty.elim f
    · exact (ObjectProperty.ι _).map_injective h⟩
  have : G.EssSurj := ⟨fun x => by
    obtain h | h : F.obj x = 0 ∨ F.obj x = 1 := by omega
    · exact ⟨.left ⟨x, h⟩, ⟨Iso.refl _⟩⟩
    · exact ⟨.right ⟨x, h⟩, ⟨Iso.refl _⟩⟩⟩
  have : G.IsEquivalence := {}
  exact ⟨G.asEquivalence⟩

end Arrow

section Examples

/-- The collage of the morphisms of a category is its cylinder. -/
theorem equivalence_cylinder (C : Type u) [Category.{v} C] :
    Nonempty (Collage (coyoneda (C := C)) ≌ C × Fin 2) := by
  let G : Collage (coyoneda (C := C)) ⥤ C × Fin 2 := Collage.mkFunctor
    ((𝟭 C).prod' ((Functor.const C).obj 0)) ((𝟭 C).prod' ((Functor.const C).obj 1))
    (fun _ _ f => (f, homOfLE (Fin.zero_le _)))
    (fun _ _ _ => Prod.ext rfl (Subsingleton.elim _ _))
    (fun _ _ _ _ _ => Prod.ext rfl (Subsingleton.elim _ _))
  have : G.Full := ⟨by
    rintro (a | b) (a' | b') f
    · exact ⟨f.1, Prod.ext rfl (Subsingleton.elim _ _)⟩
    · exact ⟨f.1, Prod.ext rfl (Subsingleton.elim _ _)⟩
    · exact absurd (leOfHom f.2) (by show ¬ (1 : Fin 2) ≤ 0; decide)
    · exact ⟨f.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
  have : G.Faithful := ⟨by
    rintro (a | b) (a' | b') f g h
    · exact congrArg Prod.fst h
    · exact congrArg Prod.fst h
    · exact PEmpty.elim f
    · exact congrArg Prod.fst h⟩
  have : G.EssSurj := ⟨by
    rintro ⟨x, i⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨.left x, ⟨Iso.refl _⟩⟩
    · exact ⟨.right x, ⟨Iso.refl _⟩⟩⟩
  have : G.IsEquivalence := {}
  exact ⟨G.asEquivalence⟩

/-- The collage of the profunctor with two elements between two points is the parallel pair. -/
theorem equivalence_parallelPair :
    Nonempty (Collage ((Functor.const (Discrete PUnit.{1})ᵒᵖ).obj
      ((Functor.const (Discrete PUnit.{1})).obj Bool)) ≌ WalkingParallelPair) := by
  let G : Collage ((Functor.const (Discrete PUnit.{1})ᵒᵖ).obj
      ((Functor.const (Discrete PUnit.{1})).obj Bool)) ⥤ WalkingParallelPair :=
    Collage.mkFunctor (Functor.fromPUnit .zero) (Functor.fromPUnit .one)
      (fun _ _ x => bif x then .left else .right)
      (fun _ _ _ => (Category.id_comp _).symm) (fun _ _ _ _ _ => (Category.comp_id _).symm)
  have : G.Full := ⟨by
    rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) (⟨⟨⟩⟩ | ⟨⟨⟩⟩) (f : WalkingParallelPairHom _ _)
    · exact ⟨𝟙 _, by cases f; rfl⟩
    · cases f
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    · cases f
    · exact ⟨𝟙 _, by cases f; rfl⟩⟩
  have : G.Faithful := ⟨by
    rintro (a | b) (a' | b') f g h
    · exact Subsingleton.elim (α := a ⟶ a') f g
    · obtain rfl | rfl := Bool.eq_false_or_eq_true f <;>
        obtain rfl | rfl := Bool.eq_false_or_eq_true g <;> first | rfl | cases h
    · exact PEmpty.elim f
    · exact Subsingleton.elim (α := b ⟶ b') f g⟩
  have : G.EssSurj := ⟨by
    rintro (_ | _)
    · exact ⟨.left ⟨PUnit.unit⟩, ⟨Iso.refl _⟩⟩
    · exact ⟨.right ⟨PUnit.unit⟩, ⟨Iso.refl _⟩⟩⟩
  have : G.IsEquivalence := {}
  exact ⟨G.asEquivalence⟩

/-- Without elements the collage is the disjoint union. -/
theorem equivalence_sum (M : Type u) [Category.{v} M] (N : Type u') [Category.{v} N] :
    Nonempty (Collage ((Functor.const Mᵒᵖ).obj ((Functor.const N).obj PEmpty.{v + 1})) ≌
      M ⊕ N) := by
  let G : Collage ((Functor.const Mᵒᵖ).obj ((Functor.const N).obj PEmpty.{v + 1})) ⥤ M ⊕ N :=
    Collage.mkFunctor (Sum.inl_ M N) (Sum.inr_ M N) (fun _ _ x => PEmpty.elim x)
      (fun _ _ x => PEmpty.elim x) (fun _ _ _ _ x => PEmpty.elim x)
  have : G.Full := ⟨by
    rintro (a | b) (a' | b') f
    · exact ⟨f.down, rfl⟩
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact ⟨f.down, rfl⟩⟩
  have : G.Faithful := ⟨by
    rintro (a | b) (a' | b') f g h
    · exact congrArg ULift.down h
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact congrArg ULift.down h⟩
  have : G.EssSurj := ⟨by
    rintro (x | x)
    · exact ⟨.left x, ⟨Iso.refl _⟩⟩
    · exact ⟨.right x, ⟨Iso.refl _⟩⟩⟩
  have : G.IsEquivalence := {}
  exact ⟨G.asEquivalence⟩

end Examples

section Functors

variable {M : Type u} [Category.{v} M] {N : Type u'} [Category.{v} N]

/-- An element of a profunctor, as a morphism between the two categories in the collage. -/
def arrow {P : Mᵒᵖ ⥤ N ⥤ Type v} {a : M} {b : N} (x : (P.obj (op a)).obj b) :
    (Collage.inclLeft (P := P)).obj a ⟶ Collage.inclRight.obj b :=
  x

/-- The morphisms of the first category act by composition. -/
theorem arrow_map_app {P : Mᵒᵖ ⥤ N ⥤ Type v} {a a' : M} (f : a ⟶ a') {b : N}
    (x : (P.obj (op a')).obj b) :
    arrow ((P.map f.op).app b x) = Collage.inclLeft.map f ≫ arrow x :=
  rfl

/-- The morphisms of the second category act by composition. -/
theorem arrow_obj_map {P : Mᵒᵖ ⥤ N ⥤ Type v} {a : M} {b b' : N} (g : b ⟶ b')
    (x : (P.obj (op a)).obj b) :
    arrow ((P.obj (op a)).map g x) = arrow x ≫ Collage.inclRight.map g :=
  rfl

/-- A map of profunctors, as a functor between the collages. -/
abbrev ofMap {P Q : Mᵒᵖ ⥤ N ⥤ Type v} (α : P ⟶ Q) : Collage P ⥤ Collage Q :=
  Collage.mkFunctor Collage.inclLeft Collage.inclRight
    (fun a b x => arrow ((α.app (op a)).app b x))
    (fun f b x => ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f.op) b) x)
    (fun a _ _ g x => NatTrans.naturality_apply (α.app (op a)) g x)

/-- The functors between two collages that are the identity on both categories are the maps of
profunctors. -/
theorem existsUnique_ofMap {P Q : Mᵒᵖ ⥤ N ⥤ Type v} (H : Collage P ⥤ Collage Q)
    (hl : Collage.inclLeft ⋙ H = Collage.inclLeft)
    (hr : Collage.inclRight ⋙ H = Collage.inclRight) : ∃! α : P ⟶ Q, ofMap α = H := by
  have el (a : M) := Functor.congr_obj hl a
  have er (b : N) := Functor.congr_obj hr b
  have ml {a a' : M} (f : a ⟶ a') : H.map (Collage.inclLeft.map f) =
      eqToHom (el a) ≫ Collage.inclLeft.map f ≫ eqToHom (el a').symm := Functor.congr_hom hl f
  have mr {b b' : N} (g : b ⟶ b') : H.map (Collage.inclRight.map g) =
      eqToHom (er b) ≫ Collage.inclRight.map g ≫ eqToHom (er b').symm := Functor.congr_hom hr g
  let β {a : M} {b : N} (k : (Collage.inclLeft (P := P)).obj a ⟶ Collage.inclRight.obj b) :
      (Collage.inclLeft (P := Q)).obj a ⟶ Collage.inclRight.obj b :=
    eqToHom (el a).symm ≫ H.map k ≫ eqToHom (er b)
  refine ⟨{ app := fun a => { app := fun b => ↾fun x => β (arrow (a := a.unop) x)
                              naturality := fun b b' g => ?_ }
            naturality := fun a a' f => ?_ }, CategoryTheory.Functor.ext ?_ ?_, fun α h => ?_⟩
  · ext x
    change β (arrow x ≫ Collage.inclRight.map g) = β (arrow x) ≫ Collage.inclRight.map g
    simp [β, mr]
  · ext b x
    change β (Collage.inclLeft.map f.unop ≫ arrow x) = Collage.inclLeft.map f.unop ≫ β (arrow x)
    simp [β, ml]
  · rintro (a | b)
    exacts [(el a).symm, (er b).symm]
  · rintro (a | b) (a' | b') f
    · exact Functor.congr_hom hl.symm f
    · rfl
    · exact PEmpty.elim f
    · exact Functor.congr_hom hr.symm f
  · subst h
    ext a b x
    have e := Category.id_comp ((ofMap α).map (arrow (a := a.unop) x) ≫ 𝟙 _)
    exact (e.trans (Category.comp_id _)).symm

/-- The profunctor of a functor `f`, whose elements are the morphisms `f a ⟶ b`. -/
abbrev companion (f : M ⥤ N) : Mᵒᵖ ⥤ N ⥤ Type v :=
  f.op ⋙ coyoneda

/-- The profunctor of a functor `g` in the other direction, whose elements are the morphisms
`a ⟶ g b`. -/
abbrev conjoint (g : N ⥤ M) : Mᵒᵖ ⥤ N ⥤ Type v :=
  coyoneda ⋙ (Functor.whiskeringLeft N M (Type v)).obj g

/-- Functors embed fully faithfully: the functors from the collage of `g` to that of `f` that are
the identity on both categories are the natural transformations from `f` to `g`. -/
theorem existsUnique_companion {f g : M ⥤ N} (H : Collage (companion g) ⥤ Collage (companion f))
    (hl : Collage.inclLeft ⋙ H = Collage.inclLeft)
    (hr : Collage.inclRight ⋙ H = Collage.inclRight) :
    ∃! η : f ⟶ g, ofMap (Functor.whiskerRight (NatTrans.op η) coyoneda) = H := by
  obtain ⟨α, hα, hu⟩ := existsUnique_ofMap H hl hr
  obtain ⟨θ, rfl⟩ := ((Coyoneda.fullyFaithful.whiskeringRight Mᵒᵖ).map_bijective g.op f.op).2 α
  exact ⟨NatTrans.removeOp θ, hα, fun η hη => congrArg NatTrans.removeOp (a₁ := NatTrans.op η)
    (((Coyoneda.fullyFaithful.whiskeringRight Mᵒᵖ).map_bijective g.op f.op).1 (hu _ hη))⟩

/-- Two functors are adjoint if and only if they have the same collage over both categories. -/
theorem nonempty_adjunction_iff (f : M ⥤ N) (g : N ⥤ M) :
    Nonempty (f ⊣ g) ↔ ∃ H : Collage (companion f) ⥤ Collage (conjoint g),
      Collage.inclLeft ⋙ H = Collage.inclLeft ∧ Collage.inclRight ⋙ H = Collage.inclRight ∧
        H.IsEquivalence := by
  constructor
  · rintro ⟨adj⟩
    let α : companion f ⟶ conjoint g :=
      { app := fun a => { app := fun b => ↾(adj.homEquiv a.unop b)
                          naturality := fun b b' k => by
                            ext x
                            exact adj.homEquiv_naturality_right x k }
        naturality := fun a a' h => by
          ext b x
          exact adj.homEquiv_naturality_left h.unop x }
    have : (ofMap α).Full := ⟨by
      rintro (a | b) (a' | b') k
      · exact ⟨k, rfl⟩
      · exact ⟨(adj.homEquiv a b').symm k, (adj.homEquiv a b').apply_symm_apply k⟩
      · exact PEmpty.elim k
      · exact ⟨k, rfl⟩⟩
    have : (ofMap α).Faithful := ⟨by
      rintro (a | b) (a' | b') k l h
      · exact h
      · exact (adj.homEquiv a b').injective h
      · exact PEmpty.elim k
      · exact h⟩
    have : (ofMap α).EssSurj := ⟨by
      rintro (a | b)
      exacts [⟨.left a, ⟨Iso.refl _⟩⟩, ⟨.right b, ⟨Iso.refl _⟩⟩]⟩
    exact ⟨ofMap α, rfl, rfl, {}⟩
  · rintro ⟨H, hl, hr, hH⟩
    obtain ⟨α, rfl, -⟩ := existsUnique_ofMap H hl hr
    have hb (a : M) (b : N) : Function.Bijective ((α.app (op a)).app b) :=
      (Functor.FullyFaithful.ofFullyFaithful (ofMap α)).map_bijective (.left a) (.right b)
    exact ⟨Adjunction.mkOfHomEquiv
      { homEquiv := fun a b => Equiv.ofBijective _ (hb a b)
        homEquiv_naturality_left_symm := fun {a a' b} h x => by
          obtain ⟨y, rfl⟩ := (hb a' b).2 x
          refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ (ConcreteCategory.congr_hom
            (NatTrans.congr_app (α.naturality h.op) b)
              ((Equiv.ofBijective _ (hb a' b)).symm ((α.app (op a')).app b y))).symm)
          exact congrArg (h ≫ ·) (Equiv.apply_symm_apply (Equiv.ofBijective _ (hb a' b)) _).symm
        homEquiv_naturality_right := fun {a b b'} x k =>
          NatTrans.naturality_apply (α.app (op a)) k x }⟩

end Functors

section Composite

variable {A B C : Type v} [SmallCategory A] [SmallCategory B] [SmallCategory C]
  (P : Aᵒᵖ ⥤ B ⥤ Type v) (Q : Bᵒᵖ ⥤ C ⥤ Type v)

/-- The products of the values of two profunctors at the objects of the middle category. -/
abbrev products : Bᵒᵖ ⥤ B ⥤ Aᵒᵖ ⥤ C ⥤ Type v :=
  Q ⋙ Functor.const Aᵒᵖ ⋙ (MonoidalCategory.curriedTensor (Aᵒᵖ ⥤ C ⥤ Type v)).flip ⋙
    (Functor.whiskeringLeft B _ _).obj
      (P.flip ⋙ (Functor.whiskeringRight Aᵒᵖ _ _).obj (Functor.const C))

/-- The composite of two profunctors: the coend over the middle category. -/
noncomputable abbrev composite : Aᵒᵖ ⥤ C ⥤ Type v :=
  coend (products P Q)

/-- The collage of a composite is the pushout of the two collages along the middle category, without
the objects of that category. -/
theorem equivalence_pushout {X : Cat.{v, v}} {i : Cat.of (Collage P) ⟶ X}
    {j : Cat.of (Collage Q) ⟶ X} (h : IsPushout (Collage.inclRight (P := P)).toCatHom
      (Collage.inclLeft (P := Q)).toCatHom i j) :
    Nonempty (Collage (composite P Q) ≌
      ObjectProperty.FullSubcategory fun x : X => ∀ b : B, i.toFunctor.obj (.right b) ≠ x) := by
  let p : MainEquivalence.CollageComposite.Pairing P Q (composite P Q) :=
    { pair := fun {a b c} x y => (((coend.ι (products P Q) b).app (op a)).app c).hom
        (Prod.mk (α := (P.obj (op a)).obj b) (β := (Q.obj (op b)).obj c) x y)
      map_pair := fun {_ a} f {b c} x y => (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((coend.ι (products P Q) b).naturality f.op) c)
          (Prod.mk (α := (P.obj (op a)).obj b) (β := (Q.obj (op b)).obj c) x y)).symm
      pair_map := fun {a b c _} g x y => (ConcreteCategory.congr_hom
        (((coend.ι (products P Q) b).app (op a)).naturality g)
          (Prod.mk (α := (P.obj (op a)).obj b) (β := (Q.obj (op b)).obj c) x y)).symm
      pair_middle := fun {a b b' c} g x y => (ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (coend.condition (products P Q) g) (op a)) c)
          (Prod.mk (α := (P.obj (op a)).obj b) (β := (Q.obj (op b')).obj c) x y)).symm }
  refine MainEquivalence.CollageComposite.nonempty_equivalence (p := p) (fun S q => ?_) h
  let β : composite P Q ⟶ S := coend.desc (fun b =>
    { app := fun a =>
        { app := fun c => ↾fun s : (P.obj a).obj b × (Q.obj (op b)).obj c => q.pair s.1 s.2
          naturality := fun _ _ g => by
            ext s
            exact (q.pair_map g s.1 s.2).symm }
      naturality := fun _ _ f => by
        ext c s
        exact (q.map_pair f.unop s.1 s.2).symm }) fun b b' g => by
      ext a c s
      exact (q.pair_middle g s.1 s.2).symm
  have hβ (b : B) : coend.ι (products P Q) b ≫ β = _ := coend.ι_desc _ _ b
  refine ⟨β, fun a b c x y => ?_, fun γ hγ => coend.hom_ext fun b => ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (hβ b) (op a)) c)
      (Prod.mk (α := (P.obj (op a)).obj b) (β := (Q.obj (op b)).obj c) x y)
  · rw [hβ]
    ext a c s
    exact hγ s.1 s.2

end Composite

end Canon.CollageTests
