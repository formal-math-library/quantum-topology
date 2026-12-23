/-
Deligne products of small categories and of their large models.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaCondition
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Deligne

/-!
# Deligne products of small categories and of their large models

A Deligne product of small finite categories is unique, and the Deligne product of larger
categories that are equivalent to them gives one.  So a functor of two variables between larger
categories which corresponds to a Deligne product of small finite categories is a Deligne tensor
product.

* `exists_isEquivalence_of_isDeligneProduct`: uniqueness for small categories.
* `isDeligneTensorProduct_of_small`: passage to larger categories.
-/

universe w u

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k]
  {A B X Y : Type w} [Category.{w} A] [Abelian A] [Linear k A] [Category.{w} B] [Abelian B]
  [Linear k B] [Category.{w} X] [Abelian X] [Linear k X] [Category.{w} Y] [Abelian Y] [Linear k Y]

/-- Right exact linear functors compose. -/
private theorem isRightExactLinear_comp {C D E : Type w} [Category.{w} C] [Abelian C] [Linear k C]
    [Category.{w} D] [Abelian D] [Linear k D] [Category.{w} E] [Abelian E] [Linear k E]
    {F : C ⥤ D} {G : D ⥤ E} (hF : Canon.IsRightExactLinear k F)
    (hG : Canon.IsRightExactLinear k G) : Canon.IsRightExactLinear k (F ⋙ G) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hG
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits _ _⟩

/-- An endofunctor of a small Deligne product that fixes the pairs is isomorphic to the identity. -/
theorem nonempty_iso_id_of_isDeligneProduct {p : A ⥤ B ⥤ X} (hp : Canon.IsDeligneProduct k p)
    {T : X ⥤ X} (hT : Canon.IsRightExactLinear k T)
    (e : p ⋙ (Functor.whiskeringRight B X X).obj T ≅ p) : Nonempty (T ≅ 𝟭 X) := by
  have hid : Canon.IsRightExactLinear k (𝟭 X) := ⟨inferInstance, inferInstance, inferInstance⟩
  let W := Functor.whiskeringRight B X X
  let u : p ⋙ W.obj (𝟭 X) ≅ p := Iso.refl _
  obtain ⟨α, hα⟩ := (hp.map_bijective X T (𝟭 X) hT hid).2 (e.hom ≫ u.inv)
  obtain ⟨β, hβ⟩ := (hp.map_bijective X (𝟭 X) T hid hT).2 (u.hom ≫ e.inv)
  refine ⟨⟨α, β, (hp.map_bijective X T T hT hT).1 ?_,
    (hp.map_bijective X (𝟭 X) (𝟭 X) hid hid).1 ?_⟩⟩
  · change Functor.whiskerLeft p (W.map (α ≫ β)) = Functor.whiskerLeft p (W.map (𝟙 T))
    rw [W.map_comp, Functor.whiskerLeft_comp, W.map_id]
    exact (congrArg₂ (· ≫ ·) hα hβ).trans (by simp; rfl)
  · change Functor.whiskerLeft p (W.map (β ≫ α)) = Functor.whiskerLeft p (W.map (𝟙 (𝟭 X)))
    rw [W.map_comp, Functor.whiskerLeft_comp, W.map_id]
    exact (congrArg₂ (· ≫ ·) hβ hα).trans (by simp; rfl)

/-- A Deligne product of small categories is unique up to a right exact linear equivalence that
commutes with the functors of pairs. -/
theorem exists_isEquivalence_of_isDeligneProduct {p : A ⥤ B ⥤ X} {q : A ⥤ B ⥤ Y}
    (hp : Canon.IsDeligneProduct k p) (hq : Canon.IsDeligneProduct k q) :
    ∃ T : X ⥤ Y, Canon.IsRightExactLinear k T ∧ T.IsEquivalence ∧
      Nonempty (p ⋙ (Functor.whiskeringRight B X Y).obj T ≅ q) := by
  obtain ⟨T, hT, ⟨i⟩⟩ := hp.exists_iso Y q hq.isRightExactBilinear
  obtain ⟨U, hU, ⟨j⟩⟩ := hq.exists_iso X p hp.isRightExactBilinear
  obtain ⟨u⟩ := nonempty_iso_id_of_isDeligneProduct hp (isRightExactLinear_comp hT hU)
    (Functor.isoWhiskerRight i ((Functor.whiskeringRight B Y X).obj U) ≪≫ j)
  obtain ⟨v⟩ := nonempty_iso_id_of_isDeligneProduct hq (isRightExactLinear_comp hU hT)
    (Functor.isoWhiskerRight j ((Functor.whiskeringRight B X Y).obj T) ≪≫ i)
  exact ⟨T, hT, (CategoryTheory.Equivalence.mk T U u.symm v).isEquivalence_functor, ⟨i⟩⟩

/-- Right exact linear functors between categories of any size. -/
private def RightExact (k : Type w) [Field k] {C D : Type*} [Category.{w} C] [Preadditive C]
    [Linear k C] [Category.{w} D] [Preadditive D] [Linear k D] (F : C ⥤ D) : Prop :=
  F.Additive ∧ F.Linear k ∧ PreservesFiniteColimits F

/-- Functors of two variables that are right exact and linear in each. -/
private def BiRightExact (k : Type w) [Field k] {C D E : Type*} [Category.{w} C] [Preadditive C]
    [Linear k C] [Category.{w} D] [Preadditive D] [Linear k D] [Category.{w} E] [Preadditive E]
    [Linear k E] (F : C ⥤ D ⥤ E) : Prop :=
  (∀ x, RightExact k (F.obj x)) ∧ ∀ y, RightExact k (F.flip.obj y)

section RightExact

variable {C D E E' : Type*} [Category.{w} C] [Preadditive C] [Linear k C] [Category.{w} D]
  [Preadditive D] [Linear k D] [Category.{w} E] [Preadditive E] [Linear k E] [Category.{w} E']
  [Preadditive E'] [Linear k E']

private theorem rightExact_comp {F : C ⥤ D} {G : D ⥤ E} (hF : RightExact k F)
    (hG : RightExact k G) : RightExact k (F ⋙ G) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hG
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits _ _⟩

private theorem rightExact_of_iso {F G : C ⥤ D} (e : F ≅ G) (hF : RightExact k F) :
    RightExact k G := by
  obtain ⟨_, _, _⟩ := hF
  refine ⟨Functor.additive_of_iso e, ⟨fun f r => ?_⟩,
    ⟨fun J _ _ => preservesColimitsOfShape_of_natIso e⟩⟩
  rw [← NatIso.naturality_1 e (r • f), ← NatIso.naturality_1 e f, Functor.map_smul,
    Linear.smul_comp, Linear.comp_smul]

private theorem rightExact_functor (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k] :
    RightExact k e.functor :=
  ⟨inferInstance, inferInstance, inferInstance⟩

private theorem rightExact_inverse (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k] :
    RightExact k e.inverse :=
  ⟨inferInstance, inferInstance, inferInstance⟩

private theorem biRightExact_of_iso {F G : C ⥤ D ⥤ E} (e : F ≅ G) (hF : BiRightExact k F) :
    BiRightExact k G := by
  obtain ⟨h₁, h₂⟩ := hF
  refine ⟨fun x => rightExact_of_iso (e.app x) (h₁ x), fun y => ?_⟩
  let i : F.flip.obj y ≅ G.flip.obj y := Functor.isoWhiskerRight e ((evaluation D E).obj y)
  exact rightExact_of_iso i (h₂ y)

private theorem biRightExact_conj {C' D' : Type*} [Category.{w} C'] [Preadditive C'] [Linear k C']
    [Category.{w} D'] [Preadditive D'] [Linear k D'] {a : C' ⥤ C} {F : C ⥤ D ⥤ E} {b : D' ⥤ D}
    {g : E ⥤ E'} (ha : RightExact k a) (hF : BiRightExact k F) (hb : RightExact k b)
    (hg : RightExact k g) :
    BiRightExact k (a ⋙ F ⋙ (Functor.whiskeringLeft D' D E).obj b ⋙
      (Functor.whiskeringRight D' E E').obj g) := by
  obtain ⟨h₁, h₂⟩ := hF
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have h := rightExact_comp (rightExact_comp hb (h₁ (a.obj x))) hg
    exact h
  · have h := rightExact_comp (rightExact_comp ha (h₂ (b.obj y))) hg
    exact h

end RightExact

private theorem canonLinear_iff {C D : Type u} [Category.{w} C] [Abelian C] [Linear k C]
    [Category.{w} D] [Abelian D] [Linear k D] {F : C ⥤ D} :
    Canon.IsRightExactLinear k F ↔ RightExact k F :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

private theorem canonBilinear_iff {C D E : Type u} [Category.{w} C] [Abelian C] [Linear k C]
    [Category.{w} D] [Abelian D] [Linear k D] [Category.{w} E] [Abelian E] [Linear k E]
    {F : C ⥤ D ⥤ E} : Canon.IsRightExactBilinear k F ↔ BiRightExact k F := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun x => canonLinear_iff.1 (h₁ x), fun y => canonLinear_iff.1 (h₂ y)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun x => canonLinear_iff.2 (h₁ x), fun y => canonLinear_iff.2 (h₂ y)⟩

private theorem tensorLinear_iff {C D : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C]
    [Category.{w} D] [Preadditive D] [Linear k D] {F : C ⥤ D} :
    TensorCat.IsRightExactLinear k F ↔ RightExact k F :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

private theorem tensorBilinear_iff {C D E : Type (w + 1)} [Category.{w} C] [Preadditive C]
    [Linear k C] [Category.{w} D] [Preadditive D] [Linear k D] [Category.{w} E] [Preadditive E]
    [Linear k E] {F : C ⥤ D ⥤ E} : TensorCat.IsRightExactBilinear k F ↔ BiRightExact k F := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun x => tensorLinear_iff.1 (h₁ x), fun y => tensorLinear_iff.1 (h₂ y)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun x => tensorLinear_iff.2 (h₁ x), fun y => tensorLinear_iff.2 (h₂ y)⟩

section FullSubcategory

variable {C' D' : Type*} [Category C'] [Category D'] {P : ObjectProperty C'}
  {Q : ObjectProperty D'} (F : P.FullSubcategory ⥤ Q.FullSubcategory)

private theorem bijective_of_isEquivalence [F.IsEquivalence] (x y : P.FullSubcategory) :
    Function.Bijective fun η : x.obj ⟶ y.obj =>
      (F.map (ObjectProperty.homMk η : x ⟶ y)).hom := by
  refine ⟨fun η η' h => ?_, fun θ => ?_⟩
  · have h' : (ObjectProperty.homMk η : x ⟶ y) = ObjectProperty.homMk η' :=
      F.map_injective (ObjectProperty.hom_ext _ h)
    exact congrArg (fun f : x ⟶ y => f.hom) h'
  · obtain ⟨χ, hχ⟩ := F.map_surjective (ObjectProperty.homMk θ : F.obj x ⟶ F.obj y)
    exact ⟨χ.hom, congrArg (fun f : F.obj x ⟶ F.obj y => f.hom) hχ⟩

private theorem exists_obj_iso [F.IsEquivalence] (y : Q.FullSubcategory) :
    ∃ x : P.FullSubcategory, Nonempty ((F.obj x).obj ≅ y.obj) :=
  ⟨F.objPreimage y, ⟨Q.ι.mapIso (F.objObjPreimageIso y)⟩⟩

private theorem isEquivalence_of_bijective
    (h₁ : ∀ x y : P.FullSubcategory, Function.Bijective fun η : x.obj ⟶ y.obj =>
      (F.map (ObjectProperty.homMk η : x ⟶ y)).hom)
    (h₂ : ∀ y : Q.FullSubcategory, ∃ x : P.FullSubcategory, Nonempty ((F.obj x).obj ≅ y.obj)) :
    F.IsEquivalence := by
  have : F.Faithful := ⟨fun {x y} f g h => ObjectProperty.hom_ext _
    ((h₁ x y).1 (congrArg (fun f : F.obj x ⟶ F.obj y => f.hom) h))⟩
  have : F.Full := ⟨fun {x y} φ => by
    obtain ⟨η, hη⟩ := (h₁ x y).2 φ.hom
    exact ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ hη⟩⟩
  have : F.EssSurj := ⟨fun y => by
    obtain ⟨x, ⟨i⟩⟩ := h₂ y
    let i' : F.obj x ≅ y := Q.ι.preimageIso i
    exact ⟨x, ⟨i'⟩⟩⟩
  exact { }

end FullSubcategory

/-- Bijectivity on morphisms passes along a square with two fully faithful sides. -/
private theorem map_bijective_of_square {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂]
    [Category C₃] [Category C₄] {S : C₁ ⥤ C₂} {R : C₂ ⥤ C₄} {V : C₁ ⥤ C₃} {W : C₃ ⥤ C₄}
    [R.Full] [R.Faithful] [V.Full] {x y : C₁} {x' y' : C₃}
    (βx : R.obj (S.obj x) ≅ W.obj (V.obj x)) (βy : R.obj (S.obj y) ≅ W.obj (V.obj y))
    (key : ∀ f : x ⟶ y, R.map (S.map f) ≫ βy.hom = βx.hom ≫ W.map (V.map f))
    (s : V.obj x ≅ x') (t : V.obj y ≅ y')
    (h : Function.Bijective (S.map : (x ⟶ y) → (S.obj x ⟶ S.obj y))) :
    Function.Bijective (W.map : (x' ⟶ y') → (W.obj x' ⟶ W.obj y')) := by
  refine ⟨fun f g hfg => ?_, fun θ => ?_⟩
  · obtain ⟨f₀, hf⟩ := V.map_surjective (s.hom ≫ f ≫ t.inv)
    obtain ⟨g₀, hg⟩ := V.map_surjective (s.hom ≫ g ≫ t.inv)
    have e₁ : W.map (V.map f₀) = W.map (V.map g₀) := by
      rw [hf, hg]
      simp only [Functor.map_comp, hfg]
    have e₂ : R.map (S.map f₀) = R.map (S.map g₀) := by
      rw [← cancel_mono βy.hom, key, key, e₁]
    have e₃ : f₀ = g₀ := h.1 (R.map_injective e₂)
    have e₄ : s.hom ≫ f ≫ t.inv = s.hom ≫ g ≫ t.inv := by rw [← hf, ← hg, e₃]
    exact (cancel_mono t.inv).1 ((cancel_epi s.hom).1 e₄)
  · obtain ⟨r, hr⟩ := R.map_surjective
      (βx.hom ≫ W.map s.hom ≫ θ ≫ W.map t.inv ≫ βy.inv)
    obtain ⟨f₀, rfl⟩ := h.2 r
    refine ⟨s.inv ≫ V.map f₀ ≫ t.hom, ?_⟩
    have hk := key f₀
    rw [hr] at hk
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hk
    have hk' := (cancel_epi βx.hom).1 hk
    rw [W.map_comp, W.map_comp, ← hk']
    simp

/-- A small abelian category is equivalent to one in the next universe. -/
private theorem exists_large (L : Type w) [Category.{w} L] [Abelian L] [Linear k L] :
    ∃ (L' : Type (w + 1)) (_ : Category.{w} L') (_ : Abelian L') (_ : Linear k L') (U : L' ≌ L),
      U.functor.Additive ∧ U.functor.Linear k := by
  obtain ⟨D, F, hF⟩ : ∃ (D : Type (w + 1)) (F : D → L), Function.Surjective F :=
    ⟨ULift.{w + 1} L, ULift.down, fun x => ⟨ULift.up x, rfl⟩⟩
  have : (inducedFunctor F).EssSurj := ⟨fun x => by
    obtain ⟨y, rfl⟩ := hF x
    exact ⟨y, ⟨Iso.refl _⟩⟩⟩
  have : (inducedFunctor F).IsEquivalence := { }
  have : HasFiniteProducts (InducedCategory L F) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (inducedFunctor F)⟩
  have hA : (inducedFunctor F).Additive := inferInstance
  have hL : (inducedFunctor F).Linear k := inferInstance
  exact ⟨InducedCategory L F, inferInstance, abelianOfEquivalence (inducedFunctor F),
    (inferInstance : Linear k (InducedCategory L F)), (inducedFunctor F).asEquivalence, hA, hL⟩

/-- Composition with functors isomorphic to identities changes nothing. -/
private theorem nonempty_conj_iso {L : Type w} [Category.{w} L] (F : A ⥤ B ⥤ L) {a : A ⥤ A}
    {b : B ⥤ B} {g : L ⥤ L} (i : a ≅ 𝟭 A) (j : b ≅ 𝟭 B) (l : g ≅ 𝟭 L) :
    Nonempty (a ⋙ F ⋙ (Functor.whiskeringLeft B B L).obj b ⋙
      (Functor.whiskeringRight B L L).obj g ≅ F) := by
  let s₁ := Functor.isoWhiskerRight i (F ⋙ (Functor.whiskeringLeft B B L).obj b ⋙
    (Functor.whiskeringRight B L L).obj g)
  let s₂ := Functor.isoWhiskerLeft F (Functor.isoWhiskerRight
    ((Functor.whiskeringLeft B B L).mapIso j) ((Functor.whiskeringRight B L L).obj g))
  let s₃ := Functor.isoWhiskerLeft F ((Functor.whiskeringRight B L L).mapIso l)
  exact ⟨s₁ ≪≫ s₂ ≪≫ s₃⟩

/-- A relation is well-founded if a map to a well-founded relation decreases strictly, except for
steps which leave a given subset. -/
private theorem wellFounded_of_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (hs : WellFounded s) (f : α → β) (q : α → Prop)
    (h : ∀ a b, r a b → s (f a) (f b) ∨ f a = f b ∧ ¬q a ∧ q b) : WellFounded r := by
  have key (x : β) : ∀ a, f a = x → Acc r a := by
    have hx := hs.apply x
    induction hx with
    | intro x _ ih =>
      have h₀ (a : α) (ha : f a = x) (hq : ¬q a) : Acc r a := by
        refine Acc.intro a fun b hb => ?_
        rcases h b a hb with h' | ⟨_, _, h'⟩
        · exact ih (f b) (by rw [← ha]; exact h') b rfl
        · exact (hq h').elim
      intro a ha
      refine Acc.intro a fun b hb => ?_
      rcases h b a hb with h' | ⟨h', hq, _⟩
      · exact ih (f b) (by rw [← ha]; exact h') b rfl
      · exact h₀ b (h'.trans ha) hq
  exact ⟨fun a => key (f a) a rfl⟩

/-- Above an element that is not maximal there is a minimal larger one. -/
private theorem exists_minimal_gt {α : Type*} [Preorder α] (h : WellFoundedLT α) (a b : α) :
    a < b → ∃ c, a < c ∧ ∀ d, a < d → ¬d < c := by
  have hb := h.wf.apply b
  induction hb with
  | intro b _ ih =>
    intro hab
    by_cases hd : ∃ d, a < d ∧ d < b
    · obtain ⟨d, had, hdb⟩ := hd
      exact ih d hdb had
    · exact ⟨b, hab, fun d had hdb => hd ⟨d, had, hdb⟩⟩

/-- A morphism killed by the cokernel of a monomorphism factors through the monomorphism. -/
private theorem exists_lift_of_comp_eq_zero {C : Type (w + 1)} [Category.{w} C] [Abelian C]
    {T X Y Z : C} {i : X ⟶ Y} [Mono i] {p : Y ⟶ Z} {h : i ≫ p = 0}
    (hp : IsColimit (CokernelCofork.ofπ p h)) (f : T ⟶ Y) (hf : f ≫ p = 0) :
    ∃ l : T ⟶ X, l ≫ i = f := by
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (Abelian.monoIsKernelOfCokernel _ hp) f hf
  exact ⟨l, hl⟩

/-- Subobjects of an extension by a simple object are detected by their intersections with the
smaller object and by their images in the simple one. -/
private theorem lt_or_of_simple_cokernel {C : Type (w + 1)} [Category.{w} C] [Abelian C]
    {X Y Z : C} {i : X ⟶ Y} [Mono i] {p : Y ⟶ Z} {h : i ≫ p = 0}
    (hp : IsColimit (CokernelCofork.ofπ p h)) [Simple Z] {A B : Subobject Y} (hAB : A < B) :
    Subobject.mk (pullback.fst i A.arrow) < Subobject.mk (pullback.fst i B.arrow) ∨
      Subobject.mk (pullback.fst i A.arrow) = Subobject.mk (pullback.fst i B.arrow) ∧
        A.arrow ≫ p = 0 ∧ B.arrow ≫ p ≠ 0 := by
  have hle : Subobject.mk (pullback.fst i A.arrow) ≤ Subobject.mk (pullback.fst i B.arrow) :=
    Subobject.mk_le_mk_of_comm
      (pullback.lift (pullback.fst i A.arrow)
        (pullback.snd i A.arrow ≫ Subobject.ofLE A B hAB.le)
        (by rw [Category.assoc, Subobject.ofLE_arrow, pullback.condition]))
      (by rw [pullback.lift_fst])
  rcases hle.lt_or_eq with hlt | he
  · exact Or.inl hlt
  obtain ⟨m, hm⟩ : ∃ m : pullback i B.arrow ⟶ pullback i A.arrow,
      m ≫ pullback.fst i A.arrow = pullback.fst i B.arrow :=
    ⟨Subobject.ofMkLEMk _ _ he.symm.le, Subobject.ofMkLEMk_comp _⟩
  have hfac {T : C} (t : T ⟶ X) (b : T ⟶ (B : C)) (e : t ≫ i = b ≫ B.arrow) :
      ∃ a : T ⟶ (A : C), a ≫ A.arrow = t ≫ i := by
    refine ⟨pullback.lift t b e ≫ m ≫ pullback.snd i A.arrow, ?_⟩
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hm,
      pullback.lift_fst_assoc]
  refine Or.inr ⟨he, ?_⟩
  by_contra hc
  have hq : B.arrow ≫ p ≠ 0 → A.arrow ≫ p ≠ 0 := fun hB hA => hc ⟨hA, hB⟩
  suffices hBA : B ≤ A from lt_irrefl _ (lt_of_lt_of_le hAB hBA)
  by_cases hB : B.arrow ≫ p = 0
  · obtain ⟨l, hl⟩ := exists_lift_of_comp_eq_zero hp B.arrow hB
    obtain ⟨a, ha⟩ := hfac l (𝟙 _) (by rw [hl, Category.id_comp])
    exact Subobject.le_of_comm a (ha.trans hl)
  · have : Epi (A.arrow ≫ p) := epi_of_nonzero_to_simple (hq hB)
    obtain ⟨T, s, t, hs, hst⟩ : ∃ (T : C) (s : T ⟶ (B : C)) (t : T ⟶ (A : C)),
        Epi s ∧ s ≫ B.arrow ≫ p = t ≫ A.arrow ≫ p :=
      ⟨pullback (B.arrow ≫ p) (A.arrow ≫ p), pullback.fst (B.arrow ≫ p) (A.arrow ≫ p),
        pullback.snd (B.arrow ≫ p) (A.arrow ≫ p), inferInstance, pullback.condition⟩
    obtain ⟨l, hl⟩ := exists_lift_of_comp_eq_zero hp (s ≫ B.arrow - t ≫ A.arrow)
      (by rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hst, sub_self])
    obtain ⟨a, ha⟩ := hfac l (s - t ≫ Subobject.ofLE A B hAB.le)
      (by rw [hl, Preadditive.sub_comp, Category.assoc, Subobject.ofLE_arrow])
    have hsA : (a + t) ≫ A.arrow = s ≫ B.arrow := by
      rw [Preadditive.add_comp, ha, hl, sub_add_cancel]
    have hz : B.arrow ≫ cokernel.π A.arrow = 0 := by
      rw [← cancel_epi s, ← Category.assoc, ← hsA, Category.assoc, cokernel.condition, comp_zero,
        comp_zero]
    obtain ⟨b, hb⟩ := exists_lift_of_comp_eq_zero (h := cokernel.condition A.arrow)
      (cokernelIsCokernel A.arrow) B.arrow hz
    exact Subobject.le_of_comm b hb

/-- Extensions by simple objects preserve the chain conditions. -/
private theorem chainConditions_of_simple_cokernel {C : Type (w + 1)} [Category.{w} C] [Abelian C]
    {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z} {h : i ≫ p = 0} (hi : Mono i)
    (hp : Nonempty (IsColimit (CokernelCofork.ofπ p h))) (hZ : Simple Z)
    (hX : IsArtinianObject X ∧ IsNoetherianObject X) :
    IsArtinianObject Y ∧ IsNoetherianObject Y := by
  obtain ⟨hp⟩ := hp
  obtain ⟨⟨h₁⟩, ⟨h₂⟩⟩ := hX
  have h₁' : WellFoundedLT (Subobject X) := h₁
  have h₂' : WellFoundedGT (Subobject X) := h₂
  let f (A : Subobject Y) : Subobject X := Subobject.mk (pullback.fst i A.arrow)
  have h₃ : WellFoundedLT (Subobject Y) := by
    refine ⟨wellFounded_of_map h₁'.wf f (fun A => A.arrow ≫ p ≠ 0) fun A B hAB => ?_⟩
    rcases lt_or_of_simple_cokernel hp (A := A) (B := B) hAB with hl | ⟨he, hA, hB⟩
    · exact Or.inl hl
    · exact Or.inr ⟨he, fun h' => h' hA, hB⟩
  have h₄ : WellFoundedGT (Subobject Y) := by
    refine ⟨wellFounded_of_map h₂'.wf f (fun A => A.arrow ≫ p = 0) fun A B hAB => ?_⟩
    rcases lt_or_of_simple_cokernel hp (A := B) (B := A) hAB with hl | ⟨he, hB, hA⟩
    · exact Or.inl hl
    · exact Or.inr ⟨he.symm, hA, hB⟩
  exact ⟨⟨h₃⟩, ⟨h₄⟩⟩

/-- Zero objects satisfy the chain conditions. -/
private theorem chainConditions_of_isZero {C : Type (w + 1)} [Category.{w} C] [Abelian C]
    {X : C} (hX : IsZero X) : IsArtinianObject X ∧ IsNoetherianObject X := by
  have hle (A B : Subobject X) : A ≤ B := Subobject.le_of_comm 0 (hX.eq_of_tgt _ _)
  have h₁ : WellFoundedLT (Subobject X) :=
    ⟨⟨fun A => Acc.intro A fun B (hB : B < A) =>
      absurd (lt_of_lt_of_le hB (hle A B)) (lt_irrefl B)⟩⟩
  have h₂ : WellFoundedGT (Subobject X) :=
    ⟨⟨fun A => Acc.intro A fun B (hB : A < B) =>
      absurd (lt_of_lt_of_le hB (hle B A)) (lt_irrefl A)⟩⟩
  exact ⟨⟨h₁⟩, ⟨h₂⟩⟩

/-- The quotient of a minimal larger subobject is simple. -/
private theorem simple_cokernel_of_minimal {C : Type (w + 1)} [Category.{w} C] [Abelian C]
    {X W : C} {M : Subobject X} {m : W ⟶ X} [Mono m] (hM : M < Subobject.mk m)
    (hmin : ∀ D, M < D → ¬D < Subobject.mk m) {i : (M : C) ⟶ W} (hi : i ≫ m = M.arrow)
    [Mono i] : Simple (cokernel i) := by
  have hπ : cokernel.π i ≠ 0 := fun h₀ => by
    obtain ⟨l, hl⟩ := exists_lift_of_comp_eq_zero (h := cokernel.condition i)
      (cokernelIsCokernel i) (𝟙 W) (by rw [h₀, comp_zero])
    refine lt_irrefl _ (lt_of_lt_of_le hM (Subobject.mk_le_of_comm l ?_))
    rw [← hi, ← Category.assoc, hl, Category.id_comp]
  constructor
  intro Q f _
  refine ⟨fun _ h₀ => hπ ?_, fun h₀ => ?_⟩
  · have hid : 𝟙 (cokernel i) = 0 := by
      rw [← cancel_epi f, h₀, zero_comp, zero_comp]
    rw [← Category.comp_id (cokernel.π i), hid, comp_zero]
  · obtain ⟨T, s, t, j, _, _, hst, hj⟩ : ∃ (T : C) (s : T ⟶ W) (t : T ⟶ Q) (j : (M : C) ⟶ T),
        Mono s ∧ Epi t ∧ s ≫ cokernel.π i = t ≫ f ∧ j ≫ s = i :=
      ⟨pullback (cokernel.π i) f, pullback.fst (cokernel.π i) f, pullback.snd (cokernel.π i) f,
        pullback.lift i 0 (by rw [cokernel.condition, zero_comp]), inferInstance, inferInstance,
        pullback.condition, by rw [pullback.lift_fst]⟩
    have hMD : M ≤ Subobject.mk (s ≫ m) :=
      Subobject.le_mk_of_comm j (by rw [← Category.assoc, hj, hi])
    have hDm : Subobject.mk (s ≫ m) ≤ Subobject.mk m := Subobject.mk_le_mk_of_comm s rfl
    rcases hMD.lt_or_eq with hlt | he
    · have hD : Subobject.mk m ≤ Subobject.mk (s ≫ m) := by
        rcases hDm.lt_or_eq with h' | h'
        · exact (hmin _ hlt h').elim
        · exact h'.symm.le
      obtain ⟨r, hr⟩ : ∃ r : W ⟶ T, r ≫ s ≫ m = m :=
        ⟨Subobject.ofMkLEMk m (s ≫ m) hD, Subobject.ofMkLEMk_comp _⟩
      have hrs : r ≫ s = 𝟙 W := by
        rw [← cancel_mono m, Category.assoc, hr, Category.id_comp]
      have : Epi ((r ≫ t) ≫ f) := by
        rw [Category.assoc, ← hst, ← Category.assoc, hrs, Category.id_comp]
        infer_instance
      have : Epi f := epi_of_epi (r ≫ t) f
      exact isIso_of_mono_of_epi f
    · obtain ⟨q, hq⟩ : ∃ q : T ⟶ (M : C), q ≫ M.arrow = s ≫ m :=
        ⟨Subobject.ofMkLE (s ≫ m) M he.symm.le, Subobject.ofMkLE_arrow _⟩
      have hqs : q ≫ i = s := by
        rw [← cancel_mono m, Category.assoc, hi, hq]
      refine (h₀ ?_).elim
      rw [← cancel_epi t, ← hst, ← hqs, Category.assoc, cokernel.condition, comp_zero, comp_zero]

/-- An object that satisfies both chain conditions has finite length. -/
private theorem hasFiniteLength_of_chainConditions {C : Type (w + 1)} [Category.{w} C] [Abelian C]
    (X : C) (h₁ : WellFoundedLT (Subobject X)) (h₂ : WellFoundedGT (Subobject X)) :
    TensorCat.HasFiniteLength X := by
  have key (M : Subobject X) : (∀ (W : C) (m : W ⟶ X) (_ : Mono m), Subobject.mk m = M →
      TensorCat.HasFiniteLength W) → TensorCat.HasFiniteLength X := by
    have hacc := h₂.wf.apply M
    induction hacc with
    | intro M _ ih =>
      intro hM
      by_cases hT : M = ⊤
      · exact hM X (𝟙 X) inferInstance ((Subobject.top_eq_id X).symm.trans hT.symm)
      · obtain ⟨B, hMB, hB⟩ := exists_minimal_gt h₁ M ⊤ (lt_top_iff_ne_top.2 hT)
        refine ih B hMB fun W m _ hm => ?_
        subst hm
        obtain ⟨i, hi⟩ : ∃ i : (M : C) ⟶ W, i ≫ m = M.arrow :=
          ⟨Subobject.ofLEMk M m hMB.le, Subobject.ofLEMk_comp _⟩
        have : Mono (i ≫ m) := by
          rw [hi]
          infer_instance
        have hmono : Mono i := mono_of_mono i m
        have hZ : Simple (cokernel i) := simple_cokernel_of_minimal hMB hB hi
        exact TensorCat.HasFiniteLength.step
          (hX := hM _ M.arrow inferInstance (Subobject.mk_arrow M)) (hZ := hZ) (i := i)
          (p := cokernel.π i) (w := cokernel.condition i) (hi := hmono)
          (hp := ⟨cokernelIsCokernel i⟩)
  refine key ⊥ fun W m _ hm => ?_
  constructor
  exact IsZero.of_mono_eq_zero m (Subobject.mk_eq_bot_iff_zero.1 hm)

private theorem tensorLocallyFinite (C : Type (w + 1)) [Category.{w} C] [Abelian C]
    [Linear k C] (h : Canon.IsLocallyFinite k C) : TensorCat.IsLocallyFinite k C := by
  obtain ⟨hf, hl⟩ := h
  refine ⟨⟨inferInstance, rfl⟩, hf, fun X => ?_⟩
  obtain ⟨⟨h₁⟩, ⟨h₂⟩⟩ := hl X
  exact hasFiniteLength_of_chainConditions X h₁ h₂

private theorem canonLocallyFinite (C : Type (w + 1)) [Category.{w} C] [Abelian C]
    [Linear k C] (h : TensorCat.IsLocallyFinite k C) : Canon.IsLocallyFinite k C := by
  obtain ⟨_, hf, hl⟩ := h
  refine ⟨hf, fun X => ?_⟩
  have hX := hl X
  induction hX
  case step => apply chainConditions_of_simple_cokernel <;> assumption
  rename_i h₀
  exact chainConditions_of_isZero h₀

/-- A finite category is a finite abelian category. -/
private theorem isFiniteAbelian_of_isFiniteCategory (C : Type (w + 1)) [Category.{w} C] [Abelian C]
    [Linear k C] (h : Canon.IsFiniteCategory k C) : TensorCat.IsFiniteAbelian k C := by
  have hl : TensorCat.IsLocallyFinite k C := tensorLocallyFinite C h.toIsLocallyFinite
  have hs : Finite (Canon.SimpleClass C) := h.finite_simpleClass
  refine { toIsLocallyFinite := hl, enoughProjectives := h.enoughProjectives, finite_simples := ?_ }
  unfold Canon.SimpleClass at hs
  obtain ⟨n, ⟨e⟩⟩ := @Finite.exists_equiv_fin _ hs
  refine ⟨n, fun i => (Quotient.out (e.symm i)).1, fun i => (Quotient.out (e.symm i)).2,
    fun Z hZ => ⟨e (Quotient.mk _ ⟨Z, hZ⟩), ?_⟩⟩
  obtain ⟨i⟩ := Quotient.exact ((Quotient.out_eq (e.symm (e (Quotient.mk _ ⟨Z, hZ⟩)))).trans
    (e.symm_apply_apply (Quotient.mk _ ⟨Z, hZ⟩)))
  exact ⟨i.symm⟩

/-- A finite abelian category is a finite category. -/
private theorem isFiniteCategory_of_isFiniteAbelian (C : Type (w + 1)) [Category.{w} C] [Abelian C]
    [Linear k C] (h : TensorCat.IsFiniteAbelian k C) : Canon.IsFiniteCategory k C := by
  have hl : Canon.IsLocallyFinite k C := canonLocallyFinite C h.toIsLocallyFinite
  refine { toIsLocallyFinite := hl, enoughProjectives := h.enoughProjectives,
           finite_simpleClass := ?_ }
  obtain ⟨n, S, _, hS⟩ := h.finite_simples
  choose f hf using hS
  unfold Canon.SimpleClass
  refine Finite.of_injective (fun c => f (Quotient.out c).1 (Quotient.out c).2) fun c d hcd => ?_
  refine Quotient.out_equiv_out.1 ?_
  obtain ⟨i⟩ := hf (Quotient.out c).1 (Quotient.out c).2
  obtain ⟨j⟩ := hf (Quotient.out d).1 (Quotient.out d).2
  exact ⟨i ≪≫ eqToIso (congrArg S hcd) ≪≫ j.symm⟩

/-- A Deligne tensor product of abelian categories is a Deligne product. -/
private theorem isDeligneProduct_of_isDeligneTensorProduct {C D E : Type (w + 1)} [Category.{w} C]
    [Abelian C] [Linear k C] [Category.{w} D] [Abelian D] [Linear k D] [Category.{w} E] [Abelian E]
    [Linear k E] {q : C ⥤ D ⥤ E} (h : TensorCat.IsDeligneTensorProduct k q) :
    Canon.IsDeligneProduct k q := by
  refine ⟨canonBilinear_iff.2 (tensorBilinear_iff.1 h.isRightExactBilinear),
    fun L _ _ _ F hF => ?_, fun L _ _ _ G G' hG hG' => ?_⟩
  · have := h.isEquivalence L
    obtain ⟨G, ⟨i⟩⟩ := exists_obj_iso
      (TensorCat.postcompBilinear k L q h.isRightExactBilinear)
      ⟨F, tensorBilinear_iff.2 (canonBilinear_iff.1 hF)⟩
    exact ⟨G.obj, canonLinear_iff.2 (tensorLinear_iff.1 G.property), ⟨i⟩⟩
  · have := h.isEquivalence L
    have hb := bijective_of_isEquivalence
      (TensorCat.postcompBilinear k L q h.isRightExactBilinear)
      ⟨G, tensorLinear_iff.2 (canonLinear_iff.1 hG)⟩
      ⟨G', tensorLinear_iff.2 (canonLinear_iff.1 hG')⟩
    exact hb

/-- Deligne products pass to equivalent categories, for functors in curried form. -/
private theorem isDeligneProduct_of_curried {C D E : Type (w + 1)} [Category.{w} C]
    [Abelian C] [Linear k C] [Category.{w} D] [Abelian D] [Linear k D] [Category.{w} E] [Abelian E]
    [Linear k E] {q : C ⥤ D ⥤ E} (h : Canon.IsDeligneProduct k q)
    (a : A ≌ C) (b : B ≌ D) (e : X ≌ E) [a.functor.Additive] [a.functor.Linear k]
    [b.functor.Additive] [b.functor.Linear k] [e.functor.Additive] [e.functor.Linear k]
    {p : A ⥤ B ⥤ X} (j : p ⋙ (Functor.whiskeringRight B X E).obj e.functor ≅
      a.functor ⋙ q ⋙ (Functor.whiskeringLeft B D E).obj b.functor) :
    Canon.IsDeligneProduct k p := by
  have hq := canonBilinear_iff.1 h.isRightExactBilinear
  refine ⟨canonBilinear_iff.2 ?_, fun L _ _ _ F hF => ?_, fun L _ _ _ G G' hG hG' => ?_⟩
  · let s := Functor.isoWhiskerRight j.symm ((Functor.whiskeringRight B E X).obj e.inverse)
    let t := Functor.isoWhiskerLeft p ((Functor.whiskeringRight B X X).mapIso e.unitIso.symm)
    have hc := biRightExact_conj (rightExact_functor (k := k) a) hq (rightExact_functor b)
      (rightExact_inverse e)
    exact biRightExact_of_iso (s ≪≫ t) hc
  · obtain ⟨L', _, _, _, U, _, _⟩ := exists_large (k := k) L
    have hc := biRightExact_conj (rightExact_inverse (k := k) a) (canonBilinear_iff.1 hF)
      (rightExact_inverse b) (rightExact_inverse U)
    obtain ⟨G, hG, ⟨γ⟩⟩ := h.exists_iso L' _ (canonBilinear_iff.2 hc)
    obtain ⟨c⟩ := nonempty_conj_iso F a.unitIso.symm b.unitIso.symm U.counitIso
    let s := Functor.isoWhiskerRight j ((Functor.whiskeringRight B E L).obj (G ⋙ U.functor))
    let t := Functor.isoWhiskerLeft a.functor (Functor.isoWhiskerRight γ
      ((Functor.whiskeringLeft B D L').obj b.functor ⋙
        (Functor.whiskeringRight B L' L).obj U.functor))
    exact ⟨e.functor ⋙ G ⋙ U.functor, canonLinear_iff.2 (rightExact_comp (rightExact_functor e)
      (rightExact_comp (canonLinear_iff.1 hG) (rightExact_functor U))), ⟨s ≪≫ t ≪≫ c⟩⟩
  · obtain ⟨L', _, _, _, U, _, _⟩ := exists_large (k := k) L
    let β (H : E ⥤ L') := Functor.isoWhiskerRight j.symm
      ((Functor.whiskeringRight B E L).obj (H ⋙ U.functor))
    let s (G : X ⥤ L) := Functor.isoWhiskerRight e.unitIso.symm (G ⋙ U.inverse ⋙ U.functor)
    let t (G : X ⥤ L) := Functor.isoWhiskerLeft G U.counitIso
    have hH (G : X ⥤ L) (hG : Canon.IsRightExactLinear k G) :
        Canon.IsRightExactLinear k (e.inverse ⋙ G ⋙ U.inverse) :=
      canonLinear_iff.2 (rightExact_comp (rightExact_inverse e)
        (rightExact_comp (canonLinear_iff.1 hG) (rightExact_inverse U)))
    refine map_bijective_of_square
      (S := Functor.whiskeringRight D E L' ⋙
        (Functor.whiskeringLeft C (D ⥤ E) (D ⥤ L')).obj q)
      (R := (Functor.whiskeringLeft A C (D ⥤ L')).obj a.functor ⋙
        (Functor.whiskeringRight A (D ⥤ L') (B ⥤ L)).obj
          ((Functor.whiskeringLeft B D L').obj b.functor ⋙
            (Functor.whiskeringRight B L' L).obj U.functor))
      (V := (Functor.whiskeringLeft X E L').obj e.functor ⋙
        (Functor.whiskeringRight X L' L).obj U.functor)
      (W := Functor.whiskeringRight B X L ⋙
        (Functor.whiskeringLeft A (B ⥤ X) (B ⥤ L)).obj p)
      (x := e.inverse ⋙ G ⋙ U.inverse) (y := e.inverse ⋙ G' ⋙ U.inverse)
      (β (e.inverse ⋙ G ⋙ U.inverse)) (β (e.inverse ⋙ G' ⋙ U.inverse)) (fun θ => ?_)
      (s G ≪≫ t G) (s G' ≪≫ t G') (h.map_bijective L' _ _ (hH G hG) (hH G' hG'))
    refine NatTrans.ext (funext fun x => NatTrans.ext (funext fun y => ?_))
    have hn := congrArg U.functor.map (θ.naturality ((j.inv.app x).app y))
    rw [U.functor.map_comp, U.functor.map_comp] at hn
    exact hn.symm

/-- Deligne products pass to equivalent categories. -/
private theorem isDeligneProduct_of_equivalence {C D E : Type (w + 1)} [Category.{w} C]
    [Abelian C] [Linear k C] [Category.{w} D] [Abelian D] [Linear k D] [Category.{w} E] [Abelian E]
    [Linear k E] {F : C × D ⥤ E} (h : Canon.IsDeligneProduct k (Functor.curry.obj F))
    (a : A ≌ C) (b : B ≌ D) (e : X ≌ E) [a.functor.Additive] [a.functor.Linear k]
    [b.functor.Additive] [b.functor.Linear k] [e.functor.Additive] [e.functor.Linear k]
    {p : A × B ⥤ X} (i : p ⋙ e.functor ≅ a.functor.prod b.functor ⋙ F) :
    Canon.IsDeligneProduct k (Functor.curry.obj p) := by
  let c₀ := Functor.curry.mapIso i
  let c : Functor.curry.obj (a.functor.prod b.functor ⋙ F) ≅
      a.functor ⋙ Functor.curry.obj F ⋙ (Functor.whiskeringLeft B D E).obj b.functor :=
    NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _))
  exact isDeligneProduct_of_curried h a b e (c₀ ≪≫ c)

/-- A Deligne tensor product followed by an equivalence is a Deligne tensor product. -/
private theorem isDeligneTensorProduct_postcomp {C D E P : Type (w + 1)} [Category.{w} C]
    [Preadditive C] [Linear k C] [Category.{w} D] [Preadditive D] [Linear k D] [Category.{w} E]
    [Abelian E] [Linear k E] [Category.{w} P] [Preadditive P] [Linear k P] {q : C ⥤ D ⥤ E}
    (h : TensorCat.IsDeligneTensorProduct k q) (G : E ⥤ P) [G.IsEquivalence]
    (hG : TensorCat.IsRightExactLinear k G) :
    TensorCat.IsDeligneTensorProduct k (q ⋙ (Functor.whiskeringRight D E P).obj G) := by
  have : HasFiniteProducts P := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence G.inv⟩
  have hG' : RightExact k G := tensorLinear_iff.1 hG
  have : G.asEquivalence.functor.Additive := hG'.1
  have : G.asEquivalence.functor.Linear k := hG'.2.1
  have hg : RightExact k G.inv := rightExact_inverse G.asEquivalence
  have hb : BiRightExact k (q ⋙ (Functor.whiskeringRight D E P).obj G) := by
    obtain ⟨h₁, h₂⟩ := tensorBilinear_iff.1 h.isRightExactBilinear
    refine ⟨fun x => ?_, fun y => ?_⟩
    · have h' := rightExact_comp (h₁ x) hG'
      exact h'
    · have h' := rightExact_comp (h₂ y) hG'
      exact h'
  refine ⟨tensorBilinear_iff.2 hb, ⟨abelianOfEquivalence G.inv, rfl⟩, fun L _ _ _ => ?_⟩
  have := h.isEquivalence L
  refine isEquivalence_of_bijective _ (fun K K' => ?_) fun K => ?_
  · have hK (K : P ⥤ L) (hK : TensorCat.IsRightExactLinear k K) :
        TensorCat.IsRightExactLinear k (G ⋙ K) :=
      tensorLinear_iff.2 (rightExact_comp hG' (tensorLinear_iff.1 hK))
    have h₁ := bijective_of_isEquivalence
      (TensorCat.postcompBilinear k L q h.isRightExactBilinear)
      ⟨G ⋙ K.obj, hK K.obj K.property⟩ ⟨G ⋙ K'.obj, hK K'.obj K'.property⟩
    have h₂ : Function.Bijective fun η : K.obj ⟶ K'.obj => Functor.whiskerLeft G η :=
      ⟨((Functor.whiskeringLeft E P L).obj G).map_injective,
        ((Functor.whiskeringLeft E P L).obj G).map_surjective⟩
    have h₃ := h₁.comp h₂
    exact h₃
  · obtain ⟨K₀, ⟨i⟩⟩ := exists_obj_iso
      (TensorCat.postcompBilinear k L q h.isRightExactBilinear) K
    let s := Functor.isoWhiskerLeft q ((Functor.whiskeringRight D E L).mapIso
      (Functor.isoWhiskerRight G.asEquivalence.unitIso.symm K₀.obj))
    exact ⟨⟨G.inv ⋙ K₀.obj, tensorLinear_iff.2
      (rightExact_comp hg (tensorLinear_iff.1 K₀.property))⟩, ⟨s ≪≫ i⟩⟩

variable {M N P : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [Category.{w} N]
  [Preadditive N] [Linear k N] [Category.{w} P] [Preadditive P] [Linear k P]

/-- A functor of two variables that corresponds, under linear equivalences, to a Deligne product of
small finite categories is a Deligne tensor product. -/
theorem isDeligneTensorProduct_of_small [Canon.IsFiniteCategory k A] [Canon.IsFiniteCategory k B]
    {Φ : A ⥤ B ⥤ X} (hΦ : Canon.IsDeligneProduct k Φ) (a : A ≌ M) (b : B ≌ N) (x : X ≌ P)
    [a.functor.Additive] [a.functor.Linear k] [b.functor.Additive] [b.functor.Linear k]
    [x.functor.Additive] [x.functor.Linear k] {T : M ⥤ N ⥤ P}
    (i : Functor.uncurry.obj Φ ⋙ x.functor ≅ a.functor.prod b.functor ⋙ Functor.uncurry.obj T) :
    TensorCat.IsDeligneTensorProduct k T := by
  have : HasFiniteProducts M := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence a.inverse⟩
  have : HasFiniteProducts N := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence b.inverse⟩
  let _ : Abelian M := abelianOfEquivalence a.inverse
  let _ : Abelian N := abelianOfEquivalence b.inverse
  have hM : Canon.IsFiniteCategory k M := Canon.isFiniteCategory_of_equivalence a.inverse
  have hN : Canon.IsFiniteCategory k N := Canon.isFiniteCategory_of_equivalence b.inverse
  have : TensorCat.IsFiniteAbelian k M := isFiniteAbelian_of_isFiniteCategory M hM
  have : TensorCat.IsFiniteAbelian k N := isFiniteAbelian_of_isFiniteCategory N hN
  obtain ⟨Y, _, _, _, q, hY, hq⟩ :=
    TensorCat.IsFiniteAbelian.exists_isDeligneTensorProduct k M N
  obtain ⟨_, rfl⟩ := hq.abelian
  have : Canon.IsFiniteCategory k Y := isFiniteCategory_of_isFiniteAbelian Y hY
  obtain ⟨y, e, _, _⟩ := Canon.FiniteCode.exists_equivalence k Y
  let E := a.functor.prod b.functor
  have : E.IsEquivalence := (a.prod b).isEquivalence_functor
  let p' : A × B ⥤ y.Obj := E ⋙ Functor.uncurry.obj q ⋙ e.inverse
  have hp : Canon.IsDeligneProduct k (Functor.curry.obj (Functor.uncurry.obj q)) := by
    rw [Functor.curry_obj_uncurry_obj]
    exact isDeligneProduct_of_isDeligneTensorProduct hq
  have hp' : Canon.IsDeligneProduct k (Functor.curry.obj p') :=
    isDeligneProduct_of_equivalence hp a b e
      (Functor.isoWhiskerLeft (E ⋙ Functor.uncurry.obj q) e.counitIso)
  obtain ⟨K, hK, _, ⟨κ⟩⟩ := exists_isEquivalence_of_isDeligneProduct hΦ hp'
  let G : Y ⥤ P := e.inverse ⋙ K.inv ⋙ x.functor
  let κ' : Functor.uncurry.obj Φ ⋙ K ≅ p' :=
    Functor.currying.fullyFaithfulInverse.preimageIso (curryCompIso Φ K ≪≫ κ)
  let j : E ⋙ Functor.uncurry.obj q ⋙ G ≅ E ⋙ Functor.uncurry.obj T :=
    Functor.isoWhiskerRight κ'.symm (K.inv ⋙ x.functor) ≪≫
      Functor.isoWhiskerLeft (Functor.uncurry.obj Φ)
        (Functor.isoWhiskerRight K.asEquivalence.unitIso.symm x.functor) ≪≫ i
  have hG : TensorCat.IsRightExactLinear k G := by
    obtain ⟨_, _, _⟩ := hK
    have : K.asEquivalence.functor.Additive := inferInstanceAs K.Additive
    have : K.asEquivalence.functor.Linear k := inferInstanceAs (K.Linear k)
    have : K.inv.Additive := inferInstanceAs K.asEquivalence.inverse.Additive
    have : K.inv.Linear k := inferInstanceAs (K.asEquivalence.inverse.Linear k)
    exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits _ _⟩
  exact (isDeligneTensorProduct_postcomp hq G hG).of_iso ((curryCompIso q G).symm ≪≫
    Functor.curry.mapIso (((Functor.whiskeringLeft _ _ P).obj E).preimageIso j) ≪≫
      eqToIso (Functor.curry_obj_uncurry_obj T))

end ComparisonTheorems.TCPresentation
