import Canon.CategoryTheory.Bicategory.Quotient
import Canon.Lemmas.Bicategory.StrictImage
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.SingleObj

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.QuotientSanity

section Quotient

variable {B : Type u} [Bicategory.{w, v} B]

/-- If every 2-morphism of `W` is an identity (in particular if `W` is empty), the identity
functor of `B` is the quotient of `B` by `W`: the quotient map is an isomorphism.
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
theorem isQuotientByTwoCells_id_of_identities (W : ∀ a b : B, MorphismProperty (a ⟶ b))
    (hW : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄ (θ : f ⟶ g), W a b θ → ∃ h : f = g, θ = eqToHom h) :
    (StrictPseudofunctor.id B).IsQuotientByTwoCells W := by
  unfold StrictPseudofunctor.IsQuotientByTwoCells
  exact ⟨@fun _ _ _ _ θ hθ => hW θ hθ, @fun _ _ F _ => ⟨F, rfl⟩, @fun _ _ _ _ h => h⟩

/-- A quotient of `B` by a set `W` of 2-morphisms identifies the source and target 1-cells of
every 2-morphism of `W`.
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
theorem isQuotientByTwoCells_map_eq {B' : Type u₂} [Bicategory.{w₂, v₂} B']
    {W : ∀ a b : B, MorphismProperty (a ⟶ b)} {q : StrictPseudofunctor B B'}
    (hq : q.IsQuotientByTwoCells W) {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) (hθ : W a b θ) :
    q.map f = q.map g := by
  obtain ⟨h, -⟩ := StrictPseudofunctor.IsUniversal.prop hq θ hθ
  exact h

/-- Two quotients of `B` by the same `W` are isomorphic in `Bicat_s`: there are strict functors
both ways whose composites are the identities.
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
theorem isQuotientByTwoCells_unique {B₁ B₂ : Type u₂} [Bicategory.{w₂, v₂} B₁]
    [Bicategory.{w₂, v₂} B₂] {W : ∀ a b : B, MorphismProperty (a ⟶ b)}
    {q₁ : StrictPseudofunctor B B₁} {q₂ : StrictPseudofunctor B B₂}
    (h₁ : q₁.IsQuotientByTwoCells W) (h₂ : q₂.IsQuotientByTwoCells W) :
    ∃ (G : StrictPseudofunctor B₁ B₂) (G' : StrictPseudofunctor B₂ B₁),
      (G.comp G').toPrelaxFunctor = (StrictPseudofunctor.id B₁).toPrelaxFunctor ∧
      (G'.comp G).toPrelaxFunctor = (StrictPseudofunctor.id B₂).toPrelaxFunctor := by
  obtain ⟨G, hG⟩ := StrictPseudofunctor.IsUniversal.exists_lift h₁ B₂ q₂
    (StrictPseudofunctor.IsUniversal.prop h₂)
  obtain ⟨G', hG'⟩ := StrictPseudofunctor.IsUniversal.exists_lift h₂ B₁ q₁
    (StrictPseudofunctor.IsUniversal.prop h₁)
  refine ⟨G, G', StrictPseudofunctor.IsUniversal.lift_unique h₁ B₁ _ _ ?_,
    StrictPseudofunctor.IsUniversal.lift_unique h₂ B₂ _ _ ?_⟩
  · calc (q₁.comp (G.comp G')).toPrelaxFunctor
          = (q₁.comp G).toPrelaxFunctor.comp G'.toPrelaxFunctor := rfl
      _ = q₂.toPrelaxFunctor.comp G'.toPrelaxFunctor := by rw [hG]
      _ = q₁.toPrelaxFunctor := hG'
  · calc (q₂.comp (G'.comp G)).toPrelaxFunctor
          = (q₂.comp G').toPrelaxFunctor.comp G.toPrelaxFunctor := rfl
      _ = q₁.toPrelaxFunctor.comp G.toPrelaxFunctor := by rw [hG']
      _ = q₂.toPrelaxFunctor := hG

/-- If every 1-morphism of `W` is an identity (in particular if `W` is empty), the identity
functor of the strict 2-category `B` is the quotient of `B` by `W`: the quotient map is an
isomorphism.
Catalogue: qt-def-quotient-of-a-strict-2-category-obtained-by-declaring-a-set. -/
theorem isQuotientByOneCells_id_of_identities [Bicategory.Strict B] (W : MorphismProperty B)
    (hW : ∀ ⦃a b : B⦄ (f : a ⟶ b), W f → ∃ h : a = b, f = eqToHom h) :
    (StrictPseudofunctor.id B).IsQuotientByOneCells W := by
  unfold StrictPseudofunctor.IsQuotientByOneCells
  exact ⟨⟨inferInstance, @fun _ _ f hf => hW f hf⟩, @fun _ _ F _ => ⟨F, rfl⟩,
    @fun _ _ _ _ h => h⟩

/-- A quotient of a strict 2-category `B` by a set `W` of 1-morphisms identifies the source and
target objects of every 1-morphism of `W`.
Catalogue: qt-def-quotient-of-a-strict-2-category-obtained-by-declaring-a-set. -/
theorem isQuotientByOneCells_obj_eq [Bicategory.Strict B] {B' : Type u₂}
    [Bicategory.{w₂, v₂} B'] {W : MorphismProperty B} {q : StrictPseudofunctor B B'}
    (hq : q.IsQuotientByOneCells W) {a b : B} (f : a ⟶ b) (hf : W f) : q.obj a = q.obj b := by
  obtain ⟨h, -⟩ := (StrictPseudofunctor.IsUniversal.prop hq).2 f hf
  exact h

/-- If `W` is empty, the quotient map `q : B → B'` of the strict 2-category `B` by `W` is an
isomorphism: there is `G : B' → B` with `q ≫ G = 𝟙` and `G ≫ q = 𝟙`.
Catalogue: qt-def-quotient-of-a-strict-2-category-obtained-by-declaring-a-set. -/
theorem isQuotientByOneCells_bot_iso {B' : Type u} [Bicategory.{w, v} B'] [Bicategory.Strict B]
    (q : StrictPseudofunctor B B') (hq : q.IsQuotientByOneCells (⊥ : MorphismProperty B)) :
    ∃ G : StrictPseudofunctor B' B,
      (q.comp G).toPrelaxFunctor = (StrictPseudofunctor.id B).toPrelaxFunctor ∧
      (G.comp q).toPrelaxFunctor = (StrictPseudofunctor.id B').toPrelaxFunctor := by
  obtain ⟨G, hG⟩ := StrictPseudofunctor.IsUniversal.exists_lift hq B (StrictPseudofunctor.id B)
    ⟨inferInstance, fun _ _ _ h => absurd h id⟩
  refine ⟨G, hG, StrictPseudofunctor.IsUniversal.lift_unique hq B' _ _ ?_⟩
  calc (q.comp (G.comp q)).toPrelaxFunctor
      = (q.comp G).toPrelaxFunctor.comp q.toPrelaxFunctor := rfl
    _ = q.toPrelaxFunctor := by rw [hG]; rfl

end Quotient

section Universal

/-- Two prelax functors with the same objects, 1-cell images and 2-cell images are equal. -/
theorem prelaxFunctor_ext {B : Type u} [Bicategory.{w, v} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] {P P' : PrelaxFunctor B C} : (∀ a, P.obj a = P'.obj a) →
    (∀ {a b : B} (f : a ⟶ b), P.map f ≍ P'.map f) →
    (∀ {a b : B} {f g : a ⟶ b} (θ : f ⟶ g), P.map₂ θ ≍ P'.map₂ θ) → P = P' := by
  obtain ⟨⟨⟨obj, map⟩, map₂⟩, -, -⟩ := P
  obtain ⟨⟨⟨obj', map'⟩, map₂'⟩, -, -⟩ := P'
  intro h_obj h_map h_map₂
  obtain rfl : obj = obj' := funext h_obj
  obtain rfl : @map = @map' := by
    funext a b f
    exact eq_of_heq (h_map f)
  obtain rfl : @map₂ = @map₂' := by
    funext a b f g θ
    exact eq_of_heq (h_map₂ θ)
  rfl

/-- A charged flag: an integer `n` and a flag `b`. A morphism `(n, b) ⟶ (n', b')` exists iff
`n = n'` and `b` implies `b'`; the tensor product adds charges and takes the `or` of flags.
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
@[ext]
structure Charged where
  /-- The integer charge. -/
  n : ℤ
  /-- The flag. -/
  b : Bool

/-- Charged flags are ordered by `(n, b) ≤ (n', b')` iff `n = n'` and `b` implies `b'`. -/
instance : Preorder Charged where
  le x y := x.n = y.n ∧ (x.b = true → y.b = true)
  le_refl _ := ⟨rfl, id⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h'.2 ∘ h.2⟩

/-- The tensor product of charged flags. -/
def Charged.tensor (x y : Charged) : Charged :=
  ⟨x.n + y.n, x.b || y.b⟩

/-- The tensor product of charged flags is monotone in both arguments. -/
theorem Charged.tensor_le {x x' y y' : Charged} (h : x ≤ x') (h' : y ≤ y') :
    x.tensor y ≤ x'.tensor y' := by
  refine ⟨congrArg₂ (· + ·) h.1 h'.1, ?_⟩
  simp only [Charged.tensor, Bool.or_eq_true]
  exact Or.imp h.2 h'.2

/-- The monoidal structure on charged flags: tensor product `Charged.tensor`, unit `(0, false)`,
and the structure isomorphisms `eqToIso` (every hom-set is a subsingleton). -/
instance : MonoidalCategory Charged where
  tensorObj := Charged.tensor
  whiskerLeft _ _ _ f := homOfLE (Charged.tensor_le le_rfl (leOfHom f))
  whiskerRight f _ := homOfLE (Charged.tensor_le (leOfHom f) le_rfl)
  tensorHom f g := homOfLE (Charged.tensor_le (leOfHom f) (leOfHom g))
  tensorUnit := ⟨0, false⟩
  associator _ _ _ := eqToIso (by ext <;> simp only [Charged.tensor, add_assoc, Bool.or_assoc])
  leftUnitor _ := eqToIso (by ext <;> simp only [Charged.tensor, zero_add, Bool.false_or])
  rightUnitor _ := eqToIso (by ext <;> simp only [Charged.tensor, add_zero, Bool.or_false])
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The one-object bicategory whose 1-cells are charged flags: `BZ` with every 1-cell `n`
doubled into `(n, false)` and `(n, true)`, joined by a non-invertible 2-cell.
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
abbrev ZB : Type :=
  MonoidalSingleObj Charged

/-- `ZB` has at most one 2-cell between two 1-cells. -/
instance (a b : ZB) (f g : a ⟶ b) : Subsingleton (f ⟶ g) :=
  inferInstanceAs (Subsingleton (@Quiver.Hom Charged _ f g))

/-- `BZ` has at most one 2-cell between two 1-cells. -/
instance (a b : BZ) (f g : a ⟶ b) : Subsingleton (f ⟶ g) :=
  inferInstanceAs (Subsingleton (ULift (PLift (@Discrete.as ℤ f = @Discrete.as ℤ g))))

/-- A 2-cell of `ZB` is an inequality of charged flags. -/
theorem zb_le_of_twoCell {a b : ZB} {f g : a ⟶ b} (θ : f ⟶ g) : @LE.le Charged _ f g :=
  @leOfHom Charged _ f g θ

/-- The 2-cell of `ZB` given by an inequality of charged flags. -/
def zbTwoCell {x y : Charged} (h : x ≤ y) :
    (x : MonoidalSingleObj.star Charged ⟶ MonoidalSingleObj.star Charged) ⟶ y :=
  @homOfLE Charged _ x y h

/-- A charged flag, seen as a 1-cell of `ZB`. -/
abbrev zbOne (x : Charged) : MonoidalSingleObj.star Charged ⟶ MonoidalSingleObj.star Charged :=
  x

/-- The 2-cells to be declared identities: those from a flag `false` to a flag `true`. -/
def zbW : ∀ a b : ZB, MorphismProperty (a ⟶ b) :=
  fun _ _ X Y _ => Charged.b X = false ∧ Charged.b Y = true

/-- The quotient map `ZB → BZ`, forgetting the flag. -/
def zbQuot : StrictPseudofunctor ZB BZ :=
  StrictPseudofunctor.mk'
    { obj := fun _ => BZ.star
      map := fun x => BZ.ofInt (Charged.n x)
      map₂ := fun θ => eqToHom (congrArg BZ.ofInt (zb_le_of_twoCell θ).1)
      map₂_id := fun _ => Subsingleton.elim _ _
      map₂_comp := fun _ _ => Subsingleton.elim _ _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun _ _ _ _ => Subsingleton.elim _ _
      map₂_whisker_right := fun _ _ => Subsingleton.elim _ _
      map₂_left_unitor := fun _ => Subsingleton.elim _ _
      map₂_right_unitor := fun _ => Subsingleton.elim _ _
      map₂_associator := fun _ _ _ => Subsingleton.elim _ _ }

/-- The section `BZ → ZB`, `n ↦ (n, false)`. -/
def zbSection : StrictPseudofunctor BZ ZB :=
  StrictPseudofunctor.mk'
    { obj := fun _ => MonoidalSingleObj.star Charged
      map := fun n => (⟨Discrete.as n, false⟩ : Charged)
      map₂ := fun φ => zbTwoCell ⟨@Discrete.eq_of_hom ℤ _ _ φ, id⟩
      map₂_id := fun _ => Subsingleton.elim _ _
      map₂_comp := fun _ _ => Subsingleton.elim _ _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun _ _ _ _ => Subsingleton.elim _ _
      map₂_whisker_right := fun _ _ => Subsingleton.elim _ _
      map₂_left_unitor := fun _ => Subsingleton.elim _ _
      map₂_right_unitor := fun _ => Subsingleton.elim _ _
      map₂_associator := fun _ _ _ => Subsingleton.elim _ _ }

/-- The property of sending every 2-cell in `zbW` to an identity, on strict functors out of
`ZB`. -/
def zbP : ∀ (C : Type) [Bicategory.{0, 0} C], StrictPseudofunctor ZB C → Prop :=
  fun _ _ F => F.SendsToIdentities₂ zbW

/-- The section followed by the quotient map is the identity of `BZ`. -/
theorem zbSection_comp_zbQuot {C : Type} [Bicategory.{0, 0} C] (G : StrictPseudofunctor BZ C) :
    (zbSection.comp (zbQuot.comp G)).toPrelaxFunctor = G.toPrelaxFunctor :=
  prelaxFunctor_ext (fun _ => rfl) (fun _ => HEq.rfl)
    (fun θ => heq_of_eq (congrArg G.map₂ (Subsingleton.elim _ θ)))

/-- A strict functor sending `zbW` to identities does not see the flag on 1-cells. -/
theorem zbP_map_eq {C : Type} [Bicategory.{0, 0} C] {F : StrictPseudofunctor ZB C}
    (hF : zbP C F) (x : Charged) :
    F.map (X := MonoidalSingleObj.star Charged) (Y := MonoidalSingleObj.star Charged)
      (⟨x.n, false⟩ : Charged) = F.map (X := MonoidalSingleObj.star Charged)
      (Y := MonoidalSingleObj.star Charged) x := by
  obtain ⟨n, b⟩ := x
  cases b
  · rfl
  · exact (hF (f := (⟨n, false⟩ : Charged)) (g := (⟨n, true⟩ : Charged))
      (zbTwoCell ⟨rfl, fun _ => rfl⟩) ⟨rfl, rfl⟩).1

/-- `zbQuot : ZB → BZ` is universal among strict functors sending the 2-cells
`(n, false) ⟶ (n, true)` to identities: `BZ` is the quotient of `ZB` by `zbW`.
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
theorem zbQuot_isUniversal : StrictPseudofunctor.IsUniversal zbP zbQuot where
  prop := fun _ _ _ _ θ _ =>
    ⟨congrArg BZ.ofInt (zb_le_of_twoCell θ).1, Subsingleton.elim _ _⟩
  exists_lift := fun C _ F hF => by
    refine ⟨zbSection.comp F, prelaxFunctor_ext (fun _ => rfl)
      (fun f => heq_of_eq (zbP_map_eq hF f)) ?_⟩
    intro a b f g θ
    obtain rfl : a = MonoidalSingleObj.star Charged := rfl
    obtain rfl : b = MonoidalSingleObj.star Charged := rfl
    obtain ⟨n, b⟩ := f
    obtain ⟨n', b'⟩ := g
    obtain ⟨hn, hb⟩ := zb_le_of_twoCell θ
    dsimp only at hn hb
    subst hn
    have h₁ : ∀ φ : zbOne ⟨n, false⟩ ⟶ zbOne ⟨n, false⟩,
        F.map₂ φ = 𝟙 _ := fun φ => (congrArg F.map₂ (Subsingleton.elim φ (𝟙 _))).trans
          (F.map₂_id _)
    refine HEq.trans (heq_of_eq (h₁ (zbSection.map₂ (zbQuot.map₂ θ)))) ?_
    cases b <;> cases b'
    · rw [Subsingleton.elim θ (𝟙 _), F.map₂_id]
      exact HEq.rfl
    · obtain ⟨h, hθ⟩ := hF θ ⟨rfl, rfl⟩
      rw [hθ]
      exact (conj_eqToHom_iff_heq _ _ rfl h).1
        (by simp only [eqToHom_refl, eqToHom_trans, Category.comp_id])
    · exact absurd (hb rfl) (by decide)
    · have h := zbP_map_eq hF ⟨n, true⟩
      rw [Subsingleton.elim θ (𝟙 _), F.map₂_id]
      exact (conj_eqToHom_iff_heq _ _ h h).1
        (by simp only [Category.id_comp, eqToHom_trans, eqToHom_refl])
  lift_unique := fun C _ G G' h => by
    rw [← zbSection_comp_zbQuot G, ← zbSection_comp_zbQuot G']
    exact congrArg zbSection.toPrelaxFunctor.comp h

/-- `zbQuot` is the quotient of `ZB` by declaring the 2-cells of `zbW` to be identities.
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
theorem zbQuot_isQuotientByTwoCells : zbQuot.IsQuotientByTwoCells zbW :=
  zbQuot_isUniversal

/-- Test (Schommer-Pries, Lemma 2.92, conclusion): the quotient map `zbQuot : ZB → BZ` is
surjective on 1-cells (and, both bicategories having one object, bijective on objects); every
2-cell of `BZ` is an identity, so it is surjective on 2-cells as well.
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
theorem zbQuot_map_surjective :
    Function.Surjective (zbQuot.map : (MonoidalSingleObj.star Charged ⟶
      MonoidalSingleObj.star Charged) → (BZ.star ⟶ BZ.star)) :=
  fun n => ⟨zbOne ⟨Discrete.as n, false⟩, Discrete.ext rfl⟩

end Universal

section OneCells

open Limits

/-- Two prelax functors out of a locally discrete bicategory are equal when they agree on objects
and on 1-cells. -/
theorem prelaxFunctor_ext_locallyDiscrete {D : Type u} [Category.{v} D] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] {P P' : PrelaxFunctor (LocallyDiscrete D) C}
    (h_obj : ∀ a, P.obj a = P'.obj a)
    (h_map : ∀ {a b : LocallyDiscrete D} (f : a ⟶ b), P.map f ≍ P'.map f) : P = P' := by
  refine prelaxFunctor_ext h_obj h_map ?_
  intro a b f g θ
  obtain rfl := LocallyDiscrete.eq_of_hom θ
  rw [Subsingleton.elim θ (𝟙 f), P.map₂_id, P'.map₂_id]
  have key : ∀ {x y x' y' : C} (p : x ⟶ y) (p' : x' ⟶ y'), x = x' → y = y' → p ≍ p' →
      𝟙 p ≍ 𝟙 p' := by
    rintro x y _ _ p p' rfl rfl h
    obtain rfl := eq_of_heq h
    rfl
  exact key _ _ (h_obj a) (h_obj b) (h_map f)

/-- A functor to the underlying category of a strict 2-category, as a strict functor out of a
locally discrete bicategory. -/
def strictOfFunctor {D : Type u} [Category.{v} D] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    [Bicategory.Strict C] (K : D ⥤ C) : StrictPseudofunctor (LocallyDiscrete D) C :=
  StrictPseudofunctor.mk''
    { obj := fun a => K.obj a.as
      map := fun f => K.map f.as
      map₂ := fun θ => eqToHom (congrArg (fun f => K.map f.as) (LocallyDiscrete.eq_of_hom θ))
      map₂_id := fun _ => rfl
      map₂_comp := fun _ _ => (eqToHom_trans _ _).symm
      map_id := fun a => K.map_id a.as
      map_comp := fun f g => K.map_comp f.as g.as
      map₂_whisker_left := fun f _ _ _ => by simp only [whiskerLeft_eqToHom, eqToHom_trans]
      map₂_whisker_right := fun _ g => by simp only [eqToHom_whiskerRight, eqToHom_trans] }

/-- The natural numbers as the 1-cells of one object, composed by addition. -/
abbrev Counting : Type :=
  LocallyDiscrete (SingleObj (Multiplicative ℕ))

/-- The natural number `n` as a 1-cell. -/
abbrev count (n : ℕ) : (⟨SingleObj.star _⟩ : Counting) ⟶ ⟨SingleObj.star _⟩ :=
  ⟨Multiplicative.ofAdd n⟩

/-- A strict functor out of `Counting` is determined by the image of the 1-cell `1`. -/
theorem counting_ext {C : Type u} [Bicategory.{w, v} C] {G G' : StrictPseudofunctor Counting C}
    (h : G.obj ⟨SingleObj.star _⟩ = G'.obj ⟨SingleObj.star _⟩)
    (h₁ : G.map (count 1) ≍ G'.map (count 1)) : G.toPrelaxFunctor = G'.toPrelaxFunctor := by
  have comp_heq : ∀ {x y : C} (f g : x ⟶ x) (f' g' : y ⟶ y), x = y → f ≍ f' → g ≍ g' →
      f ≫ g ≍ f' ≫ g' := by
    rintro x _ f g f' g' rfl ⟨⟩ ⟨⟩
    rfl
  have key : ∀ n : ℕ, G.map (count n) ≍ G'.map (count n) := by
    intro n
    induction n with
    | zero =>
      have e : ∀ K : StrictPseudofunctor Counting C, K.map (count 0) = 𝟙 _ := fun K => K.map_id _
      rw [e, e, h]
    | succ n ih =>
      have e : ∀ K : StrictPseudofunctor Counting C,
          K.map (count (n + 1)) = K.map (count n) ≫ K.map (count 1) := fun K => by
        rw [← K.map_comp]
        congr 1
        exact Discrete.ext (add_comm n 1)
      rw [e, e]
      exact comp_heq _ _ _ _ h ih h₁
  exact prelaxFunctor_ext_locallyDiscrete (fun _ => h) fun f => key f.as.toAdd

/-- Of two parallel 1-cells between two objects declare the first to be an identity. The quotient
has one object and the powers of the second 1-cell, that is, the natural numbers under addition; it
is a strict 2-category, although the powers are not composites in the given 2-category.
Catalogue: qt-def-quotient-of-a-strict-2-category-obtained-by-declaring-a-set. -/
theorem exists_isQuotientByOneCells_parallelPair :
    ∃ q : StrictPseudofunctor (LocallyDiscrete WalkingParallelPair)
        (LocallyDiscrete (SingleObj (Multiplicative ℕ))),
      q.IsQuotientByOneCells (.single
        (⟨.left⟩ : (⟨.zero⟩ : LocallyDiscrete WalkingParallelPair) ⟶ ⟨.one⟩)) := by
  refine ⟨strictOfFunctor (parallelPair (count 0) (count 1)),
    ⟨inferInstance, by rintro _ _ _ ⟨⟩; exact ⟨rfl, rfl⟩⟩, ?_, fun C _ G G' h =>
      counting_ext
        (congrArg (fun K : PrelaxFunctor (LocallyDiscrete WalkingParallelPair) C => K.obj ⟨.zero⟩) h)
        (congr_arg_heq (fun K : PrelaxFunctor (LocallyDiscrete WalkingParallelPair) C =>
          K.map (⟨.right⟩ : (⟨.zero⟩ : LocallyDiscrete WalkingParallelPair) ⟶ ⟨.one⟩)) h)⟩
  rintro C _ F ⟨hC, hF⟩
  obtain ⟨h, e⟩ := hF _ (MorphismProperty.prop_single _)
  let x : End (F.obj ⟨.zero⟩) :=
    F.map (⟨.right⟩ : (⟨.zero⟩ : LocallyDiscrete WalkingParallelPair) ⟶ ⟨.one⟩) ≫ eqToHom h.symm
  refine ⟨strictOfFunctor (SingleObj.functor (powersHom (End (F.obj ⟨.zero⟩)) x)), ?_⟩
  have heq_id : ∀ {a b : C} (h : a = b), 𝟙 a ≍ eqToHom h := by
    rintro a _ rfl
    rfl
  have heq_comp : ∀ {a b c : C} (f : a ⟶ b) (h : b = c), f ≫ eqToHom h ≍ f := by
    rintro a b _ f rfl
    exact heq_of_eq (Strict.comp_id f)
  refine prelaxFunctor_ext_locallyDiscrete ?_ ?_
  · rintro ⟨_ | _⟩
    · rfl
    · exact h
  · rintro ⟨a⟩ ⟨b⟩ ⟨f⟩
    rcases f with _ | _ | _
    · exact (heq_of_eq (pow_zero x)).trans ((heq_id h).trans (heq_of_eq e.symm))
    · exact (heq_of_eq (pow_one x)).trans (heq_comp _ _)
    · refine (heq_of_eq (pow_zero x)).trans (HEq.trans ?_ (heq_of_eq (F.map_id _).symm))
      rcases a with _ | _
      · rfl
      · exact (by rw [h] : 𝟙 (F.obj ⟨.zero⟩) ≍ 𝟙 (F.obj ⟨.one⟩))

/-- Let `W` be the set of 1-morphisms of a sub-2-category of `B` that has all the objects and in which
every 1-morphism is invertible, as in Lemma 2.94 of the source. Then the quotient of `B` by `W` among
strict 2-categories is the quotient among all bicategories, which the source takes.
Catalogue: qt-def-quotient-of-a-strict-2-category-obtained-by-declaring-a-set. -/
theorem isQuotientByOneCells_iff_isUniversal {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {W : MorphismProperty B}
    (hid : ∀ a : B, W (𝟙 a))
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g))
    (hinv : ∀ {a b : B} (f : a ⟶ b), W f → ∃ g : b ⟶ a, W g ∧ f ≫ g = 𝟙 a ∧ g ≫ f = 𝟙 b)
    (q : StrictPseudofunctor B B') :
    q.IsQuotientByOneCells W ↔
      q.IsUniversal fun C (_ : Bicategory C) F => F.SendsToIdentities₁ W :=
  AdditionalLemmas.StrictImage.isQuotientByOneCells_iff ⟨hid, hcomp, hinv⟩

end OneCells

section HomotopyCategory

/-- In `Ho(B)`, 1-cells joined by an invertible 2-cell have the same class.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
theorem homotopyCategory_homMk_eq_of_iso {B : Type u} [Bicategory.{w, v} B] {a b : B}
    {f g : a ⟶ b} (i : f ≅ g) : Ho.homMk f = Ho.homMk g :=
  Quotient.sound ⟨i⟩

/-- In `Ho` of `Type` (one object, types as 1-cells, functions as 2-cells) the classes of
`PEmpty` and `PUnit` differ, although there is a (non-invertible) 2-cell `PEmpty ⟶ PUnit`.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
theorem homotopyCategory_homMk_pempty_ne_punit :
    Ho.homMk (a := MonoidalSingleObj.star (Type)) (b := MonoidalSingleObj.star (Type))
      (PEmpty : Type) ≠ Ho.homMk (PUnit : Type) := by
  intro h
  unfold Ho.homMk at h
  obtain ⟨i⟩ := Quotient.exact h
  let j : (PUnit : Type) ⟶ (PEmpty : Type) := i.inv
  exact (j PUnit.unit).elim

/-- For a locally discrete bicategory (only identity 2-cells), `Ho` identifies no two 1-cells:
`Ho(LocallyDiscrete C)` has the morphisms of `C`.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
theorem homotopyCategory_locallyDiscrete_homMk_injective {C : Type u} [Category.{v} C]
    {a b : LocallyDiscrete C} {f g : a ⟶ b}
    (h : Ho.homMk f = Ho.homMk g) : f = g := by
  unfold Ho.homMk at h
  obtain ⟨i⟩ := Quotient.exact h
  exact LocallyDiscrete.eq_of_hom i.hom

end HomotopyCategory

section BZ

/-- In `BZ`, composing the 1-morphisms `2` and `3` gives `5`: composition is addition.
Catalogue: qt-con-the-one-object-bicategory-bz. -/
theorem bz_ofInt_two_comp_three : BZ.ofInt 2 ≫ BZ.ofInt 3 = BZ.ofInt 5 :=
  rfl

/-- The identity 1-morphism of the object of `BZ` is `0`, and `BZ` has no other object.
Catalogue: qt-con-the-one-object-bicategory-bz. -/
theorem bz_id_eq_ofInt_zero : 𝟙 BZ.star = BZ.ofInt 0 ∧ ∀ a : BZ, a = BZ.star :=
  ⟨rfl, fun _ => rfl⟩

/-- Distinct integers are distinct 1-morphisms of `BZ`.
Catalogue: qt-con-the-one-object-bicategory-bz. -/
theorem bz_ofInt_injective : Function.Injective BZ.ofInt :=
  fun _ _ h => congrArg Discrete.as h

/-- `BZ` has only identity 2-morphisms: a 2-morphism `f ⟶ g` forces `f = g`.
Catalogue: qt-con-the-one-object-bicategory-bz. -/
theorem bz_eq_of_twoCell {f g : BZ.star ⟶ BZ.star} (θ : f ⟶ g) : f = g :=
  Discrete.ext (Discrete.eq_of_hom θ)

end BZ

section ZeroTruncation

/-- A free generating datum with one generating object `x` and one generating 1-cell `x → I`.
Catalogue: qt-def-0-truncation-of-a-free-generating-datum. -/
def exDatum : MonoidalGeneratingDatum.{0} where
  trunc₁ :=
    { gen₀ := Unit
      gen₁ := Unit
      src := fun _ => .of ()
      tgt := fun _ => .unit }
  gen₂ := PEmpty
  src₂ := PEmpty.elim
  tgt₂ := PEmpty.elim
  src_src₂ ζ := ζ.elim
  tgt_src₂ ζ := ζ.elim

/-- The 0-truncation has no generating 1-cells and no generating 2-cells.
Catalogue: qt-def-0-truncation-of-a-free-generating-datum. -/
theorem zeroTruncation_isEmpty_gen (G : MonoidalGeneratingDatum.{u}) :
    IsEmpty G.zeroTruncation.trunc₁.gen₁ ∧ IsEmpty G.zeroTruncation.gen₂ :=
  ⟨⟨fun x => PEmpty.elim x⟩, ⟨fun x => PEmpty.elim x⟩⟩

/-- The 0-truncation keeps the generating objects: `G''₀ ≃ G₀`.
Catalogue: qt-def-0-truncation-of-a-free-generating-datum. -/
theorem zeroTruncation_gen₀_equiv (G : MonoidalGeneratingDatum.{u}) :
    Nonempty (G.zeroTruncation.trunc₁.gen₀ ≃ G.trunc₁.gen₀) :=
  ⟨Equiv.refl _⟩

/-- In the 0-truncation of `exDatum` there is no binary word `x → I` (in `exDatum` the generator
is one): only identities and the unit and associativity symbols remain.
Catalogue: qt-def-0-truncation-of-a-free-generating-datum. -/
theorem zeroTruncation_exDatum_isEmpty_word :
    IsEmpty (exDatum.zeroTruncation.trunc₁.BinaryWord (.of ()) .unit) := by
  have key : ∀ X Y (_ : exDatum.zeroTruncation.trunc₁.BinaryWord X Y),
      X = .of () → Y = .unit → False := by
    intro X Y w hX hY
    cases w with
    | id => subst hX; cases hY
    | sym x => cases x <;> cases hX
    | symInv x => cases x <;> cases hY
    | gen f => exact PEmpty.elim f
  exact ⟨fun w => key _ _ w rfl rfl⟩

end ZeroTruncation

section ZeroTruncationMaps

/-- The 0-truncation has the empty set of generating 1-cells, with the empty source and target
maps: `G''₁ = ∅`, whatever the generating 1-cells of `G` are. Catches a `zeroTruncation` that keeps
the generating 1-cells of `G` (the 1-truncation `G'`): its source map is that of `G`, not the empty
map out of `PEmpty`.
Catalogue: qt-def-0-truncation-of-a-free-generating-datum. -/
theorem zeroTruncation_src_tgt_eq_elim (G : MonoidalGeneratingDatum.{u}) :
    G.zeroTruncation.trunc₁.src = PEmpty.elim ∧ G.zeroTruncation.trunc₁.tgt = PEmpty.elim :=
  ⟨funext fun x => x.elim, funext fun x => x.elim⟩

end ZeroTruncationMaps

section SendsToIdentities

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A strict functor sending `W` to identity 2-cells sends each `θ : f ⟶ g` in `W` to the identity
of the common image 1-cell `F f = F g`, not merely to some 2-cell between equal 1-cells. Catches a
`SendsToIdentities₂` that only identifies the source and target 1-cells of `θ`.
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
theorem sendsToIdentities₂_map₂_eq_eqToHom {W : ∀ a b : B, MorphismProperty (a ⟶ b)}
    {F : StrictPseudofunctor B C} (hF : F.SendsToIdentities₂ W) {a b : B} {f g : a ⟶ b}
    (θ : f ⟶ g) (hθ : W a b θ) : F.map₂ θ = eqToHom (hF θ hθ).fst :=
  (hF θ hθ).snd

/-- A strict functor sending `W` to identity 1-cells sends each `f : a ⟶ b` in `W` to the identity
of the common image object `F a = F b`, not merely to some 1-cell between equal objects. Catches a
`SendsToIdentities₁` that only identifies the source and target objects of `f`.
Catalogue: qt-def-quotient-of-a-strict-2-category-obtained-by-declaring-a-set. -/
theorem sendsToIdentities₁_map_eq_eqToHom {W : MorphismProperty B}
    {F : StrictPseudofunctor B C} (hF : F.SendsToIdentities₁ W) {a b : B} (f : a ⟶ b)
    (hf : W f) : F.map f = eqToHom (hF f hf).fst :=
  (hF f hf).snd

end SendsToIdentities

section HoWitness

/-- `Ho(B)` is obtained from `B` by identifying 1-cells joined by an invertible 2-cell: two
1-cells have the same class in `Ho(B)` iff there is an invertible 2-cell between them.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
theorem homotopyCategory_homMk_eq_homMk_iff {B : Type u} [Bicategory.{w, v} B] {a b : B}
    {f g : a ⟶ b} : Ho.homMk f = Ho.homMk g ↔ Nonempty (f ≅ g) := by
  constructor
  · intro h
    unfold Ho.homMk at h
    exact Quotient.exact h
  · rintro ⟨i⟩
    exact homotopyCategory_homMk_eq_of_iso i

namespace TwinPrep

/-- A twin flag: an integer charge `n` and a flag `b`. A morphism `(n, b) ⟶ (n', b')` exists
iff `n = n'`, so `(n, false)` and `(n, true)` are isomorphic but distinct.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
@[ext]
structure Twin where
  /-- The integer charge. -/
  n : ℤ
  /-- The flag. -/
  b : Bool

/-- Twin flags are preordered by equality of charges (an equivalence relation: every morphism of
the associated thin category is invertible). -/
instance : Preorder Twin where
  le x y := x.n = y.n
  le_refl _ := rfl
  le_trans _ _ _ h h' := h.trans h'

/-- The tensor product of twin flags: charges add, flags are `or`-ed. -/
def Twin.tensor (x y : Twin) : Twin :=
  ⟨x.n + y.n, x.b || y.b⟩

/-- The tensor product of twin flags is monotone in both arguments. -/
theorem Twin.tensor_le {x x' y y' : Twin} (h : x ≤ x') (h' : y ≤ y') :
    x.tensor y ≤ x'.tensor y' :=
  show x.n + y.n = x'.n + y'.n from congrArg₂ (· + ·) h h'

/-- The monoidal structure on twin flags: tensor product `Twin.tensor`, unit `(0, false)`, and
the structure isomorphisms `eqToIso` (every hom-set is a subsingleton). -/
instance : MonoidalCategory Twin where
  tensorObj := Twin.tensor
  whiskerLeft _ _ _ f := homOfLE (Twin.tensor_le le_rfl (leOfHom f))
  whiskerRight f _ := homOfLE (Twin.tensor_le (leOfHom f) le_rfl)
  tensorHom f g := homOfLE (Twin.tensor_le (leOfHom f) (leOfHom g))
  tensorUnit := ⟨0, false⟩
  associator _ _ _ := eqToIso (by ext <;> simp only [Twin.tensor, add_assoc, Bool.or_assoc])
  leftUnitor _ := eqToIso (by ext <;> simp only [Twin.tensor, zero_add, Bool.false_or])
  rightUnitor _ := eqToIso (by ext <;> simp only [Twin.tensor, add_zero, Bool.or_false])
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The one-object bicategory whose 1-cells are twin flags: every 1-cell `(n, b)` is joined to
`(n, b')` by an invertible 2-cell, and to no 1-cell of another charge.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
abbrev BTwin : Type :=
  MonoidalSingleObj Twin

/-- `BTwin` has at most one 2-cell between two 1-cells. -/
instance (a b : BTwin) (f g : a ⟶ b) : Subsingleton (f ⟶ g) :=
  inferInstanceAs (Subsingleton (@Quiver.Hom Twin _ f g))

/-- A twin flag, seen as a 1-cell of `BTwin`. -/
abbrev twinOne (x : Twin) : MonoidalSingleObj.star Twin ⟶ MonoidalSingleObj.star Twin :=
  x

/-- The invertible 2-cell of `BTwin` between two 1-cells of the same charge. -/
def twinIso {x y : Twin} (h : x.n = y.n) : twinOne x ≅ twinOne y where
  hom := @homOfLE Twin _ x y h
  inv := @homOfLE Twin _ y x h.symm
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- The 2-cell `(n, false) ⟶ (n, true)` of `BTwin` is not an identity: its source and target
are distinct 1-cells. -/
theorem twinOne_false_ne_true (n : ℤ) : twinOne ⟨n, false⟩ ≠ twinOne ⟨n, true⟩ :=
  fun h => Bool.false_ne_true (congrArg Twin.b h)

end TwinPrep

open TwinPrep in
/-- The object of the homotopy category `Ho(BTwin)` of the one-object bicategory `BTwin`, whose
1-cells are twin flags `(n, b) : ℤ × Bool` and whose 2-cells `(n, b) ⟶ (n', b')` exist iff
`n = n'` (all invertible, not all identities): the model of `Ho` on a bicategory with
non-identity invertible 2-cells. `Ho(BTwin)` identifies the distinct 1-cells `(n, false)` and
`(n, true)` (`hoBTwin_prepWitness_homMk_false_eq_true`) and is the group `ℤ` as a one-object
category (`hoBTwin_prepWitnessHomEquivInt`).
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
def hoBTwin_prepWitness : Ho BTwin :=
  ⟨MonoidalSingleObj.star Twin⟩

open TwinPrep in
/-- In `Ho(BTwin)` the distinct 1-cells `(n, false)` and `(n, true)` have the same
class — `Ho` identifies isomorphic 1-cells.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
theorem hoBTwin_prepWitness_homMk_false_eq_true (n : ℤ) :
    Ho.homMk (twinOne ⟨n, false⟩) = Ho.homMk (twinOne ⟨n, true⟩) :=
  homotopyCategory_homMk_eq_of_iso (twinIso rfl)

open TwinPrep in
/-- The endomorphisms of the object of `Ho(BTwin)` are the integers — the class of a
1-cell is its charge, so `Ho(BTwin)` is the group `ℤ` as a one-object category.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
def hoBTwin_prepWitnessHomEquivInt : (hoBTwin_prepWitness ⟶ hoBTwin_prepWitness) ≃ ℤ where
  toFun := Quotient.lift (fun x : Twin => x.n) fun x y ⟨i⟩ => @leOfHom Twin _ x y i.hom
  invFun n := Ho.homMk (twinOne ⟨n, false⟩)
  left_inv q := Quotient.inductionOn q fun x =>
    homotopyCategory_homMk_eq_of_iso (f := twinOne ⟨x.n, false⟩) (g := twinOne x) (twinIso rfl)
  right_inv _ := rfl

open TwinPrep in
/-- `Ho(BTwin)` has fewer morphisms than `BTwin` has 1-cells — the class map on 1-cells
is not injective.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
theorem hoBTwin_prepWitness_homMk_not_injective :
    ¬ Function.Injective (fun x : Twin => Ho.homMk (twinOne x)) :=
  fun h => twinOne_false_ne_true 0 (h (hoBTwin_prepWitness_homMk_false_eq_true 0))

end HoWitness

section FloorKillers

/-- In `BZ` the 1-morphisms `2` and `3` compose to the 1-morphism `5`, read on the underlying
integers: `BZ.ofInt` turns addition of integers into composition. Catches a `BZ.ofInt` that labels
the 1-morphisms off by one (`n ↦ n + 1` gives `7` on the left and `6` on the right).
Catalogue: qt-con-the-one-object-bicategory-bz. -/
theorem bz_as_ofInt_two_comp_three :
    Discrete.as (BZ.ofInt 2 ≫ BZ.ofInt 3) = Discrete.as (BZ.ofInt 5) := by
  decide

/-- The 0-truncation of the datum with one generating object `x` and one generating 1-cell
`x → I` has no generating 1-cell. Catches a `zeroTruncation` that keeps the generating 1-cells of
`G` (the 1-truncation `G'` instead of `G''`): there the generator `x → I` survives.
Catalogue: qt-def-0-truncation-of-a-free-generating-datum. -/
theorem zeroTruncation_unitToUnit_isEmpty_gen₁ :
    IsEmpty (MonoidalGeneratingDatum.zeroTruncation
      { trunc₁ :=
          { gen₀ := Unit
            gen₁ := Unit
            src := fun _ => .of ()
            tgt := fun _ => .unit }
        gen₂ := PEmpty
        src₂ := PEmpty.elim
        tgt₂ := PEmpty.elim
        src_src₂ := fun ζ => ζ.elim
        tgt_src₂ := fun ζ => ζ.elim }).trunc₁.gen₁ :=
  ⟨fun x => PEmpty.elim x⟩

/-- The identity strict functor of `Type` (one object, types as 1-cells) does not send the
endo-2-cells to identities: `not : Bool ⟶ Bool` has equal source and target but is not the
identity 2-cell. Catches a `SendsToIdentities₂` that only identifies the source and target 1-cells
of each 2-cell of `W` (which the identity functor does for endo-2-cells).
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
theorem not_sendsToIdentities₂_id_type :
    ¬ (StrictPseudofunctor.id (MonoidalSingleObj (Type))).SendsToIdentities₂
      (fun _ _ X Y _ => X = Y) := by
  intro h
  obtain ⟨_, e⟩ := h (a := MonoidalSingleObj.star (Type)) (b := MonoidalSingleObj.star (Type))
    (f := (Bool : Type)) (g := (Bool : Type)) (TypeCat.ofHom (fun b : Bool => !b)) rfl
  rw [eqToHom_refl] at e
  have := congrArg (fun φ : (Bool : Type) ⟶ (Bool : Type) => φ true) e
  exact Bool.noConfusion (this : false = true)

/-- The identity strict functor of `BZ` does not send the 1-morphism `1` to an identity: the
identity 1-cell of `BZ` is `0`. Catches a `SendsToIdentities₁` that only identifies the source
and target objects of each 1-morphism of `W` (which every functor out of `BZ` does).
Catalogue: qt-def-quotient-of-a-strict-2-category-obtained-by-declaring-a-set. -/
theorem not_sendsToIdentities₁_id_bz :
    ¬ (StrictPseudofunctor.id BZ).SendsToIdentities₁ (fun _ _ f => f = BZ.ofInt 1) := by
  intro h
  obtain ⟨_, e⟩ := h (BZ.ofInt 1) rfl
  rw [eqToHom_refl] at e
  exact Int.one_ne_zero (congrArg Discrete.as e)

end FloorKillers

end CategoryTheory.Bicategory.QuotientSanity
