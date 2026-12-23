import Canon.CategoryTheory.Enriched.BasedSpace
import Canon.Lemmas.Topology.OneObjectBasedSpace
import Mathlib.CategoryTheory.Adjunction.Unique

universe w v u u₁ u₂ u₃

open CategoryTheory MonoidalCategory Simplicial

namespace CategoryTheory.EnrichedDiagram

/-- The identity functor of a symmetric monoidal category is strong symmetric monoidal: its unit
map `λ` and tensor maps `φ` are isomorphisms, and it is braided. -/
theorem id_isStrong_and_braided {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : Functor.LaxMonoidal.IsStrong (𝟭 C) ∧ Nonempty (𝟭 C).Braided :=
  ⟨⟨inferInstance, fun _ _ => inferInstance⟩, ⟨inferInstance⟩⟩

section TypeTest

variable {C : Type u} [Category.{v} C]

attribute [local instance] enrichedCategoryTypeOfCategory

/-- The enriched functor `C → Type` of a functor `F`, with action `(y, f) ↦ F(f)(y)`. -/
def ofFunctor (F : C ⥤ Type v) : EnrichedDiagram (Type v) C where
  obj a := F.obj a
  act a b := TypeCat.ofHom fun p => F.map p.2 p.1
  act_id a := by
    ext ⟨y, u⟩
    exact ConcreteCategory.congr_hom (F.map_id a) y
  act_comp a b c := by
    ext ⟨y, f, g⟩
    exact ConcreteCategory.congr_hom (F.map_comp f g) y

/-- The morphism of enriched functors of a natural transformation. -/
def ofFunctorMap {F G : C ⥤ Type v} (τ : F ⟶ G) : ofFunctor F ⟶ ofFunctor G where
  app a := τ.app a
  comm a b := by
    ext ⟨y, f⟩
    exact ConcreteCategory.congr_hom (τ.naturality f) y

/-- For `V = Type` (Schwede): enriched functors `C → Type` out of `C` (as a `Type`-category)
are exactly ordinary functors `C → Type`; every action is `(y, f) ↦ F(f)(y)` for one `F`. -/
theorem ofFunctor_bijective :
    Function.Bijective (ofFunctor : (C ⥤ Type v) → EnrichedDiagram (Type v) C) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun Y =>
    { obj := Y.obj
      map {a b} f := TypeCat.ofHom fun y => Y.act a b (y, f)
      map_id a := by
        ext y
        exact ConcreteCategory.congr_hom (Y.act_id a) ((y, PUnit.unit) : Y.obj a × PUnit)
      map_comp {a b c} f g := by
        ext y
        exact ConcreteCategory.congr_hom (Y.act_comp a b c)
          ((y, f, g) : Y.obj a × (a ⟶ b) × (b ⟶ c)) }, fun F => rfl, fun Y => rfl⟩

/-- Morphisms of enriched functors `C → Type` are exactly natural transformations: a family of
maps commuting with the actions is natural, and it determines the transformation. -/
theorem ofFunctorMap_bijective (F G : C ⥤ Type v) :
    Function.Bijective (ofFunctorMap : (F ⟶ G) → (ofFunctor F ⟶ ofFunctor G)) := by
  refine ⟨fun τ σ h => ?_, fun f => ⟨{ app a := Hom.app f a, naturality a b g := ?_ }, ?_⟩⟩
  · ext a y
    exact ConcreteCategory.congr_hom (congrArg (fun k => Hom.app k a) h) y
  · ext y
    exact ConcreteCategory.congr_hom (Hom.comm f a b) ((y, g) : F.obj a × (a ⟶ b))
  · ext a
    rfl

/-- The model of `EnrichedDiagram`: `Type` as a `Type`-category over itself (Schwede's `C₊` at
`C = Type`), with the enriched functor `Y = id : Type → Type` acting by evaluation,
`Y(a) × (a ⟶ b) → Y(b)`, `(y, f) ↦ f y`.
See more: Schwede, Symmetric spectra, Definition 7.40 (the case `J = C₊`).
Catalogue: ht-def-enriched-functor-5. -/
def evalDiagram : EnrichedDiagram (Type) (Type) := ofFunctor (𝟭 (Type))

/-- The natural inclusion `X → Option X`, `x ↦ some x`. -/
def someTrans : 𝟭 (Type) ⟶ ofTypeFunctor Option where
  app _ := TypeCat.ofHom some

/-- The model of `Hom`: the morphism of enriched functors `Type → Type` from evaluation
`evalDiagram` to `X ↦ Option X`, with components `x ↦ some x` (Schwede: morphisms of
enriched functors out of `C₊` are natural transformations).
See more: Schwede, Symmetric spectra, Definition 7.40.
Catalogue: ht-def-enriched-functor-5. -/
def someHom : Hom evalDiagram (ofFunctor (ofTypeFunctor Option)) :=
  ofFunctorMap someTrans

/-- The `Type`-enriched functor of an ordinary functor `F : C → D`. -/
def enrichedOf {D : Type u} [Category.{v} D] (F : C ⥤ D) : EnrichedFunctor (Type v) C D where
  obj := F.obj
  map _ _ := TypeCat.ofHom fun f => F.map f
  map_id X := by ext ⟨⟩; exact F.map_id X
  map_comp X Y Z := by ext ⟨f, g⟩; exact F.map_comp f g

/-- Over `V = Type`, an enriched functor is fully faithful exactly when the ordinary functor is
full and faithful: every hom-map, not only those on endomorphisms, must be a bijection. -/
theorem isFullyFaithful_enrichedOf_iff {D : Type u} [Category.{v} D] (F : C ⥤ D) :
    (enrichedOf F).IsFullyFaithful ↔ F.Full ∧ F.Faithful := by
  constructor
  · intro h
    exact ⟨⟨fun {X Y} => ((isIso_iff_bijective _).1 (h X Y)).2⟩,
      ⟨fun {X Y} => ((isIso_iff_bijective _).1 (h X Y)).1⟩⟩
  · rintro ⟨_, _⟩ X Y
    exact (isIso_iff_bijective _).2 ⟨F.map_injective, F.map_surjective⟩

end TypeTest

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {J : Type u₁} [EnrichedCategory V J]
  {J' : Type u₂} [EnrichedCategory V J']

/-- The identity enriched functor is fully faithful. -/
theorem isFullyFaithful_id : (EnrichedFunctor.id V J).IsFullyFaithful :=
  fun _ _ => inferInstanceAs (IsIso (𝟙 _))

/-- Restriction along the identity enriched functor acts by the original action. -/
theorem restriction_id_act (Y : EnrichedDiagram V J) (i i' : J) :
    ((restriction (EnrichedFunctor.id V J)).obj Y).act i i' = Y.act i i' :=
  (congrArg (· ≫ Y.act i i') (whiskerLeft_id _ _)).trans (Category.id_comp _)

/-- Restriction is contravariantly functorial: `(β ∘ α)^* = α^* β^*`, on the actions. -/
theorem restriction_comp_act {J'' : Type u₃} [EnrichedCategory V J'']
    (α : EnrichedFunctor V J J') (β : EnrichedFunctor V J' J'') (Y : EnrichedDiagram V J'')
    (i i' : J) :
    ((restriction (α.comp V β)).obj Y).act i i' =
      ((restriction α).obj ((restriction β).obj Y)).act i i' :=
  (congrArg (· ≫ Y.act _ _) (whiskerLeft_comp _ _ _)).trans (Category.assoc _ _ _)

/-- The outer faces `d₀, d₁ : B₁ ⇉ B₀` of `B_•(α, J, X)` agree after the augmentation
`B₀ ≅ L_α FU X → L_α X` (`L_α` of the counit `ε_X`, the comonad face `FU X → X`), whose
coequalizer is the left Kan extension. -/
theorem TwoSidedBar.δ_comp_augmentation {α : EnrichedFunctor V J J'} [(forget V J).IsRightAdjoint]
    [(restriction α).IsRightAdjoint] {X : EnrichedDiagram V J} (B : TwoSidedBar α X) :
    B.toSimplicial.δ (n := 0) 0 ≫ (B.iso 0).hom ≫
        (leftInduction α).map ((freeComonad V J).barFace X 0 0) =
      B.toSimplicial.δ (n := 0) 1 ≫ (B.iso 0).hom ≫
        (leftInduction α).map ((freeComonad V J).barFace X 0 0) := by
  rw [B.δ_eq 0 0, B.δ_eq 0 1]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  exact congrArg (fun t => (B.iso (0 + 1)).hom ≫ (leftInduction α).map t)
    ((freeComonad V J).ε.naturality ((freeComonad V J).ε.app X)).symm

/-- Degenerate case: over an empty `V`-category `J` there is at most one enriched functor
`J → V` (its values and actions are functions out of an empty type). -/
theorem subsingleton_of_isEmpty [IsEmpty J] : Subsingleton (EnrichedDiagram V J) := by
  refine ⟨fun Y Z => ?_⟩
  obtain ⟨o₁, a₁, -, -⟩ := Y
  obtain ⟨o₂, a₂, -, -⟩ := Z
  obtain rfl : o₁ = o₂ := funext isEmptyElim
  obtain rfl : a₁ = a₂ := funext isEmptyElim
  rfl

/-- Degenerate case: over an empty `J` every level `B_n` of `B_•(α, J, X)` is `L_α Y` for any
enriched functor `Y : J → V` (there being only one). -/
theorem TwoSidedBar.level_iso_of_isEmpty [IsEmpty J] {α : EnrichedFunctor V J J'}
    [(forget V J).IsRightAdjoint] [(restriction α).IsRightAdjoint] {X : EnrichedDiagram V J}
    (B : TwoSidedBar α X) (n : ℕ) (Y : EnrichedDiagram V J) :
    Nonempty (B.toSimplicial _⦋n⦌ ≅ (leftInduction α).obj Y) :=
  have := subsingleton_of_isEmpty (V := V) (J := J)
  ⟨B.iso n ≪≫ (leftInduction α).mapIso (eqToIso (Subsingleton.elim _ _))⟩

end CategoryTheory.EnrichedDiagram

namespace CategoryTheory.EnrichedDiagram.BarPrep

section Transport

variable {D : Type*} [Category D] (C C' : Comonad D) (e : (C : D ⥤ D) ≅ C') (X : D)

/-- Iterates of isomorphic comonads are isomorphic: `Cⁿ X ≅ C'ⁿ X`. -/
def barIso : (n : ℕ) → C.barObj X n ≅ C'.barObj X n
|0 => Iso.refl _
|n + 1 => e.app (C.barObj X n) ≪≫ (C' : D ⥤ D).mapIso (barIso n)

variable {C C' e}

/-- The isomorphism of iterates intertwines the faces, if `e` is compatible with the counits. -/
theorem barIso_face (hε : ∀ Y, e.hom.app Y ≫ C'.ε.app Y = C.ε.app Y) :
    ∀ (k : ℕ) (i : Fin (k + 1)),
      C.barFace X k i ≫ (barIso C C' e X k).hom = (barIso C C' e X (k + 1)).hom ≫ C'.barFace X k i
|k, ⟨0, hk⟩ => by
    have h0 : C.barFace X k ⟨0, hk⟩ = C.ε.app (C.barObj X k) := by cases k <;> rfl
    have h0' : C'.barFace X k ⟨0, hk⟩ = C'.ε.app (C'.barObj X k) := by cases k <;> rfl
    rw [h0, h0']
    change _ = (e.hom.app _ ≫ (C' : D ⥤ D).map _) ≫ C'.ε.app _
    rw [Category.assoc, C'.ε.naturality, ← Category.assoc, hε]
    rfl
|k + 1, ⟨i + 1, h⟩ => by
    change (C : D ⥤ D).map _ ≫ e.hom.app _ ≫ (C' : D ⥤ D).map _ =
      (e.hom.app _ ≫ (C' : D ⥤ D).map _) ≫ (C' : D ⥤ D).map _
    rw [e.hom.naturality_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      barIso_face hε k ⟨i, by omega⟩]
|0, ⟨_ + 1, h⟩ => absurd h (by omega)

/-- The isomorphism of iterates intertwines the degeneracies, if `e` is compatible with the
comultiplications. -/
theorem barIso_degeneracy (hδ : ∀ Y, C.δ.app Y ≫ (C : D ⥤ D).map (e.hom.app Y) ≫
      e.hom.app ((C' : D ⥤ D).obj Y) = e.hom.app Y ≫ C'.δ.app Y) :
    ∀ (k : ℕ) (j : Fin (k + 1)), C.barDegeneracy X k j ≫ (barIso C C' e X (k + 2)).hom =
      (barIso C C' e X (k + 1)).hom ≫ C'.barDegeneracy X k j
|k, ⟨0, hk⟩ => by
    have h0 : C.barDegeneracy X k ⟨0, hk⟩ = C.δ.app (C.barObj X k) := by cases k <;> rfl
    have h0' : C'.barDegeneracy X k ⟨0, hk⟩ = C'.δ.app (C'.barObj X k) := by cases k <;> rfl
    rw [h0, h0']
    change C.δ.app _ ≫ e.hom.app _ ≫ (C' : D ⥤ D).map (e.hom.app _ ≫ (C' : D ⥤ D).map _) =
      (e.hom.app _ ≫ (C' : D ⥤ D).map _) ≫ C'.δ.app _
    have key := congrArg (· ≫ (C' : D ⥤ D).map ((C' : D ⥤ D).map (barIso C C' e X k).hom))
      (hδ (C.barObj X k))
    simp only [Category.assoc] at key
    rw [Functor.map_comp, ← e.hom.naturality_assoc, key, Category.assoc]
    congr 1
    exact (C'.δ.naturality _).symm
|k + 1, ⟨j + 1, h⟩ => by
    change (C : D ⥤ D).map _ ≫ e.hom.app _ ≫ (C' : D ⥤ D).map _ =
      (e.hom.app _ ≫ (C' : D ⥤ D).map _) ≫ (C' : D ⥤ D).map _
    rw [e.hom.naturality_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      barIso_degeneracy hδ k ⟨j, by omega⟩]
|0, ⟨_ + 1, h⟩ => absurd h (by omega)

end Transport

/-- `Fin.cons g F` at `(i + 1).succAbove 0` is `g`. -/
theorem cons_succAbove_zero {M : Type*} {n : ℕ} (g : M) (F : Fin (n + 1) → M)
    (i : Fin (n + 1)) :
    (Fin.cons g F : Fin (n + 2) → M) (i.succ.succAbove 0) = g := by
  simp

/-- `Fin.cons g F` at `(i + 1).succAbove (j + 1)` is `F (i.succAbove j)`. -/
theorem cons_succAbove_succ {M : Type*} {n : ℕ} (g : M) (F : Fin (n + 1) → M)
    (i : Fin (n + 1)) (j : Fin n) :
    (Fin.cons g F : Fin (n + 2) → M) (i.succ.succAbove j.succ) = F (i.succAbove j) := by
  simp

/-- `Fin.cons g F` at `(i + 1).predAbove (m + 1)` is `F (i.predAbove m)`. -/
theorem cons_predAbove_succ {M : Type*} {n : ℕ} (g : M) (F : Fin n → M) (i : Fin n)
    (m : Fin (n + 1)) :
    (Fin.cons g F : Fin (n + 1) → M) (i.succ.predAbove m.succ) = F (i.predAbove m) := by
  simp

end CategoryTheory.EnrichedDiagram.BarPrep

namespace CategoryTheory.EnrichedDiagram.BarPrep

open Opposite

/-- The one object of `BG`. -/
structure BG (G : Type) : Type where
  /-- The object `∗`. -/
  star ::

variable (G : Type) [Group G]

/-- A group as a one-object `Type`-category: `BG(∗, ∗) = G`, `(g, h) ↦ g h`. -/
instance : EnrichedCategory (Type) (BG G) where
  Hom _ _ := G
  id _ := ↾fun _ => 1
  comp _ _ _ := ↾fun p => p.1 * p.2
  id_comp _ _ := by ext g; exact one_mul g
  comp_id _ _ := by ext g; exact mul_one g
  assoc _ _ _ _ := by ext ⟨g, h, k⟩; exact mul_assoc g h k

variable {G}

/-- The right action `z · g` of a right `G`-set. -/
abbrev smul (X : EnrichedDiagram (Type) (BG G)) (z : X.obj .star) (g : G) : X.obj .star :=
  X.act .star .star (z, g)

/-- The unit of `G` acts trivially on a right `G`-set. -/
theorem smul_one (X : EnrichedDiagram (Type) (BG G)) (z : X.obj .star) : smul X z 1 = z :=
  ConcreteCategory.congr_hom (X.act_id .star) ((z, PUnit.unit) : X.obj .star × PUnit)

/-- Acting twice on a right `G`-set is acting by the product. -/
theorem smul_smul (X : EnrichedDiagram (Type) (BG G)) (z : X.obj .star) (g h : G) :
    smul X (smul X z g) h = smul X z (g * h) :=
  (ConcreteCategory.congr_hom (X.act_comp .star .star .star)
    ((z, g, h) : X.obj .star × G × G)).symm

/-- A morphism of right `G`-sets from an equivariant map. -/
def mkHom {X Y : EnrichedDiagram (Type) (BG G)} (f : X.obj .star → Y.obj .star)
    (hf : ∀ z g, f (smul X z g) = smul Y (f z) g) : X ⟶ Y where
  app _ := ↾f
  comm _ _ := by ext ⟨z, g⟩; exact hf z g

/-- An isomorphism of right `G`-sets from an equivariant bijection. -/
def mkIso {X Y : EnrichedDiagram (Type) (BG G)} (e : X.obj .star ≃ Y.obj .star)
    (he : ∀ z g, e (smul X z g) = smul Y (e z) g) : X ≅ Y where
  hom := mkHom e he
  inv := mkHom e.symm fun z g => by
    rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply]
  hom_inv_id := by ext _ z; exact e.symm_apply_apply z
  inv_hom_id := by ext _ z; exact e.apply_symm_apply z

section Free

variable (G)

/-- The free right `G`-set `P × G` on a family `P` over the object of `BG`. -/
def freeObj (P : Discrete (BG G) ⥤ Type) : EnrichedDiagram (Type) (BG G) where
  obj b := P.obj ⟨b⟩ × G
  act _ _ := ↾fun q => (q.1.1, q.1.2 * q.2)
  act_id _ := by
    ext ⟨⟨p, g⟩, _⟩
    · rfl
    · exact mul_one g
  act_comp _ _ _ := by
    ext ⟨⟨p, g⟩, h, k⟩
    · rfl
    · exact (mul_assoc g h k).symm

/-- The free functor `F : Type^{ob BG} → Type^{BG}`, `P ↦ P × G`. -/
def free : (Discrete (BG G) ⥤ Type) ⥤ EnrichedDiagram (Type) (BG G) where
  obj := freeObj G
  map τ := mkHom (X := freeObj G _) (Y := freeObj G _) (fun q => (τ.app ⟨.star⟩ q.1, q.2))
    fun _ _ => rfl

/-- `F ⊣ U`: a map `P × G → Y` of right `G`-sets is determined by its restriction to `P × 1`. -/
def freeAdj : free G ⊣ forget (Type) (BG G) :=
  Adjunction.mkOfHomEquiv
    { homEquiv P Y :=
        { toFun f := Discrete.natTrans fun a => ↾fun p => Hom.app f a.as (p, 1)
          invFun τ := mkHom (X := freeObj G P) (fun q => smul Y (τ.app ⟨.star⟩ q.1) q.2)
            fun q g => (smul_smul Y _ _ _).symm
          left_inv f := by
            ext a ⟨p, g⟩
            have h := ConcreteCategory.congr_hom (Hom.comm f a a)
              (((p, 1), g) : (P.obj ⟨a⟩ × G) × G)
            exact h.symm.trans (congrArg (Hom.app f a) (Prod.ext rfl (one_mul g)))
          right_inv τ := by
            ext ⟨a⟩ p
            exact smul_one Y _ }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

instance : (forget (Type) (BG G)).IsRightAdjoint := ⟨_, ⟨freeAdj G⟩⟩

end Free

section Bar

variable (X : EnrichedDiagram (Type) (BG G))

/-- The comonad `FU` of the explicit adjunction `freeAdj`. -/
abbrev cm : Comonad (EnrichedDiagram (Type) (BG G)) := (freeAdj G).toComonad

/-- Level `n` of the bar resolution in homogeneous coordinates: `X × Gⁿ⁺¹`, diagonal action. -/
def barLevel (n : ℕ) : EnrichedDiagram (Type) (BG G) where
  obj _ := X.obj .star × (Fin (n + 1) → G)
  act _ _ := ↾fun q => (smul X q.1.1 q.2, fun j => q.1.2 j * q.2)
  act_id _ := by
    ext ⟨⟨z, v⟩, _⟩
    · exact smul_one X z
    · exact mul_one (v _)
  act_comp _ _ _ := by
    ext ⟨⟨z, v⟩, g, h⟩
    · exact (smul_smul X z g h).symm
    · exact (mul_assoc (v _) g h).symm

/-- The bar resolution in homogeneous coordinates: `[n] ↦ X × Gⁿ⁺¹`, `θ` acting on the
coordinates by precomposition. -/
def barSimplicial : SimplicialObject (EnrichedDiagram (Type) (BG G)) where
  obj n := barLevel X n.unop.len
  map θ := mkHom (X := barLevel X _) (Y := barLevel X _)
    (fun q => (q.1, q.2 ∘ θ.unop.toOrderHom)) fun _ _ => rfl
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `(FU)ᵏ X → X × Gᵏ`: `(z, g₁, …, gₖ) ↦ (z g₁ ⋯ gₖ, (gₖ, gₖ₋₁ gₖ, …, g₁ ⋯ gₖ))`. -/
def flat : (k : ℕ) → ((cm (G := G)).barObj X k).obj .star → X.obj .star × (Fin k → G)
|0, z => (z, Fin.elim0)
|k + 1, q => (smul X (flat k q.1).1 q.2, Fin.cons q.2 fun j => (flat k q.1).2 j * q.2)

/-- `X × Gᵏ → (FU)ᵏ X`, inverse to `flat`. -/
def unflat : (k : ℕ) → X.obj .star × (Fin k → G) → ((cm (G := G)).barObj X k).obj .star
|0, p => p.1
|k + 1, p => ((unflat k (smul X p.1 (p.2 0)⁻¹, fun j => p.2 j.succ * (p.2 0)⁻¹)), p.2 0)

/-- `flat` is a left inverse of `unflat`. -/
theorem flat_unflat : ∀ (k : ℕ) (p : X.obj .star × (Fin k → G)), flat X k (unflat X k p) = p
|0, p => Prod.ext rfl (funext fun j => j.elim0)
|k + 1, p => by
    simp only [flat, unflat, flat_unflat k]
    refine Prod.ext ?_ (funext fun j => Fin.cases ?_ (fun j => ?_) j)
    · rw [smul_smul, inv_mul_cancel, smul_one]
    · rfl
    · simp

/-- `unflat` is a left inverse of `flat`. -/
theorem unflat_flat : ∀ (k : ℕ) (b : ((cm (G := G)).barObj X k).obj .star),
    unflat X k (flat X k b) = b
|0, _ => rfl
|k + 1, ⟨b, g⟩ => by
    simp only [flat, unflat, Fin.cons_zero, Fin.cons_succ, smul_smul, mul_inv_cancel, smul_one,
      mul_inv_cancel_right]
    exact congrArg (·, g) (unflat_flat k b)

/-- `(FU)ⁿ⁺¹ X ≅ X × Gⁿ⁺¹`, equivariantly. -/
def flatIso (n : ℕ) : (cm (G := G)).barObj X (n + 1) ≅ barLevel X n :=
  mkIso (Y := barLevel X n) ⟨flat X (n + 1), unflat X (n + 1), unflat_flat X _, flat_unflat X _⟩
    fun ⟨b, g⟩ m => by
      refine Prod.ext (smul_smul X _ g m).symm (funext fun j => Fin.cases rfl (fun j => ?_) j)
      exact (mul_assoc _ g m).symm

/-- In homogeneous coordinates the `i`-th comonad face deletes the `i`-th coordinate. -/
theorem flat_face : ∀ (k : ℕ) (i : Fin (k + 1)) (b : ((cm (G := G)).barObj X (k + 1)).obj .star),
    flat X k (Hom.app ((cm (G := G)).barFace X k i) .star b) =
      ((flat X (k + 1) b).1, (flat X (k + 1) b).2 ∘ i.succAbove)
|0, ⟨0, _⟩, ⟨z, g⟩ => Prod.ext rfl (funext fun j => j.elim0)
|k + 1, ⟨0, _⟩, ⟨⟨b, g'⟩, g⟩ => by
    change flat X (k + 1) (b, g' * g) = _
    simp only [flat]
    refine Prod.ext (smul_smul X _ g' g).symm (funext fun j => Fin.cases ?_ (fun j => ?_) j)
    · rfl
    · simp [mul_assoc]
|k + 1, ⟨i + 1, h⟩, ⟨b, g⟩ => by
    change flat X (k + 1) (Hom.app ((cm (G := G)).barFace X k ⟨i, by omega⟩) .star b, g) = _
    have ih := flat_face k ⟨i, by omega⟩ b
    simp only [flat] at ih ⊢
    rw [ih]
    refine Prod.ext rfl (funext fun j => ?_)
    dsimp only [Function.comp_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (cons_succAbove_zero g _ (⟨i, by omega⟩ : Fin (k + 1))).symm
    · show (Fin.cons g (fun j => (flat X (k + 1) b).2 (Fin.succAbove ⟨i, by omega⟩ j) * g) :
          Fin (k + 1) → G) j.succ =
        (Fin.cons g (fun j => (flat X (k + 1) b).2 j * g) : Fin (k + 2) → G)
          (Fin.succAbove ⟨i + 1, h⟩ j.succ)
      generalize (flat X (k + 1) b).2 = F
      rw [show (⟨i + 1, h⟩ : Fin (k + 1 + 1)) = Fin.succ ⟨i, by omega⟩ from rfl,
        cons_succAbove_succ g _ (⟨i, by omega⟩ : Fin (k + 1)) j]
      rfl
|0, ⟨_ + 1, h⟩, _ => absurd h (by omega)

/-- In homogeneous coordinates the `j`-th comonad degeneracy repeats the `j`-th coordinate. -/
theorem flat_degeneracy : ∀ (k : ℕ) (j : Fin (k + 1))
    (b : ((cm (G := G)).barObj X (k + 1)).obj .star),
    flat X (k + 2) (Hom.app ((cm (G := G)).barDegeneracy X k j) .star b) =
      ((flat X (k + 1) b).1, (flat X (k + 1) b).2 ∘ j.predAbove)
|k, ⟨0, hk⟩, ⟨b, g⟩ => by
    have h0 : (cm (G := G)).barDegeneracy X k ⟨0, hk⟩ =
        (cm (G := G)).δ.app ((cm (G := G)).barObj X k) := by cases k <;> rfl
    rw [h0]
    change flat X (k + 2) ((b, 1), g) = _
    simp only [flat]
    refine Prod.ext (by rw [smul_one]) (funext fun m => Fin.cases ?_ (fun m => ?_) m)
    · rfl
    · refine Fin.cases ?_ (fun l => ?_) m
      · simp
      · simp
|k + 1, ⟨j + 1, h⟩, ⟨b, g⟩ => by
    have ih := flat_degeneracy k ⟨j, by omega⟩ b
    show (smul X (flat X (k + 2)
          (Hom.app ((cm (G := G)).barDegeneracy X k ⟨j, by omega⟩) .star b)).1 g,
        Fin.cons g fun m => (flat X (k + 2)
          (Hom.app ((cm (G := G)).barDegeneracy X k ⟨j, by omega⟩) .star b)).2 m * g) =
      (smul X (flat X (k + 1) b).1 g,
        (Fin.cons g fun m => (flat X (k + 1) b).2 m * g) ∘ Fin.predAbove ⟨j + 1, h⟩)
    rw [ih]
    refine Prod.ext rfl (funext fun m => ?_)
    dsimp only [Function.comp_apply]
    refine Fin.cases ?_ (fun m => ?_) m
    · rfl
    · generalize (flat X (k + 1) b).2 = F
      rw [show (⟨j + 1, h⟩ : Fin (k + 1 + 1)) = Fin.succ ⟨j, by omega⟩ from rfl,
        cons_predAbove_succ g _ (⟨j, by omega⟩ : Fin (k + 1)) m]
      rfl
|0, ⟨_ + 1, h⟩, _ => absurd h (by omega)

/-- `flatIso` intertwines the comonad faces with coordinate deletion. -/
theorem flatIso_face (n : ℕ) (k : Fin (n + 2)) :
    (cm (G := G)).barFace X (n + 1) k ≫ (flatIso X n).hom =
      (flatIso X (n + 1)).hom ≫ (barSimplicial X).δ k :=
  hom_ext fun _ => by ext b; exact flat_face X (n + 1) k b

/-- `flatIso` intertwines the comonad degeneracies with coordinate repetition. -/
theorem flatIso_degeneracy (n : ℕ) (k : Fin (n + 1)) :
    (cm (G := G)).barDegeneracy X n k ≫ (flatIso X (n + 1)).hom =
      (flatIso X n).hom ≫ (barSimplicial X).σ k :=
  hom_ext fun _ => by ext b; exact flat_degeneracy X n k b

end Bar

section Model

variable (G)

/-- Restriction along the identity of `BG` is isomorphic to the identity functor. -/
def restrictionIdIso :
    𝟭 (EnrichedDiagram (Type) (BG G)) ≅ restriction (EnrichedFunctor.id (Type) (BG G)) :=
  NatIso.ofComponents
    (fun Y => mkIso (Y := (restriction (EnrichedFunctor.id (Type) (BG G))).obj Y) (Equiv.refl _)
      fun _ _ => rfl)
    fun _ => rfl

instance : (restriction (EnrichedFunctor.id (Type) (BG G))).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso (restrictionIdIso G)

/-- The chosen comonad `FU` of the module is isomorphic to the explicit one, `cm`. -/
noncomputable def comonadIso :
    (freeComonad (Type) (BG G)).toFunctor ≅ (cm (G := G)).toFunctor :=
  Functor.isoWhiskerLeft (forget (Type) (BG G))
    (Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _) (freeAdj G))

/-- `comonadIso` is compatible with the counits. -/
theorem comonadIso_ε (Y : EnrichedDiagram (Type) (BG G)) :
    (comonadIso G).hom.app Y ≫ (cm (G := G)).ε.app Y = (freeComonad (Type) (BG G)).ε.app Y :=
  Adjunction.leftAdjointUniq_hom_app_counit (Adjunction.ofIsRightAdjoint (forget (Type) (BG G)))
    (freeAdj G) Y

/-- `comonadIso` is compatible with the comultiplications. -/
theorem comonadIso_δ (Y : EnrichedDiagram (Type) (BG G)) :
    (freeComonad (Type) (BG G)).δ.app Y ≫
        (freeComonad (Type) (BG G)).toFunctor.map ((comonadIso G).hom.app Y) ≫
        (comonadIso G).hom.app ((cm (G := G)).toFunctor.obj Y) =
      (comonadIso G).hom.app Y ≫ (cm (G := G)).δ.app Y := by
  let adj₁ := Adjunction.ofIsRightAdjoint (forget (Type) (BG G))
  let u := (Adjunction.leftAdjointUniq adj₁ (freeAdj G)).hom
  have h := u.naturality ((freeAdj G).unit.app ((forget (Type) (BG G)).obj Y))
  have h₂ := congrArg (fun f => (Functor.leftAdjoint (forget (Type) (BG G))).map f ≫ u.app _)
    (Adjunction.unit_leftAdjointUniq_hom_app adj₁ (freeAdj G) ((forget (Type) (BG G)).obj Y))
  simp only [Functor.map_comp, Category.assoc] at h₂
  exact h₂.trans h

variable {G} (X : EnrichedDiagram (Type) (BG G))

/-- `X × Gⁿ⁺¹ ≅ (FU)ⁿ⁺¹ X` for the chosen comonad `FU`. -/
noncomputable def levelIso (n : ℕ) :
    (barSimplicial X).obj (op (SimplexCategory.mk n)) ≅
      (freeComonad (Type) (BG G)).barObj X (n + 1) :=
  (flatIso X n).symm ≪≫ (barIso _ _ (comonadIso G) X (n + 1)).symm

/-- The faces of `[n] ↦ X × Gⁿ⁺¹` are the comonad faces under `levelIso`. -/
theorem levelIso_δ (n : ℕ) (k : Fin (n + 2)) :
    (barSimplicial X).δ k = (levelIso X (n + 1)).hom ≫
      (freeComonad (Type) (BG G)).barFace X (n + 1) k ≫ (levelIso X n).inv := by
  change _ = (flatIso X (n + 1)).inv ≫ (barIso _ _ (comonadIso G) X (n + 2)).inv ≫
    (freeComonad (Type) (BG G)).barFace X (n + 1) k ≫ (barIso _ _ (comonadIso G) X (n + 1)).hom ≫
      (flatIso X n).hom
  rw [reassoc_of% (barIso_face X (comonadIso_ε G) (n + 1) k), Iso.inv_hom_id_assoc,
    flatIso_face]
  exact (Iso.inv_hom_id_assoc _ _).symm

/-- The degeneracies of `[n] ↦ X × Gⁿ⁺¹` are the comonad degeneracies under `levelIso`. -/
theorem levelIso_σ (n : ℕ) (k : Fin (n + 1)) :
    (barSimplicial X).σ k = (levelIso X n).hom ≫
      (freeComonad (Type) (BG G)).barDegeneracy X n k ≫ (levelIso X (n + 1)).inv := by
  change _ = (flatIso X n).inv ≫ (barIso _ _ (comonadIso G) X (n + 1)).inv ≫
    (freeComonad (Type) (BG G)).barDegeneracy X n k ≫
      (barIso _ _ (comonadIso G) X (n + 2)).hom ≫ (flatIso X (n + 1)).hom
  rw [reassoc_of% (barIso_degeneracy X (comonadIso_δ G) n k), Iso.inv_hom_id_assoc,
    flatIso_degeneracy]
  exact (Iso.inv_hom_id_assoc _ _).symm

/-- `B_•(id, BG, X)`: the bar resolution of a right `G`-set `X`, `L_id` of `[n] ↦ X × Gⁿ⁺¹`. -/
noncomputable def twoSidedBar : TwoSidedBar (EnrichedFunctor.id (Type) (BG G)) X where
  toSimplicial := barSimplicial X ⋙ leftInduction (EnrichedFunctor.id (Type) (BG G))
  iso n := (leftInduction (EnrichedFunctor.id (Type) (BG G))).mapIso (levelIso X n)
  δ_eq n k := by
    change (leftInduction _).map ((barSimplicial X).δ k) = (leftInduction _).map _ ≫
      (leftInduction _).map _ ≫ (leftInduction _).map _
    rw [← Functor.map_comp, ← Functor.map_comp, ← levelIso_δ]
  σ_eq n k := by
    change (leftInduction _).map ((barSimplicial X).σ k) = (leftInduction _).map _ ≫
      (leftInduction _).map _ ≫ (leftInduction _).map _
    rw [← Functor.map_comp, ← Functor.map_comp, ← levelIso_σ]

variable (G)

/-- The right regular `G`-set: `G` acting on itself by right multiplication. -/
def regular : EnrichedDiagram (Type) (BG G) where
  obj _ := G
  act _ _ := ↾fun q => q.1 * q.2
  act_id _ := by ext ⟨g, _⟩; exact mul_one g
  act_comp _ _ _ := by ext ⟨g, h, k⟩; exact (mul_assoc g h k).symm

/-- An example of `TwoSidedBar`: the bar resolution `B_•(id, Bℤ, ℤ)` of the right regular
`ℤ`-set (`ℤ` multiplicatively, acting on itself by right multiplication); `B_n = ℤ × ℤⁿ⁺¹` in
homogeneous coordinates, faces deleting and degeneracies repeating a coordinate.
See more: Schwede, Symmetric spectra, p. 434 (the two-sided bar construction `B_•(α, J, X)`).
Catalogue: ht-con-two-sided-bar-construction-7. -/
noncomputable def barInt_prepWitness :
    TwoSidedBar (EnrichedFunctor.id (Type) (BG (Multiplicative ℤ))) (regular (Multiplicative ℤ)) :=
  twoSidedBar _

end Model

end CategoryTheory.EnrichedDiagram.BarPrep

namespace CategoryTheory.EnrichedDiagram

/-- Mathlib's `Functor.LaxMonoidal` is the source's lax monoidal functor (MMSS Definition 20.1,
Riehl Definition 3.4.1, Kitaev Remark E.26): a unit map `λ : u_B → T(u_A)` and maps
`φ : T(A) □ T(A') → T(A □ A')` are the `ε` and `μ` of a `LaxMonoidal` structure on `T` exactly
when `φ` is natural in `A` and in `A'` and the associativity and the two unit coherence diagrams
commute, in the source's directions.
Catalogue: ht-def-lax-monoidal-functor-3. -/
theorem laxMonoidal_agreement {A : Type u₁} {B : Type u₂} [Category.{v} A] [Category.{w} B]
    [MonoidalCategory A] [MonoidalCategory B] (T : A ⥤ B) (l : 𝟙_ B ⟶ T.obj (𝟙_ A))
    (φ : ∀ X Y : A, T.obj X ⊗ T.obj Y ⟶ T.obj (X ⊗ Y)) :
    (∃ _ : T.LaxMonoidal, Functor.LaxMonoidal.ε T = l ∧
        ∀ X Y, Functor.LaxMonoidal.μ T X Y = φ X Y) ↔
      (∀ {X Y : A} (f : X ⟶ Y) (X' : A),
          T.map f ▷ T.obj X' ≫ φ Y X' = φ X X' ≫ T.map (f ▷ X')) ∧
      (∀ {X Y : A} (X' : A) (f : X ⟶ Y),
          T.obj X' ◁ T.map f ≫ φ X' Y = φ X' X ≫ T.map (X' ◁ f)) ∧
      (∀ X Y Z : A, φ X Y ▷ T.obj Z ≫ φ (X ⊗ Y) Z ≫ T.map (α_ X Y Z).hom =
          (α_ (T.obj X) (T.obj Y) (T.obj Z)).hom ≫ T.obj X ◁ φ Y Z ≫ φ X (Y ⊗ Z)) ∧
      (∀ X : A, l ▷ T.obj X ≫ φ (𝟙_ A) X ≫ T.map (λ_ X).hom = (λ_ (T.obj X)).hom) ∧
      (∀ X : A, T.obj X ◁ l ≫ φ X (𝟙_ A) ≫ T.map (ρ_ X).hom = (ρ_ (T.obj X)).hom) := by
  constructor
  · rintro ⟨_, rfl, hφ⟩
    obtain rfl : φ = Functor.LaxMonoidal.μ T := funext fun X => funext fun Y => (hφ X Y).symm
    exact ⟨Functor.LaxMonoidal.μ_natural_left T, Functor.LaxMonoidal.μ_natural_right T,
      Functor.LaxMonoidal.associativity T, fun X => (Functor.LaxMonoidal.left_unitality T X).symm,
      fun X => (Functor.LaxMonoidal.right_unitality T X).symm⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨Functor.LaxMonoidal.mk (F := T) l φ h₁ h₂ h₃ (fun X => (h₄ X).symm)
      (fun X => (h₅ X).symm), rfl, fun _ _ => rfl⟩

/-! ### Representables and the Yoneda lemma -/

section Yoneda

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {J : Type u₁} [EnrichedCategory V J]

/-- The representable enriched functor `J(c, -)`, acted on by composition. -/
@[reducible] def representable (c : J) : EnrichedDiagram V J where
  obj a := c ⟶[V] a
  act a b := eComp V c a b
  act_id a := by
    rw [← cancel_epi (ρ_ (c ⟶[V] a)).inv, Iso.inv_hom_id]
    exact e_comp_id V c a
  act_comp a b b' := (e_assoc V c a b b').symm

/-- The value of a morphism out of `J(c, -)` at the identity of `c`. -/
def yonedaMap {c : J} {Y : EnrichedDiagram V J} (f : representable c ⟶ Y) : 𝟙_ V ⟶ Y.obj c :=
  eId V c ≫ Hom.app f c

/-- **The enriched Yoneda lemma.** A morphism out of the representable `J(c, -)` is the same as a
point of the value at `c`, the one to which it sends the identity of `c`. -/
theorem yonedaMap_bijective (c : J) (Y : EnrichedDiagram V J) :
    Function.Bijective (yonedaMap : (representable c ⟶ Y) → (𝟙_ V ⟶ Y.obj c)) := by
  refine ⟨fun f g h => ?_, fun y => ?_⟩
  · have key : ∀ (f : representable c ⟶ Y) (a : J),
        (λ_ _).inv ≫ yonedaMap f ▷ (c ⟶[V] a) ≫ Y.act c a = Hom.app f a := fun f a => by
      have hc := Hom.comm f c a
      simp only [representable] at hc
      rw [yonedaMap, comp_whiskerRight, Category.assoc]
      erw [← hc]
      rw [← Category.assoc (eId V c ▷ _), ← Category.assoc]
      erw [e_id_comp, Category.id_comp]
    ext a
    rw [← key f a, ← key g a, h]
  · refine ⟨{ app := fun a => (λ_ _).inv ≫ y ▷ (c ⟶[V] a) ≫ Y.act c a, comm := fun a b => ?_ },
      ?_⟩
    · simp only [representable, comp_whiskerRight, Category.assoc]
      have h := Y.act_comp c a b
      rw [Iso.eq_inv_comp] at h
      rw [← h, associator_naturality_left_assoc, ← whisker_exchange_assoc]
      simp [MonoidalCategory.id_whiskerLeft]
    · have h := Y.act_id c
      simp only [yonedaMap]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, h, unitors_inv_equal]
      simp

/-- Every simplicial category has the enriched functor `C(c, -)` to simplicial sets. -/
theorem exists_simplicial_representable (C : Type u₁) [Category.{v} C] [SimplicialCategory C]
    (c : C) : ∃ Y : EnrichedDiagram SSet.{v} C, ∀ a, Y.obj a = (c ⟶[SSet] a) :=
  ⟨representable c, fun _ => rfl⟩

end Yoneda

section Laws

attribute [local instance] enrichedCategoryTypeOfCategory

/-- A category whose only morphisms are identities acts trivially. -/
theorem act_discrete_apply (Y : EnrichedDiagram Type (Discrete PUnit.{1})) (a : Discrete PUnit)
    (g : a ⟶ a) (z : Y.obj a) : Y.act a a (z, g) = z := by
  rw [Subsingleton.elim g (𝟙 a)]
  exact ConcreteCategory.congr_hom (Y.act_id a) ((z, PUnit.unit) : Y.obj a × PUnit)

/-- An enriched functor on the one-object category of the natural numbers is a set with an
endomap: the number `n` acts by the `n`th iterate of the action of `1`. -/
theorem act_natMonoid_apply
    (Y : EnrichedDiagram Type (SingleObj (Multiplicative ℕ)))
    (z : Y.obj (SingleObj.star _)) (n : ℕ) :
    Y.act (SingleObj.star _) (SingleObj.star _) (z, Multiplicative.ofAdd n) =
      (fun w => Y.act (SingleObj.star _) (SingleObj.star _) (w, Multiplicative.ofAdd 1))^[n] z := by
  induction n with
  | zero => exact ConcreteCategory.congr_hom (Y.act_id _) ((z, PUnit.unit) : _ × PUnit)
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (Y.act_comp _ _ _)
      ((z, Multiplicative.ofAdd n, Multiplicative.ofAdd 1) :
        Y.obj (SingleObj.star _) × Multiplicative ℕ × Multiplicative ℕ))
    show Y.act _ _ (z, Multiplicative.ofAdd (n + 1)) =
      Y.act _ _ (z, Multiplicative.ofAdd 1 * Multiplicative.ofAdd n)
    rw [← ofAdd_add, add_comm]

/-- A morphism of enriched functors is determined at an object whose values generate the
source. -/
theorem hom_eq_of_generates {C : Type} [SmallCategory C] (Y Z : EnrichedDiagram Type C)
    (f g : Y ⟶ Z) (a : C) (hY : ∀ (b : C) (w : Y.obj b), ∃ p, Y.act a b p = w)
    (h : Hom.app f a = Hom.app g a) : f = g := by
  ext b w
  obtain ⟨⟨z, t⟩, rfl⟩ := hY b w
  have hf := ConcreteCategory.congr_hom (Hom.comm f a b) ((z, t) : Y.obj a × (a ⟶ b))
  have hg := ConcreteCategory.congr_hom (Hom.comm g a b) ((z, t) : Y.obj a × (a ⟶ b))
  refine hf.trans (Eq.trans ?_ hg.symm)
  show Z.act a b (Hom.app f a z, t) = Z.act a b (Hom.app g a z, t)
  rw [h]

end Laws

end CategoryTheory.EnrichedDiagram

/-! ### Based spaces under the smash product -/

namespace CategoryTheory.EnrichedDiagram

section SmashProduct

attribute [local instance] KTopStar.instMonoidalT KTopStar.instSymmetricT

open HomotopicalAlgebra KTopStar KTop

/-- In based spaces under the smash product, an enriched functor on the one-object category with
hom-space `S⁰` is one based space, and `y ∧ 1` is sent to `y`. -/
theorem act_oneObject (Y : EnrichedDiagram TObj.{u} OneObject) (a : OneObject)
    (y : (Y.obj a).obj.right) : ap (Y.act a a).hom.right (smk y s0one) = y := by
  have h : Y.act a a = (ρ_ (Y.obj a)).hom := by
    refine Eq.trans ?_ (Y.act_id a)
    change _ = Y.obj a ◁ 𝟙 _ ≫ _
    rw [whiskerLeft_id]
    exact (Category.id_comp _).symm
  rw [h]
  rfl

/-- The enriched functors on that category are exactly the based spaces. -/
theorem ofSpace_bijective :
    Function.Bijective (ofSpace : TObj.{u} → EnrichedDiagram TObj.{u} OneObject) := by
  refine ⟨fun A B h => congrArg (fun Y => Y.obj OneObject.star) h,
    fun Y => ⟨Y.obj OneObject.star, ?_⟩⟩
  obtain ⟨obj, act, hid, hcomp⟩ := Y
  have ha : act OneObject.star OneObject.star = (ρ_ (obj OneObject.star)).hom := by
    refine Eq.trans ?_ (hid _)
    change _ = obj OneObject.star ◁ 𝟙 _ ≫ _
    rw [whiskerLeft_id]
    exact (Category.id_comp _).symm
  simp only [ofSpace, EnrichedDiagram.mk.injEq]
  refine ⟨trivial, ?_⟩
  refine Function.hfunext rfl fun a a' e => ?_
  obtain rfl := eq_of_heq e
  cases a
  refine Function.hfunext rfl fun b b' e => ?_
  obtain rfl := eq_of_heq e
  cases b
  exact heq_of_eq ha.symm

/-- The morphisms between two of them are exactly the based maps. -/
theorem ofMap_bijective (A B : TObj.{u}) :
    Function.Bijective (ofMap : (A ⟶ B) → (ofSpace A ⟶ ofSpace B)) :=
  ⟨fun _ _ h => congrArg (fun f => Hom.app f OneObject.star) h,
    fun f => ⟨Hom.app f OneObject.star, hom_ext fun ⟨⟩ => rfl⟩⟩

/-- Two objects, with `S⁰` as each of the four hom-spaces. -/
inductive TwoObjects : Type where
  | fst
  | snd

noncomputable instance : EnrichedCategory TObj.{u} TwoObjects where
  Hom _ _ := 𝟙_ _
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := by
    change (λ_ (𝟙_ TObj.{u})).inv ≫ 𝟙 (𝟙_ TObj.{u}) ▷ 𝟙_ TObj.{u} ≫ (λ_ (𝟙_ TObj.{u})).hom = 𝟙 _
    monoidal
  comp_id _ _ := by
    change (ρ_ (𝟙_ TObj.{u})).inv ≫ 𝟙_ TObj.{u} ◁ 𝟙 (𝟙_ TObj.{u}) ≫ (λ_ (𝟙_ TObj.{u})).hom = 𝟙 _
    monoidal
  assoc _ _ _ _ := by monoidal

/-- The constant enriched functor on two isomorphic objects. -/
noncomputable def constantTwo (A : TObj.{u}) : EnrichedDiagram TObj.{u} TwoObjects where
  obj _ := A
  act _ _ := (ρ_ A).hom
  act_id _ := by
    change A ◁ 𝟙 _ ≫ _ = _
    simp
  act_comp _ _ _ := by
    change A ◁ (λ_ (𝟙_ TObj.{u})).hom ≫ _ = _
    monoidal

/-- Based maps of the values that fail the square: the identity at one of two isomorphic objects
and the constant map at the other are the components of no morphism. -/
theorem constantTwo_no_hom (f : constantTwo.{u} twoPoint ⟶ constantTwo.{u} twoPoint)
    (hl : Hom.app f TwoObjects.fst = 𝟙 twoPoint.{u})
    (hr : Hom.app f TwoObjects.snd = toPoint.{u} ≫ basepointInclusion.{u}) : False := by
  have h : (ρ_ twoPoint.{u}).hom ≫ Hom.app f TwoObjects.snd =
      Hom.app f TwoObjects.fst ▷ 𝟙_ TObj.{u} ≫ (ρ_ twoPoint.{u}).hom :=
    Hom.comm f TwoObjects.fst TwoObjects.snd
  rw [hl, hr] at h
  erw [id_whiskerRight, Category.id_comp] at h
  have h' : toPoint.{u} ≫ basepointInclusion.{u} = 𝟙 twoPoint.{u} :=
    (cancel_epi (ρ_ twoPoint.{u}).hom).1 (by rw [Category.comp_id]; exact h)
  have := congrArg (fun g : twoPoint.{u} ⟶ twoPoint.{u} =>
    KTop.fromK (toContinuousMap g (KTop.toK (Sum.inl PUnit.unit)))) h'
  exact Sum.inr_ne_inl this

/-- Values that no action allows: `S⁰` and the point cannot be the values of an enriched functor
at two isomorphic objects, as the identity would then act through the point. -/
theorem twoPoint_point_no_enrichedDiagram (Y : EnrichedDiagram TObj.{u} TwoObjects)
    (hl : Y.obj TwoObjects.fst = twoPoint.{u}) (hr : Y.obj TwoObjects.snd = point.{u}) :
    False := by
  obtain ⟨obj, act, hid, hcomp⟩ := Y
  have hmono : ∀ a b : TwoObjects, Function.Injective (fun y : (obj a).obj.right =>
      ap (act a b).hom.right (smk y s0one)) := by
    intro a b y y' e
    have hy : ∀ z : (obj a).obj.right,
        ap (act b a).hom.right (smk (ap (act a b).hom.right (smk z s0one)) s0one) = z := by
      intro z
      have h := congrArg (fun g : obj a ⊗ (𝟙_ TObj.{u} ⊗ 𝟙_ TObj.{u}) ⟶ obj a =>
        ap g.hom.right (smk z (smk s0one s0one))) (hcomp a b a)
      have h1 : act a a = (ρ_ (obj a)).hom := by
        refine Eq.trans ?_ (hid a)
        change _ = obj a ◁ 𝟙 _ ≫ _
        rw [whiskerLeft_id]
        exact (Category.id_comp _).symm
      rw [h1] at h
      exact h.symm
    exact (hy y).symm.trans ((congrArg (fun q => ap (act b a).hom.right (smk q s0one)) e).trans
      (hy y'))
  have : Subsingleton (obj TwoObjects.snd).obj.right := by
    change obj TwoObjects.snd = _ at hr
    rw [hr]; infer_instance
  change obj TwoObjects.fst = _ at hl
  have h := fun y y' => hmono TwoObjects.fst TwoObjects.snd (a₁ := y) (a₂ := y')
    (Subsingleton.elim _ _)
  rw [hl] at h
  exact Sum.inl_ne_inr (congrArg KTop.fromK
    (h (KTop.toK (Sum.inl PUnit.unit)) (base twoPoint.obj)))

end SmashProduct

end CategoryTheory.EnrichedDiagram
