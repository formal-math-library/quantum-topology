/-
Module functors out of the 1-morphisms into a retract of a fixed object.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Functor

/-!
# Module functors on the 1-morphisms into a retract

Let `b` be a retract of `a` in the weak sense that the identity 1-morphism of `b` is a retract of
some `r ≫ l` with `l : a ⟶ b` and `r : b ⟶ a`. Then module functors from `HomCat a b` to
`HomCat a c` are the compositions with 1-morphisms `b ⟶ c`, as in the 2-categorical Yoneda lemma.

* `CategoryTheory.Bicategory.homModulePseudofunctor_mapFunctor_isEquivalence`: the statement.
-/

universe w w' v u

namespace CategoryTheory.Bicategory

open MonoidalCategory.MonoidalRightAction Functor.LaxRightLinear Functor.OplaxRightLinear
  Functor.RightLinear

variable {B : Type u} [Bicategory.{w', v} B]

/-- Two 2-morphisms out of a 1-morphism from a retract agree when they agree after composing
with the 1-morphism that retracts onto it. -/
theorem eq_of_whiskerLeft_eq_of_section {a b c : B} {l : a ⟶ b} {r : b ⟶ a} (η : 𝟙 b ⟶ r ≫ l)
    (ε : r ≫ l ⟶ 𝟙 b) (hηε : η ≫ ε = 𝟙 (𝟙 b)) {f f' : b ⟶ c} {θ θ' : f ⟶ f'}
    (h : l ◁ θ = l ◁ θ') : θ = θ' := by
  have key (t : f ⟶ f') : t = (λ_ f).inv ≫ η ▷ f ≫ (α_ r l f).hom ≫ r ◁ (l ◁ t) ≫
      (α_ r l f').inv ≫ ε ▷ f' ≫ (λ_ f').hom := by
    calc t = (λ_ f).inv ≫ (𝟙 b) ◁ t ≫ (η ≫ ε) ▷ f' ≫ (λ_ f').hom := by simp [hηε]
      _ = (λ_ f).inv ≫ η ▷ f ≫ (r ≫ l) ◁ t ≫ ε ▷ f' ≫ (λ_ f').hom := by
        rw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
      _ = _ := by simp only [comp_whiskerLeft, Category.assoc]
  rw [key θ, key θ', h]

namespace HomCat

variable {a b : B} (l : a ⟶ b) (r : b ⟶ a) (η : 𝟙 b ⟶ r ≫ l) (ε : r ≫ l ⟶ 𝟙 b)

/-- The coefficient of a 1-morphism against the retraction. -/
abbrev coord (X : HomCat a b) : EndCat a := EndCat.of (X.hom ≫ r)

/-- A 1-morphism from its coefficient. -/
def inclusion (X : HomCat a b) :
    X ⟶ MonoidalCategory.MonoidalRightActionStruct.actionObj (HomCat.of l) (coord r X) :=
  (ρ_ X.hom).inv ≫ X.hom ◁ η ≫ (α_ X.hom r l).inv

/-- A 1-morphism as a retract of the one its coefficient gives. -/
def projection (X : HomCat a b) :
    MonoidalCategory.MonoidalRightActionStruct.actionObj (HomCat.of l) (coord r X) ⟶ X :=
  (α_ X.hom r l).hom ≫ X.hom ◁ ε ≫ (ρ_ X.hom).hom

variable {l r η ε}

theorem inclusion_projection (hηε : η ≫ ε = 𝟙 (𝟙 b)) (X : HomCat a b) :
    inclusion l r η X ≫ projection l r ε X = 𝟙 X := by
  change ((ρ_ X.hom).inv ≫ X.hom ◁ η ≫ (α_ X.hom r l).inv) ≫
    (α_ X.hom r l).hom ≫ X.hom ◁ ε ≫ (ρ_ X.hom).hom = 𝟙 X.hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, hηε]
  simp

theorem inclusion_naturality_aux {g g' : a ⟶ b} (θ : g ⟶ g') :
    θ ≫ (ρ_ g').inv ≫ g' ◁ η ≫ (α_ g' r l).inv =
      ((ρ_ g).inv ≫ g ◁ η ≫ (α_ g r l).inv) ≫ (θ ▷ r) ▷ l := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp

theorem projection_naturality_aux {g g' : a ⟶ b} (θ : g ⟶ g') :
    (θ ▷ r) ▷ l ≫ (α_ g' r l).hom ≫ g' ◁ ε ≫ (ρ_ g').hom =
      ((α_ g r l).hom ≫ g ◁ ε ≫ (ρ_ g).hom) ≫ θ := by
  simp only [Category.assoc, ← rightUnitor_naturality]
  rw [whisker_exchange_assoc]
  simp

theorem inclusion_action_aux (η : 𝟙 b ⟶ r ≫ l) (g : a ⟶ b) (x : a ⟶ a) :
    (ρ_ (x ≫ g)).inv ≫ (x ≫ g) ◁ η ≫ (α_ (x ≫ g) r l).inv =
      x ◁ ((ρ_ g).inv ≫ g ◁ η ≫ (α_ g r l).inv) ≫ (α_ x (g ≫ r) l).inv ≫
        (α_ x g r).inv ▷ l := by
  bicategory

theorem projection_action_aux (ε : r ≫ l ⟶ 𝟙 b) (g : a ⟶ b) (x : a ⟶ a) :
    (α_ (x ≫ g) r l).hom ≫ (x ≫ g) ◁ ε ≫ (ρ_ (x ≫ g)).hom =
      (α_ x g r).hom ▷ l ≫ (α_ x (g ≫ r) l).hom ≫
        x ◁ ((α_ g r l).hom ≫ g ◁ ε ≫ (ρ_ g).hom) := by
  bicategory

end HomCat

section

variable [∀ a b : B, Preadditive (a ⟶ b)] (k : Type w) [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {a : B}
  [MonoidalPreadditive (EndCat a)] [MonoidalLinear k (EndCat a)]
  (h : ∀ b : B, Linear.IsFiniteSemisimple k (a ⟶ b)) {b : B} {l : a ⟶ b} {r : b ⟶ a}
  (η : 𝟙 b ⟶ r ≫ l) (ε : r ≫ l ⟶ 𝟙 b) (hηε : η ≫ ε = 𝟙 (𝟙 b)) {c : B}
include hηε

omit [MonoidalPreadditive (EndCat a)] [∀ a b : B, Preadditive (a ⟶ b)] in
/-- A natural family of 2-morphisms compatible with composing first comes from a 2-morphism. -/
theorem exists_whiskerLeft_eq_app {f f' : b ⟶ c} (app : ∀ g : a ⟶ b, g ≫ f ⟶ g ≫ f')
    (hnat : ∀ {g g' : a ⟶ b} (θ : g ⟶ g'), θ ▷ f ≫ app g' = app g ≫ θ ▷ f')
    (hmod : ∀ (g : a ⟶ b) (x : a ⟶ a),
      x ◁ app g ≫ (α_ x g f').inv = (α_ x g f).inv ≫ app (x ≫ g)) :
    ∃ θ : f ⟶ f', ∀ g, g ◁ θ = app g := by
  refine ⟨(λ_ f).inv ≫ η ▷ f ≫ (α_ r l f).hom ≫ r ◁ app l ≫
    (α_ r l f').inv ≫ ε ▷ f' ≫ (λ_ f').hom, fun g => ?_⟩
  have h₁ : (α_ (g ≫ r) l f).hom ≫ (g ≫ r) ◁ app l ≫ (α_ (g ≫ r) l f').inv =
      app ((g ≫ r) ≫ l) := by
    rw [hmod l (g ≫ r), Iso.hom_inv_id_assoc]
  have h₂ : ((ρ_ g).inv ≫ g ◁ η ≫ (α_ g r l).inv) ≫ (α_ g r l).hom ≫ g ◁ ε ≫ (ρ_ g).hom =
      𝟙 g := HomCat.inclusion_projection hηε (HomCat.of g)
  calc _ = ((ρ_ g).inv ≫ g ◁ η ≫ (α_ g r l).inv) ▷ f ≫
        ((α_ (g ≫ r) l f).hom ≫ (g ≫ r) ◁ app l ≫ (α_ (g ≫ r) l f').inv) ≫
          ((α_ g r l).hom ≫ g ◁ ε ≫ (ρ_ g).hom) ▷ f' := by bicategory
    _ = app g := by
      rw [h₁, ← Category.assoc, hnat, Category.assoc, ← comp_whiskerRight, h₂, id_whiskerRight,
        Category.comp_id]

/-- Composition with 1-morphisms is full on 2-morphisms. -/
theorem homModulePseudofunctor_mapFunctor_full :
    ((homModulePseudofunctor k h).mapFunctor b c).Full where
  map_surjective {f f'} α := by
    obtain ⟨θ, hθ⟩ := exists_whiskerLeft_eq_app η ε hηε (fun g => α.1.app (HomCat.of g))
      (fun {g g'} t => α.1.naturality (X := HomCat.of g) (Y := HomCat.of g') t)
      (fun g x => α.2 (HomCat.of g) (EndCat.of x))
    exact ⟨θ, Subtype.ext <| NatTrans.ext <| funext fun g => hθ g.hom⟩

/-- Composition with 1-morphisms is faithful on 2-morphisms. -/
theorem homModulePseudofunctor_mapFunctor_faithful :
    ((homModulePseudofunctor k h).mapFunctor b c).Faithful where
  map_injective he :=
    eq_of_whiskerLeft_eq_of_section η ε hηε
      (congrArg (fun t => (Subtype.val t).app (HomCat.of l)) he)

/-- A module functor out of `HomCat a b` is a retract of a composition with a 1-morphism. -/
theorem exists_retract_homModuleMap (G : RightModuleFunctor k (EndCat a) (HomCat a b) (HomCat a c)) :
    ∃ (X : b ⟶ c) (out : homModuleMap k h X ⟶ G) (inn : G ⟶ homModuleMap k h X),
      inn ≫ out = 𝟙 G := by
  let Gl : HomCat a c := G.functor.obj (HomCat.of l)
  let X : b ⟶ c := r ≫ Gl.hom
  let ψ := HomCat.projection l r ε
  let φ := HomCat.inclusion l r η
  let asc (g : HomCat a b) : (HomCat.postcomp (a := a) X).obj g ≅
      MonoidalCategory.MonoidalRightActionStruct.actionObj Gl (HomCat.coord r g) :=
    HomCat.isoMk (α_ g.hom r Gl.hom).symm
  let t (g : HomCat a b) (x : EndCat a) :
      HomCat.coord r (g ⊙ᵣ x) ≅
        MonoidalCategory.tensorObj (HomCat.coord r g) x :=
    EndCat.isoMk (α_ x.hom g.hom r)
  let sh {g g' : HomCat a b} (θ : g ⟶ g') : HomCat.coord r g ⟶ HomCat.coord r g' := θ ▷ r
  have hasc {g g' : HomCat a b} (θ : g ⟶ g') :
      (HomCat.postcomp X).map θ ≫ (asc g').hom = (asc g).hom ≫ Gl ⊴ᵣ sh θ :=
    associator_inv_naturality_left (B := B) θ r Gl.hom
  have hasc' {g g' : HomCat a b} (θ : g ⟶ g') :
      Gl ⊴ᵣ sh θ ≫ (asc g').inv = (asc g).inv ≫ (HomCat.postcomp X).map θ :=
    associator_naturality_left (B := B) θ r Gl.hom
  have hascc (g : HomCat a b) (x : EndCat a) :
      (asc g).hom ⊵ᵣ x ≫ (αᵣ Gl (HomCat.coord r g) x).inv =
        μᵣ (HomCat.postcomp X) g x ≫ (asc (g ⊙ᵣ x)).hom ≫ Gl ⊴ᵣ (t g x).hom := by
    change x.hom ◁ (α_ g.hom r Gl.hom).inv ≫ (α_ x.hom (g.hom ≫ r) Gl.hom).inv =
      (α_ x.hom g.hom (r ≫ Gl.hom)).inv ≫ (α_ (x.hom ≫ g.hom) r Gl.hom).inv ≫
        (α_ x.hom g.hom r).hom ▷ Gl.hom
    simp
  have hascc' (g : HomCat a b) (x : EndCat a) :
      (asc g).inv ⊵ᵣ x ≫ μᵣ (HomCat.postcomp X) g x =
        (αᵣ Gl (HomCat.coord r g) x).inv ≫ Gl ⊴ᵣ (t g x).inv ≫ (asc (g ⊙ᵣ x)).inv := by
    change x.hom ◁ (α_ g.hom r Gl.hom).hom ≫ (α_ x.hom g.hom (r ≫ Gl.hom)).inv =
      (α_ x.hom (g.hom ≫ r) Gl.hom).inv ≫ (α_ x.hom g.hom r).inv ▷ Gl.hom ≫
        (α_ (x.hom ≫ g.hom) r Gl.hom).hom
    simp
  have hψ {g g' : HomCat a b} (θ : g ⟶ g') :
      HomCat.of l ⊴ᵣ sh θ ≫ ψ g' = ψ g ≫ θ := HomCat.projection_naturality_aux θ
  have hφ {g g' : HomCat a b} (θ : g ⟶ g') :
      θ ≫ φ g' = φ g ≫ HomCat.of l ⊴ᵣ sh θ := HomCat.inclusion_naturality_aux θ
  have hψc (g : HomCat a b) (x : EndCat a) :
      ψ (g ⊙ᵣ x) = HomCat.of l ⊴ᵣ (t g x).hom ≫
        (αᵣ (HomCat.of l) (HomCat.coord r g) x).hom ≫ ψ g ⊵ᵣ x :=
    HomCat.projection_action_aux ε g.hom x.hom
  have hφc (g : HomCat a b) (x : EndCat a) :
      φ (g ⊙ᵣ x) = φ g ⊵ᵣ x ≫ (αᵣ (HomCat.of l) (HomCat.coord r g) x).inv ≫
        HomCat.of l ⊴ᵣ (t g x).inv :=
    HomCat.inclusion_action_aux η g.hom x.hom
  let out : homModuleMap k h X ⟶ G :=
    ⟨{ app := fun g => (asc g).hom ≫ μᵣ G.functor (HomCat.of l) _ ≫ G.functor.map (ψ g)
       naturality := fun g g' θ => by
        change (HomCat.postcomp X).map θ ≫ (asc g').hom ≫ μᵣ G.functor (HomCat.of l) _ ≫
            G.functor.map (ψ g') =
          ((asc g).hom ≫ μᵣ G.functor (HomCat.of l) _ ≫ G.functor.map (ψ g)) ≫
            G.functor.map θ
        rw [reassoc_of% hasc θ, μᵣ_naturality_right_assoc, ← Functor.map_comp, hψ θ]
        simp },
      fun g x => by
        change ((asc g).hom ≫ μᵣ G.functor (HomCat.of l) _ ≫ G.functor.map (ψ g)) ⊵ᵣ x ≫
            μᵣ G.functor g x =
          μᵣ (HomCat.postcomp X) g x ≫ (asc (g ⊙ᵣ x)).hom ≫
            μᵣ G.functor (HomCat.of l) _ ≫ G.functor.map (ψ (g ⊙ᵣ x))
        simp only [comp_actionHomLeft, Category.assoc]
        rw [μᵣ_naturality_left, hψc g x, Functor.map_comp, Functor.map_comp,
          ← μᵣ_naturality_right_assoc, μᵣ_associativity_assoc]
        rw [← reassoc_of% hascc g x, Iso.inv_hom_id_assoc]⟩
  let inn : G ⟶ homModuleMap k h X :=
    ⟨{ app := fun g => G.functor.map (φ g) ≫ δᵣ G.functor (HomCat.of l) _ ≫ (asc g).inv
       naturality := fun g g' θ => by
        change G.functor.map θ ≫ G.functor.map (φ g') ≫ δᵣ G.functor (HomCat.of l) _ ≫
            (asc g').inv =
          (G.functor.map (φ g) ≫ δᵣ G.functor (HomCat.of l) _ ≫ (asc g).inv) ≫
            (HomCat.postcomp X).map θ
        rw [← Functor.map_comp_assoc, hφ θ, Functor.map_comp_assoc,
          δᵣ_naturality_right_assoc, hasc' θ]
        simp },
      fun g x => by
        change (G.functor.map (φ g) ≫ δᵣ G.functor (HomCat.of l) _ ≫ (asc g).inv) ⊵ᵣ x ≫
            μᵣ (HomCat.postcomp X) g x =
          μᵣ G.functor g x ≫ G.functor.map (φ (g ⊙ᵣ x)) ≫
            δᵣ G.functor (HomCat.of l) _ ≫ (asc (g ⊙ᵣ x)).inv
        simp only [comp_actionHomLeft, Category.assoc]
        rw [hascc' g x, hφc g x, Functor.map_comp_assoc, Functor.map_comp_assoc,
          δᵣ_naturality_right_assoc, ← μᵣ_naturality_left_assoc]
        congr 1
        rw [← cancel_epi (μᵣ G.functor (HomCat.of l) (HomCat.coord r g) ⊵ᵣ x),
          ← comp_actionHomLeft_assoc, μᵣ_comp_δᵣ, id_actionHomLeft, Category.id_comp,
          μᵣ_associativity_inv_assoc, μᵣ_comp_δᵣ_assoc]⟩
  have hio : inn ≫ out = 𝟙 G := Subtype.ext <| NatTrans.ext <| funext fun g => by
    change (G.functor.map (φ g) ≫ δᵣ G.functor (HomCat.of l) _ ≫ (asc g).inv) ≫
      (asc g).hom ≫ μᵣ G.functor (HomCat.of l) _ ≫ G.functor.map (ψ g) = 𝟙 _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, δᵣ_comp_μᵣ_assoc, ← Functor.map_comp,
      φ, ψ, HomCat.inclusion_projection hηε, CategoryTheory.Functor.map_id]
  exact ⟨X, out, inn, hio⟩

/-- Every module functor is composition with a 1-morphism. -/
theorem homModulePseudofunctor_mapFunctor_essSurj
    (hc : IsIdempotentComplete (b ⟶ c)) :
    ((homModulePseudofunctor k h).mapFunctor b c).EssSurj where
  mem_essImage G := by
    let F := (homModulePseudofunctor k h).mapFunctor b c
    obtain ⟨X, out, inn, hio⟩ :
        ∃ (X : b ⟶ c) (out : F.obj X ⟶ G) (inn : G ⟶ F.obj X), inn ≫ out = 𝟙 G :=
      exists_retract_homModuleMap k h η ε hηε G
    have := homModulePseudofunctor_mapFunctor_full k h η ε hηε (c := c)
    have := homModulePseudofunctor_mapFunctor_faithful k h η ε hηε (c := c)
    obtain ⟨e, he⟩ := F.map_surjective (out ≫ inn)
    have hee : e ≫ e = e := F.map_injective (by
      rw [Functor.map_comp, he, Category.assoc, reassoc_of% hio])
    obtain ⟨f, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X e hee
    refine ⟨f, ⟨⟨F.map i ≫ out, inn ≫ F.map p, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← reassoc_of% he, ← F.map_comp_assoc, ← F.map_comp, ← hpi]
      simp only [reassoc_of% hip, hip, F.map_id]
      rfl
    · rw [Category.assoc, ← F.map_comp_assoc, hpi, he, Category.assoc, reassoc_of% hio]
      exact hio

/-- For a retract, composition with 1-morphisms is an equivalence onto module functors. -/
theorem homModulePseudofunctor_mapFunctor_isEquivalence
    (hc : IsIdempotentComplete (b ⟶ c)) :
    ((homModulePseudofunctor k h).mapFunctor b c).IsEquivalence where
  faithful := homModulePseudofunctor_mapFunctor_faithful k h η ε hηε
  full := homModulePseudofunctor_mapFunctor_full k h η ε hηε
  essSurj := homModulePseudofunctor_mapFunctor_essSurj k h η ε hηε hc

end

end CategoryTheory.Bicategory
