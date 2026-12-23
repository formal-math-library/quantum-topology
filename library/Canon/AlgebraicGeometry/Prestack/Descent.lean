import Canon.AlgebraicGeometry.Prestack.OneAffine
import Canon.CategoryTheory.Presentable.DGCategory.Totalization
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Sites.Descent.DescentData

universe w v u v' u' v₁ u₁

open CategoryTheory Limits Opposite
open scoped CategoryTheory.Bicategory

namespace CategoryTheory

namespace Pseudofunctor

section Cech

variable {𝒞 : Type u} [Category.{v} 𝒞]

/-- The Čech cosimplicial category of a cover `f : U ⟶ Y` with coefficients in `G`: in degree `n`
the category `G(U^{n+1}/Y)` of the `(n + 1)`-fold fibre product, and for `α : [m] ⟶ [n]` the
structure functor `G(f^α) : G(U^{m+1}/Y) ⥤ G(U^{n+1}/Y)`. For `G = Γ(-, C)` with the pullbacks
`(f^α)^*_C` it is `Γ(U•/Y, C)^*`. (`ShvCat(U•/Y)` of §5.6.1 will be the instance at
`G = X ↦ ShvCat(X/Y)` with the corestrictions `cores_{f^α}`, which the library does not have.)
This is the 1-categorical model `G ∘ Čech(f)`: `𝒞` is a 1-category and `G` an abstract
pseudofunctor to `Cat`. The printed cosimplicial category of §5.5.1 (pullbacks `(f^α)^*_C`; not
the simplicial `Γ(U•/Y, C)_*` of §6.2.1, which has pushforwards) is a cosimplicial object of DG
(∞-)categories, built from `C ∈ ShvCat(Y)` by §5.4.1; not claimed here: its DG or ∞-categorical
structure, and the regime (fppf cover, `U` a quasi-compact quasi-separated algebraic space, `Y` a
quasi-compact algebraic stack), which `𝒞`, `f` and `G` do not carry.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §5.5.1.
Catalogue: rt-con-ech-nerve-cosimplicial-category-global-sections. -/
noncomputable def cech (G : LocallyDiscrete 𝒞ᵒᵖ ⥤ᵖ Cat.{v', u'}) (f : Arrow 𝒞)
    [∀ n : ℕ, HasWidePullback.{0} f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom] :
    LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'} :=
  f.cechNerve.rightOp.toPseudofunctor.comp G

end Cech

section Enhanced

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Functor.OplaxMonoidal

variable {I : Type u₁} [Category.{v₁} I]

/-- A diagram of monoidal categories `A(i)`, as `(S, y) ↦ QCoh(S)` with the pullbacks:
the transition functors `A(f)` are strong monoidal, and the unit and composition isomorphisms of
`A` are monoidal (compatible with the comparison maps `η` and `δ`).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
class MonoidalTransitions (A : LocallyDiscrete I ⥤ᵖ Cat.{v', u'})
    [∀ i : I, MonoidalCategory (A.obj ⟨i⟩)] where
  /-- The transition functor `A(f)` is strong monoidal. -/
  monoidal {i j : I} (f : i ⟶ j) : (A.map f.toLoc).toFunctor.Monoidal
  mapId_η (i : I) :
    (A.mapId ⟨i⟩).hom.toNatTrans.app (𝟙_ _) =
      letI := monoidal (𝟙 i); η (A.map (𝟙 i).toLoc).toFunctor
  mapId_δ (i : I) (X Y : A.obj ⟨i⟩) :
    (A.mapId ⟨i⟩).hom.toNatTrans.app (X ⊗ Y) =
      letI := monoidal (𝟙 i)
      δ (A.map (𝟙 i).toLoc).toFunctor X Y ≫
        ((A.mapId ⟨i⟩).hom.toNatTrans.app X ⊗ₘ (A.mapId ⟨i⟩).hom.toNatTrans.app Y)
  mapComp_η {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    letI := monoidal f; letI := monoidal g; letI := monoidal (f ≫ g)
    η (A.map (f ≫ g).toLoc).toFunctor =
      (A.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (𝟙_ _) ≫
        (A.map g.toLoc).toFunctor.map (η (A.map f.toLoc).toFunctor) ≫
          η (A.map g.toLoc).toFunctor
  mapComp_δ {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (X Y : A.obj ⟨i⟩) :
    letI := monoidal f; letI := monoidal g; letI := monoidal (f ≫ g)
    δ (A.map (f ≫ g).toLoc).toFunctor X Y ≫
        ((A.mapComp f.toLoc g.toLoc).hom.toNatTrans.app X ⊗ₘ
          (A.mapComp f.toLoc g.toLoc).hom.toNatTrans.app Y) =
      (A.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (X ⊗ Y) ≫
        (A.map g.toLoc).toFunctor.map (δ (A.map f.toLoc).toFunctor X Y) ≫
          δ (A.map g.toLoc).toFunctor _ _

attribute [instance_reducible, instance] MonoidalTransitions.monoidal

variable (A : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}) [∀ i : I, MonoidalCategory (A.obj ⟨i⟩)]
  [MonoidalTransitions A]

/-- The unit `𝟙_{QCoh(Y)} = O_Y` of the pointwise monoidal structure on `Tot A`: the section
`i ↦ 𝟙_{A(i)}`, glued by the unit comparison maps `η : A(f)(𝟙) ≅ 𝟙`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def Tot.tensorUnit : Tot A where
  obj :=
    { obj i := 𝟙_ (A.obj ⟨i⟩)
      map f := η (A.map f.toLoc).toFunctor
      map_id i := (MonoidalTransitions.mapId_η i).symm
      map_comp f g := MonoidalTransitions.mapComp_η f g }
  property _ _ _ := inferInstance

/-- The pointwise tensor product `(F ⊗ G)(i) = F(i) ⊗ G(i)` on `Tot A`, glued by
`A(f)(F i ⊗ G i) ≅ A(f)(F i) ⊗ A(f)(G i) ≅ F j ⊗ G j`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def Tot.tensorObj (F G : Tot A) : Tot A where
  obj :=
    { obj i := F.obj.obj i ⊗ G.obj.obj i
      map f := δ (A.map f.toLoc).toFunctor _ _ ≫ (F.obj.map f ⊗ₘ G.obj.map f)
      map_id i := by
        rw [F.obj.map_id, G.obj.map_id]
        exact (MonoidalTransitions.mapId_δ i _ _).symm
      map_comp f g := by
        have h := MonoidalTransitions.mapComp_δ (A := A) f g (F.obj.obj _) (G.obj.obj _)
        have e : (A.map g.toLoc).toFunctor.map
            (δ (A.map f.toLoc).toFunctor _ _ ≫ (F.obj.map f ⊗ₘ G.obj.map f)) ≫
              δ (A.map g.toLoc).toFunctor _ _ ≫ (F.obj.map g ⊗ₘ G.obj.map g) =
            (A.map g.toLoc).toFunctor.map (δ (A.map f.toLoc).toFunctor _ _) ≫
              δ (A.map g.toLoc).toFunctor _ _ ≫
                ((A.map g.toLoc).toFunctor.map (F.obj.map f) ⊗ₘ
                  (A.map g.toLoc).toFunctor.map (G.obj.map f)) ≫ (F.obj.map g ⊗ₘ G.obj.map g) := by
          rw [Functor.map_comp, Category.assoc, δ_natural_assoc]
        have e' : ((A.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (F.obj.obj _) ≫
              (A.map g.toLoc).toFunctor.map (F.obj.map f) ≫ F.obj.map g) ⊗ₘ
            ((A.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (G.obj.obj _) ≫
              (A.map g.toLoc).toFunctor.map (G.obj.map f) ≫ G.obj.map g) =
            ((A.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (F.obj.obj _) ⊗ₘ
              (A.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (G.obj.obj _)) ≫
              ((A.map g.toLoc).toFunctor.map (F.obj.map f) ⊗ₘ
                (A.map g.toLoc).toFunctor.map (G.obj.map f)) ≫ (F.obj.map g ⊗ₘ G.obj.map g) := by
          simp only [tensorHom_comp_tensorHom]
        rw [F.obj.map_comp, G.obj.map_comp, e]
        exact (congrArg (δ (A.map (f ≫ g).toLoc).toFunctor _ _ ≫ ·) e').trans
          (((reassoc_of% h) _).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))) }
  property _ _ f := by
    have := F.property f
    have := G.property f
    exact inferInstanceAs (IsIso (_ ≫ _))

variable {A}

/-- The actions `F ⊙ c` of `A(i) = QCoh(S)` on `C(i) = C(S, y)` (Mathlib's
`MonoidalLeftAction`, with unit and associativity isomorphisms), pseudonatural in `i = (S, y)`:
the restriction functors are module functors, `C(f)(F ⊙ c) ≅ A(f)F ⊙ C(f)c` compatibly with the
unit and composition isomorphisms of `A` and `C` and with the unit and associativity
isomorphisms of the actions.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
structure LocalAction (A C : LocallyDiscrete I ⥤ᵖ Cat.{v', u'})
    [∀ i : I, MonoidalCategory (A.obj ⟨i⟩)] [MonoidalTransitions A]
    [∀ i : I, MonoidalLeftAction (A.obj ⟨i⟩) (C.obj ⟨i⟩)] where
  /-- `C(f)(F ⊙ c) ≅ A(f)F ⊙ C(f)c`, naturally in `F` and `c`. -/
  naturality {i j : I} (f : i ⟶ j) :
    curriedAction (A.obj ⟨i⟩) (C.obj ⟨i⟩) ⋙
        (Functor.whiskeringRight _ _ _).obj (C.map f.toLoc).toFunctor ≅
      (A.map f.toLoc).toFunctor ⋙ curriedAction (A.obj ⟨j⟩) (C.obj ⟨j⟩) ⋙
        (Functor.whiskeringLeft _ _ _).obj (C.map f.toLoc).toFunctor
  naturality_id (i : I) (F : A.obj ⟨i⟩) (c : C.obj ⟨i⟩) :
    ((naturality (𝟙 i)).hom.app F).app c ≫
      (A.mapId ⟨i⟩).hom.toNatTrans.app F ⊵ₗ _ ≫ _ ⊴ₗ (C.mapId ⟨i⟩).hom.toNatTrans.app c =
      (C.mapId ⟨i⟩).hom.toNatTrans.app (F ⊙ₗ c)
  naturality_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (F : A.obj ⟨i⟩) (c : C.obj ⟨i⟩) :
    ((naturality (f ≫ g)).hom.app F).app c ≫
      (A.mapComp f.toLoc g.toLoc).hom.toNatTrans.app F ⊵ₗ _ ≫
        _ ⊴ₗ (C.mapComp f.toLoc g.toLoc).hom.toNatTrans.app c =
      (C.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (F ⊙ₗ c) ≫
        (C.map g.toLoc).toFunctor.map (((naturality f).hom.app F).app c) ≫
          ((naturality g).hom.app _).app _
  /-- `C(f)` preserves the unit isomorphism `𝟙 ⊙ c ≅ c`. -/
  naturality_unit {i j : I} (f : i ⟶ j) (c : C.obj ⟨i⟩) :
    (C.map f.toLoc).toFunctor.map (λₗ c).hom =
      ((naturality f).hom.app (𝟙_ _)).app c ≫ η (A.map f.toLoc).toFunctor ⊵ₗ _ ≫ (λₗ _).hom
  /-- `C(f)` preserves the associativity isomorphism `(F ⊗ G) ⊙ c ≅ F ⊙ (G ⊙ c)`. -/
  naturality_assoc {i j : I} (f : i ⟶ j) (F G : A.obj ⟨i⟩) (c : C.obj ⟨i⟩) :
    (C.map f.toLoc).toFunctor.map (αₗ F G c).hom ≫ ((naturality f).hom.app F).app (G ⊙ₗ c) ≫
        _ ⊴ₗ ((naturality f).hom.app G).app c =
      ((naturality f).hom.app (F ⊗ G)).app c ≫ δ (A.map f.toLoc).toFunctor F G ⊵ₗ _ ≫
        (αₗ _ _ _).hom

/-- `Γ^enh(Y, C) ∈ QCoh(Y)-mod`: the global sections `Γ(Y, C) = Tot C` of a sheaf of categories
`C` over the affines `i = (S, y)` over `Y`, with an action `act` of `QCoh(Y) = Tot A` whose
restriction to each `(S, y)` is the given action of `QCoh(S)` on `C(S, y)`:
`(F · c)|_{(S,y)} ≅ F|_{(S,y)} · c|_{(S,y)}` naturally in `F` and `c`, compatibly with the
gluing maps of `F`, `c` and `F · c` (so `act` is unique up to isomorphism); with unit and
associativity isomorphisms `𝟙 · c ≅ c` and `(F ⊗ G) · c ≅ F · (G · c)` for the pointwise
monoidal structure of `Tot A`, restricting to those of the local actions.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.8.4.
Catalogue: rt-con-global-sections-functor-enh-y. -/
structure EnhancedSections (A C : LocallyDiscrete I ⥤ᵖ Cat.{v', u'})
    [∀ i : I, MonoidalCategory (A.obj ⟨i⟩)] [MonoidalTransitions A]
    [∀ i : I, MonoidalLeftAction (A.obj ⟨i⟩) (C.obj ⟨i⟩)] (a : LocalAction A C) where
  /-- The action `QCoh(Y) × Γ(Y, C) → Γ(Y, C)`. -/
  act : Tot A ⥤ Tot C ⥤ Tot C
  /-- The action restricts to the action of `QCoh(S)` on `C(S, y)`. -/
  act_eval (i : I) : act ⋙ (Functor.whiskeringRight _ _ _).obj (Tot.eval C i) ≅
    Tot.eval A i ⋙ curriedAction (A.obj ⟨i⟩) (C.obj ⟨i⟩) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Tot.eval C i)
  /-- The restrictions `act_eval` are compatible with the gluing maps of `F · c`, `F` and `c`. -/
  act_eval_trans {i j : I} (f : i ⟶ j) (F : Tot A) (c : Tot C) :
    (Tot.evalTrans C f).app ((act.obj F).obj c) ≫ ((act_eval j).hom.app F).app c =
      (C.map f.toLoc).toFunctor.map (((act_eval i).hom.app F).app c) ≫
        ((a.naturality f).hom.app ((Tot.eval A i).obj F)).app ((Tot.eval C i).obj c) ≫
          ((curriedAction (A.obj ⟨j⟩) (C.obj ⟨j⟩)).map ((Tot.evalTrans A f).app F)).app _ ≫
            ((curriedAction (A.obj ⟨j⟩) (C.obj ⟨j⟩)).obj _).map ((Tot.evalTrans C f).app c)
  /-- The unit isomorphism `𝟙_{Tot A} · c ≅ c`. -/
  unitIso : act.obj (Tot.tensorUnit A) ≅ 𝟭 (Tot C)
  /-- `unitIso` restricts at `(S, y)` to the unit isomorphism of the local action. -/
  unitIso_eval (i : I) (c : Tot C) :
    (Tot.eval C i).map (unitIso.hom.app c) =
      ((act_eval i).hom.app (Tot.tensorUnit A)).app c ≫ (λₗ ((Tot.eval C i).obj c)).hom
  /-- The associativity isomorphism `(F ⊗ G) · c ≅ F · (G · c)`. -/
  assocIso (F G : Tot A) : act.obj (Tot.tensorObj A F G) ≅ act.obj G ⋙ act.obj F
  /-- `assocIso` restricts at `(S, y)` to the associativity isomorphism of the local action. -/
  assocIso_eval (F G : Tot A) (i : I) (c : Tot C) :
    (Tot.eval C i).map ((assocIso F G).hom.app c) =
      ((act_eval i).hom.app (Tot.tensorObj A F G)).app c ≫
        (αₗ ((Tot.eval A i).obj F) ((Tot.eval A i).obj G) ((Tot.eval C i).obj c)).hom ≫
          _ ⊴ₗ ((act_eval i).inv.app G).app c ≫ ((act_eval i).inv.app F).app ((act.obj G).obj c)

/-- An isomorphism of sections `K ≅ L` of `F` from isomorphisms `K i ≅ L i` of the
components compatible with the gluing maps.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def Tot.isoMk {F : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}} {K L : Tot F}
    (e : ∀ i, K.obj.obj i ≅ L.obj.obj i)
    (he : ∀ {i j : I} (f : i ⟶ j),
      K.obj.map f ≫ (e j).hom = (F.map f.toLoc).toFunctor.map (e i).hom ≫ L.obj.map f) :
    K ≅ L where
  hom := ObjectProperty.homMk { app := fun i => (e i).hom, naturality := he }
  inv := ObjectProperty.homMk
    { app := fun i => (e i).inv
      naturality := fun {i j} f => by
        rw [← cancel_epi ((F.map f.toLoc).toFunctor.map (e i).hom), ← Functor.map_comp_assoc,
          Iso.hom_inv_id, Functor.map_id, Category.id_comp, ← reassoc_of% (he f),
          Iso.hom_inv_id, Category.comp_id] }
  hom_inv_id := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i => (e i).hom_inv_id))
  inv_hom_id := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i => (e i).inv_hom_id))

namespace LocalAction

variable {C : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}}
  [∀ i : I, MonoidalLeftAction (A.obj ⟨i⟩) (C.obj ⟨i⟩)] (a : LocalAction A C)

/-- The restriction morphism `C(f)(F ⊙ c) ⟶ A(f)F ⊙ C(f)c` of the local actions, the
component of `a.naturality f` at `(F, c)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def naturalityHom {i j : I} (f : i ⟶ j) (F : A.obj ⟨i⟩) (c : C.obj ⟨i⟩) :
    (C.map f.toLoc).toFunctor.obj (F ⊙ₗ c) ⟶
      (A.map f.toLoc).toFunctor.obj F ⊙ₗ (C.map f.toLoc).toFunctor.obj c :=
  ((a.naturality f).hom.app F).app c

/-- The section `F · c` of `C` for `F ∈ QCoh(Y) = Tot A` and `c ∈ Γ(Y, C) = Tot C`:
`(F · c)(i) = F(i) ⊙ c(i)`, glued by `C(f)(F i ⊙ c i) ≅ A(f)(F i) ⊙ C(f)(c i) ≅ F j ⊙ c j`.
§0.2.3 prints no formula for the action; the componentwise rule mirrors the term-wise tensor
product of §0.2.1. This is only the action on objects, in the 1-categorical pseudofunctor model:
the action on morphisms is `sectionsAct`, the unit and associativity isomorphisms are
`enhancedSections`; the pentagon and triangle laws and functoriality in `C` are not built.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def sectionsObj (F : Tot A) (c : Tot C) : Tot C where
  obj :=
    { obj i := F.obj.obj i ⊙ₗ c.obj.obj i
      map f := a.naturalityHom f _ _ ≫ F.obj.map f ⊵ₗ _ ≫ _ ⊴ₗ c.obj.map f
      map_id i := by
        rw [F.obj.map_id, c.obj.map_id]
        exact a.naturality_id i _ _
      map_comp {i j k} f g := by
        have hc : a.naturalityHom (f ≫ g) (F.obj.obj i) (c.obj.obj i) ≫
            ((A.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (F.obj.obj i) ⊙ₗₘ
              (C.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (c.obj.obj i)) =
            (C.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (F.obj.obj i ⊙ₗ c.obj.obj i) ≫
              (C.map g.toLoc).toFunctor.map (a.naturalityHom f (F.obj.obj i) (c.obj.obj i)) ≫
                a.naturalityHom g _ _ :=
          (congrArg (_ ≫ ·) (actionHom_def _ _)).trans (a.naturality_comp f g _ _)
        have hn {F₁ F₂ : A.obj ⟨j⟩} {c₁ c₂ : C.obj ⟨j⟩} (φ : F₁ ⟶ F₂) (ψ : c₁ ⟶ c₂) :
            (C.map g.toLoc).toFunctor.map (φ ⊙ₗₘ ψ) ≫ a.naturalityHom g F₂ c₂ =
              a.naturalityHom g F₁ c₁ ≫
                ((A.map g.toLoc).toFunctor.map φ ⊙ₗₘ (C.map g.toLoc).toFunctor.map ψ) := by
          have h1 : (C.map g.toLoc).toFunctor.map (F₂ ⊴ₗ ψ) ≫ a.naturalityHom g F₂ c₂ =
              a.naturalityHom g F₂ c₁ ≫ _ ⊴ₗ (C.map g.toLoc).toFunctor.map ψ :=
            ((a.naturality g).hom.app F₂).naturality ψ
          have h2 : (C.map g.toLoc).toFunctor.map (φ ⊵ₗ c₁) ≫ a.naturalityHom g F₂ c₁ =
              a.naturalityHom g F₁ c₁ ≫ (A.map g.toLoc).toFunctor.map φ ⊵ₗ _ :=
            congrArg (fun t => NatTrans.app t c₁) ((a.naturality g).hom.naturality φ)
          rw [actionHom_def, Functor.map_comp, Category.assoc, h1, reassoc_of% h2, actionHom_def]
        rw [← actionHom_def, ← actionHom_def, ← actionHom_def, F.obj.map_comp, c.obj.map_comp]
        erw [actionHom_comp, actionHom_comp, reassoc_of% hc]
        rw [Functor.map_comp]
        refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
        refine Eq.trans ?_ (Category.assoc
          ((C.map g.toLoc).toFunctor.map (a.naturalityHom f (F.obj.obj i) (c.obj.obj i))) _ _).symm
        refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
        exact ((reassoc_of% (hn (F.obj.map f) (c.obj.map f))) _).symm }
  property i _ f := by
    have := F.property f
    have := c.property f
    have : IsIso (a.naturalityHom f (F.obj.obj i) (c.obj.obj i)) :=
      Iso.isIso_hom (((a.naturality f).app _).app _)
    exact inferInstanceAs (IsIso (_ ≫ _))

/-- The action `QCoh(Y) × Γ(Y, C) → Γ(Y, C)`, `(F, c) ↦ F · c` (`sectionsObj`), acting
on morphisms componentwise.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def sectionsAct : Tot A ⥤ Tot C ⥤ Tot C where
  obj F :=
    { obj c := a.sectionsObj F c
      map {c c'} β := ObjectProperty.homMk
        { app i := F.obj.obj i ⊴ₗ β.hom.app i
          naturality {i j} f := by
            change (a.naturalityHom f (F.obj.obj i) (c.obj.obj i) ≫
                F.obj.map f ⊵ₗ (C.map f.toLoc).toFunctor.obj (c.obj.obj i) ≫
                  F.obj.obj j ⊴ₗ c.obj.map f) ≫ F.obj.obj j ⊴ₗ β.hom.app j =
              (C.map f.toLoc).toFunctor.map (F.obj.obj i ⊴ₗ β.hom.app i) ≫
                a.naturalityHom f (F.obj.obj i) (c'.obj.obj i) ≫
                  F.obj.map f ⊵ₗ (C.map f.toLoc).toFunctor.obj (c'.obj.obj i) ≫
                    F.obj.obj j ⊴ₗ c'.obj.map f
            have hn {F₁ F₂ : A.obj ⟨i⟩} {c₁ c₂ : C.obj ⟨i⟩} (φ : F₁ ⟶ F₂) (ψ : c₁ ⟶ c₂) :
                (C.map f.toLoc).toFunctor.map (φ ⊙ₗₘ ψ) ≫ a.naturalityHom f F₂ c₂ =
                  a.naturalityHom f F₁ c₁ ≫
                    ((A.map f.toLoc).toFunctor.map φ ⊙ₗₘ (C.map f.toLoc).toFunctor.map ψ) := by
              have h1 : (C.map f.toLoc).toFunctor.map (F₂ ⊴ₗ ψ) ≫ a.naturalityHom f F₂ c₂ =
                  a.naturalityHom f F₂ c₁ ≫ _ ⊴ₗ (C.map f.toLoc).toFunctor.map ψ :=
                ((a.naturality f).hom.app F₂).naturality ψ
              have h2 : (C.map f.toLoc).toFunctor.map (φ ⊵ₗ c₁) ≫ a.naturalityHom f F₂ c₁ =
                  a.naturalityHom f F₁ c₁ ≫ (A.map f.toLoc).toFunctor.map φ ⊵ₗ _ :=
                congrArg (fun t => NatTrans.app t c₁) ((a.naturality f).hom.naturality φ)
              rw [actionHom_def, Functor.map_comp, Category.assoc, h1, reassoc_of% h2,
                actionHom_def]
            rw [← actionHom_def, ← actionHom_def, ← id_actionHom, ← id_actionHom,
              reassoc_of% hn, Category.assoc, ← actionHom_comp,
              ← actionHom_comp, Functor.map_id, Category.id_comp, Category.comp_id,
              β.hom.naturality f] }
      map_id c := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i =>
        actionHomRight_id _ _))
      map_comp β β' := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i =>
        actionHomRight_comp _ _ _)) }
  map {F F'} α :=
    { app c := ObjectProperty.homMk
        { app i := α.hom.app i ⊵ₗ c.obj.obj i
          naturality {i j} f := by
            change (a.naturalityHom f (F.obj.obj i) (c.obj.obj i) ≫
                F.obj.map f ⊵ₗ (C.map f.toLoc).toFunctor.obj (c.obj.obj i) ≫
                  F.obj.obj j ⊴ₗ c.obj.map f) ≫ α.hom.app j ⊵ₗ c.obj.obj j =
              (C.map f.toLoc).toFunctor.map (α.hom.app i ⊵ₗ c.obj.obj i) ≫
                a.naturalityHom f (F'.obj.obj i) (c.obj.obj i) ≫
                  F'.obj.map f ⊵ₗ (C.map f.toLoc).toFunctor.obj (c.obj.obj i) ≫
                    F'.obj.obj j ⊴ₗ c.obj.map f
            have hn {F₁ F₂ : A.obj ⟨i⟩} {c₁ c₂ : C.obj ⟨i⟩} (φ : F₁ ⟶ F₂) (ψ : c₁ ⟶ c₂) :
                (C.map f.toLoc).toFunctor.map (φ ⊙ₗₘ ψ) ≫ a.naturalityHom f F₂ c₂ =
                  a.naturalityHom f F₁ c₁ ≫
                    ((A.map f.toLoc).toFunctor.map φ ⊙ₗₘ (C.map f.toLoc).toFunctor.map ψ) := by
              have h1 : (C.map f.toLoc).toFunctor.map (F₂ ⊴ₗ ψ) ≫ a.naturalityHom f F₂ c₂ =
                  a.naturalityHom f F₂ c₁ ≫ _ ⊴ₗ (C.map f.toLoc).toFunctor.map ψ :=
                ((a.naturality f).hom.app F₂).naturality ψ
              have h2 : (C.map f.toLoc).toFunctor.map (φ ⊵ₗ c₁) ≫ a.naturalityHom f F₂ c₁ =
                  a.naturalityHom f F₁ c₁ ≫ (A.map f.toLoc).toFunctor.map φ ⊵ₗ _ :=
                congrArg (fun t => NatTrans.app t c₁) ((a.naturality f).hom.naturality φ)
              rw [actionHom_def, Functor.map_comp, Category.assoc, h1, reassoc_of% h2,
                actionHom_def]
            rw [← actionHom_def, ← actionHom_def, ← actionHom_id, ← actionHom_id,
              reassoc_of% hn, Category.assoc, ← actionHom_comp,
              ← actionHom_comp, Functor.map_id, Category.id_comp, Category.comp_id,
              α.hom.naturality f] }
      naturality c c' β := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i =>
        action_exchange _ _)) }
  map_id F := NatTrans.ext (funext fun c => ObjectProperty.hom_ext _
    (LaxSection.Hom.ext (funext fun i => id_actionHomLeft _ _)))
  map_comp α α' := NatTrans.ext (funext fun c => ObjectProperty.hom_ext _
    (LaxSection.Hom.ext (funext fun i => comp_actionHomLeft _ _ _)))

/-- The canonical `Γ^enh(Y, C)`: `QCoh(Y) = Tot A` acts on `Γ(Y, C) = Tot C` by
`F · c = (i ↦ F(i) ⊙ c(i))` (`sectionsAct`), glued by the restriction isomorphisms of `a` and the
gluing maps of `F` and `c`; its restrictions `act_eval` are identities, and its unit and
associativity isomorphisms are the local ones `λₗ` and `αₗ`, glued by `naturality_unit` and
`naturality_assoc`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.2.3.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.8.4.
Catalogue: rt-con-global-sections-functor-enh-y. -/
def enhancedSections : EnhancedSections A C a where
  act := a.sectionsAct
  act_eval _ := Iso.refl _
  act_eval_trans f F c := by
    refine (Category.comp_id _).trans ?_
    erw [Functor.map_id, Category.id_comp]
    rfl
  unitIso := NatIso.ofComponents
    (fun c => Tot.isoMk (fun i => λₗ[A.obj ⟨i⟩] (c.obj.obj i)) fun {i j} f => by
      have hu : (C.map f.toLoc).toFunctor.map (λₗ[A.obj ⟨i⟩] (c.obj.obj i)).hom =
          a.naturalityHom f (𝟙_ (A.obj ⟨i⟩)) (c.obj.obj i) ≫
            η (A.map f.toLoc).toFunctor ⊵ₗ (C.map f.toLoc).toFunctor.obj (c.obj.obj i) ≫
              (λₗ[A.obj ⟨j⟩] ((C.map f.toLoc).toFunctor.obj (c.obj.obj i))).hom :=
        a.naturality_unit f _
      change (a.naturalityHom f (𝟙_ (A.obj ⟨i⟩)) (c.obj.obj i) ≫
          η (A.map f.toLoc).toFunctor ⊵ₗ (C.map f.toLoc).toFunctor.obj (c.obj.obj i) ≫
            𝟙_ (A.obj ⟨j⟩) ⊴ₗ c.obj.map f) ≫ (λₗ[A.obj ⟨j⟩] (c.obj.obj j)).hom =
        (C.map f.toLoc).toFunctor.map (λₗ[A.obj ⟨i⟩] (c.obj.obj i)).hom ≫ c.obj.map f
      rw [hu, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        actionUnitIso_hom_naturality])
    fun β => ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i =>
      (actionUnitIso_hom_naturality _).symm))
  unitIso_eval _ _ := (Category.id_comp _).symm
  assocIso F G := NatIso.ofComponents
    (fun c => Tot.isoMk (fun i => αₗ (F.obj.obj i) (G.obj.obj i) (c.obj.obj i)) fun {i j} f => by
      have ha : (C.map f.toLoc).toFunctor.map (αₗ (F.obj.obj i) (G.obj.obj i) (c.obj.obj i)).hom ≫
          a.naturalityHom f (F.obj.obj i) (G.obj.obj i ⊙ₗ c.obj.obj i) ≫
            (A.map f.toLoc).toFunctor.obj (F.obj.obj i) ⊴ₗ
              a.naturalityHom f (G.obj.obj i) (c.obj.obj i) =
          a.naturalityHom f (F.obj.obj i ⊗ G.obj.obj i) (c.obj.obj i) ≫
            δ (A.map f.toLoc).toFunctor (F.obj.obj i) (G.obj.obj i) ⊵ₗ
              (C.map f.toLoc).toFunctor.obj (c.obj.obj i) ≫
              (αₗ ((A.map f.toLoc).toFunctor.obj (F.obj.obj i))
                ((A.map f.toLoc).toFunctor.obj (G.obj.obj i))
                ((C.map f.toLoc).toFunctor.obj (c.obj.obj i))).hom :=
        a.naturality_assoc f _ _ _
      change (a.naturalityHom f (F.obj.obj i ⊗ G.obj.obj i) (c.obj.obj i) ≫
          (δ (A.map f.toLoc).toFunctor (F.obj.obj i) (G.obj.obj i) ≫
            (F.obj.map f ⊗ₘ G.obj.map f)) ⊵ₗ (C.map f.toLoc).toFunctor.obj (c.obj.obj i) ≫
              (F.obj.obj j ⊗ G.obj.obj j) ⊴ₗ c.obj.map f) ≫
            (αₗ (F.obj.obj j) (G.obj.obj j) (c.obj.obj j)).hom =
        (C.map f.toLoc).toFunctor.map (αₗ (F.obj.obj i) (G.obj.obj i) (c.obj.obj i)).hom ≫
          a.naturalityHom f (F.obj.obj i) (G.obj.obj i ⊙ₗ c.obj.obj i) ≫
            F.obj.map f ⊵ₗ (C.map f.toLoc).toFunctor.obj (G.obj.obj i ⊙ₗ c.obj.obj i) ≫
              F.obj.obj j ⊴ₗ (a.naturalityHom f (G.obj.obj i) (c.obj.obj i) ≫
                G.obj.map f ⊵ₗ (C.map f.toLoc).toFunctor.obj (c.obj.obj i) ≫
                  G.obj.obj j ⊴ₗ c.obj.map f)
      rw [actionHomRight_comp, actionHomRight_comp, ← action_exchange_assoc, reassoc_of% ha,
        comp_actionHomLeft]
      repeat rw [Category.assoc]
      refine whisker_eq _ (whisker_eq _ ?_)
      rw [← actionHom_def_assoc, actionAssocIso_hom_naturality, actionHom_def, actionHom_def,
        actionHomRight_comp])
    fun {c c'} β => ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun i => by
      change (F.obj.obj i ⊗ G.obj.obj i) ⊴ₗ β.hom.app i ≫
          (αₗ (F.obj.obj i) (G.obj.obj i) (c'.obj.obj i)).hom =
        (αₗ (F.obj.obj i) (G.obj.obj i) (c.obj.obj i)).hom ≫
          F.obj.obj i ⊴ₗ G.obj.obj i ⊴ₗ β.hom.app i
      rw [tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]))
  assocIso_eval F G i c := by
    change (αₗ (F.obj.obj i) (G.obj.obj i) (c.obj.obj i)).hom =
      𝟙 _ ≫ (αₗ (F.obj.obj i) (G.obj.obj i) (c.obj.obj i)).hom ≫
        F.obj.obj i ⊴ₗ 𝟙 (G.obj.obj i ⊙ₗ c.obj.obj i) ≫ 𝟙 _
    rw [actionHomRight_id, Category.id_comp, Category.comp_id, Category.comp_id]

end LocalAction

end Enhanced

end Pseudofunctor

set_option linter.checkUnivs false in
/-- `X ↦ Γ(X, C)` on test objects with pushforwards `g_{C,*}`, each left adjoint to the
transition functor `sections(g)`; so `sections` is `X ↦ Γ(X, C)`, `g ↦ g_{C,*}^R`.
The structure carries the pushforwards (as the `(f^α)^?` of §6.3.1),
not the pullbacks `g^*_C`, which the structure does not carry; `push` is free data, not tied to
the definition of `g_{C,*}` in §5.4 as the right adjoint of `g^*_C`. The model is 1-categorical
and `Cat`-valued, with no DG or continuity structure. The coherence of `push` in `g` is not
carried: it is derived, by conjugating the unit and composition isomorphisms of `sections` along
`adj`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
structure PushforwardSystem (𝒞 : Type u) [Category.{v} 𝒞] where
  /-- `X ↦ Γ(X, C)`, `g ↦ g_{C,*}^R`. -/
  sections : LocallyDiscrete 𝒞ᵒᵖ ⥤ᵖ Cat.{v', u'}
  /-- The pushforward `g_{C,*} : Γ(X, C) ⥤ Γ(X', C)`. -/
  push {X X' : 𝒞} (g : X ⟶ X') : sections.obj ⟨op X⟩ ⥤ sections.obj ⟨op X'⟩
  /-- `g_{C,*} ⊣ g_{C,*}^R`. -/
  adj {X X' : 𝒞} (g : X ⟶ X') : push g ⊣ (sections.map g.op.toLoc).toFunctor

namespace PushforwardSystem

variable {𝒞 : Type u} [Category.{v} 𝒞] (P : PushforwardSystem.{v, u, v', u'} 𝒞) {U Y : 𝒞}
  (u : U ⟶ Y)

/-- `co-Γ_U(Y, C) = |Γ(U•/Y, C)_*|`, the realization of the simplicial category of the
pushforwards `(f^α)_{C,*}` along the Čech nerve of the cover `u : U ⟶ Y`, as the limit of their
right adjoints: descent data along `u` for `g ↦ g_{C,*}^R`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.1–6.2.2.
Catalogue: rt-con-co-functor-via-ech-cover. -/
abbrev coSections : Type _ :=
  P.sections.DescentData fun _ : Unit => u

/-- The comparison functor (6.3)/(6.4) `co-Γ_U(Y, C) = |Γ(U•/Y, C)_*| ⥤ Γ(Y, C)`, induced by the
pushforwards along `U^{n+1}/Y → Y`: the left adjoint of the functor pulling back along the cover
by the `g_{C,*}^R`. For `C = QCoh_{/Y}` it is `|QCoh(U•/Y)_*| ⥤ QCoh(Y)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.2.5.
Catalogue: rt-con-comparison-functor-qcoh-qcoh. -/
noncomputable def coSectionsComparison
    [(P.sections.toDescentData fun _ : Unit => u).IsRightAdjoint] :
    P.sections.DescentData (fun _ : Unit => u) ⥤ P.sections.obj ⟨op Y⟩ :=
  (P.sections.toDescentData fun _ : Unit => u).leftAdjoint

end PushforwardSystem

end CategoryTheory

namespace AlgebraicGeometry.SheafCategories.ProperPushforward

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  {S : SheafCategories.{w} C V μ} [HasTerminal C]

/-- The global sections functor `Γ^IndCoh(Y, -) : IndCoh(Y) → IndCoh(pt)`, the pushforward
`f^IndCoh_*` along the projection `f : Y → pt` to the terminal object, on the library's `IndCoh^!`
carriers `S.indCoh`. It is GLC II's functor on `IndCoh*(Y)`, taken here for `Y` of finite type,
where `IndCoh*(Y) ≃ IndCoh^!(Y)`; ind-affine ind-schemes of infinite type are not covered.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §A.5.8.
Catalogue: rt-def-global-sections-functor. -/
noncomputable def globalSections (P : S.ProperPushforward) (Y : C) :
    (S.indCoh (op Y)).carrier ⟶ (S.indCoh (op (⊤_ C))).carrier :=
  P.push (terminal.from Y)

end AlgebraicGeometry.SheafCategories.ProperPushforward
