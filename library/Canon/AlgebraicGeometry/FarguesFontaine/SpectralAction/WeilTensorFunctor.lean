import Canon.Lemmas.Links2.GroupFunctor.RestrictMonoidal
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor functors with actions of the Weil group

Let `Ĝ` be a group functor over a commutative ring `Λ` with an action of a quotient `Q` of a group
`W`, and `^LG = Ĝ ⋊ Q`.  Fargues and Scholze consider monoidal functors from the representations of
`(^LG)^I` to the objects with an action of `W^I` of a monoidal category `M`, which vary functorially
with the finite set `I` and are linear over the representations of `Q^I`.  Forgetting the actions
leaves one monoidal functor on the representations of `Ĝ`, into which all these functors restrict
along the diagonal.  So such a family is a monoidal functor `F` on the representations of `Ĝ`,
together with an action of `W^I` on `F(V)` for every representation `V` of `(^LG)^I`.  This is the
form used here.

## Main definitions

* `ComplementaryLemmas.LParameter.FinRep G`: the representations of `G` on finite projective modules.
* `ComplementaryLemmas.LParameter.WeilTensorFunctor`: monoidal functors with these actions.
* `ComplementaryLemmas.LParameter.WeilTensorFunctor.comp`: the composite with a monoidal functor.
-/

universe u

open CategoryTheory MonoidalCategory Published2.GroupFunctor

noncomputable section

namespace ComplementaryLemmas.LParameter

variable {Λ : Type u} [CommRing Λ]

/-- The representations of `G` on finite projective modules. -/
def finiteProjective (G : CommAlgCat.{u} Λ ⥤ GrpCat.{u}) : ObjectProperty (Rep G) :=
  fun V => Module.Finite Λ V ∧ Module.Projective Λ V

instance isMonoidalFiniteProjective (G : CommAlgCat.{u} Λ ⥤ GrpCat.{u}) :
    (finiteProjective G).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.Finite Λ Λ), inferInstanceAs (Module.Projective Λ Λ)⟩
  prop_tensor V V' hV hV' := by
    have := hV.1
    have := hV.2
    have := hV'.1
    have := hV'.2
    exact ⟨inferInstanceAs (Module.Finite Λ (TensorProduct Λ V V')),
      inferInstanceAs (Module.Projective Λ (TensorProduct Λ V V'))⟩

/-- The category `Rep_Λ(G)` of the representations of the group functor `G` on finite projective
`Λ`-modules. -/
abbrev FinRep (G : CommAlgCat.{u} Λ ⥤ GrpCat.{u}) : Type (u + 1) :=
  (finiteProjective G).FullSubcategory

variable {G H : CommAlgCat.{u} Λ ⥤ GrpCat.{u}}

/-- The restriction of representations along a morphism of group functors. -/
def FinRep.restrict (α : H ⟶ G) : FinRep G ⥤ FinRep H :=
  (finiteProjective H).lift ((finiteProjective G).ι ⋙ Rep.restrict α) fun V => V.property

instance monoidalRestrictFinRep (α : H ⟶ G) : (FinRep.restrict α).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (finiteProjective H).isoMk (Rep.restrictUnit α)
      μIso := fun V V' => (finiteProjective H).isoMk (Rep.restrictTensor α V.obj V'.obj)
      μIso_hom_natural_left := fun f V' => ObjectProperty.hom_ext _
        (Rep.restrictTensor_natural_left α f.hom V'.obj)
      μIso_hom_natural_right := fun V f => ObjectProperty.hom_ext _
        (Rep.restrictTensor_natural_right α V.obj f.hom)
      associativity := fun V V' V'' => ObjectProperty.hom_ext _
        (Rep.restrictTensor_assoc α V.obj V'.obj V''.obj)
      left_unitality := fun V => ObjectProperty.hom_ext _ (Rep.leftUnitor_restrict α V.obj)
      right_unitality := fun V => ObjectProperty.hom_ext _ (Rep.rightUnitor_restrict α V.obj) }

/-- The power `G^I : A ↦ G(A)^I` of a group functor. -/
def power (G : CommAlgCat.{u} Λ ⥤ GrpCat.{u}) (I : Type) : CommAlgCat.{u} Λ ⥤ GrpCat.{u} where
  obj A := GrpCat.of (I → G.obj A)
  map h := GrpCat.ofHom ((G.map h).hom.compLeft I)
  map_id A := by ext g i; simp
  map_comp f g := by ext g i; simp

/-- The action of a family of points of `G` on a representation of `G^I`. -/
def familyAct {I : Type} (V : FinRep (power G I)) (A : CommAlgCat.{u} Λ) :
    (I → G.obj A) →* Module.End A (TensorProduct Λ A V.obj) :=
  V.obj.act A

/-- The diagonal `H → G^I` of a morphism `α : H ⟶ G`: the point `g` goes to the family `α g`. -/
def diagonal (α : H ⟶ G) (I : Type) : H ⟶ power G I where
  app A := GrpCat.ofHom (MonoidHom.pi fun _ => (α.app A).hom)
  naturality _ _ h := GrpCat.hom_ext <| MonoidHom.ext fun g => funext fun _ =>
    congrArg (fun f => f.hom g) (α.naturality h)

/-- The morphism `G^J → G^I` of a map `f : I → J`: the family `g` goes to `g ∘ f`. -/
def reindex (G : CommAlgCat.{u} Λ ⥤ GrpCat.{u}) {I J : Type} (f : I → J) :
    power G J ⟶ power G I where
  app A := GrpCat.ofHom (MonoidHom.pi fun i => Pi.evalMonoidHom _ (f i))

theorem diagonal_reindex (α : H ⟶ G) {I J : Type} (f : I → J) :
    diagonal α J ≫ reindex G f = diagonal α I := rfl

variable {Ĝ LG : CommAlgCat.{u} Λ ⥤ GrpCat.{u}} {Q : Type u} [Group Q] {W : Type*} [Group W]

/-- A **tensor functor with actions of the Weil group**: a monoidal functor `F` from the
representations of `Ĝ` to a monoidal category `M` and, for every finite set `I`, an action of `W^I`
on `F(V)` for `V` in `Rep((^LG)^I)`, which restricts to the diagonal `Ĝ` through `ι`.  The action is
natural in `V`, monoidal, compatible with maps of finite sets, and linear over `Rep(Q^I)`: if the
points of `^LG` over the images of the `γ_i` in `Q` all act on `V` by one linear map `g`, then the
family `γ` acts by `F(g)`.  The usual `^LG` is `Ĝ ⋊ Q`, with its projection `q` to a quotient `π` of
`W`; here `ι`, `q` and `π` are any homomorphisms. -/
structure WeilTensorFunctor (ι : Ĝ ⟶ LG) (q : LG ⟶ (Functor.const _).obj (GrpCat.of Q)) (π : W →* Q)
    (M : Type*) [Category M] [MonoidalCategory M] where
  /-- The functor `F`. -/
  functor : FinRep Ĝ ⥤ M
  [monoidal : functor.Monoidal]
  /-- The action of `W^I` on `F(V)`, natural in the representation `V` of `(^LG)^I`. -/
  act (I : Type) [Finite I] : (I → W) →* End (FinRep.restrict (diagonal ι I) ⋙ functor)
  act_isMonoidal (I : Type) [Finite I] (γ : I → W) :
    NatTrans.IsMonoidal (F₁ := FinRep.restrict (diagonal ι I) ⋙ functor)
      (F₂ := FinRep.restrict (diagonal ι I) ⋙ functor) (act I γ)
  act_reindex {I J : Type} [Finite I] [Finite J] (f : I → J) (V : FinRep (power LG I)) (γ : J → W) :
    NatTrans.app (act J γ) ((FinRep.restrict (reindex LG f)).obj V) = NatTrans.app (act I (γ ∘ f)) V
  act_quotient (I : Type) [Finite I] (V : FinRep (power LG I)) (γ : I → W)
    (g : (FinRep.restrict (diagonal ι I)).obj V ⟶ (FinRep.restrict (diagonal ι I)).obj V)
    (hg : ∀ (A : CommAlgCat.{u} Λ) (x : I → LG.obj A), (∀ i, (q.app A).hom (x i) = π (γ i)) →
      familyAct V A x = (Rep.Hom.toLinearMap g.hom).baseChange A) :
    NatTrans.app (act I γ) V = functor.map g

namespace WeilTensorFunctor

variable {ι : Ĝ ⟶ LG} {q : LG ⟶ (Functor.const _).obj (GrpCat.of Q)} {π : W →* Q}
  {M N : Type*} [Category M] [MonoidalCategory M] [Category N] [MonoidalCategory N]

instance instMonoidalFunctor (T : WeilTensorFunctor ι q π M) : T.functor.Monoidal := T.monoidal

/-- The composite with a monoidal functor, on whose values `W^I` acts through its action on the
values of the first functor. -/
def comp (T : WeilTensorFunctor ι q π M) (F : M ⥤ N) [F.Monoidal] : WeilTensorFunctor ι q π N where
  functor := T.functor ⋙ F
  act I _ :=
    { toFun γ := Functor.whiskerRight (T.act I γ) F
      map_one' := by
        rw [map_one]
        exact Functor.whiskerRight_id' F
      map_mul' γ γ' := by
        rw [map_mul]
        exact Functor.whiskerRight_comp .. }
  act_isMonoidal I _ γ :=
    have := T.act_isMonoidal I γ
    have h := NatTrans.IsMonoidal.whiskerRight (T.act I γ) (G₁ := F)
    have hε : Functor.LaxMonoidal.ε (FinRep.restrict (diagonal ι I) ⋙ T.functor ⋙ F) =
        Functor.LaxMonoidal.ε ((FinRep.restrict (diagonal ι I) ⋙ T.functor) ⋙ F) := by
      simp only [Functor.LaxMonoidal.comp_ε, CategoryTheory.Functor.map_comp, Category.assoc]
      rfl
    have hμ (V V' : FinRep (power LG I)) :
        Functor.LaxMonoidal.μ (FinRep.restrict (diagonal ι I) ⋙ T.functor ⋙ F) V V' =
          Functor.LaxMonoidal.μ ((FinRep.restrict (diagonal ι I) ⋙ T.functor) ⋙ F) V V' := by
      simp only [Functor.LaxMonoidal.comp_μ, CategoryTheory.Functor.map_comp, Category.assoc]
      rfl
    { unit := (congrArg (· ≫ F.map ((T.act I γ : _ ⟶ _).app _)) hε).trans (h.unit.trans hε.symm)
      tensor V V' := (congrArg (· ≫ F.map ((T.act I γ : _ ⟶ _).app _)) (hμ V V')).trans
        ((h.tensor V V').trans (congrArg (_ ≫ ·) (hμ V V')).symm) }
  act_reindex f V γ := congrArg F.map (T.act_reindex f V γ)
  act_quotient I _ V γ g hg := congrArg F.map (T.act_quotient I V γ g hg)

end WeilTensorFunctor

end ComplementaryLemmas.LParameter
