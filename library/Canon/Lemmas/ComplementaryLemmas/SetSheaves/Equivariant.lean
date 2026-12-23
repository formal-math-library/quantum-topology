import Canon.CategoryTheory.Monoidal.BalancedQuotient.Functor
import Canon.Lemmas.ComplementaryLemmas.SetSheaves.Values

/-!
# Equivariant families of modules

Let `K` be a functor of groups acting on a functor `Y` of sets. An equivariant sheaf on `Y`, for the
families of modules over the value `Y(j)`, is a family `A` with maps `A(y) → A(g y)` for the
elements `g` of the group `K(j)`, compatible with products.

## Main definitions

* `ComplementaryLemmas.SetSheaves.stalkMap`: the maps `A(y) → A(g y)`.
* `ComplementaryLemmas.SetSheaves.ofInvariant`: the equivariant family `y ↦ A(f y)` of an invariant
  function `f`.
-/

universe u v u₁

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj

namespace ComplementaryLemmas.SetSheaves

open ModuleFamilies ShriekSheafFormalism Pseudofunctor.LocallyDiscreteOpToCat

attribute [local instance] objAction

variable {k : Type u} [CommRing k] {J : Type u₁} [Category.{v} J] {j : J}

variable (k j) in
/-- The families of modules over the values `X(j)` as a pseudofunctor. -/
abbrev familyFunctor : Pseudofunctor (LocallyDiscrete (J ⥤ Type u)ᵒᵖ) Cat.{u + 1, u + 1} :=
  (IsCoherent.coherentPullback (F := valueFormalism k j)).pseudofunctor

/-- The stalk of a family of modules over `X(j)`. -/
abbrev stalkAt {X : J ⥤ Type u} (M : (valueFormalism k j).D X) (x : X.obj j) : LargeModule k :=
  (show X.obj j → LargeModule k from M) x

/-- The inverse image of a map of families is its composition with the map of sets. -/
theorem pullHom_apply {X₁ X₂ T T' : J ⥤ Type u} {M₁ : (valueFormalism k j).D X₁}
    {M₂ : (valueFormalism k j).D X₂} {f₁ : T ⟶ X₁} {f₂ : T ⟶ X₂}
    (φ : (((familyFunctor k j).map f₁.op.toLoc).toFunctor.obj M₁ :
      (familyFunctor k j).obj (.mk (op T))) ⟶
        ((familyFunctor k j).map f₂.op.toLoc).toFunctor.obj M₂) (g : T' ⟶ T) (t : T'.obj j) :
    pullHom φ g (g ≫ f₁) (g ≫ f₂) rfl rfl t = φ (g.app j t) := by
  have h {X : J ⥤ Type u} (f : T ⟶ X) :=
    (familyFunctor k j).mapComp'_eq_mapComp f.op.toLoc g.op.toLoc
  have e : pullHom φ g (g ≫ f₁) (g ≫ f₂) rfl rfl =
      ((familyFunctor k j).mapComp f₁.op.toLoc g.op.toLoc).hom.toNatTrans.app M₁ ≫
        ((familyFunctor k j).map g.op.toLoc).toFunctor.map φ ≫
          ((familyFunctor k j).mapComp f₂.op.toLoc g.op.toLoc).inv.toNatTrans.app M₂ := by
    rw [← h, ← h]
    rfl
  rw [e]
  let ψ : stalkAt M₁ (f₁.app j (g.app j t)) ⟶ stalkAt M₂ (f₂.app j (g.app j t)) := φ (g.app j t)
  exact (Category.id_comp (ψ ≫ 𝟙 _)).trans (Category.comp_id ψ)

variable {K : J ⥤ GrpCat.{u}} {Y : J ⥤ Type u} [ModObj (functorGrp K).X Y]
  {P : ObjectProperty ((valueFormalism k j).D Y)}
  (A B : EquivariantSheaf (valueFormalism k j) (functorGrp K).X P)

/-- The stalk `A(y)` of an equivariant family. -/
abbrev stalk (y : Y.obj j) : LargeModule k :=
  stalkAt A.obj.obj y

/-- The map of stalks `A(y) → A(g y)` by which an equivariant family lifts the action of `g`. -/
def stalkMap (g : K.obj j) (y y' : Y.obj j) (h : g • y = y') : stalk A y ⟶ stalk A y' :=
  A.obj.hom (fst (functorGrp K).X Y) (snd _ _) γ[(functorGrp K).X, Y]
    (functorHom_ext fun _ _ => rfl) (g, y) ≫ eqToHom (congrArg (stalk A) h)

/-- The lifting of the action is determined by the maps of stalks. -/
theorem hom_apply {T : J ⥤ Type u} (g : T ⟶ (functorGrp K).X) (y y' : T ⟶ Y) (h : g • y = y')
    (t : T.obj j) :
    A.obj.hom g y y' h t = stalkMap A (g.app j t) (y.app j t) (y'.app j t) (by rw [← h]; rfl) := by
  subst h
  have := A.obj.pullHom_hom (lift g y) (fst (functorGrp K).X Y) (snd _ _) γ[(functorGrp K).X, Y]
    (functorHom_ext fun _ _ => rfl) g y (g • y) (lift_fst _ _) (lift_snd _ _) rfl rfl
  rw [← this]
  exact (pullHom_apply _ _ _).trans (Category.comp_id _).symm

theorem stalkMap_comp (g h : K.obj j) (y y' y'' : Y.obj j) (hy : g • y = y') (hy' : h • y' = y'') :
    stalkMap A g y y' hy ≫ stalkMap A h y' y'' hy' =
      stalkMap A (h * g) y y'' (by rw [mul_smul, hy, hy']) := by
  subst hy hy'
  let T := ((functorGrp K).X ⊗ (functorGrp K).X) ⊗ Y
  let t : T.obj j := ((h, g), y)
  let g₀ : T ⟶ (functorGrp K).X := fst _ _ ≫ snd _ _
  let h₀ : T ⟶ (functorGrp K).X := fst _ _ ≫ fst _ _
  let y₀ : T ⟶ Y := snd _ _
  have := congrFun (A.obj.hom_comp g₀ h₀ y₀ (g₀ • y₀) (h₀ • g₀ • y₀) rfl rfl (mul_smul _ _ _)) t
  refine Eq.trans ?_ (this.trans (hom_apply A _ _ _ _ t))
  exact congrArg₂ (fun a b => a ≫ b) (hom_apply A g₀ y₀ _ rfl t).symm
    (hom_apply A h₀ (g₀ • y₀) _ rfl t).symm

theorem stalkMap_one (y y' : Y.obj j) (hy : (1 : K.obj j) • y = y') (g : K.obj j) (hg : g = 1) :
    stalkMap A g y y' (by rw [hg, hy]) = eqToHom (by rw [← hy, one_smul]) := by
  subst hg
  have h : y' = y := by rw [← hy, one_smul]
  subst h
  have := congrFun (A.obj.hom_one (𝟙 Y) (one_smul _ _)) y'
  exact (hom_apply A _ _ _ _ y').symm.trans this

theorem stalkMap_congr {g g' : K.obj j} (hg : g = g') {y z y' : Y.obj j} (hy : y = z)
    (h : g • y = y') : stalkMap A g y y' h = eqToHom (congrArg (stalk A) hy) ≫
      stalkMap A g' z y' (by rw [← hg, ← hy, h]) := by
  subst hg hy
  exact (Category.id_comp _).symm

variable {A B}

/-- The map of stalks of a morphism of equivariant families. -/
def mapStalk (φ : A ⟶ B) (y : Y.obj j) : stalk A y ⟶ stalk B y :=
  (show ∀ y, stalk A y ⟶ stalk B y from φ.hom.hom) y

/-- Morphisms of equivariant families respect the maps of stalks. -/
theorem mapStalk_stalkMap (φ : A ⟶ B) (g : K.obj j) (y y' : Y.obj j) (h : g • y = y') :
    mapStalk φ y ≫ stalkMap B g y y' h = stalkMap A g y y' h ≫ mapStalk φ y' := by
  subst h
  have := congrFun (φ.hom.comm (fst (functorGrp K).X Y) (snd _ _) γ[(functorGrp K).X, Y]
    (functorHom_ext fun _ _ => rfl)) (g, y)
  refine (congrArg (fun t => mapStalk φ y ≫ t) (Category.comp_id _)).trans (this.trans ?_)
  exact congrArg (fun t => t ≫ mapStalk φ (g • y)) (Category.comp_id _).symm

/-- The family `y ↦ A(f y)` for an invariant function `f`, with the lifting of the action by
identities. -/
def ofInvariant {I : Type*} (f : Y.obj j → I)
    (hf : ∀ (g : K.obj j) (y : Y.obj j), f (g • y) = f y) :
    (I → LargeModule k) ⥤ EquivariantSheaf (valueFormalism k j) (functorGrp K).X (Y := Y) ⊤ where
  obj A :=
    { obj :=
        { obj := fun y : Y.obj j => A (f y)
          hom _ _ _ _ h := fun _ => eqToHom (congrArg A (by subst h; exact (hf _ _).symm))
          pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
            subst_vars
            exact funext fun t => pullHom_apply _ _ t
          hom_one _ _ _ := rfl
          hom_comp _ _ _ _ _ _ _ _ _ := funext fun _ => eqToHom_trans (C := LargeModule k) _ _ }
      property := trivial }
  map φ := ObjectProperty.homMk
    { hom := fun y : Y.obj j => φ (f y)
      comm _ _ _ _ h := funext fun _ =>
        eqToHom_naturality φ (by subst h; exact (hf _ _).symm) }

end ComplementaryLemmas.SetSheaves
