import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided
import Mathlib.CategoryTheory.Pi.Monoidal


universe w v u v₂ u₂ u₃

namespace CategoryTheory

open MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace MonoidalCategory

section Crossed

variable (k : Type w) [Field k] (G : Type u₃) [Group G] (C : Type u) [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- A **braided `G`-crossed category**: a grading of `C` by `G`, which need not be faithful, an
action of `G` by tensor autoequivalences with `g(C_h) ⊆ C_{ghg⁻¹}`, and, for `X` of degree `g`,
isomorphisms `c_{X,Y} : X ⊗ Y ≅ g(Y) ⊗ X`, natural in `X` and `Y`, respected by the action and
multiplicative in each argument up to the structure isomorphisms of the action.

See more: dgno-braided-fusion-i p.47
See more: dgno-braided-fusion-i p.48
See more: dgno-braided-fusion-i p.47
Convention: `G` is any group and `C` any `k`-linear monoidal category with finite biproducts; the source's case is `G` finite and `C` fusion. -/
structure BraidedGCrossedCategory extends GroupGrading G C, TensorAction k G C where
  component_act {g h : G} {X : C} :
    component h X → component (g * h * g⁻¹) ((action.obj ⟨g⟩).obj X)
  braiding {g : G} {X : C} (hX : component g X) (Y : C) :
    X ⊗ Y ≅ (action.obj ⟨g⟩).obj Y ⊗ X
  braiding_naturality_left {g : G} {X X' : C} (hX : component g X) (hX' : component g X')
    (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (braiding hX' Y).hom = (braiding hX Y).hom ≫ (action.obj ⟨g⟩).obj Y ◁ f
  braiding_naturality_right {g : G} {X : C} (hX : component g X) {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ f ≫ (braiding hX Y').hom = (braiding hX Y).hom ≫ (action.obj ⟨g⟩).map f ▷ X
  hexagon_right {g : G} {X : C} (hX : component g X) (Y Z : C) :
    (braiding hX (Y ⊗ Z)).hom =
      (α_ X Y Z).inv ≫ (braiding hX Y).hom ▷ Z ≫ (α_ _ X Z).hom ≫
        (action.obj ⟨g⟩).obj Y ◁ (braiding hX Z).hom ≫ (α_ _ _ X).inv ≫
          μ (action.obj ⟨g⟩).toFunctor Y Z ▷ X
  hexagon_left {g h : G} {X Y : C} (hX : component g X) (hY : component h Y) (Z : C) :
    (braiding (tensor_mem hX hY) Z).hom = (α_ X Y Z).hom ≫ X ◁ (braiding hY Z).hom ≫
      (α_ X _ Y).inv ≫ (braiding hX ((action.obj ⟨h⟩).obj Z)).hom ▷ Y ≫
        (α_ _ X Y).hom ≫ (μ action ⟨g⟩ ⟨h⟩).hom.app Z ▷ (X ⊗ Y)
  braiding_act (a : G) {g : G} {X : C} (hX : component g X) (Y : C) :
    μ (action.obj ⟨a⟩).toFunctor X Y ≫ (action.obj ⟨a⟩).map (braiding hX Y).hom =
      (braiding (component_act (g := a) hX) ((action.obj ⟨a⟩).obj Y)).hom ≫
        (μ action ⟨a * g * a⁻¹⟩ ⟨a⟩ ≫
          action.map (Discrete.eqToHom (inv_mul_cancel_right (a * g) a)) ≫
            δ action ⟨a⟩ ⟨g⟩).hom.app Y ▷ (action.obj ⟨a⟩).obj X ≫
        μ (action.obj ⟨a⟩).toFunctor ((action.obj ⟨g⟩).obj Y) X

variable {k G C}

noncomputable def Grading.toGroupGrading [Finite G] (γ : Grading C G) : GroupGrading G C where
  component := γ.component
  isClosedUnderIsomorphisms := γ.isClosedUnderIsomorphisms
  containsZero g := by
    have hZ : IsZero (⨁ fun _ : Empty => 𝟙_ C) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => isEmptyElim j)
    obtain ⟨Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct (⨁ fun _ : Empty => 𝟙_ C)
    refine ⟨⟨Y g, (IsZero.iff_id_eq_zero _).2 ?_, hY g⟩⟩
    rw [← biproduct.ι_π_self Y g, ← Category.id_comp (biproduct.π Y g), ← e.inv_hom_id,
      hZ.eq_of_src e.hom 0, comp_zero, zero_comp, comp_zero]
  hom_eq_zero := γ.hom_eq_zero
  exists_iso_biproduct X := by
    obtain ⟨Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct X
    let _ := Fintype.ofFinite G
    exact ⟨Finset.univ, fun i => Y i, fun i => hY i, ⟨e ≪≫ biproduct.whiskerEquiv (f := Y)
      (g := fun i : (Finset.univ : Finset G) => Y i)
      (Equiv.subtypeUnivEquiv Finset.mem_univ).symm fun _ => Iso.refl _⟩⟩
  tensor_mem := γ.tensor_mem

noncomputable def GCrossedBraiding.toBraidedGCrossedCategory [Finite G]
    (E : GCrossedBraiding k G C) : BraidedGCrossedCategory k G C where
  toGroupGrading := E.toGrading.toGroupGrading
  toTensorAction := E.toTensorAction
  component_act := E.component_act
  braiding := E.braiding
  braiding_naturality_left := E.braiding_naturality_left
  braiding_naturality_right := E.braiding_naturality_right
  hexagon_right := E.hexagon_right
  hexagon_left := E.hexagon_left
  braiding_act := E.braiding_act

def BraidedGCrossedCategory.halfBraiding (E : BraidedGCrossedCategory k G C) {g : G} {X : C}
    (hX : E.component g X) (Y : E.toTensorAction.Equivariantization) : X ⊗ Y.obj ⟶ Y.obj ⊗ X :=
  (E.braiding hX Y.obj).hom ≫ (Y.iso g).hom ▷ X

end Crossed

section Hull

variable (k : Type u) [Field k] (A : Type u₂) [Category.{v₂} A] [MonoidalCategory A]

def scalarAut (ι : kˣ →* Aut (𝟙_ A)) (X : A) (c : kˣ) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ (ι c).hom ≫ (ρ_ X).hom

def linearHullProperty (ι : kˣ →* Aut (𝟙_ A)) : ObjectProperty (Aᵒᵖ ⥤ FGModuleCat.{u} k) :=
  fun F => ∀ (X : A) (c : kˣ), F.map (scalarAut k A ι X c).op = (c : k) • 𝟙 _

abbrev LinearHull (ι : kˣ →* Aut (𝟙_ A)) : Type _ := (linearHullProperty k A ι).FullSubcategory

end Hull

section K3

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {G : Type u₃} [Group G]

def TensorAction.comap {H : Type u₂} [Group H] (T : TensorAction k G C) (f : H →* G) :
    TensorAction k H C where
  action := Discrete.monoidalFunctor f ⋙ T.action
  isStrong h := T.isStrong (f h)
  isLinear h := T.isLinear (f h)

variable (k G) (A : Type u) [Category.{v} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  [IsSemisimpleCategory A]

structure TwoSidedRelativeBraiding [MonoidalPreadditive A] [MonoidalLinear k A] [Finite G]
    [RigidCategory A] extends TensorAction k (G × G) A where
  E : G → A
  [simple (g : G) : Simple (E g)]
  unitIso : 𝟙_ A ≅ ⨁ E
  unit_equivariant (a b g : G) : ∃ e : (action.obj ⟨(a, b)⟩).obj (E g) ≅ E (a * g * b⁻¹),
    (action.obj ⟨(a, b)⟩).map (biproduct.ι E g ≫ unitIso.inv) =
      e.hom ≫ biproduct.ι E _ ≫ unitIso.inv ≫ ε (action.obj ⟨(a, b)⟩).toFunctor
  relBraiding (X : (toTensorAction.comap (MonoidHom.inl G G)).Equivariantization)
    (Y : (toTensorAction.comap (MonoidHom.inr G G)).Equivariantization) :
    X.obj ⊗ Y.obj ≅ Y.obj ⊗ X.obj
  relBraiding_naturality_left {X X' : (toTensorAction.comap (MonoidHom.inl G G)).Equivariantization}
    (f : X ⟶ X') (Y : (toTensorAction.comap (MonoidHom.inr G G)).Equivariantization) :
    f.1 ▷ Y.obj ≫ (relBraiding X' Y).hom = (relBraiding X Y).hom ≫ Y.obj ◁ f.1
  relBraiding_naturality_right (X : (toTensorAction.comap (MonoidHom.inl G G)).Equivariantization)
    {Y Y' : (toTensorAction.comap (MonoidHom.inr G G)).Equivariantization} (f : Y ⟶ Y') :
    X.obj ◁ f.1 ≫ (relBraiding X Y').hom = (relBraiding X Y).hom ≫ f.1 ▷ X.obj
  relBraiding_tensor_left (X X' : (toTensorAction.comap (MonoidHom.inl G G)).Equivariantization)
    (Y : (toTensorAction.comap (MonoidHom.inr G G)).Equivariantization) :
    (relBraiding (X ⊗ X') Y).hom =
    (α_ X.obj X'.obj Y.obj).hom ≫ X.obj ◁ (relBraiding X' Y).hom ≫ (α_ _ _ _).inv ≫
      (relBraiding X Y).hom ▷ X'.obj ≫ (α_ _ _ _).hom
  relBraiding_tensor_right (X : (toTensorAction.comap (MonoidHom.inl G G)).Equivariantization)
    (Y Y' : (toTensorAction.comap (MonoidHom.inr G G)).Equivariantization) :
    (relBraiding X (Y ⊗ Y')).hom =
    (α_ X.obj Y.obj Y'.obj).inv ≫ (relBraiding X Y).hom ▷ Y'.obj ≫ (α_ _ _ _).hom ≫
      Y.obj ◁ (relBraiding X Y').hom ≫ (α_ _ _ _).inv
  relBraiding_equivariant (p : G × G)
    (X X' : (toTensorAction.comap (MonoidHom.inl G G)).Equivariantization)
    (Y Y' : (toTensorAction.comap (MonoidHom.inr G G)).Equivariantization)
    (hl : ∀ g : G, (toTensorAction.comap (MonoidHom.inl G G)).action.obj ⟨g⟩ =
      action.obj ⟨(g, 1)⟩)
    (hr : ∀ g : G, (toTensorAction.comap (MonoidHom.inr G G)).action.obj ⟨g⟩ =
      action.obj ⟨(1, g)⟩)
    (φ : (action.obj ⟨p⟩).obj X.obj ≅ X'.obj) (ψ : (action.obj ⟨p⟩).obj Y.obj ≅ Y'.obj)
    (hφ : ∀ g : G, (action.obj ⟨(g, 1)⟩).map φ.hom ≫
        (eqToIso (hl g)).inv.hom.app X'.obj ≫ (X'.iso g).hom =
      (μ action ⟨(g, 1)⟩ ⟨p⟩ ≫
        action.map (Discrete.eqToHom (Prod.ext
          (by simp only [Discrete.monoidal_tensorObj_as, Prod.fst_mul, mul_assoc,
            mul_inv_cancel_left])
          (by simp only [Discrete.monoidal_tensorObj_as, Prod.snd_mul, one_mul, mul_one]))) ≫
          δ action ⟨p⟩ ⟨(p.1⁻¹ * g * p.1, 1)⟩).hom.app X.obj ≫
        (action.obj ⟨p⟩).map ((eqToIso (hl (p.1⁻¹ * g * p.1))).inv.hom.app X.obj ≫
          (X.iso (p.1⁻¹ * g * p.1)).hom) ≫ φ.hom)
    (hψ : ∀ g : G, (action.obj ⟨(1, g)⟩).map ψ.hom ≫
        (eqToIso (hr g)).inv.hom.app Y'.obj ≫ (Y'.iso g).hom =
      (μ action ⟨(1, g)⟩ ⟨p⟩ ≫
        action.map (Discrete.eqToHom (Prod.ext
          (by simp only [Discrete.monoidal_tensorObj_as, Prod.fst_mul, one_mul, mul_one])
          (by simp only [Discrete.monoidal_tensorObj_as, Prod.snd_mul, mul_assoc,
            mul_inv_cancel_left]))) ≫
          δ action ⟨p⟩ ⟨(1, p.2⁻¹ * g * p.2)⟩).hom.app Y.obj ≫
        (action.obj ⟨p⟩).map ((eqToIso (hr (p.2⁻¹ * g * p.2))).inv.hom.app Y.obj ≫
          (Y.iso (p.2⁻¹ * g * p.2)).hom) ≫ ψ.hom) :
    μ (action.obj ⟨p⟩).toFunctor X.obj Y.obj ≫ (action.obj ⟨p⟩).map (relBraiding X Y).hom =
      (φ.hom ⊗ₘ ψ.hom) ≫ (relBraiding X' Y').hom ≫ (ψ.inv ⊗ₘ φ.inv) ≫
        μ (action.obj ⟨p⟩).toFunctor Y.obj X.obj

attribute [instance] TwoSidedRelativeBraiding.simple

abbrev SheafOnFiniteSet (k : Type w) [Field k] (X : Type u₃) : Type _ := X → FGModuleCat.{w} k

variable {k G A} in
noncomputable def TwoSidedRelativeBraiding.sheafEmbedding [MonoidalPreadditive A]
    [MonoidalLinear k A] [Finite G] [RigidCategory A]
    [MonoidalLeftAction (FGModuleCat.{w} k) A]
    [∀ X : A, (actionRight (FGModuleCat.{w} k) X).Additive]
    [∀ X : A, (actionRight (FGModuleCat.{w} k) X).Linear k]
    (K : TwoSidedRelativeBraiding k G A) : SheafOnFiniteSet k G ⥤ A where
  obj F := ⨁ fun g => F g ⊙ₗ K.E g
  map f := biproduct.map fun g => f g ⊵ₗ K.E g
  map_id F := biproduct.hom_ext _ _ fun g => by
    simp only [Pi.id_apply, id_actionHomLeft, biproduct.map_π, Category.comp_id,
      Category.id_comp]
  map_comp f f' := biproduct.hom_ext _ _ fun g => by
    simp only [Pi.comp_apply, comp_actionHomLeft, biproduct.map_π, Category.assoc,
      biproduct.map_π_assoc]

end K3

end MonoidalCategory

end CategoryTheory
