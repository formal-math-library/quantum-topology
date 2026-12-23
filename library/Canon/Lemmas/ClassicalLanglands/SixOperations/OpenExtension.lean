import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Extensions of sheaves of modules from open sets

For a sheaf of rings `R` on a space `X` and an open `D`, the functor `j_* j^*` on `R`-modules is
the direct image along `W ↦ D ⊓ W` on opens: the sections of the extension over `W` are, by
definition, those over `D ⊓ W`. This gives the terms of Čech complexes of modules over any sheaf
of rings, for example the differential operators.

## Main definitions

* `ClassicalLanglands.extendFromOpen`: the functor `j_* j^*`.
* `ClassicalLanglands.extendFromOpenUnit`: the map from a module to its extension.
* `ClassicalLanglands.extendFromOpenMap`: the map to the extension from a smaller open.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} (D : Opens X)

/-- Intersecting with a fixed open. -/
def meetOpen : Opens X ⥤ Opens X :=
  Monotone.functor (f := fun W : Opens X ↦ D ⊓ W) fun _ _ h ↦ inf_le_inf_left D h

@[simp]
lemma meetOpen_obj (W : Opens X) : (meetOpen D).obj W = D ⊓ W := rfl

/-- Intersecting with an open is restriction to it followed by taking images. -/
def meetOpenIso : Opens.map D.inclusion' ⋙ D.isOpenEmbedding.isOpenMap.functor ≅ meetOpen D :=
  NatIso.ofComponents (fun W ↦ eqToIso (TopologicalSpace.Opens.functor_map_eq_inf D W ▸ inf_comm _ _))
    fun _ ↦ Subsingleton.elim _ _

instance : (meetOpen D).IsContinuous (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology X) :=
  have : D.isOpenEmbedding.isOpenMap.functor.IsContinuous
      (Opens.grothendieckTopology _) (Opens.grothendieckTopology X) :=
    D.isOpenEmbedding.functor_isContinuous
  Functor.isContinuous_comp' (meetOpenIso D) _ (Opens.grothendieckTopology _) _

variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The restriction maps `R(W) → R(D ⊓ W)`. -/
def meetRing : R ⟶ ((meetOpen D).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology X)).obj R :=
  ⟨{ app := fun W ↦ R.obj.map (homOfLE (inf_le_right : D ⊓ W.unop ≤ W.unop)).op
     naturality := fun V W i ↦ by
       change R.obj.map i ≫ R.obj.map _ = R.obj.map _ ≫ R.obj.map _
       exact (R.obj.map_comp _ _).symm.trans
        ((congrArg R.obj.map (Subsingleton.elim _ _)).trans (R.obj.map_comp _ _)) }⟩

/-- The extension from an open of the restriction to it: `j_* j^*`. -/
def extendFromOpen : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R :=
  SheafOfModules.pushforward.{u} (meetRing D R)

instance : (extendFromOpen D R).Additive where
  map_add := rfl

variable {D R} {M : SheafOfModules.{u} R}

/-- A family of additive maps on sections that commute with restriction and are linear gives a
map of sheaves of modules. -/
def homOfApp {N : SheafOfModules.{u} R} (φ : ∀ W : Opens X, M.val.obj (op W) →+ N.val.obj (op W))
    (hres : ∀ {W V : Opens X} (h : V ≤ W) (x : M.val.obj (op W)),
      φ V (M.val.map (homOfLE h).op x) = N.val.map (homOfLE h).op (φ W x))
    (hsmul : ∀ (W : Opens X) (r : R.obj.obj (op W)) (x : M.val.obj (op W)),
      φ W (r • x) = r • φ W x) : M ⟶ N :=
  ⟨PresheafOfModules.homMk
    { app := fun W ↦ AddCommGrpCat.ofHom (φ W.unop)
      naturality := fun _ _ i ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ hres i.unop.le x) }
    fun W ↦ hsmul W.unop⟩

/-- Restriction between sections of one module, as an additive map. -/
def resHom (M : SheafOfModules.{u} R) {V W : Opens X} (h : V ≤ W) :
    M.val.obj (op W) →+ M.val.obj (op V) :=
  AddMonoidHom.mk' (fun x ↦ M.val.map (homOfLE h).op x) fun _ _ ↦ map_add _ _ _

lemma resHom_resHom (M : SheafOfModules.{u} R) {U V W : Opens X} (h : U ≤ V) (h' : V ≤ W)
    (x : M.val.obj (op W)) : resHom M h (resHom M h' x) = resHom M (h.trans h') x :=
  (M.val.map_comp_apply (homOfLE h').op (homOfLE h).op x).symm

lemma resHom_smul (M : SheafOfModules.{u} R) {V W : Opens X} (h : V ≤ W) (r : R.obj.obj (op W))
    (x : M.val.obj (op W)) :
    resHom M h (r • x) = R.obj.map (homOfLE h).op r • resHom M h x :=
  M.val.map_smul (homOfLE h).op r x

variable (D R) in
/-- The map from a module to its extension from `D`. -/
def extendFromOpenUnit : 𝟭 (SheafOfModules.{u} R) ⟶ extendFromOpen D R where
  app M := homOfApp (N := (extendFromOpen D R).obj M) (fun W ↦ resHom M (inf_le_right : D ⊓ W ≤ W))
    (fun {_ _} h x ↦ (resHom_resHom M _ h x).trans (resHom_resHom M (inf_le_inf_left D h) _ x).symm)
    fun _ r x ↦ resHom_smul M _ r x
  naturality _ _ f := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W ↦
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (PresheafOfModules.naturality_apply f.val
        (homOfLE (inf_le_right : D ⊓ W.unop ≤ W.unop)).op x).symm

variable (R) in
/-- The map between extensions for `D' ≤ D`. -/
def extendFromOpenMap {D D' : Opens X} (h : D' ≤ D) : extendFromOpen D R ⟶ extendFromOpen D' R where
  app M := homOfApp (M := (extendFromOpen D R).obj M) (N := (extendFromOpen D' R).obj M)
    (fun W ↦ resHom M (inf_le_inf_right W h))
    (fun {W V} h' x ↦ (resHom_resHom M (inf_le_inf_right V h) (inf_le_inf_left D h') x).trans
      (resHom_resHom M (inf_le_inf_left D' h') (inf_le_inf_right W h) x).symm)
    fun W r x ↦ (resHom_smul M (inf_le_inf_right W h)
      (R.obj.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op r) x).trans (by
        congr 1
        exact (ConcreteCategory.congr_hom (R.obj.map_comp _ _) r).symm)
  naturality M N f := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W ↦
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (PresheafOfModules.naturality_apply f.val
        (homOfLE (inf_le_inf_right W.unop h)).op x).symm

lemma extendFromOpenMap_app_apply {D D' : Opens X} (h : D' ≤ D) (W : Opens X)
    (x : M.val.obj (op (D ⊓ W))) :
    ((extendFromOpenMap R h).app M).val.app (op W) x = resHom M (inf_le_inf_right W h) x :=
  rfl

lemma extendFromOpenUnit_app_apply (W : Opens X) (x : M.val.obj (op W)) :
    ((extendFromOpenUnit D R).app M).val.app (op W) x = resHom M (inf_le_right : D ⊓ W ≤ W) x :=
  rfl

end ClassicalLanglands
