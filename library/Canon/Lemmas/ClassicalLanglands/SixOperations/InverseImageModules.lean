import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorModule
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Canon.ClassicalLanglands.DModule.GermRing
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# The inverse image of sheaves of modules along a continuous map

For a continuous map `f : X ⟶ Y` and a sheaf of rings `R` on `Y`, a section over `U` of the
inverse image of an `R`-module `M` is a family of germs of `M` at the points `f x` that comes,
near every point of `U`, from a section of `M`. It is a module over `f⁻¹R`.

* `ClassicalLanglands.inverseImagePushforward`: the direct image from `f⁻¹R`-modules.
* `ClassicalLanglands.inverseImageModules`: the inverse image functor.
* `ClassicalLanglands.inverseImageDesc`: maps out of the inverse image from maps to direct images.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace ClassicalLanglands

open DerivedTensor

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})

/-- The map `R ⟶ f_* f⁻¹R`. -/
def inverseImageRingHom : R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
      (inverseImageRing f R.obj) :=
  ⟨inverseImageRingUnit f R.obj⟩

/-- The direct image of `f⁻¹R`-modules. -/
abbrev inverseImagePushforward :
    SheafOfModules.{u} (inverseImageRing f R.obj) ⥤ SheafOfModules.{u} R :=
  SheafOfModules.pushforward.{u} (inverseImageRingHom f R)

variable {R} (M : SheafOfModules.{u} R)

/-- Restriction of the sections of a module. -/
abbrev moduleSectionRestrict {V V' : Opens Y} (h : V' ≤ V) :
    M.val.obj (op V) →+ M.val.obj (op V') :=
  (M.val.presheaf.map (homOfLE h).op).hom

/-- Families of germs of a module at the images of the points of an open. -/
abbrev ModuleGerms (U : Opens X) : Type u := ∀ x : U, stalkObj M.val (f x.1)

/-- On `W` the family `s` is given by the section `m`. -/
def IsModuleGivenBy {U : Opens X} (s : ModuleGerms f M U) (W : Opens X) {V : Opens Y}
    (m : M.val.obj (op V)) : Prop :=
  ∃ (hU : W ≤ U) (hV : W ≤ (Opens.map f).obj V),
    ∀ (x : X) (hx : x ∈ W), s ⟨x, hU hx⟩ = moduleGerm M.val V (f x) (hV hx) m

variable {f M}

lemma IsModuleGivenBy.mono {U : Opens X} {s : ModuleGerms f M U} {W W' : Opens X} {V V' : Opens Y}
    {m : M.val.obj (op V)} (h : IsModuleGivenBy f M s W m) (hW : W' ≤ W) (hV : V' ≤ V)
    (hW' : W' ≤ (Opens.map f).obj V') :
    IsModuleGivenBy f M s W' (moduleSectionRestrict M hV m) := by
  obtain ⟨hU, hV₀, he⟩ := h
  exact ⟨hW.trans hU, hW', fun x hx => (he x (hW hx)).trans (moduleGerm_res hV (hW' hx) m).symm⟩

variable (f M)

/-- The sections of `f⁻¹M` on `U`. -/
def germSubmodule (U : Opens X) : Submodule (germSubring f R.obj U) (ModuleGerms f M U) where
  carrier := {s | ∀ x ∈ U, ∃ (W : Opens X) (V : Opens Y) (m : M.val.obj (op V)),
    x ∈ W ∧ IsModuleGivenBy f M s W m}
  zero_mem' x hx := ⟨U, ⊤, 0, hx, le_rfl, fun _ _ => trivial, fun y _ => (map_zero _).symm⟩
  add_mem' {s t} hs ht x hx := by
    obtain ⟨W, V, m, hxW, hm⟩ := hs x hx
    obtain ⟨W', V', m', hxW', hm'⟩ := ht x hx
    have hle : W ⊓ W' ≤ (Opens.map f).obj (V ⊓ V') := le_inf
      (inf_le_left.trans hm.2.1) (inf_le_right.trans hm'.2.1)
    refine ⟨W ⊓ W', V ⊓ V',
      moduleSectionRestrict M inf_le_left m + moduleSectionRestrict M inf_le_right m',
      ⟨hxW, hxW'⟩, inf_le_left.trans hm.1, hle, fun y hy => ?_⟩
    rw [map_add]
    exact congrArg₂ (· + ·) ((hm.mono inf_le_left inf_le_left hle).2.2 y hy)
      ((hm'.mono inf_le_right inf_le_right hle).2.2 y hy)
  smul_mem' r {s} hs x hx := by
    obtain ⟨W, V, a, hxW, ha⟩ := r.2 x hx
    obtain ⟨W', V', m, hxW', hm⟩ := hs x hx
    have hle : W ⊓ W' ≤ (Opens.map f).obj (V ⊓ V') := le_inf
      (inf_le_left.trans ha.2.1) (inf_le_right.trans hm.2.1)
    refine ⟨W ⊓ W', V ⊓ V', R.obj.map (homOfLE (inf_le_left : V ⊓ V' ≤ V)).op a •
      moduleSectionRestrict M (inf_le_right : V ⊓ V' ≤ V') m,
      ⟨hxW, hxW'⟩, inf_le_left.trans ha.1, hle, fun y hy => ?_⟩
    refine Eq.trans ?_ (moduleGerm_smul (M := M.val) (hle hy) _ _).symm
    exact congrArg₂ (· • ·) ((ha.mono inf_le_left inf_le_left hle).2.2 y hy)
      ((hm.mono inf_le_right inf_le_right hle).2.2 y hy)

/-- Restriction of families of germs of a module. -/
def moduleGermRestrict {U U' : Opens X} (h : U' ≤ U) :
    germSubmodule f M U →+ germSubmodule f M U' where
  toFun s := ⟨fun x => s.1 ⟨x.1, h x.2⟩, fun x hx => by
    obtain ⟨W, V, m, hxW, hU, hV, he⟩ := s.2 x (h hx)
    exact ⟨W ⊓ U', V, m, ⟨hxW, hx⟩, inf_le_right, inf_le_left.trans hV, fun y hy => he y hy.1⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The abelian groups of locally given families of germs of a module. -/
def moduleGermPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (germSubmodule f M U.unop)
  map i := AddCommGrpCat.ofHom (moduleGermRestrict f M i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (U : (Opens X)ᵒᵖ) :
    Module ((inverseImageRing f R.obj).obj.obj U) ((moduleGermPresheaf f M).obj U) :=
  inferInstanceAs (Module (germSubring f R.obj U.unop) (germSubmodule f M U.unop))

theorem moduleGermPresheaf_isSheaf : (moduleGermPresheaf f M).IsSheaf := by
  -- Sections are used only through their families of germs.
  obtain ⟨val, h⟩ : ∃ val : ∀ V : Opens X, (moduleGermPresheaf f M).obj (op V) → ModuleGerms f M V,
      ∀ (V V' : Opens X) (i : V' ≤ V), Function.Injective (val V) ∧
        (∀ s : ModuleGerms f M V, (∃ t, val V t = s) ↔ ∀ x ∈ V,
          ∃ (W : Opens X) (V₀ : Opens Y) (m : M.val.obj (op V₀)), x ∈ W ∧
            IsModuleGivenBy f M s W m) ∧
        ∀ t x, val V' ((moduleGermPresheaf f M).map (homOfLE i).op t) x = val V t ⟨x.1, i x.2⟩ :=
    ⟨fun _ => Subtype.val, fun V V' i => ⟨Subtype.val_injective,
      fun s => ⟨fun h => h.elim fun t ht => ht ▸ t.2, fun h => ⟨⟨s, h⟩, rfl⟩⟩, fun _ _ => rfl⟩⟩
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  choose i hi using fun x : (iSup U : Opens X) => Opens.mem_iSup.1 x.2
  have hcomp (x : (iSup U : Opens X)) (j : ι) (hj : x.1 ∈ U j) :
      val (U (i x)) (sf (i x)) ⟨x.1, hi x⟩ = val (U j) (sf j) ⟨x.1, hj⟩ :=
    ((h (U (i x)) (U (i x) ⊓ U j) inf_le_left).2.2 (sf (i x)) ⟨x.1, hi x, hj⟩).symm.trans
      ((congrArg (fun t => val (U (i x) ⊓ U j) t ⟨x.1, hi x, hj⟩) (hsf (i x) j)).trans
        ((h (U j) (U (i x) ⊓ U j) inf_le_right).2.2 (sf j) ⟨x.1, hi x, hj⟩))
  obtain ⟨t, ht⟩ := ((h (iSup U) _ le_rfl).2.1 fun x => val (U (i x)) (sf (i x)) ⟨x.1, hi x⟩).2
    fun x hx => by
      obtain ⟨W, V, m, hxW, hU, hV, he⟩ :=
        ((h (U (i ⟨x, hx⟩)) _ le_rfl).2.1 _).1 ⟨sf (i ⟨x, hx⟩), rfl⟩ x (hi ⟨x, hx⟩)
      exact ⟨W, V, m, hxW, fun y hy => le_iSup U _ (hU hy), hV,
        fun y hy => (hcomp ⟨y, _⟩ _ (hU hy)).trans (he y hy)⟩
  refine ⟨t, fun j => (h (U j) _ le_rfl).1 (funext fun x => ?_),
    fun t' ht' => (h (iSup U) _ le_rfl).1 (funext fun x => ?_)⟩
  · exact ((h (iSup U) (U j) (le_iSup U j)).2.2 t x).trans
      ((congrFun ht _).trans (hcomp ⟨x.1, _⟩ j x.2))
  · exact ((h (iSup U) (U (i x)) (le_iSup U (i x))).2.2 t' ⟨x.1, hi x⟩).symm.trans
      ((congrArg (fun t => val (U (i x)) t ⟨x.1, hi x⟩) (ht' (i x))).trans (congrFun ht x).symm)

/-- The inverse image `f⁻¹M` of a sheaf of modules. -/
def inverseImageModule : SheafOfModules.{u} (inverseImageRing f R.obj) where
  val := PresheafOfModules.ofPresheaf (R := (inverseImageRing f R.obj).obj)
    (moduleGermPresheaf f M) fun _ _ _ _ _ => rfl
  isSheaf := moduleGermPresheaf_isSheaf f M

variable {f M}

/-- Sections of an inverse image are equal when their germs are. -/
lemma inverseImageModule_ext {U : Opens X} {s t : (inverseImageModule f M).val.obj (op U)}
    (h : ∀ x, (show germSubmodule f M U from s).1 x = (show germSubmodule f M U from t).1 x) :
    s = t :=
  Subtype.ext (funext h)

variable (f M) in
/-- The family of germs of a section. -/
def moduleToGerms {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) :
    M.val.obj (op V) →+ germSubmodule f M U where
  toFun m := ⟨fun x => moduleGerm M.val V (f x.1) (h x.2) m,
    fun _ hx => ⟨U, V, m, hx, le_rfl, h, fun _ _ => rfl⟩⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' m m' := Subtype.ext (funext fun _ => map_add _ m m')

variable {M' : SheafOfModules.{u} R}

variable (f) in
/-- The inverse image of a map of modules. -/
def inverseImageMap (g : M ⟶ M') : inverseImageModule f M ⟶ inverseImageModule f M' :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun s : germSubmodule f M U.unop => (⟨fun x => (moduleStalk R.obj (f x.1)).map g.val
          (s.1 x), fun x hx => by
            obtain ⟨W, V, m, hxW, hU, hV, he⟩ := s.2 x hx
            exact ⟨W, V, g.val.app (op V) m, hxW, hU, hV, fun y hy =>
              (congrArg _ (he y hy)).trans (moduleStalk_map_germ g.val (hV hy) m)⟩⟩ :
          germSubmodule f M' U.unop))
        fun s t => Subtype.ext (funext fun _ => map_add _ _ _))
      naturality := fun _ _ _ => rfl }
    fun _ r s => Subtype.ext (funext fun x =>
      ((moduleStalk R.obj (f x.1)).map g.val).hom.map_smul (r.1 x) (s.1 x))⟩

variable (f R) in
/-- The inverse image functor of sheaves of modules. -/
def inverseImageModules : SheafOfModules.{u} R ⥤ SheafOfModules.{u} (inverseImageRing f R.obj) where
  obj M := inverseImageModule f M
  map g := inverseImageMap f g
  map_id M := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <|
    LinearMap.ext fun (s : germSubmodule f M U.unop) => Subtype.ext <| funext fun x =>
      ConcreteCategory.congr_hom ((moduleStalk R.obj (f x.1)).map_id M.val) (s.1 x)
  map_comp g g' := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext <| LinearMap.ext fun (s : germSubmodule f _ U.unop) =>
      Subtype.ext <| funext fun x =>
        ConcreteCategory.congr_hom ((moduleStalk R.obj (f x.1)).map_comp g.val g'.val) (s.1 x)

end ClassicalLanglands
