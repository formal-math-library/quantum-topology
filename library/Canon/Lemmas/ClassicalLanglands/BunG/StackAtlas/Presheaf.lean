/-
The presheaf on schemes over a test scheme whose representability is a fibre product.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts

/-!
# Fibre products with an object as representable presheaves

For objects `x` and `t` of a category fibred in groupoids over schemes over `B`, the maps into
`x` from the restrictions of `t` form a presheaf on schemes over the base of `t`.  It is
representable exactly when `x` and `t` have a product, that is, when the fibre product of the two
maps to the stack is a scheme.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace CategoryTheory.Functor

open IsFiberedInGroupoids

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}
  [p.IsFiberedInGroupoids]

variable (p) in
/-- A scheme over the base of `t`, as a map into this base over `B`. -/
abbrev baseMap (t : 𝒳) (Y : Over (p.obj t).left) : (Over.map (p.obj t).hom).obj Y ⟶ p.obj t :=
  Over.homMk Y.hom rfl

variable (p) in
/-- The restriction of `t` to a scheme over its base. -/
abbrev baseRestrict (t : 𝒳) (Y : Over (p.obj t).left) : 𝒳 :=
  restrict p t (baseMap p t Y)

variable (p) in
/-- The map of the restriction of `t` to `t`. -/
abbrev baseRestrictMap (t : 𝒳) (Y : Over (p.obj t).left) : baseRestrict p t Y ⟶ t :=
  restrictMap p t (baseMap p t Y)

variable (p) in
/-- The identification of the base of a restriction. -/
abbrev pullBase (t : 𝒳) (Y : Over (p.obj t).left) :
    p.obj (baseRestrict p t Y) ⟶ (Over.map (p.obj t).hom).obj Y :=
  eqToHom (restrict_obj p t (baseMap p t Y))

instance isIso_pullBase_left (t : 𝒳) (Y : Over (p.obj t).left) : IsIso (pullBase p t Y).left :=
  inferInstanceAs (IsIso ((Over.forget B).map (pullBase p t Y)))

/-- The underlying map of the projection of a restriction. -/
theorem map_baseRestrictMap_left (t : 𝒳) (Y : Over (p.obj t).left) :
    (p.map (baseRestrictMap p t Y)).left = (pullBase p t Y).left ≫ Y.hom := by
  rw [map_restrictMap]
  rfl

/-- The map of restrictions of `t` given by a map over its base. -/
def trans (t : 𝒳) {Y Z : Over (p.obj t).left} (g : Y ⟶ Z) : baseRestrict p t Y ⟶ baseRestrict p t Z :=
  toRestrict (baseRestrictMap p t Y) (pullBase p t Y ≫ (Over.map (p.obj t).hom).map g) (by
    ext
    simp)

@[reassoc (attr := simp)]
theorem trans_baseRestrictMap (t : 𝒳) {Y Z : Over (p.obj t).left} (g : Y ⟶ Z) :
    trans t g ≫ baseRestrictMap p t Z = baseRestrictMap p t Y :=
  toRestrict_comp _ _ _

theorem map_trans (t : 𝒳) {Y Z : Over (p.obj t).left} (g : Y ⟶ Z) :
    p.map (trans t g) =
      (pullBase p t Y ≫ (Over.map (p.obj t).hom).map g) ≫ CategoryTheory.inv (pullBase p t Z) :=
  (map_toRestrict _ _ _).trans (by rw [inv_eqToHom])

/-- The underlying map of a map of restrictions. -/
theorem map_trans_left (t : 𝒳) {Y Z : Over (p.obj t).left} (g : Y ⟶ Z) :
    (p.map (trans t g)).left ≫ (pullBase p t Z).left = (pullBase p t Y).left ≫ g.left := by
  rw [map_trans, ← Over.comp_left, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rfl

/-- Two maps to a restriction of `t` are equal if their composites to `t` and their underlying
maps are. -/
theorem pull_hom_ext {t c : 𝒳} {Y : Over (p.obj t).left} {χ χ' : c ⟶ baseRestrict p t Y}
    (hp : (p.map χ).left ≫ (pullBase p t Y).left = (p.map χ').left ≫ (pullBase p t Y).left)
    (h : χ ≫ baseRestrictMap p t Y = χ' ≫ baseRestrictMap p t Y) : χ = χ' :=
  restrict_hom_ext ((cancel_mono (pullBase p t Y)).1 (Over.OverMorphism.ext hp)) h

/-- The underlying map of a map followed by a map of restrictions. -/
theorem map_comp_trans_left {t c : 𝒳} {Y Z : Over (p.obj t).left} (f : c ⟶ baseRestrict p t Y)
    (g : Y ⟶ Z) : (p.map (f ≫ trans t g)).left ≫ (pullBase p t Z).left =
      ((p.map f).left ≫ (pullBase p t Y).left) ≫ g.left := by
  rw [Functor.map_comp, Over.comp_left, Category.assoc, map_trans_left, ← Category.assoc]

theorem trans_id (t : 𝒳) (Y : Over (p.obj t).left) : trans t (𝟙 Y) = 𝟙 _ :=
  pull_hom_ext (by rw [map_trans_left, p.map_id]; simp) (by simp)

theorem trans_comp (t : 𝒳) {X Y Z : Over (p.obj t).left} (g : X ⟶ Y) (g' : Y ⟶ Z) :
    trans t (g ≫ g') = trans t g ≫ trans t g' :=
  pull_hom_ext (by rw [map_trans_left, Functor.map_comp, Over.comp_left, Over.comp_left,
    Category.assoc, map_trans_left, reassoc_of% map_trans_left]) (by simp)

variable (p) in
/-- **The presheaf of a fibre product**: over a scheme `Y` over the base of `t`, the maps into
`x` from the restriction of `t` to `Y`. -/
def homPresheaf (x t : 𝒳) : (Over (p.obj t).left)ᵒᵖ ⥤ Type u where
  obj Y := baseRestrict p t Y.unop ⟶ x
  map g := ↾fun φ => trans t g.unop ≫ φ
  map_id Y := by
    apply ConcreteCategory.hom_ext
    intro φ
    simp [trans_id]
  map_comp g g' := by
    apply ConcreteCategory.hom_ext
    intro φ
    simp [trans_comp]

section

variable {t c : 𝒳} (k : c ⟶ t) (Y : Over (p.obj t).left) (q : (p.obj c).left ⟶ Y.left)
  (hq : q ≫ Y.hom = (p.map k).left)

/-- The map to a restriction given by a map to `t` and a map of test schemes. -/
def toPull : c ⟶ baseRestrict p t Y :=
  toRestrict k (Over.homMk q (by simp [reassoc_of% hq])) (Over.OverMorphism.ext hq)

@[reassoc (attr := simp)]
theorem toPull_baseRestrictMap : toPull k Y q hq ≫ baseRestrictMap p t Y = k :=
  toRestrict_comp _ _ _

theorem map_toPull_left : (p.map (toPull k Y q hq)).left ≫ (pullBase p t Y).left = q := by
  rw [toPull, map_toRestrict, ← Over.comp_left, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
  rfl

theorem isIso_toPull [IsIso q] : IsIso (toPull k Y q hq) := by
  have : IsIso ((Over.forget B).map (p.map (toPull k Y q hq))) := by
    have h := map_toPull_left k Y q hq
    rw [← IsIso.eq_comp_inv] at h
    change IsIso (p.map (toPull k Y q hq)).left
    rw [h]
    infer_instance
  have := isIso_of_reflects_iso (p.map (toPull k Y q hq)) (Over.forget B)
  exact isIso_of_isIso_map (p := p) _

end

end CategoryTheory.Functor
