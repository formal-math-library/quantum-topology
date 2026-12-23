/-
Bicategories whose composites are presented and not chosen.
-/
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Anabicategories

In many examples the composite of two morphisms is determined by a universal property, up to
isomorphism. An *anabicategory* in the sense of Makkai has, instead of a composition, a type of
presentations of a morphism as the composite of two others. A choice of composites makes it a
bicategory.

## Main definitions

* `CategoryTheory.Anabicategory B`: an anabicategory with objects `B`.
* `CategoryTheory.Anabicategory.Object T`: the bicategory that chosen composites make of it.
-/

universe w v u t

namespace CategoryTheory

set_option linter.checkUnivs false in
/-- An *anabicategory* with objects `B`: categories of morphisms, and for composable morphisms `f`
and `g` a type of presentations of a third morphism as their composite. Composites exist, and
2-morphisms induce 2-morphisms on them. -/
structure Anabicategory (B : Type t) where
  /-- The morphisms from one object to another. -/
  Hom : B → B → Type u
  [category : ∀ a b, Category.{v} (Hom a b)]
  /-- The presentations of a morphism as a composite. -/
  Composite {a b c : B} : Hom a b → Hom b c → Hom a c → Type w
  exists_composite {a b c : B} (f : Hom a b) (g : Hom b c) : ∃ h, Nonempty (Composite f g h)
  /-- The 2-morphism of composites that two 2-morphisms induce. -/
  map {a b c : B} {f f' : Hom a b} {g g' : Hom b c} {h h' : Hom a c} :
    Composite f g h → Composite f' g' h' → (f ⟶ f') → (g ⟶ g') → (h ⟶ h')
  map_id {a b c : B} {f : Hom a b} {g : Hom b c} {h : Hom a c} (p : Composite f g h) :
    map p p (𝟙 f) (𝟙 g) = 𝟙 h
  map_comp {a b c : B} {f f' f'' : Hom a b} {g g' g'' : Hom b c} {h h' h'' : Hom a c}
    (p : Composite f g h) (p' : Composite f' g' h') (p'' : Composite f'' g'' h'') (φ : f ⟶ f')
    (ψ : g ⟶ g') (φ' : f' ⟶ f'') (ψ' : g' ⟶ g'') :
      map p p' φ ψ ≫ map p' p'' φ' ψ' = map p p'' (φ ≫ φ') (ψ ≫ ψ')
  /-- The identities. -/
  one (a : B) : Hom a a
  /-- A morphism is the composite of an identity with it. -/
  leftUnit {a b : B} (f : Hom a b) : Composite (one a) f f
  /-- A morphism is its composite with an identity. -/
  rightUnit {a b : B} (f : Hom a b) : Composite f (one b) f
  map_leftUnit {a b : B} {f f' : Hom a b} (φ : f ⟶ f') :
    map (leftUnit f) (leftUnit f') (𝟙 _) φ = φ
  map_rightUnit {a b : B} {f f' : Hom a b} (φ : f ⟶ f') :
    map (rightUnit f) (rightUnit f') φ (𝟙 _) = φ
  /-- Two composites of three morphisms are isomorphic. -/
  assoc {a b c d : B} {f : Hom a b} {g : Hom b c} {h : Hom c d} {fg : Hom a c} {gh : Hom b d}
    {x y : Hom a d} :
      Composite f g fg → Composite fg h x → Composite g h gh → Composite f gh y → (x ≅ y)
  assoc_naturality {a b c d : B} {f f' : Hom a b} {g g' : Hom b c} {h h' : Hom c d}
    {fg fg' : Hom a c} {gh gh' : Hom b d} {x x' y y' : Hom a d} (p : Composite f g fg)
    (q : Composite fg h x) (r : Composite g h gh) (s : Composite f gh y) (p' : Composite f' g' fg')
    (q' : Composite fg' h' x') (r' : Composite g' h' gh') (s' : Composite f' gh' y') (φ : f ⟶ f')
    (ψ : g ⟶ g') (χ : h ⟶ h') : map q q' (map p p' φ ψ) χ ≫ (assoc p' q' r' s').hom =
      (assoc p q r s).hom ≫ map s s' φ (map r r' ψ χ)
  assoc_unit {a b c : B} {f : Hom a b} {g : Hom b c} {x y : Hom a c} (q : Composite f g x)
    (s : Composite f g y) : (assoc (rightUnit f) q (leftUnit g) s).hom = map q s (𝟙 f) (𝟙 g)
  pentagon {a b c d e : B} {f : Hom a b} {g : Hom b c} {h : Hom c d} {k : Hom d e} {fg : Hom a c}
    {gh : Hom b d} {hk : Hom c e} {x y : Hom a d} {u s : Hom b e} {w o v t z : Hom a e}
    (p : Composite f g fg) (q : Composite g h gh) (r : Composite h k hk) (px : Composite fg h x)
    (py : Composite f gh y) (pu : Composite gh k u) (ps : Composite g hk s) (pw : Composite x k w)
    (po : Composite fg hk o) (pv : Composite y k v) (pt : Composite f u t) (pz : Composite f s z) :
      map pw pv (assoc p px q py).hom (𝟙 k) ≫ (assoc py pv pu pt).hom ≫
          map pt pz (𝟙 f) (assoc q pu r ps).hom =
        (assoc px pw r po).hom ≫ (assoc p po ps pz).hom

namespace Anabicategory

/-- The morphisms between two objects, with the 2-morphisms. -/
instance homCategory {B : Type t} (T : Anabicategory.{w, v, u} B) (a b : B) :
    Category.{v} (T.Hom a b) :=
  T.category a b

attribute [simp] map_id

attribute [reassoc (attr := simp)] map_comp

variable {B : Type t} (T : Anabicategory.{w, v, u} B)

variable {T} in
/-- Two presentations of composites of the same morphisms have isomorphic results. -/
@[simps]
def comparison {a b c : B} {f : T.Hom a b} {g : T.Hom b c} {h h' : T.Hom a c}
    (p : T.Composite f g h) (p' : T.Composite f g h') : h ≅ h' where
  hom := T.map p p' (𝟙 f) (𝟙 g)
  inv := T.map p' p (𝟙 f) (𝟙 g)

/-- The chosen composite of two morphisms. -/
noncomputable def comp {a b c : B} (f : T.Hom a b) (g : T.Hom b c) : T.Hom a c :=
  (T.exists_composite f g).choose

/-- The presentation of the chosen composite. -/
noncomputable def prod {a b c : B} (f : T.Hom a b) (g : T.Hom b c) :
    T.Composite f g (T.comp f g) :=
  (T.exists_composite f g).choose_spec.some

/-- The objects of an anabicategory, as those of the bicategory that chosen composites make of
it. -/
structure Object (T : Anabicategory.{w, v, u} B) where
  /-- The object. -/
  as : B

/-- **A choice of composites makes an anabicategory a bicategory.** -/
noncomputable instance : Bicategory T.Object where
  Hom a b := T.Hom a.as b.as
  id a := T.one a.as
  comp f g := T.comp f g
  homCategory a b := T.category a.as b.as
  whiskerLeft f _ _ ψ := T.map (T.prod _ _) (T.prod _ _) (𝟙 f) ψ
  whiskerRight φ g := T.map (T.prod _ _) (T.prod _ _) φ (𝟙 g)
  associator f g h := T.assoc (T.prod f g) (T.prod _ h) (T.prod g h) (T.prod f _)
  leftUnitor f := comparison (T.prod _ f) (T.leftUnit f)
  rightUnitor f := comparison (T.prod f _) (T.rightUnit f)
  whiskerLeft_id _ _ := T.map_id _
  whiskerLeft_comp _ _ _ _ _ _ := by simp
  id_whiskerLeft {_ _ f f'} ψ := by
    have h : T.map (T.prod _ f) (T.leftUnit f) (𝟙 _) (𝟙 _) ≫ T.map (T.leftUnit f) (T.leftUnit f')
        (𝟙 _) ψ ≫ T.map (T.leftUnit f') (T.prod _ f') (𝟙 _) (𝟙 _) =
          T.map (T.prod _ f) (T.prod _ f') (𝟙 _) ψ := by simp
    rw [T.map_leftUnit] at h
    exact h.symm
  comp_whiskerLeft f g h h' ψ := by
    have e := T.assoc_naturality (T.prod f g) (T.prod _ h) (T.prod g h) (T.prod f _) (T.prod f g)
      (T.prod _ h') (T.prod g h') (T.prod f _) (𝟙 f) (𝟙 g) ψ
    rw [T.map_id, ← Iso.eq_comp_inv, Category.assoc] at e
    exact e
  id_whiskerRight _ _ := T.map_id _
  comp_whiskerRight _ _ _ := by simp
  whiskerRight_id {_ _ f f'} φ := by
    have h : T.map (T.prod f _) (T.rightUnit f) (𝟙 _) (𝟙 _) ≫ T.map (T.rightUnit f) (T.rightUnit f')
        φ (𝟙 _) ≫ T.map (T.rightUnit f') (T.prod f' _) (𝟙 _) (𝟙 _) =
          T.map (T.prod f _) (T.prod f' _) φ (𝟙 _) := by simp
    rw [T.map_rightUnit] at h
    exact h.symm
  whiskerRight_comp {_ _ _ _ f f'} φ g h := by
    have e := T.assoc_naturality (T.prod f g) (T.prod _ h) (T.prod g h) (T.prod f _) (T.prod f' g)
      (T.prod _ h) (T.prod g h) (T.prod f' _) φ (𝟙 g) (𝟙 h)
    rw [T.map_id, ← Iso.inv_comp_eq] at e
    exact e.symm
  whisker_assoc f g g' ψ h := by
    have e := T.assoc_naturality (T.prod f g) (T.prod _ h) (T.prod g h) (T.prod f _) (T.prod f g')
      (T.prod _ h) (T.prod g' h) (T.prod f _) (𝟙 f) ψ (𝟙 h)
    rw [← Iso.eq_comp_inv, Category.assoc] at e
    exact e
  whisker_exchange _ _ := by simp
  pentagon f g h k := T.pentagon ..
  triangle f g := by
    have e := T.assoc_naturality (T.prod f _) (T.prod _ g) (T.prod _ g) (T.prod f _)
      (T.rightUnit f) (T.prod f g) (T.leftUnit g) (T.prod f g) (𝟙 f) (𝟙 _) (𝟙 g)
    rw [T.assoc_unit, T.map_id, Category.comp_id] at e
    exact e.symm

end Anabicategory

end CategoryTheory
