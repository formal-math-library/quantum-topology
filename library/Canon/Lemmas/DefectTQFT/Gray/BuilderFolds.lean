import Canon.Lemmas.DefectTQFT.Gray.BuilderTranslate
import Canon.CategoryTheory.Bicategory.Free.Quiver

/-!
# Folds over the data of a Gray category

For data `DefectTQFT.GrayData` with strictly pivotal 2-categories of morphisms, a fold
`1 ⟶ f# f` of every 1-morphism determines its opposite fold and the Z-shaped 2-morphism.  If the
folds are compatible with products, the Z of a product is the Zs of the factors up to the
exchange of the two inner folds; this is the shape of the axiom for the triangulator of a product.

## Main definitions

* `DefectTQFT.GrayData.FoldData`: pivotal structures and folds.
* `DefectTQFT.GrayData.FoldData.zorro`: the Z of a 1-morphism.

## Main results

* `DefectTQFT.GrayData.FoldData.ev_obj`, `DefectTQFT.GrayData.FoldData.zorro_id`,
  `DefectTQFT.GrayData.FoldData.zorro_obj`.
-/

universe w v u u₀

open CategoryTheory Bicategory

namespace DefectTQFT.GrayData

open Pasting

/-- Identifications of objects are equal when their sources and targets are. -/
theorem eqToHom_heq_eqToHom {C : Type*} [Category C] {x y x' y' : C} (hx : x = x') (hy : y = y')
    (h : x = y) (h' : x' = y') : HEq (eqToHom h) (eqToHom h') := by
  subst hx hy; rfl

variable {G : GrayData.{w, v, u, u₀}} {a b c : G.Obj}

/-- Right whiskerings of equal 2-morphisms by equal 1-morphisms are equal. -/
theorem rmap_heq {f₁ f₁' f₂ f₂' : G.Hom a b} (h₁ : f₁ = f₂) (h₂ : f₁' = f₂') {X₁ : f₁ ⟶ f₁'}
    {X₂ : f₂ ⟶ f₂'} (hX : HEq X₁ X₂) {g₁ g₂ : G.Hom b c} (hg : g₁ = g₂) :
    HEq (G.rmap X₁ g₁) (G.rmap X₂ g₂) := by
  subst h₁ h₂ hg
  cases hX
  rfl

/-- Left whiskerings of equal 2-morphisms by equal 1-morphisms are equal. -/
theorem lmap_heq {f₁ f₂ : G.Hom a b} (hf : f₁ = f₂) {g₁ g₁' g₂ g₂' : G.Hom b c} (h₁ : g₁ = g₂)
    (h₂ : g₁' = g₂') {Y₁ : g₁ ⟶ g₁'} {Y₂ : g₂ ⟶ g₂'} (hY : HEq Y₁ Y₂) :
    HEq (G.lmap f₁ Y₁) (G.lmap f₂ Y₂) := by
  subst hf h₁ h₂
  cases hY
  rfl

/-- Right whiskering sends an identification of 1-morphisms to one. -/
theorem rmap_eqToHom {f f' : G.Hom a b} (h : f = f') (g : G.Hom b c) :
    G.rmap (eqToHom h) g = eqToHom (congrArg (G.obj · g) h) := by
  subst h; exact G.rmap_id f g

/-- Left whiskering sends an identification of 1-morphisms to one. -/
theorem lmap_eqToHom (f : G.Hom a b) {g g' : G.Hom b c} (h : g = g') :
    G.lmap f (eqToHom h) = eqToHom (congrArg (G.obj f) h) := by
  subst h; exact G.lmap_id f g

/-- The straight 2-morphism of a 1-morphism. -/
abbrev straight (f : G.Hom a b) : G.obj f (G.id b) ⟶ G.obj (G.id a) f :=
  eqToHom ((G.obj_id f).trans (G.id_obj f).symm)

variable (G) in
set_option linter.checkUnivs false in
/-- Strictly pivotal structures commuting with the whiskerings, and folds `1 ⟶ f# f` compatible
with products. -/
structure FoldData where
  /-- The strictly pivotal structure on the 2-category of morphisms between two objects. -/
  pivotal (a b : G.Obj) : StrictPivotal (G.Hom a b)
  rmap_dual {a b c : G.Obj} {f f' : G.Hom a b} (X : f ⟶ f') (g : G.Hom b c) :
    G.rmap ((pivotal a b).dual X) g = (pivotal a c).dual (G.rmap X g)
  lmap_dual {a b c : G.Obj} (f : G.Hom a b) {g g' : G.Hom b c} (Y : g ⟶ g') :
    G.lmap f ((pivotal b c).dual Y) = (pivotal a c).dual (G.lmap f Y)
  /-- The reversal of 1-morphisms. -/
  sharp {a b : G.Obj} : G.Hom a b → G.Hom b a
  /-- The fold of a 1-morphism. -/
  fold {a b : G.Obj} (f : G.Hom a b) : G.id b ⟶ G.obj (sharp f) f
  sharp_sharp {a b : G.Obj} (f : G.Hom a b) : sharp (sharp f) = f
  sharp_id (a : G.Obj) : sharp (G.id a) = G.id a
  fold_id (a : G.Obj) : HEq (fold (G.id a)) (𝟙 (G.id a))
  sharp_obj {a b c : G.Obj} (f : G.Hom a b) (g : G.Hom b c) :
    sharp (G.obj f g) = G.obj (sharp g) (sharp f)
  fold_obj {a b c : G.Obj} (f : G.Hom a b) (g : G.Hom b c) :
    HEq (fold (G.obj f g))
      (fold g ≫ eqToHom (congrArg (G.obj (sharp g)) (G.id_obj g).symm) ≫
        G.lmap (sharp g) (G.rmap (fold f) g))

namespace FoldData

variable (D : G.FoldData)

/-- Duals of equal 2-morphisms are equal. -/
theorem dual_heq {f₁ f₁' f₂ f₂' : G.Hom a b} (h₁ : f₁ = f₂) (h₂ : f₁' = f₂') {X₁ : f₁ ⟶ f₁'}
    {X₂ : f₂ ⟶ f₂'} (hX : HEq X₁ X₂) :
    HEq ((D.pivotal a b).dual X₁) ((D.pivotal a b).dual X₂) := by
  subst h₁ h₂
  cases hX
  rfl

/-- The dual of an identification is its inverse. -/
theorem dual_eqToHom {f f' : G.Hom a b} (h : f = f') :
    (D.pivotal a b).dual (eqToHom h) = eqToHom h.symm := by
  subst h; exact (D.pivotal a b).dual_id f

/-- Folds of equal 1-morphisms are equal. -/
theorem fold_heq {f f' : G.Hom a b} (h : f = f') : HEq (D.fold f) (D.fold f') := by
  subst h; rfl

/-- The opposite fold `f f# ⟶ 1`. -/
def ev (f : G.Hom a b) : G.obj f (D.sharp f) ⟶ G.id a :=
  eqToHom (congrArg (G.obj · (D.sharp f)) (D.sharp_sharp f).symm) ≫
    (D.pivotal a a).dual (D.fold (D.sharp f))

/-- The Z of a 1-morphism: its fold, then its opposite fold. -/
def zorro (f : G.Hom a b) : G.obj f (G.id b) ⟶ G.obj (G.id a) f :=
  G.lmap f (D.fold f) ≫ eqToHom (G.obj_assoc f (D.sharp f) f).symm ≫ G.rmap (D.ev f) f

/-- The opposite fold is the dual of the fold of the reversed 1-morphism. -/
theorem ev_heq (f : G.Hom a b) : HEq (D.ev f) ((D.pivotal a a).dual (D.fold (D.sharp f))) :=
  eqToHom_comp_heq _ _

/-- The opposite fold of a product is that of the second factor inside that of the first. -/
theorem ev_obj (f : G.Hom a b) (g : G.Hom b c) :
    D.ev (G.obj f g) = eqToHom (by rw [D.sharp_obj, G.obj_assoc, G.obj_assoc]) ≫
      G.lmap f (G.rmap (D.ev g) (D.sharp f)) ≫
        eqToHom (congrArg (G.obj f) (G.id_obj (D.sharp f))) ≫ D.ev f := by
  refine eq_of_heq ((D.ev_heq _).trans (HEq.trans ?_ (eqToHom_comp_heq _ _).symm))
  have e : D.sharp (G.obj f g) = G.obj (D.sharp g) (D.sharp f) := D.sharp_obj f g
  refine (D.dual_heq rfl (by simp only [D.sharp_obj, G.obj_assoc])
    ((D.fold_heq e).trans (D.fold_obj _ _))).trans ?_
  rw [(D.pivotal a a).dual_comp, (D.pivotal a a).dual_comp, D.dual_eqToHom, Category.assoc]
  refine comp_heq (by rw [D.sharp_sharp f, D.sharp_sharp g]) (by rw [D.sharp_sharp f]) rfl ?_ ?_
  · rw [← D.lmap_dual, ← D.rmap_dual]
    exact lmap_heq (D.sharp_sharp f) (by rw [D.sharp_sharp g]) rfl
      (rmap_heq (by rw [D.sharp_sharp g]) rfl (D.ev_heq g).symm rfl)
  · exact comp_heq (by rw [D.sharp_sharp f]) (by rw [D.sharp_sharp f]) rfl
      (eqToHom_heq_eqToHom (by rw [D.sharp_sharp f]) (by rw [D.sharp_sharp f]) _ _)
      (D.ev_heq f).symm

/-- The Z of an identity is straight. -/
theorem zorro_id (a : G.Obj) : D.zorro (G.id a) = straight (G.id a) := by
  have hs : G.obj (D.sharp (G.id a)) (G.id a) = G.id a := by rw [D.sharp_id, G.id_obj]
  have hf : D.fold (G.id a) = eqToHom hs.symm :=
    eq_of_heq ((D.fold_id a).trans (by
      generalize G.obj (D.sharp (G.id a)) (G.id a) = x at hs
      subst hs; rfl))
  have he : D.ev (G.id a) = eqToHom (by simp only [D.sharp_id, G.id_obj]) := by
    have h : D.fold (D.sharp (G.id a)) = eqToHom (by rw [D.sharp_id, D.sharp_id, G.id_obj]) :=
      eq_of_heq ((D.fold_heq (D.sharp_id a)).trans (by
        rw [hf]; exact eqToHom_heq_eqToHom rfl (by simp only [D.sharp_id]) _ _))
    rw [ev, h, D.dual_eqToHom, eqToHom_trans]
  rw [zorro, hf, he, lmap_eqToHom, rmap_eqToHom, eqToHom_trans, eqToHom_trans]

/-- The Z of a product: the Z of the second factor, then that of the first, with the two inner
folds in the opposite order. -/
theorem zorro_obj (f : G.Hom a b) (g : G.Hom b c) :
    D.zorro (G.obj f g) = eqToHom (G.obj_assoc f g (G.id c)) ≫ G.lmap f (G.lmap g (D.fold g)) ≫
      eqToHom (by rw [G.obj_assoc, G.obj_assoc, G.id_obj]) ≫
      G.lmap (G.obj f (G.obj g (D.sharp g))) (G.rmap (D.fold f) g) ≫
      G.rmap (G.lmap f (D.ev g)) (G.obj (G.obj (D.sharp f) f) g) ≫
      eqToHom (by rw [G.obj_id, G.obj_assoc, G.obj_assoc]) ≫
      G.rmap (D.ev f) (G.obj f g) := by
  have hfold : D.fold (G.obj f g) = D.fold g ≫
      eqToHom (congrArg (G.obj (D.sharp g)) (G.id_obj g).symm) ≫
        G.lmap (D.sharp g) (G.rmap (D.fold f) g) ≫
          eqToHom (by rw [D.sharp_obj, G.obj_assoc, G.obj_assoc]) :=
    eq_of_heq ((D.fold_obj f g).trans (comp_heq rfl rfl
      (by rw [D.sharp_obj, G.obj_assoc, G.obj_assoc]) HEq.rfl (comp_heq rfl rfl
        (by rw [D.sharp_obj, G.obj_assoc, G.obj_assoc]) HEq.rfl (comp_eqToHom_heq _ _).symm)))
  have h₁ : G.lmap (G.obj f g) (D.fold g) = eqToHom (G.obj_assoc ..) ≫
      G.lmap f (G.lmap g (D.fold g)) ≫ eqToHom (G.obj_assoc ..).symm :=
    (conj_eqToHom_iff_heq _ _ (G.obj_assoc ..) (G.obj_assoc ..)).2 (G.lmap_lmap ..)
  have h₂ : G.lmap (G.obj f g) (G.lmap (D.sharp g) (G.rmap (D.fold f) g)) =
      eqToHom (by simp only [G.obj_assoc]) ≫
        G.lmap (G.obj f (G.obj g (D.sharp g))) (G.rmap (D.fold f) g) ≫
          eqToHom (by simp only [G.obj_assoc]) :=
    (conj_eqToHom_iff_heq _ _ (by simp only [G.obj_assoc]) (by simp only [G.obj_assoc])).2
      ((G.lmap_lmap ..).symm.trans (lmap_heq (G.obj_assoc ..) rfl rfl HEq.rfl))
  have h₃ : G.rmap (G.lmap f (G.rmap (D.ev g) (D.sharp f))) (G.obj f g) =
      eqToHom (by simp only [G.obj_assoc]) ≫
        G.rmap (G.lmap f (D.ev g)) (G.obj (G.obj (D.sharp f) f) g) ≫
          eqToHom (by simp only [G.obj_assoc]) :=
    (conj_eqToHom_iff_heq _ _ (by simp only [G.obj_assoc]) (by simp only [G.obj_assoc])).2
      ((rmap_heq (G.obj_assoc ..).symm (G.obj_assoc ..).symm (G.rmap_lmap ..).symm rfl).trans
        ((G.rmap_rmap ..).trans (rmap_heq rfl rfl HEq.rfl (G.obj_assoc ..).symm)))
  rw [zorro, hfold, D.ev_obj]
  simp [G.lmap_comp, G.rmap_comp, lmap_eqToHom, rmap_eqToHom, h₁, h₂, h₃]

end FoldData

end DefectTQFT.GrayData
