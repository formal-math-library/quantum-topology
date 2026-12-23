import Canon.AlgebraicGeometry.Stack.Artin.ComplexPoints
import Canon.Lemmas.ComplementaryLemmas.StackPoint
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Affine schemes over an algebraic stack

An algebraic stack `[U/R]` over a field is presented by a smooth groupoid `R ⇉ U`. The affine
schemes over it that lift to the atlas, `S → U → [U/R]`, form a category: a map from `S' → [U/R]` to
`S → [U/R]` is a map `S' → S` with an isomorphism of the two maps `S' → [U/R]`, an arrow of the
groupoid over `S'`. Every affine scheme over the stack lifts to the atlas after a smooth covering,
so that this category suffices for limits over the affine schemes over the stack of functors that
have smooth descent.

## Main definitions

* `ComplementaryLemmas.AffineOver k`: the affine schemes over a field.
* `ComplementaryLemmas.AffineChart 𝒳`: the affine schemes over the stack `𝒳`, with a lift to the atlas.
* `ComplementaryLemmas.AffineChart.toAffine`: the affine scheme of a chart.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k]

variable (k) in
/-- The affine schemes over the field `k`. -/
abbrev AffineOver : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun S : Over (Spec (.of k)) => IsAffine S.left

/-- An affine chart `S → U → [U/R]` of an algebraic stack. -/
structure AffineChart (𝒳 : ArtinStack (Spec (.of k))) where
  /-- The affine scheme. -/
  scheme : AffineOver k
  /-- The map to the atlas. -/
  map : scheme.obj ⟶ ArtinStack.atlas 𝒳

namespace AffineChart

variable {𝒳 : ArtinStack (Spec (.of k))}

/-- A map of affine charts: a map of the affine schemes, and an isomorphism between the two maps to
the stack that they give. -/
@[ext]
structure Hom (S T : AffineChart 𝒳) where
  /-- The map of affine schemes. -/
  base : S.scheme ⟶ T.scheme
  /-- The isomorphism, as a point of the scheme of arrows. -/
  arrow : S.scheme.obj.left ⟶ 𝒳.arr
  source : arrow ≫ 𝒳.src = S.map.left
  target : arrow ≫ 𝒳.tgt = base.hom.left ≫ T.map.left

/-- The composite of two maps of affine charts. -/
def Hom.comp {S T V : AffineChart 𝒳} (f : Hom S T) (g : Hom T V) : Hom S V where
  base := f.base ≫ g.base
  arrow := pullback.lift (f.base.hom.left ≫ g.arrow) f.arrow
    (by rw [Category.assoc, g.source, f.target]) ≫ 𝒳.comp
  source := by rw [Category.assoc, 𝒳.comp_src, pullback.lift_snd_assoc, f.source]
  target := by
    rw [Category.assoc, 𝒳.comp_tgt, pullback.lift_fst_assoc, Category.assoc, g.target]
    exact (Category.assoc _ _ _).symm

/-- The composite of two isomorphisms pulled back along a map of schemes. -/
theorem Hom.comp_lift {S T V W : AffineChart 𝒳} (f : Hom S T) (g : Hom T V) (h : Hom V W) :
    f.base.hom.left ≫ (g.comp h).arrow =
      pullback.lift (f.base.hom.left ≫ g.base.hom.left ≫ h.arrow) (f.base.hom.left ≫ g.arrow)
        (by simp only [Category.assoc, h.source, g.target]) ≫ 𝒳.comp := by
  rw [Hom.comp, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
  · simp only [Category.assoc, pullback.lift_snd]

instance : Category (AffineChart 𝒳) where
  Hom := Hom
  id S := ⟨𝟙 _, S.map.left ≫ 𝒳.unit,
    (Category.assoc _ _ _).trans ((congrArg (S.map.left ≫ ·) 𝒳.unit_src).trans
      (Category.comp_id S.map.left)),
    (Category.assoc _ _ _).trans ((congrArg (S.map.left ≫ ·) 𝒳.unit_tgt).trans
      ((Category.comp_id S.map.left).trans (Category.id_comp S.map.left).symm))⟩
  comp := Hom.comp
  id_comp {S T} f := Hom.ext (Category.id_comp _) ((StackPoint.lift_comp_unit 𝒳
    (𝟙 S.scheme.obj.left ≫ f.arrow) (S.map.left ≫ 𝒳.unit)
      (by rw [Category.id_comp, reassoc_of% f.source]) _).trans (Category.id_comp _))
  comp_id {S T} f := Hom.ext (Category.comp_id _)
    (StackPoint.lift_unit_comp 𝒳 f.arrow (f.base.hom.left ≫ T.map.left ≫ 𝒳.unit)
      (by rw [reassoc_of% f.target]) _)
  assoc {S T V W} f g h := Hom.ext (Category.assoc _ _ _) (by
    refine (StackPoint.lift_comp_assoc 𝒳 (f.base.hom.left ≫ g.base.hom.left ≫ h.arrow)
      (f.base.hom.left ≫ g.arrow) f.arrow (by simp only [Category.assoc, h.source, g.target])
      (by rw [Category.assoc, g.source, f.target])).symm.trans ?_
    change _ = pullback.lift (f.base.hom.left ≫ (g.comp h).arrow) f.arrow _ ≫ _
    congr 1
    apply pullback.hom_ext
    · rw [pullback.lift_fst, pullback.lift_fst, f.comp_lift]
    · rw [pullback.lift_snd, pullback.lift_snd])

variable (𝒳) in
/-- The affine scheme of a chart. -/
def toAffine : AffineChart 𝒳 ⥤ AffineOver k where
  obj S := S.scheme
  map f := f.base

/-- The map of atlases of a map of presentations. -/
abbrev _root_.ComplementaryLemmas.ArtinStack.atlasMap {𝒴 : ArtinStack (Spec (.of k))} (φ : 𝒳.Hom 𝒴) :
    ArtinStack.atlas 𝒳 ⟶ ArtinStack.atlas 𝒴 :=
  Over.homMk φ.obj φ.obj_toBase

/-- The affine charts along a map of presentations. -/
def functor {𝒴 : ArtinStack (Spec (.of k))} (φ : 𝒳.Hom 𝒴) : AffineChart 𝒳 ⥤ AffineChart 𝒴 where
  obj S := ⟨S.scheme, S.map ≫ ArtinStack.atlasMap φ⟩
  map f := ⟨f.base, f.arrow ≫ φ.arr, by
      rw [Category.assoc, ← φ.src_obj, reassoc_of% f.source]; rfl, by
      rw [Category.assoc, ← φ.tgt_obj, reassoc_of% f.target]; rfl⟩
  map_id S := Hom.ext rfl (by
    change (S.map.left ≫ 𝒳.unit) ≫ φ.arr = (S.map.left ≫ φ.obj) ≫ 𝒴.unit
    rw [Category.assoc, Category.assoc, φ.unit_arr])
  map_comp {S T V} f g := Hom.ext rfl (by
    change (pullback.lift _ _ _ ≫ 𝒳.comp) ≫ φ.arr = pullback.lift _ _ _ ≫ 𝒴.comp
    rw [Category.assoc, φ.comp_arr, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc])

end AffineChart

end ComplementaryLemmas
