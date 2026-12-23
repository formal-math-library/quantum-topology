/-
Categories over schemes presented on affine schemes by double cosets.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Cospan
import Canon.ClassicalLanglands.AlgebraicStack
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Presentations by double cosets over affine schemes

A category over schemes over `k` is presented by a cospan of group functors when over each
`Spec A` it is, compatibly with changes of `A`, the groupoid of double cosets of the cospan.

## Main definitions

* `BunUnipotent.Cospan.Presentation`: such a presentation.
-/

noncomputable section

universe w u

open CategoryTheory Opposite AlgebraicGeometry

namespace BunUnipotent.Cospan

variable {k : Type u} [Field k]

/-- The spectrum of an algebra, over `k`. -/
abbrev affineBase (A : CommAlgCat.{u} k) : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op A)

/-- The map of spectra of a map of algebras, over `k`. -/
abbrev affineMap {A B : CommAlgCat.{u} k} (f : A ⟶ B) : affineBase B ⟶ affineBase A :=
  (algSpec (CommRingCat.of k)).map f.op

variable {𝒳 : Type w} [Category.{u} 𝒳]

/-- Objects over affine schemes are the points of `d.M` up to isomorphism, and maps over a map of
algebras `f : A ⟶ B` from `g'` to `g` are the arrows from `g'` to the image of `g`; the composite
of the arrows `q` over `f` and `q'` over `f'` is the product of the image of `q` with `q'`. -/
structure Presentation (p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))) (d : Cospan k) where
  /-- The object of a point. -/
  obj : ∀ A : CommAlgCat.{u} k, d.M.obj A → 𝒳
  /-- It lies over the spectrum. -/
  obj_base : ∀ A g, p.obj (obj A g) = affineBase A
  /-- The map of an arrow. -/
  arrow : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) {g : d.M.obj A} {g' : d.M.obj B}
    (q : d.L.obj B × d.R.obj B), d.Carries g' (d.M.map f g) q → (obj B g' ⟶ obj A g)
  /-- It lies over the map of spectra. -/
  map_arrow : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) {g : d.M.obj A} {g' : d.M.obj B}
    (q : d.L.obj B × d.R.obj B) (h : d.Carries g' (d.M.map f g) q),
    p.map (arrow f q h) = eqToHom (obj_base B g') ≫ affineMap f ≫ eqToHom (obj_base A g).symm
  /-- Arrows compose. -/
  arrow_comp : ∀ {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (f' : B ⟶ C) {g : d.M.obj A}
    {g' : d.M.obj B} {g'' : d.M.obj C} (q : d.L.obj B × d.R.obj B) (q' : d.L.obj C × d.R.obj C)
    (h : d.Carries g' (d.M.map f g) q) (h' : d.Carries g'' (d.M.map f' g') q')
    (h'' : d.Carries g'' (d.M.map (f ≫ f') g) (d.mapArrow f' q * q')),
    arrow f' q' h' ≫ arrow f q h = arrow (f ≫ f') (d.mapArrow f' q * q') h''
  /-- Different arrows give different maps. -/
  arrow_injective : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) {g : d.M.obj A} {g' : d.M.obj B}
    (q₁ q₂ : d.L.obj B × d.R.obj B) (h₁ : d.Carries g' (d.M.map f g) q₁)
    (h₂ : d.Carries g' (d.M.map f g) q₂), arrow f q₁ h₁ = arrow f q₂ h₂ → q₁ = q₂
  /-- Every map over a map of spectra comes from an arrow. -/
  exists_arrow : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) {g : d.M.obj A} {g' : d.M.obj B}
    (φ : obj B g' ⟶ obj A g),
    p.map φ = eqToHom (obj_base B g') ≫ affineMap f ≫ eqToHom (obj_base A g).symm →
      ∃ (q : d.L.obj B × d.R.obj B) (h : d.Carries g' (d.M.map f g) q), arrow f q h = φ
  /-- Every object over a spectrum comes from a point. -/
  exists_obj : ∀ (A : CommAlgCat.{u} k) (x : 𝒳) (hx : p.obj x = affineBase A),
    ∃ (g : d.M.obj A) (φ : x ⟶ obj A g), p.map φ = eqToHom (hx.trans (obj_base A g).symm)

/-- The product of arrows is an arrow. -/
theorem Carries.mul_mapArrow {d : Cospan k} {A B C : CommAlgCat.{u} k} {f : A ⟶ B} {f' : B ⟶ C}
    {g : d.M.obj A} {g' : d.M.obj B} {g'' : d.M.obj C} {q : d.L.obj B × d.R.obj B}
    {q' : d.L.obj C × d.R.obj C} (h : d.Carries g' (d.M.map f g) q)
    (h' : d.Carries g'' (d.M.map f' g') q') :
    d.Carries g'' (d.M.map (f ≫ f') g) (d.mapArrow f' q * q') := by
  have hm := h.map d f'
  rw [map_map] at hm
  unfold Carries at *
  rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, mul_assoc, h', ← mul_assoc, hm, mul_assoc]

end BunUnipotent.Cospan
