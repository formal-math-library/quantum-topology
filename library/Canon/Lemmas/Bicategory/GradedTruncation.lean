/-
Truncation of homogeneous 2-morphisms between images of idempotents.
-/
import Canon.Lemmas.Bicategory.GradedLowest

/-!
# Morphisms between images of idempotents, in low degrees

Let `f` and `g` be 1-morphisms of a graded bicategory with idempotent 2-endomorphisms `e` and
`e'` of degree zero. In the category of shifted 1-morphisms completed by formal finite direct
sums and images of idempotents, the morphisms from the image of `e` on `f{t}` to the image of
`e'` on `g{t'}` are the 2-morphisms `φ : f ⟶ g` of degree `t - t'` with `e ≫ φ ≫ e' = φ`
(`exists_matOfMap_eq_of_karOfIdem_hom`).

When `e' = D' ≫ y'` with `D'` homogeneous of degree `-N'`, such a `φ` is `(φ ≫ D') ≫ y'`, and
`φ ≫ D'` has the degree of `φ` lowered by `N'`: the lowest degrees of the 2-morphisms `f ⟶ g`
bound the morphisms between the images.

* `Shifted.karOfIdem_hom_eq_zero_of_vanishBelow`: there is no nonzero morphism between the
  images when the 2-morphisms `f ⟶ g` vanish in the degrees up to `t - t' - N'`.
* `Shifted.exists_karOfIdem_end_eq_smul_of_isLowest`: when `e = D ≫ y` with `D ≫ y ≫ D = D`, the
  lowest degree of the 2-endomorphisms of `f` is that of `D` and no nonzero scalar annihilates
  `e`, the endomorphisms of the image of `e` are the scalar multiples of `e`.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory Idempotents

section Single

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] {a b : B}

/-- A morphism between the objects of the idempotent completion given by two 1-morphisms with
idempotents `e` and `e'` is the matrix with one entry `φ`, a 2-morphism with
`e ≫ φ ≫ e' = φ`. -/
theorem exists_matOfMap_eq_of_karOfIdem_hom {f g : a ⟶ b} {e : f ⟶ f} {e' : g ⟶ g}
    (he : e ≫ e = e) (he' : e' ≫ e' = e') (ψ : karOfIdem f e he ⟶ karOfIdem g e' he') :
    ∃ φ : f ⟶ g, e ≫ φ ≫ e' = φ ∧ ψ.f = matOfMap φ := by
  let F : matOf f ⟶ matOf g := ψ.f
  have h1 : F = matOfMap (F PUnit.unit PUnit.unit) := by
    funext x y
    rfl
  refine ⟨F PUnit.unit PUnit.unit, ?_, h1⟩
  have h2 : matOfMap e ≫ F ≫ matOfMap e' = F := ψ.comm
  rw [h1, matOfMap_comp, matOfMap_comp] at h2
  exact congrFun (congrFun h2 PUnit.unit) PUnit.unit

/-- There is no nonzero morphism between the objects of the idempotent completion given by two
1-morphisms with idempotents `e` and `e'` when no nonzero 2-morphism `φ` has
`e ≫ φ ≫ e' = φ`. -/
theorem karOfIdem_hom_eq_zero {f g : a ⟶ b} {e : f ⟶ f} {e' : g ⟶ g}
    (he : e ≫ e = e) (he' : e' ≫ e' = e') (h : ∀ φ : f ⟶ g, e ≫ φ ≫ e' = φ → φ = 0)
    (ψ : karOfIdem f e he ⟶ karOfIdem g e' he') : ψ = 0 := by
  obtain ⟨φ, hφ, hψ⟩ := exists_matOfMap_eq_of_karOfIdem_hom he he' ψ
  refine Karoubi.hom_ext _ _ ?_
  rw [hψ, h φ hφ]
  rfl

end Single

namespace Grading

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : B}

/-- A homogeneous 2-morphism `φ : f ⟶ g` of degree `n` that absorbs `D' ≫ y'` on the right,
with `D'` homogeneous of degree `-N'`, is zero when the 2-morphisms `f ⟶ g` vanish in the
degrees up to `n - N'`: it is the composite of `φ ≫ D'`, of degree `n - N'`, with `y'`. -/
theorem eq_zero_of_comp_eq_of_vanishBelow {f g : a ⟶ b} {N' n : ℤ} {D' y' : g ⟶ g}
    (hD' : D' ∈ deg g g (-N')) (hv : VanishBelow f g (n - N' + 1)) {φ : f ⟶ g}
    (hφ : φ ∈ deg f g n) (he : φ ≫ D' ≫ y' = φ) : φ = 0 := by
  have h1 : φ ≫ D' ∈ deg f g (n - N') := mem_of_eq (by ring) (comp_mem hφ hD')
  have h2 := hv.eq_zero (by omega) h1
  rw [← he, ← Category.assoc, h2, Limits.zero_comp]

/-- Let `D` and `y` be homogeneous 2-endomorphisms of `f` of degrees `-N` and `N` with
`D ≫ y ≫ D = D`, so that `D ≫ y` is an idempotent of degree zero, and suppose that `-N` is the
lowest degree of the 2-endomorphisms of `f` and that no nonzero scalar annihilates `D ≫ y`.
Then every 2-endomorphism of `f` of degree zero that absorbs `D ≫ y` on the right is a scalar
multiple of `D ≫ y`. -/
theorem exists_smul_of_isLowest {k : Type*} [CommRing k] [∀ a b : B, Linear k (a ⟶ b)]
    {f : a ⟶ b} {N : ℤ} {D y : f ⟶ f} (hD : D ∈ deg f f (-N)) (hy : y ∈ deg f f N)
    (hDyD : D ≫ y ≫ D = D) (hL : IsLowest k f f (-N))
    (htors : ∀ r : k, r • (D ≫ y) = 0 → r = 0) {φ : f ⟶ f} (hφ : φ ∈ deg f f 0)
    (he : φ ≫ D ≫ y = φ) : ∃ r : k, φ = r • (D ≫ y) := by
  obtain ⟨ξ, hξ, hgen⟩ := hL.2
  obtain ⟨r₀, hr₀⟩ := hgen D hD
  obtain ⟨r, hr⟩ := hgen (φ ≫ D) (mem_of_eq (by ring) (comp_mem hφ hD))
  obtain ⟨c, hc⟩ := hgen (ξ ≫ y ≫ ξ) (mem_of_eq (by ring) (comp_mem hξ (comp_mem hy hξ)))
  have hee : (D ≫ y) ≫ D ≫ y = D ≫ y := by
    rw [Category.assoc, reassoc_of% hDyD]
  -- the idempotent is `r₀ • ζ` with `ζ = ξ ≫ y`, and `ζ ≫ ζ = c • ζ`
  have hζ : (ξ ≫ y) ≫ ξ ≫ y = c • (ξ ≫ y) := by
    have h0 : (ξ ≫ y) ≫ ξ ≫ y = (ξ ≫ y ≫ ξ) ≫ y := by simp only [Category.assoc]
    rw [h0, hc, Linear.smul_comp]
  have h1 : D ≫ y = r₀ • (ξ ≫ y) := by rw [hr₀, Linear.smul_comp]
  have h2 : (r₀ * c - 1) • (D ≫ y) = 0 := by
    have h3 : (D ≫ y) ≫ D ≫ y = (r₀ * c) • (D ≫ y) := by
      rw [h1, Linear.smul_comp, Linear.comp_smul, hζ, smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    rw [sub_smul, one_smul, ← h3, hee, sub_self]
  have h5 : ξ ≫ y = c • (D ≫ y) := by
    rw [h1, smul_smul, mul_comm, sub_eq_zero.1 (htors _ h2), one_smul]
  refine ⟨r * c, ?_⟩
  rw [← he, ← Category.assoc, hr, Linear.smul_comp, h5, smul_smul]

end Grading

namespace Shifted

open Grading

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : B}

/-- There is no nonzero morphism from the image of an idempotent `e` on `f{t}` to the image of
an idempotent `e' = D' ≫ y'` on `g{t'}`, with `D'` homogeneous of degree `-N'`, when the
2-morphisms `f ⟶ g` vanish in the degrees up to `t - t' - N'`. -/
theorem karOfIdem_hom_eq_zero_of_vanishBelow {f g : a ⟶ b} (t t' : ℤ) {e : f ⟶ f}
    {e' D' y' : g ⟶ g} {N' : ℤ} (he : e ≫ e = e) (hdeg : e ∈ deg f f 0) (he' : e' ≫ e' = e')
    (hdeg' : e' ∈ deg g g 0) (hD' : D' ∈ deg g g (-N')) (hDy' : e' = D' ≫ y')
    (hv : VanishBelow f g (t - t' - N' + 1))
    (ψ : karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Hom.mk f t)
        ⟨e, mem_of_eq (sub_self t).symm hdeg⟩ (Subtype.ext he) ⟶
      karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Hom.mk g t')
        ⟨e', mem_of_eq (sub_self t').symm hdeg'⟩ (Subtype.ext he')) : ψ = 0 := by
  refine karOfIdem_hom_eq_zero (B := Shifted B) _ _ (fun φ hφ => Subtype.ext ?_) ψ
  have h1 : e ≫ φ.1 ≫ e' = φ.1 := congrArg Subtype.val hφ
  have h2 : φ.1 ≫ D' ≫ y' = φ.1 := by
    rw [← hDy']
    conv_lhs => rw [← h1]
    simp only [Category.assoc, he']
    exact h1
  exact eq_zero_of_comp_eq_of_vanishBelow hD' hv φ.2 h2

/-- The endomorphisms of the image of the idempotent `e = D ≫ y` on `f{t}` are the scalar
multiples of `e`, when `D` and `y` are homogeneous of degrees `-N` and `N` with
`D ≫ y ≫ D = D`, the lowest degree of the 2-endomorphisms of `f` is `-N` and no nonzero scalar
annihilates `e`. -/
theorem exists_karOfIdem_end_eq_smul_of_isLowest {k : Type*} [CommRing k]
    [∀ a b : B, Linear k (a ⟶ b)] {f : a ⟶ b} (t : ℤ) {e D y : f ⟶ f} {N : ℤ}
    (he : e ≫ e = e) (hdeg : e ∈ deg f f 0) (hD : D ∈ deg f f (-N)) (hy : y ∈ deg f f N)
    (hDyD : D ≫ y ≫ D = D) (hDy : e = D ≫ y) (hL : IsLowest k f f (-N))
    (htors : ∀ r : k, r • e = 0 → r = 0)
    (ψ : karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Hom.mk f t)
        ⟨e, mem_of_eq (sub_self t).symm hdeg⟩ (Subtype.ext he) ⟶
      karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Hom.mk f t)
        ⟨e, mem_of_eq (sub_self t).symm hdeg⟩ (Subtype.ext he)) :
    ∃ r : k, (ψ.f PUnit.unit PUnit.unit).1 = r • e := by
  obtain ⟨φ, hφ, hψ⟩ := exists_matOfMap_eq_of_karOfIdem_hom (B := Shifted B) _ _ ψ
  have h1 : e ≫ φ.1 ≫ e = φ.1 := congrArg Subtype.val hφ
  have h2 : φ.1 ≫ D ≫ y = φ.1 := by
    rw [← hDy]
    conv_lhs => rw [← h1]
    simp only [Category.assoc, he]
    exact h1
  subst hDy
  rw [hψ]
  exact exists_smul_of_isLowest hD hy hDyD hL htors (mem_of_eq (sub_self t) φ.2) h2

end Shifted

end CategoryTheory.Bicategory
