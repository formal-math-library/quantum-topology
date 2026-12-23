import Canon.GroupCohomology.AbelianCocycle
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Group cocycles are associators and braidings of skeletal categorical groups

Let a group `G` act on an abelian group `A`. The category `C_G(A)` has the elements of `G` for
objects and `A` for the automorphisms of each, with no other morphisms. Its objects multiply, and
`a : g ⟶ g` tensored with `b : h ⟶ h` is `a * g(b)`. This file proves that the group cocycles of the
library are exactly what the axioms of a monoidal and of a braided category ask of isomorphisms on
this category:

* `mem_mulCocyclesOf₃_iff`: the isomorphisms `ω g h m : (g ⊗ h) ⊗ m ⟶ g ⊗ (h ⊗ m)` are the
  associator of a monoidal structure exactly when `ω` is a 3-cocycle; `isMulCocycle₃B_iff` is the
  case of the trivial action.
* `unitors_eq`: the unitors are then `ω 1 1 g` inverted and `ω g 1 1`.
* `isNormalizedMulCocycle₃_iff`: they are identities exactly when the cocycle is normalized.
* `isAbelianMulCocycle₃_iff`: for an abelian group `G` with trivial action, the isomorphisms
  `c g h : g ⊗ h ⟶ h ⊗ g` are a braiding exactly when `(ω, c)` is an abelian 3-cocycle.
-/

open CategoryTheory MonoidalCategory groupCohomology

universe u v

namespace Checks.GroupCocycles

section Monoidal

variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- The objects of the category `C_G(A)`, for the action `ρ` of `G` on `A`: the elements of `G`. -/
structure SkeletalGroup (ρ : G →* MulAut A) where
  /-- The element of the group. -/
  elt : G

variable (ρ : G →* MulAut A)

/-- The morphisms of `C_G(A)`: an element of `A` is an automorphism of each object, and distinct
objects have no morphisms between them. -/
@[ext]
structure SkeletalGroup.Hom (g h : SkeletalGroup ρ) where
  /-- The element of `A`. -/
  val : A
  eq : g.elt = h.elt

instance : Category.{v} (SkeletalGroup ρ) where
  Hom := SkeletalGroup.Hom ρ
  id _ := ⟨1, rfl⟩
  comp a b := ⟨a.1 * b.1, a.2.trans b.2⟩
  id_comp a := SkeletalGroup.Hom.ext (one_mul a.1)
  comp_id a := SkeletalGroup.Hom.ext (mul_one a.1)
  assoc a b c := SkeletalGroup.Hom.ext (mul_assoc a.1 b.1 c.1)

variable {ρ} in
/-- The isomorphism of equal objects with the given element of `A`. -/
def isoOfEq {g h : SkeletalGroup ρ} (e : g.elt = h.elt) (a : A) : g ≅ h where
  hom := ⟨a, e⟩
  inv := ⟨a⁻¹, e.symm⟩
  hom_inv_id := SkeletalGroup.Hom.ext (mul_inv_cancel a)
  inv_hom_id := SkeletalGroup.Hom.ext (inv_mul_cancel a)

/-- The tensor product of `C_G(A)`, with associator `ω` and unitors `l` and `r`. No law is asked. -/
@[instance_reducible]
def tensorStruct (ω : G → G → G → A) (l r : G → A) : MonoidalCategoryStruct (SkeletalGroup ρ) where
  tensorObj g h := ⟨g.elt * h.elt⟩
  whiskerLeft g _ _ a := ⟨ρ g.elt a.1, congrArg (g.elt * ·) a.2⟩
  whiskerRight a h := ⟨a.1, congrArg (· * h.elt) a.2⟩
  tensorHom {g _ _ _} a b := ⟨a.1 * ρ g.elt b.1, congrArg₂ (· * ·) a.2 b.2⟩
  tensorUnit := ⟨1⟩
  associator g h m := isoOfEq (mul_assoc g.elt h.elt m.elt) (ω g.elt h.elt m.elt)
  leftUnitor g := isoOfEq (one_mul g.elt) (l g.elt)
  rightUnitor g := isoOfEq (mul_one g.elt) (r g.elt)

variable {ρ} {ω : G → G → G → A} {l r : G → A}

/-- `C_G(A)` with its tensor product, the associator `ω` and the unitors `l` and `r`, if `ω` is a
3-cocycle and the triangle commutes. -/
@[instance_reducible]
def monoidal (h : ω ∈ mulCocyclesOf₃ ρ) (h' : ∀ g m, ω g 1 m * ρ g (l m) = r g) :
    MonoidalCategory (SkeletalGroup ρ) where
  toMonoidalCategoryStruct := tensorStruct ρ ω l r
  tensorHom_def {g g' _ _} a b := SkeletalGroup.Hom.ext (by
    change a.1 * ρ g.elt b.1 = a.1 * ρ g'.elt b.1
    rw [a.2])
  id_tensorHom_id g m := SkeletalGroup.Hom.ext (by
    change 1 * ρ g.elt 1 = 1
    rw [map_one, one_mul])
  tensorHom_comp_tensorHom {g g' _ _ _ _} f₁ f₂ g₁ g₂ := SkeletalGroup.Hom.ext (by
    change f₁.1 * ρ g.elt f₂.1 * (g₁.1 * ρ g'.elt g₂.1) = f₁.1 * g₁.1 * ρ g.elt (f₂.1 * g₂.1)
    rw [map_mul, mul_mul_mul_comm, f₁.2])
  whiskerLeft_id g _ := SkeletalGroup.Hom.ext (map_one (ρ g.elt))
  id_whiskerRight _ _ := rfl
  associator_naturality {g₁ g₂ g₃ h₁ h₂ h₃} f₁ f₂ f₃ := SkeletalGroup.Hom.ext (by
    change f₁.1 * ρ g₁.elt f₂.1 * ρ (g₁.elt * g₂.elt) f₃.1 * ω h₁.elt h₂.elt h₃.elt =
      ω g₁.elt g₂.elt g₃.elt * (f₁.1 * ρ g₁.elt (f₂.1 * ρ g₂.elt f₃.1))
    rw [map_mul, map_mul, MulAut.mul_apply, mul_comm, mul_assoc f₁.1, f₁.2, f₂.2, f₃.2])
  leftUnitor_naturality {g h} f := SkeletalGroup.Hom.ext (by
    change ρ 1 f.1 * l h.elt = l g.elt * f.1
    rw [map_one, MulAut.one_apply, mul_comm, f.2])
  rightUnitor_naturality {g h} f := SkeletalGroup.Hom.ext (by
    change f.1 * r h.elt = r g.elt * f.1
    rw [mul_comm, f.2])
  pentagon g₁ g₂ g₃ g₄ := SkeletalGroup.Hom.ext (by
    change ω g₁.elt g₂.elt g₃.elt * (ω g₁.elt (g₂.elt * g₃.elt) g₄.elt *
      ρ g₁.elt (ω g₂.elt g₃.elt g₄.elt)) =
      ω (g₁.elt * g₂.elt) g₃.elt g₄.elt * ω g₁.elt g₂.elt (g₃.elt * g₄.elt)
    rw [h, mul_assoc])
  triangle g m := SkeletalGroup.Hom.ext (h' g.elt m.elt)

/-- The laws of a monoidal category for the associator `ω` and the unitors `l` and `r`, written out:
the pentagon and the triangle. -/
theorem exists_monoidalCategory_iff :
    (∃ M : MonoidalCategory (SkeletalGroup ρ), M.toMonoidalCategoryStruct = tensorStruct ρ ω l r) ↔
      ω ∈ mulCocyclesOf₃ ρ ∧ ∀ g m, ω g 1 m * ρ g (l m) = r g := by
  refine ⟨?_, fun h => ⟨monoidal h.1 h.2, rfl⟩⟩
  rintro ⟨M, hM⟩
  refine ⟨fun g₁ g₂ g₃ g₄ => ?_, fun g m => ?_⟩
  · have h := M.pentagon ⟨g₁⟩ ⟨g₂⟩ ⟨g₃⟩ ⟨g₄⟩
    rw [hM] at h
    have h' : ω g₁ g₂ g₃ * (ω g₁ (g₂ * g₃) g₄ * ρ g₁ (ω g₂ g₃ g₄)) =
      ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) := congrArg SkeletalGroup.Hom.val h
    rw [← h', mul_assoc]
  · have h := M.triangle ⟨g⟩ ⟨m⟩
    rw [hM] at h
    exact congrArg SkeletalGroup.Hom.val h

/-- For a 3-cocycle the triangle commutes, with the unitors `ω 1 1 g` inverted and `ω g 1 1`. -/
theorem triangle_of_mem (h : ω ∈ mulCocyclesOf₃ ρ) (g m : G) :
    ω g 1 m * ρ g (ω 1 1 m)⁻¹ = ω g 1 1 := by
  have h' := h g 1 1 m
  rw [mul_one, one_mul, mul_one, mul_right_comm] at h'
  rw [map_inv, mul_inv_eq_iff_eq_mul]
  exact mul_right_cancel h'

/-- The categorical group `C_G^ω(A)` of a 3-cocycle `ω`. -/
@[instance_reducible]
def categoricalGroup (h : ω ∈ mulCocyclesOf₃ ρ) : MonoidalCategory (SkeletalGroup ρ) :=
  monoidal (l := fun g => (ω 1 1 g)⁻¹) (r := fun g => ω g 1 1) h (triangle_of_mem h)

/-- **The 3-cocycles are the associators**: the isomorphisms `ω g h m : (g ⊗ h) ⊗ m ⟶ g ⊗ (h ⊗ m)`
of `C_G(A)` belong to a monoidal structure exactly when `ω` is a 3-cocycle. -/
theorem mem_mulCocyclesOf₃_iff :
    ω ∈ mulCocyclesOf₃ ρ ↔ ∃ (l r : G → A) (M : MonoidalCategory (SkeletalGroup ρ)),
      M.toMonoidalCategoryStruct = tensorStruct ρ ω l r :=
  ⟨fun h => ⟨_, _, categoricalGroup h, rfl⟩,
    fun ⟨_, _, h⟩ => (exists_monoidalCategory_iff.1 h).1⟩

/-- The case of coefficients on which the group acts trivially. -/
theorem isMulCocycle₃B_iff :
    IsMulCocycle₃B ω ↔ ∃ (l r : G → A) (M : MonoidalCategory (SkeletalGroup (1 : G →* MulAut A))),
      M.toMonoidalCategoryStruct = tensorStruct 1 ω l r :=
  mem_mulCocycles₃.symm.trans mem_mulCocyclesOf₃_iff

/-- The associator determines the unitors, once the unitor of the unit object is the identity. -/
theorem unitors_eq {M : MonoidalCategory (SkeletalGroup ρ)}
    (hM : M.toMonoidalCategoryStruct = tensorStruct ρ ω l r) (hl : l 1 = 1) (g : G) :
    l g = (ω 1 1 g)⁻¹ ∧ r g = ω g 1 1 := by
  obtain ⟨hω, h⟩ := exists_monoidalCategory_iff.1 ⟨M, hM⟩
  have hr : ∀ g, r g = ω g 1 1 := fun g => by
    rw [← h g 1, hl, map_one, mul_one]
  refine ⟨eq_inv_of_mul_eq_one_right ?_, hr g⟩
  have h₁ := h 1 g
  have h₂ := hω 1 1 1 1
  rw [map_one, MulAut.one_apply] at h₁ h₂
  rw [mul_one, left_eq_mul] at h₂
  rw [h₁, hr, h₂]

/-- **The normalized cocycles** are the associators of the monoidal structures whose unitors are
identities. -/
theorem isNormalizedMulCocycle₃_iff :
    IsNormalizedMulCocycle₃ ω ↔ ∃ M : MonoidalCategory (SkeletalGroup (1 : G →* MulAut A)),
      M.toMonoidalCategoryStruct = tensorStruct 1 ω 1 1 := by
  rw [exists_monoidalCategory_iff]
  refine and_congr Iff.rfl (forall₂_congr fun g m => ?_)
  rw [Pi.one_apply, Pi.one_apply, map_one, mul_one]

end Monoidal

section Braided

variable {G : Type u} {A : Type v} [CommGroup G] [CommGroup A] {ω : G → G → G → A} {c : G → G → A}

/-- **The abelian 3-cocycles are the braidings**: the isomorphisms `c g h : g ⊗ h ⟶ h ⊗ g` are a
braiding of the categorical group of `ω` exactly when `(ω, c)` is an abelian 3-cocycle. -/
theorem isAbelianMulCocycle₃_iff :
    IsAbelianMulCocycle₃ ω c ↔ ∃ (h : ω ∈ mulCocycles₃ G A)
      (B : @BraidedCategory (SkeletalGroup (1 : G →* MulAut A)) _ (categoricalGroup h)),
      ∀ x y, (B.braiding x y).hom.val = c x.elt y.elt := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    let := categoricalGroup (ρ := (1 : G →* MulAut A)) h
    refine ⟨h, {
      braiding := fun x y => isoOfEq (mul_comm x.elt y.elt) (c x.elt y.elt)
      braiding_naturality_right := fun x y z f => SkeletalGroup.Hom.ext ?_
      braiding_naturality_left := fun f z => SkeletalGroup.Hom.ext ?_
      hexagon_forward := fun x y z => SkeletalGroup.Hom.ext ?_
      hexagon_reverse := fun x y z => SkeletalGroup.Hom.ext ?_ }, fun _ _ => rfl⟩
    · change f.val * c x.elt z.elt = c x.elt y.elt * f.val
      rw [mul_comm, f.eq]
    · rename_i x y
      change f.val * c y.elt z.elt = c x.elt z.elt * f.val
      rw [mul_comm, f.eq]
    · change ω x.elt y.elt z.elt * (c x.elt (y.elt * z.elt) * ω y.elt z.elt x.elt) =
        c x.elt y.elt * (ω y.elt x.elt z.elt * c x.elt z.elt)
      have := h₁ x.elt y.elt z.elt
      convert this using 1 <;> ac_rfl
    · change (ω x.elt y.elt z.elt)⁻¹ * (c (x.elt * y.elt) z.elt * (ω z.elt x.elt y.elt)⁻¹) =
        c y.elt z.elt * ((ω x.elt z.elt y.elt)⁻¹ * c x.elt z.elt)
      have := h₂ x.elt y.elt z.elt
      convert this using 1 <;> ac_rfl
  · rintro ⟨h, B, hB⟩
    let := categoricalGroup (ρ := (1 : G →* MulAut A)) h
    refine ⟨h, fun x y z => ?_, fun x y z => ?_⟩
    · have h' : ω x y z * ((B.braiding ⟨x⟩ ⟨y * z⟩).hom.val * ω y z x) =
          (B.braiding ⟨x⟩ ⟨y⟩).hom.val * (ω y x z * (B.braiding ⟨x⟩ ⟨z⟩).hom.val) :=
        congrArg SkeletalGroup.Hom.val (B.hexagon_forward ⟨x⟩ ⟨y⟩ ⟨z⟩)
      rw [hB, hB, hB] at h'
      convert h' using 1 <;> ac_rfl
    · have h' : (ω x y z)⁻¹ * ((B.braiding ⟨x * y⟩ ⟨z⟩).hom.val * (ω z x y)⁻¹) =
          (B.braiding ⟨y⟩ ⟨z⟩).hom.val * ((ω x z y)⁻¹ * (B.braiding ⟨x⟩ ⟨z⟩).hom.val) :=
        congrArg SkeletalGroup.Hom.val (B.hexagon_reverse ⟨x⟩ ⟨y⟩ ⟨z⟩)
      rw [hB, hB, hB] at h'
      convert h' using 1 <;> ac_rfl

end Braided

end Checks.GroupCocycles
