import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.Basic

/-!
# Free bimodules

For algebras `A`, `B` of a monoidal category `C` and an object `X`, the object `A ⊗ (X ⊗ B)`
is an `A`-`B`-bimodule, the algebras acting by multiplication on the outer factors. It is the
free bimodule on `X`: morphisms of bimodules from it to a bimodule `M` are the morphisms from
`X` to the underlying object of `M`.

* `Bimod.free A B X`: the free bimodule on `X`.
* `Bimod.freeUnit A B X`: the inclusion `x ↦ 1 ⊗ x ⊗ 1` of `X` into the free bimodule.
* `Bimod.freeLift g`: the morphism of bimodules `a ⊗ x ⊗ b ↦ a · g x · b` out of the free
  bimodule given by `g : X ⟶ M`.
* `Bimod.freeHomEquiv A B X M`: the universal property, a bijection between the morphisms of
  bimodules from the free bimodule on `X` to `M` and the morphisms from `X` to `M`.
* `TensorCat.Bimod.exists_generators`: in a multifusion category the free bimodules on the
  simple objects are finitely many bimodules that map non-trivially to every non-zero bimodule.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B : Mon C)

/-- The free `A`-`B`-bimodule on an object `X`: the object `A ⊗ (X ⊗ B)`, on which `A` acts by
multiplication on the left factor and `B` by multiplication on the right factor. -/
def free (X : C) : Bimod A B where
  X := A.X ⊗ (X ⊗ B.X)
  actLeft := (α_ A.X A.X (X ⊗ B.X)).inv ≫ μ[A.X] ▷ (X ⊗ B.X)
  actRight := (α_ A.X (X ⊗ B.X) B.X).hom ≫ A.X ◁ ((α_ X B.X B.X).hom ≫ X ◁ μ[B.X])
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal
  left_assoc := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
    monoidal
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, associator_naturality_right_assoc,
      ← whiskerLeft_comp, MonObj.mul_one]
    monoidal
  right_assoc := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, associator_naturality_right_assoc,
      ← whiskerLeft_comp, MonObj.mul_assoc_flip]
    monoidal
  middle_assoc := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange]
    monoidal

/-- The inclusion of an object `X` into the free bimodule on it, `x ↦ 1 ⊗ x ⊗ 1`. -/
def freeUnit (X : C) : X ⟶ (free A B X).X :=
  (ρ_ X).inv ≫ X ◁ η[B.X] ≫ (λ_ (X ⊗ B.X)).inv ≫ η[A.X] ▷ (X ⊗ B.X)

variable {A B}

/-- The morphism of bimodules from the free bimodule on `X` to a bimodule `M` that extends a
morphism `g : X ⟶ M`: `a ⊗ x ⊗ b ↦ a · g x · b`. -/
def freeLift {X : C} {M : Bimod A B} (g : X ⟶ M.X) : free A B X ⟶ M where
  hom := A.X ◁ (g ▷ B.X ≫ M.actRight) ≫ M.actLeft
  left_act_hom := by
    change ((α_ A.X A.X (X ⊗ B.X)).inv ≫ μ[A.X] ▷ (X ⊗ B.X)) ≫
        A.X ◁ (g ▷ B.X ≫ M.actRight) ≫ M.actLeft =
      A.X ◁ (A.X ◁ (g ▷ B.X ≫ M.actRight) ≫ M.actLeft) ≫ M.actLeft
    rw [Category.assoc, ← whisker_exchange_assoc, M.left_assoc]
    monoidal
  right_act_hom := by
    change ((α_ A.X (X ⊗ B.X) B.X).hom ≫ A.X ◁ ((α_ X B.X B.X).hom ≫ X ◁ μ[B.X])) ≫
        A.X ◁ (g ▷ B.X ≫ M.actRight) ≫ M.actLeft =
      (A.X ◁ (g ▷ B.X ≫ M.actRight) ≫ M.actLeft) ▷ B.X ≫ M.actRight
    rw [comp_whiskerRight, Category.assoc, Category.assoc, M.middle_assoc]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_comp_assoc (A.X) (X ◁ μ[B.X]), whisker_exchange]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_comp_assoc (A.X) (M.X ◁ μ[B.X]), M.right_assoc]
    monoidal

/-- The extension of `g` to the free bimodule restricts to `g` on the generating object. -/
@[simp]
theorem freeUnit_freeLift_hom {X : C} {M : Bimod A B} (g : X ⟶ M.X) :
    freeUnit A B X ≫ (freeLift g).hom = g := by
  change ((ρ_ X).inv ≫ X ◁ η[B.X] ≫ (λ_ (X ⊗ B.X)).inv ≫ η[A.X] ▷ (X ⊗ B.X)) ≫
    A.X ◁ (g ▷ B.X ≫ M.actRight) ≫ M.actLeft = g
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, M.one_actLeft, leftUnitor_naturality, Iso.inv_hom_id_assoc,
    whisker_exchange_assoc, M.actRight_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Extending to the free bimodule is natural in the target bimodule. -/
theorem freeLift_comp {X : C} {M N : Bimod A B} (g : X ⟶ M.X) (f : M ⟶ N) :
    freeLift g ≫ f = freeLift (g ≫ f.hom) := by
  ext
  change (A.X ◁ (g ▷ B.X ≫ M.actRight) ≫ M.actLeft) ≫ f.hom =
    A.X ◁ ((g ≫ f.hom) ▷ B.X ≫ N.actRight) ≫ N.actLeft
  rw [Category.assoc, f.left_act_hom, ← whiskerLeft_comp_assoc, Category.assoc, f.right_act_hom,
    comp_whiskerRight, Category.assoc]

/-- Whiskered right unit law of an algebra `A`: `a ⊗ y ↦ a ⊗ 1 ⊗ y ↦ (a · 1) ⊗ y` is the
identity. -/
private theorem whiskerLeft_one_mul_whiskerRight (Y : C) :
    A.X ◁ ((λ_ Y).inv ≫ η[A.X] ▷ Y) ≫ (α_ A.X A.X Y).inv ≫ μ[A.X] ▷ Y = 𝟙 (A.X ⊗ Y) := by
  rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, MonObj.mul_one]
  monoidal

/-- Whiskered left unit law of an algebra `B`: `x ⊗ b ↦ x ⊗ 1 ⊗ b ↦ x ⊗ (1 · b)` is the
identity. -/
private theorem one_whiskerRight_mul_whiskerLeft (X : C) :
    ((ρ_ X).inv ≫ X ◁ η[B.X]) ▷ B.X ≫ (α_ X B.X B.X).hom ≫ X ◁ μ[B.X] = 𝟙 (X ⊗ B.X) := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp,
    MonObj.one_mul]
  monoidal

variable (A B) in
/-- The identity of the free bimodule is the extension of the inclusion of the generating
object. -/
@[simp]
theorem freeLift_freeUnit (X : C) : freeLift (freeUnit A B X) = 𝟙 (free A B X) := by
  ext
  change A.X ◁ (((ρ_ X).inv ≫ X ◁ η[B.X] ≫ (λ_ (X ⊗ B.X)).inv ≫ η[A.X] ▷ (X ⊗ B.X)) ▷ B.X ≫
      (α_ A.X (X ⊗ B.X) B.X).hom ≫ A.X ◁ ((α_ X B.X B.X).hom ≫ X ◁ μ[B.X])) ≫
    (α_ A.X A.X (X ⊗ B.X)).inv ≫ μ[A.X] ▷ (X ⊗ B.X) = 𝟙 (A.X ⊗ (X ⊗ B.X))
  have h : ((ρ_ X).inv ≫ X ◁ η[B.X] ≫ (λ_ (X ⊗ B.X)).inv ≫ η[A.X] ▷ (X ⊗ B.X)) ▷ B.X ≫
      (α_ A.X (X ⊗ B.X) B.X).hom ≫ A.X ◁ ((α_ X B.X B.X).hom ≫ X ◁ μ[B.X]) =
      (((ρ_ X).inv ≫ X ◁ η[B.X]) ▷ B.X ≫ (α_ X B.X B.X).hom ≫ X ◁ μ[B.X]) ≫
        (λ_ (X ⊗ B.X)).inv ≫ η[A.X] ▷ (X ⊗ B.X) := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange]
    monoidal
  rw [h, one_whiskerRight_mul_whiskerLeft, Category.id_comp, whiskerLeft_one_mul_whiskerRight]

variable (A B) in
/-- The universal property of the free bimodule: the morphisms of bimodules from the free
bimodule on `X` to a bimodule `M` are the morphisms from `X` to the underlying object of `M`,
by restriction along `x ↦ 1 ⊗ x ⊗ 1`. -/
def freeHomEquiv (X : C) (M : Bimod A B) : (free A B X ⟶ M) ≃ (X ⟶ M.X) where
  toFun f := freeUnit A B X ≫ f.hom
  invFun g := freeLift g
  left_inv f := (freeLift_comp (freeUnit A B X) f).symm.trans (by
    rw [freeLift_freeUnit, Category.id_comp])
  right_inv g := freeUnit_freeLift_hom g

/-- Two morphisms of bimodules out of a free bimodule that agree on the generating object are
equal. -/
theorem free_hom_ext {X : C} {M : Bimod A B} {f f' : free A B X ⟶ M}
    (h : freeUnit A B X ≫ f.hom = freeUnit A B X ≫ f'.hom) : f = f' :=
  (freeHomEquiv A B X M).injective h

end Bimod

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Finitely many bimodules (the free bimodules on the simple objects) map non-trivially to
every non-zero bimodule over two algebras of a multifusion category. -/
theorem Bimod.exists_generators [Preadditive C] [Linear k C] [IsMultifusion k C]
    [MonoidalPreadditive C] (A B : Mon C) :
    ∃ (n : ℕ) (G : Fin n → Bimod A B),
      ∀ M : Bimod A B, 𝟙 M ≠ 0 → ∃ (j : Fin n) (f : G j ⟶ M), f ≠ 0 := by
  obtain ⟨n, S, -, hS⟩ := IsMultifusion.finite_simples (k := k) (C := C)
  refine ⟨n, fun j => _root_.Bimod.free A B (S j), fun M hM => ?_⟩
  obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k M.X
  have hX : 𝟙 M.X ≠ 0 := fun h => hM (Bimod.hom_ext _ _ h)
  -- the decomposition of the underlying object has at least one simple summand
  have hm : 0 < m := by
    by_contra h0
    obtain rfl : m = 0 := by omega
    refine hX ?_
    have h1 : 𝟙 b.pt = 0 := hb.isLimit.hom_ext fun ⟨i⟩ => i.elim0
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, h1, zero_comp, comp_zero]
  have := hT ⟨0, hm⟩
  obtain ⟨j, ⟨φ⟩⟩ := hS (T ⟨0, hm⟩) (hT ⟨0, hm⟩)
  -- a non-zero morphism from a simple object of the list to the underlying object
  have hg : φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv ≠ 0 := by
    intro h
    have h2 : φ.hom ≫ (φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv) ≫ e.hom ≫ b.π ⟨0, hm⟩ = 𝟙 _ := by
      simp
    rw [h, zero_comp, comp_zero] at h2
    exact id_nonzero (T ⟨0, hm⟩) h2.symm
  -- its extension to the free bimodule is not zero: it restricts to that morphism
  refine ⟨j, _root_.Bimod.freeLift (φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv), fun h => hg ?_⟩
  rw [← _root_.Bimod.freeUnit_freeLift_hom (A := A) (B := B) (φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv), h,
    _root_.Bimod.zero_hom, comp_zero]

end TensorCat
