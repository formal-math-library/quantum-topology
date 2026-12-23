import Canon.CategoryTheory.Enriched.DifferentialGraded
import Mathlib.CategoryTheory.Linear.Basic

/-!
# A linear category as a differential graded category in degree zero

A category `A` that is linear over a commutative ring `k` is a differential graded category over
`k`: the complex of morphisms from `X` to `Y` is the module of morphisms of `A` in degree `0` and
zero in the other degrees, with zero differential. This file constructs it on the synonym
`DegreeZero A` of `A`, and shows that a family of morphisms `X i ⟶ S` of `A` through which
the morphisms out of `S` correspond to the families of morphisms out of the `X i` has this
property for the morphisms of every degree of `DegreeZero A`.

## Main definitions

* `CategoryTheory.EnrichedDGCategory.DegreeZero A`: the linear category `A` as a differential
  graded category concentrated in degree `0`.
* `CategoryTheory.EnrichedDGCategory.DegreeZero.homEquiv`: the morphisms of `A` as the morphisms
  of degree `0` of `DegreeZero A`.
-/

universe t w v u

namespace CategoryTheory.EnrichedDGCategory

open CategoryTheory

/-- A category `A`, regarded as a differential graded category concentrated in degree `0` when
it is linear over a commutative ring. -/
def DegreeZero (A : Type u) : Type u := A

namespace DegreeZero

variable (k : Type w) [CommRing k]

/-- The whole module in degree `0` and the zero submodule in the other degrees. -/
def degree (M : Type v) [AddCommGroup M] [Module k M] (p : ℤ) : Submodule k M where
  carrier := {x | p = 0 ∨ x = 0}
  add_mem' := by
    rintro a b (h | rfl) hb
    · exact Or.inl h
    · rwa [zero_add]
  zero_mem' := Or.inr rfl
  smul_mem' := by
    rintro r x (h | rfl)
    · exact Or.inl h
    · exact Or.inr (smul_zero r)

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]

/-- Composition of `A` on the morphisms of degrees `p` and `q`. -/
def comp {X Y Z : A} (p q n : ℤ) (h : p + q = n) :
    degree k (Y ⟶ Z) p →ₗ[k] degree k (X ⟶ Y) q →ₗ[k] degree k (X ⟶ Z) n :=
  LinearMap.mk₂ k
    (fun g f => ⟨(f : X ⟶ Y) ≫ (g : Y ⟶ Z), by
      rcases g.2 with hp | hg
      · rcases f.2 with hq | hf
        · exact Or.inl (by rw [← h, hp, hq, add_zero])
        · exact Or.inr (by rw [hf, Limits.zero_comp])
      · exact Or.inr (by rw [hg, Limits.comp_zero])⟩)
    (fun g g' f => Subtype.ext (Preadditive.comp_add X Y Z f.1 g.1 g'.1))
    (fun r g f => Subtype.ext (Linear.comp_smul X Y Z f.1 r g.1))
    (fun g f f' => Subtype.ext (Preadditive.add_comp X Y Z f.1 f'.1 g.1))
    (fun r g f => Subtype.ext (Linear.smul_comp X Y Z r f.1 g.1))

/-- A linear category as a differential graded category: the complex of morphisms is the module
of morphisms in degree `0`, with zero differential. -/
noncomputable instance : EnrichedDGCategory.{v} k (DegreeZero A) where
  hom X Y :=
    { X := fun p => ModuleCat.of k (degree k ((show A from X) ⟶ (show A from Y)) p)
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => Limits.zero_comp }
  comp p q n h := comp k p q n h
  id X := ⟨𝟙 (show A from X), Or.inl rfl⟩
  leibniz p q n p' q' n' h hp hq hn g f := by
    show (0 : _) = comp k p' q n' _ 0 f + p.negOnePow • comp k p q' n' _ g 0
    rw [map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  id_comp q f := Subtype.ext (Category.comp_id _)
  comp_id p g := Subtype.ext (Category.id_comp _)
  assoc p q r pq qr n h₁ h₂ h₃ h₄ h g f := Subtype.ext (Category.assoc _ _ _).symm

/-- The morphisms of `A` are the morphisms of degree `0` of `DegreeZero A`. -/
def homEquiv (X Y : A) :
    (X ⟶ Y) ≃ₗ[k] (hom (k := k) (show DegreeZero A from X) (show DegreeZero A from Y)).X 0 where
  toFun f := ⟨f, Or.inl rfl⟩
  invFun f := f.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The differential of `DegreeZero A` is zero. -/
theorem d_apply (X Y : DegreeZero A) (i j : ℤ) (f : (hom (k := k) X Y).X i) :
    ((hom (k := k) X Y).d i j).hom f = 0 := rfl

/-- The composition of `DegreeZero A` in degree `0` is the composition of `A`. -/
theorem comp_homEquiv {X Y Z : A} (g : Y ⟶ Z) (f : X ⟶ Y) :
    EnrichedDGCategory.comp (k := k) 0 0 0 (add_zero 0) (homEquiv k Y Z g) (homEquiv k X Y f) =
      homEquiv k X Z (f ≫ g) := rfl

/-- The identity of `DegreeZero A` is the identity of `A`. -/
theorem id_eq (X : A) :
    EnrichedDGCategory.id (k := k) (show DegreeZero A from X) = homEquiv k X X (𝟙 X) := rfl

/-- The only morphism of `DegreeZero A` of a degree other than `0` is zero. -/
theorem eq_zero_of_ne_zero {X Y : DegreeZero A} {n : ℤ} (hn : n ≠ 0)
    (f : (hom (k := k) X Y).X n) : f = 0 :=
  Subtype.ext (f.2.resolve_left hn)

/-- If the morphisms of `A` out of `S` correspond to the families of morphisms out of the `X i`
by composition with morphisms `inj i : X i ⟶ S`, then so do the morphisms of `DegreeZero A` of
every degree. -/
theorem bijective_comp_homEquiv {ι : Type t} (X : ι → A) (S : A) (inj : ∀ i, X i ⟶ S)
    (h : ∀ Y : A, Function.Bijective fun (g : S ⟶ Y) (i : ι) => inj i ≫ g) (Y : A) (n : ℤ) :
    Function.Bijective fun (g : (hom (k := k) (show DegreeZero A from S)
        (show DegreeZero A from Y)).X n) (i : ι) =>
      EnrichedDGCategory.comp (k := k) n 0 n (add_zero n) g (homEquiv k (X i) S (inj i)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · constructor
    · intro g g' hgg'
      refine (homEquiv k S Y).symm.injective ((h Y).1 (funext fun i => ?_))
      exact congrArg Subtype.val (congrFun hgg' i)
    · intro f
      obtain ⟨g, hg⟩ := (h Y).2 fun i => (homEquiv k (X i) Y).symm (f i)
      exact ⟨homEquiv k S Y g, funext fun i => Subtype.ext (congrFun hg i)⟩
  · constructor
    · intro g g' _
      rw [eq_zero_of_ne_zero k hn g, eq_zero_of_ne_zero k hn g']
    · intro f
      exact ⟨0, funext fun i => (eq_zero_of_ne_zero k hn _).trans
        (eq_zero_of_ne_zero k hn (f i)).symm⟩

end DegreeZero

end CategoryTheory.EnrichedDGCategory
