/-
Quantum moment maps from monodromies on module categories.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Canon.TensorCat.BraidedModule
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Quantum moment maps

Let `F` be the coend algebra of a braided category `A` and `M` a right module category.  An
automorphism of the action, such as the monodromy around a puncture or a braided module structure
on `M`, determines a map from `F` to the internal endomorphisms of every object.

## Main definitions

* `CategoryTheory.BraidedCategory.CoendAlgebra.toMon F`: the coend algebra as an algebra.
* `Mon.braidedOpposite C`: an algebra with the product precomposed with the braiding.
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.IsMomentMap`: the moment map of an
  automorphism of the action, as of a braided module category.
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.IsConjugateAt`: conjugate automorphisms of
  the action along duality, as the monodromy of a disc read on the disc of its dual.
* `TensorCat.BraidedModuleCategory.IsBalancedBy`: balancings of braided module categories.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj

noncomputable section

namespace CategoryTheory.BraidedCategory.CoendAlgebra

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The coend algebra, with its unit and product, as an algebra object of `A`.

See more: bzbj-quantum-character-varieties p.4 -/
def toMon (F : CoendAlgebra A) : Mon A where
  X := F.X
  mon :=
    { one := F.one
      mul := F.mul
      one_mul := F.one_mul
      mul_one := F.mul_one
      mul_assoc := F.mul_assoc }

end CategoryTheory.BraidedCategory.CoendAlgebra

namespace Mon

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

theorem braidedOpposite_assoc (C : Mon A) :
    ((β_ C.X C.X).hom ≫ μ[C.X]) ▷ C.X ≫ (β_ C.X C.X).hom ≫ μ[C.X] =
      (α_ C.X C.X C.X).hom ≫ C.X ◁ ((β_ C.X C.X).hom ≫ μ[C.X]) ≫
        (β_ C.X C.X).hom ≫ μ[C.X] := by
  have yb : (β_ C.X C.X).hom ▷ C.X ≫ (β_ (C.X ⊗ C.X) C.X).hom ≫ (α_ C.X C.X C.X).inv =
      (α_ C.X C.X C.X).hom ≫ C.X ◁ (β_ C.X C.X).hom ≫ (β_ C.X (C.X ⊗ C.X)).hom := by
    simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
      Category.assoc]
    have h := BraidedCategory.yang_baxter C.X C.X C.X
    rw [← cancel_epi (α_ C.X C.X C.X).inv]
    simp only [Iso.inv_hom_id_assoc] at h ⊢
    rw [← cancel_mono (α_ C.X C.X C.X).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h ⊢
    exact h
  have hl : μ[C.X] ▷ C.X ≫ (β_ C.X C.X).hom = (β_ (C.X ⊗ C.X) C.X).hom ≫ C.X ◁ μ[C.X] :=
    BraidedCategory.braiding_naturality_left μ[C.X] C.X
  have hr : C.X ◁ μ[C.X] ≫ (β_ C.X C.X).hom = (β_ C.X (C.X ⊗ C.X)).hom ≫ μ[C.X] ▷ C.X :=
    BraidedCategory.braiding_naturality_right C.X μ[C.X]
  calc ((β_ C.X C.X).hom ≫ μ[C.X]) ▷ C.X ≫ (β_ C.X C.X).hom ≫ μ[C.X]
      = (β_ C.X C.X).hom ▷ C.X ≫ (β_ (C.X ⊗ C.X) C.X).hom ≫ C.X ◁ μ[C.X] ≫ μ[C.X] := by
        rw [comp_whiskerRight, Category.assoc, reassoc_of% hl]
    _ = ((β_ C.X C.X).hom ▷ C.X ≫ (β_ (C.X ⊗ C.X) C.X).hom ≫ (α_ C.X C.X C.X).inv) ≫
        μ[C.X] ▷ C.X ≫ μ[C.X] := by
        rw [MonObj.mul_assoc_flip C.X]
        simp only [Category.assoc]
    _ = (α_ C.X C.X C.X).hom ≫ C.X ◁ ((β_ C.X C.X).hom ≫ μ[C.X]) ≫
        (β_ C.X C.X).hom ≫ μ[C.X] := by
        rw [yb, whiskerLeft_comp]
        simp only [Category.assoc]
        rw [reassoc_of% hr]

/-- The braided opposite of an algebra: the same object and unit, the product preceded by the
braiding.

See more: standard textbooks
Convention: the braiding `β_ C C` itself, not its inverse. -/
def braidedOpposite (C : Mon A) : Mon A where
  X := C.X
  mon :=
    { one := η[C.X]
      mul := (β_ C.X C.X).hom ≫ μ[C.X]
      one_mul := by
        rw [BraidedCategory.braiding_naturality_left_assoc, MonObj.mul_one,
          braiding_rightUnitor]
      mul_one := by
        rw [BraidedCategory.braiding_naturality_right_assoc, MonObj.one_mul,
          braiding_leftUnitor]
      mul_assoc := braidedOpposite_assoc C }

end Mon

namespace CategoryTheory.MonoidalCategory.MonoidalRightAction

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

/-- For an automorphism `Γ` of the action functor of a right module category, natural in both
variables, and an object `N`, the map `ρ` from the coend to the object of internal endomorphisms
of `N` is `ρ_Γ`, for a braided module structure the quantum moment map of `N`: on `V* ⊗ V` it is
adjunct to the map `N ⊙ᵣ (V* ⊗ V) ⟶ N` that applies `Γ` to `N ⊙ᵣ V*` beside `V` and then
evaluates.

See more: bzbj-quantum-character-varieties p.26
Convention: the source's case is the category of `B`-modules with the action of `A` and its free module `N = B`, where the internal endomorphisms are `B` and the adjunct is taken by the unit of `B`; any right module category and object is allowed. -/
def IsMomentMap (F : BraidedCategory.CoendAlgebra A) (N : M) [(actionLeft A N).IsLeftAdjoint]
    (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) (ρ : F.X ⟶ (internalEnd N).X) : Prop :=
  (∀ {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
    (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g)) ∧
  ∀ (V : A) [HasRightDual V], N ⊴ᵣ (F.ι V ≫ ρ) ≫ internalHomEv N N =
    (αᵣ N (Vᘁ : A) V).hom ≫ (Γ N (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ N (Vᘁ : A) V).inv ≫
      N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom

/-- At the object `N`, the automorphism `G` of the action functor is the conjugate of the
automorphism `Γ` along duality: for every dualisable `V`, applying `G` to `N ⊙ᵣ V*` beside `V` and
applying `Γ` to `V` acting on `N ⊙ᵣ V*` have the same contraction by the evaluation.  So the
components of `G` at the duals are the mates of those of `Γ` for the adjoint actions of `V` and
`V*`.

See more: standard textbooks
Convention: the conjugate between the right adjoints `- ⊙ᵣ V*` of transformations of the left adjoints `- ⊙ᵣ V`, at `N` only; it fixes `G` on `N` and every dual (proved). Naturality is a separate condition. -/
def IsConjugateAt (N : M) (Γ G : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) : Prop :=
  ∀ (V : A) [HasRightDual V],
    (G N (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ N (Vᘁ : A) V).inv ≫ N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom =
      (Γ (N ⊙ᵣ (Vᘁ : A)) V).hom ≫ (αᵣ N (Vᘁ : A) V).inv ≫ N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom

end CategoryTheory.MonoidalCategory.MonoidalRightAction

namespace TensorCat.BraidedModuleCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The automorphism `θ` of the identity functor of `A` is a balancing, a twist, and the
automorphism `φ` of the identity functor of the braided module category `(N, E)` is a balancing
automorphism over it: `φ_{m ⊙ x} = E_{m,x} ∘ (φ_m ⊙ θ_x⁻¹)`.

See more: bzbj-quantum-character-varieties p.20 ; bzbj-quantum-character-varieties p.16
Convention: (3.6) has lost the exponent of `θ_X`: as printed, with (3.2), the twist law and `φ` natural, our formal reading of it gives `(σσ)² = 1` (proved), which does not hold in `Rep_q G`, and `A` itself can lack a balancing, a counterexample to part (2) as we read and formalise it (proved). With `θ⁻¹` the three laws agree and `A` is balanced by `φ = θ⁻¹` (proved). -/
def IsBalancedBy {N : Type u'} [Category.{v'} N] [MonoidalRightAction A N]
    (E : BraidedModuleCategory A N) (θ : 𝟭 A ≅ 𝟭 A) (φ : 𝟭 N ≅ 𝟭 N) : Prop :=
  TensorCat.IsTwist θ ∧ ∀ (m : N) (x : A),
    φ.hom.app (m ⊙ᵣ x) = (φ.hom.app m ⊙ᵣₘ θ.inv.app x) ≫ (E.aut m x).hom

end TensorCat.BraidedModuleCategory

end
