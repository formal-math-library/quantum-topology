import Canon.Hopf.FGObject
import Canon.Lemmas.Hopf.Ladder
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the Hopf object of a finite-dimensional Hopf algebra

* The object is the vector space of the algebra, and the five structure maps take the values of
  the unit, the product, the counit, the coproduct and the antipode of the algebra.
* The unit of the algebra is a group-like vector of the Hopf object.
* Sweedler's algebra gives a Hopf object which is not commutative, not cocommutative and whose
  antipode is not an involution, when `2 ≠ 0` in the field; its antipode has order four. The
  values `Δ x = x ⊗ g + 1 ⊗ x`, `g · x = g x`, `x · g = -g x`, `S x = g x` and `S (g x) = -x`.
* The group algebra of a finite group, the source's first example: `Δ g = g ⊗ g`, `S g = g⁻¹`,
  `ε g = 1` and the product of the group; it is cocommutative and its antipode is an involution.
* Lemma 3.1 of the source: the antipode reverses the product and the coproduct; on vectors,
  `S (a b) = S b · S a`.
* Lemma 3.1 of the source, the ladders: `a ⊗ b ↦ ∑ a₁ ⊗ a₂ b` and `a ⊗ b ↦ ∑ a₁ ⊗ S(a₂) b` are
  inverse to each other, and so are `a ⊗ b ↦ ∑ a b₁ ⊗ b₂` and `a ⊗ b ↦ ∑ a S(b₁) ⊗ b₂`; the
  counit is multiplicative and `ε(i) = 1`.
-/

namespace Hopf

universe u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj TensorProduct

section General

variable (k : Type u) [Field k] (A : Type u) [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- Value. The underlying object is the vector space `A`. -/
theorem fgObject_X : (fgObject k A).X = FGModuleCat.of k A :=
  rfl

/-- Value. The unit of the Hopf object sends a scalar `c` to `c • 1`. -/
theorem fgObject_one_apply (c : k) :
    η[(fgObject k A).X].hom.hom c = algebraMap k A c :=
  rfl

/-- Value. The product of the Hopf object sends `a ⊗ b` to `a * b`. -/
theorem fgObject_mul_apply (a b : A) :
    μ[(fgObject k A).X].hom.hom (a ⊗ₜ[k] b) = a * b :=
  rfl

/-- Value. The counit of the Hopf object is the counit of `A`. -/
theorem fgObject_counit_apply (a : A) :
    ε[(fgObject k A).X].hom.hom a = Coalgebra.counit (R := k) a :=
  rfl

/-- Value. The coproduct of the Hopf object is the coproduct of `A`. -/
theorem fgObject_comul_apply (a : A) :
    Δ[(fgObject k A).X].hom.hom a = Coalgebra.comul (R := k) a :=
  rfl

/-- Value. The antipode of the Hopf object is the antipode of `A`. -/
theorem fgObject_antipode_apply (a : A) :
    𝒮[(fgObject k A).X].hom.hom a = HopfAlgebra.antipode k a :=
  rfl

/-- Property. The unit of `A` is a group-like vector: the coproduct after the unit of the Hopf
object is the unit on both factors. -/
theorem fgObject_one_comul :
    η[(fgObject k A).X] ≫ Δ[(fgObject k A).X] =
      (λ_ (𝟙_ (FGModuleCat.{u} k))).inv ≫ (η[(fgObject k A).X] ⊗ₘ η[(fgObject k A).X]) :=
  Bimon.one_comul (fgObject k A).X

/-- Property. The antipode of the Hopf object fixes the unit and the counit. -/
theorem fgObject_one_antipode :
    η[(fgObject k A).X] ≫ 𝒮[(fgObject k A).X] = η[(fgObject k A).X] ∧
      𝒮[(fgObject k A).X] ≫ ε[(fgObject k A).X] = ε[(fgObject k A).X] :=
  ⟨HopfObj.one_antipode _, HopfObj.antipode_counit _⟩

end General

section Sweedler

open Sweedler

variable (k : Type u) [Field k]

/-- Non-example. The Hopf object of Sweedler's algebra is not commutative when `2 ≠ 0`: the
product after the symmetry is not the product. -/
theorem fgObject_sweedler_not_comm (h2 : (2 : k) ≠ 0) :
    (β_ (fgObject k (Sweedler k)).X (fgObject k (Sweedler k)).X).hom ≫
      μ[(fgObject k (Sweedler k)).X] ≠ μ[(fgObject k (Sweedler k)).X] := by
  intro h
  have h1 := congrArg (fun f => f.hom.hom ((g : Sweedler k) ⊗ₜ[k] (x : Sweedler k))) h
  change (x : Sweedler k) * g = g * x at h1
  exact x_mul_g_ne h2 h1

/-- Non-example. The Hopf object of Sweedler's algebra is not cocommutative: the symmetry after
the coproduct is not the coproduct. -/
theorem fgObject_sweedler_not_cocomm :
    Δ[(fgObject k (Sweedler k)).X] ≫
      (β_ (fgObject k (Sweedler k)).X (fgObject k (Sweedler k)).X).hom ≠
        Δ[(fgObject k (Sweedler k)).X] := by
  intro h
  have h1 := congrArg (fun f => f.hom.hom (x : Sweedler k)) h
  change TensorProduct.comm k (Sweedler k) (Sweedler k) (Coalgebra.comul (R := k) x) =
    Coalgebra.comul (R := k) x at h1
  exact comm_comul_x_ne one_ne_zero h1

/-- Non-example. The antipode of the Hopf object of Sweedler's algebra is not an involution when
`2 ≠ 0`. -/
theorem fgObject_sweedler_antipode_sq_ne (h2 : (2 : k) ≠ 0) :
    𝒮[(fgObject k (Sweedler k)).X] ≫ 𝒮[(fgObject k (Sweedler k)).X] ≠
      𝟙 (fgObject k (Sweedler k)).X := by
  intro h
  have h1 := congrArg (fun f => f.hom.hom (x : Sweedler k)) h
  change HopfAlgebra.antipode k (HopfAlgebra.antipode k (x : Sweedler k)) = x at h1
  exact antipode_antipode_x_ne h2 h1

/-- Value. The antipode of the Hopf object of Sweedler's algebra has order dividing four. -/
theorem fgObject_sweedler_antipode_pow_four :
    𝒮[(fgObject k (Sweedler k)).X] ≫ 𝒮[(fgObject k (Sweedler k)).X] ≫
      𝒮[(fgObject k (Sweedler k)).X] ≫ 𝒮[(fgObject k (Sweedler k)).X] =
        𝟙 (fgObject k (Sweedler k)).X := by
  ext : 1
  refine LinearMap.ext fun (a : Sweedler k) => ?_
  exact antipode_pow_four a

end Sweedler

section Values

open Sweedler

variable (k : Type u) [Field k]

/-- Value. In the Hopf object of Sweedler's algebra the coproduct of the skew-primitive
generator is `Δ x = x ⊗ g + 1 ⊗ x`. -/
theorem fgObject_sweedler_comul_x :
    Δ[(fgObject k (Sweedler k)).X].hom.hom (x : Sweedler k) =
      (x : Sweedler k) ⊗ₜ[k] (g : Sweedler k) + (1 : Sweedler k) ⊗ₜ[k] (x : Sweedler k) :=
  comul_x

/-- Value. In the Hopf object of Sweedler's algebra the product takes `g ⊗ x` to the basis
vector `g x` and `x ⊗ g` to `-g x`. -/
theorem fgObject_sweedler_mul_g_x :
    μ[(fgObject k (Sweedler k)).X].hom.hom ((g : Sweedler k) ⊗ₜ[k] (x : Sweedler k)) = gx ∧
      μ[(fgObject k (Sweedler k)).X].hom.hom ((x : Sweedler k) ⊗ₜ[k] (g : Sweedler k)) = -gx :=
  ⟨g_mul_x, x_mul_g⟩

/-- Value. In the Hopf object of Sweedler's algebra the antipode takes `x` to `g x` and `g x`
to `-x`. -/
theorem fgObject_sweedler_antipode_x :
    𝒮[(fgObject k (Sweedler k)).X].hom.hom (x : Sweedler k) = gx ∧
      𝒮[(fgObject k (Sweedler k)).X].hom.hom (gx : Sweedler k) = -x :=
  ⟨antipode_x, antipode_gx⟩

end Values

section GroupAlgebra

variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]

/-- Example. The group algebra of a finite group gives a Hopf object in which every group
element is group-like: `Δ g = g ⊗ g`. -/
theorem fgObject_monoidAlgebra_comul_single (g : G) :
    Δ[(fgObject k (MonoidAlgebra k G)).X].hom.hom (MonoidAlgebra.single g (1 : k)) =
      MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single g (1 : k) := by
  change Coalgebra.comul (R := k) (MonoidAlgebra.single g (1 : k)) = _
  simp

/-- Example. In the Hopf object of the group algebra of a finite group the antipode inverts the
group elements: `S g = g⁻¹`. -/
theorem fgObject_monoidAlgebra_antipode_single (g : G) :
    𝒮[(fgObject k (MonoidAlgebra k G)).X].hom.hom (MonoidAlgebra.single g (1 : k)) =
      MonoidAlgebra.single g⁻¹ (1 : k) := by
  change HopfAlgebra.antipode k (MonoidAlgebra.single g (1 : k)) = _
  simp

/-- Example. In the Hopf object of the group algebra of a finite group the product multiplies
the group elements, in their order. -/
theorem fgObject_monoidAlgebra_mul_single (g h : G) :
    μ[(fgObject k (MonoidAlgebra k G)).X].hom.hom
        (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single h (1 : k)) =
      MonoidAlgebra.single (g * h) (1 : k) := by
  change MonoidAlgebra.single g (1 : k) * MonoidAlgebra.single h (1 : k) = _
  simp [MonoidAlgebra.single_mul_single]

/-- Example. In the Hopf object of the group algebra of a finite group the counit takes every
group element to `1`. -/
theorem fgObject_monoidAlgebra_counit_single (g : G) :
    ε[(fgObject k (MonoidAlgebra k G)).X].hom.hom (MonoidAlgebra.single g (1 : k)) = 1 := by
  change Coalgebra.counit (R := k) (MonoidAlgebra.single g (1 : k)) = _
  simp

/-- Example. The Hopf object of the group algebra of a finite group is cocommutative, and its
antipode is an involution. -/
theorem fgObject_monoidAlgebra_cocomm :
    Δ[(fgObject k (MonoidAlgebra k G)).X] ≫
        (β_ (fgObject k (MonoidAlgebra k G)).X (fgObject k (MonoidAlgebra k G)).X).hom =
      Δ[(fgObject k (MonoidAlgebra k G)).X] ∧
    𝒮[(fgObject k (MonoidAlgebra k G)).X] ≫ 𝒮[(fgObject k (MonoidAlgebra k G)).X] =
      𝟙 (fgObject k (MonoidAlgebra k G)).X := by
  constructor
  · ext : 1
    refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
    change TensorProduct.comm k _ _ (Coalgebra.comul (R := k) (MonoidAlgebra.single g (1 : k))) =
      Coalgebra.comul (R := k) (MonoidAlgebra.single g (1 : k))
    simp
  · ext : 1
    refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
    change HopfAlgebra.antipode k (HopfAlgebra.antipode k (MonoidAlgebra.single g (1 : k))) =
      MonoidAlgebra.single g (1 : k)
    simp

end GroupAlgebra

section Antipode

variable (k : Type u) [Field k] (A : Type u) [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- Property (Lemma 3.1 of the source). The antipode of the Hopf object reverses the product:
`S ∘ μ = μ ∘ τ ∘ (S ⊗ S)` with the symmetry `τ`. -/
theorem fgObject_mul_antipode :
    μ[(fgObject k A).X] ≫ 𝒮[(fgObject k A).X] =
      (𝒮[(fgObject k A).X] ⊗ₘ 𝒮[(fgObject k A).X]) ≫
        (β_ (fgObject k A).X (fgObject k A).X).hom ≫ μ[(fgObject k A).X] :=
  HopfObj.mul_antipode _

/-- Property (Lemma 3.1 of the source). The antipode of the Hopf object reverses the coproduct:
`Δ ∘ S = (S ⊗ S) ∘ τ ∘ Δ` with the symmetry `τ`. -/
theorem fgObject_antipode_comul :
    𝒮[(fgObject k A).X] ≫ Δ[(fgObject k A).X] =
      Δ[(fgObject k A).X] ≫ (β_ (fgObject k A).X (fgObject k A).X).hom ≫
        (𝒮[(fgObject k A).X] ⊗ₘ 𝒮[(fgObject k A).X]) :=
  HopfObj.antipode_comul _

/-- Property (Lemma 3.1 of the source), on vectors. The law of the Hopf object gives back the
law of the algebra: `S (a b) = S b · S a`. -/
theorem fgObject_antipode_mul_apply (a b : A) :
    𝒮[(fgObject k A).X].hom.hom (μ[(fgObject k A).X].hom.hom (a ⊗ₜ[k] b)) =
      μ[(fgObject k A).X].hom.hom
        (𝒮[(fgObject k A).X].hom.hom b ⊗ₜ[k] 𝒮[(fgObject k A).X].hom.hom a) := by
  have h := congrArg (fun f => f.hom.hom (a ⊗ₜ[k] b)) (fgObject_mul_antipode k A)
  exact h

end Antipode

section Ladders

variable (k : Type u) [Field k] (A : Type u) [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- Property (Lemma 3.1 of the source, the ladders on the first leg). The ladder that splits the
first leg by the coproduct and multiplies its second part onto the second leg,
`a ⊗ b ↦ ∑ a₁ ⊗ a₂ b`, and the ladder with the antipode on the rung, `a ⊗ b ↦ ∑ a₁ ⊗ S(a₂) b`,
are inverse to each other. -/
theorem fgObject_ladderLeft_inv :
    ((Δ[(fgObject k A).X] ▷ (fgObject k A).X) ≫
          (α_ (fgObject k A).X (fgObject k A).X (fgObject k A).X).hom ≫
            ((fgObject k A).X ◁ μ[(fgObject k A).X])) ≫
        ((Δ[(fgObject k A).X] ▷ (fgObject k A).X) ≫
          (α_ (fgObject k A).X (fgObject k A).X (fgObject k A).X).hom ≫
            ((fgObject k A).X ◁ ((𝒮[(fgObject k A).X] ▷ (fgObject k A).X) ≫
              μ[(fgObject k A).X]))) = 𝟙 ((fgObject k A).X ⊗ (fgObject k A).X) ∧
      ((Δ[(fgObject k A).X] ▷ (fgObject k A).X) ≫
          (α_ (fgObject k A).X (fgObject k A).X (fgObject k A).X).hom ≫
            ((fgObject k A).X ◁ ((𝒮[(fgObject k A).X] ▷ (fgObject k A).X) ≫
              μ[(fgObject k A).X]))) ≫
        ((Δ[(fgObject k A).X] ▷ (fgObject k A).X) ≫
          (α_ (fgObject k A).X (fgObject k A).X (fgObject k A).X).hom ≫
            ((fgObject k A).X ◁ μ[(fgObject k A).X])) =
        𝟙 ((fgObject k A).X ⊗ (fgObject k A).X) := by
  constructor
  · ext : 1
    exact ladderLeftInv_comp_ladderLeft (R := k) (A := A)
  · ext : 1
    exact ladderLeft_comp_ladderLeftInv (R := k) (A := A)

/-- Property (Lemma 3.1 of the source, the ladders on the second leg). The ladder that splits
the second leg by the coproduct and multiplies its first part onto the first leg,
`a ⊗ b ↦ ∑ a b₁ ⊗ b₂`, and the ladder with the antipode on the rung, `a ⊗ b ↦ ∑ a S(b₁) ⊗ b₂`,
are inverse to each other. -/
theorem fgObject_ladderRight_inv :
    (((fgObject k A).X ◁ Δ[(fgObject k A).X]) ≫
          (α_ (fgObject k A).X (fgObject k A).X (fgObject k A).X).inv ≫
            (μ[(fgObject k A).X] ▷ (fgObject k A).X)) ≫
        (((fgObject k A).X ◁ Δ[(fgObject k A).X]) ≫
          (α_ (fgObject k A).X (fgObject k A).X (fgObject k A).X).inv ≫
            ((((fgObject k A).X ◁ 𝒮[(fgObject k A).X]) ≫ μ[(fgObject k A).X]) ▷
              (fgObject k A).X)) = 𝟙 ((fgObject k A).X ⊗ (fgObject k A).X) ∧
      (((fgObject k A).X ◁ Δ[(fgObject k A).X]) ≫
          (α_ (fgObject k A).X (fgObject k A).X (fgObject k A).X).inv ≫
            ((((fgObject k A).X ◁ 𝒮[(fgObject k A).X]) ≫ μ[(fgObject k A).X]) ▷
              (fgObject k A).X)) ≫
        (((fgObject k A).X ◁ Δ[(fgObject k A).X]) ≫
          (α_ (fgObject k A).X (fgObject k A).X (fgObject k A).X).inv ≫
            (μ[(fgObject k A).X] ▷ (fgObject k A).X)) =
        𝟙 ((fgObject k A).X ⊗ (fgObject k A).X) := by
  constructor
  · ext : 1
    exact ladderRightInv_comp_ladderRight (R := k) (A := A)
  · ext : 1
    exact ladderRight_comp_ladderRightInv (R := k) (A := A)

/-- Value. On vectors the ladders on the first leg are `a ⊗ b ↦ ∑ a₁ ⊗ a₂ b` and
`a ⊗ b ↦ ∑ a₁ ⊗ S(a₂) b`: the coproduct of `a`, with right multiplication by `b`, respectively
the antipode followed by right multiplication by `b`, applied to its second factor. -/
theorem fgObject_ladderLeft_apply (a b : A) :
    ((Δ[(fgObject k A).X] ▷ (fgObject k A).X) ≫
          (α_ (fgObject k A).X (fgObject k A).X (fgObject k A).X).hom ≫
            ((fgObject k A).X ◁ μ[(fgObject k A).X])).hom.hom (a ⊗ₜ[k] b) =
        (LinearMap.mulRight k b).lTensor A (Coalgebra.comul (R := k) a) ∧
      ((Δ[(fgObject k A).X] ▷ (fgObject k A).X) ≫
          (α_ (fgObject k A).X (fgObject k A).X (fgObject k A).X).hom ≫
            ((fgObject k A).X ◁ ((𝒮[(fgObject k A).X] ▷ (fgObject k A).X) ≫
              μ[(fgObject k A).X]))).hom.hom (a ⊗ₜ[k] b) =
        (LinearMap.mulRight k b ∘ₗ HopfAlgebra.antipode k).lTensor A
          (Coalgebra.comul (R := k) a) :=
  ⟨ladderLeft_tmul a b, ladderLeftInv_tmul a b⟩

/-- Property (Lemma 3.1 of the source). The counit of the Hopf object is multiplicative: the
counit after the product is the counit on both legs. -/
theorem fgObject_mul_counit :
    μ[(fgObject k A).X] ≫ ε[(fgObject k A).X] =
      (ε[(fgObject k A).X] ⊗ₘ ε[(fgObject k A).X]) ≫ (λ_ (𝟙_ (FGModuleCat.{u} k))).hom :=
  Bimon.mul_counit (fgObject k A).X

/-- Property (Lemma 3.2 of the source). The counit after the unit of the Hopf object is the
identity of the unit object: `ε(i) = 1`. -/
theorem fgObject_one_counit :
    η[(fgObject k A).X] ≫ ε[(fgObject k A).X] = 𝟙 (𝟙_ (FGModuleCat.{u} k)) :=
  BimonObj.one_counit (fgObject k A).X

end Ladders

end Hopf
