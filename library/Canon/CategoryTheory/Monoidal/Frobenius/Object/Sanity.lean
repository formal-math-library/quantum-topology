import Canon.CategoryTheory.Monoidal.Frobenius.Object
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Prod

namespace CategoryTheory

open MonoidalCategory MonoidalSignature MonObj ComonObj

open scoped CategoryTheory.Obj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Every Frobenius object satisfies Müger's diagrammatic axioms (3.1)–(3.5). -/
theorem FrobeniusObj.interpretation_holds (X : C) [FrobeniusObj X] (a : FrobeniusAxiom) :
    (frobeniusEquation a).Holds (FrobeniusObj.interpretation X) := by
  cases a
  · show (μ[X] ⊗ₘ 𝟙 X) ≫ μ[X] = ((α_ X X X).hom ≫ (𝟙 X ⊗ₘ μ[X])) ≫ μ[X]
    simp
  · show (η[X] ⊗ₘ 𝟙 X) ≫ μ[X] = (λ_ X).hom
    simp
  · show (𝟙 X ⊗ₘ η[X]) ≫ μ[X] = (ρ_ X).hom
    simp
  · show Δ[X] ≫ (𝟙 X ⊗ₘ Δ[X]) = (Δ[X] ≫ (Δ[X] ⊗ₘ 𝟙 X)) ≫ (α_ X X X).hom
    simp
  · show Δ[X] ≫ (ε[X] ⊗ₘ 𝟙 X) = (λ_ X).inv
    simp
  · show Δ[X] ≫ (𝟙 X ⊗ₘ ε[X]) = (ρ_ X).inv
    simp
  · show μ[X] ≫ Δ[X] = ((Δ[X] ⊗ₘ 𝟙 X) ≫ (α_ X X X).hom) ≫ (𝟙 X ⊗ₘ μ[X])
    rw [FrobeniusObj.mul_comul X]
    simp
  · show μ[X] ≫ Δ[X] = ((𝟙 X ⊗ₘ Δ[X]) ≫ (α_ X X X).inv) ≫ (μ[X] ⊗ₘ 𝟙 X)
    rw [FrobeniusObj.mul_comul' X]
    simp

/-- The bialgebra `(Bool, ∧, true, b ↦ (b, b), !)` in `(Type, ×)` as an interpretation of the
Frobenius symbols. -/
def boolBialgebra : frobeniusSignature.Interpretation Type where
  obj _ := Bool
  hom
    | .mul => TypeCat.ofHom fun p : Bool × Bool => p.1 && p.2
    | .one => TypeCat.ofHom fun _ : PUnit => true
    | .comul => TypeCat.ofHom fun b : Bool => (b, b)
    | .counit => TypeCat.ofHom fun _ : Bool => PUnit.unit

/-- The bialgebra `(Bool, ∧, true, diagonal, !)` satisfies the associativity, unit,
coassociativity and counit axioms. -/
theorem boolBialgebra_holds (a : FrobeniusAxiom) (ha : a ≠ .mulComul ∧ a ≠ .mulComul') :
    (frobeniusEquation a).Holds boolBialgebra := by
  cases a
  case mulComul => exact absurd rfl ha.1
  case mulComul' => exact absurd rfl ha.2
  all_goals
    apply ConcreteCategory.hom_ext
    intro p
    first
      | (obtain ⟨⟨x, y⟩, z⟩ := p; cases x <;> cases y <;> cases z <;> rfl)
      | (obtain ⟨x, y⟩ := p; cases x <;> cases y <;> rfl)
      | (cases p <;> rfl)

/-- The bialgebra `(Bool, ∧, true, diagonal, !)` is not a Frobenius object: it fails the
Frobenius condition `w′ ≫ w = (w ⊗ Q) ≫ α ≫ (Q ⊗ w′)` at `(true, false)`. -/
theorem boolBialgebra_not_holds : ¬ ∀ a, (frobeniusEquation a).Holds boolBialgebra := by
  intro h
  have h1 := ConcreteCategory.congr_hom (h .mulComul) ((true, false) : Bool × Bool)
  have h2 : ((false, false) : Bool × Bool) = (true, false) := h1
  simp at h2

variable {M N : C} [FrobeniusObj M] [FrobeniusObj N]

/-- An isomorphism of Frobenius algebras is an isomorphism in the category `Frob(C)`. -/
theorem FrobeniusIso.nonempty_iso_frob (e : FrobeniusIso M N) :
    Nonempty ((⟨M⟩ : Frob.Obj C) ≅ ⟨N⟩) := by
  have : IsFrobeniusHom e.inv := by constructor
  exact ⟨⟨⟨e.hom⟩, ⟨e.inv⟩, Frob.Hom.ext e.hom_inv_id, Frob.Hom.ext e.inv_hom_id⟩⟩

/-- An isomorphism of Frobenius algebras preserves the Frobenius pairing `μ ≫ ε`. -/
theorem FrobeniusIso.pairing (e : FrobeniusIso M N) :
    (e.hom ⊗ₘ e.hom) ≫ μ[N] ≫ ε[N] = μ[M] ≫ ε[M] := by
  rw [← Category.assoc, ← IsMonHom.mul_hom e.hom, Category.assoc, IsComonHom.hom_counit]

section TensorUnit

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The trivial Frobenius algebra `𝟙` has only the identity automorphism. -/
theorem FrobeniusIso.hom_eq_id_of_tensorUnit (e : FrobeniusIso (𝟙_ C) (𝟙_ C)) : e.hom = 𝟙 _ :=
  (Category.id_comp e.hom).symm.trans (IsMonHom.one_hom e.hom)

end TensorUnit

end CategoryTheory

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped CategoryTheory.Obj TensorProduct

attribute [local instance] CategoryTheory.Functor.obj.instComonObj

noncomputable section

namespace CategoryTheory.FrobeniusIsoPrep

/-- `ℚ × ℚ` as an object of `Mod_ℚ`. -/
abbrev Pair : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

/-- The first idempotent `(1, 0)` of `ℚ × ℚ`. -/
abbrev e₁ : ℚ × ℚ := (1, 0)

/-- The second idempotent `(0, 1)` of `ℚ × ℚ`. -/
abbrev e₂ : ℚ × ℚ := (0, 1)

/-- The unit `r ↦ (r, r)` of `ℚ × ℚ`, as a linear map. -/
def etaLin : ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun r := (r, r)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem etaLin_apply (r : ℚ) : etaLin r = (r, r) := rfl

/-- The trace form `(a, b) ↦ a + b` of `ℚ × ℚ`, as a linear map. -/
def epsLin : ℚ × ℚ →ₗ[ℚ] ℚ where
  toFun x := x.1 + x.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; exact add_add_add_comm _ _ _ _
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    exact (mul_add _ _ _).symm

@[simp] theorem epsLin_apply (x : ℚ × ℚ) : epsLin x = x.1 + x.2 := rfl

/-- The comultiplication dual to the multiplication under the trace form,
`(a, b) ↦ a • e₁ ⊗ e₁ + b • e₂ ⊗ e₂`, as a linear map. -/
def deltaLin : ℚ × ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) where
  toFun x := x.1 • (e₁ ⊗ₜ e₁) + x.2 • (e₂ ⊗ₜ e₂)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

@[simp] theorem deltaLin_apply (x : ℚ × ℚ) :
    deltaLin x = x.1 • (e₁ ⊗ₜ e₁) + x.2 • (e₂ ⊗ₜ e₂) := rfl

/-- The swap `(a, b) ↦ (b, a)` of `ℚ × ℚ`, as a linear map. -/
def swapLin : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun x := (x.2, x.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem swapLin_apply (x : ℚ × ℚ) : swapLin x = (x.2, x.1) := rfl

/-- Morphisms out of `Pair` agree once they agree on the idempotents `e₁`, `e₂`. -/
theorem hom_ext₁ {N : ModuleCat.{0} ℚ} {f g : Pair ⟶ N} (h₁ : f e₁ = g e₁) (h₂ : f e₂ = g e₂) :
    f = g := by
  refine ModuleCat.hom_ext (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  · exact h₁
  · exact h₂

/-- Morphisms out of `Pair ⊗ Pair` agree once they agree on the four basis tensors. -/
theorem hom_ext₂ {N : ModuleCat.{0} ℚ} {f g : Pair ⊗ Pair ⟶ N}
    (h₁₁ : f (e₁ ⊗ₜ e₁) = g (e₁ ⊗ₜ e₁)) (h₁₂ : f (e₁ ⊗ₜ e₂) = g (e₁ ⊗ₜ e₂))
    (h₂₁ : f (e₂ ⊗ₜ e₁) = g (e₂ ⊗ₜ e₁)) (h₂₂ : f (e₂ ⊗ₜ e₂) = g (e₂ ⊗ₜ e₂)) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.prod_ext
    (LinearMap.ext_ring (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)))
    (LinearMap.ext_ring (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)))))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply]
  · exact h₁₁
  · exact h₁₂
  · exact h₂₁
  · exact h₂₂

/-- Morphisms out of `𝟙 ⊗ Pair` agree once they agree on `1 ⊗ e₁` and `1 ⊗ e₂`. -/
theorem hom_ext₁ₗ {N : ModuleCat.{0} ℚ} {f g : 𝟙_ (ModuleCat.{0} ℚ) ⊗ Pair ⟶ N}
    (h₁ : f (1 ⊗ₜ e₁) = g (1 ⊗ₜ e₁)) (h₂ : f (1 ⊗ₜ e₂) = g (1 ⊗ₜ e₂)) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_ring
    (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_))))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.compr₂ₛₗ_apply]
  · exact h₁
  · exact h₂

/-- Morphisms out of `Pair ⊗ 𝟙` agree once they agree on `e₁ ⊗ 1` and `e₂ ⊗ 1`. -/
theorem hom_ext₁ᵣ {N : ModuleCat.{0} ℚ} {f g : Pair ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ N}
    (h₁ : f (e₁ ⊗ₜ 1) = g (e₁ ⊗ₜ 1)) (h₂ : f (e₂ ⊗ₜ 1) = g (e₂ ⊗ₜ 1)) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.prod_ext
    (LinearMap.ext_ring (LinearMap.ext_ring ?_)) (LinearMap.ext_ring (LinearMap.ext_ring ?_))))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.compr₂ₛₗ_apply]
  · exact h₁
  · exact h₂

/-- The swap `(a, b) ↦ (b, a)` of `ℚ × ℚ` as a morphism of `Mod_ℚ`. -/
def swapHom : Pair ⟶ Pair := ModuleCat.ofHom swapLin

/-- The swap is an involution, `swapHom ≫ swapHom = 𝟙`. -/
theorem swapHom_comp_swapHom : swapHom ≫ swapHom = 𝟙 Pair :=
  hom_ext₁ (by simp [swapHom, e₁]) (by simp [swapHom, e₂])

/-- The swap is not the identity of `ℚ × ℚ`. -/
theorem swapHom_ne_id : swapHom ≠ 𝟙 Pair := fun h => by
  have h' := congrArg (fun f : Pair ⟶ Pair => (f e₁).1) h
  simp [swapHom, e₁] at h'

/-- `ℚ × ℚ`, the split semisimple algebra with the trace form `(a, b) ↦ a + b`, as a Frobenius
object of `Mod_ℚ`: the multiplication is that of the ring, the unit `r ↦ (r, r)`, the counit the
trace form, and the comultiplication its dual `Δ e₁ = e₁ ⊗ e₁`, `Δ e₂ = e₂ ⊗ e₂`. -/
instance pairFrobenius : FrobeniusObj Pair where
  one := ModuleCat.ofHom etaLin
  mul := ModuleCat.MonoidalCategory.tensorLift (fun x y : ℚ × ℚ => x * y)
    (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)
    (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_smul_comm _ _ _)
  one_mul := hom_ext₁ₗ
    (by show etaLin 1 * e₁ = (1 : ℚ) • e₁; simp [e₁])
    (by show etaLin 1 * e₂ = (1 : ℚ) • e₂; simp [e₂])
  mul_one := hom_ext₁ᵣ
    (by show e₁ * etaLin 1 = (1 : ℚ) • e₁; simp [e₁])
    (by show e₂ * etaLin 1 = (1 : ℚ) • e₂; simp [e₂])
  mul_assoc := ModuleCat.hom_ext
    (TensorProduct.ext_threefold fun (x y z : ℚ × ℚ) => _root_.mul_assoc x y z)
  counit := ModuleCat.ofHom epsLin
  comul := ModuleCat.ofHom deltaLin
  counit_comul := hom_ext₁
    (by
      show epsLin (e₁.1 • e₁) ⊗ₜ[ℚ] e₁ + epsLin (e₁.2 • e₂) ⊗ₜ[ℚ] e₂ = (1 : ℚ) ⊗ₜ[ℚ] e₁
      simp [e₁, e₂])
    (by
      show epsLin (e₂.1 • e₁) ⊗ₜ[ℚ] e₁ + epsLin (e₂.2 • e₂) ⊗ₜ[ℚ] e₂ = (1 : ℚ) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂])
  comul_counit := hom_ext₁
    (by
      show (e₁.1 • e₁) ⊗ₜ[ℚ] epsLin e₁ + (e₁.2 • e₂) ⊗ₜ[ℚ] epsLin e₂ = e₁ ⊗ₜ[ℚ] (1 : ℚ)
      simp [e₁, e₂])
    (by
      show (e₂.1 • e₁) ⊗ₜ[ℚ] epsLin e₁ + (e₂.2 • e₂) ⊗ₜ[ℚ] epsLin e₂ = e₂ ⊗ₜ[ℚ] (1 : ℚ)
      simp [e₁, e₂])
  comul_assoc := hom_ext₁
    (by
      show (e₁.1 • e₁) ⊗ₜ[ℚ] deltaLin e₁ + (e₁.2 • e₂) ⊗ₜ[ℚ] deltaLin e₂ =
        (((e₁.1 • e₁).1 • e₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₁) + ((e₁.1 • e₁).2 • e₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₁)) +
        (((e₁.2 • e₂).1 • e₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₂) + ((e₁.2 • e₂).2 • e₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₂))
      simp [e₁, e₂])
    (by
      show (e₂.1 • e₁) ⊗ₜ[ℚ] deltaLin e₁ + (e₂.2 • e₂) ⊗ₜ[ℚ] deltaLin e₂ =
        (((e₂.1 • e₁).1 • e₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₁) + ((e₂.1 • e₁).2 • e₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₁)) +
        (((e₂.2 • e₂).1 • e₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₂) + ((e₂.2 • e₂).2 • e₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₂))
      simp [e₁, e₂])
  mul_comul := hom_ext₂
    (by
      show deltaLin (e₁ * e₁) = (e₁.1 • e₁) ⊗ₜ[ℚ] (e₁ * e₁) + (e₁.2 • e₂) ⊗ₜ[ℚ] (e₂ * e₁)
      simp [e₁, e₂])
    (by
      show deltaLin (e₁ * e₂) = (e₁.1 • e₁) ⊗ₜ[ℚ] (e₁ * e₂) + (e₁.2 • e₂) ⊗ₜ[ℚ] (e₂ * e₂)
      simp [e₁, e₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₁) = (e₂.1 • e₁) ⊗ₜ[ℚ] (e₁ * e₁) + (e₂.2 • e₂) ⊗ₜ[ℚ] (e₂ * e₁)
      simp [e₁, e₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₂) = (e₂.1 • e₁) ⊗ₜ[ℚ] (e₁ * e₂) + (e₂.2 • e₂) ⊗ₜ[ℚ] (e₂ * e₂)
      simp [e₁, e₂, Prod.mk_zero_zero])
  mul_comul' := hom_ext₂
    (by
      show deltaLin (e₁ * e₁) = (e₁ * (e₁.1 • e₁)) ⊗ₜ[ℚ] e₁ + (e₁ * (e₁.2 • e₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂])
    (by
      show deltaLin (e₁ * e₂) = (e₁ * (e₂.1 • e₁)) ⊗ₜ[ℚ] e₁ + (e₁ * (e₂.2 • e₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₁) = (e₂ * (e₁.1 • e₁)) ⊗ₜ[ℚ] e₁ + (e₂ * (e₁.2 • e₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₂) = (e₂ * (e₂.1 • e₁)) ⊗ₜ[ℚ] e₁ + (e₂ * (e₂.2 • e₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂])

/-- The swap of `ℚ × ℚ` is a Frobenius homomorphism: it is a ring automorphism preserving the
trace form, and it permutes the idempotents, so it preserves `Δ`. -/
instance swapHom_isFrobeniusHom : IsFrobeniusHom swapHom where
  one_hom := ModuleCat.hom_ext (LinearMap.ext_ring (by show swapLin (etaLin 1) = etaLin 1; simp))
  mul_hom := ModuleCat.hom_ext (TensorProduct.ext' fun (x y : ℚ × ℚ) => by
    show swapLin (x * y) = swapLin x * swapLin y
    simp)
  hom_counit := ModuleCat.hom_ext (LinearMap.ext fun (x : ℚ × ℚ) => by
    show epsLin (swapLin x) = epsLin x
    simp [add_comm])
  hom_comul := hom_ext₁
    (by
      show deltaLin (swapLin e₁) =
        swapLin (e₁.1 • e₁) ⊗ₜ[ℚ] swapLin e₁ + swapLin (e₁.2 • e₂) ⊗ₜ[ℚ] swapLin e₂
      simp [e₁, e₂, Prod.mk_zero_zero])
    (by
      show deltaLin (swapLin e₂) =
        swapLin (e₂.1 • e₁) ⊗ₜ[ℚ] swapLin e₁ + swapLin (e₂.2 • e₂) ⊗ₜ[ℚ] swapLin e₂
      simp [e₁, e₂, Prod.mk_zero_zero])

end CategoryTheory.FrobeniusIsoPrep

namespace CategoryTheory

open FrobeniusIsoPrep

/-- Model: the swap `(a, b) ↦ (b, a)` of `ℚ × ℚ` as an isomorphism of Frobenius algebras
`Pair → Pair` (Müger, Definition 3.3: an isomorphism `s` with `s ∘ v = ṽ`, `v′ = ṽ′ ∘ s`,
`(s ⊗ s) ∘ w = w̃ ∘ s`, `s ∘ w′ = w̃′ ∘ (s ⊗ s)`, here with `Q̃ = Q`). The swap is a ring
automorphism of `ℚ × ℚ` fixing the unit `(r, r)` and the trace form `a + b`, and it permutes the
idempotents `e₁, e₂`, so it preserves `Δ e_i = e_i ⊗ e_i`; it is its own inverse, and it is not
the identity (`swapFrobeniusIso_prepWitness_hom_ne_id`).
Catalogue: qt-def-isomorphism-of-frobenius-algebras-in-a-tensor-category. -/
def swapFrobeniusIso_prepWitness : FrobeniusIso Pair Pair where
  hom := swapHom
  inv := swapHom
  hom_inv_id := swapHom_comp_swapHom
  inv_hom_id := swapHom_comp_swapHom
  isFrobeniusHom := swapHom_isFrobeniusHom

/-- The model is not the identity isomorphism — in contrast with the unit object, whose
only Frobenius automorphism is the identity (`FrobeniusIso.hom_eq_id_of_tensorUnit`).
Catalogue: qt-def-isomorphism-of-frobenius-algebras-in-a-tensor-category. -/
theorem swapFrobeniusIso_prepWitness_hom_ne_id : swapFrobeniusIso_prepWitness.hom ≠ 𝟙 Pair :=
  swapHom_ne_id

/-- The model's forward map is the swap, `e₁ ↦ e₂`.
Catalogue: qt-def-isomorphism-of-frobenius-algebras-in-a-tensor-category. -/
theorem swapFrobeniusIso_prepWitness_hom_e₁ : swapFrobeniusIso_prepWitness.hom e₁ = e₂ := by
  show swapLin e₁ = e₂
  simp [e₁, e₂]

end CategoryTheory

end

namespace CategoryTheory

open MonoidalSignature

universe w

/-- Agreement with Müger's string-diagram convention (§2.5; diagrams read upwards, horizontal
juxtaposition is `⊗`, vertical stacking is composition): for `a : X → Y`, `b : Y → Z`,
`c : U → V`, `d : V → W`, the layered diagram (`MonoidalSignature.Diagram`) drawn by `Term.draw`
for `(b ∘ a) ⊗ (d ∘ c)` consists of the two strands placed side by side — the stacked composite
`a` then `b` with the wires of `U` alongside on its right, and the stacked composite `c` then
`d` with the wires of `Z` alongside on its left.
Catalogue: qt-not-string-diagram-calculus-for-monoidal-categories. -/
theorem diagram_tensor_comp_agreement {S : MonoidalSignature.{w}}
    {X Y Z U V W : FreeMonoidalCategory S.Obj} (a : S.Term X Y) (b : S.Term Y Z)
    (c : S.Term U V) (d : S.Term V W) :
    (((a.comp b).tensor (c.comp d)).draw : S.Diagram (X.tensor U) (Z.tensor W)) =
      (((whiskerRightLayer U.toList).mapPath a.draw).comp
          ((whiskerRightLayer U.toList).mapPath b.draw)).comp
        (((whiskerLeftLayer Z.toList).mapPath c.draw).comp
          ((whiskerLeftLayer Z.toList).mapPath d.draw)) := by
  simp only [Term.draw, Prefunctor.mapPath_comp]
  rfl

end CategoryTheory

