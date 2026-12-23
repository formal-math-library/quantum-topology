/-
Tests for the whiskerings of symmetric monoidal transformations and for the composition
homomorphism of hom bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricWhiskering
import Canon.Lemmas.Bicategory.ChaoticSkew
import Canon.Lemmas.Bicategory.DeloopFourComposite
import Canon.Lemmas.Bicategory.ThinSymmetricBundle

/-!
# Tests for whiskering and composition

* General values: the components of `Kθ` and `θF` are `K(θ_a)` and `θ_{Fa}`, those of the
  composite of `(θ, θ′)` are `K(θ_a) ≫ θ′_{H′a}`, and a pair of modifications goes to `Km` beside
  `θ₁′H′` followed by `Kθ₂` beside `m′H′`.
* Constraints: in the double delooping of `ℤ/4` whiskering with multiplication by `k` after a
  transformation multiplies its tensor and unit cells by `k`, whiskering before it keeps them,
  the cells of a composite of `(θ, θ′)` are `k q + q′` and `k (q + γ′ - γ) + (q′ + γ₂′ - γ₂)`,
  and a pair of modifications of values `c`, `c′` goes to one of value `k c + c′`.
* Order and number of factors: in the chaotic bicategory of `x ⋆ y = 2x + y + 1` the composite
  of transformations of components `1` and `2` has component `5` (`6` in the other order), a
  whiskering with the identity keeps the component, and the composite of two identity
  homomorphisms has unit comparison `0 ⋆ 0 = 1`.
* In thin bicategories `(f ≤ f′, g ≤ g′)` goes to `g f ≤ g′ f′`; composition does not make a
  1-cell against the order.
-/

namespace CategoryTheory.Bicategory.SymmetricWhiskeringSanity

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

open SymmetricMonoidalTransformation

section General

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}
  {M'' : SymMonBicat.{w₃, v₃, u₃}} {H H' : SymmetricMonoidalHomomorphism M M'}
  {K K' : SymmetricMonoidalHomomorphism M' M''}

/-- The component of `Kθ` at `a` is `K(θ_a)`. -/
theorem postWhisker_app (θ : SymmetricMonoidalTransformation H H') (a : M.carrier) :
    (θ.postWhisker K).app a = K.map (θ.app a) :=
  rfl

/-- The component of `θF` at `a` is `θ_{Fa}`. -/
theorem preWhisker_app (θ : SymmetricMonoidalTransformation K K') (a : M.carrier) :
    (preWhisker H θ).app a = θ.app (H.obj a) :=
  rfl

/-- Composition sends `(H, K)` to the composite homomorphism `KH`. -/
theorem composition_obj :
    (SymMonBicat.composition M M' M'').obj (H, K) = H.comp K :=
  rfl

/-- The component of the composite of `(θ, θ′)` at `a` is `K(θ_a) ≫ θ′_{H′a}`. -/
theorem composition_map_app (θ : H ⟶ H') (θ' : K ⟶ K') (a : M.carrier) :
    ((SymMonBicat.composition M M' M'').map (θ ×ₘ θ')).app a =
      K.map (θ.app a) ≫ θ'.app (H'.obj a) :=
  rfl

/-- A pair of modifications goes to `K(m_a) ▷ θ₁′ ≫ K(θ₂) ◁ m′_{H′a}` at `a`. -/
theorem composition_map₂_app {θ₁ θ₂ : H ⟶ H'} {θ₁' θ₂' : K ⟶ K'} (m : θ₁ ⟶ θ₂) (m' : θ₁' ⟶ θ₂')
    (a : M.carrier) :
    ((SymMonBicat.composition M M' M'').map₂
        (show (θ₁ ×ₘ θ₁' : (H, K) ⟶ (H', K')) ⟶ θ₂ ×ₘ θ₂' from m ×ₘ m')).app a =
      K.map₂ (m.app a) ▷ θ₁'.app (H'.obj a) ≫ K.map (θ₂.app a) ◁ m'.app (H'.obj a) :=
  rfl

end General

section Deloop

open DeloopFour

variable (p m y p' m' y' p'' m'' y'' k g g₁ q k₂ g₂ g₃ q₂ : ZMod 4)

/-- Whiskering with `(k₂; γ₂)` after `symTrans … q` multiplies its cells by `k₂`. -/
theorem deloop_postWhisker_cells :
    val (((symTrans p m y p' m' y' k g g₁ q).postWhisker
        (symHom p' m' y' p'' m'' y'' k₂ g₂)).tensorMod pt pt).hom = k₂ * q ∧
      val ((symTrans p m y p' m' y' k g g₁ q).postWhisker
        (symHom p' m' y' p'' m'' y'' k₂ g₂)).unitMod.hom = k₂ * (q + g₁ - g) := by
  constructor
  · show (0 : ZMod 4) + (0 + (0 + ((0 + (k₂ * q + 0)) + 0))) = k₂ * q
    ring
  · show (0 : ZMod 4) + (0 + k₂ * (q + g₁ - g)) = k₂ * (q + g₁ - g)
    ring

/-- Whiskering with `(k; γ)` before `symTrans … q₂` keeps its cells. -/
theorem deloop_preWhisker_cells :
    val ((preWhisker (symHom p m y p' m' y' k g)
        (symTrans p' m' y' p'' m'' y'' k₂ g₂ g₃ q₂)).tensorMod pt pt).hom = q₂ ∧
      val (preWhisker (symHom p m y p' m' y' k g)
        (symTrans p' m' y' p'' m'' y'' k₂ g₂ g₃ q₂)).unitMod.hom = q₂ + g₃ - g₂ := by
  constructor
  · show (0 : ZMod 4) + (q₂ + (0 + (0 + 0))) = q₂
    ring
  · show (0 : ZMod 4) + (0 + (0 + (q₂ + g₃ - g₂))) = _
    ring

/-- The cells of the composite of `(symTrans … q, symTrans … q₂)`: `k₂ q + q₂` and
`k₂ (q + γ′ - γ) + (q₂ + γ₂′ - γ₂)`. -/
theorem deloop_composition_cells :
    val (((SymMonBicat.composition (sym p m y) (sym p' m' y') (sym p'' m'' y'')).map
        ((show symHom p m y p' m' y' k g ⟶ symHom p m y p' m' y' k g₁ from
            symTrans p m y p' m' y' k g g₁ q) ×ₘ
          (show symHom p' m' y' p'' m'' y'' k₂ g₂ ⟶ symHom p' m' y' p'' m'' y'' k₂ g₃ from
            symTrans p' m' y' p'' m'' y'' k₂ g₂ g₃ q₂))).tensorMod pt pt).hom = k₂ * q + q₂ ∧
      val ((SymMonBicat.composition (sym p m y) (sym p' m' y') (sym p'' m'' y'')).map
        ((show symHom p m y p' m' y' k g ⟶ symHom p m y p' m' y' k g₁ from
            symTrans p m y p' m' y' k g g₁ q) ×ₘ
          (show symHom p' m' y' p'' m'' y'' k₂ g₂ ⟶ symHom p' m' y' p'' m'' y'' k₂ g₃ from
            symTrans p' m' y' p'' m'' y'' k₂ g₂ g₃ q₂))).unitMod.hom =
        k₂ * (q + g₁ - g) + (q₂ + g₃ - g₂) := by
  constructor
  · show (0 : ZMod 4) + (0 + ((0 + (q₂ + (0 + (0 + 0)))) + (0 +
        ((0 + (0 + (0 + ((0 + (k₂ * q + 0)) + 0)))) + 0)))) = k₂ * q + q₂
    ring
  · show (0 : ZMod 4) + ((0 + (0 + k₂ * (q + g₁ - g))) + (0 + (0 + (0 + (q₂ + g₃ - g₂))))) =
        k₂ * (q + g₁ - g) + (q₂ + g₃ - g₂)
    ring

/-- A pair of modifications of values `c` and `c′` goes to one of value `k₂ c + c′`: here the
values are forced to be `q - q′` and `q₂ - q₂′`. -/
theorem deloop_composition_map₂_val (q' q₂' : ZMod 4)
    (μ : (show symHom p m y p' m' y' k g ⟶ symHom p m y p' m' y' k g₁ from
        symTrans p m y p' m' y' k g g₁ q) ⟶ symTrans p m y p' m' y' k g g₁ q')
    (ν : (show symHom p' m' y' p'' m'' y'' k₂ g₂ ⟶ symHom p' m' y' p'' m'' y'' k₂ g₃ from
        symTrans p' m' y' p'' m'' y'' k₂ g₂ g₃ q₂) ⟶
          symTrans p' m' y' p'' m'' y'' k₂ g₂ g₃ q₂') :
    val ((Modification.hcomp μ ν).app pt) = k₂ * (q - q') + (q₂ - q₂') := by
  rw [← monoidalModification_symTrans_val p m y p' m' y' k g g₁ q q' μ.toMonoidalModification,
    ← monoidalModification_symTrans_val p' m' y' p'' m'' y'' k₂ g₂ g₃ q₂ q₂'
      ν.toMonoidalModification]
  rfl

end Deloop

section Chaotic

open ChaoticSymmetric

/-- The composite takes `Kθ` first: components `1` and `2` give `1 ⋆ 2 = 5`; the other order
would give `6`. -/
theorem skew_composition_app (a : skewSym.carrier) :
    (elt (((SymMonBicat.composition skewSym skewSym skewSym).map
      ((show SymMonBicat.idHom skewSym ⟶ SymMonBicat.idHom skewSym from skewTrans ⟨1⟩) ×ₘ
        (show SymMonBicat.idHom skewSym ⟶ SymMonBicat.idHom skewSym from skewTrans ⟨2⟩))).app
      a)).as = 5 :=
  rfl

/-- The two factors of a pair in the other order give the other value. -/
theorem skew_composition_app_swap (a : skewSym.carrier) :
    (elt ((hcomp (skewTrans ⟨2⟩) (skewTrans ⟨1⟩)).app a)).as = 6 :=
  rfl

/-- Whiskering after with the identity homomorphism keeps the component. -/
theorem skew_postWhisker_app (n : ℕ) (a : skewSym.carrier) :
    (elt (((skewTrans ⟨n⟩).postWhisker (SymMonBicat.idHom skewSym)).app a)).as = n :=
  rfl

/-- Whiskering before with the identity homomorphism keeps the component. -/
theorem skew_preWhisker_app (n : ℕ) (a : skewSym.carrier) :
    (elt ((preWhisker (SymMonBicat.idHom skewSym) (skewTrans ⟨n⟩)).app a)).as = n :=
  rfl

/-- The composite of two identity homomorphisms has the unit comparison `0 ⋆ 0 = 1`: no further
factor enters. -/
theorem skew_composition_obj :
    (elt ((SymMonBicat.composition skewSym skewSym skewSym).obj
      (SymMonBicat.idHom skewSym, SymMonBicat.idHom skewSym)).ι.hom).as = 1 :=
  rfl

end Chaotic

section Thin

/-- `id ≤ double` composed with itself is `id ≤ double ∘ double`; there is no 1-cell in the
other direction, at the object `1` already. -/
theorem thin_composition :
    Nonempty ((SymMonBicat.composition _ _ _).obj
        (ThinModel.symHom (OrderAddMonoidHom.id ℕ), ThinModel.symHom (OrderAddMonoidHom.id ℕ)) ⟶
      (SymMonBicat.composition _ _ _).obj
        (ThinModel.symHom ThinModel.double, ThinModel.symHom ThinModel.double)) ∧
      ¬ Nonempty ((SymMonBicat.composition _ _ _).obj
          (ThinModel.symHom ThinModel.double, ThinModel.symHom ThinModel.double) ⟶
        (SymMonBicat.composition _ _ _).obj
          (ThinModel.symHom (OrderAddMonoidHom.id ℕ),
            ThinModel.symHom (OrderAddMonoidHom.id ℕ))) := by
  refine ⟨⟨(SymMonBicat.composition _ _ _).map
    ((show _ ⟶ ThinModel.symHom ThinModel.double from
        ThinModel.symTrans _ _ fun a => Nat.le_add_right a a) ×ₘ
      (show _ ⟶ ThinModel.symHom ThinModel.double from
        ThinModel.symTrans _ _ fun a => Nat.le_add_right a a))⟩, fun ⟨θ⟩ => ?_⟩
  have h : (1 + 1) + (1 + 1) ≤ (1 : ℕ) := CategoryTheory.leOfHom (θ.app ⟨1⟩).as
  omega

end Thin

end CategoryTheory.Bicategory.SymmetricWhiskeringSanity
