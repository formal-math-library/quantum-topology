import Canon.Lemmas.ComplementaryLemmas.HolonomicParts.Restriction

/-!
# Holonomic D-modules and their open and closed parts

On a scheme of pure dimension a D-module is holonomic exactly if it is finitely generated and its
restriction to every open and closed part of pure dimension is holonomic (`isHolonomicDModule_iff`).
The right side also makes sense on schemes with parts of different dimension.

## Main results

All names are in `ComplementaryLemmas.HolonomicParts`.

* `isHolonomicDModule_iff`: the equivalence.
* `inverseImageId`: the inverse image along the identity is the identity.
* `IsClopen.functionsIso`, `IsClopen.operatorsIso`: restriction to an open and closed part takes the
  functions to the functions and the differential operators to the differential operators.
-/

universe u

noncomputable section

namespace ComplementaryLemmas.HolonomicParts

open CategoryTheory Algebra MulOpposite TensorProduct DirectImage

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- A D-module isomorphic to a holonomic one is holonomic. -/
theorem isHolonomicDModule_of_iso
    {hA : ∀ p ∈ minimalPrimes A, ringKrullDim (A ⧸ p) = ringKrullDim A}
    {M N : ModuleCat.{u} (diffOp k A)} (i : M ≅ N) (h : IsHolonomicDModule k A hA M) :
    IsHolonomicDModule k A hA N :=
  ⟨have := h.1; .equiv i.toLinearEquiv, fun j hj =>
    have := h.2 j hj
    subsingleton_ext_of_retract (.ofIso i.symm) (.refl _) j⟩

variable (k A) in
/-- The inverse image along the identity is isomorphic to the identity. -/
def inverseImageId : inverseImage (AlgHom.id k A) ≅ 𝟭 (ModuleCat.{u} (diffOp k A)) :=
  balancedTensorIso (E := diffOp k A) (T := diffOpAlong (AlgHom.id k A))
    { toFun P := ⟨P.1, P.2⟩
      invFun P := ⟨P.1, P.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl } (fun _ _ => rfl) fun _ _ => rfl

/-- **Holonomic D-modules through open and closed parts.**  On a scheme of pure dimension a D-module
is holonomic exactly if it is finitely generated and its restriction to every open and closed part
of pure dimension is holonomic. -/
theorem isHolonomicDModule_iff
    {hA : ∀ p ∈ minimalPrimes A, ringKrullDim (A ⧸ p) = ringKrullDim A}
    {M : ModuleCat.{u} (diffOp k A)} :
    IsHolonomicDModule k A hA M ↔ Module.Finite (diffOp k A) M ∧
      ∀ (B : Type u) [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
        (hB : ∀ p ∈ minimalPrimes B, ringKrullDim (B ⧸ p) = ringKrullDim B),
        Function.Surjective φ → (∃ e, IsIdempotentElem e ∧ RingHom.ker φ = Ideal.span {e}) →
          IsHolonomicDModule k B hB ((inverseImage φ).obj M) := by
  refine ⟨fun h => ⟨h.1, fun B _ _ φ hB hφ ⟨e, he, he'⟩ =>
    IsClopen.isHolonomicDModule_inverseImage ⟨hφ, he, he'⟩ M hA hB h⟩, fun ⟨_, h⟩ => ?_⟩
  refine isHolonomicDModule_of_iso ((inverseImageId k A).app M)
    (h A (AlgHom.id k A) hA Function.surjective_id ⟨0, .zero, ?_⟩)
  rw [Ideal.span_singleton_zero]
  exact (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id

namespace IsClopen

variable {φ : A →ₐ[k] B} {e : A} (h : IsClopen φ e)

/-- The restriction of the functions to an open and closed part is the module of its functions. -/
def functionsIso : (inverseImage φ).obj (ModuleCat.of (diffOp k A) A) ≅
    ModuleCat.of (diffOp k B) B :=
  let F : (inverseImage φ).obj (ModuleCat.of (diffOp k A) A) →ₗ[diffOp k B] B :=
    balancedLift (D := diffOp k A) (E := diffOp k B) (T := diffOpAlong φ)
      (M := ModuleCat.of (diffOp k A) A)
      { toFun t := t.1.toAddMonoidHom
        map_zero' := rfl
        map_add' _ _ := rfl } (fun _ _ _ => rfl) fun _ _ _ => rfl
  let G : B →+ (inverseImage φ).obj (ModuleCat.of (diffOp k A) A) :=
    AddMonoidHom.mk' (fun b => balancedMk (M := ModuleCat.of (diffOp k A) A) (diffOpAlongUnit φ)
      (h.extend b)) fun b c => by rw [map_add]; exact balancedMk_add _ _ _
  LinearEquiv.toModuleIso
    { F with
      invFun := G
      left_inv x := by
        change G (F x) = x
        induction x using balanced_induction with
        | zero => rw [map_zero, map_zero]
        | mk t a =>
          exact (balancedMk_smul (h.extendOp t) _ a).trans
            (congrArg (balancedMk · a) (h.op_extendOp_smul_unit t))
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      right_inv b := h.map_extend b }

include h in
/-- If the functions are a holonomic D-module, so are the functions on an open and closed part of
pure dimension. -/
theorem isHolonomicDModule_functions
    (hA : ∀ p ∈ minimalPrimes A, ringKrullDim (A ⧸ p) = ringKrullDim A)
    (hB : ∀ p ∈ minimalPrimes B, ringKrullDim (B ⧸ p) = ringKrullDim B)
    (hM : IsHolonomicDModule k A hA (ModuleCat.of (diffOp k A) A)) :
    IsHolonomicDModule k B hB (ModuleCat.of (diffOp k B) B) :=
  isHolonomicDModule_of_iso h.functionsIso (h.isHolonomicDModule_inverseImage _ hA hB hM)

/-- The restriction of the differential operators to an open and closed part is the module of its
differential operators. -/
def operatorsIso : (inverseImage φ).obj (ModuleCat.of (diffOp k A) (diffOp k A)) ≅
    ModuleCat.of (diffOp k B) (diffOp k B) :=
  let f : diffOpAlong φ →+ diffOp k A →+ diffOp k B :=
    ((AddMonoidHom.mul (R := diffOp k A)).compr₂ h.restrict.toAddMonoidHom).comp h.extendOp
  have hf (t : diffOpAlong φ) (d : diffOp k A) : f t d = h.restrict (h.extendOp t * d) := rfl
  let F : (inverseImage φ).obj (ModuleCat.of (diffOp k A) (diffOp k A)) →ₗ[diffOp k B]
      ModuleCat.of (diffOp k B) (diffOp k B) :=
    balancedLift (D := diffOp k A) (E := diffOp k B) (T := diffOpAlong φ)
      (M := ModuleCat.of (diffOp k A) (diffOp k A)) (N := ModuleCat.of (diffOp k B) (diffOp k B)) f
      (fun R t d => by
        change f (R • t) d = R * f t d
        rw [hf, hf, ← h.restrict_inclusion R, h.extendOp_restrict_smul, mul_assoc, map_mul])
      fun d t d' => congrArg h.restrict (mul_assoc (h.extendOp t) d d')
  let G : diffOp k B →+ (inverseImage φ).obj (ModuleCat.of (diffOp k A) (diffOp k A)) :=
    AddMonoidHom.mk' (fun R => balancedMk (M := ModuleCat.of (diffOp k A) (diffOp k A))
      (R • diffOpAlongUnit φ) (1 : diffOp k A)) fun R S => by
        rw [add_smul]; exact add_balancedMk _ _ _
  LinearEquiv.toModuleIso
    { F with
      invFun := G
      left_inv x := by
        change G (F x) = x
        induction x using balanced_induction with
        | zero => rw [map_zero, map_zero]
        | mk t d =>
          have h1 : h.restrict (h.extendOp t * d) • diffOpAlongUnit φ = op d • t := by
            rw [← h.op_smul_unit, op_mul, mul_smul, h.op_extendOp_smul_unit]
          have h2 := balancedMk_smul (E := diffOp k B) (M := ModuleCat.of (diffOp k A) (diffOp k A))
            d t (1 : diffOp k A)
          rw [← h1] at h2
          exact h2.symm.trans (congrArg (balancedMk t) (mul_one d))
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      right_inv R := (congrArg h.restrict (mul_one _)).trans (h.restrict_inclusion R) }

end IsClopen

end ComplementaryLemmas.HolonomicParts
