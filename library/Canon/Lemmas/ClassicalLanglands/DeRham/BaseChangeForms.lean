import Canon.ClassicalLanglands.RelativeDeRham
import Canon.Lemmas.ClassicalLanglands.DeRham.Coordinates
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Forms under extension of the ground ring

Let `A'` be an `A`-algebra, `g : L ⟶ L'` an `A`-linear map from an `A`-module to an `A'`-module
carrying a basis of `L` to a basis of `L'`, and `f : N ⟶ N'` an `A`-linear map of values. Every
form `θ` on `L` with values in `N` has exactly one extension `θ'` on `L'`, meaning
`θ' (g ∘ v) = f (θ v)`. If `N'` is the extension of scalars of `N` along `k ⟶ K`, so are the forms.
Extensions commute with the de Rham differentials when `g` and `f` respect brackets and actions.

## Main results

* `ClassicalLanglands.DeRhamForm.extendForm`: the extension.
* `ClassicalLanglands.DeRhamForm.isBaseChange_extendForm`: forms commute with extension of scalars.
* `ClassicalLanglands.DeRhamForm.extendForm_diff`: compatibility with the differential.
-/

noncomputable section

open Set.powersetCard

/-- Towers of scalars act on alternating maps through the values. -/
theorem AlternatingMap.isScalarTower {R : Type*} [CommSemiring R] {M N ι : Type*} [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {S T : Type*} [Semiring S] [Semiring T]
    [Module S N] [Module T N] [SMulCommClass R S N] [SMulCommClass R T N] [SMul S T]
    [IsScalarTower S T N] : IsScalarTower S T (M [⋀^ι]→ₗ[R] N) :=
  ⟨fun a b θ => AlternatingMap.ext fun v => smul_assoc a b (θ v)⟩

attribute [local instance] AlternatingMap.isScalarTower

namespace ClassicalLanglands.DeRhamForm

variable {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A'] {L L' : Type*} {N N' : Type*}
  [AddCommGroup N] [AddCommGroup N'] [Module A N] [Module A' N'] [Module A N']
  [IsScalarTower A A' N'] {I : Type*} [LinearOrder I] {p : ℕ}

section Extend

variable [LieRing L] [LieRing L'] [Module A L] [Module A' L'] [Module A L']
  [IsScalarTower A A' L'] (g : L →ₗ[A] L') (f : N →ₗ[A] N')

/-- A form on `L'` pulled back to the tuples from `L`, linear over the smaller ring. -/
def pullForm (θ' : L' [⋀^Fin p]→ₗ[A'] N') : L [⋀^Fin p]→ₗ[A] N' :=
  ({ θ'.toMultilinearMap.restrictScalars A with
      map_eq_zero_of_eq' := θ'.map_eq_zero_of_eq } : L' [⋀^Fin p]→ₗ[A] N').compLinearMap g

omit [LinearOrder I] in
@[simp]
theorem pullForm_apply (θ' : L' [⋀^Fin p]→ₗ[A'] N') (v : Fin p → L) :
    pullForm g θ' v = θ' fun j => g (v j) :=
  rfl

variable (b : Module.Basis I A L) (b' : Module.Basis I A' L') (hb : ∀ i, b' i = g (b i))

/-- The extension of a form along `g` and `f`, by its values on increasing tuples of the basis. -/
def extendForm : (L [⋀^Fin p]→ₗ[A] N) →ₗ[A] (L' [⋀^Fin p]→ₗ[A'] N') :=
  ((LinearEquiv.restrictScalars A (DeRhamForm.formCoords b' p).symm).toLinearMap.comp
    (f.compLeft (Set.powersetCard I p))).comp (DeRhamForm.formCoords b p).toLinearMap

include hb in
/-- The extension takes the images of the values. -/
theorem extendForm_apply (θ : L [⋀^Fin p]→ₗ[A] N) (v : Fin p → L) :
    extendForm f b b' θ (fun j => g (v j)) = f (θ v) := by
  suffices h : pullForm g (extendForm f b b' θ) = f.compAlternatingMap θ from
    (pullForm_apply g _ v).symm.trans (DFunLike.congr_fun h v)
  refine (DeRhamForm.formCoords b p).injective (funext fun s => ?_)
  rw [formCoords_apply, formCoords_apply, pullForm_apply, LinearMap.compAlternatingMap_apply]
  have h := congr_fun ((DeRhamForm.formCoords b' p).apply_symm_apply
    (f.compLeft _ (DeRhamForm.formCoords b p θ))) s
  rw [formCoords_apply, LinearMap.compLeft_apply, Function.comp_apply, formCoords_apply] at h
  rw [show (fun j => g ((b ∘ ofFinEmbEquiv.symm s) j)) = b' ∘ ofFinEmbEquiv.symm s from
    funext fun j => (hb _).symm]
  exact h

omit [Algebra A A'] [Module A N'] [IsScalarTower A A' N'] [IsScalarTower A A' L'] in
include b' hb in
/-- A form on `L'` is determined by its values on the tuples from `L`. -/
theorem eq_of_pullForm_eq {θ₁ θ₂ : L' [⋀^Fin p]→ₗ[A'] N'}
    (h : ∀ v : Fin p → L, θ₁ (fun j => g (v j)) = θ₂ fun j => g (v j)) : θ₁ = θ₂ :=
  (DeRhamForm.formCoords b' p).injective <| funext fun s => by
    rw [formCoords_apply, formCoords_apply,
      show b' ∘ ofFinEmbEquiv.symm s = fun j => g (b (ofFinEmbEquiv.symm s j)) from
        funext fun j => hb _]
    exact h _

variable (k K : Type*) [CommRing k] [CommRing K] [Algebra k K] [Algebra k A]
  [Module k N] [IsScalarTower k A N] [Module K N'] [Module k N']
  [IsScalarTower k K N'] [IsScalarTower k A N'] [SMulCommClass A k N] [SMulCommClass A' K N']
  [SMulCommClass A' k N']

omit [Module A L'] [IsScalarTower A A' L'] in
/-- Forms commute with extension of scalars when their values do. -/
theorem isBaseChange_extendForm [Finite I] (hf : IsBaseChange K (f.restrictScalars k)) :
    IsBaseChange K ((extendForm f b b' (p := p)).restrictScalars k) := by
  let e : (L [⋀^Fin p]→ₗ[A] N) ≃ₗ[k] (Set.powersetCard I p → N) :=
    (DeRhamForm.formCoords b p).restrictScalars k
  let e' : (Set.powersetCard I p → N') ≃ₗ[K] (L' [⋀^Fin p]→ₗ[A'] N') :=
    { (DeRhamForm.formCoords b' p).symm with
      map_smul' := fun c x => (DeRhamForm.formCoords b' p).injective <| funext fun s => by
        have h (y : Set.powersetCard I p → N') :=
          congr_fun ((DeRhamForm.formCoords b' p).apply_symm_apply y) s
        simp only [formCoords_apply] at h
        simp [formCoords_apply, h] }
  refine IsBaseChange.of_equiv
    (LinearEquiv.baseChange k K _ _ e ≪≫ₗ (hf.finitePow (Set.powersetCard I p)).equiv ≪≫ₗ e')
    fun θ => ?_
  simp [e, e', IsBaseChange.equiv_tmul, extendForm]
  rfl

end Extend

section Diff

variable [LieRing L] [LieRing L'] [Module A L] [Module A' L'] [Module A L']
  [IsScalarTower A A' L'] [LieRingModule L A] [LieRingModule L' A'] [LieRinehartRing A L]
  [LieRinehartRing A' L'] [LieRingModule L N] [LieRingModule L' N'] [IsFlatConnection A L N]
  [IsFlatConnection A' L' N']

/-- Extension commutes with the de Rham differential. -/
theorem extendForm_diff (g : L →ₗ[A] L') (f : N →ₗ[A] N') (b : Module.Basis I A L)
    (b' : Module.Basis I A' L') (hb : ∀ i, b' i = g (b i)) (hg : ∀ x y, g ⁅x, y⁆ = ⁅g x, g y⁆)
    (hf : ∀ x n, f ⁅x, n⁆ = ⁅g x, f n⁆) (θ : L [⋀^Fin p]→ₗ[A] N) :
    extendForm f b b' (diff p θ) = diff p (extendForm f b b' θ) :=
  eq_of_pullForm_eq g b b' hb fun v =>
    (extendForm_apply g f b b' hb _ v).trans
      (diff_map f.toAddMonoidHom g hg hf p θ _
        (fun w => (extendForm_apply g f b b' hb θ w).symm) v)

end Diff

end ClassicalLanglands.DeRhamForm

end
