/-
The regular representation of G × G on the functions of an affine group G and matrix
coefficients.
-/
import Canon.Comodule.Category
import Canon.Lemmas.AffineGroup.InfinitesimalAction
import Canon.Lemmas.ClassicalLanglands.Representation.PeterWeyl
import Canon.Lemmas.Comodule.Dual
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# The regular representation of `G × G` and matrix coefficients

Let `G = Spec H` be an affine group scheme over a field `k`. The coordinate ring of `G × G` is
`H ⊗ H`, so a representation of `G × G` of any dimension is a comodule over `H ⊗ H`. The group
`G × G` acts on `H` by `((g₁, g₂) • f)(x) = f(g₁⁻¹ x g₂)` and on `V^∨ ⊗ V` factor by factor, for a
finite-dimensional representation `V`. Sending `φ ⊗ v` to the function `x ↦ φ(x v)` intertwines
the two actions.

## Main definitions

* `HopfAlgebra.biregular`: the representation of `G × G` on `H`.
* `FDComod.dual`: the contragredient representation.
* `FDComod.dualTensorSelf`: `V^∨ ⊗ V` as a representation of `G × G`.
* `FDComod.matrixCoefficient`, `FDComod.matrixCoefficientHom`: the matrix coefficients.
* `Comod.directSum`: the direct sum of a family of comodules.
* `FDComod.matrixCoefficientSum`: the matrix coefficients of a family of representations, on
  the direct sum.
-/

noncomputable section

open scoped TensorProduct DirectSum

open CategoryTheory Coalgebra

universe u v w

namespace Comod

section Commuting

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Bialgebra k A] {B : Type v} [CommRing B]
  [Bialgebra k B] {V : Type w} [AddCommGroup V] [Module k V]

/-- Two commuting coactions, over `A` and over `B`, make one over `A ⊗ B`: first coact over `B`,
then over `A`. -/
def pairCoact (α : V →ₗ[k] V ⊗[k] A) (β : V →ₗ[k] V ⊗[k] B) : V →ₗ[k] V ⊗[k] (A ⊗[k] B) :=
  (TensorProduct.assoc k V A B).toLinearMap ∘ₗ α.rTensor B ∘ₗ β

theorem pairCoact_apply (α : V →ₗ[k] V ⊗[k] A) (β : V →ₗ[k] V ⊗[k] B) (v : V) :
    pairCoact α β v = TensorProduct.assoc k V A B (α.rTensor B (β v)) := rfl

theorem pairCoact_coassoc (α : V →ₗ[k] V ⊗[k] A) (β : V →ₗ[k] V ⊗[k] B)
    (hα : (TensorProduct.assoc k V A A).toLinearMap ∘ₗ α.rTensor A ∘ₗ α =
      (comul (R := k) (A := A)).lTensor V ∘ₗ α)
    (hβ : (TensorProduct.assoc k V B B).toLinearMap ∘ₗ β.rTensor B ∘ₗ β =
      (comul (R := k) (A := B)).lTensor V ∘ₗ β)
    (h : β.rTensor A ∘ₗ α = (TensorProduct.rightComm k V A B).toLinearMap ∘ₗ α.rTensor B ∘ₗ β) :
    (TensorProduct.assoc k V (A ⊗[k] B) (A ⊗[k] B)).toLinearMap ∘ₗ
        (pairCoact α β).rTensor (A ⊗[k] B) ∘ₗ pairCoact α β =
      (comul (R := k) (A := A ⊗[k] B)).lTensor V ∘ₗ pairCoact α β := by
  ext v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pairCoact_apply]
  -- Move the two coactions over `A` next to each other.
  have step : ∀ t : V ⊗[k] B,
      (pairCoact α β).rTensor (A ⊗[k] B) (TensorProduct.assoc k V A B (α.rTensor B t)) =
        TensorProduct.assoc k (V ⊗[k] (A ⊗[k] B)) A B
          ((((TensorProduct.assoc k V A B).toLinearMap.rTensor A) ∘ₗ
            (TensorProduct.rightComm k (V ⊗[k] A) A B).toLinearMap).rTensor B
          ((((α.rTensor A) ∘ₗ α).rTensor B ∘ₗ β).rTensor B t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w b =>
      simp only [LinearMap.rTensor_tmul]
      have hw : ∀ s : V ⊗[k] B,
          (α.rTensor B).rTensor A (TensorProduct.rightComm k V A B (α.rTensor B s)) =
            TensorProduct.rightComm k (V ⊗[k] A) A B (((α.rTensor A) ∘ₗ α).rTensor B s) := by
        intro s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x c =>
          simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply]
          generalize α x = q
          induction q using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
          | tmul y a => simp
      have hn : ∀ q : V ⊗[k] A,
          (pairCoact α β).rTensor (A ⊗[k] B) (TensorProduct.assoc k V A B (q ⊗ₜ b)) =
            TensorProduct.assoc k (V ⊗[k] (A ⊗[k] B)) A B
              ((TensorProduct.assoc k V A B).toLinearMap.rTensor A
                ((α.rTensor B).rTensor A (β.rTensor A q)) ⊗ₜ b) := by
        intro q
        induction q using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
        | tmul y a => simp [pairCoact_apply]
      have hh := LinearMap.congr_fun h w
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hh
      rw [hn, hh, hw]
      simp
  rw [step]
  -- Both coactions are now applied twice; use coassociativity of each.
  have hβ' : β.rTensor B (β v) = (TensorProduct.assoc k V B B).symm
      ((comul (R := k) (A := B)).lTensor V (β v)) := by
    rw [LinearEquiv.eq_symm_apply]
    exact LinearMap.congr_fun hβ v
  have hα' : ∀ x, (α.rTensor A) (α x) = (TensorProduct.assoc k V A A).symm
      ((comul (R := k) (A := A)).lTensor V (α x)) := fun x => by
    rw [LinearEquiv.eq_symm_apply]
    exact LinearMap.congr_fun hα x
  rw [LinearMap.rTensor_comp B ((α.rTensor A ∘ₗ α).rTensor B) β, LinearMap.comp_apply, hβ']
  generalize β v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w b =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    generalize hs : comul (R := k) b = s
    have : ∀ (q : V ⊗[k] A) (r : B ⊗[k] B),
        TensorProduct.assoc k (V ⊗[k] (A ⊗[k] B)) A B
            (((TensorProduct.assoc k V A B).toLinearMap.rTensor A ∘ₗ
              (TensorProduct.rightComm k (V ⊗[k] A) A B).toLinearMap).rTensor B
              ((TensorProduct.assoc k ((V ⊗[k] A) ⊗[k] A) B B).symm
                ((TensorProduct.assoc k V A A).symm ((comul (R := k) (A := A)).lTensor V q) ⊗ₜ r))) =
          (TensorProduct.assoc k V (A ⊗[k] B) (A ⊗[k] B)).symm
            ((TensorProduct.tensorTensorTensorComm k A A B B).toLinearMap.lTensor V
              (TensorProduct.assoc k V (A ⊗[k] A) (B ⊗[k] B)
                ((comul (R := k) (A := A)).lTensor V q ⊗ₜ r))) := by
      intro q r
      induction q using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
      | tmul y a =>
        simp only [LinearMap.lTensor_tmul]
        generalize comul (R := k) a = d
        induction d using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hp, hq]
        | tmul a₁ a₂ =>
          induction r using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
          | tmul b₁ b₂ => simp
    have nat : ∀ r : B ⊗[k] B, ((α.rTensor A ∘ₗ α).rTensor B).rTensor B
        ((TensorProduct.assoc k V B B).symm (w ⊗ₜ r)) =
        (TensorProduct.assoc k ((V ⊗[k] A) ⊗[k] A) B B).symm
          ((α.rTensor A (α w)) ⊗ₜ r) := by
      intro r
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
      | tmul b₁ b₂ => simp
    rw [nat, hα', this, LinearEquiv.apply_symm_apply, ← hs]
    generalize α w = q
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
    | tmul y a =>
      simp [TensorProduct.comul_def, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]

theorem pairCoact_counit (α : V →ₗ[k] V ⊗[k] A) (β : V →ₗ[k] V ⊗[k] B)
    (hα : (Coalgebra.counit (R := k) (A := A)).lTensor V ∘ₗ α = (TensorProduct.mk k V k).flip 1)
    (hβ : (Coalgebra.counit (R := k) (A := B)).lTensor V ∘ₗ β = (TensorProduct.mk k V k).flip 1) :
    (Coalgebra.counit (R := k) (A := A ⊗[k] B)).lTensor V ∘ₗ pairCoact α β =
      (TensorProduct.mk k V k).flip 1 := by
  rw [← hβ]
  ext v
  simp only [LinearMap.comp_apply, pairCoact_apply]
  induction β v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w b =>
    have h := LinearMap.congr_fun hα w
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at h
    calc _ = Coalgebra.counit (R := k) b • (Coalgebra.counit (R := k) (A := A)).lTensor V (α w) := by
          simp only [LinearMap.rTensor_tmul]
          induction α w using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, smul_add, hx, hy]
          | tmul y a =>
            simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.counit_def]
            simp [← TensorProduct.tmul_smul, mul_comm]
      _ = _ := by rw [h, LinearMap.lTensor_tmul, ← TensorProduct.tmul_smul, smul_eq_mul, mul_one]

end Commuting

section DirectSum

variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A] [Coalgebra k A]
  {ι : Type w}

open Classical in
/-- The coaction on the direct sum of a family of comodules, summand by summand. -/
def directSumCoact {ι : Type w} (M : ι → Comod.{u, v, w} k A) :
    (⨁ i, M i) →ₗ[k] (⨁ i, M i) ⊗[k] A :=
  DirectSum.toModule k ι _ fun i => (DirectSum.lof k ι (fun i => M i) i).rTensor A ∘ₗ (M i).coact

theorem directSumCoact_lof [DecidableEq ι] (M : ι → Comod.{u, v, w} k A) (i : ι) (m : M i) :
    directSumCoact M (DirectSum.lof k ι (fun i => M i) i m) =
      (DirectSum.lof k ι (fun i => M i) i).rTensor A ((M i).coact m) := by
  rename_i d
  rw [Subsingleton.elim d (Classical.decEq ι), directSumCoact, DirectSum.toModule_lof]
  rfl

/-- The direct sum of a family of comodules, of any size: the direct sum of the vector spaces,
each summand carrying its own coaction.

See more: standard textbooks -/
def directSum (M : ι → Comod.{u, v, w} k A) : Comod.{u, v, w} k A where
  carrier := ⨁ i, M i
  coact := directSumCoact M
  coassoc := by
    classical
    refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun m => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, directSumCoact_lof]
    have h : ∀ t : M i ⊗[k] A,
        TensorProduct.assoc k (⨁ i, M i) A A ((directSumCoact M).rTensor A
          ((DirectSum.lof k ι (fun i => M i) i).rTensor A t)) =
        (DirectSum.lof k ι (fun i => M i) i).rTensor (A ⊗[k] A)
          (TensorProduct.assoc k (M i) A A ((M i).coact.rTensor A t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul w a =>
        simp only [LinearMap.rTensor_tmul, directSumCoact_lof]
        induction (M i).coact w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
        | tmul p q => simp
    rw [h, Comod.coassoc_apply]
    exact (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor _ _ _) _).trans
      (LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor _ _ _) _).symm
  counit := by
    classical
    refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun m => ?_
    simp only [LinearMap.comp_apply, directSumCoact_lof]
    rw [← LinearMap.comp_apply ((Coalgebra.counit (R := k) (A := A)).lTensor _),
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
      Comod.counit_apply]
    simp

open Classical in
/-- Morphisms out of the summands together make one out of the direct sum. -/
def directSumDesc {M : ι → Comod.{u, v, w} k A} {P : Comod.{u, v, w} k A} (f : ∀ i, M i ⟶ P) :
    directSum M ⟶ P :=
  ofHom (DirectSum.toModule k ι P fun i => Hom.toLinearMap (f i))
    (DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => by
      let g : ∀ i, M i →ₗ[k] P := fun i => Hom.toLinearMap (f i)
      have hg : DirectSum.toModule k ι P g ∘ₗ DirectSum.lof k ι (fun i => M i) i = g i :=
        LinearMap.ext fun y => by rw [LinearMap.comp_apply, DirectSum.toModule_lof]
      change P.coact (DirectSum.toModule k ι P g (DirectSum.lof k ι (fun i => M i) i x)) =
        (DirectSum.toModule k ι P g).rTensor A
          (directSumCoact M (DirectSum.lof k ι (fun i => M i) i x))
      rw [directSumCoact_lof, DirectSum.toModule_lof, ← LinearMap.rTensor_comp_apply, hg]
      exact LinearMap.congr_fun (Hom.comm (f i)) x)

end DirectSum

end Comod

namespace HopfAlgebra

variable (k : Type u) [Field k] (H : Type v) [CommRing H] [HopfAlgebra k H]

/-- The action `(g • f)(x) = f(g⁻¹ x)` on functions, as a coaction: `f ↦ f₂ ⊗ S f₁`. -/
def leftTranslationCoact : H →ₗ[k] H ⊗[k] H :=
  (antipode k (A := H)).lTensor H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
    comul (R := k) (A := H)

theorem leftTranslationCoact_coassoc :
    (TensorProduct.assoc k H H H).toLinearMap ∘ₗ (leftTranslationCoact k H).rTensor H ∘ₗ
        leftTranslationCoact k H =
      (comul (R := k) (A := H)).lTensor H ∘ₗ leftTranslationCoact k H := by
  ext f
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, leftTranslationCoact]
  -- Both sides are one rearrangement of the twice iterated comultiplication.
  let G : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] (H ⊗[k] H) :=
    (TensorProduct.map (antipode k (A := H)) (antipode k (A := H))).lTensor H ∘ₗ
      (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
        (TensorProduct.comm k H H).toLinearMap.rTensor H ∘ₗ
          (TensorProduct.comm k H (H ⊗[k] H)).toLinearMap
  trans G ((comul (R := k) (A := H)).lTensor H (comul (R := k) f))
  · induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.comp_apply, LinearEquiv.coe_coe, G]
      induction comul (R := k) b using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul c d => simp
  · rw [← Coalgebra.coassoc_apply]
    induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        Hopf.comul_antipode]
      induction comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
      | tmul c d => simp [G]

theorem leftTranslationCoact_counit :
    (counit (R := k) (A := H)).lTensor H ∘ₗ leftTranslationCoact k H =
      (TensorProduct.mk k H k).flip 1 := by
  ext f
  have h := congrArg (TensorProduct.comm k k H) (Coalgebra.rTensor_counit_comul (R := k) f)
  simp only [TensorProduct.comm_tmul] at h
  refine Eq.trans ?_ h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, leftTranslationCoact]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

theorem comul_rTensor_leftTranslationCoact :
    (comul (R := k) (A := H)).rTensor H ∘ₗ leftTranslationCoact k H =
      (TensorProduct.rightComm k H H H).toLinearMap ∘ₗ (leftTranslationCoact k H).rTensor H ∘ₗ
        comul (R := k) (A := H) := by
  ext f
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, leftTranslationCoact]
  let G : H ⊗[k] (H ⊗[k] H) →ₗ[k] (H ⊗[k] H) ⊗[k] H :=
    (antipode k (A := H)).lTensor (H ⊗[k] H) ∘ₗ (TensorProduct.comm k H (H ⊗[k] H)).toLinearMap
  trans G ((comul (R := k) (A := H)).lTensor H (comul (R := k) f))
  · induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [G]
  · rw [← Coalgebra.coassoc_apply]
    induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul c d => simp [G]

/-- The representation of `G × G` on the functions of `G = Spec H`, with
`((g₁, g₂) • f)(x) = f(g₁⁻¹ x g₂)`: a comodule over `H ⊗ H`, usually of infinite dimension, with
coaction `f ↦ f₂ ⊗ (S f₁ ⊗ f₃)` in Sweedler's notation.

See more: standard textbooks -/
def biregular : Comod.{u, v, v} k (H ⊗[k] H) where
  carrier := H
  coact := Comod.pairCoact (leftTranslationCoact k H) (comul (R := k) (A := H))
  coassoc := Comod.pairCoact_coassoc _ _ (leftTranslationCoact_coassoc k H) Coalgebra.coassoc
    (comul_rTensor_leftTranslationCoact k H)
  counit := Comod.pairCoact_counit _ _ (leftTranslationCoact_counit k H)
    (LinearMap.ext Coalgebra.lTensor_counit_comul)

end HopfAlgebra

namespace FDComod

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] (M : FDComod k H)

/-- The coaction on the dual space with `(g φ)(v) = φ(g⁻¹ v)`: under `M^∨ ⊗ H = Hom(M, H)` it
sends `φ` to `v ↦ S (φ v₀ • v₁)`. -/
def dualCoact : Module.Dual k M →ₗ[k] Module.Dual k M ⊗[k] H :=
  (dualTensorHomEquiv k M H).symm.toLinearMap ∘ₗ
    LinearMap.llcomp k M H H (HopfAlgebra.antipode k) ∘ₗ TensorProduct.curry (coeffTensor M)

/-- The dual coaction on a dual basis is given by the transposed matrix with antipode. -/
theorem dualCoact_coord {d : ℕ} (b : Module.Basis (Fin d) k M) (j : Fin d) :
    dualCoact M (b.coord j) =
      ∑ i, b.coord i ⊗ₜ[k] HopfAlgebra.antipode k (coeff M b j i) := by
  apply (dualTensorHomEquiv k M H).injective
  simp only [dualCoact, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  refine b.ext fun l => ?_
  have h : coeffMap M (b.coord j) (b l) = coeff M b j l := by
    rw [coeffMap_apply, coact_basis M b l]
    simp [Finsupp.single_apply]
  simp [h, Finsupp.single_apply]

/-- The contragredient `M^∨` of a finite-dimensional representation `M` of `G = Spec H`: the dual
space with `(g φ)(v) = φ(g⁻¹ v)`.

See more: standard textbooks -/
def dual : FDComod k H where
  carrier := Module.Dual k M
  coact := dualCoact M
  coassoc := by
    refine (Module.finBasis k M).dualBasis.ext fun j => ?_
    simp only [Module.Basis.coe_dualBasis, LinearMap.comp_apply, dualCoact_coord, map_sum,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      (isComatrix_coeff M (Module.finBasis k M)).transpose_antipode.1]
    exact Finset.sum_comm
  counit := by
    refine (Module.finBasis k M).dualBasis.ext fun j => ?_
    simp [Module.Basis.coe_dualBasis, dualCoact_coord,
      (isComatrix_coeff M (Module.finBasis k M)).2, TensorProduct.tmul_ite]

/-- The representation `M^∨ ⊗ M` of `G × G`, the first group acting on `M^∨` and the second on
`M`.

See more: standard textbooks -/
def dualTensorSelf : FDComod k (H ⊗[k] H) :=
  AffineGroup.boxTensor (dual M) M

/-- The matrix coefficient map `M^∨ ⊗ M → k[G]`, sending `φ ⊗ v` to the function `x ↦ φ(x v)`,
which is `φ v₀ • v₁` for the coaction `v ↦ v₀ ⊗ v₁`.

See more: standard textbooks -/
def matrixCoefficient : Module.Dual k M ⊗[k] M →ₗ[k] H :=
  coeffTensor M

/-- The matrix coefficient of a pure tensor. -/
theorem matrixCoefficient_tmul (φ : Module.Dual k M) (v : M) :
    matrixCoefficient M (φ ⊗ₜ v) = TensorProduct.lid k H (φ.rTensor H (M.coact v)) :=
  rfl

/-- Matrix coefficients intertwine the two actions of `G × G`. -/
theorem matrixCoefficient_comm :
    Comod.pairCoact (HopfAlgebra.leftTranslationCoact k H) (comul (R := k) (A := H)) ∘ₗ
        matrixCoefficient M =
      (matrixCoefficient M).rTensor (H ⊗[k] H) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k (Module.Dual k M) H M H).toLinearMap ∘ₗ
          TensorProduct.map (dualCoact M) M.coact := by
  refine ((Module.finBasis k M).dualBasis.tensorProduct (Module.finBasis k M)).ext fun ⟨a, c⟩ => ?_
  set b := Module.finBasis k M
  have hb : ∀ i j, matrixCoefficient M (b.coord i ⊗ₜ b j) = coeff M b i j := fun i j => by
    rw [matrixCoefficient_tmul, coact_basis M b j]
    simp [Finsupp.single_apply]
  have hc := (isComatrix_coeff M b).1
  simp only [Module.Basis.tensorProduct_apply, Module.Basis.coe_dualBasis, LinearMap.comp_apply]
  rw [hb]
  rw [TensorProduct.map_tmul, LinearEquiv.coe_coe]
  rw [Comod.pairCoact_apply, hc, dualCoact_coord, coact_basis M b c]
  simp only [HopfAlgebra.leftTranslationCoact, map_sum, LinearMap.rTensor_tmul,
    LinearMap.comp_apply, hc, LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.assoc_tmul,
    TensorProduct.tensorTensorTensorComm_tmul, hb]

/-- The matrix coefficient map as a morphism of representations of `G × G`.

See more: standard textbooks -/
def matrixCoefficientHom {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    (M : FDComod k H) : (dualTensorSelf M).toComod ⟶ HopfAlgebra.biregular k H :=
  Comod.ofHom (matrixCoefficient M) (matrixCoefficient_comm M)

section Sum

variable {k H ι : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (V : ι → FDComod k H)

/-- For a family `V` of representations of `G`, the matrix coefficient maps together, as a
morphism from the direct sum of the `(V i)^∨ ⊗ V i` to `k[G]` of representations of `G × G`.

See more: standard textbooks -/
def matrixCoefficientSum :
    Comod.directSum (fun i => (dualTensorSelf (V i)).toComod) ⟶ HopfAlgebra.biregular k H :=
  Comod.directSumDesc fun i => matrixCoefficientHom (V i)

end Sum

end FDComod
