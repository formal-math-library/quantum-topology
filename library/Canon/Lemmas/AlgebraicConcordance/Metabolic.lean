/-
Metabolisers of bilinear forms with nondegenerate skew part, over a field.
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Cancellation of metabolic forms

Let `B` be a bilinear form on a finite-dimensional vector space whose skew part `B - B.flip` is
nondegenerate.  A metaboliser is a subspace of half the dimension on which `B` vanishes; it is a
Lagrangian of the skew part.  The sum of a metabolic form and a form `C` is metabolic only if `C`
is, which is the cancellation behind algebraic concordance.

## Main definitions

* `AlgConc.HasMetaboliser B`: `B` vanishes on a subspace of half the dimension.
* `AlgConc.Witt B C`: the form `B ⊕ (-C)` has a metaboliser.
* `AlgConc.prodForm B C`: the orthogonal sum.

## Main results

* `AlgConc.HasMetaboliser.cancel`: cancellation.
* `AlgConc.Witt.refl`, `AlgConc.Witt.symm`, `AlgConc.Witt.trans`.

This file contains lemmas and auxiliary definitions only.
-/

open Module

namespace AlgConc

variable {k : Type*} [Field k]
  {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The orthogonal sum of two bilinear forms. -/
def prodForm (B : LinearMap.BilinForm k V) (C : LinearMap.BilinForm k W) :
    LinearMap.BilinForm k (V × W) :=
  B.comp (LinearMap.fst k V W) (LinearMap.fst k V W) +
    C.comp (LinearMap.snd k V W) (LinearMap.snd k V W)

/-- The value of the orthogonal sum. -/
@[simp] theorem prodForm_apply (B : LinearMap.BilinForm k V) (C : LinearMap.BilinForm k W)
    (x y : V × W) : prodForm B C x y = B x.1 y.1 + C x.2 y.2 := rfl

/-- The skew part of a form is nondegenerate. -/
def IsSkewUnimodular (B : LinearMap.BilinForm k V) : Prop :=
  ∀ x, (∀ y, B x y = B y x) → x = 0

/-- The form vanishes on a subspace of half the dimension. -/
def HasMetaboliser (B : LinearMap.BilinForm k V) : Prop :=
  ∃ L : Submodule k V, (∀ x ∈ L, ∀ y ∈ L, B x y = 0) ∧ 2 * finrank k L = finrank k V

/-- Two forms are Witt equivalent when the first plus the negative of the second has a
metaboliser. -/
def Witt (B : LinearMap.BilinForm k V) (C : LinearMap.BilinForm k W) : Prop :=
  HasMetaboliser (prodForm B (-C))

/-- The sum of two forms with nondegenerate skew part has nondegenerate skew part. -/
theorem IsSkewUnimodular.prod {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm k W}
    (hB : IsSkewUnimodular B) (hC : IsSkewUnimodular C) : IsSkewUnimodular (prodForm B C) := by
  rintro ⟨x, z⟩ h
  refine Prod.ext (hB x fun y => ?_) (hC z fun y => ?_)
  · simpa using h (y, 0)
  · simpa using h (0, y)

/-- The negative of a form with nondegenerate skew part has nondegenerate skew part. -/
theorem IsSkewUnimodular.neg {B : LinearMap.BilinForm k V} (hB : IsSkewUnimodular B) :
    IsSkewUnimodular (-B) :=
  fun x h => hB x fun y => by simpa using h y

/-- The dimension of a product of subspaces. -/
theorem finrank_prod_submodule [FiniteDimensional k V] [FiniteDimensional k W]
    (L : Submodule k V) (M : Submodule k W) :
    finrank k (L.prod M) = finrank k L + finrank k M := by
  rw [← Module.finrank_prod]
  exact LinearEquiv.finrank_eq
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

section Finite

variable [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]

omit [FiniteDimensional k V] in
/-- The skew part of a form with nondegenerate skew part is nondegenerate. -/
theorem IsSkewUnimodular.nondegenerate {B : LinearMap.BilinForm k V} (hB : IsSkewUnimodular B) :
    (B - B.flip).Nondegenerate := by
  constructor <;> intro x h <;> refine hB x fun y => ?_
  · exact sub_eq_zero.1 (by simpa using h y)
  · exact (sub_eq_zero.1 (by simpa using h y)).symm

/-- A subspace on which the form vanishes has at most half the dimension. -/
theorem two_mul_finrank_le_of_isotropic {B : LinearMap.BilinForm k V} (hB : IsSkewUnimodular B)
    {L : Submodule k V} (hL : ∀ x ∈ L, ∀ y ∈ L, B x y = 0) :
    2 * finrank k L ≤ finrank k V := by
  have h := LinearMap.BilinForm.finrank_orthogonal hB.nondegenerate L
  have h1 : finrank k L ≤ finrank k ((B - B.flip).orthogonal L) := by
    refine Submodule.finrank_mono fun x hx => ?_
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    simp [hL x hx y hy, hL y hy x hx]
  have h2 := Submodule.finrank_le L
  omega

/-- A metaboliser is its own orthogonal for the skew part. -/
theorem orthogonal_eq_of_metaboliser {B : LinearMap.BilinForm k V} (hB : IsSkewUnimodular B)
    {L : Submodule k V} (hL : ∀ x ∈ L, ∀ y ∈ L, B x y = 0)
    (hdim : 2 * finrank k L = finrank k V) : (B - B.flip).orthogonal L = L := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (fun x hx => ?_) ?_
  · rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    simp [hL x hx y hy, hL y hy x hx]
  · rw [LinearMap.BilinForm.finrank_orthogonal hB.nondegenerate]
    omega

/-- **Cancellation.**  If `B` and `B ⊕ C` have metabolisers, so has `C`. -/
theorem HasMetaboliser.cancel {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm k W}
    (hB : IsSkewUnimodular B) (hC : IsSkewUnimodular C) (h₁ : HasMetaboliser B)
    (h₂ : HasMetaboliser (prodForm B C)) : HasMetaboliser C := by
  obtain ⟨M, hM, hMd⟩ := h₁
  obtain ⟨L, hL, hLd⟩ := h₂
  refine ⟨(L ⊓ M.prod ⊤).map (LinearMap.snd k V W), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := hL x hx.1 y hy.1
    rw [prodForm_apply, hM x.1 hx.2.1 y.1 hy.2.1, zero_add] at h
    exact h
  · refine le_antisymm (two_mul_finrank_le_of_isotropic hC ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h := hL x hx.1 y hy.1
      rw [prodForm_apply, hM x.1 hx.2.1 y.1 hy.2.1, zero_add] at h
      exact h
    set N : Submodule k (V × W) := M.prod ⊤ with hN
    set K : Submodule k (V × W) := L ⊓ M.prod ⊥ with hK
    -- the orthogonal of `L ⊔ N` is `L ⊓ (M × 0)`
    have hnd := (hB.prod hC).nondegenerate
    have hle : K ≤ (prodForm B C - (prodForm B C).flip).orthogonal (L ⊔ N) := by
      rintro x ⟨hxL, hxM, hx2⟩
      have hx2 : x.2 = 0 := (Submodule.mem_bot k).1 hx2
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      obtain ⟨l, hl, n, hn, rfl⟩ := Submodule.mem_sup.1 hy
      have h1 := hL l hl x hxL
      have h2 := hL x hxL l hl
      have h3 := hM n.1 hn.1 x.1 hxM
      have h4 := hM x.1 hxM n.1 hn.1
      simp only [prodForm_apply, hx2, map_zero, LinearMap.zero_apply, add_zero] at h1 h2
      simp [h1, h2, h3, h4, hx2]
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq L N
    have e2 := LinearMap.BilinForm.finrank_orthogonal hnd (L ⊔ N)
    have e3 := Submodule.finrank_mono hle
    have e4 : finrank k (V × W) = finrank k V + finrank k W := Module.finrank_prod
    have e5 : finrank k N = finrank k M + finrank k W := by
      rw [hN, finrank_prod_submodule, finrank_top]
    have e7 := Submodule.finrank_le (L ⊔ N)
    -- rank and nullity of the projection on `L ⊓ N`
    have e6 : finrank k ((L ⊓ N).map (LinearMap.snd k V W)) + finrank k K =
        finrank k ↥(L ⊓ N) := by
      have h := LinearMap.finrank_range_add_finrank_ker
        ((LinearMap.snd k V W).comp (L ⊓ N).subtype)
      rw [LinearMap.range_comp, Submodule.range_subtype] at h
      rw [← h]
      congr 1
      refine LinearEquiv.finrank_eq ?_
      exact
        { toFun := fun x => ⟨⟨x.1, x.2.1, x.2.2.1, Submodule.mem_top⟩,
            (Submodule.mem_bot k).1 x.2.2.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun x => ⟨x.1.1, x.1.2.1, x.1.2.2.1, (Submodule.mem_bot k).2 x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    omega

end Finite

/-- Metabolisers are carried along by isometries. -/
theorem HasMetaboliser.of_equiv {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm k W}
    (e : V ≃ₗ[k] W) (he : ∀ x y, C (e x) (e y) = B x y) (h : HasMetaboliser B) :
    HasMetaboliser C := by
  obtain ⟨L, hL, hd⟩ := h
  refine ⟨L.map (e : V →ₗ[k] W), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (he x y).trans (hL x hx y hy)
  · rw [← (e.submoduleMap L).finrank_eq, hd, e.finrank_eq]

/-- The sum of metabolic forms is metabolic. -/
theorem HasMetaboliser.prod [FiniteDimensional k V] [FiniteDimensional k W]
    {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm k W}
    (hB : HasMetaboliser B) (hC : HasMetaboliser C) : HasMetaboliser (prodForm B C) := by
  obtain ⟨L, hL, hLd⟩ := hB
  obtain ⟨M, hM, hMd⟩ := hC
  refine ⟨L.prod M, fun x hx y hy => ?_, ?_⟩
  · rw [prodForm_apply, hL _ hx.1 _ hy.1, hM _ hx.2 _ hy.2, add_zero]
  · rw [finrank_prod_submodule, Module.finrank_prod]
    omega

/-- A form is Witt equivalent to itself: the diagonal is a metaboliser. -/
theorem Witt.refl [FiniteDimensional k V] (B : LinearMap.BilinForm k V) : Witt B B := by
  refine ⟨LinearMap.range (LinearMap.id.prod LinearMap.id : V →ₗ[k] V × V), ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp
  · rw [LinearMap.finrank_range_of_inj fun x y h => congrArg Prod.fst h, Module.finrank_prod]
    omega

/-- Witt equivalence is symmetric. -/
theorem Witt.symm {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm k W} (h : Witt B C) :
    Witt C B := by
  obtain ⟨L, hL, hd⟩ := h
  refine ⟨L.map (LinearEquiv.prodComm k V W : V × W →ₗ[k] W × V), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := hL x hx y hy
    simp only [prodForm_apply, LinearMap.neg_apply] at h
    simp only [prodForm_apply, LinearMap.neg_apply, LinearEquiv.coe_coe,
      LinearEquiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [add_neg_eq_zero] at h ⊢
    exact h.symm
  · rw [LinearEquiv.finrank_map_eq, hd, (LinearEquiv.prodComm k V W).finrank_eq]

/-- Witt equivalence is transitive on forms with nondegenerate skew part. -/
theorem Witt.trans [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
    {B : LinearMap.BilinForm k U} {C : LinearMap.BilinForm k V}
    {D : LinearMap.BilinForm k W} (hB : IsSkewUnimodular B) (hC : IsSkewUnimodular C)
    (hD : IsSkewUnimodular D) (h₁ : Witt B C) (h₂ : Witt C D) : Witt B D := by
  -- `(C ⊕ -C) ⊕ (B ⊕ -D)` is `(B ⊕ -C) ⊕ (C ⊕ -D)`
  refine HasMetaboliser.cancel (hC.prod hC.neg) (hB.prod hD.neg) (Witt.refl C) ?_
  let e : ((U × V) × V × W) ≃ₗ[k] ((V × V) × U × W) :=
    { toFun := fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (HasMetaboliser.prod h₁ h₂).of_equiv e fun x y => ?_
  show prodForm (prodForm C (-C)) (prodForm B (-D)) ((x.2.1, x.1.2), (x.1.1, x.2.2))
    ((y.2.1, y.1.2), (y.1.1, y.2.2)) = prodForm (prodForm B (-C)) (prodForm C (-D)) x y
  simp only [prodForm_apply]
  ring

end AlgConc
