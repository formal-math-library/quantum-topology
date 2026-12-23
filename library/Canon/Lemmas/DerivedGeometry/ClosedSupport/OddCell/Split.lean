import Canon.DerivedGeometry.DG.SemifreeModule
import Mathlib.Algebra.Algebra.Hom

/-!
# Extensions by one odd cell

A map `φ : R → A` of dg algebras is an extension by an odd cell `e` with `d e = f` when `e`
squares to zero, anticommutes with odd elements, and every element of `A` is `φ a + e φ b` for
unique `a` and `b`.

* `DerivedGeometry.IsOddCell`: the property.
* `DerivedGeometry.IsOddCell.fst`, `DerivedGeometry.IsOddCell.snd`: the two coefficients, with
  their values on products, differentials and homogeneous elements.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

open Twist

variable {k : Type v} [CommRing k] {R A : DGAlgCat.{u} k}

/-- `A` is `R[e]`, with `e` of degree one and `d e = f`. -/
structure IsOddCell (φ : R ⟶ A) (f : R.carrier) (e : A.carrier) : Prop where
  base_mem : f ∈ R.deg 0
  base_comm : ∀ a : R.carrier, f * a = a * f
  gen_mem : e ∈ A.deg 1
  d_gen : A.d e = φ.toAlgHom f
  gen_mul_gen : e * e = 0
  map_mul_gen : ∀ a : R.carrier, φ.toAlgHom a * e = e * φ.toAlgHom (twist R a)
  bijective : Function.Bijective
    fun p : R.carrier × R.carrier => φ.toAlgHom p.1 + e * φ.toAlgHom p.2

namespace IsOddCell

variable {φ : R ⟶ A} {f : R.carrier} {e : A.carrier} (h : IsOddCell φ f e)

/-- An element as its pair of coefficients. -/
noncomputable def coeffs : A.carrier ≃+ R.carrier × R.carrier :=
  (AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun p : R.carrier × R.carrier => φ.toAlgHom p.1 + e * φ.toAlgHom p.2)
    fun p q => by simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]; abel) h.bijective).symm

/-- The coefficient without `e`. -/
noncomputable def fst : A.carrier →+ R.carrier :=
  (AddMonoidHom.fst _ _).comp h.coeffs.toAddMonoidHom

/-- The coefficient of `e`. -/
noncomputable def snd : A.carrier →+ R.carrier :=
  (AddMonoidHom.snd _ _).comp h.coeffs.toAddMonoidHom

theorem map_fst_add_gen_mul_snd (c : A.carrier) :
    φ.toAlgHom (h.fst c) + e * φ.toAlgHom (h.snd c) = c :=
  h.coeffs.symm_apply_apply c

theorem coeffs_apply (a b : R.carrier) :
    h.coeffs (φ.toAlgHom a + e * φ.toAlgHom b) = (a, b) :=
  h.coeffs.apply_symm_apply (a, b)

theorem fst_apply (a b : R.carrier) : h.fst (φ.toAlgHom a + e * φ.toAlgHom b) = a :=
  congrArg Prod.fst (h.coeffs_apply a b)

theorem snd_apply (a b : R.carrier) : h.snd (φ.toAlgHom a + e * φ.toAlgHom b) = b :=
  congrArg Prod.snd (h.coeffs_apply a b)

/-- Two elements with the same coefficients are equal. -/
theorem ext {c c' : A.carrier} (h₁ : h.fst c = h.fst c') (h₂ : h.snd c = h.snd c') : c = c' := by
  rw [← h.map_fst_add_gen_mul_snd c, ← h.map_fst_add_gen_mul_snd c', h₁, h₂]

theorem fst_map (a : R.carrier) : h.fst (φ.toAlgHom a) = a := by
  simpa using h.fst_apply a 0

theorem snd_map (a : R.carrier) : h.snd (φ.toAlgHom a) = 0 := by
  simpa using h.snd_apply a 0

theorem fst_gen_mul (b : R.carrier) : h.fst (e * φ.toAlgHom b) = 0 := by
  simpa using h.fst_apply 0 b

theorem snd_gen_mul (b : R.carrier) : h.snd (e * φ.toAlgHom b) = b := by
  simpa using h.snd_apply 0 b

include h in
/-- The equation of an odd cell is a cycle. -/
theorem d_base : R.d f = 0 := by
  have h₁ := congrArg h.fst (A.d_d e)
  rwa [h.d_gen, ← φ.map_d, h.fst_map, map_zero] at h₁

include h in
/-- The product in coefficients. -/
theorem mul_eq (a b a' b' : R.carrier) :
    (φ.toAlgHom a + e * φ.toAlgHom b) * (φ.toAlgHom a' + e * φ.toAlgHom b') =
      φ.toAlgHom (a * a') + e * φ.toAlgHom (b * a' + twist R a * b') := by
  have h₁ : φ.toAlgHom a * (e * φ.toAlgHom b') = e * φ.toAlgHom (twist R a * b') := by
    rw [← mul_assoc, h.map_mul_gen, mul_assoc, map_mul]
  have h₂ : e * φ.toAlgHom b * (e * φ.toAlgHom b') = 0 := by
    rw [← mul_assoc, mul_assoc e, h.map_mul_gen, ← mul_assoc, h.gen_mul_gen, zero_mul, zero_mul]
  rw [add_mul, mul_add, mul_add, h₁, h₂, map_add, mul_add, map_mul, map_mul,
    mul_assoc e (φ.toAlgHom b), map_mul]
  abel

theorem fst_mul (c c' : A.carrier) : h.fst (c * c') = h.fst c * h.fst c' := by
  conv_lhs => rw [← h.map_fst_add_gen_mul_snd c, ← h.map_fst_add_gen_mul_snd c', h.mul_eq]
  exact h.fst_apply _ _

theorem snd_mul (c c' : A.carrier) :
    h.snd (c * c') = h.snd c * h.fst c' + twist R (h.fst c) * h.snd c' := by
  conv_lhs => rw [← h.map_fst_add_gen_mul_snd c, ← h.map_fst_add_gen_mul_snd c', h.mul_eq]
  exact h.snd_apply _ _

include h in
/-- The differential in coefficients. -/
theorem d_eq (a b : R.carrier) :
    A.d (φ.toAlgHom a + e * φ.toAlgHom b) =
      φ.toAlgHom (R.d a + f * b) + e * φ.toAlgHom (-R.d b) := by
  rw [map_add, A.d_mul _ h.gen_mem, h.d_gen, ← φ.map_d, ← φ.map_d, map_add, map_mul, map_neg,
    mul_neg, Int.negOnePow_one]
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
  abel

theorem fst_d (c : A.carrier) : h.fst (A.d c) = R.d (h.fst c) + f * h.snd c := by
  conv_lhs => rw [← h.map_fst_add_gen_mul_snd c, h.d_eq]
  exact h.fst_apply _ _

theorem snd_d (c : A.carrier) : h.snd (A.d c) = -R.d (h.snd c) := by
  conv_lhs => rw [← h.map_fst_add_gen_mul_snd c, h.d_eq]
  exact h.snd_apply _ _

include h in
/-- The component of degree `n` in coefficients. -/
theorem decompose_eq (n : ℤ) (a b : R.carrier) :
    (decompose A.deg (φ.toAlgHom a + e * φ.toAlgHom b) n : A.carrier) =
      φ.toAlgHom (decompose R.deg a n) + e * φ.toAlgHom (decompose R.deg b (n - 1)) := by
  have h₁ : (decompose A.deg (φ.toAlgHom a) n : A.carrier) =
      φ.toAlgHom (decompose R.deg a n) := by
    induction a using DirectSum.Decomposition.inductionOn R.deg with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | @homogeneous m x =>
      by_cases hmn : m = n
      · subst hmn
        rw [decompose_of_mem_same _ (φ.map_mem x.2), decompose_of_mem_same _ x.2]
      · rw [decompose_of_mem_ne _ (φ.map_mem x.2) hmn, decompose_of_mem_ne _ x.2 hmn, map_zero]
  have h₂ : (decompose A.deg (e * φ.toAlgHom b) n : A.carrier) =
      e * φ.toAlgHom (decompose R.deg b (n - 1)) := by
    induction b using DirectSum.Decomposition.inductionOn R.deg with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, mul_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy,
        decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, mul_add]
    | @homogeneous m x =>
      have hm : e * φ.toAlgHom x.1 ∈ A.deg (1 + m) :=
        SetLike.GradedMul.mul_mem h.gen_mem (φ.map_mem x.2)
      by_cases hmn : m = n - 1
      · subst hmn
        rw [add_sub_cancel] at hm
        rw [decompose_of_mem_same _ hm, decompose_of_mem_same _ x.2]
      · rw [decompose_of_mem_ne _ hm (by omega), decompose_of_mem_ne _ x.2 hmn, map_zero, mul_zero]
  rw [decompose_add, DirectSum.add_apply, Submodule.coe_add, h₁, h₂]

theorem fst_mem {n : ℤ} {c : A.carrier} (hc : c ∈ A.deg n) : h.fst c ∈ R.deg n := by
  have e' := h.decompose_eq n (h.fst c) (h.snd c)
  rw [h.map_fst_add_gen_mul_snd, decompose_of_mem_same _ hc] at e'
  rw [e', h.fst_apply]
  exact SetLike.coe_mem _

theorem snd_mem {n : ℤ} {c : A.carrier} (hc : c ∈ A.deg n) : h.snd c ∈ R.deg (n - 1) := by
  have e' := h.decompose_eq n (h.fst c) (h.snd c)
  rw [h.map_fst_add_gen_mul_snd, decompose_of_mem_same _ hc] at e'
  rw [e', h.snd_apply]
  exact SetLike.coe_mem _

theorem fst_twist (c : A.carrier) : h.fst (twist A c) = twist R (h.fst c) := by
  induction c using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous m x => rw [twist_apply x.2, map_zsmul, twist_apply (h.fst_mem x.2)]

theorem snd_twist (c : A.carrier) : h.snd (twist A c) = -twist R (h.snd c) := by
  induction c using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | @homogeneous m x =>
    rw [twist_apply x.2, map_zsmul, twist_apply (h.snd_mem x.2), Int.negOnePow_sub, ← neg_smul]
    simp

end IsOddCell

end DerivedGeometry
