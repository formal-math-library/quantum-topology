import Canon.RingTheory.NilHecke.Faithful
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.Idempotents

/-!
# The idempotent of the nil affine Hecke algebra, with the sign of the crossings

In the nil affine Hecke algebra with the relations `Tⱼ Xⱼ - Xⱼ₊₁ Tⱼ = -1` and
`Tⱼ Xⱼ₊₁ - Xⱼ Tⱼ = 1`, the element `b = T_{w₀} X₀ⁿ X₁ⁿ⁻¹ ⋯ X_{n-1}` satisfies
`b² = (-1)^{n(n+1)/2} b`, so that `(-1)^{n(n+1)/2} b` is an idempotent. This is proved here for
elements of a ring that satisfy the relations, also with an idempotent of the ring in place of
the unit.
-/

noncomputable section

open Equiv

namespace ComplementaryLemmas

/-- The chosen reduced word of the longest permutation of `n + 1` letters has `n (n + 1) / 2`
letters. -/
theorem length_reducedWord_longestElement (n : ℕ) :
    (Perm.reducedWord n (Perm.longestElement n)).length = n * (n + 1) / 2 := by
  rw [MvPolynomial.Schubert.length_reducedWord, (MvPolynomial.Schubert.hLongest n).1,
    MvPolynomial.Schubert.coxeterLength_revPerm, MvPolynomial.Schubert.pairCount]
  have h1 : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2).card =
      ∑ q : Fin (n + 1), (q : ℕ) := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun p : Fin (n + 1) => p < q) = Finset.Iio q := by
      ext p; simp
    rw [this, Fin.card_Iio]
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, Nat.add_sub_cancel,
    mul_comm]

/-- **The idempotent of the nil affine Hecke algebra.** Let `X₀, …, Xₙ` and `T₀, …, Tₙ₋₁` be
elements of a ring that satisfy the relations of the nil affine Hecke algebra, with
`Tⱼ Xⱼ = Xⱼ₊₁ Tⱼ - 1` and `Tⱼ Xⱼ₊₁ = Xⱼ Tⱼ + 1`. Then
`(-1)^{n(n+1)/2} T_{w₀} X₀ⁿ X₁ⁿ⁻¹ ⋯ X_{n-1}` is an idempotent. -/
theorem isIdempotentElem_signed_staircase {A : Type*} [Ring A] {n : ℕ} (X : Fin (n + 1) → A)
    (T : Fin n → A) (hX : ∀ a b, X a * X b = X b * X a) (hsq : ∀ j, T j * T j = 0)
    (hfar : ∀ i j : Fin n, (i : ℕ) + 1 < j → T i * T j = T j * T i)
    (hbraid : ∀ i j : Fin n, (j : ℕ) = i + 1 → T i * T j * T i = T j * T i * T j)
    (hTX : ∀ (j : Fin n) (a : Fin (n + 1)), a ≠ j.castSucc → a ≠ j.succ → T j * X a = X a * T j)
    (h₁ : ∀ j : Fin n, T j * X j.castSucc = X j.succ * T j - 1)
    (h₂ : ∀ j : Fin n, T j * X j.succ = X j.castSucc * T j + 1) :
    IsIdempotentElem ((-1) ^ (n * (n + 1) / 2) *
      (((Perm.reducedWord n (Perm.longestElement n)).map T).prod *
        (List.ofFn fun a : Fin (n + 1) => X a ^ (n - (a : ℕ))).prod)) := by
  have hrel : ∀ ⦃a b : FreeAlgebra ℤ (Fin (n + 1) ⊕ Fin n)⦄, NilHeckeAlgebra.Rel ℤ n a b →
      FreeAlgebra.lift ℤ (Sum.elim X fun j => -T j) a =
        FreeAlgebra.lift ℤ (Sum.elim X fun j => -T j) b := by
    intro a b h
    cases h with
    | x_comm i k => simpa using hX i k
    | u_sq j => simpa using hsq j
    | u_comm j k h => simpa using hfar j k h
    | u_braid j k h => simpa using hbraid j k h
    | u_x_comm j k h₁ h₂ => simpa using hTX j k h₁ h₂
    | x_u j =>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
        mul_neg, neg_mul, h₂]
      abel
    | u_x j =>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
        mul_neg, neg_mul, h₁]
      abel
  let φ : NilHeckeAlgebra ℤ n →ₐ[ℤ] A := RingQuot.liftAlgHom ℤ ⟨_, hrel⟩
  have hx (a : Fin (n + 1)) : φ (NilHeckeAlgebra.x ℤ a) = X a := by
    simp [φ, NilHeckeAlgebra.x]
  have hu (j : Fin n) : φ (NilHeckeAlgebra.u ℤ j) = -T j := by
    simp [φ, NilHeckeAlgebra.u]
  have h := (NilHeckeAlgebra.isIdempotentElem_reflectedIdempotent ℤ n).map φ
  have he : φ (NilHeckeAlgebra.reflectedIdempotent ℤ n) =
      (-1) ^ (n * (n + 1) / 2) * (((Perm.reducedWord n (Perm.longestElement n)).map T).prod *
        (List.ofFn fun a : Fin (n + 1) => X a ^ (n - (a : ℕ))).prod) := by
    rw [NilHeckeAlgebra.reflectedIdempotent, map_mul, map_list_prod, map_list_prod, List.map_map,
      List.map_ofFn, ← length_reducedWord_longestElement, ← mul_assoc,
      ← List.length_map (as := Perm.reducedWord n (Perm.longestElement n)) T, ← List.prod_map_neg,
      List.map_map]
    congr 2
    · exact List.map_congr_left fun j _ => hu j
    · congr 1
      funext a
      rw [Function.comp_apply, map_pow, hx]
  rwa [he] at h

/-- The idempotent of the nil affine Hecke algebra for elements `X₀, …, Xₙ` and `T₀, …, Tₙ₋₁` of
a ring `A` that satisfy the relations with an idempotent `e` of `A` in place of the unit: the
product `(-1)^{n(n+1)/2} T_{w₀} X₀ⁿ X₁ⁿ⁻¹ ⋯ X_{n-1} e` is an idempotent. -/
theorem isIdempotentElem_signed_staircase_mul {A : Type*} [Ring A] {n : ℕ} {e : A}
    (he : IsIdempotentElem e) (X : Fin (n + 1) → A) (T : Fin n → A)
    (hXe : ∀ a, e * X a = X a ∧ X a * e = X a) (hTe : ∀ j, e * T j = T j ∧ T j * e = T j)
    (hX : ∀ a b, X a * X b = X b * X a) (hsq : ∀ j, T j * T j = 0)
    (hfar : ∀ i j : Fin n, (i : ℕ) + 1 < j → T i * T j = T j * T i)
    (hbraid : ∀ i j : Fin n, (j : ℕ) = i + 1 → T i * T j * T i = T j * T i * T j)
    (hTX : ∀ (j : Fin n) (a : Fin (n + 1)), a ≠ j.castSucc → a ≠ j.succ → T j * X a = X a * T j)
    (h₁ : ∀ j : Fin n, T j * X j.castSucc = X j.succ * T j - e)
    (h₂ : ∀ j : Fin n, T j * X j.succ = X j.castSucc * T j + e) :
    IsIdempotentElem ((-1) ^ (n * (n + 1) / 2) *
      (((Perm.reducedWord n (Perm.longestElement n)).map T).prod *
        (List.ofFn fun a : Fin (n + 1) => X a ^ (n - (a : ℕ))).prod) * e) := by
  -- the elements that commute with `e`, and their multiples by `e` in the corner of `e`
  let Z : Subring A := Subring.centralizer {e}
  have hZ {c : A} (hc : e * c = c ∧ c * e = c) : c ∈ Z :=
    Subring.mem_centralizer_iff.mpr fun d hd => by rw [Set.mem_singleton_iff.mp hd, hc.1, hc.2]
  have hce (c : Z) : e * (c : A) = c * e := Subring.mem_centralizer_iff.mp c.2 e rfl
  let ψ : Z →+* he.Corner :=
    { toFun := fun c => ⟨c * e, (Subsemigroup.mem_corner_iff he).mpr
        ⟨by rw [← hce, ← mul_assoc, he.eq], by rw [mul_assoc, he.eq]⟩⟩
      map_one' := Subtype.ext (one_mul e)
      map_mul' := fun c d => Subtype.ext (show (c * d : A) * e = c * e * (d * e) by
        rw [mul_assoc, mul_assoc, ← mul_assoc e, hce, mul_assoc (d : A), he.eq])
      map_zero' := Subtype.ext (zero_mul e)
      map_add' := fun c d => Subtype.ext (add_mul (c : A) d e) }
  let v : he.Corner →ₙ+* A :=
    { toFun := Subtype.val, map_mul' := fun _ _ => rfl, map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hv : Function.Injective v := Subtype.val_injective
  let X' : Fin (n + 1) → Z := fun a => ⟨X a, hZ (hXe a)⟩
  let T' : Fin n → Z := fun j => ⟨T j, hZ (hTe j)⟩
  have hX' (a) : v (ψ (X' a)) = X a := (hXe a).2
  have hT' (j) : v (ψ (T' j)) = T j := (hTe j).2
  have hv1 : v 1 = e := rfl
  have h := isIdempotentElem_signed_staircase (fun a => ψ (X' a)) (fun j => ψ (T' j))
    (fun a b => hv (by simpa only [map_mul, hX'] using hX a b))
    (fun j => hv (by simpa only [map_mul, map_zero, hT'] using hsq j))
    (fun i j hij => hv (by simpa only [map_mul, hT'] using hfar i j hij))
    (fun i j hij => hv (by simpa only [map_mul, hT'] using hbraid i j hij))
    (fun j a ha hb => hv (by simpa only [map_mul, hT', hX'] using hTX j a ha hb))
    (fun j => hv (by simpa only [map_mul, map_sub, hT', hX', hv1] using h₁ j))
    (fun j => hv (by simpa only [map_mul, map_add, hT', hX', hv1] using h₂ j))
  have hE : v ((-1) ^ (n * (n + 1) / 2) *
      (((Perm.reducedWord n (Perm.longestElement n)).map fun j => ψ (T' j)).prod *
        (List.ofFn fun a : Fin (n + 1) => ψ (X' a) ^ (n - (a : ℕ))).prod)) =
      (-1) ^ (n * (n + 1) / 2) * (((Perm.reducedWord n (Perm.longestElement n)).map T).prod *
        (List.ofFn fun a : Fin (n + 1) => X a ^ (n - (a : ℕ))).prod) * e := by
    have h1 : ((-1) ^ (n * (n + 1) / 2) *
        (((Perm.reducedWord n (Perm.longestElement n)).map fun j => ψ (T' j)).prod *
          (List.ofFn fun a : Fin (n + 1) => ψ (X' a) ^ (n - (a : ℕ))).prod)) =
        ψ ((-1) ^ (n * (n + 1) / 2) *
          (((Perm.reducedWord n (Perm.longestElement n)).map T').prod *
            (List.ofFn fun a : Fin (n + 1) => X' a ^ (n - (a : ℕ))).prod)) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_list_prod, List.map_map, List.map_ofFn,
        Function.comp_def]
    have h2 : ((((-1) ^ (n * (n + 1) / 2) *
          (((Perm.reducedWord n (Perm.longestElement n)).map T').prod *
            (List.ofFn fun a : Fin (n + 1) => X' a ^ (n - (a : ℕ))).prod) : Z)) : A) =
        (-1) ^ (n * (n + 1) / 2) * (((Perm.reducedWord n (Perm.longestElement n)).map T).prod *
          (List.ofFn fun a : Fin (n + 1) => X a ^ (n - (a : ℕ))).prod) := by
      rw [← Subring.subtype_apply]
      simp only [map_mul, map_pow, map_neg, map_one, map_list_prod, List.map_map, List.map_ofFn,
        Function.comp_def]
      rfl
    rw [h1, ← h2]
    rfl
  rw [← hE]
  exact (map_mul v _ _).symm.trans (congrArg v h)

end ComplementaryLemmas
