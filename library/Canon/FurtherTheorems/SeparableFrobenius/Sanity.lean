/-
Tests for Morita contexts compatible with symmetric Frobenius algebras.
-/
import Canon.Frobenius.Witnesses.Examples
import Canon.Lemmas.Frobenius.GroundRing
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.ElementCompatible
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.TransferForm
import Canon.FurtherTheorems.SeparableFrobenius
import Canon.FurtherTheorems.SeparableFrobenius.TransferElement.Sanity
import Canon.Morita.Compatible.Sanity

/-!
# Tests for Morita contexts compatible with symmetric Frobenius algebras

* A Morita context carries a symmetric Frobenius algebra to exactly one symmetric Frobenius algebra.
* Between symmetric Frobenius algebras it is enough that the context carries the one form to the
  other.
* Compatible contexts can be inverted and composed; identities, isomorphisms of algebras, and the
  context between a ring and its matrices are computed.
-/

namespace FurtherTheorems.SeparableFrobenius.Sanity

universe u

open CategoryTheory Morita Frobenius

open scoped TensorProduct

section

variable {k : Type u} [CommRing k] {A B C : Alg2.{u} k} {f : Context A B} {g : Context B C}
  {eA : A.carrier ⊗[k] A.carrier} {lA : A.carrier →ₗ[k] k} {eB : B.carrier ⊗[k] B.carrier}
  {lB : B.carrier →ₗ[k] k} {eC : C.carrier ⊗[k] C.carrier} {lC : C.carrier →ₗ[k] k}

/-- **Morita invariance.** A Morita context carries a symmetric Frobenius algebra to exactly one
symmetric Frobenius algebra. -/
theorem existsUnique_isFrobeniusCompatible (f : Context A B)
    (h : IsSymmetricFrobeniusTriple lA eA) :
    ∃! p : (B.carrier ⊗[k] B.carrier) × (B.carrier →ₗ[k] k),
      IsFrobeniusCompatible f eA lA p.1 p.2 := by
  refine ⟨(_, _), isFrobeniusCompatible_transferForm f h, ?_⟩
  rintro ⟨e, l⟩ h'
  have h₁ : (transferElement f ⟨eA, isBicentralElement_of_isSymmetricFrobeniusTriple h⟩).1 = e :=
    congrArg Subtype.val h'.element
  exact Prod.ext h₁.symm (form_eq_of_isFrobeniusTriple h'.right.frobenius
    (h₁ ▸ (isSymmetricFrobeniusTriple_transfer f h).frobenius))

/-- Form and element determine each other: between symmetric Frobenius algebras it is enough that
the forms are compatible. -/
theorem isFrobeniusCompatible_iff_isCompatible (hA : IsSymmetricFrobeniusTriple lA eA)
    (hB : IsSymmetricFrobeniusTriple lB eB) :
    IsFrobeniusCompatible f eA lA eB lB ↔ f.IsCompatible lA lB :=
  ⟨fun h => h.form, FrobeniusTheories.isFrobeniusCompatible_of_isCompatible hA hB⟩

/-- Compatible contexts can be inverted. -/
theorem isFrobeniusCompatible_symm (h : IsFrobeniusCompatible f eA lA eB lB) :
    IsFrobeniusCompatible f.symm eB lB eA lA :=
  (isFrobeniusCompatible_iff_isCompatible h.right h.left).2 (h.form.symm h.left.symmetric)

/-- Compatible contexts can be composed. -/
theorem isFrobeniusCompatible_comp (h : IsFrobeniusCompatible f eA lA eB lB)
    (h' : IsFrobeniusCompatible g eB lB eC lC) : IsFrobeniusCompatible (f.comp g) eA lA eC lC :=
  (isFrobeniusCompatible_iff_isCompatible h.left h'.right).2
    (h.form.comp h.right.symmetric h'.right.symmetric h'.form)

/-- Value. The identity context is compatible with two symmetric Frobenius algebras on `A` exactly
if they are equal. -/
theorem isFrobeniusCompatible_refl_iff {e : A.carrier ⊗[k] A.carrier} {l : A.carrier →ₗ[k] k} :
    IsFrobeniusCompatible (Context.refl A) eA lA e l ↔
      IsSymmetricFrobeniusTriple lA eA ∧ e = eA ∧ l = lA := by
  constructor
  · intro h
    have h₁ := congrArg Subtype.val h.element
    rw [TransferElementSanity.transferElement_refl] at h₁
    obtain rfl : eA = e := h₁
    exact ⟨h.left, rfl, form_eq_of_isFrobeniusTriple h.right.frobenius h.left.frobenius⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h, h, TransferElementSanity.transferElement_refl _,
      Context.isCompatible_refl h.symmetric⟩

/-- Value. The context of an isomorphism `φ` of algebras carries `(A, e, l)` to
`(B, (φ ⊗ φ) e, l ∘ φ⁻¹)`. -/
theorem isFrobeniusCompatible_ofAlgEquiv_iff (φ : A.carrier ≃ₐ[k] B.carrier)
    (hA : IsSymmetricFrobeniusTriple lA eA) :
    IsFrobeniusCompatible (Context.ofAlgEquiv φ) eA lA eB lB ↔
      eB = TensorProduct.map φ.toLinearMap φ.toLinearMap eA ∧ lB = lA ∘ₗ φ.symm.toLinearMap := by
  have key {e : B.carrier ⊗[k] B.carrier} {l : B.carrier →ₗ[k] k}
      (h : IsFrobeniusCompatible (Context.ofAlgEquiv φ) eA lA e l) :
      e = TensorProduct.map φ.toLinearMap φ.toLinearMap eA ∧ l = lA ∘ₗ φ.symm.toLinearMap := by
    refine ⟨(congrArg Subtype.val h.element).symm.trans
      (TransferElementSanity.transferElement_ofAlgEquiv _ φ), LinearMap.ext fun b => ?_⟩
    have h₂ : l (φ (φ.symm b * 1)) = lA (1 * φ.symm b) := h.form.pairing (φ.symm b) (1 : A.carrier)
    simpa using h₂
  refine ⟨key, ?_⟩
  have h := isFrobeniusCompatible_transferForm (Context.ofAlgEquiv φ) hA
  rintro ⟨rfl, rfl⟩
  rwa [(key h).1, (key h).2] at h

end

/-- Value. The context of columns and rows carries the ring `k`, with the element `c⁻¹ ⊗ 1` and the
form `x ↦ c x`, to the matrices over `k` with the element `c⁻¹ ∑ Eᵢⱼ ⊗ Eⱼᵢ` and the form `c tr`. -/
theorem isFrobeniusCompatible_matrix_iff (k : Type) [CommRing k] (ι : Type) [Fintype ι]
    [DecidableEq ι] [Inhabited ι] (c : kˣ) (e : Matrix ι ι k ⊗[k] Matrix ι ι k)
    (l : Matrix ι ι k →ₗ[k] k) :
    IsFrobeniusCompatible (Context.matrix k ι) (((c⁻¹ : kˣ) : k) ⊗ₜ[k] (1 : k))
        ((c : k) • LinearMap.id) e l ↔
      e = ((c⁻¹ : kˣ) : k) • ∑ i, ∑ j, Matrix.single i j (1 : k) ⊗ₜ[k] Matrix.single j i (1 : k) ∧
        l = (c : k) • Matrix.traceLinearMap ι k k := by
  have hc : IsSymmetricFrobeniusTriple ((c : k) • LinearMap.id)
      (((c⁻¹ : kˣ) : k) ⊗ₜ[k] (1 : k)) := by
    simpa [TensorProduct.smul_tmul'] using isSymmetricFrobeniusTriple_groundRing c
  have key {e : Matrix ι ι k ⊗[k] Matrix ι ι k} {l : Matrix ι ι k →ₗ[k] k}
      (h : IsFrobeniusCompatible (Context.matrix k ι) (((c⁻¹ : kˣ) : k) ⊗ₜ[k] (1 : k))
        ((c : k) • LinearMap.id) e l) :
      e = ((c⁻¹ : kˣ) : k) • ∑ i, ∑ j, Matrix.single i j (1 : k) ⊗ₜ[k] Matrix.single j i (1 : k) ∧
        l = (c : k) • Matrix.traceLinearMap ι k k :=
    ⟨(congrArg Subtype.val h.element).symm.trans (TransferElementSanity.transferElement_matrix ..),
      (CompatibleSanity.isCompatible_matrix_iff k ι _ _).1 h.form⟩
  refine ⟨key, ?_⟩
  have h := isFrobeniusCompatible_transferForm (Context.matrix k ι) hc
  rintro ⟨rfl, rfl⟩
  rwa [(key h).1, (key h).2] at h

/-- Example. The rational numbers and the `2 × 2` matrices, with the trace and `∑ Eᵢⱼ ⊗ Eⱼᵢ`. -/
theorem isFrobeniusCompatible_matrix_rat :
    IsFrobeniusCompatible (Context.matrix ℚ (Fin 2)) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) LinearMap.id
      (∑ i, ∑ j, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))
      (Matrix.traceLinearMap (Fin 2) ℚ ℚ) := by
  simpa using (isFrobeniusCompatible_matrix_iff ℚ (Fin 2) 1 _ _).2 ⟨rfl, rfl⟩

/-- Non-example. The `2 × 2` matrices with the form `2 tr` are a symmetric Frobenius algebra, too,
but the context of columns and rows is not compatible with this one. -/
theorem not_isFrobeniusCompatible_matrix_rat
    (e : Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :
    ¬ IsFrobeniusCompatible (Context.matrix ℚ (Fin 2)) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) LinearMap.id e
      ((2 : ℚ) • Matrix.traceLinearMap (Fin 2) ℚ ℚ) := fun h => by
  have h₁ := ((isFrobeniusCompatible_matrix_iff ℚ (Fin 2) 1 e _).1 (by simpa using h)).2
  have h₂ := LinearMap.congr_fun h₁ 1
  norm_num [Matrix.trace_one] at h₂

end FurtherTheorems.SeparableFrobenius.Sanity
