import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Torsion

/-!
# The elements of order dividing `n` and the lattice

Let `G` be a commutative group whose elements of order dividing `n` are the elements of `Λ/nΛ`, with
`Λ` a free abelian group, seen as a lattice in `ℚ ⊗ Λ`.

## Main definitions

* `ComplementaryLemmas.RationalHomology.levelEquiv`: the isomorphism.
-/

open IsDedekindDomain FiniteAdeleRing
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.RationalHomology

variable {ι : Type*} {Λ : Type} {G : Type*} [AddCommGroup Λ] [CommGroup G] {T : Subgroup (ℕ+ → G)}
  (b : Module.Basis ι ℤ Λ) {f : Λ →+ Additive T} (hf : IsTorsionMap f)

include b in
theorem tmul_injective : Function.Injective (TensorProduct.mk ℤ ℚ Λ 1) := fun l l' h =>
  b.ext_elem fun i => by
    have h' := congrArg (fun x => (b.baseChange ℚ).repr x i) h
    simpa using h'

/-- The map from the lattice `Λ ⊆ ℚ ⊗ Λ` to the elements of order dividing `n`. -/
def levelMap (n : ℕ+) : (TensorProduct.mk ℤ ℚ Λ 1).toAddMonoidHom.range →+
    Additive (powMonoidHom (n : ℕ) : G →* G).ker :=
  (AddMonoidHom.mk' (fun l => .ofMul ⟨(f l).toMul.1 n, hf.apply_pow n (f l)⟩) fun l l' =>
    congrArg Additive.ofMul (Subtype.ext (IsTorsionMap.apply_add n l l'))).comp
      (AddMonoidHom.ofInjective (f := (TensorProduct.mk ℤ ℚ Λ 1).toAddMonoidHom)
        (tmul_injective b)).symm.toAddMonoidHom

theorem levelMap_apply (n : ℕ+) (l : Λ) :
    ((levelMap b hf n ⟨1 ⊗ₜ l, l, rfl⟩).toMul : G) = (f l).toMul.1 n := by
  have h : (AddMonoidHom.ofInjective (f := (TensorProduct.mk ℤ ℚ Λ 1).toAddMonoidHom)
      (tmul_injective b)).symm ⟨1 ⊗ₜ l, l, rfl⟩ = l :=
    (AddEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  exact congrArg (fun l => (f l).toMul.1 n) h

theorem levelMap_surjective (n : ℕ+) : Function.Surjective (levelMap b hf n) := fun x => by
  obtain ⟨l, hl⟩ := hf.exists_apply_eq n x.toMul x.toMul.2
  exact ⟨⟨1 ⊗ₜ l, l, rfl⟩, Additive.toMul.injective
    (Subtype.ext ((levelMap_apply b hf n l).trans hl))⟩

theorem ker_levelMap (n : ℕ+) : (levelMap b hf n).ker = (nsmulAddMonoidHom (n : ℕ)).range := by
  ext ⟨_, l, rfl⟩
  have h : ⟨1 ⊗ₜ l, l, rfl⟩ ∈ (levelMap b hf n).ker ↔ (f l).toMul.1 n = 1 := by
    rw [← levelMap_apply b hf n l]
    exact ⟨fun h => congrArg (fun x => (Additive.toMul x).1) h,
      fun h => Additive.toMul.injective (Subtype.ext h)⟩
  refine h.trans ⟨fun hl => ?_, ?_⟩
  · obtain ⟨l', rfl⟩ := hf.exists_eq_smul n l hl
    exact ⟨⟨1 ⊗ₜ l', l', rfl⟩, Subtype.ext (by simp)⟩
  · rintro ⟨⟨_, l', rfl⟩, hl'⟩
    have : l = (n : ℤ) • l' := tmul_injective b (by
      have h := congrArg Subtype.val hl'
      simpa using h.symm)
    rw [this]
    exact hf.apply_smul n l'

/-- The isomorphism of `Λ/nΛ` with the group of the elements of order dividing `n`. -/
def levelEquiv (n : ℕ+) : (TensorProduct.mk ℤ ℚ Λ 1).toAddMonoidHom.range ⧸
    (nsmulAddMonoidHom (α := (TensorProduct.mk ℤ ℚ Λ 1).toAddMonoidHom.range) n).range ≃+
      Additive (powMonoidHom (n : ℕ) : G →* G).ker :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_levelMap b hf n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (levelMap_surjective b hf n))

theorem levelEquiv_mk (n : ℕ+) (l : Λ) :
    ((levelEquiv b hf n ((⟨1 ⊗ₜ l, l, rfl⟩ :
      (TensorProduct.mk ℤ ℚ Λ 1).toAddMonoidHom.range) : _ ⧸ _)).toMul : G) = (f l).toMul.1 n :=
  levelMap_apply b hf n l

end ComplementaryLemmas.RationalHomology
