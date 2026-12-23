/-
Graded homology of matrices which agree up to signs of generators and of degrees.
-/
import Canon.InstantonFloer.Closed.Proofs.Naturality.Complex

/-!
# Homology under changes of signs

Two matrices on relabelled generators whose entries differ by a sign at the source, a sign at the
target and a sign which depends only on the degree of the source give complexes with isomorphic
homology in every degree: signs of generators are an isomorphism of chains, and on the chains of
one degree the remaining sign changes neither kernel nor image.

## Main results

* `FarTopology.InstantonClosed.nonempty_degreeHomology_equiv_of_degreeSigns`: signs of degrees.
* `FarTopology.InstantonClosed.nonempty_degreeHomology_equiv_of_signs`: signs of both kinds.
-/

open Set

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- Endomorphisms which differ by a unit on the chains of each degree have the same homology in
each degree. -/
theorem nonempty_degreeHomology_equiv_of_degreeSigns {C : Type*} [AddCommGroup C]
    {D D' : C →ₗ[ℤ] C} {deg : ZMod 8 → Submodule ℤ C} (ω : ZMod 8 → ℤˣ)
    (h : ∀ j, ∀ x ∈ deg j, D' x = (ω j : ℤ) • D x) (j : ZMod 8) :
    Nonempty (degreeHomology D deg j ≃+ degreeHomology D' deg j) := by
  have hker : deg j ⊓ D'.ker = deg j ⊓ D.ker := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker]
    refine and_congr_right fun hx => ?_
    rw [h j x hx]
    rcases Int.units_eq_one_or (ω j) with hu | hu <;> simp [hu]
  have hmap : (deg (j + 1)).map D' = (deg (j + 1)).map D := by
    ext y
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(ω (j + 1) : ℤ) • x, Submodule.smul_mem _ _ hx, by rw [map_smul, h _ x hx]⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(ω (j + 1) : ℤ) • x, Submodule.smul_mem _ _ hx, ?_⟩
      rw [h _ _ (Submodule.smul_mem _ _ hx), map_smul, smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_smul]
  unfold degreeHomology
  rw [hker, hmap]
  exact ⟨AddEquiv.refl _⟩

variable {α α' : Type*}

/-- **Matrices which agree up to signs of generators and of degrees have isomorphic homology in
every degree.** -/
theorem nonempty_degreeHomology_equiv_of_signs (φ : α ≃ α') {n : α → α → ℤ} {n' : α' → α' → ℤ}
    (S : ZMod 8 → Set α) (S' : ZMod 8 → Set α') (hS : ∀ j a, φ a ∈ S' j ↔ a ∈ S j)
    (η : α → ℤˣ) (ω : ZMod 8 → ℤˣ)
    (hn : ∀ j, ∀ a ∈ S j, ∀ b, n' (φ a) (φ b) = (ω j : ℤ) * (η a : ℤ) * (η b : ℤ) * n a b)
    (j : ZMod 8) :
    Nonempty (degreeHomology (matrixMap n') (fun i => Finsupp.supported ℤ ℤ (S' i)) j ≃+
      degreeHomology (matrixMap n) (fun i => Finsupp.supported ℤ ℤ (S i)) j) := by
  -- the chains relabelled and with signs
  let f : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun a => Finsupp.single a (η a : ℤ)
  have hf : f ∘ₗ f = LinearMap.id := Finsupp.lhom_ext fun a k => by
    simp [f, Finsupp.linearCombination_single, ← Units.val_mul, mul_assoc]
  let sgn : (α →₀ ℤ) ≃ₗ[ℤ] (α →₀ ℤ) :=
    LinearEquiv.ofLinearMap f f hf hf
  let E : (α →₀ ℤ) ≃ₗ[ℤ] (α' →₀ ℤ) := sgn.trans (Finsupp.domLCongr φ)
  have hE : ∀ a k, E (Finsupp.single a k) = Finsupp.single (φ a) ((η a : ℤ) * k) := fun a k => by
    simp [E, sgn, f, Finsupp.linearCombination_single, mul_comm]
  have hdeg : ∀ i, (Finsupp.supported ℤ ℤ (S i)).map (E : (α →₀ ℤ) →ₗ[ℤ] (α' →₀ ℤ)) =
      Finsupp.supported ℤ ℤ (S' i) := fun i => by
    rw [Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single, Submodule.map_span,
      ← image_comp]
    apply le_antisymm <;> refine Submodule.span_le.2 ?_
    · rintro _ ⟨a, ha, rfl⟩
      show E (Finsupp.single a 1) ∈ Submodule.span ℤ _
      rw [hE, ← smul_eq_mul, ← Finsupp.smul_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ a, (hS i a).2 ha, rfl⟩)
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨a, rfl⟩ := φ.surjective b
      have h1 : Finsupp.single (φ a) (1 : ℤ) = (η a : ℤ) • E (Finsupp.single a 1) := by
        rw [hE, Finsupp.smul_single, smul_eq_mul, mul_one, ← Units.val_mul, Int.units_mul_self,
          Units.val_one]
      show Finsupp.single (φ a) (1 : ℤ) ∈ Submodule.span ℤ _
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, (hS i a).1 hb, rfl⟩)
  -- the conjugated endomorphism
  set D' : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ) := E.symm.toLinearMap ∘ₗ matrixMap n' ∘ₗ E.toLinearMap with hD'
  obtain ⟨e₁⟩ := (nonempty_homology_equiv_of_conj E (D := D') (D' := matrixMap n')
    (fun x => by simp [hD']) hdeg).2 j
  have hω : ∀ i, ∀ x ∈ Finsupp.supported ℤ ℤ (S i), D' x = (ω i : ℤ) • matrixMap n x :=
    fun i x hx => by
    rw [Finsupp.supported_eq_span_single] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      apply E.injective
      simp only [hD', LinearMap.comp_apply, LinearEquiv.coe_coe, E.apply_symm_apply, hE, mul_one,
        matrixMap, Finsupp.linearCombination_single, one_smul, map_smul]
      show _ = (ω i : ℤ) • E.toAddEquiv _
      rw [AddEquiv.map_finsum E.toAddEquiv, ← finsum_comp_equiv φ, smul_finsum, smul_finsum]
      refine finsum_congr fun b => ?_
      show _ = (ω i : ℤ) • E (Finsupp.single b (n a b))
      rw [hE]
      simp only [Finsupp.smul_single, smul_eq_mul, hn i a ha b]
      congr 1
      rcases Int.units_eq_one_or (η a) with hu | hu <;> simp [hu] <;> ring
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, smul_add]
    | smul c y _ hy => rw [map_smul, map_smul, hy, smul_comm]
  obtain ⟨e₂⟩ := nonempty_degreeHomology_equiv_of_degreeSigns (D := matrixMap n) (D' := D')
    (deg := fun i => Finsupp.supported ℤ ℤ (S i)) ω hω j
  exact ⟨e₁.symm.trans e₂.symm⟩

end FarTopology.InstantonClosed
