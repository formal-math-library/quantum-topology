import Canon.Lemmas.ComplementaryLemmas.BlockCharacters.TraceForms
import Canon.RepresentationTheory.FiniteGroup.PerfectIsometry
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# The characters of a block span its class functions

* `ComplementaryLemmas.exists_algEquiv_pi_matrix`: the group algebra over a splitting field is a product of
  matrix algebras over the field.
* `ComplementaryLemmas.span_blockCharacters`: over a splitting field, the characters of the modules of a
  block span the class functions of the block.
-/

namespace ComplementaryLemmas

open MonoidAlgebra

universe u v

variable {K : Type u} [Field K] {G : Type v} [Group G]

/-- If the order of `G` is invertible in `K` and every simple `KG`-module has only scalar
endomorphisms, then `KG` is a product of matrix algebras over `K`. -/
theorem exists_algEquiv_pi_matrix [Finite G] (hG : (Nat.card G : K) ≠ 0)
    (hK : ∀ S : Ideal K[G], IsSimpleModule K[G] S →
      Function.Surjective (algebraMap K (Module.End K[G] S))) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (K[G] ≃ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) := by
  have : NeZero (Nat.card G : K) := ⟨hG⟩
  obtain ⟨n, S, d, hS, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_end_mulOpposite K K[G]
  refine ⟨n, d, hd, ⟨e.trans (AlgEquiv.piCongrRight fun i => AlgEquiv.mapMatrix (AlgEquiv.symm
    (AlgEquiv.ofBijective (Algebra.ofId K (Module.End K[G] (S i))ᵐᵒᵖ) ⟨?_, fun x => ?_⟩)))⟩⟩
  · have := hS i
    have : Nontrivial (S i) := IsSimpleModule.nontrivial K[G] (S i)
    exact (algebraMap K (Module.End K[G] (S i))ᵐᵒᵖ).injective
  · obtain ⟨c, hc⟩ := hK (S i) (hS i) x.unop
    exact ⟨c, MulOpposite.unop_injective hc⟩

/-- The linear form `a ↦ Σ_g a(g) α(g)` on the group algebra. -/
noncomputable def groupAlgebraForm (α : G → K) : K[G] →ₗ[K] K :=
  Finsupp.linearCombination K α ∘ₗ (coeffLinearEquiv K).toLinearMap

omit [Group G] in
theorem groupAlgebraForm_single (α : G → K) (g : G) (c : K) :
    groupAlgebraForm α (single g c) = c * α g := by
  simp [groupAlgebraForm, coeff_single, Finsupp.linearCombination_single]

theorem groupAlgebraForm_mul_of [Fintype G] (α : G → K) (e : K[G]) (g : G) :
    groupAlgebraForm α (e * of K G g) = ∑ x, e.coeff x * α (x * g) := by
  induction e using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [add_mul, map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [coeff_add, Finsupp.add_apply, add_mul]
  | single x c =>
    classical
    rw [of_apply, single_mul_single, mul_one, groupAlgebraForm_single]
    simp [coeff_single, Finsupp.single_apply]

/-- A class function defines a form that does not see the order of a product. -/
theorem groupAlgebraForm_mul_comm {α : G → K} (hα : ∀ g h, α (h * g * h⁻¹) = α g) (x y : K[G]) :
    groupAlgebraForm α (x * y) = groupAlgebraForm α (y * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, mul_add, map_add, map_add, ha, hb]
  | single g c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_mul, mul_add, map_add, map_add, ha, hb]
    | single h c' =>
      rw [single_mul_single, single_mul_single, groupAlgebraForm_single, groupAlgebraForm_single,
        mul_comm c, ← hα (g * h) h]
      simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- The action of `KG` on the columns of one factor of a decomposition of `KG` into matrix
algebras. -/
noncomputable def factorHom {n : ℕ} {d : Fin n → ℕ}
    (φ : K[G] ≃ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (i : Fin n) :
    K[G] →ₐ[K] Module.End K (Fin (d i) → K) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin (d i)) (Fin (d i)) K ≃ₐ[K] _).toAlgHom.comp
    ((Pi.evalAlgHom K (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i).comp φ.toAlgHom)

theorem factorHom_apply {n : ℕ} {d : Fin n → ℕ}
    (φ : K[G] ≃ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (i : Fin n) (a : K[G]) :
    factorHom φ i a = Matrix.toLin' (φ a i) :=
  rfl

/-- The representation of `G` on the columns of one factor of a decomposition of `KG` into matrix
algebras. -/
noncomputable def factorRep {n : ℕ} {d : Fin n → ℕ}
    (φ : K[G] ≃ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (i : Fin n) : FDRep K G :=
  FDRep.of ((factorHom φ i : K[G] →* Module.End K (Fin (d i) → K)).comp (of K G))

theorem asAlgebraHom_factorRep {n : ℕ} {d : Fin n → ℕ}
    (φ : K[G] ≃ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (i : Fin n) :
    Representation.asAlgebraHom (factorRep φ i).ρ = factorHom φ i :=
  (lift_unique' (factorHom φ i)).symm

theorem character_factorRep {n : ℕ} {d : Fin n → ℕ}
    (φ : K[G] ≃ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (i : Fin n) (g : G) :
    (factorRep φ i).character g = (φ (of K G g) i).trace :=
  Matrix.trace_toLin'_eq _

theorem mem_blockClassFunctions_iff [Fintype G] {e : K[G]} {α : G → K} :
    α ∈ blockClassFunctions e ↔
      (∀ g h, α (h * g * h⁻¹) = α g) ∧ ∀ g, ∑ x, e.coeff x * α (x * g) = α g := by
  simp [blockClassFunctions, sub_eq_zero]

/-- The class functions of the idempotent `1` are all class functions. -/
theorem mem_blockClassFunctions_one [Fintype G] {α : G → K} :
    α ∈ blockClassFunctions (1 : K[G]) ↔ ∀ g h, α (h * g * h⁻¹) = α g :=
  mem_blockClassFunctions_iff.trans (and_iff_left fun g => by
    rw [← groupAlgebraForm_mul_of, one_mul, of_apply, groupAlgebraForm_single, one_mul])

theorem groupAlgebraForm_character (V : FDRep K G) (a : K[G]) :
    groupAlgebraForm V.character a =
      LinearMap.trace K V (Representation.asAlgebraHom V.ρ a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single g c =>
    rw [groupAlgebraForm_single, Representation.asAlgebraHom_single, map_smul, smul_eq_mul]
    rfl

/-- The characters of the modules on which `e` acts as the identity are class functions of `e`. -/
theorem blockCharacters_subset [Fintype G] (e : K[G]) :
    (blockCharacters e : Set (G → K)) ⊆ blockClassFunctions e := by
  have h : blockCharacters e ≤ (blockClassFunctions e).toAddSubgroup := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨V, hV, rfl⟩
    refine mem_blockClassFunctions_iff.2 ⟨fun g h => V.char_conj g h, fun g => ?_⟩
    rw [← groupAlgebraForm_mul_of, groupAlgebraForm_character, map_mul, hV, one_mul,
      Representation.asAlgebraHom_of]
    rfl
  exact h

/-- **The characters of a block span its class functions**, if the order of `G` is invertible in `K`
and every simple `KG`-module has only scalar endomorphisms. -/
theorem span_blockCharacters [Fintype G] (hG : (Nat.card G : K) ≠ 0)
    (hK : ∀ S : Ideal K[G], IsSimpleModule K[G] S →
      Function.Surjective (algebraMap K (Module.End K[G] S)))
    {e : K[G]} (he : IsIdempotentElem e) (hc : IsMulCentral e) :
    Submodule.span K (blockCharacters e : Set (G → K)) = blockClassFunctions e := by
  classical
  refine le_antisymm (Submodule.span_le.2 (blockCharacters_subset e)) fun α hα => ?_
  obtain ⟨n, d, hd, ⟨φ⟩⟩ := exists_algEquiv_pi_matrix hG hK
  obtain ⟨hα₁, hα₂⟩ := mem_blockClassFunctions_iff.1 hα
  obtain ⟨c, hφ⟩ := exists_eq_sum_mul_trace (groupAlgebraForm α ∘ₗ φ.symm.toLinearMap) fun x y => by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
    exact groupAlgebraForm_mul_comm hα₁ _ _
  have hi : ∀ i, φ e i = 0 ∨ φ e i = 1 := fun i => by
    obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 fun j k => by
      have h := (hc.comm (φ.symm (Pi.single i (Matrix.single j k 1)))).map φ
      rw [AlgEquiv.apply_symm_apply] at h
      have h' := congrFun h.eq i
      rw [Pi.mul_apply, Pi.mul_apply, Pi.single_eq_same] at h'
      exact Commute.symm h'
    have := hd i
    have h := congrFun (congrArg φ he.eq) i
    rw [map_mul, Pi.mul_apply, ← hr, ← map_mul, Matrix.scalar_inj] at h
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 h with h | h
    · exact Or.inl (by rw [← hr, h, map_zero])
    · exact Or.inr (by rw [← hr, h, map_one])
  have h : α = ∑ i, c i • if φ e i = 1 then (factorRep φ i).character else 0 := by
    funext g
    rw [← hα₂ g, ← groupAlgebraForm_mul_of]
    have h := hφ (φ (e * of K G g))
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply] at h
    rw [h, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    have := hd i
    rcases hi i with h0 | h1
    · rw [h0, zero_mul, Matrix.trace_zero, if_neg zero_ne_one, Pi.zero_apply]
    · rw [h1, one_mul, if_pos rfl, character_factorRep]
  rw [h]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  split_ifs with h1
  · refine Submodule.subset_span (AddSubgroup.subset_closure ⟨_, ?_, rfl⟩)
    have h2 : factorHom φ i e = 1 := by rw [factorHom_apply, h1, Matrix.toLin'_one]; rfl
    exact (DFunLike.congr_fun (asAlgebraHom_factorRep φ i) e).trans h2
  · exact Submodule.zero_mem _

end ComplementaryLemmas
