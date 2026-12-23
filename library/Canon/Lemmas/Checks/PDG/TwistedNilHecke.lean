/-
The twisted bimodule of the nilHecke algebras as a left ideal of multiples.
-/
import Canon.Lemmas.Checks.PDG.TwistedSubmodule
import Canon.Lemmas.NilHecke.BlockMonomial
import Canon.Lemmas.NilHecke.SmallPlus.Data
import Canon.Lemmas.PDG.Derived.Regular
import Canon.RingTheory.NilHecke.PDG.Categorification

/-!
# The twisted bimodule of the nilHecke algebras

Along the juxtaposition `NH_n ⊗ NH_m → NH_{n+m}` the element `m (x_1 + ⋯ + x_n)` twists the
restriction, and the bimodule `NH_{n+m}` with the differential `m (x_1 + ⋯ + x_n)` on its generator
is isomorphic to the sub-bimodule `(x_1 ⋯ x_n)^m NH_{n+m}` with the inherited differential.
-/

open CategoryTheory MvPolynomial
open scoped TensorProduct

namespace Checks.TwistedNilHecke

open NilHecke PDG

universe u

variable {k : Type u} [CommRing k] [IsDomain k] {p : ℕ} [Fact p.Prime] [CharP k p] {n m : ℕ}
  {A B C : Alg k p 2} {φA : StrandAlgebra k n ≃ₐ[k] A.carrier}
  {φB : StrandAlgebra k m ≃ₐ[k] B.carrier} {φC : StrandAlgebra k (n + m) ≃ₐ[k] C.carrier}
  {ι : AlgHom (Alg.tensor A B) C}

/-- A polynomial in the dots that is fixed by the swaps inside both blocks commutes with the
juxtaposed diagrams. -/
theorem commute_of_swap (h : IsJuxtaposition φA φB φC ι)
    {ψ : MvPolynomial (Fin (n + m)) k →ₐ[k] StrandAlgebra k (n + m)} (hψ : ∀ i, ψ (X i) = dot k i)
    {f : MvPolynomial (Fin (n + m)) k}
    (hf : ∀ j : Fin (n + m - 1), (j : ℕ) + 1 ≠ n →
      rename (Equiv.swap (leftStrand j) (rightStrand j)) f = f) (t : (Alg.tensor A B).carrier) :
    Commute (φC (ψ f)) (ι.toNonUnitalAlgHom t) := by
  let ι' : A.carrier ⊗[k] B.carrier →ₐ[k] C.carrier := ι.toUnital h.map_one
  have hdot : ∀ i, Commute (φC (ψ f)) (φC (dot k i)) := fun i => by
    rw [← hψ]
    exact ((Commute.all f (X i)).map ψ).map φC
  have hcr : ∀ j : Fin (n + m - 1), (j : ℕ) + 1 ≠ n → Commute (φC (ψ f)) (φC (crossing k j)) :=
    fun j hj => (commute_dotAlgHom_crossing hψ (strandRepHom_injective k _) strandRepHom_dot
      strandRepHom_crossing j (hf j hj)).map φC
  have key : ∀ {r : ℕ} (g : StrandAlgebra k r →ₐ[k] C.carrier),
      (∀ i, Commute (φC (ψ f)) (g (dot k i))) → (∀ j, Commute (φC (ψ f)) (g (crossing k j))) →
        ∀ x, Commute (φC (ψ f)) (g x) := by
    intro r g h₁ h₂ x
    induction (adjoin_range_dot_union_range_crossing k r ▸ Algebra.mem_top :
        x ∈ Algebra.adjoin k (Set.range (dot k) ∪ Set.range (crossing k)))
      using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨j, rfl⟩
      exacts [h₁ i, h₂ j]
    | algebraMap c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right c _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_right h₂
  have hA := key (ι'.comp (Algebra.TensorProduct.includeLeft.comp φA.toAlgHom))
    (fun i => (h.dot_left i).symm ▸ hdot _)
    fun j => (h.crossing_left j ⟨j, by omega⟩ rfl).symm ▸ hcr _ (by simp only; omega)
  have hB := key (ι'.comp (Algebra.TensorProduct.includeRight.comp φB.toAlgHom))
    (fun i => (h.dot_right i).symm ▸ hdot _)
    fun j => (h.crossing_right j ⟨n + j, by omega⟩ rfl).symm ▸ hcr _ (by simp only; omega)
  change Commute (φC (ψ f)) (ι' t)
  induction (t : A.carrier ⊗[k] B.carrier) using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_right _
  | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
  | tmul a b =>
    have e : a ⊗ₜ[k] b = a ⊗ₜ[k] (1 : B.carrier) * (1 : A.carrier) ⊗ₜ[k] b := by simp
    obtain ⟨a, rfl⟩ := φA.surjective a
    obtain ⟨b, rfl⟩ := φB.surjective b
    rw [e, map_mul]
    exact (hA a).mul_right (hB b)

omit [IsDomain k] in
/-- The swaps inside the blocks fix the sum and the product of the first `n` variables. -/
theorem rename_swap_castAdd (j : Fin (n + m - 1)) (hj : (j : ℕ) + 1 ≠ n) :
    rename (Equiv.swap (leftStrand j) (rightStrand j))
        (∑ i : Fin n, X (Fin.castAdd m i) : MvPolynomial (Fin (n + m)) k) =
      ∑ i : Fin n, X (Fin.castAdd m i) ∧
    rename (Equiv.swap (leftStrand j) (rightStrand j))
        (∏ i : Fin n, X (Fin.castAdd m i) : MvPolynomial (Fin (n + m)) k) =
      ∏ i : Fin n, X (Fin.castAdd m i) := by
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ Fin n, ∀ i,
      Equiv.swap (leftStrand j) (rightStrand j) (Fin.castAdd m i) = Fin.castAdd m (e i) := by
    rcases lt_or_ge ((j : ℕ) + 1) n with h | h
    · refine ⟨Equiv.swap ⟨j, by omega⟩ ⟨j + 1, h⟩, fun i => ?_⟩
      simp only [Equiv.swap_apply_def, leftStrand, rightStrand, Fin.ext_iff, Fin.val_castAdd]
      split_ifs <;> rfl
    · refine ⟨Equiv.refl _, fun i => Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne ?_)
        (Fin.ne_of_val_ne ?_)⟩ <;> simp only [leftStrand, rightStrand, Fin.val_castAdd] <;> omega
  simp only [map_sum, map_prod, rename_X, he]
  exact ⟨e.sum_comp fun i => X (Fin.castAdd m i), e.prod_comp fun i => X (Fin.castAdd m i)⟩

/-- **The twisted bimodule is a left ideal of multiples.** For the juxtaposition
`NH_n ⊗ NH_m → NH_{n+m}` let `c = m (x_1 + ⋯ + x_n)` and `z = (x_1 ⋯ x_n)^m`. Then `c` twists the
restriction, `z` commutes with the juxtaposed diagrams, and left multiplication by `z` maps the
bimodule `NH_{n+m}` with `∂ 1 = c`, shifted by `2 n m`, isomorphically to `z NH_{n+m}` with the
degrees and the differential that it has in `NH_{n+m}`. -/
theorem exists_twisted_iso (h : IsJuxtaposition φA φB φC ι) (h0 : IsTwist ι (0 : C.carrier)) :
    let z := φC ((List.ofFn fun i : Fin n => dot k (Fin.castAdd m i)).prod ^ m)
    (∀ t, Commute z (ι.toNonUnitalAlgHom t)) ∧
    ∃ (hc : IsTwist ι (φC ((m : k) • ∑ i : Fin n, dot k (Fin.castAdd m i))))
      (f : ((Mod.regular C).twistedRestrict ι _ hc).shift (2 * n * m) ⟶
        (Mod.regular C).twistedRestrict ι 0 h0),
      (∀ x : C.carrier, (show C.carrier from f.toLinearMap x) = z * x) ∧
        Function.Injective f.toLinearMap ∧
        ∀ i x, f.toLinearMap x ∈ ((Mod.regular C).twistedRestrict ι 0 h0).grading i ↔
          x ∈ (((Mod.regular C).twistedRestrict ι _ hc).shift (2 * n * m)).grading i := by
  intro z
  obtain ⟨a, -, -, hC⟩ := h.exists_param
  obtain ⟨ψ, hψ⟩ := exists_dotAlgHom (k := k) (n + m)
  let y : MvPolynomial (Fin (n + m)) k := ∏ i : Fin n, X (Fin.castAdd m i)
  let s : MvPolynomial (Fin (n + m)) k := ∑ i : Fin n, X (Fin.castAdd m i)
  have hz : z = φC (ψ (y ^ m)) := by
    simp only [z, y, map_pow, ← List.prod_ofFn, map_list_prod, List.map_ofFn, Function.comp_def, hψ]
  have hs : φC ((m : k) • ∑ i : Fin n, dot k (Fin.castAdd m i)) = φC (ψ (m • s)) := by
    simp only [s, map_nsmul, map_sum, hψ, Nat.cast_smul_eq_nsmul]
  have hcz : ∀ t, Commute z (ι.toNonUnitalAlgHom t) := fun t => by
    rw [hz]
    exact commute_of_swap h hψ (fun j hj => by rw [map_pow, (rename_swap_castAdd j hj).2]) t
  have hcs : ∀ t, Commute (φC (ψ (m • s))) (ι.toNonUnitalAlgHom t) :=
    commute_of_swap h hψ fun j hj => by rw [map_nsmul, (rename_swap_castAdd j hj).1]
  let D := mkDerivation k fun i : Fin (n + m) => (X i ^ 2 : MvPolynomial (Fin (n + m)) k)
  have hD : ∀ i, D (X i) = X i ^ 2 := fun i => mkDerivation_X k _ i
  have hdz : C.d z = z * φC (ψ (m • s)) := by
    have := algHom_derivation_of_sq hD C.isPDGAlgebra.leibniz (φC.toAlgHom.comp ψ) (fun i => by
      show C.d (φC (ψ (X i))) = φC (ψ (X i)) ^ 2
      rw [hψ, hC.d_dot, map_pow]) (y ^ m)
    rw [derivation_prod_X_pow hD, mul_comm, map_mul] at this
    rw [hz]
    exact this
  have hinj : ∀ x : C.carrier, z * x = 0 → x = 0 := fun x hx => by
    obtain ⟨x, rfl⟩ := φC.surjective x
    rw [hz, ← map_mul, map_eq_zero_iff _ φC.injective] at hx
    rw [map_eq_zero_iff _ φC.injective]
    refine strandRepHom_injective k _ (LinearMap.ext fun P => ?_)
    have hP := LinearMap.congr_fun (congrArg (strandRepHom k _) hx) P
    rw [map_zero, map_mul, Module.End.mul_apply, LinearMap.zero_apply,
      rep_dotAlgHom hψ strandRepHom_dot] at hP
    rw [map_zero, LinearMap.zero_apply]
    exact (mul_eq_zero.1 hP).resolve_left
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero _))
  have hdot : ∀ i, φC (dot k i) ∈ C.grading 2 := fun i => by
    rw [hC.grading_eq]
    exact ⟨_, Submodule.subset_span ⟨[Sum.inl i], by simp, by simp⟩, rfl⟩
  have hdeg : z ∈ C.grading (2 * n * m) := by
    have := C.isPDGAlgebra.graded
    have h1 := SetLike.pow_mem_graded m (SetLike.list_prod_ofFn_mem_graded (A := C.grading)
      (fun _ : Fin n => (2 : ℤ)) (fun i => φC (dot k (Fin.castAdd m i))) fun i => hdot _)
    rw [List.ofFn_const, List.sum_replicate, smul_smul, nsmul_eq_mul] at h1
    rw [show (2 * n * m : ℤ) = ((m * n : ℕ) : ℤ) * 2 by push_cast; ring,
      show z = (List.ofFn fun i : Fin n => φC (dot k (Fin.castAdd m i))).prod ^ m by
        simp only [z, map_pow, map_list_prod, List.map_ofFn, Function.comp_def]]
    exact h1
  have hc : IsTwist ι (φC (ψ (m • s))) := by
    refine .of_pow_apply_one h.map_one ?_ hcs (hinj _ ?_)
    · rw [← hs, map_smul, map_sum]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => hdot _)
    · have pow : ∀ j : ℕ, ∀ a, (C.d ^ j) (z * a) =
          z * ((C.d + LinearMap.mulLeft k (φC (ψ (m • s)))) ^ j) a := fun j => by
        induction j with
        | zero => exact fun a => rfl
        | succ j ih =>
          intro a
          rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih,
            C.isPDGAlgebra.leibniz, hdz, LinearMap.add_apply, LinearMap.mulLeft_apply, mul_add,
            mul_assoc, add_comm]
      rw [← pow, C.isPDGAlgebra.pow_eq_zero, LinearMap.zero_apply]
  refine ⟨hcz, hs ▸ hc, ?_⟩
  exact TwistedSubmodule.exists_mul_hom _ h0 (Mod.regular C) hdeg hcz (hs.symm ▸ hdz) hinj

/-- **The twist of the source.** Along the juxtaposition `NH_n ⊗ NH_m → NH_{n+m}` the element
`m (x_1 + ⋯ + x_n)` is a twist: the bimodule `NH_{n+m}` whose generator has this differential is a
p-DG bimodule. -/
theorem isTwist_sum_dot (h : IsJuxtaposition φA φB φC ι) :
    IsTwist ι (φC ((m : k) • ∑ i : Fin n, dot k (Fin.castAdd m i))) := by
  have := Fact.mk h.map_one
  obtain ⟨-, hc, -⟩ := exists_twisted_iso h (IsTwist.zero ι)
  exact hc

end Checks.TwistedNilHecke
