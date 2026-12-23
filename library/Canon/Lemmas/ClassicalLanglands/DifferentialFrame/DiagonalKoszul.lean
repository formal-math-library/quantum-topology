import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.RelativeDeRham
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExternalFrameModule

/-!
# The tensor product of two holonomic modules along the diagonal

Let `D` carry a frame over `A` with coordinates `xᵢ` and let `M`, `N` be `D`-modules. On `M ⊗ N`,
with `A` acting through the first factor and the derivations diagonally, the differences
`xᵢ ⊗ 1 - 1 ⊗ xᵢ` and the derivations of the second factor satisfy the relations of the Weyl
algebra. If `M` and `N` are holonomic, the Koszul complex of the differences has holonomic
cohomology: it computes the derived restriction of the external product to the diagonal.

## Main results

* `DifferentialFrame.hasFibreGrowth_diagonal`
* `DifferentialFrame.hasCharDimLE_homology_diagonalKoszul`
-/

noncomputable section

open CategoryTheory TensorProduct Module

namespace DifferentialFrame

universe u

variable {k A D : Type u} [Field k] [CommRing A] [Algebra k A] [Ring D]
  [Algebra k D] {n : ℕ} {Φ : DifferentialFrame A D n}
  (hk : ∀ c, Φ.coeff (algebraMap k A c) = algebraMap k D c) (x : Fin n → A)
  {σ : Type} [Finite σ] {g : σ → A} (hg : Algebra.adjoin k (Set.range g) = ⊤)
  {M N : Type u} [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]
  {P : Type u} [AddCommGroup P] [Module k P] [Module D P] [IsScalarTower k D P]
  (μ : M ⊗[k] N ≃ₗ[k] P)
  (hcoeff : ∀ f (a : M) (b : N), Φ.coeff f • μ (a ⊗ₜ b) = μ ((Φ.coeff f • a) ⊗ₜ b))
  (hop : ∀ i (a : M) (b : N),
    Φ.op i • μ (a ⊗ₜ b) = μ ((Φ.op i • a) ⊗ₜ b) + μ (a ⊗ₜ (Φ.op i • b)))
  {X T : Fin n → (P →ₗ[D] P)}
  (hX : ∀ l (a : M) (b : N), X l (μ (a ⊗ₜ b)) = μ (a ⊗ₜ (Φ.op l • b)))
  (hT : ∀ l (a : M) (b : N),
    T l (μ (a ⊗ₜ b)) = μ ((Φ.coeff (x l) • a) ⊗ₜ b) - μ (a ⊗ₜ (Φ.coeff (x l) • b)))

include hk hg hcoeff hop hX hT

/-- The external product of holonomic modules has growth `2n` along the diagonal. -/
theorem hasFibreGrowth_diagonal (hM : Φ.HasCharDimLE M n) (hN : Φ.HasCharDimLE N n) :
    Φ.HasFibreGrowth k g X T := by
  let _ := externalModule k D D M N
  have := externalModule_isScalarTower k D D M N
  let _ : Module (D ⊗[k] D) P := μ.symm.toAddEquiv.module (D ⊗[k] D)
  have hsmul : ∀ (z : D ⊗[k] D) (m : M ⊗[k] N), z • μ m = μ (z • m) := fun z m =>
    congrArg (fun w => μ (z • w)) (μ.symm_apply_apply m)
  have : IsScalarTower k (D ⊗[k] D) P := ⟨fun c z p => by
    obtain ⟨m, rfl⟩ := μ.surjective p
    rw [hsmul, hsmul, smul_assoc, map_smul]⟩
  obtain ⟨F, C, hF, hC⟩ := (hM.hasGrowth hk hg).external hk hk
    (μ := μ.toLinearMap) μ.surjective (fun S S' a b => hsmul _ _) (hN.hasGrowth hk hg)
  choose e he using hF.exists_coeff_mem (prod_coeff_algebraMap hk hk) (adjoin_prod_eq_top k hg hg)
  let b := Finset.univ.sup (fun l => e (x l ⊗ₜ[k] 1 - 1 ⊗ₜ[k] x l)) + 1
  have hstep : ∀ j, b * j + b = b * (j + 1) := fun j => (Nat.mul_succ b j).symm
  have hmul : ∀ (f : P →ₗ[k] P) (z : D ⊗[k] D),
      (∀ a c, f (μ (a ⊗ₜ c)) = z • μ (a ⊗ₜ[k] c)) → ∀ p, f p = z • p := fun f z h p => by
    obtain ⟨m, rfl⟩ := μ.surjective p
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => exact h a c
    | add m m' hm hm' => rw [map_add, map_add, smul_add, hm, hm']
  have hcoeff' : ∀ f (m : P), Φ.coeff f • m = (prod hk hk).coeff (f ⊗ₜ[k] 1) • m := fun f =>
    hmul (Algebra.lsmul k k _ (Φ.coeff f)) _ fun a c => by
      rw [prod_coeff_tmul, map_one, hsmul, externalModule_tmul_smul, one_smul]
      exact hcoeff f a c
  have hop' : ∀ i (m : P), Φ.op i • m =
      (prod hk hk).op (Fin.castAdd n i) • m + (prod hk hk).op (Fin.natAdd n i) • m := fun i m => by
    rw [← add_smul]
    refine hmul (Algebra.lsmul k k _ (Φ.op i)) _ (fun a c => ?_) m
    rw [add_smul, prod_op_castAdd, prod_op_natAdd, hsmul, hsmul, externalModule_tmul_smul,
      externalModule_tmul_smul, one_smul, one_smul]
    exact hop i a c
  have hX' : ∀ l m, X l m = (prod hk hk).op (Fin.natAdd n l) • m := fun l =>
    hmul ((X l).restrictScalars k) _ fun a c => by
      rw [prod_op_natAdd, hsmul, externalModule_tmul_smul, one_smul]
      exact hX l a c
  have hT' : ∀ l m, T l m = (prod hk hk).coeff (x l ⊗ₜ[k] 1 - 1 ⊗ₜ[k] x l) • m := fun l =>
    hmul ((T l).restrictScalars k) _ fun a c => by
      rw [map_sub, sub_smul, prod_coeff_tmul, prod_coeff_tmul, map_one, hsmul, hsmul,
        externalModule_tmul_smul, externalModule_tmul_smul, one_smul, one_smul]
      exact hT l a c
  refine ⟨fun j => F (b * j), C * b ^ (n + n), ⟨fun p q hpq => hF.mono (Nat.mul_le_mul_left _ hpq),
    fun j => hF.finite _, fun s j m hm => ?_, fun i j m hm => ?_, fun m => ?_⟩,
    fun l j m hm => ?_, fun l j m hm => ?_, fun j => (hC _).trans ?_⟩
  · rw [hcoeff']
    exact hF.mono (by rw [← hstep]; omega) (hF.coeff_mem (Sum.inl s) _ m hm)
  · rw [hop']
    exact add_mem (hF.mono (by rw [← hstep]; omega) (hF.op_mem _ _ m hm))
      (hF.mono (by rw [← hstep]; omega) (hF.op_mem _ _ m hm))
  · exact (hF.exhaustive m).imp fun j hj => hF.mono (Nat.le_mul_of_pos_left j (by omega)) hj
  · rw [hX']
    exact hF.mono (by rw [← hstep]; omega) (hF.op_mem _ _ m hm)
  · rw [hT']
    have := Finset.le_sup (f := fun l => e (x l ⊗ₜ[k] 1 - 1 ⊗ₜ[k] x l)) (Finset.mem_univ l)
    exact hF.mono (by rw [← hstep]; omega) (he _ _ m hm)
  · rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [← hstep]; omega) _)

/-- **The derived restriction to the diagonal of an external product of holonomic modules is
holonomic.** -/
theorem hasCharDimLE_homology_diagonalKoszul [CharZero k]
    (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)
    (hM : Φ.HasCharDimLE M n) (hN : Φ.HasCharDimLE N n)
    (hc : ∀ a b, ModuleCat.ofHom (T a) ≫ ModuleCat.ofHom (T b) =
      ModuleCat.ofHom (T b) ≫ ModuleCat.ofHom (T a)) (i : ℤ) :
    Φ.HasCharDimLE
      ((CochainComplex.koszulComplex n (fun l => ModuleCat.ofHom (T l)) hc).homology i :
        ModuleCat.{u} D) n := by
  refine hasCharDimLE_homology_koszulComplex hk x hx hg (X := X) (T := T)
    (fun a b m => ?_) (fun a b m => ?_) (hasFibreGrowth_diagonal hk x hg μ hcoeff hop hX hT hM hN) hc i
  · exact congrArg (fun φ : ModuleCat.of D P ⟶ _ => φ.hom m) (hc b a)
  · obtain ⟨m, rfl⟩ := μ.surjective m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [hX, hT, map_sub]
      rw [← mul_smul (Φ.op b) (Φ.coeff (x a)) q, Φ.op_coeff, hx, add_smul, mul_smul, tmul_add,
        map_add]
      rcases eq_or_ne a b with rfl | hab
      · rw [if_pos rfl, if_pos rfl, map_one, one_smul, sub_add_eq_sub_sub, sub_add_cancel]
      · rw [if_neg (Ne.symm hab), if_neg hab, map_zero, zero_smul, tmul_zero, map_zero]; abel
    | add m m' hm hm' =>
      simp only [map_add, hm, hm']
      split_ifs <;> abel

end DifferentialFrame
