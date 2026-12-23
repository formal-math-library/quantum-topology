/-
The computational subspace of blocks of anyons as a tensor power of the fusion space of a block.
-/
import Canon.Anyon.LineProtocol
import Canon.Lemmas.Anyon.LineProtocol

/-!
# The computational subspace of `n` blocks is an `n`-th tensor power

The product `f₁ ⊗ ⋯ ⊗ fₙ` of block states is multilinear, and the inner product of two such
products is the product of the inner products of the factors. So, for a simple block charge `y`
and a unit state `t` of the charges of the blocks, the products of an orthonormal basis of
`Hom(y, x^⊗m)` form an orthonormal basis of the computational subspace.

## Main results

* `Anyon.blockProductMultilinear`: the product of block states as a multilinear map.
* `Anyon.comp_blockProduct_comp_dagger`: the inner product of two products of block states.
* `Anyon.finrank_codeSpace`: the computational subspace has dimension
  `(dim Hom(y, x^⊗m)) ^ n`, so `3 ^ n` for qutrits and `9` for two of them.
* `Anyon.exists_linearIndependent_span_codeSpace`: an orthonormal basis of products.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- The product of the states of `n + 1` blocks is that of the first with the product of the
others, joined into one line. -/
theorem blockProduct_succ (x y : C) (m n : ℕ)
    (f : Fin (n + 1) → (y ⟶ chargeTensor (List.replicate m x))) :
    blockProduct x y m (n + 1) f =
      (f 0 ⊗ₘ blockProduct x y m n (fun i => f i.succ)) ≫ (lineSplit x m (n * m)).inv ≫
        eqToHom (congrArg (fun N => chargeTensor (List.replicate N x))
          (by ring : m + n * m = (n + 1) * m)) :=
  rfl

omit [DaggerCategory C] [IsCStarFusion C] in
/-- The product of block states is additive in each block. -/
theorem blockProduct_update_add (x y : C) (m : ℕ) :
    ∀ (n : ℕ) (f : Fin n → (y ⟶ chargeTensor (List.replicate m x))) (i : Fin n)
      (u w : y ⟶ chargeTensor (List.replicate m x)),
      blockProduct x y m n (Function.update f i (u + w)) =
        blockProduct x y m n (Function.update f i u) +
          blockProduct x y m n (Function.update f i w)
  | 0, _, i, _, _ => i.elim0
  | n + 1, f, i, u, w => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    induction i using Fin.cases with
    | zero =>
      have h : ∀ z : y ⟶ chargeTensor (List.replicate m x),
          (fun j : Fin n => Function.update f 0 z j.succ) = fun j => f j.succ := fun z =>
        funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
      simp only [blockProduct_succ, Function.update_self, h]
      rw [MonoidalPreadditive.add_tensor, Preadditive.add_comp]
      rfl
    | succ i =>
      have h : ∀ z : y ⟶ chargeTensor (List.replicate m x),
          (fun j : Fin n => Function.update f i.succ z j.succ) =
            Function.update (fun j => f j.succ) i z := fun z =>
        funext fun j => by
          simp only [Function.update_apply, Fin.succ_inj]
      simp only [blockProduct_succ, h, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      rw [blockProduct_update_add x y m n _ i u w, MonoidalPreadditive.tensor_add,
        Preadditive.add_comp]
      rfl

omit [DaggerCategory C] [IsCStarFusion C] in
/-- The product of block states is homogeneous in each block. -/
theorem blockProduct_update_smul (x y : C) (m : ℕ) :
    ∀ (n : ℕ) (f : Fin n → (y ⟶ chargeTensor (List.replicate m x))) (i : Fin n) (a : ℂ)
      (u : y ⟶ chargeTensor (List.replicate m x)),
      blockProduct x y m n (Function.update f i (a • u)) =
        a • blockProduct x y m n (Function.update f i u)
  | 0, _, i, _, _ => i.elim0
  | n + 1, f, i, a, u => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    induction i using Fin.cases with
    | zero =>
      have h : ∀ z : y ⟶ chargeTensor (List.replicate m x),
          (fun j : Fin n => Function.update f 0 z j.succ) = fun j => f j.succ := fun z =>
        funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
      simp only [blockProduct_succ, Function.update_self, h]
      rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.smul_comp,
        ← tensorHom_def]
      rfl
    | succ i =>
      have h : ∀ z : y ⟶ chargeTensor (List.replicate m x),
          (fun j : Fin n => Function.update f i.succ z j.succ) =
            Function.update (fun j => f j.succ) i z := fun z =>
        funext fun j => by
          simp only [Function.update_apply, Fin.succ_inj]
      simp only [blockProduct_succ, h, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      rw [blockProduct_update_smul x y m n _ i a u, tensorHom_def, MonoidalLinear.whiskerLeft_smul,
        Linear.comp_smul, Linear.smul_comp, ← tensorHom_def]
      rfl

/-- The product of block states as a multilinear map of the states of the blocks. -/
noncomputable def blockProductMultilinear (x y : C) (m n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => y ⟶ chargeTensor (List.replicate m x))
      (chargeTensor (List.replicate n y) ⟶ chargeTensor (List.replicate (n * m) x)) where
  toFun := blockProduct x y m n
  map_update_add' {_} f i u w := by
    convert blockProduct_update_add x y m n f i u w
  map_update_smul' {_} f i a u := by
    convert blockProduct_update_smul x y m n f i a u

/-- The product of two products of block states: where the factors have the inner products
`a i`, it is the product of the `a i`. -/
theorem blockProduct_comp_dagger (x y : C) (m : ℕ) :
    ∀ (n : ℕ) (f g : Fin n → (y ⟶ chargeTensor (List.replicate m x))) (a : Fin n → ℂ),
      (∀ i, f i ≫ dagger (g i) = a i • 𝟙 y) →
        blockProduct x y m n f ≫ dagger (blockProduct x y m n g) =
          (∏ i, a i) • 𝟙 (chargeTensor (List.replicate n y))
  | 0, f, g, a, _ => by
    rw [Fin.prod_univ_zero, one_smul]
    simp only [blockProduct, DaggerCategory.dagger_eqToHom]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  | n + 1, f, g, a, h => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    have ih := blockProduct_comp_dagger x y m n (fun i => f i.succ) (fun i => g i.succ)
      (fun i => a i.succ) fun i => h i.succ
    rw [blockProduct_succ, blockProduct_succ]
    change ((f 0 ⊗ₘ blockProduct x y m n fun i => f i.succ) ≫ (lineSplit x m (n * m)).inv ≫
        eqToHom _) ≫ dagger ((g 0 ⊗ₘ blockProduct x y m n fun i => g i.succ) ≫
        (lineSplit x m (n * m)).inv ≫ eqToHom _) =
      (∏ i, a i) • 𝟙 (y ⊗ chargeTensor (List.replicate n y))
    simp only [dagger_comp, DaggerCategory.dagger_eqToHom, dagger_lineSplit_inv,
      IsUnitaryFusion.dagger_tensorHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Iso.inv_hom_id_assoc]
    erw [tensorHom_comp_tensorHom, h 0, ih]
    rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      smul_smul, Category.id_comp, Fin.prod_univ_succ]

/-- The inner product of two code states: the product of the inner products of their blocks,
times that of the state `t` with itself. -/
theorem comp_blockProduct_comp_dagger (x y : C) (m n : ℕ) {c : C}
    {t : c ⟶ chargeTensor (List.replicate n y)} (ht : t ≫ dagger t = 𝟙 c)
    (f g : Fin n → (y ⟶ chargeTensor (List.replicate m x))) (a : Fin n → ℂ)
    (h : ∀ i, f i ≫ dagger (g i) = a i • 𝟙 y) :
    (t ≫ blockProduct x y m n f) ≫ dagger (t ≫ blockProduct x y m n g) =
      (∏ i, a i) • 𝟙 c := by
  rw [dagger_comp, Category.assoc, ← Category.assoc (blockProduct x y m n f),
    blockProduct_comp_dagger x y m n f g a h, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, ht]

open scoped Classical in
/-- The products of an orthonormal basis of the fusion space of a block are a basis of the
computational subspace: the states `(v_{σ 1} ⊗ ⋯ ⊗ v_{σ n}) ∘ t` are orthonormal and span it. -/
theorem exists_linearIndependent_span_codeSpace (x y : C) [Simple y] (m n : ℕ)
    (c : SimpleClass C) (t : c.out ⟶ chargeTensor (List.replicate n y)) (ht : IsUnitState t) :
    ∃ w : (Fin n → Fin (Module.finrank ℂ (y ⟶ chargeTensor (List.replicate m x)))) →
        (c.out ⟶ chargeTensor (List.replicate (n * m) x)),
      (∀ σ τ, w σ ≫ dagger (w τ) = if σ = τ then 𝟙 c.out else 0) ∧
        LinearIndependent ℂ w ∧
        codeSpace x y m n c t =
          Submodule.span ℂ (Set.range fun σ =>
            (Pi.single c (w σ) : TotalState (chargeTensor (List.replicate (n * m) x)))) := by
  obtain ⟨v, hv, hspan, -⟩ :=
    exists_orthonormal_hom y (chargeTensor (List.replicate m x))
  have ht' : t ≫ dagger t = 𝟙 c.out := by
    rw [comp_dagger_self_eq_stateNormSq, show stateNormSq t = 1 from ht, Complex.ofReal_one,
      one_smul]
  have horth : ∀ σ τ : Fin n → Fin (Module.finrank ℂ (y ⟶ chargeTensor (List.replicate m x))),
      (t ≫ blockProduct x y m n (v ∘ σ)) ≫ dagger (t ≫ blockProduct x y m n (v ∘ τ)) =
        if σ = τ then 𝟙 c.out else 0 := fun σ τ => by
    rw [comp_blockProduct_comp_dagger x y m n ht' _ _ (fun i => if σ i = τ i then 1 else 0)
      fun i => by
        simp only [Function.comp_apply, hv]
        split_ifs <;> simp]
    by_cases hστ : σ = τ
    · subst hστ
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hστ
      rw [if_neg hστ, Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_smul]
  refine ⟨fun σ => t ≫ blockProduct x y m n (v ∘ σ), horth, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha τ
    have h1 := congrArg (fun u => u ≫ dagger (t ≫ blockProduct x y m n (v ∘ τ))) ha
    simp only [Preadditive.sum_comp, Linear.smul_comp, horth, Limits.zero_comp] at h1
    rw [Finset.sum_eq_single τ (fun σ _ hσ => by rw [if_neg hσ, smul_zero])
      (fun h => absurd (Finset.mem_univ τ) h), if_pos rfl] at h1
    exact (smul_eq_zero.1 h1).resolve_right (id_nonzero c.out)
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨f, rfl⟩
    choose r hr using fun i a => IsLocallyFinite.exists_eq_smul_id_of_simple ℂ y inferInstance
      (f i ≫ dagger (v a))
    have hf : f = fun i => ∑ a, r i a • v a := funext fun i => by
      conv_lhs => rw [← hspan (f i)]
      exact Finset.sum_congr rfl fun a _ => by rw [hr, Linear.smul_comp, Category.id_comp]
    have hexp : blockProduct x y m n f = ∑ σ : Fin n → _, (∏ i, r i (σ i)) •
        blockProduct x y m n (v ∘ σ) := by
      change blockProductMultilinear x y m n f = _
      rw [hf, MultilinearMap.map_sum]
      exact Finset.sum_congr rfl fun σ _ => MultilinearMap.map_smul_univ _ _ _
    refine SetLike.mem_coe.2 ?_
    have hsingle : (Pi.single c (t ≫ blockProduct x y m n f) :
          TotalState (chargeTensor (List.replicate (n * m) x))) =
        ∑ σ : Fin n → _, (∏ i, r i (σ i)) •
          (Pi.single c (t ≫ blockProduct x y m n (v ∘ σ)) :
            TotalState (chargeTensor (List.replicate (n * m) x))) := by
      rw [hexp, Preadditive.comp_sum]
      simp only [Linear.comp_smul]
      funext d
      by_cases hd : d = c
      · subst hd
        simp
      · simp [Pi.single_eq_of_ne hd]
    simp only [hsingle]
    exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
  · rintro _ ⟨σ, rfl⟩
    exact Submodule.subset_span ⟨v ∘ σ, by congr⟩

/-- The computational subspace of `n` blocks of charge `y` is the `n`-th tensor power of the
fusion space of one block: its dimension is `(dim Hom(y, x^⊗m)) ^ n`. -/
theorem finrank_codeSpace (x y : C) [Simple y] (m n : ℕ) (c : SimpleClass C)
    (t : c.out ⟶ chargeTensor (List.replicate n y)) (ht : IsUnitState t) :
    Module.finrank ℂ (codeSpace x y m n c t) =
      Module.finrank ℂ (y ⟶ chargeTensor (List.replicate m x)) ^ n := by
  classical
  obtain ⟨w, -, hli, hK⟩ := exists_linearIndependent_span_codeSpace x y m n c t ht
  have hli' : LinearIndependent ℂ fun σ =>
      (Pi.single c (w σ) : TotalState (chargeTensor (List.replicate (n * m) x))) :=
    hli.map' (LinearMap.single ℂ (fun d : SimpleClass C =>
      d.out ⟶ chargeTensor (List.replicate (n * m) x)) c)
      (LinearMap.ker_eq_bot.2 fun a b h => Pi.single_injective c h)
  rw [hK, finrank_span_eq_card hli', Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Two qutrits: nine dimensions, whatever the unit state of their charges. -/
theorem finrank_codeSpace_two_of_three (x y : C) [Simple y] (m : ℕ)
    (h : Module.finrank ℂ (y ⟶ chargeTensor (List.replicate m x)) = 3) (c : SimpleClass C)
    (t : c.out ⟶ chargeTensor (List.replicate 2 y)) (ht : IsUnitState t) :
    Module.finrank ℂ (codeSpace x y m 2 c t) = 9 := by
  rw [finrank_codeSpace x y m 2 c t ht, h]
  norm_num

end Anyon
