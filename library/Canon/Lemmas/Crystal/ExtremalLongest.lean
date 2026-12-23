/-
The lowest weight vector of an integrable highest weight module does not depend on the reduced
word.
-/
import Canon.Lemmas.Crystal.ExtremalGlobal
import Canon.Lemmas.Crystal.Global.Final
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.RootSystem.WordRootOrder

/-!
# The lowest weight vector and the reduced words of the longest element

Let `C` be a Cartan datum of finite type, `V(λ) = IntegrableModule.RootForm C n` and `S_i = braidOp C n i`
Lusztig's braid operators.  For a reduced word `[i_m, …, i_1]` of the longest element of the
Weyl group the vector `S_{i_m}⁻¹ ⋯ S_{i_1}⁻¹ v_λ = F_{i_m}^(N_m) ⋯ F_{i_1}^(N_1) v_λ` is a lowest
weight vector.  This file proves that it is the same vector for every such word.

The braid operators of a word `u` carry the torus along, `S_u K_j = K_(w α_j) S_u` with `w` the
product of the reflections of `u`.  Two words with the same product `w` therefore give vectors
`x`, `x'` with `S_u x = S_u' x' = v_λ` on which the torus acts in the same way, so `S_u x'` has
the weight `λ` and is a multiple of `v_λ = S_u x`: the vector `x'` is a multiple of `x`.  For
reduced words both are members of the lower global basis, which is linearly independent, so
they are equal.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.prod_map_braidOp_mul_opK`: `S_u K_j = K_(w α_j) S_u`.
* `QuantumGroup.IntegrableModule.RootForm.exists_eq_smul_of_prod_map_braidOp_eq_vector`: two words with
  the same product of reflections give proportional vectors.
* `QuantumGroup.IntegrableModule.RootForm.prod_map_braidOpInv_vector_eq_of_isLongestWord`: the vector
  of a reduced word of the longest element does not depend on the word.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (n : I → ℕ)

/-- The braid operators of a word carry the torus along: `S_u K_j = K_(w α_j) S_u` on `V(λ)`,
where `w` is the product of the reflections of the word `u`. -/
theorem prod_map_braidOp_mul_opK (hC : C.IsFiniteType) (u : List I) (j : I) :
    (u.map (braidOp C n)).prod * opK C n j =
      opTorus C n (RootDatum.rootLattice C) (rootWeight C n)
        (C.wordProd u (Finsupp.single j 1)) * (u.map (braidOp C n)).prod := by
  have h := prod_map_braidOp_mul_lift C n hC u
    (FreeAlgebra.ι (RatFunc ℚ) (Sum.inr (Sum.inr (Sum.inl j))))
  rw [FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inr, Sum.elim_inl] at h
  rw [h]
  congr 1
  have hq := mk0_X_pow_ne_one
  set T : I → Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) →ₐ[RatFunc ℚ] Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C) :=
    fun i => (Uq.braid (RatFunc ℚ) _ hC hq i : _ →ₐ[RatFunc ℚ] _) with hTdef
  have hlift := fun (i : I) (x : FreeAlgebra (RatFunc ℚ) (I ⊕ I ⊕ I ⊕ I)) =>
    Uq.lift_braidSubst (C := C) hq i (T i) (Uq.braid_E hC hq i) (Uq.braid_F hC hq i)
      (Uq.braid_K hC hq i) x
  rw [← uqRep_lift, lift_foldr_braidSubst _ C _ _ _ _ T hlift, FreeAlgebra.lift_ι_apply,
    Sum.elim_inr, Sum.elim_inr, Sum.elim_inl]
  have hK : ∀ (w : List I) (μ : I →₀ ℤ), w.foldr (fun i y => T i y)
      (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) μ) =
      Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (C.wordProd w μ) := by
    intro w
    induction w with
    | nil => intro μ; rfl
    | cons i w ih =>
      intro μ
      rw [List.foldr_cons, ih, CartanDatum.wordProd_cons, AddMonoidHom.comp_apply]
      exact Uq.braid_K hC hq i _
  rw [hK]
  exact rep_K C n (RootDatum.rootLattice C) (rootWeight_root C n) _

omit [DecidableEq I] in
/-- In finite type a vector of `V(λ)` on which the elements `K_(w α_j)` of the torus, for the
product `w` of the reflections of a word, act as on the highest weight vector has the weight
`λ`. -/
theorem mem_weightSpace_zero_of_opTorus_wordProd (hC : C.IsFiniteType) (u : List I)
    {z : IntegrableModule.RootForm C n}
    (hz : ∀ j, opTorus C n (RootDatum.rootLattice C) (rootWeight C n)
        (C.wordProd u (Finsupp.single j 1)) z =
      ((RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C) (rootWeight C n)
        (C.wordProd u (Finsupp.single j 1)) 0) • z) :
    z ∈ weightSpace C n 0 := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (Carrier.weightSpace C n))
    (isInternal_weightSpace C n)
  have hd : ∀ ν : I →₀ ℕ, ν ≠ 0 → (e.symm z) ν = 0 := by
    intro ν hν
    by_contra hne
    have hj : ∀ j, torusExp C (RootDatum.rootLattice C) (rootWeight C n)
        (C.wordProd u (Finsupp.single j 1)) ν =
        torusExp C (RootDatum.rootLattice C) (rootWeight C n)
          (C.wordProd u (Finsupp.single j 1)) 0 := by
      intro j
      have h1 := hz j
      have h2 : DirectSum.lmap (fun ν => ((RatFunc.X : RatFunc ℚ) ^
            torusExp C (RootDatum.rootLattice C) (rootWeight C n)
              (C.wordProd u (Finsupp.single j 1)) ν) •
          (LinearMap.id : Carrier.weightSpace C n ν →ₗ[RatFunc ℚ] _)) (e.symm z) =
          ((RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C) (rootWeight C n)
            (C.wordProd u (Finsupp.single j 1)) 0) • e.symm z := by
        apply e.injective
        rw [map_smul, e.apply_symm_apply]
        exact h1
      have h3 := DFunLike.congr_fun h2 ν
      rw [DirectSum.lmap_apply] at h3
      have h4 : ((RatFunc.X : RatFunc ℚ) ^
            torusExp C (RootDatum.rootLattice C) (rootWeight C n)
              (C.wordProd u (Finsupp.single j 1)) ν -
          (RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C) (rootWeight C n)
            (C.wordProd u (Finsupp.single j 1)) 0) • (e.symm z) ν = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact h3
      by_contra hne'
      exact hne ((smul_eq_zero.mp h4).resolve_left
        (sub_ne_zero.mpr fun h => hne' (ratFunc_X_zpow_injective h)))
    let φ : (I →₀ ℤ) →+ ℤ := AddMonoidHom.mk' (fun μ =>
      torusExp C (RootDatum.rootLattice C) (rootWeight C n) μ ν -
        torusExp C (RootDatum.rootLattice C) (rootWeight C n) μ 0) (fun a b => by
      rw [torusExp_add, torusExp_add]
      ring)
    have hφ : φ.comp (C.wordProd u) = 0 := by
      refine Finsupp.addHom_ext fun j a => ?_
      rw [← Finsupp.smul_single_one, map_zsmul, AddMonoidHom.zero_apply]
      have h0 : φ.comp (C.wordProd u) (Finsupp.single j 1) = 0 := sub_eq_zero.mpr (hj j)
      rw [h0, smul_zero]
    obtain ⟨μ, hμ⟩ := exists_torusExp_ne C hC (rootWeight C n) hν
    refine hμ (sub_eq_zero.mp ?_)
    have h6 := DFunLike.congr_fun hφ (C.wordProd u.reverse μ)
    rw [AddMonoidHom.comp_apply, C.wordProd_apply_reverse, AddMonoidHom.zero_apply] at h6
    exact h6
  have h5 : e.symm z = DirectSum.of (fun ν => Carrier.weightSpace C n ν) 0 ((e.symm z) 0) := by
    refine DFinsupp.ext fun ν => ?_
    by_cases hν : ν = 0
    · subst hν
      rw [DirectSum.of_eq_same]
    · rw [hd ν hν, DirectSum.of_eq_of_ne _ _ _ hν]
  have h7 : z = ((e.symm z) 0 : IntegrableModule.RootForm C n) := by
    conv_lhs => rw [← e.apply_symm_apply z, h5]
    exact DirectSum.coeLinearMap_of _ _ _
  rw [h7]
  exact ((e.symm z) 0).2

/-- If the products of the reflections of two words agree and the braid operators of the two
words map `x` and `x'` to the highest weight vector, then `x'` is a multiple of `x`. -/
theorem exists_eq_smul_of_prod_map_braidOp_eq_vector (hC : C.IsFiniteType) {u u' : List I}
    (h : C.wordProd u = C.wordProd u') {x x' : IntegrableModule.RootForm C n}
    (hx : (u.map (braidOp C n)).prod x = vector C n)
    (hx' : (u'.map (braidOp C n)).prod x' = vector C n) : ∃ c : RatFunc ℚ, x' = c • x := by
  have hK : ∀ j, opK C n j x' =
      ((RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C) (rootWeight C n)
        (C.wordProd u (Finsupp.single j 1)) 0) • x' := by
    intro j
    refine prod_map_braidOp_injective C n hC u' ?_
    have h1 := LinearMap.congr_fun (prod_map_braidOp_mul_opK C n hC u' j) x'
    rw [Module.End.mul_apply, Module.End.mul_apply, hx',
      opTorus_of_mem C n _ _ _ (vector_mem_weightSpace C n)] at h1
    rw [h1, map_smul, hx', h]
  have hz : ∀ j, opTorus C n (RootDatum.rootLattice C) (rootWeight C n)
        (C.wordProd u (Finsupp.single j 1)) ((u.map (braidOp C n)).prod x') =
      ((RatFunc.X : RatFunc ℚ) ^ torusExp C (RootDatum.rootLattice C) (rootWeight C n)
        (C.wordProd u (Finsupp.single j 1)) 0) • (u.map (braidOp C n)).prod x' := by
    intro j
    have h1 := LinearMap.congr_fun (prod_map_braidOp_mul_opK C n hC u j) x'
    rw [Module.End.mul_apply, Module.End.mul_apply, hK j, map_smul] at h1
    exact h1.symm
  have hz0 : (u.map (braidOp C n)).prod x' ∈ Carrier.weightSpace C n 0 :=
    mem_weightSpace_zero_of_opTorus_wordProd C n hC u hz
  rw [weightSpace_zero, Submodule.mem_span_singleton] at hz0
  obtain ⟨c, hc⟩ := hz0
  refine ⟨c, prod_map_braidOp_injective C n hC u ?_⟩
  rw [map_smul, hx, hc]

/-- **The lowest weight vector does not depend on the reduced word.**  In finite type the
vectors `S_{i_m}⁻¹ ⋯ S_{i_1}⁻¹ v_λ` of two reduced words of the longest element of the Weyl
group are equal. -/
theorem prod_map_braidOpInv_vector_eq_of_isLongestWord (hC : C.IsFiniteType) {l l' : List I}
    (hl : C.IsLongestWord l) (hl' : C.IsLongestWord l') :
    (l.map (braidOpInv C n)).prod (vector C n) = (l'.map (braidOpInv C n)).prod (vector C n) := by
  obtain ⟨x, hx, hS⟩ := exists_mem_globalBasis_prod_map_braidOp_eq_vector C n hC
    (CartanDatum.IsReducedWord.reverse C hl.1)
  obtain ⟨x', hx', hS'⟩ := exists_mem_globalBasis_prod_map_braidOp_eq_vector C n hC
    (CartanDatum.IsReducedWord.reverse C hl'.1)
  have e1 : (l.map (braidOpInv C n)).prod (vector C n) = x := by
    rw [← hS, ← Module.End.mul_apply, prod_map_braidOpInv_mul_prod_map_braidOp_reverse C n hC,
      Module.End.one_apply]
  have e2 : (l'.map (braidOpInv C n)).prod (vector C n) = x' := by
    rw [← hS', ← Module.End.mul_apply, prod_map_braidOpInv_mul_prod_map_braidOp_reverse C n hC,
      Module.End.one_apply]
  rw [e1, e2]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_prod_map_braidOp_eq_vector C n hC
    (CartanDatum.IsLongestWord.wordProd_eq C (CartanDatum.IsLongestWord.reverse C hl)
      (CartanDatum.IsLongestWord.reverse C hl')) hS hS'
  have hli := ((global_basis_existence_of_globalInv (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (IntegrableModule.RootForm.globalInv C)).2.2.2.2.2.2 n).2.2.2.2.1
  have h1 : (1 : RatFunc ℚ) • ((⟨x', hx'⟩ : globalBasis C n) : IntegrableModule.RootForm C n) =
      c • ((⟨x, hx⟩ : globalBasis C n) : IntegrableModule.RootForm C n) := by
    rw [one_smul]
    exact hc
  have h2 := hli.eq_of_smul_apply_eq_smul_apply 1 c ⟨x', hx'⟩ ⟨x, hx⟩ one_ne_zero h1
  exact (congrArg Subtype.val h2).symm

end IntegrableModule.RootForm

end QuantumGroup
