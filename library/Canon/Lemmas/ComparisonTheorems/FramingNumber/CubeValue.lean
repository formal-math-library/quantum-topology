/-
The values of cross products and of the complex orientation on the cube.
-/
import Canon.Lemmas.FurtherTheory.EuclideanCube
import Canon.Lemmas.OpenCochains.ComplexOrientation

/-!
# The complex orientation on the cube

The cube `[-1, 1]^(p + q)` is cut into simplices, one for every order of the coordinates.  On the
simplices for which the first `p` coordinates do not come first, the front face misses the origin of
`ℝ^p`.  So the value of a cross product on the cube is the product of the values, and the class of
the complex orientation of `ℂ^n` has the value one on the cube.

## Main results

* `ComparisonTheorems.FramingNumber.evalChain_map_crossProduct_cubeChain`: the value of a cross product.
* `ComparisonTheorems.FramingNumber.evalChain_complexGenerator_cubeChain`: the value one.
-/

open AlgebraicTopology AlgebraicTopology.relativeCohomology Equiv FurtherTheory

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {p q : ℕ}

/-! ### Pairs of permutations -/

/-- A permutation of the first `p` and a permutation of the last `q` of `p + q` indices. -/
def blockPerm (σ : Perm (Fin p)) (τ : Perm (Fin q)) : Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (Perm.sumCongr σ τ)

/-- The inverse of a pair of permutations, at one of the first indices. -/
theorem blockPerm_symm_castAdd (σ : Perm (Fin p)) (τ : Perm (Fin q)) (i : Fin p) :
    (blockPerm σ τ).symm (Fin.castAdd q i) = Fin.castAdd q (σ.symm i) := by
  rw [symm_apply_eq]
  simp [blockPerm, permCongr_apply]

/-- The inverse of a pair of permutations, at one of the last indices. -/
theorem blockPerm_symm_natAdd (σ : Perm (Fin p)) (τ : Perm (Fin q)) (j : Fin q) :
    (blockPerm σ τ).symm (Fin.natAdd p j) = Fin.natAdd p (τ.symm j) := by
  rw [symm_apply_eq]
  simp [blockPerm, permCongr_apply]

/-- A sum over the permutations of `p + q` indices whose terms vanish unless the first `p` indices
are permuted is a sum over pairs of permutations. -/
theorem sum_perm_eq_sum_blockPerm {M : Type*} [AddCommMonoid M] (F : Perm (Fin (p + q)) → M)
    (hF : ∀ π, ∀ i : Fin p, p ≤ (π.symm (Fin.castAdd q i) : ℕ) → F π = 0) :
    ∑ π, F π = ∑ s : Perm (Fin p) × Perm (Fin q), F (blockPerm s.1 s.2) := by
  refine (Finset.sum_of_injOn (fun s : Perm (Fin p) × Perm (Fin q) => blockPerm s.1 s.2)
    (fun s _ t _ h => ?_) (fun _ _ => Finset.mem_univ _) (fun π _ hπ => ?_) fun _ _ => rfl).symm
  · exact Perm.sumCongrHom_injective (finSumFinEquiv.permCongr.injective h)
  · by_contra h0
    have h : ∀ i : Fin p, (π.symm (Fin.castAdd q i) : ℕ) < p := fun i =>
      not_le.1 fun hi => h0 (hF π i hi)
    obtain ⟨⟨σ, τ⟩, hs⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      (σ := finSumFinEquiv.symm.permCongr π.symm) (by
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨_, h i⟩, (finSumFinEquiv_symm_apply_castAdd _).symm.trans
          (congrArg finSumFinEquiv.symm (Fin.ext rfl))⟩)
    have h1 : finSumFinEquiv.permCongr (Perm.sumCongr σ τ) = π.symm := by
      rw [show Perm.sumCongr σ τ = _ from hs]
      ext i
      simp [permCongr_apply]
    exact hπ ⟨(σ.symm, τ.symm), Finset.mem_coe.2 (Finset.mem_univ _), congrArg Equiv.symm h1⟩

/-! ### Cross products -/

/-- The map `ℝ^(p + q) → ℝ^p × ℝ^q` that splits off the last `q` coordinates. -/
def euclideanSplit (p q : ℕ) : C(Fin (p + q) → ℝ, (Fin p → ℝ) × (Fin q → ℝ)) :=
  ⟨fun x => (fun i => x (Fin.castAdd q i), fun j => x (Fin.natAdd p j)), by fun_prop⟩

/-- Splitting off the last coordinates maps a vector other than zero to a pair with a component
other than zero. -/
theorem mapsTo_euclideanSplit (p q : ℕ) :
    Set.MapsTo (euclideanSplit p q) ({0}ᶜ : Set (Fin (p + q) → ℝ))
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin p → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set (Fin q → ℝ))) := by
  intro x hx
  by_contra h
  rw [Set.mem_union, not_or] at h
  exact hx (funext fun i => Fin.addCases (fun j => congrFun (not_not.1 h.1) j)
    (fun j => congrFun (not_not.1 h.2) j) i)

variable {R : Type} [CommRing R]

/-- The value of a product of cochains on the cube, when the first vanishes off the origin, is the
product of the values. -/
theorem linearCombination_cochainCup_cubeChain {φ : singularCochain (Fin p → ℝ) R p}
    (hφ : φ ∈ relativeCochains R (Fin p → ℝ) R ({0}ᶜ : Set (Fin p → ℝ)) p)
    (ψ : singularCochain (Fin q → ℝ) R q) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) p q
        (singularCochainMap R R p (⟨Prod.fst, continuous_fst⟩ :
          C((Fin p → ℝ) × (Fin q → ℝ), Fin p → ℝ)) φ)
        (singularCochainMap R R q (⟨Prod.snd, continuous_snd⟩ :
          C((Fin p → ℝ) × (Fin q → ℝ), Fin q → ℝ)) ψ)) (cubeChain (euclideanSplit p q)) =
      Finsupp.linearCombination ℤ φ (cubeChain (ContinuousMap.id (Fin p → ℝ))) *
        Finsupp.linearCombination ℤ ψ (cubeChain (ContinuousMap.id (Fin q → ℝ))) := by
  let g := SingularSimplex.affineSimplex (n := p + q) (euclideanSplit p q)
  let L₁ : (Fin (p + q) → ℝ) →L[ℝ] (Fin p → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd q i)
  let L₂ : (Fin (p + q) → ℝ) →L[ℝ] (Fin q → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd p j)
  have hval : ∀ π : Perm (Fin (p + q)), cochainCup (LinearMap.mul R R) p q
        (singularCochainMap R R p (⟨Prod.fst, continuous_fst⟩ :
          C((Fin p → ℝ) × (Fin q → ℝ), Fin p → ℝ)) φ)
        (singularCochainMap R R q (⟨Prod.snd, continuous_snd⟩ :
          C((Fin p → ℝ) × (Fin q → ℝ), Fin q → ℝ)) ψ) (g (cubeCorner π)) =
      φ (SingularSimplex.affineSimplex (ContinuousMap.id (Fin p → ℝ))
          fun k => L₁ (cubeCorner π (Fin.castLE (by omega) k))) *
        ψ (SingularSimplex.affineSimplex (ContinuousMap.id (Fin q → ℝ))
          fun k => L₂ (cubeCorner π (Fin.natAdd p k))) := by
    intro π
    have h1 : cubeCorner π ∘ (frontFace p (p + q)).toOrderHom =
        fun k : Fin (p + 1) => cubeCorner π (Fin.castLE (by omega) k) :=
      funext fun k => congrArg (cubeCorner π) (Fin.ext (min_eq_left
        ((Nat.lt_succ_iff.1 k.2).trans (Nat.le_add_right p q))))
    have h2 : cubeCorner π ∘ (backFace q (p + q)).toOrderHom =
        fun k : Fin (q + 1) => cubeCorner π (Fin.natAdd p k) :=
      funext fun k => congrArg (cubeCorner π) (Fin.ext (by
        have hk : (k : ℕ) ≤ q := Nat.lt_succ_iff.1 k.2
        change p + q - (q - (k : ℕ)) = p + k
        omega))
    rw [cochainCup_apply, map_op_affineSimplex, map_op_affineSimplex, h1, h2,
      singularCochainMap_apply, singularCochainMap_apply, map_affineSimplex_eq_comp,
      map_affineSimplex_eq_comp, affineSimplex_eq_of_linear L₁ _ fun _ => rfl,
      affineSimplex_eq_of_linear L₂ _ fun _ => rfl]
    rfl
  rw [linearCombination_cubeChain, linearCombination_cubeChain, linearCombination_cubeChain,
    sum_perm_eq_sum_blockPerm, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  · refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : (fun k : Fin (p + 1) => L₁ (cubeCorner (blockPerm s.1 s.2)
        (Fin.castLE (by omega) k))) = cubeCorner s.1 := by
      funext k i
      change (if ((blockPerm s.1 s.2).symm (Fin.castAdd q i) : ℕ) < k then (1 : ℝ) else -1) =
        if (s.1.symm i : ℕ) < k then 1 else -1
      rw [blockPerm_symm_castAdd, Fin.val_castAdd]
    have h2 : (fun k : Fin (q + 1) => L₂ (cubeCorner (blockPerm s.1 s.2) (Fin.natAdd p k))) =
        cubeCorner s.2 := by
      funext k j
      change (if ((blockPerm s.1 s.2).symm (Fin.natAdd p j) : ℕ) < p + k then (1 : ℝ) else -1) =
        if (s.2.symm j : ℕ) < k then 1 else -1
      simp only [blockPerm_symm_natAdd, Fin.val_natAdd, add_lt_add_iff_left]
    rw [hval, h1, h2, blockPerm, Perm.sign_permCongr, Perm.sign_sumCongr, Units.val_mul,
      smul_mul_smul_comm]
  · intro π i hi
    have h := linearCombination_eq_zero_of_mem_relativeCochains hφ
      (affineChain_mem_singularChainsIn_of_coord (ContinuousMap.id (Fin p → ℝ))
        (fun k : Fin (p + 1) => L₁ (cubeCorner π (Fin.castLE (by omega) k))) i (-1)
        (fun k => if_neg (not_lt.2 ((Nat.lt_succ_iff.1 k.2).trans hi)))
        fun x hx h0 => by norm_num [show x = 0 from h0] at hx)
    rw [affineChain, Finsupp.linearCombination_single, one_smul] at h
    rw [hval, h, zero_mul, smul_zero]

/-- **The value of a cross product on the cube** is the product of the values. -/
theorem evalChain_map_crossProduct_cubeChain
    (a : relativeCohomology R (Fin p → ℝ) R ({0}ᶜ : Set (Fin p → ℝ)) p)
    (b : relativeCohomology R (Fin (q + 1) → ℝ) R ({0}ᶜ : Set (Fin (q + 1) → ℝ)) (q + 1)) :
    evalChain R R (cubeChain (ContinuousMap.id (Fin (p + (q + 1)) → ℝ)))
        (singularChainBoundary_cubeChain_id_mem (p + (q + 1)))
        (map R R (p + (q + 1)) (euclideanSplit p (q + 1)) (mapsTo_euclideanSplit p (q + 1))
          (crossProduct R (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
            (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton) a b)) =
      evalChain R R (cubeChain (ContinuousMap.id (Fin p → ℝ)))
          (singularChainBoundary_cubeChain_id_mem p) a *
        evalChain R R (cubeChain (ContinuousMap.id (Fin (q + 1) → ℝ)))
          (singularChainBoundary_cubeChain_id_mem (q + 1)) b := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [crossProduct_apply, map_mk, map_mk, evalChain_mk, evalChain_mk]
  refine (evalChain_map_triadCupProduct_mk (LinearMap.mul R R) _ _ (euclideanSplit p (q + 1)) _ _ _
    _ _ (cubeChain (euclideanSplit p (q + 1))) ?_ fun ξ => ?_).trans
      (linearCombination_cochainCup_cubeChain φ.2.1 ψ.1)
  · refine singularChainBoundary_cubeChain_mem _ _ fun j => ?_
    refine Fin.addCases (m := p) (n := q + 1) (fun i => ?_) (fun i => ?_) j
    · exact ⟨Prod.fst ⁻¹' {0}ᶜ, fun x hx h0 => hx (congrFun h0 i), le_sup_left⟩
    · exact ⟨Prod.snd ⁻¹' {0}ᶜ, fun x hx h0 => hx (congrFun h0 i), le_sup_right⟩
  · rw [linearCombination_cubeChain, linearCombination_cubeChain]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [singularCochainMap_apply, map_affineSimplex_eq_comp]
    rfl

/-! ### The complex orientation -/

/-- The map `ℝ^(2n) → ℂ^n` that takes the real coordinates in turn as real and imaginary parts. -/
def complexOfReal (n : ℕ) : C(Fin (2 * n) → ℝ, Fin n → ℂ) :=
  ⟨fun x j => Complex.equivRealProdCLM.symm (x ⟨2 * j, by omega⟩, x ⟨2 * j + 1, by omega⟩),
    by fun_prop⟩

/-- A real vector other than zero goes to a complex vector other than zero. -/
theorem mapsTo_complexOfReal (n : ℕ) : Set.MapsTo (complexOfReal n)
    ({0}ᶜ : Set (Fin (2 * n) → ℝ)) ({0}ᶜ : Set (Fin n → ℂ)) := by
  refine fun x hx h => hx (funext fun i => ?_)
  have h1 := congrFun (show complexOfReal n x = 0 from h) ⟨i / 2, by omega⟩
  obtain hi | hi := Nat.mod_two_eq_zero_or_one i
  · exact (congrArg x (Fin.ext (by dsimp only; omega))).trans (congrArg Complex.re h1)
  · exact (congrArg x (Fin.ext (by dsimp only; omega))).trans (congrArg Complex.im h1)

/-- **The complex orientation has the value one on the cube.** -/
theorem evalChain_complexGenerator_cubeChain (n : ℕ) :
    evalChain ℤ ℤ (cubeChain (ContinuousMap.id (Fin (2 * n) → ℝ)))
      (singularChainBoundary_cubeChain_id_mem (2 * n))
      (map ℤ ℤ (2 * n) (complexOfReal n) (mapsTo_complexOfReal n) (complexGenerator n)) = 1 := by
  induction n with
  | zero =>
    exact (congrArg _ (map_unitClass ℤ (complexOfReal 0) (mapsTo_complexOfReal 0)
      compl_zero_eq_empty_of_fin_zero complexCompl_zero_eq_empty)).trans
        (evalChain_euclideanGenerator_cubeChain ℤ 0)
  | succ n ih =>
    let f : C(Fin 2 → ℝ, ℂ) :=
      ⟨fun x => Complex.equivRealProdCLM.symm (x 0, x 1), by fun_prop⟩
    have hf : Set.MapsTo f ({0}ᶜ : Set (Fin 2 → ℝ)) ({0}ᶜ : Set ℂ) := by
      refine fun x hx h => hx (funext fun i => ?_)
      have h1 : f x = 0 := h
      fin_cases i
      · exact congrArg Complex.re h1
      · exact congrArg Complex.im h1
    have h1 : evalChain ℤ ℤ (cubeChain (ContinuousMap.id (Fin 2 → ℝ)))
        (singularChainBoundary_cubeChain_id_mem 2) (map ℤ ℤ 2 f hf complexLineGenerator) = 1 := by
      rw [OpenCochains.complexLineGenerator_eq_map_neg_euclideanGenerator,
        map_map_of_comp_eq_id ℤ ℤ 2 _ f _ hf (by ext x i; fin_cases i <;> rfl), map_neg,
        evalChain_euclideanGenerator_cubeChain]
      norm_num
    have h2 := evalChain_map_crossProduct_cubeChain (q := 1)
      (map ℤ ℤ (2 * n) (complexOfReal n) (mapsTo_complexOfReal n) (complexGenerator n))
      (map ℤ ℤ 2 f hf complexLineGenerator)
    rw [ih, h1, mul_one, ← map_crossProduct ℤ
      (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
      (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)] at h2
    have hm : Set.MapsTo ((complexSplitLast n).comp (complexOfReal (n + 1)))
        ({0}ᶜ : Set (Fin (2 * (n + 1)) → ℝ))
        (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) :=
      (mapsTo_complexSplitLast n).comp (mapsTo_complexOfReal (n + 1))
    refine Eq.trans (congrArg _ ?_) h2
    exact (map_map ℤ ℤ (2 * (n + 1)) (complexSplitLast n) (complexOfReal (n + 1)) _ _ _ hm).trans
      (map_map ℤ ℤ (2 * n + 2) (ContinuousMap.prodMap (complexOfReal n) f)
        (euclideanSplit (2 * n) 2) _ _ _ hm).symm

end ComparisonTheorems.FramingNumber
