/-
Extremal vectors of the integrable highest weight modules.
-/
import Canon.Lemmas.Crystal.Global.LowerModule
import Canon.Lemmas.QuantumGroup.IntegrableBraid
import Canon.Lemmas.QuantumGroup.PBW.Theorem
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# Extremal vectors of `V(λ)`

Let `C` be a Cartan datum of finite type and `V(λ) = IntegrableModule.RootForm C n` the integrable
highest weight module over `ℚ(q)`, with Lusztig's braid operators `S_i = braidOp C n i`.  For a
reduced word `u = (i_1, …, i_N)` the vector `x = S_{i_N}⁻¹ ⋯ S_{i_1}⁻¹ v_λ` is the extremal
vector of weight `s_{i_N} ⋯ s_{i_1} λ`.  It equals `f̃_{i_N}^(a_N) ⋯ f̃_{i_1}^(a_1) v_λ` for
Kashiwara's operators `f̃_i`.  Indeed, at each step the vector `y` reached so far, with
`S_{i_1} ⋯ S_{i_(k-1)} y = v_λ`, is killed by `E_{i_k}`, because `S_{i_1} ⋯ S_{i_(k-1)} E_{i_k} y`
is the value on `v_λ` of the root vector `T_{i_1} ⋯ T_{i_(k-1)} (E_{i_k})` of the reduced word,
an element of `U⁺` of nonzero degree.  So `y` is the head of a string of `i_k`, of some length
`a_k`, and `S_{i_k}` maps the bottom `F_{i_k}^(a_k) y = f̃_{i_k}^(a_k) y` of the string to its
head.  Hence `x` lies in the crystal lattice `L(λ)` and its class modulo `q L(λ)` lies in
`B(λ) ∪ {0}`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.lift_foldr_braidSubst_apply_vector`: if `u ++ [j]` is a reduced
  word, the operator `T_{u_1} ⋯ T_{u_k} (E_j)` of `V(λ)` kills `v_λ`.
* `QuantumGroup.IntegrableModule.RootForm.opE_eq_zero_of_prod_map_braidOp_eq_vector`: then `E_j` kills
  every `x` with `S_{u_1} ⋯ S_{u_k} x = v_λ`.
* `QuantumGroup.IntegrableModule.RootForm.exists_prod_braidOp_eq_vector`: for a reduced word `u` there is
  `x` in `L(λ)`, with class in `B(λ) ∪ {0}`, such that `S_{i_1} ⋯ S_{i_N} x = v_λ`.
-/

namespace QuantumGroup

open Finsupp OrderedMonomial
open scoped Pointwise

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The image in `V(λ)` of a combination of nonempty words in the `E_j` kills the highest weight
vector. -/
theorem uqRep_eval_apply_vector_of_mem_wt {ν : Multiset I} (hν : ν ≠ 0)
    {x : List I →₀ RatFunc ℚ} (hx : x ∈ Words.wt (RatFunc ℚ) ν) :
    Carrier.uqRep C n (Words.eval (k := RatFunc ℚ)
      (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)) x) (vector C n) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [Words.eval_single, one_smul, map_list_prod, List.map_map]
    rcases List.eq_nil_or_concat w with rfl | ⟨w', a, rfl⟩
    · exact absurd hw.symm hν
    · rw [List.concat_eq_append, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Module.End.mul_apply, Function.comp_apply]
      have h : Carrier.uqRep C n (Uq.E (RatFunc ℚ)
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C) a) =
          opE C n a := rep_E C n (RootDatum.rootLattice C) (rootWeight_root C n) a
      rw [h, opE_vector, map_zero]
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, map_smul, LinearMap.smul_apply, hx, smul_zero]

variable [Fintype I] [DecidableEq I]

/-- **The root vector of a reduced word kills the highest weight vector.**  If `u ++ [j]` is a
reduced word, the operator of `V(λ)` given by `T_{u_1} ⋯ T_{u_k} (E_j)`, computed with the
substitutions `braidSubst`, kills `v_λ`: it is the image of an element of `U⁺` of degree a
root. -/
theorem lift_foldr_braidSubst_apply_vector (hC : C.IsFiniteType) {u : List I} {j : I}
    (hu : C.IsReducedWord (u ++ [j])) :
    FreeAlgebra.lift (RatFunc ℚ)
        (Sum.elim (opE C n) (Sum.elim (opF C n) (Sum.elim (opK C n) (opKInv C n))))
        (u.foldr (fun i x => braidSubst (RatFunc ℚ)
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) C i x)
          (FreeAlgebra.ι (RatFunc ℚ) (Sum.inl j))) (vector C n) = 0 := by
  have hq := mk0_X_pow_ne_one
  have hrad : ∀ x ∈ Words.radical (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) C,
      Words.eval (k := RatFunc ℚ) (Uq.E (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)) x = 0 :=
    fun _ hx => Uq.eval_E_eq_zero_of_mem_radical hC hq hx
  set T : I → Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) →ₐ[RatFunc ℚ] Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C) :=
    fun i => (Uq.braid (RatFunc ℚ) _ hC hq i : _ →ₐ[RatFunc ℚ] _) with hTdef
  have hlift := fun (i : I) (x : FreeAlgebra (RatFunc ℚ) (I ⊕ I ⊕ I ⊕ I)) =>
    Uq.lift_braidSubst (C := C) hq i (T i) (Uq.braid_E hC hq i) (Uq.braid_F hC hq i)
      (Uq.braid_K hC hq i) x
  rw [← uqRep_lift, lift_foldr_braidSubst _ C _ _ _ _ T hlift, FreeAlgebra.lift_ι_apply,
    Sum.elim_inl]
  have : Nontrivial (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) :=
    ⟨⟨Uq.K _ _ (RootDatum.rootLattice C) 0, 0,
      Uq.K_ne_zero _ _ (RootDatum.rootLattice C) 0⟩⟩
  have hgr : ∀ (i : I) (μ : I →₀ ℤ) (x : Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)),
      x ∈ Uq.gradedPart (RatFunc ℚ) _ (RootDatum.rootLattice C) μ →
        T i x ∈ Uq.gradedPart (RatFunc ℚ) _ (RootDatum.rootLattice C)
          (C.rootLatticeReflection i μ) :=
    fun i => (Uq.isBraidOp_braid hC hq i).map_gradedPart
  obtain ⟨-, -, -, hnice⟩ := linearIndependent_of_isReducedWord C
    (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) T
    (Uq.gradedPart (RatFunc ℚ) _ (RootDatum.rootLattice C))
    (Uq.E_mem_gradedPart (RatFunc ℚ) _ (RootDatum.rootLattice C))
    hgr (Uq.iSupIndep_gradedPart (RatFunc ℚ) _ (RootDatum.rootLattice C))
    (Uq.IsDerStableSubmodule (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) C)
    (Uq.isDerStableSubmodule_span_one hq hrad)
    (fun i _ h hi => h.step hq hrad _ i (Uq.braid (RatFunc ℚ) _ hC hq i) (fun _ => rfl)
      (Uq.isBraidOp_braid hC hq i) hi) hu
  have hr : u.length < (u ++ [j]).length := by simp
  have hy : u.foldr (fun i y => T i y) (Uq.E (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C) j) =
      iterVec (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)) T (u ++ [j]) ⟨u.length, hr⟩ := by
    unfold iterVec
    simp
  rw [hy]
  have hpos : iterVec (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) T (u ++ [j]) ⟨u.length, hr⟩ ∈
      Uq.posSub (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) := by
    rw [Uq.posSub_eq_posPart]
    refine hnice.le_posPart ?_
    rw [← monoInc_single]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hdeg := iterVec_mem_graded C
    (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) T
    (Uq.gradedPart (RatFunc ℚ) _ (RootDatum.rootLattice C))
    (Uq.E_mem_gradedPart (RatFunc ℚ) _ (RootDatum.rootLattice C)) hgr (u ++ [j])
    ⟨u.length, hr⟩
  by_cases h0 : iterVec (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) T (u ++ [j]) ⟨u.length, hr⟩ = 0
  · rw [h0, map_zero, LinearMap.zero_apply]
  obtain ⟨ν, x, hx, hxe, hν⟩ := Uq.exists_wt_lift hpos hdeg h0
  rw [← hxe]
  refine uqRep_eval_apply_vector_of_mem_wt C n ?_ hx
  rintro rfl
  rw [Multiset.map_zero, Multiset.sum_zero] at hν
  exact C.wordRoot_ne_zero _ _ hν.symm

/-- The braid operators of a word implement the composite substitution on the operators of
`V(λ)`. -/
theorem prod_map_braidOp_mul_lift (hC : C.IsFiniteType) (u : List I)
    (x : FreeAlgebra (RatFunc ℚ) (I ⊕ I ⊕ I ⊕ I)) :
    (u.map (braidOp C n)).prod * FreeAlgebra.lift (RatFunc ℚ)
        (Sum.elim (opE C n) (Sum.elim (opF C n) (Sum.elim (opK C n) (opKInv C n)))) x =
      FreeAlgebra.lift (RatFunc ℚ)
        (Sum.elim (opE C n) (Sum.elim (opF C n) (Sum.elim (opK C n) (opKInv C n))))
        (u.foldr (fun i y => braidSubst (RatFunc ℚ)
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) C i y) x) *
        (u.map (braidOp C n)).prod := by
  induction u with
  | nil => rw [List.map_nil, List.prod_nil, one_mul, mul_one, List.foldr_nil]
  | cons i u ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc,
      braidOp_mul_lift_braidSubst C n hC, mul_assoc, List.foldr_cons]

omit [DecidableEq I] in
/-- The product of the braid operators of a word is injective. -/
theorem prod_map_braidOp_injective (hC : C.IsFiniteType) (u : List I) :
    Function.Injective
      ((u.map (braidOp C n)).prod : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n)) := by
  induction u with
  | nil =>
    rw [List.map_nil, List.prod_nil]
    exact fun _ _ h => h
  | cons i u ih =>
    rw [List.map_cons, List.prod_cons]
    intro x y h
    rw [Module.End.mul_apply, Module.End.mul_apply] at h
    refine ih ?_
    have hinv : ∀ z, braidOpInv C n i (braidOp C n i z) = z := fun z => by
      rw [← Module.End.mul_apply, braidOpInv_mul_braidOp C n hC, Module.End.one_apply]
    have h2 := congrArg (braidOpInv C n i) h
    rwa [hinv, hinv] at h2

/-- If `u ++ [j]` is a reduced word and the braid operators of `u` map `x` to the highest weight
vector, then `E_j` kills `x`. -/
theorem opE_eq_zero_of_prod_map_braidOp_eq_vector (hC : C.IsFiniteType) {u : List I} {j : I}
    (hu : C.IsReducedWord (u ++ [j])) {x : IntegrableModule.RootForm C n}
    (hx : (u.map (braidOp C n)).prod x = vector C n) : opE C n j x = 0 := by
  refine prod_map_braidOp_injective C n hC u ?_
  have h := LinearMap.congr_fun
    (prod_map_braidOp_mul_lift C n hC u (FreeAlgebra.ι (RatFunc ℚ) (Sum.inl j))) x
  rw [Module.End.mul_apply, Module.End.mul_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl, hx,
    lift_foldr_braidSubst_apply_vector C n hC hu] at h
  rw [h, map_zero]

/-- For a reduced word `u` there is a vector obtained from the highest weight vector by
Kashiwara's operators `f̃_i`, of some weight, that the braid operators of `u` map to the highest
weight vector. -/
theorem exists_prod_kashiwaraF_of_isReducedWord (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) :
    ∃ (l : List I) (ν : I →₀ ℕ),
      (l.map (kashiwaraF C n)).prod (vector C n) ∈ weightSpace C n ν ∧
      (u.map (braidOp C n)).prod ((l.map (kashiwaraF C n)).prod (vector C n)) = vector C n := by
  induction u using List.reverseRecOn with
  | nil =>
    exact ⟨[], 0, by
      rw [List.map_nil, List.prod_nil, Module.End.one_apply]
      exact vector_mem_weightSpace C n, by
      rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, Module.End.one_apply,
        Module.End.one_apply]⟩
  | append_singleton u j ih =>
    obtain ⟨l, ν, hmem, hS⟩ := ih hu.of_append_left
    set x := (l.map (kashiwaraF C n)).prod (vector C n) with hxdef
    have hE : opE C n j x = 0 := opE_eq_zero_of_prod_map_braidOp_eq_vector C n hC hu hS
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hS
      exact vector_ne_zero C n hS.symm
    have hK : opK C n j x =
        ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) ^ ((n j : ℤ) - ν.sum fun k m => (m : ℤ) * C.cartan j k) • x := by
      rw [opK_of_mem_weightSpace C n j hmem]
      congr 1
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← zpow_natCast, ← zpow_mul]
      congr 1
      rw [mul_sub, Finsupp.mul_sum]
      congr 1
      refine Finsupp.sum_congr fun k _ => ?_
      rw [CartanDatum.pairing]
      ring
    obtain ⟨N, hN⟩ :=
      ((isSl2WeightModule C n hC j).eq_zero_or_exists_nat hK hE).resolve_left hx0
    rw [hN] at hK
    have hx' : ((List.replicate N j ++ l).map (kashiwaraF C n)).prod (vector C n) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
          (LusztigAlgebraB.theta C j) N • x := by
      rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
        Module.End.mul_apply, ← hxdef]
      have h := kashiwaraF_pow_dividedPower_smul C n j N 0 hmem hE
      rwa [dividedPower_zero, one_smul, add_zero] at h
    refine ⟨List.replicate N j ++ l, ν + Finsupp.single j N, ?_, ?_⟩
    · rw [hx']
      exact dividedPower_theta_smul_mem_weightSpace C n j N hmem
    · rw [hx', List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        Module.End.mul_apply, ← dividedPower_opF_apply,
        braidOp_dividedPower_opF C n hC j hK hE, hS]

/-- **Extremal vectors.**  For a reduced word `u = (i_1, …, i_N)` there is a vector `x` of
`L(λ)`, with class in `B(λ) ∪ {0}`, such that `T_{i_1} ⋯ T_{i_N} x = v_λ`. -/
theorem exists_prod_braidOp_eq_vector (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) :
    ∃ x : IntegrableModule.RootForm C n, x ∈ crystalLattice C n ∧
      ((Submodule.Quotient.mk x :
          IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
            crystalImage C n ∨
        (Submodule.Quotient.mk x :
          IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0) ∧
      (u.map (braidOp C n)).prod x = vector C n := by
  obtain ⟨l, ν, -, hS⟩ := exists_prod_kashiwaraF_of_isReducedWord C n hC hu
  refine ⟨_, Submodule.subset_span ⟨l, rfl⟩, ?_, hS⟩
  by_cases h0 : (Submodule.Quotient.mk ((l.map (kashiwaraF C n)).prod (vector C n)) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0
  · exact Or.inr h0
  · exact Or.inl ⟨h0, l, rfl⟩

end IntegrableModule.RootForm

end QuantumGroup
