import Canon.AlgebraicGeometry.HodgeStructure.Polarization

noncomputable section

universe u

open TensorProduct

namespace HodgeStructure.PolarizationSanity

section General

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- `h_ℂ(z₁, z₂)` acts on `V^{p,q}` by `z₁^{-p} z₂^{-q}`. -/
theorem hodgeActionC_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ × ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z.1 : ℂ) ^ (-p) * (z.2 : ℂ) ^ (-q)) • x := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal
  have he : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q) ⟨x, hx⟩ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (A := h.component) (p, q) ⟨x, hx⟩).symm
  have hd : DFinsupp.mapRange.linearEquiv (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit
      (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) (e.symm x) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q)
        ((z.1 ^ (-p) * z.2 ^ (-q) : ℂˣ) • ⟨x, hx⟩) := by
    rw [he]
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  change e (DFinsupp.mapRange.linearEquiv _ (e.symm x)) = _
  rw [hd]
  refine (DirectSum.coeLinearMap_of (A := h.component) (p, q) _).trans ?_
  simp [Units.smul_def]

/-- `h(z)` acts on `V^{p,q}` by `z^{-p} z̄^{-q}`. -/
theorem hodgeAction_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z : ℂ) ^ (-p) * (starRingEnd ℂ z) ^ (-q)) • x := by
  rw [show h.hodgeAction z = h.hodgeActionC (z, Units.map (starRingEnd ℂ : ℂ →* ℂ) z) from rfl,
    hodgeActionC_apply_of_mem h _ hx]
  rfl

/-- The Weil operator `C = h(i)` acts on `V^{p,q}` by `i^{q-p}`. -/
theorem weilOperator_apply_of_mem (h : HodgeStructure R V) {p q : ℤ} {x : ℂ ⊗[R] V}
    (hx : x ∈ h.component (p, q)) : h.weilOperator x = (Complex.I ^ (q - p)) • x := by
  rw [HodgeStructure.weilOperator, hodgeAction_apply_of_mem h _ hx]
  congr 1
  rw [Units.val_mk0, Complex.conj_I, ← Complex.inv_I, inv_zpow', neg_neg,
    ← zpow_add₀ Complex.I_ne_zero, neg_add_eq_sub]

/-- On the weight-`n` part `⊕_{p+q=n} V^{p,q}`, `C² = (-1)^n`. -/
theorem weilOperator_weilOperator_of_mem (h : HodgeStructure R V) (n : ℤ) {x : ℂ ⊗[R] V}
    (hx : x ∈ ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), h.component pq) :
    h.weilOperator (h.weilOperator x) = ((-1 : ℂ) ^ n) • x := by
  refine Submodule.iSup_induction _ (motive := fun x =>
      h.weilOperator (h.weilOperator x) = ((-1 : ℂ) ^ n) • x) hx (fun pq x hx => ?_) (by simp)
    fun x y hx hy => by rw [map_add, map_add, hx, hy, smul_add]
  refine Submodule.iSup_induction _ (motive := fun x =>
      h.weilOperator (h.weilOperator x) = ((-1 : ℂ) ^ n) • x) hx (fun hpq y hy => ?_) (by simp)
    fun x y hx hy => by rw [map_add, map_add, hx, hy, smul_add]
  clear hx
  obtain ⟨p, q⟩ := pq
  simp only at hpq
  subst hpq
  rw [weilOperator_apply_of_mem h hy, map_smul, weilOperator_apply_of_mem h hy, smul_smul,
    ← zpow_add₀ Complex.I_ne_zero]
  congr 1
  rw [show q - p + (q - p) = 2 * (q - p) by ring, zpow_mul,
    show Complex.I ^ (2 : ℤ) = -1 by norm_num, show p + q = (q - p) + 2 * p by ring,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
  norm_num

/-- Test (Milne Example 2.10): for type `{(-1,0),(0,-1)}`, `C` is the complex structure `J`:
multiplication by `i` on `V^{-1,0}` and by `-i` on `V^{0,-1}`. -/
theorem weilOperator_eq_complexStructure (h : HodgeStructure R V) {x y : ℂ ⊗[R] V}
    (hx : x ∈ h.component (-1, 0)) (hy : y ∈ h.component (0, -1)) :
    h.weilOperator x = Complex.I • x ∧ h.weilOperator y = -Complex.I • y := by
  rw [weilOperator_apply_of_mem h hx, weilOperator_apply_of_mem h hy]
  norm_num

/-- Degenerate case: on a Hodge structure pure of type `(k,k)` (e.g. `R(m)`), `C = i^0 = 1`. -/
theorem weilOperator_pureOfType (k : ℤ) :
    (HodgeStructure.pureOfType R V k).weilOperator = 1 := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ (HodgeStructure.pureOfType R V k).component (k, k) := by
    simp [HodgeStructure.pureOfType]
  rw [weilOperator_apply_of_mem _ hx, sub_self, zpow_zero, one_smul]
  rfl

/-- Test for the Hodge filtration (Milne Example 2.7): for type `⊆ {(-1,0),(0,-1)}`,
`F^{-1} = V(ℂ) ⊃ F^0 = V^{0,-1} ⊃ F^1 = 0`. -/
theorem filtration_of_type_subset (h : HodgeStructure R V) (ht : h.type ⊆ {(-1, 0), (0, -1)}) :
    h.filtration (-1) = ⊤ ∧ h.filtration 0 = h.component (0, -1) ∧ h.filtration 1 = ⊥ := by
  have hbot : ∀ pq, pq ≠ (-1, 0) → pq ≠ (0, -1) → h.component pq = ⊥ := fun pq h1 h2 => by
    by_contra hne
    rcases ht (show pq ∈ h.type from hne) with h3 | h3
    · exact h1 h3
    · exact h2 h3
  refine ⟨eq_top_iff.2 ?_, le_antisymm (iSup₂_le fun pq hpq => ?_)
    (le_iSup₂_of_le (0, -1) (by simp) le_rfl), eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_)⟩
  · rw [← h.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun pq => ?_
    by_cases h1 : pq = (-1, 0)
    · exact le_iSup₂_of_le pq (by simp [h1]) le_rfl
    by_cases h2 : pq = (0, -1)
    · exact le_iSup₂_of_le pq (by simp [h2]) le_rfl
    · exact (hbot pq h1 h2).le.trans bot_le
  · by_cases h2 : pq = (0, -1)
    · subst h2; exact le_rfl
    by_cases h1 : pq = (-1, 0)
    · simp [h1] at hpq
    · exact (hbot pq h1 h2).le.trans bot_le
  · by_cases h1 : pq = (-1, 0)
    · simp [h1] at hpq
    by_cases h2 : pq = (0, -1)
    · simp [h2] at hpq
    · exact (hbot pq h1 h2).le

/-- `u ⊗ v` with `u ∈ V^a` and `v ∈ W^b` lies in `(V ⊗ W)^{a+b}`. -/
theorem tmul_mem_tprod_component (h : HodgeStructure R V) (h' : HodgeStructure R W)
    {a b : ℤ × ℤ} {u : ℂ ⊗[R] V} {v : ℂ ⊗[R] W} (hu : u ∈ h.component a)
    (hv : v ∈ h'.component b) :
    (AlgebraTensorModule.distribBaseChange R ℂ V W).symm (u ⊗ₜ v) ∈
      (h.tprod h').component (a + b) :=
  Submodule.mem_iSup_of_mem (a, b) (Submodule.mem_iSup_of_mem rfl (Submodule.mem_map_of_mem
    (f := (AlgebraTensorModule.distribBaseChange R ℂ V W).symm.toLinearMap)
    (Submodule.apply_mem_map₂ (TensorProduct.mk ℂ _ _) hu hv)))

/-- `R(m) ⊗ R(n) ≅ R(m+n)`: pure of type `(k,k)` tensor pure of type `(l,l)` is pure of type
`(k+l, k+l)`. -/
theorem tprod_pureOfType_component (k l : ℤ) (pq : ℤ × ℤ) :
    ((pureOfType R V k).tprod (pureOfType R W l)).component pq =
      (pureOfType R (V ⊗[R] W) (k + l)).component pq := by
  by_cases hpq : pq = (k + l, k + l)
  · subst hpq
    have hR : (pureOfType R (V ⊗[R] W) (k + l)).component (k + l, k + l) = ⊤ := by
      simp [pureOfType]
    rw [hR, Submodule.eq_top_iff']
    intro x
    obtain ⟨y, rfl⟩ := (AlgebraTensorModule.distribBaseChange R ℂ V W).symm.surjective x
    refine Submodule.mem_iSup_of_mem ((k, k), (l, l)) (Submodule.mem_iSup_of_mem rfl
      (Submodule.mem_map_of_mem
        (f := (AlgebraTensorModule.distribBaseChange R ℂ V W).symm.toLinearMap) ?_))
    induction y using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul u v =>
      exact Submodule.apply_mem_map₂ (TensorProduct.mk ℂ (ℂ ⊗[R] V) (ℂ ⊗[R] W))
        (by simp [pureOfType]) (by simp [pureOfType])
    | add y z hy hz => exact add_mem hy hz
  · have hR : (pureOfType R (V ⊗[R] W) (k + l)).component pq = ⊥ := by
      simp [pureOfType, hpq]
    rw [hR, eq_bot_iff]
    refine iSup₂_le fun ab hab => ?_
    by_cases h1 : ab.1 = (k, k)
    · have h2 : ab.2 ≠ (l, l) := fun h2 => hpq (by rw [← hab, h1, h2, Prod.mk_add_mk])
      simp [pureOfType, h2]
    · simp [pureOfType, h1]

end General

section Integral

/-- The lattice of an integral Hodge structure has no `2`-torsion (so `ℤ/2` carries none). -/
theorem integralHodgeStructure_eq_zero_of_two_smul (X : IntegralHodgeStructure.{u}) (v : X)
    (hv : (2 : ℤ) • v = 0) : v = 0 :=
  (smul_eq_zero.1 hv).resolve_left two_ne_zero

/-- If every weight part `Vₙ` is `0`, an integral Hodge structure is `0`: the weights span
`ℚ ⊗ V`. -/
theorem integralHodgeStructure_subsingleton (X : IntegralHodgeStructure.{u})
    (hX : ∀ n, X.hodge.weightComponent n = ⊥) : Subsingleton X := by
  have h0 : ∀ v : X, v = 0 := fun v => by
    obtain ⟨m, hm, hv⟩ := X.exists_smul_mem_iSup_weightComponent v
    simp only [hX, iSup_bot, Submodule.mem_bot] at hv
    exact (smul_eq_zero.1 hv).resolve_left hm
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- The first coordinate `z ⊗ (a, b) ↦ a z` of `ℂ ⊗[ℤ] ℤ² = ℂ²`. -/
def fstC : ℂ ⊗[ℤ] (ℤ × ℤ) →ₗ[ℂ] ℂ :=
  (AlgebraTensorModule.rid ℤ ℂ ℂ).toLinearMap ∘ₗ (LinearMap.fst ℤ ℤ ℤ).baseChange ℂ

/-- The second coordinate `z ⊗ (a, b) ↦ b z` of `ℂ ⊗[ℤ] ℤ² = ℂ²`. -/
def sndC : ℂ ⊗[ℤ] (ℤ × ℤ) →ₗ[ℂ] ℂ :=
  (AlgebraTensorModule.rid ℤ ℂ ℂ).toLinearMap ∘ₗ (LinearMap.snd ℤ ℤ ℤ).baseChange ℂ

/-- `fstC (z ⊗ (a, b)) = a z`. -/
theorem fstC_tmul (z : ℂ) (a b : ℤ) : fstC (z ⊗ₜ (a, b)) = a • z := by simp [fstC]

/-- `sndC (z ⊗ (a, b)) = b z`. -/
theorem sndC_tmul (z : ℂ) (a b : ℤ) : sndC (z ⊗ₜ (a, b)) = b • z := by simp [sndC]

/-- `x = fstC x ⊗ (1, 0) + sndC x ⊗ (0, 1)`. -/
theorem eq_fstC_tmul_add (x : ℂ ⊗[ℤ] (ℤ × ℤ)) :
    x = fstC x ⊗ₜ ((1, 0) : ℤ × ℤ) + sndC x ⊗ₜ ((0, 1) : ℤ × ℤ) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    obtain ⟨a, b⟩ := v
    rw [fstC_tmul, sndC_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_add]
    congr 1
    ext <;> simp
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, add_add_add_comm, ← hx,
      ← hy]

/-- `fstC` commutes with complex conjugation. -/
theorem fstC_complexConj (x : ℂ ⊗[ℤ] (ℤ × ℤ)) :
    fstC (TensorProduct.complexConj ℤ (ℤ × ℤ) x) = starRingEnd ℂ (fstC x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    obtain ⟨a, b⟩ := v
    simp [TensorProduct.complexConj, fstC_tmul, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `sndC` commutes with complex conjugation. -/
theorem sndC_complexConj (x : ℂ ⊗[ℤ] (ℤ × ℤ)) :
    sndC (TensorProduct.complexConj ℤ (ℤ × ℤ) x) = starRingEnd ℂ (sndC x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    obtain ⟨a, b⟩ := v
    simp [TensorProduct.complexConj, sndC_tmul, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The Hodge structure on `ℤ²` with `V^{0,0}` the line `(1, 1)` and `V^{1,1}` the line
`(1, -1)` (kernels of `fstC - sndC` and `fstC + sndC`): weights `0` and `2`. -/
def latticeHodge : HodgeStructure ℤ (ℤ × ℤ) where
  component pq := if pq = (0, 0) then LinearMap.ker (fstC - sndC)
    else if pq = (1, 1) then LinearMap.ker (fstC + sndC) else ⊥
  isInternal := by
    have hdisj : Disjoint (LinearMap.ker (fstC - sndC)) (LinearMap.ker (fstC + sndC)) :=
      Submodule.disjoint_def.2 fun x h1 h2 => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1
        rw [LinearMap.mem_ker, LinearMap.add_apply, h1, ← two_mul, mul_eq_zero] at h2
        have h3 : sndC x = 0 := h2.resolve_left two_ne_zero
        rw [eq_fstC_tmul_add x, h1, h3, zero_tmul, zero_tmul, add_zero]
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, Submodule.eq_top_iff'.2 fun x => ?_⟩
    · by_cases h1 : i = (0, 0)
      · subst h1
        refine hdisj.mono (by simp) (iSup₂_le fun j hj => ?_)
        dsimp only
        split_ifs <;> first | exact le_rfl | exact bot_le | exact absurd ‹_› hj
      · by_cases h2 : i = (1, 1)
        · subst h2
          refine hdisj.symm.mono (by simp) (iSup₂_le fun j hj => ?_)
          dsimp only
          split_ifs <;> first | exact le_rfl | exact bot_le
        · simp [h1, h2]
    · set c := (fstC x + sndC x) / 2
      have hy : c ⊗ₜ ((1, 1) : ℤ × ℤ) ∈ LinearMap.ker (fstC - sndC) := by
        simp [fstC_tmul, sndC_tmul]
      have hw : x - c ⊗ₜ ((1, 1) : ℤ × ℤ) ∈ LinearMap.ker (fstC + sndC) := by
        rw [LinearMap.mem_ker, map_sub, LinearMap.add_apply, LinearMap.add_apply, fstC_tmul,
          sndC_tmul]
        simp only [one_smul, c]
        ring
      have hx : x = c ⊗ₜ ((1, 1) : ℤ × ℤ) + (x - c ⊗ₜ ((1, 1) : ℤ × ℤ)) := by abel
      rw [hx]
      exact add_mem (Submodule.mem_iSup_of_mem (0, 0) (by simpa using hy))
        (Submodule.mem_iSup_of_mem (1, 1) (by simpa using hw))
  conj_mem p q x hx := by
    by_cases h1 : (p, q) = (0, 0)
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [if_pos rfl, LinearMap.mem_ker, LinearMap.sub_apply] at hx
      rw [if_pos rfl, LinearMap.mem_ker, LinearMap.sub_apply, fstC_complexConj, sndC_complexConj,
        ← map_sub, hx, map_zero]
    · by_cases h2 : (p, q) = (1, 1)
      · simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rw [if_neg (by simp), if_pos rfl, LinearMap.mem_ker, LinearMap.add_apply] at hx
        rw [if_neg (by simp), if_pos rfl, LinearMap.mem_ker, LinearMap.add_apply,
          fstC_complexConj, sndC_complexConj, ← map_add, hx, map_zero]
      · have hx0 : x = 0 := by rwa [if_neg h1, if_neg h2, Submodule.mem_bot] at hx
        simp [hx0]

/-- `(1, 1)` has weight `0`. -/
theorem one_one_mem_weightComponent : ((1, 1) : ℤ × ℤ) ∈ latticeHodge.weightComponent 0 := by
  simp only [HodgeStructure.weightComponent, Submodule.mem_comap, Submodule.restrictScalars_mem,
    TensorProduct.mk_apply]
  exact Submodule.mem_iSup_of_mem (0, 0) (Submodule.mem_iSup_of_mem rfl
    (by simp [latticeHodge, fstC_tmul, sndC_tmul]))

/-- `(1, -1)` has weight `2`. -/
theorem one_neg_one_mem_weightComponent :
    ((1, -1) : ℤ × ℤ) ∈ latticeHodge.weightComponent 2 := by
  simp only [HodgeStructure.weightComponent, Submodule.mem_comap, Submodule.restrictScalars_mem,
    TensorProduct.mk_apply]
  exact Submodule.mem_iSup_of_mem (1, 1) (Submodule.mem_iSup_of_mem rfl
    (by simp [latticeHodge, fstC_tmul, sndC_tmul]))

/-- Test for ⸢defined over `ℚ`⸣, not over `ℤ`: an integral Hodge structure (on `ℤ²`, weights `0`
and `2` on the lines `(1, 1)` and `(1, -1)`) in which `(1, 0)` is not in `Σₙ Vₙ`. -/
theorem exists_integralHodgeStructure_not_mem_iSup_weightComponent :
    ∃ (X : IntegralHodgeStructure.{0}) (v : X), v ∉ ⨆ n, X.hodge.weightComponent n := by
  refine ⟨IntegralHodgeStructure.mk (ℤ × ℤ) latticeHodge fun v => ⟨2, two_ne_zero, ?_⟩,
    ((1, 0) : ℤ × ℤ), ?_⟩
  · have hv : (2 : ℤ) • v = (v.1 + v.2) • ((1, 1) : ℤ × ℤ) + (v.1 - v.2) • ((1, -1) : ℤ × ℤ) := by
      ext <;> simp <;> ring
    rw [hv]
    exact add_mem (Submodule.mem_iSup_of_mem 0 (Submodule.smul_mem _ _
      one_one_mem_weightComponent))
      (Submodule.mem_iSup_of_mem 2 (Submodule.smul_mem _ _ one_neg_one_mem_weightComponent))
  · have hn : ∀ n : ℤ, (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), latticeHodge.component pq) ≤
        LinearMap.ker (fstC - sndC) ∨
        (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), latticeHodge.component pq) ≤
          LinearMap.ker (fstC + sndC) := by
      intro n
      by_cases hn0 : n = 0
      · refine Or.inl (iSup₂_le fun pq hpq => ?_)
        simp only [latticeHodge]
        split_ifs with h1 h2
        · exact le_rfl
        · subst h2 hn0; simp at hpq
        · exact bot_le
      · refine Or.inr (iSup₂_le fun pq hpq => ?_)
        simp only [latticeHodge]
        split_ifs with h1 h2
        · subst h1; exact absurd (by simpa using hpq.symm) hn0
        · exact le_rfl
        · exact bot_le
    have key : ∀ v : ℤ × ℤ, v ∈ ⨆ n, latticeHodge.weightComponent n → Even (v.1 + v.2) := by
      intro v hv
      refine Submodule.iSup_induction _ (motive := fun v : ℤ × ℤ => Even (v.1 + v.2)) hv
        (fun n w hw => ?_) (by simp) fun a b ha hb => by
          have := ha.add hb
          change Even (a.1 + b.1 + (a.2 + b.2))
          rwa [add_add_add_comm]
      have hw' : (1 : ℂ) ⊗ₜ w ∈ ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), latticeHodge.component pq :=
        hw
      obtain ⟨a, b⟩ := w
      rcases hn n with h | h
      · have h3 := h hw'
        rw [LinearMap.mem_ker, LinearMap.sub_apply, fstC_tmul, sndC_tmul, sub_eq_zero] at h3
        have hab : a = b := by exact_mod_cast (by simpa using h3 : (a : ℂ) = b)
        exact ⟨a, by simp [hab]⟩
      · have h3 := h hw'
        rw [LinearMap.mem_ker, LinearMap.add_apply, fstC_tmul, sndC_tmul] at h3
        have hab : a + b = 0 := by exact_mod_cast (by simpa using h3 : (a : ℂ) + b = 0)
        exact ⟨0, by simp [hab]⟩
    exact fun hmem => absurd (key _ hmem) (by decide)

/-- `(2πi)^m ≠ 0`. -/
theorem tateGenerator_ne_zero (m : ℤ) : (2 * Real.pi * Complex.I : ℂ) ^ m ≠ 0 :=
  zpow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero)

/-- `ℤ ≃ (2πi)^m ℤ`, so the lattice of `ℤ(m)` is free of rank one. -/
def tateSpaceEquiv (m : ℤ) : ℤ ≃ₗ[ℤ] HodgeStructure.tateSpace ℤ m :=
  LinearEquiv.toSpanNonzeroSingleton ℤ ℂ _ (tateGenerator_ne_zero m)

instance (m : ℤ) : Module.Free ℤ (HodgeStructure.tateSpace ℤ m) :=
  Module.Free.of_equiv (tateSpaceEquiv m)

instance (m : ℤ) : Module.Finite ℤ (HodgeStructure.tateSpace ℤ m) :=
  Module.Finite.equiv (tateSpaceEquiv m)

/-- The integral Tate structure `ℤ(m)` on `(2πi)^m ℤ ⊆ ℂ`, pure of type `(-m, -m)`. -/
def integralTate (m : ℤ) : IntegralHodgeStructure.{0} where
  carrier := HodgeStructure.tateSpace ℤ m
  hodge := HodgeStructure.tate ℤ m
  exists_smul_mem_iSup_weightComponent v := by
    refine ⟨1, one_ne_zero, Submodule.mem_iSup_of_mem (-2 * m) ?_⟩
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap, Submodule.restrictScalars_mem]
    refine Submodule.mem_iSup_of_mem (-m, -m)
      (Submodule.mem_iSup_of_mem (show -m + -m = -2 * m by ring) ?_)
    simp [HodgeStructure.tate, HodgeStructure.pureOfType]

/-- The integral Tate Hodge structure `ℤ(1) = 2πi ℤ ⊆ ℂ`, of type `(-1, -1)` and weight `-2`: a
free `ℤ`-module of rank one (Milne, *Introduction to Shimura Varieties*, Example 2.6, p. 25;
Clay Math. Proc. 4, Example 2.6, p. 282). -/
def integralTate1 : IntegralHodgeStructure.{0} := integralTate 1

end Integral

end HodgeStructure.PolarizationSanity
