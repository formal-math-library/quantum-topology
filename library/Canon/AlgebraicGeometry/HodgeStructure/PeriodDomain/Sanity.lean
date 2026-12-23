import Canon.AlgebraicGeometry.HodgeStructure.PeriodDomain
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi

noncomputable section

universe u v

open CategoryTheory TensorProduct Module Module.Grassmannian

attribute [local ext high] ConcreteCategory.hom_ext

namespace Module

variable (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- `G_d(V)` has no `k`-points when `d > dim V`. -/
theorem grassmannVariety_isEmpty_of_finrank_lt {d : ℕ} (hd : finrank k V < d) :
    IsEmpty ((grassmannVariety k V d).obj (CommAlgCat.of k k)) := by
  refine ⟨fun N => ?_⟩
  change Grassmannian k (k ⊗[k] Dual k V) d at N
  have hN := N.rankAtStalk_eq (Classical.arbitrary _)
  simp only [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id] at hN
  have hle : finrank k (k ⊗[k] Dual k V ⧸ N.toSubmodule) ≤ finrank k V := by
    calc _ ≤ finrank k (k ⊗[k] Dual k V) := Submodule.finrank_quotient_le _
      _ = finrank k (Dual k V) := (TensorProduct.lid k (Dual k V)).finrank_eq
      _ = finrank k V := Subspace.dual_finrank_eq
  omega

/-- The `k`-point `V` of `G_n(V)`, `n = dim V` (its annihilator `0 ⊆ V^∨`). -/
def grassmannVarietyTopPoint : (grassmannVariety k V (finrank k V)).obj (CommAlgCat.of k k) :=
  show Grassmannian k (k ⊗[k] Dual k V) (finrank k V) from
    { toSubmodule := ⊥
      finite_quotient := inferInstance
      projective_quotient := inferInstance
      rankAtStalk_eq := fun p => by
        have h := Submodule.finrank_quotient_add_finrank (⊥ : Submodule k (k ⊗[k] Dual k V))
        simp only [finrank_bot, add_zero] at h
        simp only [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, h,
          (TensorProduct.lid k (Dual k V)).finrank_eq, Subspace.dual_finrank_eq] }

/-- The `k`-point `0 ⊆ V` of `G_0(V)` (its annihilator `V^∨`). -/
def grassmannVarietyBotPoint : (grassmannVariety k V 0).obj (CommAlgCat.of k k) :=
  show Grassmannian k (k ⊗[k] Dual k V) 0 from
    { toSubmodule := ⊤
      finite_quotient := inferInstance
      projective_quotient := inferInstance
      rankAtStalk_eq := fun p => by simp [rankAtStalk_eq_zero_of_subsingleton] }

/-- `G_n(V)`, `n = dim V`, is nonempty: it has the `k`-point `V`. -/
theorem grassmannVariety_finrank_nonempty :
    Nonempty ((grassmannVariety k V (finrank k V)).obj (CommAlgCat.of k k)) :=
  ⟨grassmannVarietyTopPoint k V⟩

/-- `G_0(V)` is nonempty: it has the `k`-point `0`. -/
theorem grassmannVariety_zero_nonempty :
    Nonempty ((grassmannVariety k V 0).obj (CommAlgCat.of k k)) :=
  ⟨grassmannVarietyBotPoint k V⟩

/-- For `r = 1`, the flag variety `G_{(d)}(V)` is the Grassmannian `G_d(V)`. -/
def flagVarietyOneIso (d : ℕ) : flagVariety.{u, v, u} k V ![d] ≅ grassmannVariety k V d :=
  NatIso.ofComponents (fun A => Equiv.toIso
    { toFun := fun N => N.1 0
      invFun := fun N => ⟨Fin.cases (motive := fun i => G(![d] i, A ⊗[k] Dual k V; A)) N
          (fun j => j.elim0), by
        intro i j _
        obtain rfl := Subsingleton.elim i j
        exact le_rfl⟩
      left_inv := fun N => Subtype.ext (funext fun i => by fin_cases i; rfl)
      right_inv := fun N => rfl })
    (fun f => by ext N; rfl)

/-- The flag `V ⊇ 0` is a `k`-point of the flag variety `G_{(n, 0)}(V)`, `n = dim V`. -/
theorem flagVariety_finrank_zero_nonempty :
    Nonempty ((flagVariety k V ![finrank k V, 0]).obj (CommAlgCat.of k k)) := by
  refine ⟨⟨Fin.cases (motive := fun i => G(![finrank k V, 0] i, k ⊗[k] Dual k V; k))
    (grassmannVarietyTopPoint k V)
    (Fin.cases (motive := fun j : Fin 1 => G(![finrank k V, 0] j.succ, k ⊗[k] Dual k V; k))
      (grassmannVarietyBotPoint k V) fun j => j.elim0), ?_⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first | exact le_rfl | exact le_top | simp at hij

/-- The map `G_1(V)(k) → ℙ(V)`: a `k`-point `N ⊆ k ⊗ V^∨` goes to the line of `V`
annihilated by `lid(N) ⊆ V^∨` (its `dualCoannihilator`); it is a line since `V^∨ / lid(N)` has
dimension `1`. -/
def grassmannVarietyOneToProjectivization :
    (grassmannVariety k V 1).obj (CommAlgCat.of k k) → Projectivization k V :=
  fun (N : G(1, k ⊗[k] Dual k V; k)) =>
  Projectivization.mk'' (N.toSubmodule.map
      (TensorProduct.lid k (Dual k V)).toLinearMap).dualCoannihilator <| by
    have hN := N.rankAtStalk_eq (Classical.arbitrary _)
    simp only [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id] at hN
    have h1 := Submodule.finrank_quotient_add_finrank N.toSubmodule
    have h2 : finrank k (N.toSubmodule.map (TensorProduct.lid k (Dual k V)).toLinearMap) =
        finrank k N.toSubmodule := (TensorProduct.lid k (Dual k V)).finrank_map_eq _
    have h3 := Subspace.finrank_add_finrank_dualCoannihilator_eq
      (N.toSubmodule.map (TensorProduct.lid k (Dual k V)).toLinearMap)
    have h4 : finrank k (k ⊗[k] Dual k V) = finrank k V :=
      (TensorProduct.lid k (Dual k V)).finrank_eq.trans Subspace.dual_finrank_eq
    omega

/-- The line `grassmannVarietyOneToProjectivization k V N` is the coannihilator of `lid(N)`. -/
theorem grassmannVarietyOneToProjectivization_submodule (N : G(1, k ⊗[k] Dual k V; k)) :
    (grassmannVarietyOneToProjectivization k V N).submodule =
      (N.toSubmodule.map
        (TensorProduct.lid k (Dual k V)).toLinearMap).dualCoannihilator :=
  Projectivization.submodule_mk'' _ _

/-- `G_1(V) = ℙ(V)`: on `k`-points, `N ↦ lid(N)^⊥` is a bijection onto the lines of `V`. -/
theorem grassmannVarietyOneToProjectivization_bijective :
    Function.Bijective (grassmannVarietyOneToProjectivization k V) := by
  refine ⟨fun (N₁ N₂ : G(1, k ⊗[k] Dual k V; k)) h => ?_, fun x => ?_⟩
  · have h' := congrArg Projectivization.submodule h
    rw [grassmannVarietyOneToProjectivization_submodule,
      grassmannVarietyOneToProjectivization_submodule] at h'
    have h'' := congrArg Submodule.dualAnnihilator h'
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq,
      Subspace.dualCoannihilator_dualAnnihilator_eq] at h''
    exact Grassmannian.ext (Submodule.map_injective_of_injective
      (TensorProduct.lid k (Dual k V)).injective h'')
  · let L := x.submodule
    let M : Submodule k (k ⊗[k] Dual k V) :=
      L.dualAnnihilator.comap (TensorProduct.lid k (Dual k V)).toLinearMap
    have hM : M.map (TensorProduct.lid k (Dual k V)).toLinearMap = L.dualAnnihilator :=
      Submodule.map_comap_eq_of_surjective (TensorProduct.lid k (Dual k V)).surjective _
    have hq : finrank k ((k ⊗[k] Dual k V) ⧸ M) = 1 := by
      have h1 := Submodule.finrank_quotient_add_finrank M
      have h2 : finrank k (M.map (TensorProduct.lid k (Dual k V)).toLinearMap) =
          finrank k M := (TensorProduct.lid k (Dual k V)).finrank_map_eq _
      rw [hM] at h2
      have h3 : finrank k L + finrank k L.dualAnnihilator = finrank k V :=
        Subspace.finrank_add_finrank_dualAnnihilator_eq L
      have h4 : finrank k (k ⊗[k] Dual k V) = finrank k V :=
        (TensorProduct.lid k (Dual k V)).finrank_eq.trans Subspace.dual_finrank_eq
      have h5 : finrank k L = 1 := x.finrank_submodule
      omega
    let N : G(1, k ⊗[k] Dual k V; k) :=
      { toSubmodule := M
        finite_quotient := inferInstance
        projective_quotient := inferInstance
        rankAtStalk_eq := fun p => by
          simp only [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, hq] }
    refine ⟨N, ?_⟩
    rw [← x.mk''_submodule]
    simp only [grassmannVarietyOneToProjectivization]
    congr 1
    change (M.map _).dualCoannihilator = L
    rw [hM, Subspace.dualAnnihilator_dualCoannihilator_eq]

end Module

namespace HodgeStructure

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

/-- A constant family of Hodge structures purely of type `(m, m)` on a finite-dimensional real
vector space is a continuous family of weight `2m`. -/
theorem isContinuousFamily_const_pureOfType [FiniteDimensional ℝ V] {S : Type*}
    [TopologicalSpace S] (m : ℤ) :
    IsContinuousFamily (fun _ : S => pureOfType ℝ V m) (2 * m) := by
  refine ⟨fun _ => ?_, fun pq => ?_⟩
  · show (pureOfType ℝ V m).weightComponent (2 * m) = ⊤
    rw [eq_top_iff]
    intro v _
    simp only [weightComponent, Submodule.mem_comap, Submodule.restrictScalars_mem]
    exact Submodule.mem_iSup_of_mem (m, m)
      (Submodule.mem_iSup_of_mem (show m + m = 2 * m by ring) (by simp [pureOfType]))
  · by_cases hpq : pq = (m, m)
    · refine ⟨finrank ℂ (ℂ ⊗[ℝ] V), fun _ => ⟨Set.univ, Filter.univ_mem,
        fun i _ => Module.finBasis ℂ (ℂ ⊗[ℝ] V) i,
        fun _ => @continuousOn_const _ _ _ (moduleTopology ℂ (ℂ ⊗[ℝ] V)) _ _,
        fun _ _ => ⟨(Module.finBasis ℂ (ℂ ⊗[ℝ] V)).linearIndependent, ?_⟩⟩⟩
      show Submodule.span ℂ (Set.range (Module.finBasis ℂ (ℂ ⊗[ℝ] V))) = _
      simp [pureOfType, hpq, (Module.finBasis ℂ (ℂ ⊗[ℝ] V)).span_eq]
    · refine ⟨0, fun _ => ⟨Set.univ, Filter.univ_mem, fun i => i.elim0, fun i => i.elim0,
        fun _ _ => ⟨linearIndependent_empty_type, ?_⟩⟩⟩
      simp [pureOfType, hpq]

/-- A constant family of Hodge structures of type `(m, m)` on `ℝ` is not a continuous family of
weight `n ≠ 2m`: the fixed weight is part of the definition. -/
theorem not_isContinuousFamily_pureOfType {S : Type*} [TopologicalSpace S] [Nonempty S]
    {m n : ℤ} (hn : n ≠ 2 * m) : ¬ IsContinuousFamily (fun _ : S => pureOfType ℝ ℝ m) n := by
  intro h
  have hw : (pureOfType ℝ ℝ m).weightComponent n = ⊤ := h.isOfWeight (Classical.arbitrary S)
  have h1 : (1 : ℝ) ∈ (pureOfType ℝ ℝ m).weightComponent n := hw ▸ Submodule.mem_top
  have hbot : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), (pureOfType ℝ ℝ m).component pq) = ⊥ := by
    refine iSup₂_eq_bot.2 fun pq hpq => ?_
    have hne : pq ≠ (m, m) := by
      rintro rfl
      exact hn (by simp only at hpq; omega)
    simp [pureOfType, hne]
  simp only [weightComponent, Submodule.mem_comap, Submodule.restrictScalars_mem, hbot,
    Submodule.mem_bot, TensorProduct.mk_apply] at h1
  have h2 := congrArg (TensorProduct.rid ℝ ℂ) h1
  simp at h2

/-- In a continuous family, `dim V_s^{p,q}` does not depend on `s`. -/
theorem IsContinuousFamily.finrank_component_eq {S : Type*} [TopologicalSpace S]
    {h : S → HodgeStructure ℝ V} {n : ℤ} (hf : IsContinuousFamily h n) (pq : ℤ × ℤ)
    (s t : S) : finrank ℂ ((h s).component pq) = finrank ℂ ((h t).component pq) := by
  obtain ⟨d, hd⟩ := hf.exists_local_frame pq
  have key : ∀ s, finrank ℂ ((h s).component pq) = d := fun s => by
    obtain ⟨U, hU, e, -, he⟩ := hd s
    obtain ⟨li, sp⟩ := he s (mem_of_mem_nhds hU)
    rw [← sp, finrank_span_eq_card li, Fintype.card_fin]
  rw [key s, key t]

/-- Degenerate: every family over an empty parameter space is continuous of every weight. -/
theorem isContinuousFamily_of_isEmpty {S : Type*} [TopologicalSpace S] [IsEmpty S]
    (h : S → HodgeStructure ℝ V) (n : ℤ) : IsContinuousFamily h n :=
  ⟨isEmptyElim, fun _ => ⟨0, isEmptyElim⟩⟩

section RealPlane

open Complex ComplexConjugate Topology Filter

/-- `V(ℂ) = ℂ ⊗_ℝ ℝ² ≃ ℂ²`, `z ⊗ v ↦ (v₀ z, v₁ z)`. -/
abbrev realPlaneEquiv : ℂ ⊗[ℝ] (Fin 2 → ℝ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  TensorProduct.piScalarRight ℝ ℂ ℂ (Fin 2)

/-- Under `ℂ ⊗_ℝ ℝ² ≃ ℂ²`, complex conjugation is coordinatewise conjugation. -/
theorem realPlaneEquiv_complexConj (x : ℂ ⊗[ℝ] (Fin 2 → ℝ)) (i : Fin 2) :
    realPlaneEquiv (TensorProduct.complexConj ℝ _ x) i = conj (realPlaneEquiv x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z r => simp [TensorProduct.complexConj, Complex.real_smul]
  | add x y hx hy => simp_all

/-- For `c ∉ ℝ`, the lines `ℂ·(1,c)` and `ℂ·(1,c̄)` of `ℂ²` are complementary. -/
theorem isCompl_span_pair {c : ℂ} (hc : c.im ≠ 0) :
    IsCompl (ℂ ∙ (![1, c] : Fin 2 → ℂ)) (ℂ ∙ ![1, conj c]) := by
  have hd : c - conj c ≠ 0 := by
    rw [Complex.sub_conj]
    simp [hc, Complex.I_ne_zero]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hy
    have h0 := congrFun hb 0
    have h1 := congrFun hb 1
    simp at h0 h1
    subst h0
    have : b * (c - conj c) = 0 := by linear_combination -h1
    have hb0 : b = 0 := by simpa [hd] using this
    simp [hb0]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.2 ⟨((v 1 - conj c * v 0) / (c - conj c)) • ![1, c],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      ((c * v 0 - v 1) / (c - conj c)) • ![1, conj c],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    funext i
    fin_cases i <;> simp <;> field_simp <;> ring

/-- For `c ∉ ℝ`, the lines `ℂ·(1,c)` and `ℂ·(1,c̄)` of `V(ℂ)`, `V = ℝ²`, are complementary. -/
theorem isCompl_realPlane_lines {c : ℂ} (hc : c.im ≠ 0) :
    IsCompl (ℂ ∙ realPlaneEquiv.symm ![1, c]) (ℂ ∙ realPlaneEquiv.symm ![1, conj c]) := by
  have := (Submodule.orderIsoMapComap realPlaneEquiv.symm).isCompl (isCompl_span_pair hc)
  simpa [Submodule.map_span, Set.image_singleton] using this

/-- Complex conjugation carries the line `ℂ·(1,c)` of `V(ℂ)`, `V = ℝ²`, onto `ℂ·(1,c̄)`. -/
theorem complexConj_mem_realPlane_line {c : ℂ} {x : ℂ ⊗[ℝ] (Fin 2 → ℝ)}
    (hx : x ∈ ℂ ∙ realPlaneEquiv.symm ![1, c]) :
    TensorProduct.complexConj ℝ _ x ∈ ℂ ∙ realPlaneEquiv.symm ![1, conj c] := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine Submodule.mem_span_singleton.2 ⟨conj a, realPlaneEquiv.injective (funext fun i => ?_)⟩
  rw [realPlaneEquiv_complexConj]
  fin_cases i <;> simp

/-- The Hodge structure on `ℝ²` of type `(1,-1) + (-1,1)` with `V^{1,-1} = ℂ·(1,c)` and
`V^{-1,1} = ℂ·(1,c̄)`, `c ∉ ℝ`. -/
def realPlane (c : ℂ) (hc : c.im ≠ 0) : HodgeStructure ℝ (Fin 2 → ℝ) where
  component pq :=
    if pq = (1, -1) then ℂ ∙ realPlaneEquiv.symm ![1, c]
    else if pq = (-1, 1) then ℂ ∙ realPlaneEquiv.symm ![1, conj c] else ⊥
  isInternal := by
    have hcompl := isCompl_realPlane_lines hc
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 ?_⟩
    · by_cases h1 : i = (1, -1)
      · subst h1
        simp only [if_pos]
        refine hcompl.disjoint.mono_right (iSup₂_le fun j hj => ?_)
        by_cases h2 : j = (-1, 1)
        · simp [h2]
        · simp [hj, h2]
      · by_cases h2 : i = (-1, 1)
        · subst h2
          simp only [if_neg h1, if_pos]
          refine hcompl.symm.disjoint.mono_right (iSup₂_le fun j hj => ?_)
          by_cases h3 : j = (1, -1)
          · simp [h3]
          · simp [hj, h3]
        · simp [h1, h2]
    · rw [← hcompl.sup_eq_top]
      exact sup_le (le_iSup_of_le (1, -1) (by simp))
        (le_iSup_of_le (-1, 1) (by simp))
  conj_mem p q x hx := by
    split_ifs at hx with h1 h2
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
      rw [if_neg (by decide), if_pos rfl]
      exact complexConj_mem_realPlane_line hx
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
      rw [if_pos rfl]
      simpa using complexConj_mem_realPlane_line hx
    · simp [(Submodule.mem_bot ℂ).1 hx]

/-- `V^{1,-1} = ℂ·(1,c)` for `realPlane c`. -/
theorem realPlane_component_one_neg_one (c : ℂ) (hc : c.im ≠ 0) :
    (realPlane c hc).component (1, -1) = ℂ ∙ realPlaneEquiv.symm ![1, c] := by
  simp [realPlane]

/-- `V^{-1,1} = ℂ·(1,c̄)` for `realPlane c`. -/
theorem realPlane_component_neg_one_one (c : ℂ) (hc : c.im ≠ 0) :
    (realPlane c hc).component (-1, 1) = ℂ ∙ realPlaneEquiv.symm ![1, conj c] := by
  simp [realPlane]

/-- The Hodge structure `realPlane c` on `ℝ²` has weight `0`. -/
theorem realPlane_isOfWeight (c : ℂ) (hc : c.im ≠ 0) : (realPlane c hc).IsOfWeight 0 := by
  have h : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 0), (realPlane c hc).component pq) = ⊤ :=
    eq_top_iff.2 ((isCompl_realPlane_lines hc).sup_eq_top ▸ sup_le
      (le_iSup₂_of_le (1, -1) (by norm_num) (realPlane_component_one_neg_one c hc).ge)
      (le_iSup₂_of_le (-1, 1) (by norm_num) (realPlane_component_neg_one_one c hc).ge))
  show (realPlane c hc).weightComponent 0 = ⊤
  simp [weightComponent, h]

private theorem I_im_ne_zero' : I.im ≠ 0 := by simp

private theorem neg_I_im_ne_zero : (-I).im ≠ 0 := by simp

/-- The family on `ℝ` that swaps the two lines of `realPlane i` at `0`: `V_s^{1,-1} = ℂ·(1,i)`
for `s > 0` and `ℂ·(1,-i)` for `s ≤ 0`. -/
def realPlaneSwap (s : ℝ) : HodgeStructure ℝ (Fin 2 → ℝ) :=
  if 0 < s then realPlane I I_im_ne_zero' else realPlane (-I) neg_I_im_ne_zero

/-- `realPlaneSwap s = realPlane i` for `s > 0`. -/
theorem realPlaneSwap_of_pos {s : ℝ} (hs : 0 < s) :
    realPlaneSwap s = realPlane I I_im_ne_zero' :=
  if_pos hs

/-- `realPlaneSwap s = realPlane (-i)` for `s ≤ 0`. -/
theorem realPlaneSwap_of_nonpos {s : ℝ} (hs : ¬ 0 < s) :
    realPlaneSwap s = realPlane (-I) neg_I_im_ne_zero :=
  if_neg hs

/-- Exclusion test for the continuity clause: the family `realPlaneSwap` has weight `0` everywhere
and `V_s^{p,q}` of constant dimension, but `V_s^{1,-1}` jumps from `ℂ·(1,i)` to `ℂ·(1,-i)` at
`0`, so it is not a continuous family. -/
theorem not_isContinuousFamily_realPlaneSwap :
    (∀ s, (realPlaneSwap s).IsOfWeight 0) ∧ ¬ IsContinuousFamily realPlaneSwap 0 := by
  refine ⟨fun s => ?_, fun hf => ?_⟩
  · unfold realPlaneSwap
    split_ifs
    exacts [realPlane_isOfWeight _ _, realPlane_isOfWeight _ _]
  obtain ⟨d, hd⟩ := hf.exists_local_frame (1, -1)
  obtain ⟨U, hU, e, hcont, hspan⟩ := hd 0
  obtain ⟨hli, hsp⟩ := hspan 0 (mem_of_mem_nhds hU)
  rw [realPlaneSwap_of_nonpos (lt_irrefl 0), realPlane_component_one_neg_one] at hsp
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [Set.range_eq_empty, Submodule.span_empty, eq_comm,
      Submodule.span_singleton_eq_bot] at hsp
    simpa using congrFun (realPlaneEquiv.symm.injective (hsp.trans (map_zero _).symm)) 0
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
  have hmem0 : e i 0 ∈ ℂ ∙ realPlaneEquiv.symm ![1, -I] := hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  let φ : ℂ ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj 1 - I • LinearMap.proj 0) ∘ₗ realPlaneEquiv.toLinearMap
  have hφ : ∀ s ∈ U, 0 < s → φ (e i s) = 0 := fun s hs hs0 => by
    obtain ⟨-, hs'⟩ := hspan s hs
    rw [realPlaneSwap_of_pos hs0, realPlane_component_one_neg_one] at hs'
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hs' ▸ Submodule.subset_span ⟨i, rfl⟩ :
      e i s ∈ ℂ ∙ realPlaneEquiv.symm ![1, I])
    simp [φ, ← ha]
  let _ : TopologicalSpace (ℂ ⊗[ℝ] (Fin 2 → ℝ)) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ)) := ⟨rfl⟩
  have hca : ContinuousAt (φ ∘ e i) 0 :=
    ((IsModuleTopology.continuous_of_linearMap φ).comp_continuousOn (hcont i)).continuousAt hU
  have hev : (φ ∘ e i) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with s hs hs0 using hφ s hs hs0
  have h0 : φ (e i 0) = 0 :=
    tendsto_nhds_unique (hca.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hev.symm)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem0
  have ha0 : a = 0 := by
    have hII : -I - I ≠ 0 := by rw [← neg_add', ← two_mul]; simp [I_ne_zero]
    simp only [φ, ← ha] at h0
    simpa [hII] using h0
  exact hli.ne_zero i (by rw [← ha, ha0, zero_smul])

/-- For `c ∉ ℝ`, the lines `ℂ·(c,1)` and `ℂ·(c̄,1)` of `ℂ²` are complementary. -/
theorem isCompl_span_pair_one {c : ℂ} (hc : c.im ≠ 0) :
    IsCompl (ℂ ∙ (![c, 1] : Fin 2 → ℂ)) (ℂ ∙ ![conj c, 1]) := by
  have hd : c - conj c ≠ 0 := by
    rw [Complex.sub_conj]
    simp [hc, Complex.I_ne_zero]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hy
    have h0 := congrFun hb 0
    have h1 := congrFun hb 1
    simp at h0 h1
    subst h1
    have : b * (c - conj c) = 0 := by linear_combination -h0
    have hb0 : b = 0 := by simpa [hd] using this
    simp [hb0]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.2 ⟨((v 0 - conj c * v 1) / (c - conj c)) • ![c, 1],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      ((c * v 1 - v 0) / (c - conj c)) • ![conj c, 1],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    funext i
    fin_cases i <;> simp <;> field_simp <;> ring

/-- For `c ∉ ℝ`, the lines `ℂ·(c,1)` and `ℂ·(c̄,1)` of `V(ℂ)`, `V = ℝ²`, are complementary. -/
theorem isCompl_milnePlane_lines {c : ℂ} (hc : c.im ≠ 0) :
    IsCompl (ℂ ∙ realPlaneEquiv.symm ![c, 1]) (ℂ ∙ realPlaneEquiv.symm ![conj c, 1]) := by
  have := (Submodule.orderIsoMapComap realPlaneEquiv.symm).isCompl (isCompl_span_pair_one hc)
  simpa [Submodule.map_span, Set.image_singleton] using this

/-- Complex conjugation carries the line `ℂ·(c,1)` of `V(ℂ)`, `V = ℝ²`, onto `ℂ·(c̄,1)`. -/
theorem complexConj_mem_milnePlane_line {c : ℂ} {x : ℂ ⊗[ℝ] (Fin 2 → ℝ)}
    (hx : x ∈ ℂ ∙ realPlaneEquiv.symm ![c, 1]) :
    TensorProduct.complexConj ℝ _ x ∈ ℂ ∙ realPlaneEquiv.symm ![conj c, 1] := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine Submodule.mem_span_singleton.2 ⟨conj a, realPlaneEquiv.injective (funext fun i => ?_)⟩
  rw [realPlaneEquiv_complexConj]
  fin_cases i <;> simp

/-- Milne's Hodge structure on `ℝ²` of type `(-1,0) + (0,-1)` with `V^{-1,0} = ℂ·(τ,1)` and
`V^{0,-1} = ℂ·(τ̄,1)`, `τ ∉ ℝ`. -/
def milnePlane (τ : ℂ) (hτ : τ.im ≠ 0) : HodgeStructure ℝ (Fin 2 → ℝ) where
  component pq :=
    if pq = (-1, 0) then ℂ ∙ realPlaneEquiv.symm ![τ, 1]
    else if pq = (0, -1) then ℂ ∙ realPlaneEquiv.symm ![conj τ, 1] else ⊥
  isInternal := by
    have hcompl := isCompl_milnePlane_lines hτ
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 ?_⟩
    · by_cases h1 : i = (-1, 0)
      · subst h1
        simp only [if_pos]
        refine hcompl.disjoint.mono_right (iSup₂_le fun j hj => ?_)
        by_cases h2 : j = (0, -1)
        · simp [h2]
        · simp [hj, h2]
      · by_cases h2 : i = (0, -1)
        · subst h2
          simp only [if_neg h1, if_pos]
          refine hcompl.symm.disjoint.mono_right (iSup₂_le fun j hj => ?_)
          by_cases h3 : j = (-1, 0)
          · simp [h3]
          · simp [hj, h3]
        · simp [h1, h2]
    · rw [← hcompl.sup_eq_top]
      exact sup_le (le_iSup_of_le (-1, 0) (by simp))
        (le_iSup_of_le (0, -1) (by simp))
  conj_mem p q x hx := by
    split_ifs at hx with h1 h2
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
      rw [if_neg (by decide), if_pos rfl]
      exact complexConj_mem_milnePlane_line hx
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
      rw [if_pos rfl]
      simpa using complexConj_mem_milnePlane_line hx
    · simp [(Submodule.mem_bot ℂ).1 hx]

/-- `V^{-1,0} = ℂ·(τ,1)` for `milnePlane τ`. -/
theorem milnePlane_component_neg_one_zero (τ : ℂ) (hτ : τ.im ≠ 0) :
    (milnePlane τ hτ).component (-1, 0) = ℂ ∙ realPlaneEquiv.symm ![τ, 1] := by
  simp [milnePlane]

/-- `V^{0,-1} = ℂ·(τ̄,1)` for `milnePlane τ`. -/
theorem milnePlane_component_zero_neg_one (τ : ℂ) (hτ : τ.im ≠ 0) :
    (milnePlane τ hτ).component (0, -1) = ℂ ∙ realPlaneEquiv.symm ![conj τ, 1] := by
  simp [milnePlane]

/-- The Hodge structure `milnePlane τ` on `ℝ²` has weight `-1`. -/
theorem milnePlane_isOfWeight (τ : ℂ) (hτ : τ.im ≠ 0) : (milnePlane τ hτ).IsOfWeight (-1) := by
  have h : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = -1), (milnePlane τ hτ).component pq) = ⊤ :=
    eq_top_iff.2 ((isCompl_milnePlane_lines hτ).sup_eq_top ▸ sup_le
      (le_iSup₂_of_le (-1, 0) (by norm_num) (milnePlane_component_neg_one_zero τ hτ).ge)
      (le_iSup₂_of_le (0, -1) (by norm_num) (milnePlane_component_zero_neg_one τ hτ).ge))
  show (milnePlane τ hτ).weightComponent (-1) = ⊤
  simp [weightComponent, h]

/-- Test (Milne): the upper-half-plane family `τ ↦ milnePlane τ` on `ℝ²`, of type
`(-1,0) + (0,-1)` with `V_τ^{-1,0} = ℂ·(τ,1)`, is a continuous family of weight `-1`. The lines
move with `τ`, so a definition admitting only locally constant families fails here. -/
theorem isContinuousFamily_milnePlane_upper :
    IsContinuousFamily (fun τ : {z : ℂ // 0 < z.im} => milnePlane τ.1 τ.2.ne') (-1) := by
  let _ : TopologicalSpace (ℂ ⊗[ℝ] (Fin 2 → ℝ)) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ)) := ⟨rfl⟩
  have : ContinuousAdd (ℂ ⊗[ℝ] (Fin 2 → ℝ)) := IsModuleTopology.toContinuousAdd ℂ _
  have hcont : Continuous (realPlaneEquiv.symm.toLinearMap) :=
    IsModuleTopology.continuous_of_linearMap _
  have key : ∀ f : {z : ℂ // 0 < z.im} → ℂ, Continuous f →
      Continuous fun τ => realPlaneEquiv.symm (![f τ, 1] : Fin 2 → ℂ) := by
    intro f hf
    refine hcont.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hf
    · exact continuous_const
  have hne : ∀ c : ℂ, realPlaneEquiv.symm (![c, 1] : Fin 2 → ℂ) ≠ 0 := fun c h => by
    have := congrFun (realPlaneEquiv.symm.injective (h.trans (map_zero _).symm)) 1
    simp at this
  refine ⟨fun τ => milnePlane_isOfWeight _ _, fun pq => ?_⟩
  by_cases h1 : pq = (-1, 0)
  · subst h1
    refine ⟨1, fun _ => ⟨Set.univ, Filter.univ_mem,
      fun _ τ => realPlaneEquiv.symm ![τ.1, 1], fun _ =>
        (key _ continuous_subtype_val).continuousOn, fun τ _ => ?_⟩⟩
    refine ⟨linearIndependent_unique_iff.2 (hne _), ?_⟩
    rw [milnePlane_component_neg_one_zero, Set.range_const]
  by_cases h2 : pq = (0, -1)
  · subst h2
    refine ⟨1, fun _ => ⟨Set.univ, Filter.univ_mem,
      fun _ τ => realPlaneEquiv.symm ![conj τ.1, 1], fun _ =>
        (key _ (continuous_conj.comp continuous_subtype_val)).continuousOn, fun τ _ => ?_⟩⟩
    refine ⟨linearIndependent_unique_iff.2 (hne _), ?_⟩
    rw [milnePlane_component_zero_neg_one, Set.range_const]
  · refine ⟨0, fun _ => ⟨Set.univ, Filter.univ_mem, fun i => i.elim0, fun i => i.elim0,
      fun τ _ => ⟨linearIndependent_empty_type, ?_⟩⟩⟩
    simp [milnePlane, h1, h2]

end RealPlane

end HodgeStructure

