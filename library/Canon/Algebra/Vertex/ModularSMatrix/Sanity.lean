import Canon.Algebra.Vertex.ModularSMatrix
import Canon.Algebra.Vertex.Rational.Sanity
import Canon.Lemmas.Vertex.ConstantField
import Canon.Algebra.Vertex.Virasoro.Conformal

/-!
# Tests for the modular S-matrix

* At the vacuum the law is the transformation of the characters `Tr q^{L₀ - c/24}`.
* The zero algebra, which has no vacuum state, has no S-matrix.
* The transformation law determines the S-matrix, as the states homogeneous for Zhu's grading
  span; applied twice, it shows that in weight `k` the
  square of `S` acts as `(-1)^k`.
* The functions `1` and `1/τ` transform in weight `1` by `(0 1; -1 0)`, and not by its transpose
  or in weight `0`.
* A zero mode preserves the eigenspaces of `L₀`, and it depends only on the state, not on how
  the state is written through homogeneous parts.
* The algebra `κ → ℂ` of functions on a finite set, with `ω = 0`, is a chiral algebra of central
  charge `0`.  Its irreducible representations are the evaluations and its S-matrix is `1`.  The
  swap of two labels is none, and neither is the list of one of two representations, nor the
  list with a representation twice, and it is not conformal of central charge `1`.
-/

noncomputable section

universe u w

namespace CFT.ModularSMatrixSanity

open VertexOperator CFT.ConstantField
open scoped UpperHalfPlane MatrixGroups Matrix

section General

variable {V : Type u} [AddCommGroup V] [Module ℂ V] {A : VertexAlgebra ℂ V} {ω : V} {c : ℂ}
  {ι : Type*} [Fintype ι] {M : ι → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  {Y : ∀ i, V →ₗ[ℂ] VertexOperator ℂ (M i)} {S : Matrix ι ι ℂ}

/-- Applying the transformation twice in weight `k`: since `-1/(-1/τ) = τ`, the matrix `S * S`
sends the functions to `(-1)^k` times themselves. -/
theorem IsSTransform.sum_sq {k : ℕ} {χ : ι → ℍ → ℂ} (law : IsSTransform k χ S) (i : ι) (τ : ℍ) :
    ∑ j, (S * S) i j * χ j τ = (-1 : ℂ) ^ k * χ i τ := by
  have h1 := law i (ModularGroup.S • τ)
  have hcoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg]
  have hSS : ModularGroup.S • (ModularGroup.S • τ) = τ := by
    ext
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, hcoe, neg_neg, inv_inv]
  rw [hSS, hcoe] at h1
  simp_rw [law _ τ] at h1
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hpow : (-(τ : ℂ)⁻¹) ^ k * (τ : ℂ) ^ k = (-1) ^ k := by
    rw [← mul_pow, neg_mul, inv_mul_cancel₀ hτ]
  have hneg : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h2 : χ i τ = (-1) ^ k * ∑ j, (S * S) i j * χ j τ := by
    refine h1.trans ?_
    rw [← hpow, mul_assoc]
    congr 1
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2, ← mul_assoc, hneg, one_mul]

/-- On a state of Zhu weight `k` the square of the S-matrix acts as `(-1)^k`. -/
theorem sum_sq_mul_onePointFunction (hS : IsModularSMatrix A ω c M Y S) (s : Finset ℕ)
    (f : ℕ → V) (k : ℕ) (hf : IsWeightDecomposition A ω s f)
    (hk : zhuWeightOperator A.Y ω (∑ d ∈ s, f d) = (k : ℂ) • ∑ d ∈ s, f d) (i : ι) (τ : ℍ) :
    ∑ j, (S * S) i j * onePointFunction c ω (Y j) s f τ =
      (-1 : ℂ) ^ k * onePointFunction c ω (Y i) s f τ :=
  IsSTransform.sum_sq (hS.2.2.2.2.2 s f k hf hk) i τ

/-- Eigenvectors with distinct eigenvalues sum to zero only if each of them is zero. -/
theorem eq_zero_of_sum_eigen (L : Module.End ℂ V) (s : Finset ℕ) (g : ℕ → V)
    (hg : ∀ d ∈ s, L (g d) = (d : ℂ) • g d) (h : ∑ d ∈ s, g d = 0) : ∀ d ∈ s, g d = 0 := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    have hall : ∀ d ∈ s, g d = 0 := by
      intro d hd
      have := ih (fun e => ((e : ℂ) - a) • g e) (fun e he => by
        rw [map_smul, hg e (Finset.mem_insert_of_mem he), smul_comm]) (by
        have h' := congrArg L h
        rw [map_add, map_sum, map_zero, hg a (Finset.mem_insert_self a s),
          Finset.sum_congr rfl fun e he => hg e (Finset.mem_insert_of_mem he)] at h'
        rw [eq_neg_of_add_eq_zero_left h, smul_neg, neg_add_eq_sub, Finset.smul_sum,
          ← Finset.sum_sub_distrib] at h'
        simpa only [sub_smul] using h') d hd
      refine (smul_eq_zero.1 this).resolve_left fun hda => ha ?_
      rwa [← Nat.cast_injective (sub_eq_zero.1 hda)]
    intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd
    · rwa [Finset.sum_eq_zero hall, add_zero] at h
    · exact hall d hd

/-- The zero mode of a state does not depend on how the state is written through homogeneous
parts. -/
theorem zeroMode_congr {N : Type w} [AddCommGroup N] [Module ℂ N]
    (YN : V →ₗ[ℂ] VertexOperator ℂ N) {s s' : Finset ℕ} {f f' : ℕ → V}
    (hf : IsWeightDecomposition A ω s f) (hf' : IsWeightDecomposition A ω s' f')
    (h : ∑ d ∈ s, f d = ∑ d ∈ s', f' d) : zeroMode YN s f = zeroMode YN s' f' := by
  classical
  let F : ℕ → V := fun d => if d ∈ s then f d else 0
  let F' : ℕ → V := fun d => if d ∈ s' then f' d else 0
  have key := eq_zero_of_sum_eigen (virasoroMode A.Y ω 0) (s ∪ s') (fun d => F d - F' d)
    (fun d _ => by
      simp only [F, F', map_sub, smul_sub]
      split_ifs with h1 h2 h2 <;> simp [*, hf d, hf' d])
    (by
      simp only [F, F', Finset.sum_sub_distrib, Finset.sum_ite_mem,
        Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, h, sub_self])
  have h0 : zeroMode YN (s ∪ s') F = zeroMode YN (s ∪ s') F' :=
    Finset.sum_congr rfl fun d hd => by rw [sub_eq_zero.1 (key d hd)]
  have e : ∀ (t : Finset ℕ) (g : ℕ → V), t ⊆ s ∪ s' →
      zeroMode YN (s ∪ s') (fun d => if d ∈ t then g d else 0) = zeroMode YN t g := fun t g ht => by
    rw [zeroMode, ← Finset.sum_subset ht fun d _ hd => by rw [if_neg hd]; simp]
    exact Finset.sum_congr rfl fun d hd => by rw [if_pos hd]
  rwa [e s f Finset.subset_union_left, e s' f' Finset.subset_union_right] at h0

/-- In a representation the translation lowers the modes: `(a_(-2) |0⟩)_n = -n a_(n-1)`. -/
theorem ncoeff_translation {N : Type w} [AddCommGroup N] [Module ℂ N]
    {YN : V →ₗ[ℂ] VertexOperator ℂ N} (h : IsHighestWeightRep A ω YN) (a : V) (n : ℤ) (x : N) :
    ((YN (A.translation a))[[n]]) x = -(n : ℂ) • ((YN a)[[n - 1]]) x := by
  have hT : ((A.Y a)[[-2]]) A.vacuum = A.translation a := by
    have := congrArg (fun g : Module.End ℂ V => g A.vacuum) (A.lie_translation a (-1))
    simpa [LieRing.of_associative_ring_bracket, A.ncoeff_neg_one_vacuum,
      A.translation_vacuum] using this.symm
  have hv (m : ℤ) (y : N) : ((YN A.vacuum)[[m]]) y = if m = -1 then y else 0 := by
    rw [h.1]; split_ifs <;> rfl
  have hb := h.2.1 a A.vacuum x 0 n (-2)
  rw [finsum_eq_single _ 0 fun j hj => by
    rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul] ] at hb
  simp only [Int.cast_zero, Ring.choose_zero_right, one_smul, Nat.cast_zero, add_zero, zero_add,
    sub_zero, hT] at hb
  rw [hb]
  have hc (j : ℕ) : (-1 : ℂ) ^ j * Ring.choose (-2 : ℂ) j = (j : ℂ) + 1 := by
    have := ChiralAlgebra.choose_neg_natCast_sub_one 1 j
    norm_num at this
    rw [this, ← mul_assoc, ← mul_pow]
    simp [add_comm 1 j]
  simp only [Int.cast_ofNat, Int.cast_neg, hc]
  rcases lt_or_ge n 0 with hn | hn
  · rw [finsum_eq_single _ (-1 - n).toNat fun j hj => by
      rw [hv, if_neg (by omega), map_zero, hv, if_neg (by omega)]; simp]
    rw [hv, if_pos (by omega), hv, if_neg (by omega)]
    have hj : (((-1 - n).toNat : ℕ) : ℤ) = -1 - n := by omega
    rw [show (((-1 - n).toNat : ℕ) : ℂ) = ((-1 - n : ℤ) : ℂ) by exact_mod_cast hj, hj,
      show -2 - (-1 - n) = n - 1 by ring]
    simp
    module
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [finsum_eq_zero_of_forall_eq_zero fun j => by
        rw [hv, if_neg (by omega), map_zero, hv, if_neg (by omega)]; simp]
      simp
    · rw [finsum_eq_single _ (n - 1).toNat fun j hj => by
        rw [hv, if_neg (by omega), map_zero, hv, if_neg (by omega)]; simp]
      have hj : (((n - 1).toNat : ℕ) : ℤ) = n - 1 := by omega
      rw [hv, if_neg (by omega), map_zero, hv, if_pos (by omega),
        show (((n - 1).toNat : ℕ) : ℂ) = ((n - 1 : ℤ) : ℂ) by exact_mod_cast hj, hj,
        zero_sub]
      push_cast
      norm_num

/-- The zero modes of a representation commute with `L₀`, so they preserve its eigenspaces and
the default value in the trace is never taken. -/
theorem zeroMode_mapsTo {N : Type w} [AddCommGroup N] [Module ℂ N]
    {YN : V →ₗ[ℂ] VertexOperator ℂ N} (hc : IsConformalState A ω c)
    (h : IsHighestWeightRep A ω YN) {s : Finset ℕ} {f : ℕ → V}
    (hf : IsWeightDecomposition A ω s f) (μ : ℂ) (x : N)
    (hx : x ∈ Module.End.eigenspace (virasoroMode YN ω 0) μ) :
    zeroMode YN s f x ∈ Module.End.eigenspace (virasoroMode YN ω 0) μ := by
  rw [zeroMode, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  have h0 : ((A.Y ω)[[0]]) (f d) = A.translation (f d) := by
    have hT : virasoroMode A.Y ω (-1) = A.translation := hc.2.1
    rw [← hT, virasoroMode, neg_add_cancel]
  have h1 : ((A.Y ω)[[1]]) (f d) = (d : ℂ) • f d := by
    have := hf d hd
    rwa [virasoroMode, zero_add] at this
  have hb := h.2.1 ω (f d) x 1 ((d : ℤ) - 1) 0
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2) _ fun j hj => by
      rw [Function.mem_support] at hj
      by_contra hj'
      rw [Finset.coe_range, Set.mem_Iio] at hj'
      exact hj (by rw [Int.cast_one, ← Nat.cast_one, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]),
    finsum_eq_single _ 0 fun j hj => by
      rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), mul_zero,
        zero_smul] ] at hb
  simp [Finset.sum_range_succ, h0, h1, ncoeff_translation h, virasoroMode] at hb hx ⊢
  rw [hx, map_smul] at hb
  exact sub_eq_zero.1 hb.symm


/-- The vacuum has weight `0` for both gradings. -/
theorem weight_vacuum (A : VertexAlgebra ℂ V) (ω : V) :
    IsWeightDecomposition A ω {0} (fun _ => A.vacuum) ∧
      zhuWeightOperator A.Y ω A.vacuum = 0 := by
  have hL (n : ℤ) (hn : 0 ≤ n) : virasoroMode A.Y ω n A.vacuum = 0 :=
    A.ncoeff_vacuum ω (n + 1) (by omega)
  refine ⟨fun d hd => ?_, ?_⟩
  · simp [Finset.mem_singleton.1 hd, hL 0 le_rfl]
  · rw [zhuWeightOperator, hL 0 le_rfl, zero_add,
      finsum_eq_zero_of_forall_eq_zero fun n => by rw [hL _ (by omega), smul_zero] ]

/-- The one-point function of the vacuum is the character `Tr q^{L₀ - c/24}`. -/
theorem onePointFunction_vacuum {N : Type w} [AddCommGroup N] [Module ℂ N]
    {YN : V →ₗ[ℂ] VertexOperator ℂ N} (h : IsHighestWeightRep A ω YN)
    (τ : ℍ) :
    onePointFunction c ω YN {0} (fun _ => A.vacuum) τ =
      ∑' μ : ℂ, (Module.finrank ℂ (Module.End.eigenspace (virasoroMode YN ω 0) μ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * τ * (μ - c / 24)) := by
  have hz : zeroMode YN {0} (fun _ => A.vacuum) = 1 := by
    rw [zeroMode, Finset.sum_singleton, h.1, if_pos (by norm_num)]
  refine tsum_congr fun μ => ?_
  have hg : ∀ x ∈ Module.End.eigenspace (virasoroMode YN ω 0) μ,
      (1 : Module.End ℂ N) x ∈ Module.End.eigenspace (virasoroMode YN ω 0) μ := fun _ hx => hx
  have := h.2.2.2.2.1 μ
  rw [onePointTerm, hz, eigenTrace, dif_pos hg,
    show (1 : Module.End ℂ N).restrict hg = 1 from LinearMap.ext fun x => Subtype.ext rfl,
    LinearMap.trace_one]

/-- At the vacuum the defining law is `χ_i(-1/τ) = ∑_j S_ij χ_j(τ)` for the characters. -/
theorem character_transform (hS : IsModularSMatrix A ω c M Y S) (i : ι) (τ : ℍ) :
    ∑' μ : ℂ, (Module.finrank ℂ (Module.End.eigenspace (virasoroMode (Y i) ω 0) μ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ) * (μ - c / 24)) =
      ∑ j, S i j * ∑' μ : ℂ,
        (Module.finrank ℂ (Module.End.eigenspace (virasoroMode (Y j) ω 0) μ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * τ * (μ - c / 24)) := by
  have key := hS.2.2.2.2.2 {0} (fun _ => A.vacuum) 0 (weight_vacuum A ω).1
    (by simpa using (weight_vacuum A ω).2) i τ
  simpa [onePointFunction_vacuum (hS.2.1 _)] using key

/-- Every state has a decomposition into parts of natural weight. -/
theorem exists_weightDecomposition (hc : IsConformalState A ω c) (v : V) :
    ∃ s f, IsWeightDecomposition A ω s f ∧ ∑ d ∈ s, f d = v := by
  have hv : v ∈ ⨆ k : ℕ, Module.End.eigenspace (virasoroMode A.Y ω 0) (k : ℂ) := by
    rw [hc.2.2.1]; trivial
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hv
  exact ⟨f.support, f, fun d _ => Module.End.mem_eigenspace_iff.1 (hf d), rfl⟩

/-- Zhu's sum is finite on every state. -/
theorem finite_support_zhu (v : V) :
    (Function.support fun n : ℕ =>
      ((-1 : ℂ) ^ n / ((n + 1) * (n + 2))) • virasoroMode A.Y ω ((n : ℤ) + 1) v).Finite := by
  refine (Set.finite_lt_nat
    (-((HahnModule.of ℂ).symm (A.Y ω v)).order).toNat).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq]
  by_contra hlt
  refine hn ?_
  simp only [virasoroMode]
  rw [VertexOperator.ncoeff_eq_zero_of_lt_order _ _ _ (by omega), smul_zero]

/-- Zhu's operator is additive. -/
theorem zhu_add (v v' : V) : zhuWeightOperator A.Y ω (v + v') =
    zhuWeightOperator A.Y ω v + zhuWeightOperator A.Y ω v' := by
  simp only [zhuWeightOperator, map_add, smul_add]
  rw [finsum_add_distrib (finite_support_zhu v) (finite_support_zhu v')]
  abel

/-- Zhu's operator is homogeneous. -/
theorem zhu_smul (r : ℂ) (v : V) :
    zhuWeightOperator A.Y ω (r • v) = r • zhuWeightOperator A.Y ω v := by
  simp only [zhuWeightOperator, map_smul, smul_add, smul_finsum, smul_comm r]

/-- On a state of weight `D` Zhu's operator is `D` up to states of lower weight. -/
theorem zhu_sub_mem (hc : IsConformalState A ω c) {D : ℕ} {v : V}
    (hv : virasoroMode A.Y ω 0 v = (D : ℂ) • v) :
    zhuWeightOperator A.Y ω v - (D : ℂ) • v ∈
      ⨆ (e : ℕ) (_ : e < D), Module.End.eigenspace (virasoroMode A.Y ω 0) (e : ℂ) := by
  rw [zhuWeightOperator, hv, add_sub_cancel_left]
  refine finsum_induction (fun x => x ∈ _) (zero_mem _) (fun _ _ => add_mem)
    fun n => Submodule.smul_mem _ _ ?_
  have hrel := congrArg (fun g : Module.End ℂ V => g v) (hc.1 0 ((n : ℤ) + 1))
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, zero_add, hv,
    map_smul,
    show ((n : ℤ) + 1 ≠ 0) by omega, if_false, zero_smul, add_zero] at hrel
  have hL : virasoroMode A.Y ω ((n : ℤ) + 1) v ∈ Module.End.eigenspace (virasoroMode A.Y ω 0)
      (((D : ℤ) - ((n : ℤ) + 1) : ℤ) : ℂ) := by
    rw [Module.End.mem_eigenspace_iff]
    rw [sub_eq_iff_eq_add] at hrel
    rw [hrel, ← add_smul]
    congr 1
    push_cast
    ring
  rcases lt_or_ge n D with hn | hn
  · refine Submodule.mem_iSup_of_mem (D - (n + 1)) (Submodule.mem_iSup_of_mem (by omega) ?_)
    convert hL using 2
    exact_mod_cast show ((D - (n + 1) : ℕ) : ℤ) = (D : ℤ) - ((n : ℤ) + 1) by omega
  · have hbot : Module.End.eigenspace (virasoroMode A.Y ω 0)
        (((D : ℤ) - ((n : ℤ) + 1) : ℤ) : ℂ) = ⊥ := by
      have hd := (Module.End.eigenspaces_iSupIndep (virasoroMode A.Y ω 0))
        (((D : ℤ) - ((n : ℤ) + 1) : ℤ) : ℂ)
      have hle : (⊤ : Submodule ℂ V) ≤ ⨆ (z : ℂ) (_ : z ≠ (((D : ℤ) - ((n : ℤ) + 1) : ℤ) : ℂ)),
          Module.End.eigenspace (virasoroMode A.Y ω 0) z := by
        rw [← hc.2.2.1]
        refine iSup_le fun k => le_iSup₂_of_le (k : ℂ) ?_ le_rfl
        intro h
        have : (k : ℤ) = (D : ℤ) - ((n : ℤ) + 1) := by exact_mod_cast h
        omega
      exact disjoint_top.1 (hd.mono_right hle)
    rw [hbot, Submodule.mem_bot] at hL
    rw [hL]
    exact zero_mem _

/-- The one-point term is linear in the zero mode. -/
theorem onePointTerm_add_smul {N : Type w} [AddCommGroup N] [Module ℂ N] {T g g' : Module.End ℂ N}
    {h : ℂ} (hg : ∀ x ∈ Module.End.eigenspace T h, g x ∈ Module.End.eigenspace T h)
    (hg' : ∀ x ∈ Module.End.eigenspace T h, g' x ∈ Module.End.eigenspace T h) (r : ℂ) (τ : ℍ) :
    onePointTerm c T (g + r • g') τ h = onePointTerm c T g τ h + r * onePointTerm c T g' τ h := by
  have hgg : ∀ x ∈ Module.End.eigenspace T h, (g + r • g') x ∈ Module.End.eigenspace T h :=
    fun x hx => add_mem (hg x hx) (Submodule.smul_mem _ r (hg' x hx))
  rw [onePointTerm, onePointTerm, onePointTerm, eigenTrace, eigenTrace, eigenTrace, dif_pos hgg,
    dif_pos hg, dif_pos hg', show (g + r • g').restrict hgg = g.restrict hg + r • g'.restrict hg'
      from LinearMap.ext fun x => Subtype.ext rfl, map_add, map_smul, smul_eq_mul]
  ring

/-- The states whose one-point functions obey the linear relation `a` form a subspace: the
one-point functions of a sum are the sums, whichever parts are used. -/
theorem onePointFunction_add_smul (hS : IsModularSMatrix A ω c M Y S) {s s₁ s₂ : Finset ℕ}
    {f f₁ f₂ : ℕ → V} (hf : IsWeightDecomposition A ω s f)
    (hf₁ : IsWeightDecomposition A ω s₁ f₁) (hf₂ : IsWeightDecomposition A ω s₂ f₂) (r : ℂ)
    (h : ∑ d ∈ s, f d = ∑ d ∈ s₁, f₁ d + r • ∑ d ∈ s₂, f₂ d) (i : ι) (τ : ℍ) :
    onePointFunction c ω (Y i) s f τ =
      onePointFunction c ω (Y i) s₁ f₁ τ + r * onePointFunction c ω (Y i) s₂ f₂ τ := by
  classical
  obtain ⟨hc, hrep, -, hsum, -, -⟩ := hS
  let F₁ : ℕ → V := fun d => if d ∈ s₁ then f₁ d else 0
  let F₂ : ℕ → V := fun d => if d ∈ s₂ then f₂ d else 0
  have e : ∀ (t : Finset ℕ) (g : ℕ → V), t ⊆ s₁ ∪ s₂ →
      zeroMode (Y i) (s₁ ∪ s₂) (fun d => if d ∈ t then g d else 0) = zeroMode (Y i) t g :=
    fun t g ht => by
      rw [zeroMode, ← Finset.sum_subset ht fun d _ hd => by rw [if_neg hd]; simp]
      exact Finset.sum_congr rfl fun d hd => by rw [if_pos hd]
  have hF : IsWeightDecomposition A ω (s₁ ∪ s₂) (fun d => F₁ d + r • F₂ d) := fun d _ => by
    simp only [F₁, F₂, map_add, map_smul, smul_add]
    split_ifs with h1 h2 h2 <;> simp [*, hf₁ d, hf₂ d, smul_comm r]
  have hz : zeroMode (Y i) s f = zeroMode (Y i) s₁ f₁ + r • zeroMode (Y i) s₂ f₂ := by
    rw [zeroMode_congr (Y i) hf hF (by
      simp only [F₁, F₂, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_ite_mem,
        Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, h]),
      ← e s₁ f₁ Finset.subset_union_left, ← e s₂ f₂ Finset.subset_union_right]
    simp only [zeroMode, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
      Finset.smul_sum, F₁, F₂]
  rw [onePointFunction, hz, tsum_congr fun x => onePointTerm_add_smul
    (zeroMode_mapsTo hc (hrep i) hf₁ x) (zeroMode_mapsTo hc (hrep i) hf₂ x) r τ,
    (hsum i s₁ f₁ τ hf₁).tsum_add ((hsum i s₂ f₂ τ hf₂).mul_left r), tsum_mul_left]
  rfl

/-- A linear relation between the one-point functions of the states that are homogeneous for
Zhu's grading holds for every state: these states span. -/
theorem relation_of_zhu (hS : IsModularSMatrix A ω c M Y S) (a : ι → ℂ)
    (ha : ∀ s f (k : ℕ) (τ : ℍ), IsWeightDecomposition A ω s f →
      zhuWeightOperator A.Y ω (∑ d ∈ s, f d) = (k : ℂ) • ∑ d ∈ s, f d →
      ∑ i, a i * onePointFunction c ω (Y i) s f τ = 0) : a = 0 := by
  have hc := hS.1
  let P : V → Prop := fun v => ∀ s f (τ : ℍ), IsWeightDecomposition A ω s f →
    ∑ d ∈ s, f d = v → ∑ i, a i * onePointFunction c ω (Y i) s f τ = 0
  have hlin : ∀ v v' (r : ℂ), P v → P v' → P (v + r • v') := by
    intro v v' r hv hv' s f τ hf he
    obtain ⟨s₁, f₁, hf₁, e₁⟩ := exists_weightDecomposition hc v
    obtain ⟨s₂, f₂, hf₂, e₂⟩ := exists_weightDecomposition hc v'
    have := fun i => onePointFunction_add_smul hS hf hf₁ hf₂ r (by rw [he, e₁, e₂]) i τ
    simp only [this, mul_add, Finset.sum_add_distrib, hv s₁ f₁ τ hf₁ e₁, zero_add,
      mul_left_comm _ r, ← Finset.mul_sum, hv' s₂ f₂ τ hf₂ e₂, mul_zero]
  have hzhu : ∀ v (k : ℕ), zhuWeightOperator A.Y ω v = (k : ℂ) • v → P v :=
    fun v k hv s f τ hf he => ha s f k τ hf (by rw [he]; exact hv)
  let W : Submodule ℂ V :=
    { carrier := {v | P v}
      zero_mem' := hzhu 0 0 (by simp [zhuWeightOperator])
      add_mem' := fun {v v'} hv hv' => by simpa using hlin v v' 1 hv hv'
      smul_mem' := fun r v hv => by
        simpa using hlin 0 v r (hzhu 0 0 (by simp [zhuWeightOperator])) hv }
  -- the span of the eigenvectors of Zhu's operator with eigenvalue below `D`
  let B : ℕ → Submodule ℂ V := fun D =>
    Submodule.span ℂ {u | ∃ e < D, zhuWeightOperator A.Y ω u = (e : ℂ) • u}
  have key : ∀ D : ℕ, ∀ v, virasoroMode A.Y ω 0 v = (D : ℂ) • v → v ∈ B (D + 1) := by
    intro D
    induction D using Nat.strong_induction_on with
    | _ D ih =>
      intro v hv
      have hlow : (⨆ (e : ℕ) (_ : e < D),
          Module.End.eigenspace (virasoroMode A.Y ω 0) (e : ℂ)) ≤ B D := by
        refine iSup₂_le fun e he u hu => ?_
        refine Submodule.span_mono ?_ (ih e he u (Module.End.mem_eigenspace_iff.1 hu))
        rintro x ⟨e', he', hx⟩
        exact ⟨e', by omega, hx⟩
      -- a correction of `r` which makes `v` an eigenvector
      have hcorr : ∀ r ∈ B D, ∃ w ∈ B D, zhuWeightOperator A.Y ω w = (D : ℂ) • w - r := by
        intro r hr
        induction hr using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨e, he, hx⟩ := hx
          refine ⟨((D : ℂ) - e)⁻¹ • x, Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, he, hx⟩),
            ?_⟩
          have hne : ((D : ℂ) - e) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne (by omega))
          rw [zhu_smul, hx, smul_smul, smul_smul, eq_sub_iff_add_eq]
          nth_rw 2 [← one_smul ℂ x]
          rw [← add_smul]
          congr 1
          field_simp
          ring
        | zero => exact ⟨0, zero_mem _, by simp [zhuWeightOperator]⟩
        | add x y _ _ hx hy =>
          obtain ⟨w, hw, e⟩ := hx
          obtain ⟨w', hw', e'⟩ := hy
          refine ⟨w + w', add_mem hw hw', ?_⟩
          rw [zhu_add, e, e', smul_add]
          abel
        | smul r x _ hx =>
          obtain ⟨w, hw, e⟩ := hx
          exact ⟨r • w, Submodule.smul_mem _ r hw, by rw [zhu_smul, e, smul_sub, smul_comm]⟩
      obtain ⟨w, hw, e⟩ := hcorr _ (hlow (zhu_sub_mem hc hv))
      have hvw : zhuWeightOperator A.Y ω (v + w) = (D : ℂ) • (v + w) := by
        rw [zhu_add, e, smul_add]
        abel
      have hmono : B D ≤ B (D + 1) := Submodule.span_mono fun x ⟨e', he', hx⟩ => ⟨e', by omega, hx⟩
      rw [show v = (v + w) - w by abel]
      exact sub_mem (Submodule.subset_span ⟨D, by omega, hvw⟩) (hmono hw)
  refine hS.2.2.2.2.1 a fun s f τ hf => ?_
  have hW : ∑ d ∈ s, f d ∈ W := Submodule.sum_mem W fun d hd =>
    (Submodule.span_le (p := W)).2 (fun u hu => by
      obtain ⟨e, _, hu⟩ := hu
      exact hzhu u e hu) (key d _ (hf d hd))
  exact hW s f τ hf rfl

/-- The S-matrix is unique. -/
theorem unique {S' : Matrix ι ι ℂ} (hS : IsModularSMatrix A ω c M Y S)
    (hS' : IsModularSMatrix A ω c M Y S') : S = S' := by
  have law := hS.2.2.2.2.2
  have law' := hS'.2.2.2.2.2
  ext i j
  have := relation_of_zhu hS (fun j => S i j - S' i j) fun s f k τ hf hk => by
    have h := (law s f k hf hk i τ).symm.trans (law' s f k hf hk i τ)
    have h' := mul_left_cancel₀ (pow_ne_zero k τ.ne_zero) h
    simp only [sub_mul, Finset.sum_sub_distrib, h', sub_self]
  exact sub_eq_zero.1 (congrFun this j)

end General

/-- The coefficient of `L₁` in Zhu's operator is `1/2` and that of `L₂` is `-1/6`. -/
theorem zhuWeightOperator_modeField :
    zhuWeightOperator (modeField 2 ∘ₗ LinearMap.toSpanSingleton ℂ (Module.End ℂ ℂ) 1) 1 1 = 1 / 2 ∧
      zhuWeightOperator (modeField 3 ∘ₗ LinearMap.toSpanSingleton ℂ (Module.End ℂ ℂ) 1) 1 1 =
        -(1 / 6) := by
  constructor
  · rw [zhuWeightOperator, finsum_eq_single _ 0 fun j hj => by
      simp [virasoroMode, ncoeff_modeField, show ((j : ℤ) + 1 + 1 ≠ 2) by omega] ]
    simp [virasoroMode, ncoeff_modeField]
  · rw [zhuWeightOperator, finsum_eq_single _ 1 fun j hj => by
      simp [virasoroMode, ncoeff_modeField, show ((j : ℤ) + 1 + 1 ≠ 3) by omega] ]
    simp [virasoroMode, ncoeff_modeField]
    norm_num

/-- The mode `L₋₁` of a field is the one at the index `0`. -/
theorem isTranslationMode_modeField :
    IsTranslationMode (modeField 0 ∘ₗ LinearMap.toSpanSingleton ℂ (Module.End ℂ ℂ) 1) 1 1 := by
  simp [IsTranslationMode, virasoroMode, ncoeff_modeField]

/-- The modes of `ω` are the Virasoro modes of its field. -/
theorem virasoroMode_eq {V : Type u} [AddCommGroup V] [Module ℂ V]
    (Y : V →ₗ[ℂ] VertexOperator ℂ V) (ω : V) (n : ℤ) :
    CFT.virasoroMode Y ω n = VertexOperator.stressCoeff (Y ω) n :=
  rfl

/-- The conformal vector of a conformal vertex algebra, graded in degrees `≥ 0` with
finite-dimensional pieces, is a conformal state. -/
theorem isConformalState_conformalVector {V : Type u} [AddCommGroup V] [Module ℂ V]
    (A : ConformalVertexAlgebra V)
    (hneg : ∀ n : ℤ, n < 0 → A.grading n = ⊥)
    (hfin : ∀ k : ℕ, FiniteDimensional ℂ
      (Module.End.eigenspace (CFT.virasoroMode A.Y A.conformalVector 0) (k : ℂ)))
    (hvac : A.vacuum ≠ 0) :
    IsConformalState A.toVertexAlgebra A.conformalVector A.centralCharge := by
  refine ⟨fun m n => ?_, A.virasoroMode_neg_one, ?_, hfin, hvac⟩
  · have h := A.lie_virasoroMode m n
    rw [LieRing.of_associative_ring_bracket] at h
    simp only [virasoroMode_eq]
    rw [h]
    split_ifs <;> ring_nf
  · rw [eq_top_iff, ← A.isInternal.submodule_iSup_eq_top, iSup_le_iff]
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · rw [hneg n hn]; exact bot_le
    · refine le_trans (fun v hv => ?_) (le_iSup _ n.toNat)
      rw [Module.End.mem_eigenspace_iff, virasoroMode_eq, A.virasoroMode_zero_apply n v hv]
      congr 1
      exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) (Int.toNat_of_nonneg hn).symm

/-- For the field with `L₀ = 1` on `ℂ`, the zero mode `1` has one-point function `q`. -/
theorem onePointFunction_modeField :
    onePointFunction 0 1 (modeField 1 ∘ₗ LinearMap.toSpanSingleton ℂ (Module.End ℂ ℂ) 1) {2}
      (fun _ => (1 : ℂ)) UpperHalfPlane.I = (Real.exp (-(2 * Real.pi)) : ℝ) := by
  have hL : CFT.virasoroMode (modeField 1 ∘ₗ LinearMap.toSpanSingleton ℂ (Module.End ℂ ℂ) 1) 1 0
      = (1 : Module.End ℂ ℂ) := by simp [CFT.virasoroMode, ncoeff_modeField]
  have hz : zeroMode (modeField 1 ∘ₗ LinearMap.toSpanSingleton ℂ (Module.End ℂ ℂ) 1) {2}
      (fun _ => (1 : ℂ)) = 1 := by
    rw [zeroMode, Finset.sum_singleton, LinearMap.comp_apply, ncoeff_modeField,
      if_pos (by norm_num)]
    simp
  have hterm (x : ℂ) : onePointTerm 0 (1 : Module.End ℂ ℂ) 1 UpperHalfPlane.I x =
      if x = 1 then ((Real.exp (-(2 * Real.pi)) : ℝ) : ℂ) else 0 := by
    have hg : ∀ v ∈ Module.End.eigenspace (1 : Module.End ℂ ℂ) x,
        (1 : Module.End ℂ ℂ) v ∈ Module.End.eigenspace (1 : Module.End ℂ ℂ) x := fun _ hv => hv
    rw [onePointTerm, eigenTrace, dif_pos hg,
      show (1 : Module.End ℂ ℂ).restrict hg = 1 from LinearMap.ext fun v => Subtype.ext rfl,
      LinearMap.trace_one]
    split_ifs with hx
    · subst hx
      rw [show Module.End.eigenspace (1 : Module.End ℂ ℂ) 1 = ⊤ by
        ext v; simp, finrank_top, Module.finrank_self,
        Nat.cast_one, one_mul, Complex.ofReal_exp]
      congr 1
      push_cast [UpperHalfPlane.coe_I]
      linear_combination (2 * (Real.pi : ℂ)) * Complex.I_sq
    · rw [show Module.End.eigenspace (1 : Module.End ℂ ℂ) x = ⊥ by
        rw [Submodule.eq_bot_iff]
        intro v hv
        rw [Module.End.mem_eigenspace_iff, Module.End.one_apply, smul_eq_mul] at hv
        have : (x - 1) * v = 0 := by linear_combination -hv
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hx), finrank_bot, Nat.cast_zero,
        zero_mul]
  rw [onePointFunction, hL, hz, tsum_congr hterm, tsum_ite_eq]

section STransform

/-- The functions `1` and `1/τ` transform in weight `1` by `(0 1; -1 0)`. -/
theorem isSTransform_weight_one :
    IsSTransform 1 ![fun _ : ℍ => (1 : ℂ), fun τ => (τ : ℂ)⁻¹] !![0, 1; -1, 0] := by
  intro i τ
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [UpperHalfPlane.modular_S_smul]
  fin_cases i <;> simp [Fin.sum_univ_two, hτ]

/-- They do not transform by the transposed matrix, nor in weight `0`. -/
theorem not_isSTransform_transpose :
    ¬IsSTransform 1 ![fun _ : ℍ => (1 : ℂ), fun τ => (τ : ℂ)⁻¹] !![0, -1; 1, 0] ∧
      ¬IsSTransform 0 ![fun _ : ℍ => (1 : ℂ), fun τ => (τ : ℂ)⁻¹] !![0, 1; -1, 0] := by
  constructor <;> intro h <;> have := h 0 UpperHalfPlane.I <;>
    simp [Fin.sum_univ_two, Complex.ext_iff] at this <;> norm_num at this

end STransform

section Functions

variable {κ : Type}

/-- Constant commuting fields with `(ab)_(-1) = a_(-1) b_(-1)` obey the Borcherds identity. -/
theorem borcherds_const {R N : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup N] [Module ℂ N]
    (Y : R →ₗ[ℂ] VertexOperator ℂ R) (YN : R →ₗ[ℂ] VertexOperator ℂ N) (g : R → R → R)
    (p : R → N → N) (hY : ∀ a n b, ((Y a)[[n]]) b = if n = -1 then g a b else 0)
    (hYN : ∀ a n x, ((YN a)[[n]]) x = if n = -1 then p a x else 0)
    (hgp : ∀ a b x, p (g a b) x = p a (p b x)) (hcomm : ∀ a b x, p a (p b x) = p b (p a x)) :
    BorcherdsIdentity Y YN := by
  intro a b v m n r
  have p0 : ∀ x, p 0 x = 0 := fun x => by
    have := hYN 0 (-1) x
    simpa using this.symm
  have p0' : ∀ a, p a 0 = 0 := fun a => by
    have := hYN a (-1) 0
    simpa using this.symm
  have hL (j : ℕ) : Ring.choose (m : ℂ) j • ((YN (((Y a)[[r + j]]) b))[[m + n - j]]) v =
      (if (j : ℤ) = -1 - r then (if m + n + r = -2 then Ring.choose (m : ℂ) j else 0) else 0) •
        p a (p b v) := by
    simp only [hY, hYN]
    split_ifs <;> first | omega | simp only [hgp, p0, zero_smul, smul_zero]
  have hR (j : ℕ) : ((-1) ^ j * Ring.choose (r : ℂ) j) •
      (((YN a)[[m + r - j]]) (((YN b)[[n + j]]) v) -
        (-1 : ℂ) ^ r • ((YN b)[[n + r - j]]) (((YN a)[[m + j]]) v)) =
      ((if (j : ℤ) = -1 - n then (if m + n + r = -2 then
          (-1) ^ j * Ring.choose (r : ℂ) j else 0) else 0) +
        (if (j : ℤ) = -1 - m then (if m + n + r = -2 then
          -((-1 : ℂ) ^ r * ((-1) ^ j * Ring.choose (r : ℂ) j)) else 0) else 0)) • p a (p b v) := by
    simp only [hYN]
    split_ifs <;> first | omega | (simp only [hcomm b a, p0']; module) | module
  rw [finsum_congr hL, finsum_congr hR]
  rw [← finsum_smul' ?_, ← finsum_smul' ?_]
  · congr 1
    rw [finsum_add_distrib (ChiralAlgebra.finite_support_ite_natCast_eq _ _)
      (ChiralAlgebra.finite_support_ite_natCast_eq _ _), ChiralAlgebra.finsum_ite_natCast_eq,
      ChiralAlgebra.finsum_ite_natCast_eq, ChiralAlgebra.finsum_ite_natCast_eq]
    have hc := ChiralAlgebra.choose_borcherds_trivial m n r
    by_cases hs : m + n + r = -2
    · have hc := hc hs
      simp only [if_pos hs] at hc ⊢
      split_ifs at hc ⊢ <;> linear_combination hc
    · simp only [if_neg hs, ite_self, add_zero]
  · exact ((ChiralAlgebra.finite_support_ite_natCast_eq _ _).union
      (ChiralAlgebra.finite_support_ite_natCast_eq _ _)).subset (Function.support_add _ _)
  · exact ChiralAlgebra.finite_support_ite_natCast_eq _ _

variable [Fintype κ] [DecidableEq κ]

/-- All Virasoro modes of `ω = 0` vanish. -/
theorem virasoroMode_zero {V : Type u} {N : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup N]
    [Module ℂ N] (Y : V →ₗ[ℂ] VertexOperator ℂ N) (n : ℤ) : virasoroMode Y (0 : V) n = 0 := by
  simp [virasoroMode]

/-- For `T = 0` every vector has weight `0`. -/
theorem eigenspace_zero_zero (N : Type w) [AddCommGroup N] [Module ℂ N] :
    Module.End.eigenspace (0 : Module.End ℂ N) 0 = ⊤ := by
  simp [Module.End.eigenspace_zero]

/-- For `T = 0` there is no eigenvector at a non-zero value. -/
theorem eigenspace_zero_ne (N : Type w) [AddCommGroup N] [Module ℂ N] {h : ℂ} (hh : h ≠ 0) :
    Module.End.eigenspace (0 : Module.End ℂ N) h = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Module.End.mem_eigenspace_iff, LinearMap.zero_apply] at hx
  exact (smul_eq_zero.1 hx.symm).resolve_left hh

omit [DecidableEq κ] in
/-- The algebra of functions has the conformal vector `0`, of central charge `0`. -/
theorem isConformalState_pi [Nonempty κ] : IsConformalState (piAlgebra κ) 0 0 := by
  refine ⟨fun m n => ?_, ?_, ?_, fun k => ?_, fun h => ?_⟩
  · simp [virasoroMode_zero]
  · rw [IsTranslationMode, virasoroMode_zero]; rfl
  · rw [virasoroMode_zero, eq_top_iff]
    refine le_trans (le_of_eq ?_) (le_iSup _ 0)
    rw [Nat.cast_zero, eigenspace_zero_zero]
  · infer_instance
  · simpa [piAlgebra] using congrFun h (Classical.arbitrary κ)

omit [Fintype κ] [DecidableEq κ] in
/-- It is not of central charge `1`. -/
theorem not_isConformalState_pi_one [Nonempty κ] : ¬IsConformalState (piAlgebra κ) 0 1 := by
  intro h
  have h2 := congrArg (fun g : Module.End ℂ (κ → ℂ) => g 1 (Classical.arbitrary κ)) (h.1 2 (-2))
  simp [virasoroMode_zero] at h2

omit [Fintype κ] [DecidableEq κ] in
/-- The evaluations are highest-weight representations. -/
theorem isHighestWeightRep_eval (i : κ) :
    IsHighestWeightRep (piAlgebra κ) 0 (evalField i) := by
  refine ⟨fun n => ?_, ?_, inferInstance, fun N _ => eq_bot_or_eq_top N, fun h => ?_, 0, ?_⟩
  · refine LinearMap.ext fun v => ?_
    rw [ncoeff_evalField_apply]
    split_ifs <;> simp [piAlgebra]
  · exact borcherds_const _ _ (· * ·) (fun a x => a i * x) ncoeff_piField_apply
      (ncoeff_evalField_apply i) (fun a b x => mul_assoc _ _ _) (fun a b x => mul_left_comm _ _ _)
  · infer_instance
  · rw [virasoroMode_zero, eq_top_iff]
    refine le_trans (le_of_eq ?_) (le_iSup _ 0)
    simp

/-- The regular representation of two copies of `ℂ` is reducible, hence no highest-weight
representation in this sense. -/
theorem not_isHighestWeightRep_pi :
    ¬IsHighestWeightRep (piAlgebra (Fin 2)) 0 (piField (Fin 2)) := by
  intro h
  rcases h.2.2.2.1 (LinearMap.ker (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)) (fun a n x hx => by
      simp only [LinearMap.mem_ker, LinearMap.proj_apply] at hx ⊢
      rw [ncoeff_piField_apply]
      split_ifs <;> simp [hx]) with h' | h'
  · have : (![0, 1] : Fin 2 → ℂ) ∈ LinearMap.ker (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
      simp
    rw [h', Submodule.mem_bot] at this
    simpa using congrFun this 1
  · have : (![1, 0] : Fin 2 → ℂ) ∈ LinearMap.ker (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
      simp [h']
    simp at this

/-- An irreducible representation of the functions on `κ` is the evaluation at exactly one point. -/
theorem existsUnique_equiv_eval (N : Type) [AddCommGroup N] [Module ℂ N]
    (YN : (κ → ℂ) →ₗ[ℂ] VertexOperator ℂ N) (h : IsHighestWeightRep (piAlgebra κ) 0 YN) :
    ∃! i, ∃ e : N ≃ₗ[ℂ] ℂ, ∀ (a : κ → ℂ) (n : ℤ) (x : N),
      e (((YN a)[[n]]) x) = ((evalField i a)[[n]]) (e x) := by
  have hnt : Nontrivial N := h.2.2.1
  have hoff (a : κ → ℂ) (n : ℤ) (hn : n ≠ -1) (x : N) : ((YN a)[[n]]) x = 0 := by
    have := ncoeff_translation h a (n + 1) x
    simp [piAlgebra] at this
    refine (smul_eq_zero.1 this.symm).resolve_left fun hc => hn ?_
    have : (n : ℂ) = ((-1 : ℤ) : ℂ) := by push_cast; linear_combination -hc
    exact_mod_cast this
  let P : (κ → ℂ) → Module.End ℂ N := fun a => (YN a)[[-1]]
  have hP1 (x : N) : P 1 x = x := by
    simpa [P, piAlgebra] using LinearMap.congr_fun (h.1 (-1)) x
  have hmul (a b : κ → ℂ) (x : N) : P (a * b) x = P a (P b x) := by
    have hb := h.2.1 a b x 0 (-1) (-1)
    rw [finsum_eq_single _ 0 fun j hj => by
      rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul],
      finsum_eq_single _ 0 fun j hj => by
        rw [hoff b _ (by omega), map_zero, hoff a _ (by omega), map_zero, smul_zero, sub_zero,
          smul_zero] ] at hb
    simpa [P, piAlgebra, ncoeff_piField_apply, hoff a 0 (by omega)] using hb
  have hsum (a : κ → ℂ) : a = ∑ j, a j • (Pi.single j 1 : κ → ℂ) := by
    ext j
    simp [Pi.single_apply]
  obtain ⟨x, hx⟩ := exists_ne (0 : N)
  obtain ⟨i, hi⟩ : ∃ i, P (Pi.single i 1) x ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hx
    rw [← hP1 x]
    simp only [P] at hc ⊢
    rw [hsum 1]
    simp [hc]
  have htop : LinearMap.range (P (Pi.single i 1)) = ⊤ := by
    refine (h.2.2.2.1 _ ?_).resolve_left ?_
    · rintro a n _ ⟨y, rfl⟩
      by_cases hn : n = -1
      · refine ⟨P a y, ?_⟩
        subst hn
        rw [← hmul, mul_comm, hmul]
      · rw [hoff a n hn]; exact zero_mem _
    · intro hb
      exact hi (by simpa [hb] using LinearMap.mem_range_self (P (Pi.single i 1)) x)
  have hid (y : N) : P (Pi.single i 1) y = y := by
    obtain ⟨z, rfl⟩ := LinearMap.range_eq_top.1 htop y
    rw [← hmul, ← Pi.single_mul, one_mul]
  have hact (a : κ → ℂ) (y : N) : P a y = a i • y := by
    calc P a y = P (a * Pi.single i 1) y := by rw [hmul, hid]
      _ = P (a i • Pi.single i 1) y := by
        congr 2
        ext j
        by_cases hj : j = i <;> simp [hj]
      _ = a i • y := by simp [P]; exact congrArg _ (hid y)
  have hline : Submodule.span ℂ {x} = ⊤ := by
    refine (h.2.2.2.1 _ ?_).resolve_left (by simpa using hx)
    intro a n y hy
    by_cases hn : n = -1
    · subst hn
      exact (hact a y).symm ▸ Submodule.smul_mem _ _ hy
    · rw [hoff a n hn]; exact zero_mem _
  refine ⟨i, ⟨((LinearEquiv.toSpanNonzeroSingleton ℂ N x hx).trans
    (LinearEquiv.ofTop _ hline)).symm, fun a n y => ?_⟩, ?_⟩
  · rw [ncoeff_evalField_apply]
    split_ifs with hn
    · subst hn
      rw [show ((YN a)[[-1]]) y = a i • y from hact a y, map_smul, smul_eq_mul]
    · rw [hoff a n hn, map_zero]
  · rintro j ⟨e, he⟩
    by_contra hji
    have h1 := he (Pi.single i 1) (-1) x
    rw [show ((YN (Pi.single i 1))[[-1]]) x = x from hid x, ncoeff_evalField_apply, if_pos rfl,
      Pi.single_eq_of_ne hji, zero_mul] at h1
    exact hx (e.map_eq_zero_iff.1 h1)

omit [Fintype κ] [DecidableEq κ] in
/-- The one-point function at `i`: the value of the weight `0` part, times `q^{-c/24}`. -/
theorem onePointTerm_eval (c : ℂ) (i : κ) (s : Finset ℕ) (f : ℕ → κ → ℂ) (τ : ℍ) (h : ℂ) :
    onePointTerm c (virasoroMode (evalField i) 0 0) (zeroMode (evalField i) s f) τ h =
      if h = 0 then
        (if 0 ∈ s then f 0 i else 0) * Complex.exp (-(2 * Real.pi * Complex.I * τ * (c / 24)))
      else 0 := by
  have hz : zeroMode (evalField i) s f =
      (if 0 ∈ s then f 0 i else 0) • (1 : Module.End ℂ ℂ) := by
    refine LinearMap.ext fun v => ?_
    rw [zeroMode, LinearMap.sum_apply, Finset.sum_congr rfl fun d _ =>
      (ncoeff_evalField_apply i (f d) _ v).trans (if_congr (show (d : ℤ) - 1 = -1 ↔ d = 0 by omega)
        rfl rfl), Finset.sum_ite_eq']
    split_ifs <;> simp
  rw [virasoroMode_zero, hz, onePointTerm]
  generalize (if 0 ∈ s then f 0 i else 0) = a
  have ht : eigenTrace (0 : Module.End ℂ ℂ) (a • 1) h =
      a * Module.finrank ℂ (Module.End.eigenspace (0 : Module.End ℂ ℂ) h) := by
    have hg : ∀ x ∈ Module.End.eigenspace (0 : Module.End ℂ ℂ) h,
        (a • (1 : Module.End ℂ ℂ)) x ∈ Module.End.eigenspace (0 : Module.End ℂ ℂ) h :=
      fun x hx => by simpa using Submodule.smul_mem _ a hx
    rw [eigenTrace, dif_pos hg, show (a • (1 : Module.End ℂ ℂ)).restrict hg = a • 1 from
      LinearMap.ext fun x => Subtype.ext rfl, map_smul, LinearMap.trace_one, smul_eq_mul]
  rw [ht]
  split_ifs with hh
  · subst hh
    rw [eigenspace_zero_zero, finrank_top, Module.finrank_self, Nat.cast_one, mul_one]
    ring_nf
  · rw [eigenspace_zero_ne ℂ hh, finrank_bot, Nat.cast_zero, mul_zero, zero_mul]

omit [Fintype κ] [DecidableEq κ] in
theorem onePointFunction_eval (c : ℂ) (i : κ) (s : Finset ℕ) (f : ℕ → κ → ℂ) (τ : ℍ) :
    onePointFunction c 0 (evalField i) s f τ =
      (if 0 ∈ s then f 0 i else 0) * Complex.exp (-(2 * Real.pi * Complex.I * τ * (c / 24))) := by
  rw [onePointFunction, tsum_congr (onePointTerm_eval c i s f τ), tsum_ite_eq]

omit [Fintype κ] [DecidableEq κ] in
/-- At `τ = i` and `c = 24` the vacuum character of `ℂ` is `e^{2π}`. -/
theorem onePointFunction_eval_I :
    onePointFunction 24 0 (evalField ()) {0} (fun _ => (1 : Unit → ℂ)) UpperHalfPlane.I =
      (Real.exp (2 * Real.pi) : ℝ) := by
  rw [onePointFunction_eval, if_pos (Finset.mem_singleton_self 0), Pi.one_apply, one_mul,
    Complex.ofReal_exp]
  congr 1
  push_cast [UpperHalfPlane.coe_I]
  linear_combination (-2 * (Real.pi : ℂ)) * Complex.I_sq

omit [Fintype κ] [DecidableEq κ] in
/-- Constant states are homogeneous of weight `0`. -/
theorem isWeightDecomposition_const (v : κ → ℂ) :
    IsWeightDecomposition (piAlgebra κ) 0 {0} (fun _ => v) := by
  intro d hd
  rw [Finset.mem_singleton] at hd
  simp [virasoroMode_zero, hd]

/-- The S-matrix of the functions on `κ` is `1`. -/
theorem isModularSMatrix_pi [Nonempty κ] :
    IsModularSMatrix (piAlgebra κ) 0 0 (fun _ : κ => ℂ) evalField 1 := by
  refine ⟨isConformalState_pi, isHighestWeightRep_eval, existsUnique_equiv_eval,
    fun i s f τ _ => ?_, fun a ha => ?_, fun s f k hf hk i τ => ?_⟩
  · exact summable_of_ne_finset_zero (s := {0}) fun h hh => by
      rw [onePointTerm_eval, if_neg (by simpa using hh)]
  · funext i
    have := ha {0} (fun _ => Pi.single i 1) UpperHalfPlane.I (isWeightDecomposition_const _)
    simpa [onePointFunction_eval, Pi.single_apply] using this
  · simp only [onePointFunction_eval, zero_div, mul_zero, neg_zero, Complex.exp_zero, mul_one,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hf0 : ∀ d ∈ s, d ≠ 0 → f d = 0 := fun d hd hd0 => by
        have := hf d hd
        rw [virasoroMode_zero, LinearMap.zero_apply] at this
        exact (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 hd0)
      simp [zhuWeightOperator, virasoroMode_zero] at hk
      by_cases hs : 0 ∈ s
      · rw [Finset.sum_eq_single_of_mem 0 hs hf0] at hk
        simp [(smul_eq_zero.1 hk.symm).resolve_left (Nat.cast_ne_zero.2 hk0)]
      · simp [hs]

/-- No other matrix is an S-matrix of the functions on `κ`. -/
theorem eq_one_of_isModularSMatrix_pi [Nonempty κ] {S : Matrix κ κ ℂ}
    (h : IsModularSMatrix (piAlgebra κ) 0 0 (fun _ : κ => ℂ) evalField S) : S = 1 :=
  unique h isModularSMatrix_pi

/-- The swap of the two labels is no S-matrix. -/
theorem not_isModularSMatrix_swap :
    ¬IsModularSMatrix (piAlgebra (Fin 2)) 0 0 (fun _ : Fin 2 => ℂ) evalField !![0, 1; 1, 0] := by
  intro h
  simpa using congrFun (congrFun (eq_one_of_isModularSMatrix_pi h) 0) 0

/-- A list which leaves out one of the two representations has no S-matrix. -/
theorem not_isModularSMatrix_missing (S : Matrix (Fin 1) (Fin 1) ℂ) :
    ¬IsModularSMatrix (piAlgebra (Fin 2)) 0 0 (fun _ : Fin 1 => ℂ)
      (fun _ => evalField (0 : Fin 2)) S := by
  intro h
  obtain ⟨i, ⟨e, he⟩, -⟩ := h.2.2.1 ℂ (evalField (1 : Fin 2)) (isHighestWeightRep_eval 1)
  have h1 := he (Pi.single 1 1) (-1) 1
  simp [ncoeff_evalField_apply] at h1

/-- The empty list has no S-matrix. -/
theorem not_isModularSMatrix_empty :
    ¬IsModularSMatrix (piAlgebra Unit) 0 0 (fun _ : Empty => ℂ)
      (fun i => i.elim) (1 : Matrix Empty Empty ℂ) := by
  intro h
  obtain ⟨i, -⟩ := h.2.2.1 ℂ (evalField ()) (isHighestWeightRep_eval ())
  exact i.elim

omit [Fintype κ] [DecidableEq κ] in
/-- The zero algebra has no vacuum state, so no matrix, not even the empty one, is its
S-matrix. -/
theorem not_isModularSMatrix_pi_empty :
    ¬IsModularSMatrix (piAlgebra Empty) 0 0 (fun _ : Empty => ℂ) evalField
      (1 : Matrix Empty Empty ℂ) := fun h =>
  h.1.2.2.2.2 (funext fun e => e.elim)

/-- For the trivial theory `ℂ` the character of the vacuum representation is the constant `1`
and its S-matrix the number `1`. -/
theorem character_trivialTheory (τ : ℍ) :
    IsModularSMatrix (piAlgebra Unit) 0 0 (fun _ : Unit => ℂ) evalField 1 ∧
      ∑' h : ℂ, (Module.finrank ℂ (Module.End.eigenspace
        (virasoroMode (evalField ()) (0 : Unit → ℂ) 0) h) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * τ * (h - 0 / 24)) = 1 := by
  refine ⟨isModularSMatrix_pi, ?_⟩
  rw [← onePointFunction_vacuum (isHighestWeightRep_eval ()) τ,
    onePointFunction_eval, if_pos (Finset.mem_singleton_self 0)]
  simp [piAlgebra]

/-- A representation in this sense is a representation of the chiral algebra, if there is one. -/
theorem isRepresentation_of_isHighestWeightRep {V : Type u} [AddCommGroup V] [Module ℂ V]
    (A : ChiralAlgebra V) {N : Type w} [AddCommGroup N] [Module ℂ N]
    {YN : V →ₗ[ℂ] VertexOperator ℂ N}
    (h : IsHighestWeightRep A.toVertexAlgebra A.conformalVector YN) : A.IsRepresentation YN :=
  ⟨h.1, h.2.1⟩

/-- A list with a representation twice has no S-matrix. -/
theorem not_isModularSMatrix_twice (S : Matrix (Fin 2) (Fin 2) ℂ) :
    ¬IsModularSMatrix (piAlgebra Unit) 0 0 (fun _ : Fin 2 => ℂ)
      (fun _ => evalField ()) S := by
  intro h
  have := h.2.2.1 ℂ (evalField ()) (isHighestWeightRep_eval ())
  exact Fin.zero_ne_one (this.unique ⟨LinearEquiv.refl ℂ ℂ, fun _ _ _ => rfl⟩
    ⟨LinearEquiv.refl ℂ ℂ, fun _ _ _ => rfl⟩)

end Functions

end CFT.ModularSMatrixSanity

end
