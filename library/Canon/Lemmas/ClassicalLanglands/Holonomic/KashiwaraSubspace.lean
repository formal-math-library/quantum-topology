/-
Kashiwara's equivalence for operators of the Weyl algebra.
-/
import Canon.Lemmas.ClassicalLanglands.Holonomic.Inequality
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Kashiwara's equivalence for a coordinate subspace

Let commuting operators `x_i` and commuting operators `∂_i` on a vector space over a field of
characteristic zero satisfy `[∂_i, x_j] = δ i j`, and let every vector be killed by a power of
each `x_i`.  Then the space is the free `k[∂]`-module on the common kernel `M₀` of the `x_i`.

The coordinates may be any `c` of the coordinates of a larger space: operators that commute with
all these `x_i` keep `M₀`, so this is the statement that modules supported on the coordinate
subspace `x_1 = ⋯ = x_c = 0` are the modules on that subspace.

## Main results

* `WeylAction.IsTorsionX.derivationEquiv`: the module is `M₀[∂]`.
* `WeylAction.IsTorsionX.extend`, `WeylAction.IsTorsionX.intertwiner_ext`: a linear map between
  common kernels has exactly one extension commuting with all `x_i` and `∂_i`.
* `WeylAction.IsTorsionX.eq_derivationSpan`, `WeylAction.IsTorsionX.derivationSpan_inf_kernelX`:
  invariant subspaces correspond to subspaces of `M₀`.
* `WeylAction.model`: every space arises as such a kernel.
-/

noncomputable section

namespace WeylAction

variable {k : Type*} [Field k] {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
  (W : WeylAction k n M)

/-- The vectors killed by all the coordinates. -/
def kernelX : Submodule k M := ⨅ i, LinearMap.ker (W.X i)

theorem mem_kernelX {m : M} : m ∈ W.kernelX ↔ ∀ i, W.X i m = 0 := by
  simp [kernelX]

/-- The vectors killed by all products of `p + 1` coordinates. -/
def torsionLE : ℕ → Submodule k M
  | 0 => W.kernelX
  | p + 1 => ⨅ i, (torsionLE p).comap (W.X i)

@[simp]
theorem torsionLE_zero : W.torsionLE 0 = W.kernelX := rfl

theorem mem_torsionLE_succ {p : ℕ} {m : M} :
    m ∈ W.torsionLE (p + 1) ↔ ∀ i, W.X i m ∈ W.torsionLE p := by
  simp [torsionLE]

/-- Every vector is killed by a power of every coordinate. -/
def IsTorsionX : Prop := ∀ m i, ∃ p : ℕ, (W.X i ^ p) m = 0

theorem mem_torsionLE_of_sum_le : ∀ (s : ℕ) (p : Fin n → ℕ) {m : M}, ∑ i, p i ≤ s →
    (∀ i, (W.X i ^ p i) m = 0) → m ∈ W.torsionLE s := by
  intro s
  induction s with
  | zero =>
    intro p m hp hm
    refine W.mem_kernelX.2 fun i => ?_
    have hi : p i = 0 :=
      Nat.le_zero.1 ((Finset.single_le_sum (fun j _ => (p j).zero_le) (Finset.mem_univ i)).trans hp)
    have h := hm i
    rw [hi, pow_zero, Module.End.one_apply] at h
    rw [h, map_zero]
  | succ s ih =>
    intro p m hp hm
    refine W.mem_torsionLE_succ.2 fun j => ?_
    rcases hj : p j with _ | q
    · have h := hm j
      rw [hj, pow_zero, Module.End.one_apply] at h
      rw [h, map_zero]
      exact zero_mem _
    refine ih (Function.update p j q) ?_ fun i => ?_
    · rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, Finset.erase_eq] at hp
      omega
    · rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self, ← Module.End.mul_apply, ← pow_succ, ← hj]
        exact hm i
      · rw [Function.update_of_ne hij, ← Module.End.mul_apply,
          ((W.commute_X i j).pow_left (p i)).eq, Module.End.mul_apply, hm i, map_zero]

theorem IsTorsionX.exists_mem_torsionLE {W : WeylAction k n M} (h : W.IsTorsionX) (m : M) :
    ∃ p, m ∈ W.torsionLE p :=
  ⟨_, W.mem_torsionLE_of_sum_le _ _ le_rfl fun i => (h m i).choose_spec⟩

theorem D_X_apply_of_ne {i j : Fin n} (h : i ≠ j) (m : M) :
    W.D i (W.X j m) = W.X j (W.D i m) := by
  have hc := LinearMap.congr_fun (W.commutator i j) m
  rwa [if_neg h, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at hc

theorem D_X_apply_self (i : Fin n) (m : M) : W.D i (W.X i m) = W.X i (W.D i m) + m := by
  have hc := LinearMap.congr_fun (W.commutator i i) m
  rw [if_pos rfl, LinearMap.sub_apply, Module.End.one_apply, sub_eq_iff_eq_add] at hc
  exact hc.trans (add_comm _ _)

/-- The operator `∑ ∂_i x_i`. -/
def euler : Module.End k M := ∑ i, W.D i * W.X i

theorem euler_eq_zero_of_mem {m : M} (hm : m ∈ W.kernelX) : W.euler m = 0 := by
  simp [euler, Module.End.mul_apply, W.mem_kernelX.1 hm]

theorem X_euler (j : Fin n) (m : M) : W.X j (W.euler m) = W.euler (W.X j m) - W.X j m := by
  simp only [euler, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
  rw [eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i => W.D i (W.X i (W.X j m))) (Finset.mem_univ j),
    W.D_X_apply_self j (W.X j m), add_right_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← W.D_X_apply_of_ne (Finset.ne_of_mem_erase hi),
    ← Module.End.mul_apply (W.X j) (W.X i), (W.commute_X j i).eq, Module.End.mul_apply]

/-- Adding a multiple to the operator `∑ ∂_i x_i` lowers the order of torsion. -/
theorem euler_add_mem_torsionLE : ∀ (p : ℕ) {m : M}, m ∈ W.torsionLE (p + 1) →
    W.euler m + ((p + 1 : ℕ) : k) • m ∈ W.torsionLE p := by
  intro p
  induction p with
  | zero =>
    intro m hm
    refine W.mem_kernelX.2 fun j => ?_
    simp [map_add, X_euler, W.euler_eq_zero_of_mem (W.mem_torsionLE_succ.1 hm j)]
  | succ p ih =>
    intro m hm
    refine W.mem_torsionLE_succ.2 fun j => ?_
    have h := ih (W.mem_torsionLE_succ.1 hm j)
    convert h using 1
    rw [map_add, map_smul, X_euler, Nat.cast_succ (p + 1), add_smul, one_smul]
    abel

/-- The subspace spanned by all `g(∂) u` with `u` in `S`. -/
def derivationSpan (S : Submodule k M) : Submodule k M :=
  ⨆ g : MvPolynomial (Fin n) k, S.map (W.dPoly g)

theorem le_derivationSpan (S : Submodule k M) : S ≤ W.derivationSpan S := fun m hm =>
  Submodule.mem_iSup_of_mem 1 ⟨m, hm, by simp⟩

theorem D_mem_derivationSpan {S : Submodule k M} (i : Fin n) {m : M}
    (hm : m ∈ W.derivationSpan S) : W.D i m ∈ W.derivationSpan S := by
  induction hm using Submodule.iSup_induction' with
  | mem g x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.mem_iSup_of_mem (MvPolynomial.X i * g)
      ⟨u, hu, by rw [map_mul, dPoly_X, Module.End.mul_apply]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

theorem IsInvariant.dPoly_mem {W : WeylAction k n M} {N : Submodule k M} (hN : W.IsInvariant N)
    (g : MvPolynomial (Fin n) k) : ∀ m ∈ N, W.dPoly g m ∈ N := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    intro m hm
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
    exact N.smul_mem a hm
  | add p q hp hq =>
    intro m hm
    rw [map_add, LinearMap.add_apply]
    exact add_mem (hp m hm) (hq m hm)
  | mul_X p j hp =>
    intro m hm
    rw [map_mul, dPoly_X, Module.End.mul_apply]
    exact hp _ (hN.D_mem j m hm)

theorem IsInvariant.euler_mem {W : WeylAction k n M} {N : Submodule k M} (hN : W.IsInvariant N)
    {m : M} (hm : m ∈ N) : W.euler m ∈ N := by
  rw [euler, LinearMap.sum_apply]
  exact sum_mem fun i _ => hN.D_mem i _ (hN.X_mem i m hm)

theorem mem_derivationSpan_of_mem_torsionLE [CharZero k] {N : Submodule k M}
    (hN : W.IsInvariant N) : ∀ (p : ℕ) {m : M}, m ∈ N → m ∈ W.torsionLE p →
    m ∈ W.derivationSpan (N ⊓ W.kernelX) := by
  intro p
  induction p with
  | zero => exact fun hm hm' => W.le_derivationSpan _ ⟨hm, hm'⟩
  | succ p ih =>
    intro m hm hm'
    have h1 := ih (add_mem (hN.euler_mem hm) (N.smul_mem _ hm)) (W.euler_add_mem_torsionLE p hm')
    have h2 : W.euler m ∈ W.derivationSpan (N ⊓ W.kernelX) := by
      rw [euler, LinearMap.sum_apply]
      exact sum_mem fun i _ =>
        W.D_mem_derivationSpan i (ih (hN.X_mem i m hm) (W.mem_torsionLE_succ.1 hm' i))
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 p.succ_ne_zero)).1
      ((Submodule.add_mem_iff_right _ h2).1 h1)

theorem derivationSpan_le {N S : Submodule k M} (hN : W.IsInvariant N) (hS : S ≤ N) :
    W.derivationSpan S ≤ N :=
  iSup_le fun g => Submodule.map_le_iff_le_comap.2 fun m hm => hN.dPoly_mem g m (hS hm)

variable (k n) in
/-- The action on `V[ξ]`, in which `∂_i` multiplies by `ξ_i` and `x_i` is `-∂/∂ξ_i`. -/
def model (V : Type*) [AddCommGroup V] [Module k V] :
    WeylAction k n ((Fin n →₀ ℕ) →₀ V) where
  X i := Finsupp.lsum k fun a => -(a i : k) • Finsupp.lsingle (a - Finsupp.single i 1)
  D i := Finsupp.lmapDomain V k (· + Finsupp.single i 1)
  commute_X i j := by
    refine Finsupp.lhom_ext fun a v => ?_
    simp only [Module.End.mul_apply, Finsupp.lsum_single, LinearMap.smul_apply,
      Finsupp.lsingle_apply, map_smul, smul_smul, Finsupp.smul_single]
    rcases eq_or_ne i j with rfl | h
    · rfl
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h.symm,
        tsub_zero, tsub_right_comm, mul_comm (-(a j : k))]
  commute_D i j := by
    refine Finsupp.lhom_ext fun a v => ?_
    simp [Module.End.mul_apply, add_right_comm]
  commutator i j := by
    refine Finsupp.lhom_ext fun a v => ?_
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Finsupp.lsum_single,
      LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, map_smul, Finsupp.add_apply]
    rcases eq_or_ne i j with rfl | h
    · rw [if_pos rfl, Module.End.one_apply, Finsupp.single_eq_same, add_tsub_cancel_right]
      rcases Nat.eq_zero_or_pos (a i) with h0 | h0
      · simp [h0]
      · rw [Finsupp.sub_add_single_one_cancel h0.ne', ← sub_smul]
        push_cast
        simp
    · rw [if_neg h, Finsupp.single_eq_of_ne h.symm, add_zero, LinearMap.zero_apply]
      rcases Nat.eq_zero_or_pos (a j) with h0 | h0
      · simp [h0]
      · rw [tsub_add_eq_add_tsub (Finsupp.single_le_iff.2 h0), sub_self]

variable {V : Type*} [AddCommGroup V] [Module k V]

theorem model_X_single (i : Fin n) (a : Fin n →₀ ℕ) (v : V) :
    (model k n V).X i (Finsupp.single a v) =
      Finsupp.single (a - Finsupp.single i 1) (-(a i : k) • v) := by
  simp [model]

theorem model_D_single (i : Fin n) (a : Fin n →₀ ℕ) (v : V) :
    (model k n V).D i (Finsupp.single a v) = Finsupp.single (a + Finsupp.single i 1) v := by
  simp [model]

theorem model_X_apply (i : Fin n) (v : (Fin n →₀ ℕ) →₀ V) (b : Fin n →₀ ℕ) :
    (model k n V).X i v b = -((b i + 1 : ℕ) : k) • v (b + Finsupp.single i 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, smul_add]
  | single a u =>
    rw [model_X_single]
    rcases eq_or_ne a (b + Finsupp.single i 1) with rfl | h
    · simp
    · rw [Finsupp.single_eq_of_ne h.symm, smul_zero]
      rcases Nat.eq_zero_or_pos (a i) with h0 | h0
      · simp [h0]
      · exact Finsupp.single_eq_of_ne fun hb =>
          h (by rw [hb, Finsupp.sub_add_single_one_cancel h0.ne'])

/-- In characteristic zero a vector of `V[ξ]` killed by all coordinates is constant. -/
theorem eq_single_of_model_X_eq_zero [CharZero k] {v : (Fin n →₀ ℕ) →₀ V}
    (h : ∀ i, (model k n V).X i v = 0) : v = Finsupp.single 0 (v 0) := by
  ext a
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hcon
    exact ha (Finsupp.ext hcon)
  rw [Finsupp.single_eq_of_ne ha]
  have h' := model_X_apply (k := k) i v (a - Finsupp.single i 1)
  rw [h i, Finsupp.zero_apply, Finsupp.sub_add_single_one_cancel hi] at h'
  exact (smul_eq_zero.1 h'.symm).resolve_left (neg_ne_zero.2 (Nat.cast_ne_zero.2 (by omega)))

theorem kernelX_model [CharZero k] :
    (model k n V).kernelX = LinearMap.range (Finsupp.lsingle (R := k) (M := V)
      (0 : Fin n →₀ ℕ)) := by
  refine le_antisymm (fun v hv => LinearMap.mem_range.2 ⟨v 0, ?_⟩) ?_
  · exact (eq_single_of_model_X_eq_zero ((model k n V).mem_kernelX.1 hv)).symm
  · rintro _ ⟨u, rfl⟩
    exact (model k n V).mem_kernelX.2 fun i => by simp [model]

/-- The map `M₀[∂] → M`. -/
def derivationMap : ((Fin n →₀ ℕ) →₀ W.kernelX) →ₗ[k] M :=
  Finsupp.lsum k fun a => W.dPoly (MvPolynomial.monomial a 1) ∘ₗ W.kernelX.subtype

@[simp]
theorem derivationMap_single (a : Fin n →₀ ℕ) (u : W.kernelX) :
    W.derivationMap (Finsupp.single a u) = W.dPoly (MvPolynomial.monomial a 1) u := by
  simp [derivationMap]

theorem X_dPoly_apply {m : M} (hm : m ∈ W.kernelX) (i : Fin n) (g : MvPolynomial (Fin n) k) :
    W.X i (W.dPoly g m) = -W.dPoly (MvPolynomial.pderiv i g) m := by
  have h := LinearMap.congr_fun (W.dPoly_commutator_X i g) m
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, W.mem_kernelX.1 hm i,
    map_zero, zero_sub] at h
  rw [← h, neg_neg]

theorem D_derivationMap (i : Fin n) (v : (Fin n →₀ ℕ) →₀ W.kernelX) :
    W.derivationMap ((model k n W.kernelX).D i v) = W.D i (W.derivationMap v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single a u =>
    rw [model_D_single, derivationMap_single, derivationMap_single, ← dPoly_X,
      ← Module.End.mul_apply, ← map_mul, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
      add_comm]

theorem X_derivationMap (i : Fin n) (v : (Fin n →₀ ℕ) →₀ W.kernelX) :
    W.derivationMap ((model k n W.kernelX).X i v) = W.X i (W.derivationMap v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single a u =>
    rw [model_X_single, derivationMap_single, derivationMap_single, X_dPoly_apply _ u.2,
      MvPolynomial.pderiv_monomial, one_mul, Submodule.coe_smul, map_smul, neg_smul,
      ← LinearMap.smul_apply, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem derivationMap_injective [CharZero k] : Function.Injective W.derivationMap := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  suffices ∀ (d : ℕ) (v : (Fin n →₀ ℕ) →₀ W.kernelX), (∀ a ∈ v.support, a.degree ≤ d) →
      W.derivationMap v = 0 → v = 0 from fun v hv =>
    this (v.support.sup Finsupp.degree) v (fun a ha => Finset.le_sup ha) (LinearMap.mem_ker.1 hv)
  intro d
  induction d with
  | zero =>
    intro v hd hv
    have h : v = Finsupp.single 0 (v 0) := by
      ext1 a
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · rw [Finsupp.single_eq_of_ne ha, ← Finsupp.notMem_support_iff]
        exact fun hs => ha ((Finsupp.degree_eq_zero_iff a).1 (Nat.le_zero.1 (hd a hs)))
    rw [h, derivationMap_single, MvPolynomial.monomial_zero', map_one, map_one,
      Module.End.one_apply] at hv
    rw [h, Subtype.ext (a1 := v 0) (a2 := 0) hv, Finsupp.single_zero]
  | succ d ih =>
    intro v hd hv
    have h := eq_single_of_model_X_eq_zero (v := v) fun i => by
      refine ih _ (fun a ha => ?_) (by rw [X_derivationMap, hv, map_zero])
      rw [Finsupp.mem_support_iff, model_X_apply] at ha
      have := hd _ (Finsupp.mem_support_iff.2 (right_ne_zero_of_smul ha))
      rw [map_add, Finsupp.degree_single] at this
      omega
    rw [h, derivationMap_single, MvPolynomial.monomial_zero', map_one, map_one,
      Module.End.one_apply] at hv
    rw [h, Subtype.ext (a1 := v 0) (a2 := 0) hv, Finsupp.single_zero]

variable {W}

/-- An invariant subspace is spanned over `k[∂]` by its part in the common kernel. -/
theorem IsTorsionX.eq_derivationSpan [CharZero k] (h : W.IsTorsionX) {N : Submodule k M}
    (hN : W.IsInvariant N) : W.derivationSpan (N ⊓ W.kernelX) = N := by
  refine le_antisymm (W.derivationSpan_le hN inf_le_left) fun m hm => ?_
  obtain ⟨p, hp⟩ := h.exists_mem_torsionLE m
  exact W.mem_derivationSpan_of_mem_torsionLE hN p hm hp

theorem map_derivationMap_supported (S : Submodule k W.kernelX) (g : MvPolynomial (Fin n) k)
    (u : W.kernelX) (hu : u ∈ S) :
    ∃ v : (Fin n →₀ ℕ) →₀ W.kernelX, (∀ a, v a ∈ S) ∧ W.derivationMap v = W.dPoly g u := by
  classical
  refine ⟨∑ a ∈ g.support, Finsupp.single a (MvPolynomial.coeff a g • u), fun b => ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    refine sum_mem fun a _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    exacts [S.smul_mem _ hu, zero_mem _]
  · rw [map_sum]
    conv_rhs => rw [g.as_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [derivationMap_single, Submodule.coe_smul, map_smul, ← LinearMap.smul_apply, ← map_smul,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem IsTorsionX.derivationMap_surjective [CharZero k] (h : W.IsTorsionX) :
    Function.Surjective W.derivationMap := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← h.eq_derivationSpan (N := ⊤) ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩, top_inf_eq]
  refine iSup_le fun g => ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, -, hv⟩ := map_derivationMap_supported ⊤ g ⟨u, hu⟩ trivial
  exact ⟨v, hv⟩

/-- **Kashiwara's equivalence**: a module killed by powers of the coordinates is `M₀[∂]`. -/
def IsTorsionX.derivationEquiv [CharZero k] (h : W.IsTorsionX) :
    ((Fin n →₀ ℕ) →₀ W.kernelX) ≃ₗ[k] M :=
  LinearEquiv.ofBijective W.derivationMap ⟨W.derivationMap_injective, h.derivationMap_surjective⟩

@[simp]
theorem IsTorsionX.derivationEquiv_apply [CharZero k] (h : W.IsTorsionX)
    (v : (Fin n →₀ ℕ) →₀ W.kernelX) : h.derivationEquiv v = W.derivationMap v := rfl

/-- A subspace of the common kernel is recovered from the invariant subspace that it spans. -/
theorem derivationSpan_inf_kernelX [CharZero k] (W : WeylAction k n M) (S : Submodule k M)
    (hS : S ≤ W.kernelX) : W.derivationSpan S ⊓ W.kernelX = S := by
  refine le_antisymm ?_ (le_inf (W.le_derivationSpan S) hS)
  rintro m ⟨hm, hm'⟩
  have key : ∀ m ∈ W.derivationSpan S, ∃ v : (Fin n →₀ ℕ) →₀ W.kernelX,
      (∀ a, (v a : M) ∈ S) ∧ W.derivationMap v = m := fun m hm => by
    induction hm using Submodule.iSup_induction' with
    | mem g x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      exact map_derivationMap_supported (S.comap W.kernelX.subtype) g ⟨u, hS hu⟩ hu
    | zero => exact ⟨0, fun _ => by simp, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨v', hv', rfl⟩ := hy
      exact ⟨v + v', fun a => by simpa using add_mem (hv a) (hv' a), map_add _ _ _⟩
  obtain ⟨v, hv, rfl⟩ := key m hm
  have h := eq_single_of_model_X_eq_zero (v := v) fun i => W.derivationMap_injective <| by
    rw [X_derivationMap, W.mem_kernelX.1 hm' i, map_zero]
  rw [h, derivationMap_single, MvPolynomial.monomial_zero', map_one, map_one, Module.End.one_apply]
  exact hv 0

variable {M' : Type*} [AddCommGroup M'] [Module k M'] {W' : WeylAction k n M'}

/-- A linear map commuting with the coordinates and derivations is fixed by its values on the
common kernel of the coordinates. -/
theorem IsTorsionX.intertwiner_ext [CharZero k] (h : W.IsTorsionX) {φ ψ : M →ₗ[k] M'}
    (hφ : ∀ i m, φ (W.D i m) = W'.D i (φ m)) (hψ : ∀ i m, ψ (W.D i m) = W'.D i (ψ m))
    (he : ∀ m ∈ W.kernelX, φ m = ψ m) : φ = ψ := by
  have hcomm : ∀ (χ : M →ₗ[k] M'), (∀ i m, χ (W.D i m) = W'.D i (χ m)) →
      ∀ (g : MvPolynomial (Fin n) k) m, χ (W.dPoly g m) = W'.dPoly g (χ m) := by
    intro χ hχ g
    induction g using MvPolynomial.induction_on with
    | C a => intro m; simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => intro m; simp [map_add, hp, hq]
    | mul_X p j hp => intro m; simp [map_mul, Module.End.mul_apply, hp, hχ]
  refine LinearMap.ext fun m => ?_
  obtain ⟨v, rfl⟩ := h.derivationMap_surjective m
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single a u => rw [derivationMap_single, hcomm φ hφ, hcomm ψ hψ, he u u.2]

/-- The extension to the modules of a linear map of the common kernels. -/
def IsTorsionX.extend [CharZero k] (h : W.IsTorsionX) (f : W.kernelX →ₗ[k] W'.kernelX) :
    M →ₗ[k] M' :=
  W'.derivationMap ∘ₗ Finsupp.mapRange.linearMap f ∘ₗ h.derivationEquiv.symm.toLinearMap

theorem IsTorsionX.extend_derivationMap [CharZero k] (h : W.IsTorsionX)
    (f : W.kernelX →ₗ[k] W'.kernelX) (v : (Fin n →₀ ℕ) →₀ W.kernelX) :
    h.extend f (W.derivationMap v) = W'.derivationMap (Finsupp.mapRange.linearMap f v) := by
  rw [← h.derivationEquiv_apply, extend, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem IsTorsionX.extend_apply_kernelX [CharZero k] (h : W.IsTorsionX)
    (f : W.kernelX →ₗ[k] W'.kernelX) (u : W.kernelX) : h.extend f (u : M) = f u := by
  simpa [MvPolynomial.monomial_zero'] using h.extend_derivationMap f (Finsupp.single 0 u)

theorem IsTorsionX.extend_D [CharZero k] (h : W.IsTorsionX) (f : W.kernelX →ₗ[k] W'.kernelX)
    (i : Fin n) (m : M) : h.extend f (W.D i m) = W'.D i (h.extend f m) := by
  obtain ⟨v, rfl⟩ := h.derivationMap_surjective m
  rw [← D_derivationMap, h.extend_derivationMap, h.extend_derivationMap, ← D_derivationMap]
  congr 1
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single a u => simp [model_D_single]

theorem IsTorsionX.extend_X [CharZero k] (h : W.IsTorsionX) (f : W.kernelX →ₗ[k] W'.kernelX)
    (i : Fin n) (m : M) : h.extend f (W.X i m) = W'.X i (h.extend f m) := by
  obtain ⟨v, rfl⟩ := h.derivationMap_surjective m
  rw [← X_derivationMap, h.extend_derivationMap, h.extend_derivationMap, ← X_derivationMap]
  congr 1
  ext1 b
  simp [model_X_apply]

end WeylAction
