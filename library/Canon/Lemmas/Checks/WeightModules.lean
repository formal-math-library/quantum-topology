/-
Weight modules of the quantum group of a reductive group away from roots of unity.
-/
import Canon.Lemmas.QuantumGroup.FrobeniusDividedPowers
import Canon.Lemmas.QuantumGroup.SquareSwitch
import Canon.QuantumGroup.LusztigRep

/-!
# Weight modules away from roots of unity

Over an integral domain, at a parameter `q` that is not a root of unity, the eigenvalues of the
`K_μ` on the graded pieces of a torsion-free module decide the rest of the action: a graded module
on which `K_μ` multiplies the piece of degree `x` by `q ^ ⟨x, μ⟩`, and of which each vector is
killed by almost all divided powers, is an object of `Rep_q(G)`.  At a root of unity the `K_μ` no
longer tell the pieces apart.

## Main definitions

* `Checks.WeightModules.ofGraded`: the object of `Rep_q(G)`.

## Main results

* `Checks.WeightModules.mem_weight_of_forall_K_apply`: the pieces are the eigenspaces of the `K_μ`.
* `Checks.WeightModules.exists_lusztigRep_iff`: the objects of `Rep_q(G)` are these modules.
* `Checks.WeightModules.kBinomial_apply`, `Checks.WeightModules.E_apply_mem`,
  `Checks.WeightModules.F_apply_mem`: the remaining conditions of `QuantumGroup.LusztigRep`.
-/

open QuantumGroup

universe u

namespace Checks.WeightModules

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] [IsDomain k]
  {q : kˣ} (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) {V : Type u} [AddCommGroup V] [Module k V]
  [Module.IsTorsionFree k V]
  (ρ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k V) {weight : Λ → Submodule k V}

include hq

omit [IsDomain k] in
/-- At a power of `q` neither `q ^ d - q ^ (-d)` nor a quantum integer other than `[0]` vanishes. -/
theorem qInt_pow_ne_zero {d : ℕ} (hd : d ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    ((q ^ d : kˣ) : k) - ((q ^ d)⁻¹ : kˣ) ≠ 0 ∧ qInt (q ^ d) n ≠ 0 := by
  have h (m : ℤ) (hm : m ≠ 0) : (((q ^ d) ^ m : kˣ) : k) - ((q ^ d) ^ (-m) : kˣ) ≠ 0 := fun h0 => by
    have h1 : q ^ ((d : ℤ) * (2 * m)) = 1 := by
      rw [zpow_mul, zpow_natCast, two_mul, zpow_add]
      nth_rewrite 1 [Units.ext (sub_eq_zero.1 h0)]
      rw [← zpow_add, neg_add_cancel, zpow_zero]
    have := hq _ h1
    simp [hd, hm] at this
  refine ⟨by simpa using h 1 one_ne_zero, fun h0 => h n hn ?_⟩
  rw [← sub_inv_mul_qInt, h0, mul_zero]

/-- The binomial elements act on a common eigenvector of the `K_μ` through the weight. -/
theorem kBinomial_apply {x : Λ} {v : V} (hv : ∀ μ : Λ →+ ℤ,
      ρ (RestrictedUq.K G.latticeDatum k q μ) v = ((q ^ μ x : kˣ) : k) • v)
    (i : I) (c : ℤ) (t : ℕ) : ρ (RestrictedUq.kBinomial G.latticeDatum k q i c t) v =
      qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • v := by
  set p := q ^ G.cartan.d i with hp
  set m := G.coroot i x with hm
  have hd := (G.cartan.d_pos i).ne'
  have hroot : ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i)) v =
      ((p ^ m : kˣ) : k) • v := by
    rw [hv, G.latticeDatum_root, AddMonoidHom.smul_apply, smul_eq_mul, hp, ← zpow_natCast,
      ← zpow_mul]
  have hroot' : ρ (RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i)) v =
      ((p ^ (-m) : kˣ) : k) • v := by
    rw [hv, G.latticeDatum_root, AddMonoidHom.neg_apply, AddMonoidHom.smul_apply, smul_eq_mul, hp,
      ← zpow_natCast, ← zpow_mul, mul_neg]
  have h1 (c : ℤ) : ρ (RestrictedUq.kBinomial G.latticeDatum k q i c 1) v = qInt p (m + c) • v := by
    have h := congrArg (fun a => ρ a v)
      (RestrictedUq.sub_inv_smul_kBinomial_one G.latticeDatum k q i c)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hroot, hroot',
      smul_smul, ← sub_smul, ← Units.val_mul, ← hp, ← zpow_add] at h
    refine smul_right_injective V (qInt_pow_ne_zero hq hd one_ne_zero).1 (h.trans ?_)
    dsimp only
    rw [smul_smul, sub_inv_mul_qInt, neg_add, add_comm m c, add_comm (-m)]
  have h2 (t : ℕ) : qBinomial p (t + 1) t = qInt p ((t : ℤ) + 1) := by
    have h := qInt_mul_qBinomial_succ p (t + 1) t
    rw [qBinomial_self, mul_one, Nat.cast_succ, add_sub_cancel_left, qInt_one, one_mul] at h
    exact h.symm
  induction t generalizing c with
  | zero => rw [RestrictedUq.kBinomial_zero, map_one, qBinomialInt_zero_right, one_smul,
      Module.End.one_apply]
  | succ t ih =>
    have h := congrArg (fun a => ρ a v)
      (RestrictedUq.kBinomial_mul_kBinomial G.latticeDatum k q i c t 1)
    simp only [map_mul, Module.End.mul_apply, h1, map_smul, ih, LinearMap.smul_apply, ← hp, h2,
      smul_smul, ← add_sub_assoc, ← qInt_mul_qBinomialInt_succ] at h
    rw [← smul_smul] at h
    exact (smul_right_injective V (qInt_pow_ne_zero hq hd (by omega)).2 h).symm

/-- A common eigenvector of the `K_μ` with the eigenvalues of a weight lies in the piece of that
weight. -/
theorem mem_weight_of_forall_K_apply (hind : iSupIndep weight) (hsup : ⨆ x, weight x = ⊤)
    (hK : ∀ (μ : Λ →+ ℤ) (x : Λ) (v : V), v ∈ weight x →
      ρ (RestrictedUq.K G.latticeDatum k q μ) v = ((q ^ μ x : kˣ) : k) • v)
    {y : Λ} {v : V} (hv : ∀ μ : Λ →+ ℤ,
      ρ (RestrictedUq.K G.latticeDatum k q μ) v = ((q ^ μ y : kˣ) : k) • v) : v ∈ weight y := by
  obtain ⟨f, hf, hfv⟩ := (Submodule.mem_iSup_iff_exists_finsupp weight v).1 (hsup ▸ trivial)
  have h0 (z : Λ) (hz : z ≠ y) : f z = 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℤ Λ, φ (z - y) ≠ 0 := by
      by_contra! h
      exact hz (sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℤ (z - y)).1 h))
    have hsum : ∑ x ∈ f.support, (((q ^ φ x : kˣ) : k) - ((q ^ φ y : kˣ) : k)) • f x = 0 := by
      have h := hv φ.toAddMonoidHom
      rw [← hfv, Finsupp.sum, map_sum, Finset.smul_sum, ← sub_eq_zero,
        ← Finset.sum_sub_distrib] at h
      rw [← h]
      exact Finset.sum_congr rfl fun x _ => by rw [hK _ x _ (hf x), sub_smul]; rfl
    by_contra hz0
    have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero weight).1 hind _ _
      (fun x _ => (weight x).smul_mem _ (hf x)) hsum z (Finsupp.mem_support_iff.2 hz0)
    rcases smul_eq_zero.1 h with h | h
    · refine hφ (hq _ ?_)
      rw [map_sub, zpow_sub, Units.ext (sub_eq_zero.1 h), mul_inv_cancel]
    · exact hz0 h
  have hfy : f.sum (fun _ x => x) = f y := by
    rw [Finsupp.sum, Finset.sum_eq_single y (fun z _ hz => h0 z hz) Finsupp.notMem_support_iff.1]
  rw [← hfv, hfy]
  exact hf y

section Shift

variable (hind : iSupIndep weight) (hsup : ⨆ x, weight x = ⊤)
  (hK : ∀ (μ : Λ →+ ℤ) (x : Λ) (v : V), v ∈ weight x →
    ρ (RestrictedUq.K G.latticeDatum k q μ) v = ((q ^ μ x : kˣ) : k) • v)

include hind hsup hK

/-- The divided powers of `E_i` raise the degree. -/
theorem E_apply_mem (i : I) (r : ℕ) {x : Λ} {v : V} (hv : v ∈ weight x) :
    ρ (RestrictedUq.E G.latticeDatum k q i r) v ∈ weight (x + r • G.root i) := by
  refine mem_weight_of_forall_K_apply hq ρ hind hsup hK fun μ => ?_
  have h := congrArg (fun a => ρ a v) (RestrictedUq.K_mul_E G.latticeDatum k q μ i r)
  simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, hK μ x v hv,
    smul_smul, G.latticeDatum_pairing] at h
  rw [h, map_add, map_nsmul, nsmul_eq_mul, zpow_add, mul_comm (r : ℤ), zpow_mul, zpow_natCast,
    mul_comm (q ^ μ x), Units.val_mul, Units.val_pow_eq_pow_val]

/-- The divided powers of `F_i` lower the degree. -/
theorem F_apply_mem (i : I) (r : ℕ) {x : Λ} {v : V} (hv : v ∈ weight x) :
    ρ (RestrictedUq.F G.latticeDatum k q i r) v ∈ weight (x - r • G.root i) := by
  refine mem_weight_of_forall_K_apply hq ρ hind hsup hK fun μ => ?_
  have h := congrArg (fun a => ρ a v) (RestrictedUq.K_mul_F G.latticeDatum k q μ i r)
  simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, hK μ x v hv,
    smul_smul, G.latticeDatum_pairing] at h
  rw [h, map_sub, map_nsmul, nsmul_eq_mul, sub_eq_add_neg, zpow_add, mul_comm (r : ℤ), ← neg_mul,
    zpow_mul, zpow_natCast, mul_comm (q ^ μ x), Units.val_mul, Units.val_pow_eq_pow_val]

/-- **The objects of `Rep_q(G)` away from roots of unity**: a module graded by the weights, on
whose piece of degree `x` the `K_μ` act by `q ^ ⟨x, μ⟩`, and of which each vector is killed by
almost all divided powers. -/
def ofGraded (hE : ∀ i v, {r | ρ (RestrictedUq.E G.latticeDatum k q i r) v ≠ 0}.Finite)
    (hF : ∀ i v, {r | ρ (RestrictedUq.F G.latticeDatum k q i r) v ≠ 0}.Finite) :
    LusztigRep G k q where
  V := V
  ρ := ρ
  weight := weight
  iSupIndep_weight := hind
  iSup_weight := hsup
  K_apply := hK
  kBinomial_apply i c t x v hv := kBinomial_apply hq ρ (fun μ => hK μ x v hv) i c t
  E_mem i r _ _ := E_apply_mem hq ρ hind hsup hK i r
  F_mem i r _ _ := F_apply_mem hq ρ hind hsup hK i r
  finite_E := hE
  finite_F := hF

end Shift

/-- **The objects of `Rep_q(G)` away from roots of unity** are the modules graded by the weights on
whose piece of degree `x` the `K_μ` act by `q ^ ⟨x, μ⟩`, and of which each vector is killed by
almost all divided powers: no other law is needed. -/
theorem exists_lusztigRep_iff :
    (∃ (M : LusztigRep G k q) (e : M.V ≃ₗ[k] V), (∀ a v, e (M.ρ a v) = ρ a (e v)) ∧
      ∀ x, weight x = (M.weight x).map e.toLinearMap) ↔
    (iSupIndep weight ∧ ⨆ x, weight x = ⊤) ∧
      (∀ (μ : Λ →+ ℤ) (x : Λ), ∀ v ∈ weight x,
        ρ (RestrictedUq.K G.latticeDatum k q μ) v = ((q ^ μ x : kˣ) : k) • v) ∧
      ∀ i v, {r | ρ (RestrictedUq.E G.latticeDatum k q i r) v ≠ 0}.Finite ∧
        {r | ρ (RestrictedUq.F G.latticeDatum k q i r) v ≠ 0}.Finite := by
  refine ⟨?_, fun ⟨⟨hind, hsup⟩, hK, h⟩ => ⟨ofGraded hq ρ hind hsup (fun μ x v => hK μ x v)
    (fun i v => (h i v).1) fun i v => (h i v).2, .refl k V, fun _ _ => rfl, fun x =>
      (Submodule.map_id _).symm⟩⟩
  rintro ⟨M, e, he, hw⟩
  obtain rfl : weight = fun x => Submodule.orderIsoMapComap e (M.weight x) := funext hw
  refine ⟨⟨(iSupIndep_map_orderIso_iff _).2 M.iSupIndep_weight, ?_⟩, fun μ x v hv => ?_,
    fun i v => ⟨?_, ?_⟩⟩
  · rw [← OrderIso.map_iSup, M.iSup_weight, OrderIso.map_top]
  · obtain ⟨w, hw, rfl⟩ := hv
    exact (he _ w).symm.trans ((congrArg e (M.K_apply μ x w hw)).trans (map_smul e _ w))
  · refine (M.finite_E i (e.symm v)).subset fun r hr h0 => hr ?_
    rw [← e.apply_symm_apply v, ← he, h0, map_zero]
  · refine (M.finite_F i (e.symm v)).subset fun r hr h0 => hr ?_
    rw [← e.apply_symm_apply v, ← he, h0, map_zero]

end Checks.WeightModules
