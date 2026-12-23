/-
Kashiwara's operators from the decomposition of an integrable module by weights and strings.
-/
import Canon.Lemmas.Crystal.UqString
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces
import Canon.QuantumGroup.DividedPower

/-!
# The weight strings of an integrable module

Let `M` be an integrable module of the quantum group `U_q(𝔤)` and `i` an index.  Kashiwara and
Saito (p. 4) write `M` as the direct sum of the subspaces `f_i^(n) (Ker e_i ∩ M_ν)`, over the
weights `ν` and the `n` with `0 ≤ n ≤ ⟨h_i, ν⟩`, and let `f̃_i` send `f_i^(n) u` to `f_i^(n+1) u`
and `ẽ_i` send it to `f_i^(n-1) u`, for `u` in `Ker e_i ∩ M_ν`.  The library's operators are
defined from another decomposition, by eigenspaces of `K_i` instead of weight spaces.

Here `ν (R.root i) = d i * ⟨h_i, ν⟩`, so that the condition on `n` reads `d i * n ≤ ν (R.root i)`.

## Main results

* `Checks.WeightStrings.isInternal`: the decomposition of the source.
* `Checks.WeightStrings.eq_kashiwaraF_iff`, `Checks.WeightStrings.eq_kashiwaraE_iff`: the operators
  of the library are the operators of the source.
-/

open QuantumGroup

namespace Checks.WeightStrings

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

variable (q R V) in
/-- The subspace `Ker e_i ∩ M_ν` of a module. -/
noncomputable def head (i : I) (ν : Λ →+ ℤ) : Submodule k V :=
  LinearMap.ker (Uq.toEnd q R V (Uq.E k q R i)) ⊓ weightSpace q R V ν

/-- If a power of `q` is not a root of unity, neither is `q`. -/
theorem zpow_ne_one {i : I} (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1) :
    ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1 := by
  intro m hm h
  refine hq m hm ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, h, one_zpow]

/-- An element of `Ker e_i ∩ M_ν` is the head of a string of length at least `n` for every `n`
with `n ≤ ⟨h_i, ν⟩`. -/
theorem head_le_stringHead {i : I} (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {ν : Λ →+ ℤ} {n : ℕ}
    (hn : (C.d i : ℤ) * n ≤ ν (R.root i)) : head q R V i ν ≤ Uq.stringHead q R V i n := by
  rintro u ⟨hE, hu⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · exact Submodule.zero_mem _
  obtain ⟨l, hl⟩ := Uq.dvd_weight_root (zpow_ne_one hq) i hnE hnF hu hu0
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hnl : (n : ℤ) ≤ l := le_of_mul_le_mul_left (hl ▸ hn) hd
  lift l to ℕ using (Int.natCast_nonneg n).trans hnl
  refine Uq.mem_stringHead i (by exact_mod_cast hnl) hE ?_
  rw [hu (R.root i), hl, zpow_mul, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]

/-- In a module of type 1, a vector killed by `E_i` on which `K_i` acts as `q_i ^ l` is a sum of
weight vectors killed by `E_i`, of weights `ν` with `⟨h_i, ν⟩ = l`. -/
theorem mem_iSup_head {i : I} (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) {l : ℕ} {u : V} (hE : Uq.E k q R i • u = 0)
    (hK : Uq.K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    u ∈ ⨆ (ν : Λ →+ ℤ) (_ : ν (R.root i) = C.d i * l), head q R V i ν := by
  have hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn h =>
    zpow_ne_one hq n (by exact_mod_cast hn) (by rw [zpow_natCast, h])
  have hind := iSupIndep_weightSpace (q := q) (R := R) (V := V) hq'
  obtain ⟨f, hf, -, hsum⟩ := exists_finsupp_sum_eq
    (S := {ν : Λ →+ ℤ | ∀ j, (C.d j : ℤ) ∣ ν (R.root j)}) ((isTypeOne_iff_iSup q R V).1 hV) u
  have hfE : ∀ ν ∈ f.support, Uq.E k q R i • f ν = 0 := by
    refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (hind.comp (add_left_injective (R.pairing i))) f.support (fun ν => Uq.E k q R i • f ν)
      (fun ν _ => E_smul_mem_weightSpace (hf ν) i) ?_
    rw [← Finset.smul_sum, hsum, hE]
  have hfK : ∀ ν ∈ f.support,
      (((q ^ ν (R.root i) : kˣ) : k) - ((q ^ C.d i : kˣ) : k) ^ l) • f ν = 0 := by
    refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind f.support
      (fun ν => (((q ^ ν (R.root i) : kˣ) : k) - ((q ^ C.d i : kˣ) : k) ^ l) • f ν)
      (fun ν _ => Submodule.smul_mem _ _ (hf ν)) ?_
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum]
    rw [← hK, sub_eq_zero, ← hsum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ν _ => (hf ν _).symm
  rw [← hsum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  have hν0 := Finsupp.mem_support_iff.mp hν
  have h1 := (smul_eq_zero.mp (hfK ν hν)).resolve_right hν0
  have h2 : q ^ (ν (R.root i) - C.d i * l) = 1 := by
    have h3 : q ^ ν (R.root i) = q ^ ((C.d i : ℤ) * l) := by
      refine Units.ext ?_
      rw [sub_eq_zero.mp h1, zpow_mul, zpow_natCast, zpow_natCast,
        Units.val_pow_eq_pow_val (q ^ C.d i)]
    rw [zpow_sub, h3, mul_inv_cancel]
  have h3 : ν (R.root i) = C.d i * l := by
    by_contra h
    exact zpow_ne_one hq _ (sub_ne_zero.mpr h) h2
  exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem h3 ⟨hfE ν hν, hf ν⟩)

/-- The pairs of a weight `ν` and a number `n` with `0 ≤ n ≤ ⟨h_i, ν⟩`. -/
abbrev Place (R : LatticeDatum C Λ) (i : I) : Type _ :=
  {p : (Λ →+ ℤ) × ℕ // (C.d i : ℤ) * p.2 ≤ p.1 (R.root i)}

variable (q R V) in
/-- The subspace `f_i^(n) (Ker e_i ∩ M_ν)` of a module. -/
noncomputable def piece (i : I) (p : Place R i) : Submodule k V :=
  (head q R V i p.1.1).map (Uq.toEnd q R V (dividedPowerB (q ^ C.d i) (Uq.F k q R i) p.1.2))

variable (q R V) in
/-- The operator `F_i^(n)` of the library's definition is the action of the divided power of the
generator `F_i`. -/
theorem dividedF_eq (i : I) (n : ℕ) :
    Uq.dividedF q R V i n = Uq.toEnd q R V (dividedPowerB (q ^ C.d i) (Uq.F k q R i) n) := by
  rw [Uq.dividedF, if_pos (Int.natCast_nonneg n), Int.toNat_natCast, dividedPowerB,
    Ring.inverse_eq_inv', Uq.toEnd_smul, Uq.toEnd_pow]

/-- The map of the library's string decomposition sends the head `u` of a string of length at
least `n` to `f_i^(n) u`. -/
theorem stringSum_lof (i : I) (n : ℕ) (u : Uq.stringHead q R V i n) :
    Uq.stringSum q R V i 0 (DirectSum.lof k ℕ (fun m => Uq.stringHead q R V i m) n u) =
      Uq.dividedF q R V i n u := by
  rw [Uq.stringSum, DirectSum.toModule_lof, add_zero]
  rfl

/-- An integrable module is the sum of the subspaces `f_i^(n) (Ker e_i ∩ M_ν)`. -/
theorem iSup_piece {i : I} (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) : ⨆ p, piece q R V i p = ⊤ := by
  have hle : ∀ n : ℕ, Uq.stringHead q R V i n ≤
      (⨆ p, piece q R V i p).comap (Uq.dividedF q R V i n) := by
    intro n
    refine iSup_le fun l => iSup_le fun hnl => ?_
    rintro u ⟨hE, hK⟩
    refine (iSup_le fun ν => iSup_le fun hν => ?_ :
      ⨆ (ν : Λ →+ ℤ) (_ : ν (R.root i) = C.d i * l), head q R V i ν ≤ _)
      (mem_iSup_head hq hV hE (Module.End.mem_eigenspace_iff.mp hK))
    intro w hw
    have hn : (C.d i : ℤ) * n ≤ ν (R.root i) := by
      rw [hν]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnl) (Int.natCast_nonneg _)
    refine Submodule.mem_iSup_of_mem (⟨(ν, n), hn⟩ : Place R i) ?_
    rw [dividedF_eq]
    exact Submodule.mem_map_of_mem hw
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨y, rfl⟩ := (Uq.stringSum_bijective i hq hV hnE hnF).2 x
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | of n u =>
    exact (stringSum_lof i n u).symm ▸ hle n u.2
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ (hx trivial) (hy trivial)

/-- The subspaces `f_i^(n) (Ker e_i ∩ M_ν)` of an integrable module are independent. -/
theorem iSupIndep_piece {i : I} (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) : iSupIndep (piece q R V i) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hs
  have h0 : ∀ p : Place R i, ∃ u ∈ head q R V i p.1.1,
      p ∈ s → Uq.dividedF q R V i p.1.2 u = v p := by
    intro p
    by_cases hp : p ∈ s
    · obtain ⟨u, hu, h⟩ := hv p hp
      exact ⟨u, hu, fun _ => (DFunLike.congr_fun (dividedF_eq q R V i _) u).trans h⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hp⟩
  choose u hu huv using h0
  have hmem : ∀ p : Place R i, u p ∈ Uq.stringHead q R V i p.1.2 := fun p =>
    head_le_stringHead hq hnE hnF p.2 (hu p)
  have hy : ∑ p ∈ s, DirectSum.lof k ℕ (fun m => Uq.stringHead q R V i m) p.1.2 ⟨u p, hmem p⟩ =
      0 := by
    refine (Uq.stringSum_bijective i hq hV hnE hnF).1 ?_
    rw [map_zero, map_sum, ← hs]
    exact Finset.sum_congr rfl fun p hp => (stringSum_lof i _ _).trans (huv p hp)
  intro p hp
  have hlof : ∀ (n : ℕ) (w : Uq.stringHead q R V i n),
      ((DirectSum.lof k ℕ (fun m => Uq.stringHead q R V i m) n w) p.1.2 : V) =
        if n = p.1.2 then (w : V) else 0 := by
    intro n w
    split_ifs with h
    · subst h
      rw [DirectSum.lof_apply]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), Submodule.coe_zero]
  have hsum : ∑ p' ∈ s with p'.1.2 = p.1.2, u p' = 0 := by
    have h := congrArg (fun y => ((y p.1.2 : Uq.stringHead q R V i p.1.2) : V)) hy
    rw [DFinsupp.finsetSum_apply, Submodule.coe_sum, DFinsupp.zero_apply, Submodule.coe_zero] at h
    rw [Finset.sum_filter]
    exact (Finset.sum_congr rfl fun p' _ => (hlof _ _).symm).trans h
  have hind := (iSupIndep_weightSpace (q := q) (R := R) (V := V) fun n hn h =>
    zpow_ne_one hq n (by exact_mod_cast hn) (by rw [zpow_natCast, h])).comp
    (f := fun p' : {p' : Place R i // p'.1.2 = p.1.2} => p'.1.1.1)
    fun a b h => Subtype.ext (Subtype.ext (Prod.ext h (a.2.trans b.2.symm)))
  have hup := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind
    (s.subtype fun p' => p'.1.2 = p.1.2) (fun p' => u p'.1) (fun p' _ => (hu p'.1).2)
    (by rw [← hsum]; exact Finset.sum_subtype_eq_sum_filter _) ⟨p, rfl⟩
    (Finset.mem_subtype.mpr hp)
  rw [← huv p hp, hup, map_zero]

/-- **The string decomposition of the source.**  An integrable module `M` is the direct sum of
the subspaces `f_i^(n) (Ker e_i ∩ M_ν)`, over the weights `ν` and the `n` with
`0 ≤ n ≤ ⟨h_i, ν⟩`. -/
theorem isInternal {i : I} [DecidableEq (Place R i)] (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) :
    DirectSum.IsInternal (piece q R V i) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_piece hq hV hnE hnF)
    (iSup_piece hq hV hnE hnF)

/-- Two operators on an integrable module agree if they agree on the vectors `f_i^(n) u` with `u`
in `Ker e_i ∩ M_ν` and `0 ≤ n ≤ ⟨h_i, ν⟩`. -/
theorem ext_piece {i : I} (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {S T : Module.End k V}
    (h : ∀ (ν : Λ →+ ℤ) (n : ℕ), (C.d i : ℤ) * n ≤ ν (R.root i) → ∀ u ∈ weightSpace q R V ν,
      Uq.E k q R i • u = 0 → S (dividedPowerB (q ^ C.d i) (Uq.F k q R i) n • u) =
        T (dividedPowerB (q ^ C.d i) (Uq.F k q R i) n • u)) : S = T := by
  have hle : ⨆ p, piece q R V i p ≤ LinearMap.eqLocus S T := by
    refine iSup_le fun p => ?_
    rintro _ ⟨u, hu, rfl⟩
    exact h p.1.1 p.1.2 p.2 u hu.2 hu.1
  rw [iSup_piece hq hV hnE hnF] at hle
  exact LinearMap.ext fun x => hle trivial

/-- **Kashiwara's operator `f̃_i` is the source's.**  On an integrable module `f̃_i` is the one
operator with `f̃_i (f_i^(n) u) = f_i^(n+1) u` for `u` in `Ker e_i ∩ M_ν` and
`0 ≤ n ≤ ⟨h_i, ν⟩`. -/
theorem eq_kashiwaraF_iff {i : I} (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (T : Module.End k V) :
    T = Uq.kashiwaraF q R V i ↔
      ∀ (ν : Λ →+ ℤ) (n : ℕ), (C.d i : ℤ) * n ≤ ν (R.root i) → ∀ u ∈ weightSpace q R V ν,
        Uq.E k q R i • u = 0 → T (dividedPowerB (q ^ C.d i) (Uq.F k q R i) n • u) =
          dividedPowerB (q ^ C.d i) (Uq.F k q R i) (n + 1) • u := by
  have hF : ∀ (ν : Λ →+ ℤ) (n : ℕ), (C.d i : ℤ) * n ≤ ν (R.root i) → ∀ u ∈ weightSpace q R V ν,
      Uq.E k q R i • u = 0 →
        Uq.kashiwaraF q R V i (dividedPowerB (q ^ C.d i) (Uq.F k q R i) n • u) =
          dividedPowerB (q ^ C.d i) (Uq.F k q R i) (n + 1) • u := by
    intro ν n hn u hu hE
    have h := Uq.stringShift_dividedF i hq hV hnE hnF 1 n
      (head_le_stringHead hq hnE hnF hn ⟨hE, hu⟩)
    rwa [← Nat.cast_succ, dividedF_eq, dividedF_eq] at h
  constructor
  · rintro rfl
    exact hF
  · intro h
    exact ext_piece hq hV hnE hnF fun ν n hn u hu hE =>
      (h ν n hn u hu hE).trans (hF ν n hn u hu hE).symm

/-- **Kashiwara's operator `ẽ_i` is the source's.**  On an integrable module `ẽ_i` is the one
operator with `ẽ_i (f_i^(n) u) = f_i^(n-1) u` for `u` in `Ker e_i ∩ M_ν` and
`0 ≤ n ≤ ⟨h_i, ν⟩`, where `f_i^(-1) = 0`. -/
theorem eq_kashiwaraE_iff {i : I} (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (T : Module.End k V) :
    T = Uq.kashiwaraE q R V i ↔
      ∀ (ν : Λ →+ ℤ) (n : ℕ), (C.d i : ℤ) * n ≤ ν (R.root i) → ∀ u ∈ weightSpace q R V ν,
        Uq.E k q R i • u = 0 → T (dividedPowerB (q ^ C.d i) (Uq.F k q R i) n • u) =
          if n = 0 then 0 else dividedPowerB (q ^ C.d i) (Uq.F k q R i) (n - 1) • u := by
  have hF : ∀ (ν : Λ →+ ℤ) (n : ℕ), (C.d i : ℤ) * n ≤ ν (R.root i) → ∀ u ∈ weightSpace q R V ν,
      Uq.E k q R i • u = 0 →
        Uq.kashiwaraE q R V i (dividedPowerB (q ^ C.d i) (Uq.F k q R i) n • u) =
          if n = 0 then 0 else dividedPowerB (q ^ C.d i) (Uq.F k q R i) (n - 1) • u := by
    intro ν n hn u hu hE
    have h := Uq.stringShift_dividedF i hq hV hnE hnF (-1) n
      (head_le_stringHead hq hnE hnF hn ⟨hE, hu⟩)
    rw [dividedF_eq] at h
    refine h.trans ?_
    cases n with
    | zero => rw [Uq.dividedF, if_neg (by norm_num), if_pos rfl, LinearMap.zero_apply]
    | succ n =>
      rw [Nat.cast_succ, add_neg_cancel_right, dividedF_eq, if_neg n.succ_ne_zero]
      rfl
  constructor
  · rintro rfl
    exact hF
  · intro h
    exact ext_piece hq hV hnE hnF fun ν n hn u hu hE =>
      (h ν n hn u hu hE).trans (hF ν n hn u hu hE).symm

end Checks.WeightStrings
