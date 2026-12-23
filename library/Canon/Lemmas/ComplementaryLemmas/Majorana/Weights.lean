/-
The energy levels of a free fermion.
-/
import Canon.Lemmas.ComplementaryLemmas.Majorana.Virasoro
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The energy levels of a free fermion

The states of a fermionic Fock space in which finitely many modes are occupied span it, and each has
its energy, the eigenvalue of `L 0`.  Finitely many of them have a given energy.

## Main definitions

* `ComplementaryLemmas.Majorana.state t ψ Ω S`: the state with occupied modes `S`.

## Main results

* `ComplementaryLemmas.Majorana.IsFock.span_state`: these states span the space.
* `ComplementaryLemmas.Majorana.IsFock.eigenspace_eq_span`: the vectors of a given energy.
* `ComplementaryLemmas.Majorana.IsFock.finiteDimensional_eigenspace`: they form a space of finite
  dimension.
* `ComplementaryLemmas.Majorana.iSup_eigenspace_neveuSchwarz`, `iSup_eigenspace_ramond`: the energies are
  multiples of `1/2` in the Neveu–Schwarz sector and lie above `1/16` by natural numbers in the
  Ramond sector.
* `ComplementaryLemmas.Majorana.exists_eq_smul_vacuum_neveuSchwarz`, `exists_eq_smul_vacuum_ramond`: the
  vacuum is the only state of lowest energy, in the Ramond sector the only even one.
-/

open Finset MajoranaFermion Module

noncomputable section

namespace ComplementaryLemmas.Majorana

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An eigenvector which is a combination of eigenvectors is a combination of those with its
eigenvalue. -/
theorem mem_span_of_apply_eq_smul {ι : Type*} {T : End ℂ V} {b : ι → V} {μ : ι → ℂ}
    (h : ∀ i, T (b i) = μ i • b i) {s : Set ι} {v : V} (hv : v ∈ Submodule.span ℂ (b '' s)) {c : ℂ}
    (hc : T v = c • v) : v ∈ Submodule.span ℂ (b '' {i ∈ s | μ i = c}) := by
  have hs : s = {i ∈ s | μ i = c} ∪ {i ∈ s | μ i ≠ c} := by
    ext i
    by_cases hi : μ i = c <;> simp [hi]
  rw [hs, Set.image_union, Submodule.span_union] at hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
  have h1 : Submodule.span ℂ (b '' {i ∈ s | μ i = c}) ≤ T.eigenspace c := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact End.mem_eigenspace_iff.2 (hi.2 ▸ h i)
  have h2 : Submodule.span ℂ (b '' {i ∈ s | μ i ≠ c}) ≤ ⨆ (d) (_ : d ≠ c), T.eigenspace d := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact (le_iSup₂ (f := fun d (_ : d ≠ c) => T.eigenspace d) (μ i) hi.2)
      (End.mem_eigenspace_iff.2 (h i))
  have h3 : y ∈ T.eigenspace c := by
    have := sub_mem (End.mem_eigenspace_iff.2 hc) (h1 hx)
    rwa [add_sub_cancel_left] at this
  rw [Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep c) y h3 (h2 hy), add_zero]
  exact hx

/-- The state in which the modes `ψ_{-n-t/2}`, `n ∈ S`, are occupied: their product, in the order of
decreasing `n`, applied to the vacuum. -/
def state (t : ℤ) (ψ : ℤ → End ℂ V) (Ω : V) (S : Finset ℕ) : V :=
  (S.sort (· ≥ ·)).foldr (fun n : ℕ => ψ (-n - t)) Ω

variable {t : ℤ} {ψ : ℤ → End ℂ V} {Ω : V}

theorem state_empty : state t ψ Ω ∅ = Ω := by
  rw [state, sort_empty, List.foldr_nil]

theorem state_insert {S : Finset ℕ} {a : ℕ} (h : ∀ n ∈ S, n < a) :
    state t ψ Ω (insert a S) = ψ (-a - t) (state t ψ Ω S) := by
  rw [state, sort_insert _ (fun n hn => (h n hn).le) fun ha => (h a ha).false, List.foldr_cons,
    state]

namespace IsFock

variable (H : IsFock t ψ Ω)

include H

/-- A mode maps the states with few occupied modes to combinations of such states. -/
theorem apply_state_mem (ht : t = 0 ∨ t = 1) (S : Finset ℕ) :
    ∀ (N : ℕ) (k : ℤ), -k - t < N → (∀ n ∈ S, n < N) →
      ψ k (state t ψ Ω S) ∈ Submodule.span ℂ (state t ψ Ω '' {T | ∀ n ∈ T, n < N}) := by
  have key : ∀ (S : Finset ℕ) (N : ℕ) (k : ℤ), -k - t < N → 0 ≤ -k - t →
      (∀ n ∈ S, (n : ℤ) < -k - t) →
      ψ k (state t ψ Ω S) ∈ Submodule.span ℂ (state t ψ Ω '' {T | ∀ n ∈ T, n < N}) := by
    intro S N k hk h0 hS
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h0
    obtain rfl : k = -a - t := by omega
    rw [← state_insert fun n hn => by have := hS n hn; omega]
    refine Submodule.subset_span ⟨_, fun n hn => ?_, rfl⟩
    rcases mem_insert.1 hn with rfl | hn
    · omega
    · have := hS n hn
      omega
  induction S using Finset.induction_on_max with
  | empty =>
    intro N k hk _
    rcases lt_or_ge 0 (2 * k + t) with h | h
    · rw [state_empty, H.apply_vacuum k h]
      exact zero_mem _
    · exact key ∅ N k hk (by omega) (by simp)
  | insert a S ha ih =>
    intro N k hk hN
    have haN := hN a (mem_insert_self a S)
    have h1 := congrArg (fun T => T (state t ψ Ω S)) (H.anticomm k (-a - t))
    simp only [LinearMap.add_apply, End.mul_apply, LinearMap.smul_apply, End.one_apply] at h1
    have h2 : state t ψ Ω S ∈ Submodule.span ℂ (state t ψ Ω '' {T | ∀ n ∈ T, n < N}) :=
      Submodule.subset_span ⟨S, fun n hn => hN n (mem_insert_of_mem hn), rfl⟩
    rcases lt_trichotomy (-k - t) a with h | h | h
    · rw [state_insert ha, eq_sub_of_add_eq h1]
      refine sub_mem (Submodule.smul_mem _ _ h2) ?_
      refine Submodule.span_induction (p := fun v _ => ψ (-a - t) v ∈ _) ?_ ?_ ?_ ?_ (ih a k h ha)
      · rintro _ ⟨T, hT, rfl⟩
        exact key T N _ (by omega) (by omega) fun n hn => by have := hT n hn; omega
      · rw [map_zero]
        exact zero_mem _
      · intro v w _ _ hv hw
        rw [map_add]
        exact add_mem hv hw
      · intro c v _ hv
        rw [map_smul]
        exact Submodule.smul_mem _ _ hv
    · obtain rfl : k = -a - t := by omega
      rw [← two_smul ℂ] at h1
      rw [state_insert ha, (eq_inv_smul_iff₀ (two_ne_zero (α := ℂ))).2 h1]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h2)
    · refine key _ N k hk (by omega) fun n hn => ?_
      rcases mem_insert.1 hn with rfl | hn
      · exact h
      · have := ha n hn
        omega

/-- **The states with finitely many occupied modes span the space.** -/
theorem span_state (ht : t = 0 ∨ t = 1) : Submodule.span ℂ (Set.range (state t ψ Ω)) = ⊤ := by
  refine H.eq_top _ (Submodule.subset_span ⟨∅, state_empty⟩) fun k v hv => ?_
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨S, rfl⟩ := hv
    refine Submodule.span_mono (Set.image_subset_range _ _) (H.apply_state_mem ht S
      (max (S.sup id + 1) ((-k - t).toNat + 1)) k (by omega) fun n hn => lt_max_of_lt_left ?_)
    exact Nat.lt_succ_of_le (le_sup (f := id) hn)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add v w _ _ hv hw =>
    rw [map_add]
    exact add_mem hv hw
  | smul c v _ hv =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hv

variable {L : ℤ → End ℂ V} (hL : IsVirasoro t ψ L)

include hL

/-- The energy of a state is the sum of the energies of its occupied modes. -/
theorem virasoro_zero_state (S : Finset ℕ) : L 0 (state t ψ Ω S) =
    (vacuumEnergy t + ∑ n ∈ S, (n + t / 2 : ℂ)) • state t ψ Ω S := by
  induction S using Finset.induction_on_max with
  | empty => rw [state_empty, sum_empty, add_zero, H.virasoro_zero_vacuum hL]
  | insert a S ha ih =>
    rw [state_insert ha, H.virasoro_zero_apply hL ih, sum_insert fun h => (ha a h).false]
    push_cast
    congr 1
    ring

/-- **The vectors of a given energy** are the combinations of the states with this energy. -/
theorem eigenspace_eq_span (ht : t = 0 ∨ t = 1) (c : ℂ) :
    (L 0).eigenspace c = Submodule.span ℂ
      (state t ψ Ω '' {S | vacuumEnergy t + ∑ n ∈ S, (n + t / 2 : ℂ) = c}) := by
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  · have h := mem_span_of_apply_eq_smul (H.virasoro_zero_state hL) (s := Set.univ) (v := v)
      (by rw [Set.image_univ, H.span_state ht]; exact Submodule.mem_top)
      (End.mem_eigenspace_iff.1 hv)
    simpa using h
  · rintro _ ⟨S, rfl, rfl⟩
    exact End.mem_eigenspace_iff.2 (H.virasoro_zero_state hL S)

/-- **The vectors of a given energy form a space of finite dimension.** -/
theorem finiteDimensional_eigenspace (ht : t = 0 ∨ t = 1) (c : ℂ) :
    FiniteDimensional ℂ ((L 0).eigenspace c) := by
  rw [H.eigenspace_eq_span hL ht]
  obtain ⟨N, hN⟩ := exists_nat_gt (c - vacuumEnergy t).re
  refine FiniteDimensional.span_of_finite ℂ (Set.Finite.image _ ?_)
  refine (finite_toSet (range N).powerset).subset fun S hS => ?_
  have ht' : (0 : ℝ) ≤ t := by rcases ht with rfl | rfl <;> norm_num
  have h : ∑ n ∈ S, (n + t / 2 : ℝ) = (c - vacuumEnergy t).re := by
    rw [← hS, add_sub_cancel_left, ← Complex.ofReal_re (∑ n ∈ S, (n + t / 2 : ℝ))]
    push_cast
    rfl
  rw [mem_coe, mem_powerset]
  intro n hn
  have h1 := single_le_sum (f := fun n : ℕ => (n + t / 2 : ℝ)) (fun n _ => by positivity) hn
  rw [mem_range, ← Nat.cast_lt (α := ℝ)]
  linarith

/-- A nonzero vector of a given energy shows that some state has this energy. -/
theorem exists_energy_eq (ht : t = 0 ∨ t = 1) {v : V} {c : ℂ} (hv : L 0 v = c • v) (h0 : v ≠ 0) :
    ∃ S : Finset ℕ, c = vacuumEnergy t + ∑ n ∈ S, (n + t / 2 : ℂ) := by
  by_contra! h
  have h1 : {S : Finset ℕ | vacuumEnergy t + ∑ n ∈ S, (n + t / 2 : ℂ) = c} = ∅ :=
    Set.eq_empty_of_forall_notMem fun S hS => h S hS.symm
  have h2 := End.mem_eigenspace_iff.2 hv
  rw [H.eigenspace_eq_span hL ht, h1, Set.image_empty, Submodule.span_empty] at h2
  exact h0 ((Submodule.mem_bot ℂ).1 h2)

/-- **The space is the sum of its energy levels.** -/
theorem iSup_eigenspace (ht : t = 0 ∨ t = 1) :
    ⨆ S : Finset ℕ, (L 0).eigenspace (vacuumEnergy t + ∑ n ∈ S, (n + t / 2 : ℂ)) = ⊤ := by
  rw [eq_top_iff, ← H.span_state ht, Submodule.span_le]
  rintro _ ⟨S, rfl⟩
  exact Submodule.mem_iSup_of_mem S (End.mem_eigenspace_iff.2 (H.virasoro_zero_state hL S))

/-- **The vectors of lowest energy** are combinations of the vacuum and of `ψ_0 Ω`. -/
theorem exists_eq_smul_vacuum_add (ht : t = 0 ∨ t = 1) {v : V}
    (hv : L 0 v = vacuumEnergy t • v) : ∃ a b : ℂ, v = a • Ω + b • ψ 0 Ω := by
  suffices h : v ∈ Submodule.span ℂ {Ω, ψ 0 Ω} by
    obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 h
    exact ⟨a, b, h.symm⟩
  have h := End.mem_eigenspace_iff.2 hv
  rw [H.eigenspace_eq_span hL ht] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨S, hS, rfl⟩
  have ht' : (0 : ℝ) ≤ t := by rcases ht with rfl | rfl <;> norm_num
  have h1 : ∑ n ∈ S, (n + t / 2 : ℝ) = 0 := by
    have := add_eq_left.1 hS
    exact_mod_cast this
  have h2 : ∀ n ∈ S, n = 0 ∧ t = 0 := fun n hn => by
    have h3 := (sum_eq_zero_iff_of_nonneg fun n _ => by positivity).1 h1 n hn
    rw [add_eq_zero_iff_of_nonneg n.cast_nonneg (by positivity), div_eq_zero_iff] at h3
    exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2.resolve_right two_ne_zero⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
  · exact Or.inl state_empty
  · obtain ⟨rfl, rfl⟩ := h2 n hn
    have h3 : S = insert 0 ∅ := eq_singleton_iff_unique_mem.2 ⟨hn, fun m hm => (h2 m hm).1⟩
    exact Or.inr (by rw [h3, state_insert (by simp), state_empty]; rfl)

/-- If there is no mode `ψ_0`, the vectors of lowest energy are the multiples of the vacuum. -/
theorem exists_eq_smul_vacuum (ht : t = 1) {v : V} (hv : L 0 v = vacuumEnergy t • v) :
    ∃ a : ℂ, v = a • Ω := by
  obtain ⟨a, b, rfl⟩ := H.exists_eq_smul_vacuum_add hL (Or.inr ht) hv
  exact ⟨a, by rw [H.apply_vacuum 0 (by omega), smul_zero, add_zero]⟩

/-- The vectors of lowest energy which are even under a parity are multiples of the vacuum. -/
theorem exists_eq_smul_vacuum_of_parity (ht : t = 0 ∨ t = 1) {v : V}
    (hv : L 0 v = vacuumEnergy t • v) {P : End ℂ V} (h0 : P Ω = Ω) (h1 : P (ψ 0 Ω) = -ψ 0 Ω)
    (hP : P v = v) : ∃ a : ℂ, v = a • Ω := by
  have := IsAddTorsionFree.of_isTorsionFree ℂ V
  obtain ⟨a, b, rfl⟩ := H.exists_eq_smul_vacuum_add hL ht hv
  rw [map_add, map_smul, map_smul, h0, h1, smul_neg, add_right_inj, neg_eq_self] at hP
  exact ⟨a, by rw [hP, add_zero]⟩

end IsFock

/-- **The states with finitely many occupied modes span each sector.** -/
theorem span_state (s : FermionSector) :
    Submodule.span ℂ (Set.range (state s.shift (op s) (vacuum s))) = ⊤ :=
  (isFock s).span_state (shift_eq s)

/-- **The energy levels of each sector have finite dimension.** -/
theorem finiteDimensional_eigenspace (s : FermionSector) (c : ℂ) :
    FiniteDimensional ℂ ((virasoroMode s 0).eigenspace c) :=
  (isFock s).finiteDimensional_eigenspace (isVirasoro s) (shift_eq s) c

/-- The energies of the states of the Neveu–Schwarz sector are multiples of `1/2`. -/
theorem exists_energy_neveuSchwarz (S : Finset ℕ) :
    ∃ m : ℕ, vacuumEnergy 1 + ∑ n ∈ S, (n + (1 : ℤ) / 2 : ℂ) = m / 2 := by
  refine ⟨∑ n ∈ S, (2 * n + 1), ?_⟩
  rw [vacuumEnergy, if_neg one_ne_zero, zero_add]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun n _ => by ring

/-- The energies of the states of the Ramond sector lie above `1/16` by a natural number. -/
theorem exists_energy_ramond (S : Finset ℕ) :
    ∃ m : ℕ, vacuumEnergy 0 + ∑ n ∈ S, (n + (0 : ℤ) / 2 : ℂ) = 16⁻¹ + m := by
  refine ⟨∑ n ∈ S, n, ?_⟩
  rw [vacuumEnergy, if_pos rfl]
  push_cast
  simp

/-- **The energies of the Neveu–Schwarz sector** are multiples of `1/2`. -/
theorem exists_eq_of_neveuSchwarz {v : SectorSpace .neveuSchwarz} {c : ℂ}
    (hv : virasoroMode .neveuSchwarz 0 v = c • v) (h0 : v ≠ 0) : ∃ m : ℕ, c = m / 2 := by
  obtain ⟨S, rfl⟩ := (isFock .neveuSchwarz).exists_energy_eq (isVirasoro _) (shift_eq _) hv h0
  exact exists_energy_neveuSchwarz S

/-- **The energies of the Ramond sector** lie above `1/16` by a natural number. -/
theorem exists_eq_of_ramond {v : SectorSpace .ramond} {c : ℂ}
    (hv : virasoroMode .ramond 0 v = c • v) (h0 : v ≠ 0) : ∃ m : ℕ, c = 16⁻¹ + m := by
  obtain ⟨S, rfl⟩ := (isFock .ramond).exists_energy_eq (isVirasoro _) (shift_eq _) hv h0
  exact exists_energy_ramond S

/-- **The Neveu–Schwarz sector is the sum of its energy levels.** -/
theorem iSup_eigenspace_neveuSchwarz :
    ⨆ m : ℕ, (virasoroMode .neveuSchwarz 0).eigenspace (m / 2 : ℂ) = ⊤ := by
  rw [eq_top_iff, ← (isFock .neveuSchwarz).iSup_eigenspace (isVirasoro _) (shift_eq _)]
  refine iSup_le fun S => ?_
  obtain ⟨m, hm⟩ := exists_energy_neveuSchwarz S
  exact hm ▸ le_iSup (fun m : ℕ => (virasoroMode .neveuSchwarz 0).eigenspace (m / 2 : ℂ)) m

/-- **The Ramond sector is the sum of its energy levels.** -/
theorem iSup_eigenspace_ramond :
    ⨆ m : ℕ, (virasoroMode .ramond 0).eigenspace (16⁻¹ + m : ℂ) = ⊤ := by
  rw [eq_top_iff, ← (isFock .ramond).iSup_eigenspace (isVirasoro _) (shift_eq _)]
  refine iSup_le fun S => ?_
  obtain ⟨m, hm⟩ := exists_energy_ramond S
  exact hm ▸ le_iSup (fun m : ℕ => (virasoroMode .ramond 0).eigenspace (16⁻¹ + m : ℂ)) m

/-- **The vacuum is the only state of energy zero** in the Neveu–Schwarz sector. -/
theorem exists_eq_smul_vacuum_neveuSchwarz {v : SectorSpace .neveuSchwarz}
    (hv : virasoroMode .neveuSchwarz 0 v = 0) : ∃ a : ℂ, v = a • vacuum .neveuSchwarz :=
  (isFock .neveuSchwarz).exists_eq_smul_vacuum (isVirasoro _) rfl (hv.trans (zero_smul ℂ v).symm)

/-- **The states of energy `1/16`** in the Ramond sector. -/
theorem exists_eq_smul_vacuum_add_ramond {v : SectorSpace .ramond}
    (hv : virasoroMode .ramond 0 v = (16⁻¹ : ℂ) • v) :
    ∃ a b : ℂ, v = a • vacuum .ramond + b • mode .ramond 0 • vacuum .ramond :=
  (isFock .ramond).exists_eq_smul_vacuum_add (isVirasoro _) (shift_eq _) hv

/-- The vacuum is even. -/
theorem parity_vacuum (s : FermionSector) : parity s (vacuum s) = vacuum s :=
  congrArg Submodule.Quotient.mk (map_one CliffordAlgebra.involute)

/-- **The vacuum is the only even state of energy `1/16`** in the Ramond sector. -/
theorem exists_eq_smul_vacuum_ramond {v : SectorSpace .ramond}
    (hv : virasoroMode .ramond 0 v = (16⁻¹ : ℂ) • v) (hp : parity .ramond v = v) :
    ∃ a : ℂ, v = a • vacuum .ramond :=
  (isFock .ramond).exists_eq_smul_vacuum_of_parity (isVirasoro _) (shift_eq _) hv
    (parity_vacuum _) ((parity_mode_smul 0 (vacuum _)).trans (by rw [parity_vacuum]; rfl)) hp

end ComplementaryLemmas.Majorana
