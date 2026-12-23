import Canon.Lemmas.ComplementaryLemmas.Majorana.EvenStates
import Canon.Lemmas.ComplementaryLemmas.Majorana.Weights
import Canon.Lemmas.ComplementaryLemmas.RationalCFT.Energy

/-!
# Even and odd states of a free Majorana fermion

The Virasoro modes keep the parity of the states. The even and the odd states of the Neveu–Schwarz
sector and the even states of the Ramond sector are the three representations of the Ising model.
-/

open MajoranaFermion ComplementaryLemmas.Majorana

noncomputable section

namespace ComplementaryLemmas.RationalCFT

/-- The even (`ε = 1`) or odd (`ε = -1`) states of a sector. -/
def part (s : FermionSector) (ε : ℤˣ) : Submodule ℂ (SectorSpace s) :=
  LinearMap.ker (parity s - ((ε : ℤ) : ℂ) • 1)

variable {s : FermionSector} {ε : ℤˣ}

/-- The parity acts on the even or odd states by `ε`. -/
theorem mem_part {v : SectorSpace s} : v ∈ part s ε ↔ parity s v = ((ε : ℤ) : ℂ) • v := by
  rw [part, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    sub_eq_zero]

/-- The Virasoro modes keep the even and the odd states. -/
theorem virasoroMode_mem (n : ℤ) : ∀ v ∈ part s ε, virasoroMode s n v ∈ part s ε := fun v hv => by
  have h := LinearMap.congr_fun (parity_mul_virasoroMode s n) v
  rw [Module.End.mul_apply, Module.End.mul_apply, mem_part.1 hv, map_smul] at h
  exact mem_part.2 h

/-- The Virasoro mode `L_n` on the even or odd states. -/
def partMode (s : FermionSector) (ε : ℤˣ) (n : ℤ) : Module.End ℂ (part s ε) :=
  (virasoroMode s n).restrict (virasoroMode_mem n)

/-- The Virasoro relations with central charge `1/2` on the even or odd states. -/
theorem partMode_mul_sub (m n : ℤ) :
    partMode s ε m * partMode s ε n - partMode s ε n * partMode s ε m =
      ((m - n : ℤ) : ℂ) • partMode s ε (m + n) +
        (if m + n = 0 then 2⁻¹ / 12 * (m ^ 3 - m : ℤ) else 0 : ℂ) • 1 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  have h := LinearMap.congr_fun (virasoroMode_mul_sub s m n) v
  have h1 : (if m + n = 0 then 2⁻¹ / 12 * (m ^ 3 - m : ℤ) else 0 : ℂ) =
      if m + n = 0 then ((m : ℂ) ^ 3 - m) / 24 else 0 := by
    split_ifs
    · push_cast; ring
    · rfl
  rw [h1, Int.cast_sub]
  exact h

/-- The even or odd part of a state. -/
def toPart (s : FermionSector) (ε : ℤˣ) : SectorSpace s →ₗ[ℂ] part s ε :=
  ((2⁻¹ : ℂ) • (LinearMap.id + ((ε : ℤ) : ℂ) • parity s)).codRestrict _ fun v => by
    have h : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    rw [mem_part]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add,
      IsingRamond.parity_parity]
    have h1 : ((ε : ℤ) : ℂ) • (v + ((ε : ℤ) : ℂ) • parity s v) = parity s v + ((ε : ℤ) : ℂ) • v := by
      linear_combination (norm := module) h • parity s v
    rw [smul_comm, h1]

/-- The even part of an even state is the state itself, and so for odd states. -/
theorem toPart_apply_coe (v : part s ε) : toPart s ε v = v := by
  have h : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine Subtype.ext ?_
  change (2⁻¹ : ℂ) • ((v : SectorSpace s) + ((ε : ℤ) : ℂ) • parity s v) = v
  rw [mem_part.1 v.2]
  linear_combination (norm := module) ((2⁻¹ : ℂ) * h) • (v : SectorSpace s)

/-- The Virasoro modes commute with the projection to the even or odd states. -/
theorem partMode_toPart (n : ℤ) (v : SectorSpace s) :
    partMode s ε n (toPart s ε v) = toPart s ε (virasoroMode s n v) := by
  refine Subtype.ext ?_
  change virasoroMode s n ((2⁻¹ : ℂ) • (v + ((ε : ℤ) : ℂ) • parity s v)) =
    (2⁻¹ : ℂ) • (virasoroMode s n v + ((ε : ℤ) : ℂ) • parity s (virasoroMode s n v))
  have h : parity s (virasoroMode s n v) = virasoroMode s n (parity s v) :=
    LinearMap.congr_fun (parity_mul_virasoroMode s n) v
  rw [h, map_smul, map_add, map_smul]

/-- The energies of the states are at least zero. -/
theorem exists_energy (s : FermionSector) (S : Finset ℕ) : ∃ w : ℝ, 0 ≤ w ∧
    vacuumEnergy s.shift + ∑ n ∈ S, (n + s.shift / 2 : ℂ) = w := by
  cases s
  · obtain ⟨m, hm⟩ := exists_energy_neveuSchwarz S
    exact ⟨m / 2, by positivity, hm.trans (by push_cast; rfl)⟩
  · obtain ⟨m, hm⟩ := exists_energy_ramond S
    exact ⟨16⁻¹ + m, by positivity, hm.trans (by push_cast; rfl)⟩

/-- The energy `L_0` has a basis of eigenvectors with eigenvalues at least zero. -/
theorem isNonneg_partMode (s : FermionSector) (ε : ℤˣ) : IsNonneg (partMode s ε 0) := by
  refine isNonneg_of_span
    (s := Set.range fun S => toPart s ε (state s.shift (op s) (vacuum s) S)) ?_ ?_
  · have h := congrArg (Submodule.map (toPart s ε)) (span_state s)
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.2] at h
    exacts [h, fun v => ⟨v, toPart_apply_coe v⟩]
  · rintro _ ⟨S, rfl⟩
    obtain ⟨w, hw, h⟩ := exists_energy s S
    refine ⟨w, hw, ?_⟩
    rw [partMode_toPart, (isFock s).virasoro_zero_state (isVirasoro s), h, map_smul]

/-- The Virasoro operators `L_n` with `n ≥ -1` kill the vacuum of a Neveu–Schwarz Fock space. -/
theorem virasoro_vacuum {V : Type*} [AddCommGroup V] [Module ℂ V] {ψ L : ℤ → Module.End ℂ V} {Ω : V}
    (H : IsFock 1 ψ Ω) (hL : IsVirasoro 1 ψ L) {n : ℤ} (hn : -1 ≤ n) : L n Ω = 0 := by
  rcases hn.eq_or_lt with rfl | hn
  · have h (k : ℤ) : term 1 ψ (-1) k Ω = 0 := by
      rw [term, orderConstant, if_neg (by omega), zero_smul, sub_zero, LinearMap.smul_apply,
        Module.End.mul_apply]
      rcases lt_trichotomy k (-1) with hk | rfl | hk
      · have h1 := LinearMap.congr_fun (H.anticomm (-1 - k - 1) k) Ω
        rw [if_neg (by omega), LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
          H.apply_vacuum (-1 - k - 1) (by omega), map_zero, add_zero, zero_smul] at h1
        rw [h1, LinearMap.zero_apply, smul_zero]
      · norm_num
      · rw [H.apply_vacuum k (by omega), map_zero, smul_zero]
    rw [hL (-1) Ω 0 fun k _ => h k, Finset.sum_eq_zero fun k _ => h k, if_neg (by omega), zero_smul,
      add_zero]
  rcases (Int.add_one_le_iff.2 hn).eq_or_lt with h | h
  · obtain rfl : n = 0 := by omega
    rw [H.virasoro_zero_vacuum hL, vacuumEnergy, if_neg one_ne_zero, zero_smul]
  · exact H.virasoro_vacuum hL (by omega)

end ComplementaryLemmas.RationalCFT
