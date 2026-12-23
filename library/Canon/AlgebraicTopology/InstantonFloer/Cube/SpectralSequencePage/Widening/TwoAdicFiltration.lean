import Canon.AlgebraicTopology.InstantonFloer.Cube.SpectralSequencePage
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic


namespace InstantonFloer.SpectralSequencePageWideningFiltration

def twoAdicDifferential : ℤ × ℤ →+ ℤ × ℤ := (AddMonoidHom.inr ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ)

def twoAdicFiltration (p : ℤ) : AddSubgroup (ℤ × ℤ) :=
  (AddSubgroup.zmultiples ((2 : ℤ) ^ (-p).toNat)).prod
    (AddSubgroup.zmultiples ((2 : ℤ) ^ (-p).toNat))

theorem mem_twoAdicFiltration {p : ℤ} {x : ℤ × ℤ} :
    x ∈ twoAdicFiltration p ↔ (2 : ℤ) ^ (-p).toNat ∣ x.1 ∧ (2 : ℤ) ^ (-p).toNat ∣ x.2 := by
  rw [twoAdicFiltration, AddSubgroup.mem_prod, Int.mem_zmultiples_iff, Int.mem_zmultiples_iff]

theorem twoAdic_isFilteredDifferentialGroup :
    twoAdicDifferential.comp twoAdicDifferential = 0 ∧
      ∀ p : ℤ, twoAdicFiltration (p - 1) ≤ twoAdicFiltration p ∧
        twoAdicFiltration p ≤ (twoAdicFiltration p).comap twoAdicDifferential := by
  refine ⟨AddMonoidHom.ext fun _ => rfl, fun p => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · have hle : (2 : ℤ) ^ (-p).toNat ∣ 2 ^ (-(p - 1)).toNat := pow_dvd_pow 2 (by omega)
    obtain ⟨h1, h2⟩ := mem_twoAdicFiltration.1 hx
    exact mem_twoAdicFiltration.2 ⟨hle.trans h1, hle.trans h2⟩
  · exact AddSubgroup.mem_comap.2
      (mem_twoAdicFiltration.2 ⟨dvd_zero _, (mem_twoAdicFiltration.1 hx).1⟩)

theorem twoAdicFiltration_ne_bot : ∀ p : ℤ, twoAdicFiltration p ≠ ⊥ := by
  intro p h
  have hx : ((2 : ℤ) ^ (-p).toNat, (0 : ℤ)) ∈ twoAdicFiltration p :=
    mem_twoAdicFiltration.2 ⟨dvd_rfl, dvd_zero _⟩
  rw [h, AddSubgroup.mem_bot, Prod.mk_eq_zero] at hx
  exact pow_ne_zero _ two_ne_zero hx.1

theorem not_forall_twoAdicFiltration_eq_bot :
    ¬ ∀ p : ℤ, p < 0 → twoAdicFiltration p = ⊥ :=
  fun h => twoAdicFiltration_ne_bot (-1) (h (-1) (by norm_num))

theorem mem_filtrationCycles_zero (p : ℤ) :
    ((2 : ℤ) ^ (-p).toNat, (0 : ℤ)) ∈
      twoAdicDifferential.filtrationCycles twoAdicFiltration 0 p := by
  refine AddSubgroup.mem_inf.2 ⟨mem_twoAdicFiltration.2 ⟨dvd_rfl, dvd_zero _⟩,
    AddSubgroup.mem_comap.2 (mem_twoAdicFiltration.2 ⟨dvd_zero _, ?_⟩)⟩
  show (2 : ℤ) ^ (-(p - ((0 : ℕ) : ℤ))).toNat ∣ 2 ^ (-p).toNat
  rw [Nat.cast_zero, sub_zero]

theorem filtrationPage_zero_ne_zero_of_neg :
    ∀ p : ℤ, p < 0 →
      (QuotientAddGroup.mk ⟨((2 : ℤ) ^ (-p).toNat, (0 : ℤ)), mem_filtrationCycles_zero p⟩ :
        twoAdicDifferential.FiltrationPage twoAdicFiltration 0 p) ≠ 0 := by
  intro p hp
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  intro h
  obtain ⟨y, hy, z, hz, hyz⟩ := AddSubgroup.mem_sup.1 h
  obtain ⟨w, -, rfl⟩ := AddSubgroup.mem_map.1 hz
  have hy1 := (mem_twoAdicFiltration.1 (AddSubgroup.mem_inf.1 hy).1).1
  have h1 : y.1 + (twoAdicDifferential w).1 = 2 ^ (-p).toNat := congrArg Prod.fst hyz
  have h2 : (twoAdicDifferential w).1 = 0 := rfl
  rw [h2, add_zero] at h1
  rw [h1] at hy1
  have h3 : (-(p - 1)).toNat = (-p).toNat + 1 := by omega
  rw [h3, pow_succ] at hy1
  have h4 := Int.le_of_dvd (by positivity) hy1
  have h5 : (0 : ℤ) < 2 ^ (-p).toNat := by positivity
  linarith

theorem cubeFiltration_eq_bot_of_neg {N : ℕ} (Cc : (Fin N → ℤ) → Type)
    [∀ w, AddCommGroup (Cc w)] (p : ℤ) (hp : p < 0) : cubeFiltration Cc p = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (AddSubgroup.mem_bot).2 ?_
  ext w
  exact hx w (hp.trans_le (Finset.sum_nonneg fun i _ => abs_nonneg _))

theorem cubeSpectralPage_eq_zero_of_neg {N : ℕ} (Cc : (Fin N → ℤ) → Type)
    [∀ w, AddCommGroup (Cc w)] (m : ∀ v u, Cc v →+ Cc u) (r : ℕ) (p : ℤ) (hp : p < 0)
    (x : CubeSpectralPage Cc m r p) : x = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hz := (AddSubgroup.mem_inf.1 z.2).1
  rw [cubeFiltration_eq_bot_of_neg Cc p hp, AddSubgroup.mem_bot] at hz
  rw [show z = 0 from Subtype.ext hz, QuotientAddGroup.mk_zero]

end InstantonFloer.SpectralSequencePageWideningFiltration
