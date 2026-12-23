/-
Substitution of deep elements into the lower central series.
-/
import Canon.Lemmas.Braid.GammaGroup.LowerCentral

/-!
# Substitution of deep elements

Two homomorphisms which differ by the term `i` of the lower central series on generators differ by
the term `i + j` on the term `j`, both numbered from `0`.  For braids this is the statement that a
leaf may be changed by a loop of depth `i` at the cost of depth `i + j`.

## Main results

* `Subgroup.map_mul_inv_map_mem_lowerCentralSeries`: on generators suffices.
* `Subgroup.map_mul_inv_map_mem_lowerCentralSeries_add`: on the term `j`.
-/

open scoped commutatorElement

namespace Subgroup

variable {G H : Type*} [Group G] [Group H] {φ ψ : G →* H} {i : ℕ}

/-- Homomorphisms that differ by the term `i` on generators differ by it everywhere. -/
theorem map_mul_inv_map_mem_lowerCentralSeries {S : Set G} (hS : closure S = ⊤)
    (h : ∀ s ∈ S, φ s * (ψ s)⁻¹ ∈ (⊤ : Subgroup H).lowerCentralSeries i) (x : G) :
    φ x * (ψ x)⁻¹ ∈ (⊤ : Subgroup H).lowerCentralSeries i := by
  set π := QuotientGroup.mk' ((⊤ : Subgroup H).lowerCentralSeries i)
  have key : ∀ y, φ y * (ψ y)⁻¹ ∈ (⊤ : Subgroup H).lowerCentralSeries i ↔
      π.comp φ y = π.comp ψ y := fun y => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← mul_inv_eq_one, ← π.map_inv, ← π.map_mul,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact (key x).2 (DFunLike.congr_fun
    (MonoidHom.eq_of_eqOn_dense hS fun s hs => (key s).1 (h s hs)) x)

/-- **Substitution**: homomorphisms that differ by the term `i` differ on the term `j` by the
term `i + j`. -/
theorem map_mul_inv_map_mem_lowerCentralSeries_add
    (h : ∀ x, φ x * (ψ x)⁻¹ ∈ (⊤ : Subgroup H).lowerCentralSeries i) (j : ℕ) :
    ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries j,
      φ x * (ψ x)⁻¹ ∈ (⊤ : Subgroup H).lowerCentralSeries (i + j) := by
  induction j with
  | zero => exact fun x _ => h x
  | succ j ih =>
    let π := QuotientGroup.mk' ((⊤ : Subgroup H).lowerCentralSeries (i + (j + 1)))
    have hker : ∀ z, φ z * (ψ z)⁻¹ ∈ (⊤ : Subgroup H).lowerCentralSeries (i + (j + 1)) ↔
        z ∈ (π.comp φ).eqLocus (π.comp ψ) := fun z => by
      show _ ↔ π (φ z) = π (ψ z)
      rw [← mul_inv_eq_one, ← π.map_inv, ← π.map_mul, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
    have hcomm : ∀ {p q : ℕ} {x y : H}, x ∈ (⊤ : Subgroup H).lowerCentralSeries p →
        y ∈ (⊤ : Subgroup H).lowerCentralSeries q → i + (j + 1) ≤ p + q + 1 →
        π x * π y = π y * π x := fun hx hy hle => by
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact lowerCentralSeries_antitone _ hle
        (commutator_lowerCentralSeries_le _ _ _ (commutator_mem_commutator hx hy))
    intro z hz
    rw [hker]
    refine (commutator_le.2 fun a ha b _ => ?_ :
      ⁅(⊤ : Subgroup G).lowerCentralSeries j, ⊤⁆ ≤ (π.comp φ).eqLocus (π.comp ψ)) hz
    show π (φ ⁅a, b⁆) = π (ψ ⁅a, b⁆)
    obtain ⟨c, hc, hca⟩ : ∃ c ∈ (⊤ : Subgroup H).lowerCentralSeries (i + j), φ a = c * ψ a :=
      ⟨_, ih a ha, by group⟩
    obtain ⟨d, hd, hdb⟩ : ∃ d ∈ (⊤ : Subgroup H).lowerCentralSeries i, φ b = d * ψ b :=
      ⟨_, h b, by group⟩
    have ha' : ψ a ∈ (⊤ : Subgroup H).lowerCentralSeries j :=
      map_mem_lowerCentralSeries ψ le_top ha
    have hab : ⁅ψ a, ψ b⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 1) :=
      commutator_mem_commutator ha' (mem_top _)
    have hc1 : ⁅π c, π (d * ψ b)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.2 (hcomm hc (q := 0) (mem_top _) (by omega))
    have hc2 : π c * π ⁅ψ a, d * ψ b⁆ = π ⁅ψ a, d * ψ b⁆ * π c :=
      hcomm hc (q := 0) (mem_top _) (by omega)
    have hd1 : ⁅π (ψ a), π d⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.2 (hcomm ha' hd (by omega))
    have hd2 : π d * π ⁅ψ a, ψ b⁆ = π ⁅ψ a, ψ b⁆ * π d := hcomm hd hab (by omega)
    rw [map_commutatorElement φ, hca, hdb, map_commutatorElement ψ]
    calc π ⁅c * ψ a, d * ψ b⁆
        = π c * π ⁅ψ a, d * ψ b⁆ * (π c)⁻¹ * ⁅π c, π (d * ψ b)⁆ := by
          simp only [commutatorElement_def, map_mul, map_inv]; group
      _ = π ⁅ψ a, d * ψ b⁆ := by rw [hc1, hc2, mul_one, mul_inv_cancel_right]
      _ = ⁅π (ψ a), π d⁆ * (π d * π ⁅ψ a, ψ b⁆ * (π d)⁻¹) := by
          simp only [commutatorElement_def, map_mul, map_inv]; group
      _ = π ⁅ψ a, ψ b⁆ := by rw [hd1, one_mul, hd2, mul_inv_cancel_right]

end Subgroup
