/-
Classes of a bordered group for a pair of boundary circles.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.VerticalComponent
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Star
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.FibreDegree
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Meridian
import Canon.Lemmas.NormalSurfaces.SeifertClass.Reversal

/-!
# Classes for a pair of boundary circles

In a bordered Seifert group with planar base some class is one on one circle, minus one on another
and zero on the fibre and all other circles.  For two circles and a group that is not commutative a
class that is small on short generators is small on the fibre.

## Main results

* `LowDimensionalTopology.SeifertBordered.exists_pair_class`: the class.
* `LowDimensionalTopology.SeifertBordered.natAbs_fibre_le_of_generators`: the bound.
-/

open Multiplicative NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.SeifertBordered

variable {r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- **The class of a pair.** -/
theorem exists_pair_class {a b : Fin n} (hab : a ≠ b) :
    ∃ F : BorderedGroup true 0 n α β →* Multiplicative ℤ, F fibre = 1 ∧
      F (periph a) = ofAdd 1 ∧ F (periph b) = ofAdd (-1) ∧
      ∀ j, j ≠ a → j ≠ b → F (periph j) = 1 := by
  classical
  let v : Fin n → ℤ := fun j => if j = a then 1 else if j = b then -1 else 0
  let f : Gen true 0 (r + n) → Multiplicative ℤ :=
    Sum.elim (fun k => Fin.addCases (fun _ => 1) (fun j => ofAdd (v j)) k) fun _ => 1
  have hsum : ∑ j, v j = 0 := by
    have h : ∀ j, v j = (if j = a then (1 : ℤ) else 0) - if j = b then 1 else 0 := fun j => by
      by_cases ha : j = a
      · simp [v, ha, hab]
      · by_cases hb : j = b
        · simp [v, hb, hab.symm]
        · simp [v, ha, hb]
    simp [h, Finset.sum_sub_distrib]
  obtain ⟨F, hF, hFof⟩ := exists_base_hom (α := α) (β := β) f
    (by
      rw [baseWord_eq, surfaceWord_eq, map_mul, map_list_prod, map_list_prod, List.map_ofFn,
        List.map_ofFn]
      simp only [List.ofFn_zero, List.prod_nil, mul_one, List.prod_ofFn, Function.comp_def,
        coneGen, FreeGroup.lift_apply_of, Fin.prod_univ_add]
      simp [f, ← ofAdd_sum, hsum])
    fun i => by simp [f]
  refine ⟨F, hF, ?_, ?_, fun j ha hb => ?_⟩
  all_goals
    rw [periph, hFof]
    simp [f, v, hab.symm, *]

/-- A class that is not trivial is a multiple of a class onto the integers. -/
theorem exists_surjective_of_ne_one {G : Type*} [Group G] {φ : G →* Multiplicative ℤ}
    {g : G} (hg : φ g ≠ 1) :
    ∃ (m : ℕ) (ψ : G →* Multiplicative ℤ), 0 < m ∧ Function.Surjective ψ ∧
      ∀ x, φ x = ψ x ^ m := by
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic (AddSubgroup.toSubgroup.symm φ.range)
  have hmem : ∀ z : ℤ, ofAdd z ∈ φ.range ↔ a ∣ z := fun z => by
    rw [← Int.mem_zmultiples_iff, AddSubgroup.zmultiples_eq_closure, ← ha]
    rfl
  have ha0 : a ≠ 0 := fun h => hg <| by
    have := (hmem (φ g).toAdd).1 ⟨g, (ofAdd_toAdd _).symm⟩
    rw [h, zero_dvd_iff] at this
    exact toAdd.injective this
  have hd : ∀ x, (a.natAbs : ℤ) ∣ (φ x).toAdd := fun x =>
    Int.natAbs_dvd.2 ((hmem _).1 ⟨x, (ofAdd_toAdd _).symm⟩)
  have ha' : (a.natAbs : ℤ) ≠ 0 := by simpa using ha0
  refine ⟨a.natAbs, {
    toFun := fun x => ofAdd ((φ x).toAdd / a.natAbs)
    map_one' := by simp
    map_mul' := fun x y => by rw [map_mul, toAdd_mul, Int.add_ediv_of_dvd_left (hd x), ofAdd_add] },
    Int.natAbs_pos.2 ha0, fun z => ?_, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := (hmem ((a.natAbs : ℤ) * z.toAdd)).2
      ((Int.dvd_natAbs.2 dvd_rfl).mul_right _)
    exact ⟨x, toAdd.injective (by simpa [hx] using Int.mul_ediv_cancel_left z.toAdd ha')⟩
  · refine toAdd.injective ?_
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
    exact (Int.mul_ediv_cancel' (hd x)).symm

/-- **The fibre is small for two circles**, when the group is not commutative. -/
theorem natAbs_fibre_le_of_generators {κ : Type*} [Fintype κ] (hα : ∀ i, 2 ≤ α i)
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) (hn : n = 2)
    (hne : ∃ x y : BorderedGroup true 0 n α β, ¬ Commute x y)
    (φ : BorderedGroup true 0 n α β →* Multiplicative ℤ)
    {π : FreeGroup κ →* BorderedGroup true 0 n α β} (hπ : Function.Surjective π)
    {R : Set (FreeGroup κ)} (hker : π.ker ≤ Subgroup.normalClosure R) {M ℓ : ℕ}
    (hM : ∀ s, (φ (π (FreeGroup.of s))).toAdd.natAbs ≤ M)
    (hR : ∀ w ∈ R, π w = 1 ∧ ∃ L, FreeGroup.mk L = w ∧ L.length ≤ ℓ) :
    (φ fibre).toAdd.natAbs ≤ 2 * M * (Fintype.card κ * (2 * (ℓ * M) + 1)) := by
  subst hn
  by_cases hd : φ fibre = 1
  · simp [hd]
  obtain ⟨m, ψ, hm, hψ, hφψ⟩ := exists_surjective_of_ne_one hd
  have hr : 0 < r := by
    refine Nat.pos_of_ne_zero fun hr => ?_
    subst hr
    obtain ⟨x, y, hxy⟩ := hne
    obtain ⟨p, q, rfl⟩ := mem_peripheralSubgroup.1 (Fibred.mem_peripheralSubgroup_of_annulus 0 x)
    obtain ⟨p', q', rfl⟩ := mem_peripheralSubgroup.1 (Fibred.mem_peripheralSubgroup_of_annulus 0 y)
    have hc := commute_periph_fibre (ε := true) (g := 0) (α := α) (β := β) (0 : Fin 2)
    exact hxy (((Commute.zpow_zpow_self _ p p').mul_right (hc.zpow_zpow p q')).mul_left
      (((hc.symm).zpow_zpow q p').mul_right (Commute.zpow_zpow_self _ q q')))
  have hψd : ψ fibre ≠ 1 := fun h => hd (by rw [hφψ, h, one_pow])
  have hval : ∀ x, (φ x).toAdd.natAbs = m * (ψ x).toAdd.natAbs := fun x => by
    rw [hφψ, toAdd_pow, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  -- the multiple is below the bound of the generators
  have hmM : m ≤ M := by
    obtain ⟨s, hs⟩ : ∃ s, φ (π (FreeGroup.of s)) ≠ 1 := by
      by_contra! h
      obtain ⟨w, hw⟩ := hπ fibre
      exact hd (hw ▸ DFunLike.congr_fun (FreeGroup.ext_hom (φ.comp π) 1 h) w)
    refine le_trans ?_ ((hval _).symm.trans_le (hM s))
    refine Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 fun h => hs ?_)
    rw [hφψ, toAdd.injective (h.trans toAdd_one.symm), one_pow]
  have hb := natAbs_fibre_mul_le (n := 1) (fun i => two_pos.trans_le (hα i)) hco hψ hψd hπ hker
    (M := M) (ℓ := ℓ)
    (fun s => le_trans (Nat.le_mul_of_pos_left _ hm) ((hval _).symm.trans_le (hM s))) hR
  have hhalf : (1 / 2 : ℚ) ≤ ∑ i, (1 - 1 / (α i : ℚ)) := by
    have hterm : ∀ i, (1 / 2 : ℚ) ≤ 1 - 1 / (α i : ℚ) := fun i => by
      have h2 : (2 : ℚ) ≤ α i := by exact_mod_cast hα i
      have := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    exact (hterm ⟨0, hr⟩).trans (Finset.single_le_sum
      (fun i _ => le_trans (by norm_num) (hterm i)) (Finset.mem_univ _))
  set B : ℕ := Fintype.card κ * (2 * (ℓ * M) + 1)
  have hψb : ((ψ fibre).toAdd.natAbs : ℚ) ≤ (2 * B : ℕ) := by
    have h0 : (0 : ℚ) ≤ ((ψ fibre).toAdd.natAbs : ℚ) := Nat.cast_nonneg _
    push_cast at hb ⊢
    nlinarith [mul_le_mul_of_nonneg_left hhalf h0]
  rw [hval]
  calc m * (ψ fibre).toAdd.natAbs ≤ M * (2 * B) := Nat.mul_le_mul hmM (by exact_mod_cast hψb)
    _ = 2 * M * B := by ring

end LowDimensionalTopology.SeifertBordered
