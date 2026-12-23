/-
The global coordinate of a surface of genus zero with two marked points.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Series
import Canon.Lemmas.ConformalBlock.GenusZero.Basic

/-!
# The global coordinate at two points

On a compact connected Riemann surface without holomorphic forms a function with a simple pole at
one of two points vanishes to exactly first order at the other, and with its inverse generates the
functions holomorphic off the two.  So after a change of variable at each point their expansions
are the pairs `(t ^ n, t ^ (-n))`.

## Main results

* `CFT.InsertionData.eq_zero_of_vanishesBelow`.
* `CFT.InsertionData.exists_expansions_eq_span_monomials`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra

namespace CFT.Propagation.VanishesBelow

variable {a : ℤ} {f : LaurentSeries ℂ}

/-- The lowest coefficient of a power. -/
theorem pow (hf : VanishesBelow a f) (n : ℕ) :
    VanishesBelow (n * a) (f ^ n) ∧ (f ^ n).coeff (n * a) = f.coeff a ^ n := by
  induction n with
  | zero =>
    refine ⟨fun m hm => ?_, by simp⟩
    rw [pow_zero, HahnSeries.coeff_one, if_neg]
    simp only [Nat.cast_zero, zero_mul] at hm
    omega
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_one_mul]
    exact ⟨ih.1.mul hf, by rw [ih.1.coeff_mul hf, ih.2]⟩

/-- Powers of a family with a simple pole at a point remove the pole there of any family. -/
theorem exists_sub_pow {κ : Type*} (y : κ → LaurentSeries ℂ) (j : κ)
    (hy : VanishesBelow (-1) (y j)) (hy1 : (y j).coeff (-1) ≠ 0) (x : κ → LaurentSeries ℂ) :
    ∃ z ∈ Submodule.span ℂ (range fun n : ℕ => y ^ n), VanishesBelow 0 (x j - z j) := by
  suffices h : ∀ (N : ℕ) (x : κ → LaurentSeries ℂ), VanishesBelow (-N) (x j) →
      ∃ z ∈ Submodule.span ℂ (range fun n : ℕ => y ^ n), VanishesBelow 0 (x j - z j) from
    h (-(x j).order).toNat x fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  intro N
  induction N with
  | zero => exact fun x hx => ⟨0, zero_mem _, by simpa using hx⟩
  | succ N ih =>
    intro x hx
    obtain ⟨hp, hpc⟩ := hy.pow (N + 1)
    set m : ℤ := ((N + 1 : ℕ) : ℤ) * -1 with hm
    set r := (x j).coeff m / (y j ^ (N + 1)).coeff m
    obtain ⟨z, hz, hzj⟩ := ih (x - r • y ^ (N + 1)) fun k hk => by
      rw [Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, HahnSeries.coeff_sub, HahnSeries.coeff_smul,
        smul_eq_mul]
      rcases (show k < m ∨ k = m by push_cast at hm; omega) with hk' | rfl
      · rw [hx k (by omega), hp k hk', mul_zero, sub_zero]
      · rw [div_mul_cancel₀ _ (by rw [hpc]; exact pow_ne_zero _ hy1), sub_self]
    refine ⟨z + r • y ^ (N + 1),
      add_mem hz (Submodule.smul_mem _ _ (Submodule.subset_span ⟨N + 1, rfl⟩)), ?_⟩
    rw [Pi.add_apply, add_comm, ← sub_sub]
    exact hzj

end CFT.Propagation.VanishesBelow

namespace CFT.InsertionData

open Propagation LaurentSeries

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] (P : InsertionData X ι)
  (hX : RiemannSurface.holomorphicOneForms X = ⊥)

include hX

/-- **A function without poles is constant**: if its expansion vanishes at one point it is zero. -/
theorem eq_zero_of_vanishesBelow {c : ι → LaurentSeries ℂ} (hc : c ∈ P.expansions)
    (h0 : ∀ i, VanishesBelow 0 (c i)) {j : ι} (hj : VanishesBelow 1 (c j)) : c = 0 := by
  refine P.eq_zero_of_apply_eq_zero hc (j := j) (HahnSeries.ext <| funext fun m => ?_)
  suffices h : ∀ k : ℕ, VanishesBelow (k + 1) (c j) from h m.toNat m (by omega)
  intro k
  induction k with
  | zero => simpa using hj
  | succ k ih =>
    obtain ⟨e, he, hej⟩ :=
      P.exists_expansions_polar hX (Pi.single j (HahnSeries.single (-((k : ℤ) + 1)) 1))
    have hne : ∀ i, i ≠ j → VanishesBelow 0 (e i) := fun i hi => by
      simpa [Pi.single_eq_of_ne hi] using hej i
    have hpole : VanishesBelow (-((k : ℤ) + 1)) (e j) ∧ (e j).coeff (-((k : ℤ) + 1)) = 1 := by
      have h : ∀ m < 0, (e j).coeff m = if m = -((k : ℤ) + 1) then 1 else 0 := fun m hm => by
        have h := hej j m hm
        rw [Pi.single_eq_same, HahnSeries.coeff_sub, sub_eq_zero, HahnSeries.coeff_single] at h
        rw [h]
        split_ifs <;> rfl
      exact ⟨fun m hm => by rw [h m (by omega), if_neg (by omega)],
        by rw [h _ (by omega), if_pos rfl]⟩
    have hres := P.sum_residuePairing_eq_zero hc he
    rw [Finset.sum_eq_single j (fun i _ hi => (h0 i).residue_nonneg (hne i hi))
      (fun h => absurd (Finset.mem_univ j) h), ih.residue_eq hpole.1 (add_neg_cancel _), hpole.2,
      mul_one] at hres
    intro m hm
    rcases (show m < (k : ℤ) + 1 ∨ m = (k : ℤ) + 1 by push_cast at hm; omega) with hm | rfl
    · exact ih m hm
    · exact (mul_eq_zero.1 hres).resolve_left (Int.cast_ne_zero.2 (by omega))

omit [CompactSpace X] [ConnectedSpace X] [Fintype ι] [DecidableEq ι] hX in
/-- The powers of a function are functions. -/
theorem pow_mem_expansions {c : ι → LaurentSeries ℂ} (hc : c ∈ P.expansions) (n : ℕ) :
    c ^ n ∈ P.expansions := by
  induction n with
  | zero => rw [pow_zero]; exact P.one_mem_expansions
  | succ n ih => rw [pow_succ]; exact P.mul_mem_expansions ih hc

omit [ConnectedSpace X] in
/-- A function with a simple pole at a point, zero at another and no other pole. -/
theorem exists_simplePole (j k : ι) (h : k ≠ j) :
    ∃ c ∈ P.expansions, VanishesBelow (-1) (c j) ∧ (c j).coeff (-1) = 1 ∧
      VanishesBelow 1 (c k) ∧ ∀ i, i ≠ j → VanishesBelow 0 (c i) := by
  obtain ⟨c, hc, hcp⟩ := P.exists_expansions_polar hX (Pi.single j (HahnSeries.single (-1) 1))
  have hne : ∀ i, i ≠ j → VanishesBelow 0 (c i) := fun i hi => by
    simpa [Pi.single_eq_of_ne hi] using hcp i
  have hneg : ∀ i, ∀ m < 0, ((c - (c k).coeff 0 • 1) i).coeff m = (c i).coeff m :=
    fun i m hm => by simp [HahnSeries.coeff_one, hm.ne]
  have hj : ∀ m < 0, (c j).coeff m = if m = -1 then 1 else 0 := fun m hm => by
    have h := hcp j m hm
    rw [Pi.single_eq_same, HahnSeries.coeff_sub, sub_eq_zero, HahnSeries.coeff_single] at h
    rw [h]
    split_ifs <;> rfl
  refine ⟨c - (c k).coeff 0 • 1, sub_mem hc (Submodule.smul_mem _ _ P.one_mem_expansions),
    fun m hm => ?_, ?_, fun m hm => ?_, fun i hi m hm => ?_⟩
  · rw [hneg j m (by omega), hj m (by omega), if_neg (by omega)]
  · rw [hneg j _ (by omega), hj _ (by omega), if_pos rfl]
  · rcases (show m < 0 ∨ m = 0 by omega) with hm | rfl
    · rw [hneg k m hm, hne k h m hm]
    · simp
  · rw [hneg i m hm, hne i hi m hm]

omit [Fintype ι] [DecidableEq ι]

variable [Unique ι]

/-- **The global coordinate.**  After changes of variable at two points of a surface of genus zero
the expansions of the functions holomorphic off them are spanned by the pairs of opposite powers
of the variable. -/
theorem exists_expansions_eq_span_monomials (P : InsertionData X (Option ι)) :
    ∃ σ τ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ,
      (∀ N, ∀ f ∈ orderFrom ℂ N, σ f ∈ orderFrom ℂ N) ∧ (σ (HahnSeries.single 1 1)).coeff 1 ≠ 0 ∧
      (∀ N, ∀ f ∈ orderFrom ℂ N, τ f ∈ orderFrom ℂ N) ∧ (τ (HahnSeries.single 1 1)).coeff 1 ≠ 0 ∧
      P.expansions = Submodule.span ℂ (range fun (m : ℤ) (j : Option ι) =>
        j.elim (σ (HahnSeries.single m 1)) fun _ => τ (HahnSeries.single (-m) 1)) := by
  classical
  have := Fintype.ofFinite ι
  set p : Option ι := some default
  have hall : ∀ {Q : Option ι → Prop}, Q none → Q p → ∀ j, Q j := fun {Q} h0 h1 j => by
    cases j with
    | none => exact h0
    | some i => rw [Unique.eq_default i]; exact h1
  obtain ⟨c, hc, hcp, hcp1, hcq, -⟩ := P.exists_simplePole hX p none (by simp [p])
  obtain ⟨d, hd, hdq, hdq1, hdp, -⟩ := P.exists_simplePole hX none p (by simp [p])
  have hcd0 : ∀ j, VanishesBelow 0 ((c * d) j) :=
    hall (by simpa using hcq.mul hdq) (by simpa using hcp.mul hdp)
  set C : ℂ → Option ι → LaurentSeries ℂ := fun z _ => HahnSeries.single 0 z
  have hC : ∀ z, C z ∈ P.expansions := fun z => by
    convert Submodule.smul_mem _ z P.one_mem_expansions using 1
    ext j m
    simp [C, HahnSeries.coeff_single, HahnSeries.coeff_one]
  have hconst : ∀ y ∈ P.expansions, (∀ j, VanishesBelow 0 (y j)) →
      y = C ((y none).coeff 0) := fun y hy hy0 => by
    refine sub_eq_zero.1 (P.eq_zero_of_vanishesBelow hX (sub_mem hy (hC _)) (fun j m hm => ?_)
      (j := none) (hy0 none).sub_const)
    rw [Pi.sub_apply, HahnSeries.coeff_sub, hy0 j m hm, HahnSeries.coeff_single_of_ne hm.ne,
      sub_zero]
  set r := ((c * d) none).coeff 0
  have hcd : c * d = C r := hconst _ (P.mul_mem_expansions hc hd) hcd0
  have hr : r ≠ 0 := fun h => by
    have h0 : c none * d none = 0 := by
      rw [← Pi.mul_apply, hcd, h]
      simp [C]
    rcases mul_eq_zero.1 h0 with h | h
    · have := P.eq_zero_of_apply_eq_zero hc h
      simp [this] at hcp1
    · simp [h] at hdq1
  have hrq : (c none).coeff 1 = r := by
    have h := hcq.coeff_mul hdq
    rw [hdq1, mul_one] at h
    exact h.symm.trans (by norm_num [r])
  have hrp : (d p).coeff 1 = r := by
    have h := hcp.coeff_mul hdp
    rw [hcp1, one_mul, ← Pi.mul_apply, hcd] at h
    exact h.symm.trans (by simp [C])
  set e := C r⁻¹ * d with he
  have hcoeff : ∀ j m, (e j).coeff m = r⁻¹ * (d j).coeff m := fun j m => by
    simp [e, C]
  have hce : c * e = 1 := by
    rw [he, mul_left_comm, hcd]
    funext j
    simp [C, hr, HahnSeries.single_mul_single]
  have hep : VanishesBelow 1 (e p) := fun m hm => by rw [hcoeff, hdp m hm, mul_zero]
  obtain ⟨σ, hσ, hσt⟩ := exists_algHom_single_eq (φ := c none) hcq (hrq ▸ hr)
  obtain ⟨τ, hτ, hτt⟩ := exists_algHom_single_eq (φ := e p) hep
    (by rw [hcoeff, hrp, inv_mul_cancel₀ hr]; exact one_ne_zero)
  have hnat : ∀ (f : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ) (k : ℕ),
      f (HahnSeries.single (k : ℤ) 1) = f (HahnSeries.single 1 1) ^ k := fun f k => by
    rw [← map_pow, HahnSeries.single_pow, one_pow, nsmul_one]
  have hinv : ∀ (f : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ) (u : LaurentSeries ℂ),
      f (HahnSeries.single 1 1) * u = 1 → f (HahnSeries.single (-1) 1) = u := fun f u h => by
    refine mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) ?_
    rw [h, ← map_mul, HahnSeries.single_mul_single, add_neg_cancel, one_mul,
      HahnSeries.single_zero_one, map_one]
  have hneg : ∀ (f : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ) (k : ℕ),
      f (HahnSeries.single (-(k : ℤ)) 1) = f (HahnSeries.single (-1) 1) ^ k := fun f k => by
    rw [← map_pow, HahnSeries.single_pow, one_pow]
    simp
  have hσi : σ (HahnSeries.single (-1) 1) = e none :=
    hinv σ _ (by rw [hσt, ← Pi.mul_apply, hce, Pi.one_apply])
  have hτi : τ (HahnSeries.single (-1) 1) = c p :=
    hinv τ _ (by rw [hτt, mul_comm, ← Pi.mul_apply, hce, Pi.one_apply])
  set W := Submodule.span ℂ (range fun (m : ℤ) (j : Option ι) =>
    j.elim (σ (HahnSeries.single m 1)) fun _ => τ (HahnSeries.single (-m) 1))
  have hcW : ∀ k : ℕ, c ^ k ∈ W := fun k => Submodule.subset_span ⟨k, funext <| hall
    (by simp [hnat σ k, hσt]) (by simp [p, hneg τ k, hτi])⟩
  have heW : ∀ k : ℕ, e ^ k ∈ W := fun k => Submodule.subset_span ⟨-k, funext <| hall
    (by simp [hneg σ k, hσi]) (by simp [p, hnat τ k, hτt])⟩
  have he' : e ∈ P.expansions := P.mul_mem_expansions (hC _) hd
  refine ⟨σ, τ, hσ, by rw [hσt, hrq]; exact hr, hτ, by rw [hτt, hcoeff, hrp, inv_mul_cancel₀ hr]; exact one_ne_zero, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨z₁, hz₁, hxz₁⟩ := VanishesBelow.exists_sub_pow e none
      (fun m hm => by rw [hcoeff, hdq m hm, mul_zero]) (by simp [hcoeff, hdq1, hr]) x
    obtain ⟨z₂, hz₂, hxz₂⟩ := VanishesBelow.exists_sub_pow c p hcp (by simp [hcp1]) (x - z₁)
    have hz₁O : z₁ ∈ P.expansions :=
      Submodule.span_le.2 (range_subset_iff.2 (P.pow_mem_expansions he')) hz₁
    have hz₂O : z₂ ∈ P.expansions :=
      Submodule.span_le.2 (range_subset_iff.2 (P.pow_mem_expansions hc)) hz₂
    have hz₁W : z₁ ∈ W := Submodule.span_le.2 (range_subset_iff.2 heW) hz₁
    have hz₂W : z₂ ∈ W := Submodule.span_le.2 (range_subset_iff.2 hcW) hz₂
    have hz₂q : z₂ none ∈ (powerSubmodule : Submodule ℂ (LaurentSeries ℂ)) := by
      clear hxz₂ hz₂O hz₂W
      induction hz₂ using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨k, rfl⟩ := hz
        exact fun m hm => (hcq.pow k).1 m (by omega)
      | zero => exact zero_mem _
      | add u w _ _ hu hw => exact add_mem hu hw
      | smul t u _ hu => exact Submodule.smul_mem _ t hu
    set y := x - z₁ - z₂ with hy
    have hy0 : ∀ j, VanishesBelow 0 (y j) := hall (fun m hm => by
      rw [hy, Pi.sub_apply, Pi.sub_apply, HahnSeries.coeff_sub, hxz₁ m hm, hz₂q m hm, sub_zero])
      hxz₂
    rw [show x = y + z₁ + z₂ by rw [hy]; abel]
    refine add_mem (add_mem ?_ hz₁W) hz₂W
    rw [hconst y (sub_mem (sub_mem hx hz₁O) hz₂O) hy0]
    convert W.smul_mem ((y none).coeff 0) (hcW 0) using 1
    ext j m
    simp [C, HahnSeries.coeff_single, HahnSeries.coeff_one]
  · refine Submodule.span_le.2 (range_subset_iff.2 fun m => ?_)
    obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
    · have h : (fun j : Option ι => j.elim (σ (HahnSeries.single (k : ℤ) 1))
          fun _ => τ (HahnSeries.single (-(k : ℤ)) 1)) = c ^ k :=
        funext <| hall (by simp [hnat σ k, hσt]) (by simp [p, hneg τ k, hτi])
      exact (congrArg (· ∈ P.expansions) h).mpr (P.pow_mem_expansions hc k)
    · have h : (fun j : Option ι => j.elim (σ (HahnSeries.single (-(k : ℤ)) 1))
          fun _ => τ (HahnSeries.single (- -(k : ℤ)) 1)) = e ^ k :=
        funext <| hall (by simp [hneg σ k, hσi]) (by simp [p, hnat τ k, hτt])
      exact (congrArg (· ∈ P.expansions) h).mpr (P.pow_mem_expansions he' k)

end CFT.InsertionData
