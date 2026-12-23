import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.FibreCalculus
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Setting
import Canon.CobordismGeneral.FramedFunctions.Proofs.PositionCriteria

/-!
# Reducible critical points

A critical point whose first level is in position and which is not excluded is in position or has
a nondegenerate block in position, over which the family reduces to one in fewer variables.
Conversely position excludes nothing.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.isExcludedAt_iff_hasPositiveComplement`.
* `CobordismGeneral.FramedFunctions.Euclidean.IsPositionedAt.reducible`.
* `CobordismGeneral.FramedFunctions.Euclidean.IsPositionedAt.isExcludedAt`.
-/

open Set Canon.Bordism

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n l : ℕ} {f : Point (n + 1) l → ℝ} {ω : Label (n + 1) l} {U : Set (Point (n + 1) l)}
  {q : Point (n + 1) l}

/-- Being excluded is the positive complement of the first vector at the first coordinate. -/
theorem isExcludedAt_iff_hasPositiveComplement : IsExcludedAt f q ↔
    HasPositiveComplement (fibreDeriv (fibreDeriv f) q) (Pi.single 0 1) 0 :=
  ⟨fun h j hj hjn ↦ h j hjn hj, fun h j hjn hj ↦ h j hj hjn⟩

/-- **Reducible points.** A point with the first level in position which is not excluded is in
position or has a nondegenerate block in position. -/
theorem IsPositionedAt.reducible (h : IsPositionedAt f ω 1 q) (he : IsExcludedAt f q)
    (hf : IsSmoothAlongFibres f U) (hq : q ∈ U) :
    IsPositionedAt f ω (n + 1) q ∨ ∃ m, 1 ≤ m ∧ m < n + 1 ∧ IsPositionedAt f ω m q ∧
      ∀ y ∈ flag (n + 1) m, (∀ v ∈ flag (n + 1) m, fibreDeriv (fibreDeriv f) q y v = 0) →
        y = 0 := by
  have hpos : HasPositiveComplement (fibreDeriv (fibreDeriv f) q)
      (Pi.single (⟨0, n.succ_pos⟩ : Fin (n + 1)) 1) ⟨0, n.succ_pos⟩ :=
    isExcludedAt_iff_hasPositiveComplement.1 he
  refine ((h 0 Nat.zero_lt_one).isInPosition_or_exists_regular n.succ_pos
    (fibreDeriv_fibreDeriv_comm hf hq) hpos).elim .inl fun ⟨m, hm, hmn, hp, hreg⟩ ↦ ?_
  rcases hmn.eq_or_lt with rfl | hlt
  exacts [.inl hp, .inr ⟨m, hm, hlt, hp, hreg⟩]

/-- **Position excludes nothing.** -/
theorem IsPositionedAt.isExcludedAt (h : IsPositionedAt f ω (n + 1) q)
    (hf : IsSmoothAlongFibres f U) (hq : q ∈ U) : IsExcludedAt f q := by
  intro j hj hj1 hk u hu hu0 hne
  set H := fibreDeriv (fibreDeriv f) q
  set e : Fin (n + 1) → ℝ := Pi.single 0 1
  have hsymm := fibreDeriv_fibreDeriv_comm hf hq
  have he1 : e ∈ flag (n + 1) 1 := fun i hi ↦ Pi.single_eq_of_ne (fun h ↦ by simp [h] at hi) _
  have hene : e ≠ 0 := fun h ↦ by simpa [e] using congrFun h 0
  -- by induction on the level containing the vector
  induction j generalizing u with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact absurd (funext fun i ↦ by
        rcases eq_or_ne i 0 with rfl | hi
        · exact hu0
        · exact hu i (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h))) hne
    have hkj : ∀ v ∈ flag (n + 1) j, H e v = 0 := fun v hv ↦ hk v (flag_mono j.le_succ hv)
    have hej : e ∈ flag (n + 1) (j + 1) := flag_mono (Nat.le_add_left 1 j) he1
    by_cases hlow : u ∈ flag (n + 1) j
    · exact ih (by omega) hj0 u hlow hu0 hne hkj
    have huj : u ⟨j, by omega⟩ ≠ 0 := fun h0 ↦ hlow fun i hi ↦ by
      rcases hi.eq_or_lt with h' | h'
      · rwa [show i = ⟨j, by omega⟩ from Fin.ext h'.symm]
      · exact hu i h'
    -- otherwise the vector is a pivot and a vector of the level below
    obtain ⟨p, hp, hp0, hpv⟩ : ∃ p ∈ flag (n + 1) j, p 0 = 0 ∧
        ∀ v ∈ flag (n + 1) j, v 0 = 0 → H (u - p) v = 0 := by
      let W : Submodule ℝ (Fin (n + 1) → ℝ) :=
        flag (n + 1) j ⊓ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0)
      let B : W →ₗ[ℝ] Module.Dual ℝ W :=
        { toFun := fun w ↦ (H (w : Fin (n + 1) → ℝ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ).comp W.subtype
          map_add' := fun w w' ↦ by ext; simp
          map_smul' := fun r w ↦ by ext; simp }
      have hB : Function.Injective B := (injective_iff_map_eq_zero B).2 fun w hw ↦ by
        by_contra hw0
        have hww : H (w : Fin (n + 1) → ℝ) w = 0 := LinearMap.congr_fun hw w
        exact (ih (by omega) hj0 w w.2.1 w.2.2 (fun h0 ↦ hw0 (Subtype.ext h0)) hkj).ne' hww
      obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq).symm).1 hB
        ((H u : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ).comp W.subtype)
      refine ⟨p, p.2.1, p.2.2, fun v hv hv0 ↦ ?_⟩
      have := LinearMap.congr_fun hp ⟨v, hv, hv0⟩
      simp only [map_sub, sub_apply, sub_eq_zero]
      exact this.symm
    have hpiv : IsPivot H j (u - p) := by
      refine ⟨(flag (n + 1) (j + 1)).sub_mem hu (flag_mono j.le_succ hp), fun v hv ↦ ?_⟩
      rw [show v = (v - v 0 • e) + v 0 • e by abel, map_add, map_smul,
        hpv _ ((flag (n + 1) j).sub_mem hv ((flag (n + 1) j).smul_mem _ (flag_mono hj0 he1)))
          (by simp [e]), hsymm _ e,
        hk _ ((flag (n + 1) (j + 1)).sub_mem hu (flag_mono j.le_succ hp))]
      simp
    have hpos := (h j (by omega)).pivot_pos (j := (⟨j, by omega⟩ : Fin (n + 1)))
      (flag_mono hj0 he1) hk hene (u := (u ⟨j, by omega⟩)⁻¹ • (u - p))
      ⟨(flag (n + 1) (j + 1)).smul_mem _ hpiv.1, fun v hv ↦ by
        rw [map_smul, smul_apply, hpiv.2 v hv, smul_zero]⟩
      (by simp [hp ⟨j, by omega⟩ le_rfl, huj])
    have hpp : 0 ≤ H p p := by
      rcases eq_or_ne p 0 with rfl | hp'
      · simp
      · exact (ih (by omega) hj0 p hp hp0 hp' hkj).le
    have hval : H u u = H (u - p) (u - p) + H p p := by
      have hc : H (u - p) p = 0 := hpiv.2 p hp
      have hc' : H p (u - p) = 0 := by rw [hsymm]; exact hc
      conv_lhs => rw [← sub_add_cancel u p]
      simp only [map_add, add_apply, hc, hc']
      ring
    have hup : 0 < H (u - p) (u - p) := by
      simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc] at hpos
      exact (pos_iff_pos_of_mul_pos hpos).1 (mul_self_pos.2 (inv_ne_zero huj))
    linarith

end CobordismGeneral.FramedFunctions.Euclidean
