/-
The group of the torus with one puncture is free on two generators.
-/
import Canon.Lemmas.FareySet.PuncturedTorus
import Mathlib.GroupTheory.CoprodI
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# The group of the torus with one puncture is free

The subgroup `FareySet.Modular.torusGroup` of the modular group is free on the two matrices that
pair the opposite sides of the ideal quadrilateral with the vertices `∞`, `-1`, `0`, `1`.  They play
ping-pong with the four arcs between these cusps; and the translation by one normalises the group
that they generate, which with it is the whole modular group.

## Main results

* `FareySet.Modular.sidePairing`: the two matrices.
* `FareySet.Modular.nonempty_freeGroup_mulEquiv_torusGroup`: the group is free.
-/

open scoped MatrixGroups Pointwise

open ModularGroup (S T)

namespace FareySet.Modular

/-- The matrices that carry the side `∞, -1` to the side `1, 0` and the side `1, ∞` to the side
`0, -1`. -/
def sidePairing : Fin 2 → torusGroup :=
  ![⟨mk 1 1 1 2 (by norm_num), mem_torusGroup.2 (by decide)⟩,
    ⟨mk 1 (-1) (-1) 2 (by norm_num), mem_torusGroup.2 (by decide)⟩]

/-- A property of the vector of a cusp up to sign is read, for the image of the cusp under a matrix,
on the image of the vector. -/
theorem vec_smul_iff {P : ℤ × ℤ → Prop} (hP : ∀ u, P (-u) ↔ P u) (g : SL(2, ℤ)) (x : Cusp) :
    P (vec (g • x)) ↔ P (act g (vec x)) :=
  (vec_smul g x).elim (fun h => h ▸ Iff.rfl) fun h => h ▸ hP _

/-- The arcs of the circle of the cusps from `0` to `1` and from `-1` to `0`, each with its first
end, by the vectors of their cusps. -/
def targetArc : Fin 2 → ℤ × ℤ → Prop :=
  ![fun u => 0 ≤ u.1 * u.2 ∧ u.1 * u.2 < u.2 * u.2,
    fun u => -(u.2 * u.2) ≤ u.1 * u.2 ∧ u.1 * u.2 < 0]

/-- The arcs from `∞` to `-1` and from `1` to `∞`. -/
def sourceArc : Fin 2 → ℤ × ℤ → Prop :=
  ![fun u => u.1 * u.2 < -(u.2 * u.2) ∨ u.2 = 0, fun u => u.2 * u.2 ≤ u.1 * u.2 ∧ u.2 ≠ 0]

/-- Each matrix carries the complement of its source onto its target. -/
theorem arc_act (i : Fin 2) {u : ℤ × ℤ} (hu : u ≠ 0) :
    (¬ sourceArc i u → targetArc i (act (sidePairing i) u)) ∧
      (¬ targetArc i u → sourceArc i (act (sidePairing i)⁻¹ u)) := by
  obtain ⟨p, q⟩ := u
  have h₀ : 0 < p * p + q * q := by
    by_contra h
    have hp : p = 0 := by nlinarith [mul_self_nonneg p, mul_self_nonneg q]
    have hq : q = 0 := by nlinarith [mul_self_nonneg p, mul_self_nonneg q]
    exact hu (by rw [hp, hq]; rfl)
  have e (a b c d : ℤ) (h : a * d - b * c = 1) :
      (mk a b c d h)⁻¹ = mk d (-b) (-c) a (by linarith) := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rfl
  fin_cases i
  · simp [sourceArc, targetArc, sidePairing, act, e]
    refine ⟨fun h hq => ⟨?_, ?_⟩, fun h => ?_⟩
    · nlinarith [mul_self_nonneg (p + q)]
    · nlinarith [mul_self_pos.2 hq]
    · refine or_iff_not_imp_right.2 fun hpq => ?_
      have := mul_self_pos.2 hpq
      rcases lt_or_ge (p * q) 0 with h' | h'
      · nlinarith [mul_self_nonneg p]
      · nlinarith [h h']
  · simp [sourceArc, targetArc, sidePairing, act, e]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases lt_or_ge (p * q) (q * q) with h' | h'
      · exact ⟨by nlinarith [mul_self_nonneg q], by nlinarith [mul_self_nonneg (q - p)]⟩
      · obtain rfl := h h'
        exact ⟨by nlinarith, by nlinarith⟩
    · rcases lt_or_ge (p * q) (-(q * q)) with h' | h'
      · exact ⟨by nlinarith [mul_self_nonneg (p + q)], fun h₁ => by
          obtain rfl : p = -q := by linarith
          linarith⟩
      · have := h h'
        exact ⟨by nlinarith [mul_self_nonneg p], fun h₁ => by
          obtain rfl : q = -p := by linarith
          nlinarith⟩

/-- The two matrices generate a free group. -/
theorem injective_lift_sidePairing : Function.Injective (FreeGroup.lift sidePairing) := by
  have key : ∀ x : Cusp, 0 ≤ (vec x).2 * (vec x).2 ∧
      ((vec x).2 = 0 → (vec x).2 * (vec x).2 = 0 ∧ (vec x).1 * (vec x).2 = 0) := fun x =>
    ⟨mul_self_nonneg _, fun h => by simp [h]⟩
  have hX : ∀ i u, targetArc i (-u) ↔ targetArc i u := fun i u => by
    fin_cases i <;> simp [targetArc]
  have hY : ∀ i u, sourceArc i (-u) ↔ sourceArc i u := fun i u => by
    fin_cases i <;> simp [sourceArc]
  refine FreeGroup.injective_lift_of_ping_pong sidePairing (fun i => {x | targetArc i (vec x)})
    (fun i => {x | sourceArc i (vec x)}) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Fin.forall_fin_two.2 ⟨⟨ofRat 0, by simp [targetArc, vec_ofRat]⟩,
      ofRat (-1), by simp [targetArc, vec_ofRat]⟩
  · intro i j hij
    refine Set.disjoint_left.2 fun x (hx : targetArc i _) (hx' : targetArc j _) => ?_
    revert hij hx hx'
    fin_cases i <;> fin_cases j <;> simp only [targetArc] <;> simp <;> omega
  · intro i j hij
    refine Set.disjoint_left.2 fun x (hx : sourceArc i _) (hx' : sourceArc j _) => ?_
    have := key x
    revert hij hx hx'
    fin_cases i <;> fin_cases j <;> simp [sourceArc] <;> omega
  · intro i j
    refine Set.disjoint_left.2 fun x (hx : targetArc i _) (hx' : sourceArc j _) => ?_
    have := key x
    revert hx hx'
    fin_cases i <;> fin_cases j <;> simp [targetArc, sourceArc] <;> omega
  · rintro i _ ⟨x, hx, rfl⟩
    exact (vec_smul_iff (hX i) _ x).2 ((arc_act i (vec_ne_zero x)).1 hx)
  · rintro i _ ⟨x, hx, rfl⟩
    exact (vec_smul_iff (hY i) _ x).2 ((arc_act i (vec_ne_zero x)).2 hx)

/-- The two matrices generate the group of the torus. -/
theorem surjective_lift_sidePairing : Function.Surjective (FreeGroup.lift sidePairing) := by
  let A : SL(2, ℤ) := sidePairing 0
  let B : SL(2, ℤ) := sidePairing 1
  let K : Subgroup SL(2, ℤ) := Subgroup.closure {A, B}
  have hA : A ∈ K := Subgroup.subset_closure (Or.inl rfl)
  have hB : B ∈ K := Subgroup.subset_closure (Or.inr rfl)
  have hK : K ≤ (torusGroup.subtype.comp (FreeGroup.lift sidePairing)).range := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ (rfl | rfl)
    exacts [⟨.of 0, by simp [A]⟩, ⟨.of 1, by simp [B]⟩]
  -- the translation normalises the group of the two matrices
  have hT : T ∈ Subgroup.normalizer (K : Set SL(2, ℤ)) := by
    have h₁ : K ≤ K.comap (MulAut.conj T).toMonoidHom := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ (rfl | rfl)
      · exact show T * A * T⁻¹ ∈ K from (show T * A * T⁻¹ = B⁻¹ by decide) ▸ inv_mem hB
      · exact show T * B * T⁻¹ ∈ K from (show T * B * T⁻¹ = A * B by decide) ▸ mul_mem hA hB
    have h₂ : K ≤ K.comap (MulAut.conj T⁻¹).toMonoidHom := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ (rfl | rfl)
      · exact show T⁻¹ * A * T⁻¹⁻¹ ∈ K from
          (show T⁻¹ * A * T⁻¹⁻¹ = B * A by decide) ▸ mul_mem hB hA
      · exact show T⁻¹ * B * T⁻¹⁻¹ ∈ K from
          (show T⁻¹ * B * T⁻¹⁻¹ = A⁻¹ by decide) ▸ inv_mem hA
    exact Subgroup.mem_normalizer_iff.2 fun g =>
      ⟨fun h => h₁ h, fun h => by simpa [mul_assoc] using h₂ h⟩
  have hT' (k : ℤ) {g : SL(2, ℤ)} (hg : g ∈ K) : T ^ k * g * (T ^ k)⁻¹ ∈ K :=
    (Subgroup.mem_normalizer_iff.1 (zpow_mem hT k) g).1 hg
  -- so every matrix is one of this group times a translation
  have key (g : SL(2, ℤ)) : ∃ k : ℤ, g * T ^ k ∈ K := by
    have hg : g ∈ Subgroup.closure {S, T} :=
      SpecialLinearGroup.SL2Z_generators ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact ⟨3, (show S * T ^ (3 : ℤ) = B * A by decide) ▸ mul_mem hB hA⟩
      · exact ⟨-1, by simp⟩
    | one => exact ⟨0, by simp⟩
    | mul g h _ _ hg hh =>
      obtain ⟨k, hk⟩ := hg
      obtain ⟨m, hm⟩ := hh
      refine ⟨m + k, ?_⟩
      convert mul_mem hk (hT' (-k) hm) using 1
      simp [mul_assoc, zpow_add]
    | inv g _ hg =>
      obtain ⟨k, hk⟩ := hg
      refine ⟨-k, ?_⟩
      convert hT' k (inv_mem hk) using 1
      simp
  intro g
  obtain ⟨k, hk⟩ := key g
  have hk' : T ^ k ∈ torusGroup := by
    obtain ⟨w, hw⟩ := hK hk
    have : T ^ k = (g : SL(2, ℤ))⁻¹ * (FreeGroup.lift sidePairing w : torusGroup) := by
      rw [eq_inv_mul_iff_mul_eq]; exact hw.symm
    exact this ▸ mul_mem (inv_mem g.2) (FreeGroup.lift sidePairing w).2
  -- the translations of the group of the torus are by multiples of twelve
  have hk12 : (12 : ℤ) ∣ k := by
    obtain ⟨h₃, h₄⟩ := mem_torusGroup.1 hk'
    simp only [ModularGroup.coe_T_zpow] at h₃ h₄
    have h₃' : (3 : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).1 (by
      revert h₃
      simp
      generalize (k : ZMod 3) = x
      revert x
      decide)
    have h₄' : (4 : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k 4).1 (by
      revert h₄
      simp
      generalize (k : ZMod 4) = x
      revert x
      decide)
    omega
  obtain ⟨m, rfl⟩ := hk12
  have h₁₂ : T ^ (12 : ℤ) ∈ K := by
    have : T ^ (12 : ℤ) = (B⁻¹ * A⁻¹ * B * A) ^ 2 := by decide
    rw [this]
    exact pow_mem (mul_mem (mul_mem (mul_mem (inv_mem hB) (inv_mem hA)) hB) hA) 2
  obtain ⟨w, hw⟩ := hK ((Subgroup.mul_mem_cancel_right _ (zpow_mul T 12 m ▸ zpow_mem h₁₂ m)).1 hk)
  exact ⟨w, Subtype.ext hw⟩

/-- The group of the torus with one puncture is free on two generators. -/
theorem nonempty_freeGroup_mulEquiv_torusGroup : Nonempty (FreeGroup (Fin 2) ≃* torusGroup) :=
  ⟨.ofBijective _ ⟨injective_lift_sidePairing, surjective_lift_sidePairing⟩⟩

end FareySet.Modular
