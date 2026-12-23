import Canon.AlgebraicGeometry.FlagVariety.Bruhat
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

open Matrix MatrixGroups Equiv LinearAlgebra.Projectivization

namespace FlagVariety

section General

variable {G : Type*} [Group G] (B : Subgroup G)

/-- The relative position of `gB, hB` is the double coset `B g⁻¹h B`. -/
theorem relativePosition_mk (g h : G) :
    relativePosition (g : FlagVariety B) (h : FlagVariety B) = DoubleCoset.mk B B (g⁻¹ * h) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul B g
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul B h
  rw [relativePosition, ha, hb, DoubleCoset.eq]
  exact ⟨(a : G), a.2, (b : G)⁻¹, inv_mem b.2, by group⟩

/-- Two points of `G/B` are in relative position `B·1·B` exactly when they coincide. -/
theorem relativePosition_eq_one_iff (x y : FlagVariety B) :
    relativePosition x y = DoubleCoset.mk B B 1 ↔ x = y := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  rw [relativePosition_mk, DoubleCoset.eq, QuotientGroup.eq]
  constructor
  · rintro ⟨a, ha, k, hk, e⟩
    have e' : g⁻¹ * h = a⁻¹ * (a * (g⁻¹ * h) * k) * k⁻¹ := by group
    rw [← e] at e'
    rw [e']
    exact mul_mem (mul_mem (inv_mem ha) (one_mem _)) (inv_mem hk)
  · intro hgh
    exact ⟨(g⁻¹ * h)⁻¹, inv_mem hgh, 1, one_mem _, by group⟩

/-- The Borel subgroup at `gB` is `gBg⁻¹`: `z` lies in it iff `g⁻¹zg ∈ B`. -/
theorem mem_borelAt_mk (g z : G) : z ∈ borelAt (g : FlagVariety B) ↔ g⁻¹ * z * g ∈ B := by
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul B g
  simp only [borelAt, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_symm_apply, hb]
  have e : (g * b)⁻¹ * z * (g * b) = (b : G)⁻¹ * (g⁻¹ * z * g) * b := by group
  rw [e, B.mul_mem_cancel_right b.2, B.mul_mem_cancel_left (inv_mem b.2)]

variable {𝔤 : Type*} [MulAction G 𝔤]

/-- With `B = G` the single stratum `w = 1` already exhausts `ẽn` (easiest case of
`ẽn = ⋃_w ẽn^w`). -/
theorem nilpotentAlteration_subset_bruhatStratum_top (n bm : Set 𝔤) :
    nilpotentAlteration (B := B) n bm ⊆ bruhatStratum ⊤ n bm 1 := by
  intro p hp
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective p.2
  refine ⟨hp, ⟨g, Subgroup.mem_top g⟩, ?_⟩
  change (g : G) • (((1 : G)⁻¹ : G) : FlagVariety B) = p.2
  rw [MulAction.Quotient.smul_mk, inv_one, smul_eq_mul, mul_one, hg]

end General

section SL2

variable (K : Type*) [Field K]

/-- The upper triangular Borel subgroup of `SL₂(K)`: lower-left entry zero. -/
def upperBorel : Subgroup SL(2, K) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two] at *
    rw [ha, hb]; ring
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_inv, adjugate_fin_two] at *
    simp [ha]

variable {K}

/-- The first column of a matrix in `SL₂(K)`. -/
def col (g : SL(2, K)) : Fin 2 → K := fun i => (g : Matrix (Fin 2) (Fin 2) K) i 0

/-- The first column of a matrix of determinant one is nonzero. -/
theorem col_ne_zero (g : SL(2, K)) : col g ≠ 0 := by
  intro h
  have h0 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 := congrFun h 0
  have h1 : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := congrFun h 1
  have hd := g.det_coe
  rw [det_fin_two, h0, h1] at hd
  simp at hd

/-- The line spanned by the first column: `gB ↦ g·[1 : 0]`. -/
noncomputable def toLine (g : SL(2, K)) : ℙ K (Fin 2 → K) :=
  Projectivization.mk K (col g) (col_ne_zero g)

/-- `(a, c)` is a multiple of the nonzero vector `(x, z)` iff `az − cx = 0`. -/
theorem proportional_iff (a c x z : K) (hx : x ≠ 0 ∨ z ≠ 0) :
    a * z - c * x = 0 ↔ ∃ t : K, t * x = a ∧ t * z = c := by
  constructor
  · intro H
    rcases hx with hx | hz
    · refine ⟨a / x, div_mul_cancel₀ a hx, ?_⟩
      field_simp
      linear_combination H
    · refine ⟨c / z, ?_, div_mul_cancel₀ c hz⟩
      field_simp
      linear_combination -H
  · rintro ⟨t, rfl, rfl⟩
    ring

/-- Test (`G = SL₂`: the flag manifold is `ℙ¹`): two points `gB, hB` of `SL₂(K)/B` coincide iff
the first columns of `g` and `h` span the same line. -/
theorem sl2_mk_eq_mk_iff (g h : SL(2, K)) :
    (g : FlagVariety (upperBorel K)) = h ↔ toLine g = toLine h := by
  rw [QuotientGroup.eq, toLine, toLine, Projectivization.mk_eq_mk_iff']
  show ((g⁻¹ * h : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ↔ _
  have e : ((g⁻¹ * h : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) K) 0 0 * (h : Matrix (Fin 2) (Fin 2) K) 1 0 -
        (g : Matrix (Fin 2) (Fin 2) K) 1 0 * (h : Matrix (Fin 2) (Fin 2) K) 0 0 := by
    simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, mul_apply, Fin.sum_univ_two]
    ring
  have hx : (h : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 ∨ (h : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    exact col_ne_zero h (funext fun i => by fin_cases i <;> simp [col, hc.1, hc.2])
  rw [e, proportional_iff _ _ _ _ hx]
  simp only [funext_iff, Fin.forall_fin_two, Pi.smul_apply, smul_eq_mul, col]

/-- Test (`G = SL₂`: the flag manifold is `ℙ¹`): every line in `K²` is `g·[1 : 0]` for some
`g ∈ SL₂(K)`, so `gB ↦ g·[1 : 0]` is a bijection `SL₂(K)/B ≃ ℙ¹(K)`. -/
theorem sl2_toLine_surjective : Function.Surjective (toLine (K := K)) := by
  intro p
  refine Projectivization.ind (fun v hv => ?_) p
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨⟨!![0, -(v 1)⁻¹; v 1, 0], by simp [det_fin_two_of, h1]⟩, ?_⟩
    change Projectivization.mk K _ _ = _
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨1, funext fun i => ?_⟩
    fin_cases i <;> simp [col, h0]
  · refine ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [det_fin_two_of, h0]⟩, ?_⟩
    change Projectivization.mk K _ _ = _
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨1, funext fun i => ?_⟩
    fin_cases i <;> simp [col]

end SL2

section S3

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` of `S₃`. -/
def cyc : Perm (Fin 3) := swap 0 1 * swap 1 2

/-- In `S₃` with `B = Stab(0)`, the Borel at `(0 1)B` is `Stab(1)`, which does not contain
`(1 2)` (although `B` does). -/
theorem swap_not_mem_borelAt :
    swap 1 2 ∉ borelAt ((swap 0 1 : Perm (Fin 3)) :
      FlagVariety (MulAction.stabilizer (Perm (Fin 3)) (0 : Fin 3))) := by
  rw [mem_borelAt_mk, MulAction.mem_stabilizer_iff]
  decide

/-- In `S₃` acting on `Fin 3` with `B = B⁻ = 1`, `𝔫 = {0}`, `𝔟⁻ = {1}`: the pair
`(0, cyc⁻¹B⁻)` lies in the stratum of `cyc` (position `w⁻¹`, and `0 ∈ cyc⁻¹ • 𝔟⁻`). -/
theorem mem_bruhatStratum_cyc :
    ((0 : Fin 3), ((cyc⁻¹ : Perm (Fin 3)) : FlagVariety (⊥ : Subgroup (Perm (Fin 3))))) ∈
      bruhatStratum ⊥ ({0} : Set (Fin 3)) {1} cyc := by
  refine ⟨⟨rfl, cyc⁻¹, rfl, ?_⟩, MulAction.mem_orbit_self _⟩
  rw [inv_inv, Set.mem_singleton_iff]
  decide

/-- Non-instance: `(0, B⁻)` is not in `ẽn` for `𝔫 = {0}`, `𝔟⁻ = {1}`, since `0 ∉ 𝔟⁻`. -/
theorem not_mem_nilpotentAlteration_one :
    ((0 : Fin 3), ((1 : Perm (Fin 3)) : FlagVariety (⊥ : Subgroup (Perm (Fin 3))))) ∉
      nilpotentAlteration ({0} : Set (Fin 3)) {1} := by
  rintro ⟨-, g, hg, hmem⟩
  rw [QuotientGroup.eq, Subgroup.mem_bot, mul_one] at hg
  rw [hg, one_smul, Set.mem_singleton_iff] at hmem
  exact absurd hmem (by decide)

end S3

end FlagVariety
