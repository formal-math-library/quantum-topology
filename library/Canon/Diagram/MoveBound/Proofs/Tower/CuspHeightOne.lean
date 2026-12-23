/-
The horoballs of height one at normalised cusps.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CuspPacking
import Canon.Manifold3.GromovNorm.Proofs.CuspNeighbourhood

/-!
# Horoballs of height one at normalised cusps

In coordinates of the cusps in which the meridians are translations by one, the inequality of
Shimizu makes every element that does not fix a cusp have lower left entry of absolute value at
least one, so the horoballs of height one are embedded, for all cusps at once.  So cusp data, in
whatever height, give a cusp system with the same coordinates.

## Main results

* `LowDimensionalTopology.Tower.exists_cuspSystem_of_isCuspData`: the cusp system.
-/

open Canon (IsCuspData)
open Canon.UpperHalfSpace3 (toIsometryEquiv)
open Hyperbolic Hyperbolic.UpperHalfSpace Set Manifold3.Straighten
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ} {m l : Fin k → otherGroup S.Γ} {τ : Fin k → ℂ}

/-- The meridians and longitudes translate in the coordinates of the cusps. -/
theorem apply_smul_of_smul_eq {δ : otherGroup S.Γ} {g : SL(2, ℂ)} {v : ℂ}
    (hδ : ∀ q : Canon.UpperHalfSpace3, δ • g • q = g • Canon.UpperHalfSpace3.translationMatrix v •
        q)
    (p : UpperHalfSpace) :
    ((otherGroupEquiv S.Γ).symm δ).1 (g • p) = g • UpperHalfSpace.shift v p := by
  refine toOther.injective ?_
  rw [← otherGroupEquiv_smul, MulEquiv.apply_symm_apply, toOther_smul, hδ, toOther_smul,
    toOther_shift]

/-- **Shimizu.**  An element of the group either fixes the cusps it is read in or moves the
horoball of height one off the other one. -/
theorem one_le_norm_of_ne_zero (hD : IsCuspData (otherGroup S.Γ) g h m l τ) (i j : Fin k)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) {B : SL(2, ℂ)} (hB : moebius B = γ)
    (hne : ((g j)⁻¹ * B * g i : SL(2, ℂ)) 1 0 ≠ 0) :
    1 ≤ ‖((g j)⁻¹ * B * g i : SL(2, ℂ)) 1 0‖ := by
  set A : SL(2, ℂ) := (g j)⁻¹ * B * g i with hA
  have hmem : ∀ c, g c * Canon.UpperHalfSpace3.translationMatrix 0 = g c := fun c => by
    rw [show Canon.UpperHalfSpace3.translationMatrix 0 = 1 from Subtype.ext (by
      simp [Canon.UpperHalfSpace3.translationMatrix_coe, ← Matrix.one_fin_two]), mul_one]
  have hdisc := discreteTopology_frameGroup hD (g j)
  obtain ⟨s, hs, hJ⟩ := (isNormalised_frameGroup hD i 0).translation_mem
  obtain ⟨s', hs', hJ'⟩ := (isNormalised_frameGroup hD j 0).translation_mem
  rw [hmem, mem_frameGroup] at hJ
  rw [hmem] at hJ'
  have hBΓ : toIsometryEquiv B ∈ otherGroup S.Γ :=
    ⟨γ, hγ, by rw [← hB]; exact isometryGroupEquiv_moebius B⟩
  have hconj : A * Jorgensen.jordanBlock s hs * A⁻¹ ∈ frameGroup (otherGroup S.Γ) (g j) := by
    rw [mem_frameGroup, show g j * (A * Jorgensen.jordanBlock s hs * A⁻¹) * (g j)⁻¹ =
      B * (g i * Jorgensen.jordanBlock s hs * (g i)⁻¹) * B⁻¹ by rw [hA]; group, map_mul, map_mul,
      map_inv]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hBΓ hJ) (Subgroup.inv_mem _ hBΓ)
  by_contra hlt
  have h2 : ‖(A * Jorgensen.jordanBlock s hs * A⁻¹) 1 0‖ < 1 := by
    rw [(Jorgensen.conj_jordan_apply s hs A).2.2.1, norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (not_le.1 hlt) two_ne_zero
  have h0 := Jorgensen.jordan_degenerate hs' hJ' hconj h2
  rw [(Jorgensen.conj_jordan_apply s hs A).2.2.1, neg_eq_zero, sq_eq_zero_iff] at h0
  exact hne h0

/-- Two horoballs of height one that meet belong to one cusp and differ by its translations. -/
theorem exists_eq_zpow_mul_zpow_of_meet (hD : IsCuspData (otherGroup S.Γ) g h m l τ)
    (hor : S.Γ ≤ orientationPreserving) {i j : Fin k} {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ S.Γ) {p q : UpperHalfSpace} (hp : 1 < p.t) (hq : 1 < q.t)
    (hpq : γ (g i • p) = g j • q) :
    i = j ∧ ∃ a b : ℤ, (otherGroupEquiv S.Γ ⟨γ, hγ⟩ : otherGroup S.Γ) = m i ^ a * l i ^ b := by
  obtain ⟨B, hB⟩ := hor hγ
  set A : SL(2, ℂ) := (g j)⁻¹ * B * g i with hA
  have happ : ∀ r : UpperHalfSpace, γ (g i • r) = g j • A • r := fun r => by
    rw [← hB, ← mul_smul, hA, mul_assoc (g j)⁻¹, mul_inv_cancel_left, mul_smul]
    rfl
  have hqA : q = A • p := smul_left_cancel (g j) (hpq.symm.trans (happ p))
  have hd : 0 < denom A p := denom_pos A p
  rw [hqA, smul_t, lt_div_iff₀ hd, one_mul] at hq
  by_cases hc : A 1 0 = 0
  swap
  · exfalso
    have h1 := one_le_norm_of_ne_zero hD i j hγ hB hc
    have h2 : 1 ≤ Complex.normSq (A 1 0) := by
      rw [← Complex.sq_norm]
      exact one_le_pow₀ h1
    have h3 : p.t ^ 2 ≤ denom A p :=
      (le_mul_of_one_le_left (sq_nonneg _) h2).trans
        (le_add_of_nonneg_left (Complex.normSq_nonneg _))
    nlinarith
  -- both cusps are the same, so the element may be tested high up
  set N := Complex.normSq (A 1 1)
  have hden : ∀ r : UpperHalfSpace, denom A r = N := fun r => by simp [denom, hc, N]
  rw [hden] at hd
  let t₀ : ℝ := |h i| + |h j| * N + 1
  have ht₀ : 0 < t₀ := by positivity
  have hi : h i ≤ t₀ := by
    linarith [le_abs_self (h i), mul_nonneg (abs_nonneg (h j)) hd.le]
  refine hD.eq_of_height_le i j _ (g i • toOther (mk 0 t₀ ht₀)) ?_ ?_
  · rw [inv_smul_smul]
    exact hi
  · rw [← toOther_smul, otherGroupEquiv_smul, happ, ← toOther_smul, inv_smul_smul, toOther_height,
      smul_t, hden, mk_t, le_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (h j)) hd.le, abs_nonneg (h i)]

/-- **The cusp system of normalised coordinates.**  The horoballs of height one in coordinates in
which the meridians are translations by one form a cusp system. -/
theorem exists_cuspSystem_of_isCuspData (hD : IsCuspData (otherGroup S.Γ) g h m l τ)
    (hor : S.Γ ≤ orientationPreserving) :
    ∃ C : CuspSystem S k, C.g = g ∧ C.a = (fun _ => 1) ∧ C.b = τ ∧
      (∀ i, otherGroupEquiv S.Γ (C.m i) = m i) ∧ ∀ i, otherGroupEquiv S.Γ (C.l i) = l i := by
  set e := otherGroupEquiv S.Γ
  have hm : ∀ i p, (e.symm (m i)).1 (g i • p) = g i • UpperHalfSpace.shift 1 p := fun i =>
    apply_smul_of_smul_eq (hD.meridian_smul i)
  have hl : ∀ i p, (e.symm (l i)).1 (g i • p) = g i • UpperHalfSpace.shift (τ i) p := fun i =>
    apply_smul_of_smul_eq (hD.longitude_smul i)
  have hind : ∀ i, LinearIndependent ℝ ![(1 : ℂ), τ i] := fun i => by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hb : b = 0 := by
      have := congrArg Complex.im hab
      simpa [hD.tau_im_ne_zero i] using this
    exact ⟨by simpa [hb] using congrArg Complex.re hab, hb⟩
  obtain ⟨K, hK, hcov⟩ := hD.exists_isCompact
  refine ⟨⟨g, fun _ => 1, τ, fun i => e.symm (m i), fun i => e.symm (l i), hind, hm, hl, ?_, ?_⟩,
    rfl, rfl, rfl, fun i => e.apply_symm_apply _, fun i => e.apply_symm_apply _⟩
  · rintro i j γ hγ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, hpq⟩
    obtain ⟨hij, a, b, hab⟩ := exists_eq_zpow_mul_zpow_of_meet hD hor hγ hp hq hpq.symm
    refine ⟨hij, (mem_closure_pair_iff_exists_zpow_mul_zpow (hm i) (hl i)).2 ⟨a, b, ?_⟩⟩
    have he : (⟨γ, hγ⟩ : S.Γ) = e.symm (m i) ^ a * e.symm (l i) ^ b := by
      rw [← map_zpow, ← map_zpow, ← map_mul, ← hab, MulEquiv.symm_apply_apply]
    exact ((congrArg Subtype.val he).trans ((Subgroup.coe_mul _ _ _).trans
      (congrArg₂ (· * ·) (Subgroup.coe_zpow _ _ _) (Subgroup.coe_zpow _ _ _)))).symm
  refine ⟨toOther ⁻¹' K ∪ ⋃ i, moebius (g i) ''
      {p : UpperHalfSpace | ‖p.z‖ ≤ ‖(1 : ℂ)‖ + ‖τ i‖ ∧ p.t ∈ Icc (h i) 1},
    (toOther.toHomeomorph.isCompact_preimage.2 hK).union (isCompact_iUnion fun i =>
      (isCompact_setOf_norm_z_le_and_t_mem_Icc _ (hD.height_pos i) 1).image
        (moebius (g i)).continuous), fun p => ?_⟩
  obtain ⟨δ, hδ⟩ := hcov (toOther p)
  obtain ⟨γ, rfl⟩ := e.surjective δ
  simp only [e, otherGroupEquiv_smul] at hδ
  rcases hδ with hδ | ⟨i, hi⟩
  · exact ⟨γ, γ.2, Or.inl (Or.inl hδ)⟩
  rw [← toOther_smul, toOther_height] at hi
  set q := (g i)⁻¹ • γ.1 p with hqdef
  have hgq : g i • q = γ.1 p := smul_inv_smul _ _
  rcases lt_or_ge 1 q.t with h1 | h1
  · exact ⟨γ, γ.2, Or.inr (mem_iUnion.2 ⟨i, q, h1, hgq⟩)⟩
  obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (hind i) q.z
  refine ⟨(((e.symm (m i)).1 ^ (-x) * (e.symm (l i)).1 ^ (-y)) * γ.1),
    S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.zpow_mem (e.symm (m i)).2 _)
      (S.Γ.zpow_mem (e.symm (l i)).2 _)) γ.2,
    Or.inl (Or.inr (mem_iUnion.2 ⟨i, UpperHalfSpace.shift
      (((-x : ℤ) : ℂ) * 1 + ((-y : ℤ) : ℂ) * τ i) q, ⟨?_, hi.le, h1⟩, ?_⟩))⟩
  · have hz : (UpperHalfSpace.shift (((-x : ℤ) : ℂ) * 1 + ((-y : ℤ) : ℂ) * τ i) q).z =
        q.z - (x * 1 + y * τ i) := by
      show q.z + _ = _
      push_cast
      ring
    rw [hz]
    exact hxy
  · rw [IsometryEquiv.mul_apply, ← hgq, zpow_mul_zpow_apply_smul (hm i) (hl i)]
    rfl

end LowDimensionalTopology.Tower

end
