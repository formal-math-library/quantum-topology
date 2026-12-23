/-
The coned cover in the hyperboloid model.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ConedCover
import Canon.Diagram.MoveBound.Proofs.Tower.LorentzLabels

/-!
# The coned cover in the hyperboloid model

A point vertically above a straight triangle is a nonnegative combination of the vectors of the
vertices and the null vector at infinity, so the coned straight simplices of a chain cover the
future cone by nonnegative combinations of four vectors.  The null vector of a cusp has a nearest
orbit point, and infinitely many of them, as the translations of the cusp keep the heights.

## Main results

* `LowDimensionalTopology.Tower.exists_coned_combination`: the covering.
* `LowDimensionalTopology.Tower.exists_mem_labels_cuspVector`: the label of a cusp.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Real Set SingularSubdivision
open scoped MatrixGroups

noncomputable section

universe u

namespace LowDimensionalTopology.Tower

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- A point above another is a combination of it and the vector at infinity. -/
theorem toHyperboloid_eq_of_z_eq {p w : UpperHalfSpace} (hz : w.z = p.z) :
    toHyperboloid w = (p.t / w.t) • toHyperboloid p +
      ((w.t ^ 2 - p.t ^ 2) / (2 * w.t)) • ![1, 0, 0, 1] := by
  have hp := p.t_pos.ne'
  have hw := w.t_pos.ne'
  funext i
  fin_cases i <;> simp [toHyperboloid, hz] <;> field_simp <;> ring

/-- The vector of a straight point is a nonnegative combination of those of the vertices. -/
theorem exists_weights_straightPoint {ι : Type*} [Fintype ι] (u : ι → UpperHalfSpace)
    (s : stdSimplex ℝ ι) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧
      toHyperboloid (straightPoint u s) = ∑ j, w j • toHyperboloid (u j) := by
  refine ⟨fun j => (√(-lorentz (weightedSum u s) (weightedSum u s)))⁻¹ * s j,
    fun j => mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) (stdSimplex.zero_le s j), ?_⟩
  rw [straightPoint, toHyperboloid_rayPoint (weightedSum_mem_futureCone u s)]
  simp only [weightedSum, Finset.smul_sum, mul_smul]

/-- A point vertically above a straight simplex is a combination of its vertices and infinity. -/
theorem IsAboveSimplex.exists_combination {ι : Type*} [Fintype ι] {u : ι → UpperHalfSpace}
    {w : UpperHalfSpace} (h : IsAboveSimplex u w) :
    ∃ (a : ι → ℝ) (β : ℝ), (∀ j, 0 ≤ a j) ∧ 0 ≤ β ∧
      toHyperboloid w = ∑ j, a j • toHyperboloid (u j) + β • ![1, 0, 0, 1] := by
  obtain ⟨s, hz, ht⟩ := h
  obtain ⟨a, ha, hsum⟩ := exists_weights_straightPoint u s
  set p := straightPoint u s
  refine ⟨fun j => p.t / w.t * a j, (w.t ^ 2 - p.t ^ 2) / (2 * w.t),
    fun j => mul_nonneg (div_pos p.t_pos w.t_pos).le (ha j),
    div_nonneg ?_ (mul_pos two_pos w.t_pos).le, ?_⟩
  · nlinarith [p.t_pos, w.t_pos]
  · rw [toHyperboloid_eq_of_z_eq hz, hsum, Finset.smul_sum]
    simp only [mul_smul]

/-- **The coned straight simplices cover the future cone** by nonnegative combinations, up to the
group: of the moved vertices of a simplex of the chain, or of those of a boundary simplex and the
null vector of its cusp. -/
theorem exists_coned_combination (C : CuspSystem S k) {T : ℝ} (hT : 1 ≤ T)
    {φ : UpperHalfSpace → UpperHalfSpace} (hφ : ∀ g ∈ S.Γ, ∀ p, φ (g p) = g (φ p))
    (c : SChain X 3)
    (hbd : ∀ τ ∈ (sbdry X 2 c).support, ∃ i, ∃ F : C(Splx 2, UpperHalfSpace),
      range F ⊆ highPart (C.g i) T ∧ (projMap S).comp F = τ)
    (hne : ∀ p ∉ cuspRegion S C.g T, relativeClass ({p}ᶜ : Set X) c ≠ 0) {v : Fin 4 → ℝ}
    (hv : v ∈ futureCone) :
    (∃ σ ∈ c.support, ∃ γ ∈ S.Γ, ∃ w : Fin 4 → ℝ, (∀ j, 0 ≤ w j) ∧
      lorentzRep γ (∑ j, w j • toHyperboloid (φ (simplexLift S σ (stdSimplex.vertex j)))) = v) ∨
      ∃ i, ∃ τ ∈ (sbdry X 2 c).support, ∃ F : C(Splx 2, UpperHalfSpace),
        range F ⊆ highPart (C.g i) T ∧ (projMap S).comp F = τ ∧ ∃ γ ∈ S.Γ,
        ∃ (w : Fin 3 → ℝ) (β : ℝ), (∀ j, 0 ≤ w j) ∧ 0 ≤ β ∧
          lorentzRep γ (∑ j, w j • toHyperboloid (φ (F (stdSimplex.vertex j))) +
            β • cuspVector (C.g i)) = v := by
  have hr : 0 ≤ √(-lorentz v v) := sqrt_nonneg _
  have hback : ∀ {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {y : Fin 4 → ℝ},
      toHyperboloid (γ (rayPoint v)) = y →
        lorentzRep γ⁻¹ (√(-lorentz v v) • y) = v := by
    rintro γ y rfl
    rw [map_smul, lorentzRep_toHyperboloid, ← IsometryEquiv.mul_apply, inv_mul_cancel]
    exact smul_toHyperboloid_rayPoint hv
  rcases exists_mem_coned C hT hφ c hbd hne (rayPoint v) with
    ⟨σ, hσ, t, γ, hγ, hq⟩ | ⟨i, γ, hγ, τ, hτ, F, hF, hFτ, hab⟩
  · obtain ⟨w, hw, hsum⟩ :=
      exists_weights_straightPoint (fun j => φ (simplexLift S σ (stdSimplex.vertex j))) t
    refine Or.inl ⟨σ, hσ, γ⁻¹, S.Γ.inv_mem hγ, fun j => √(-lorentz v v) * w j,
      fun j => mul_nonneg hr (hw j), ?_⟩
    simp only [mul_smul, ← Finset.smul_sum]
    exact hback ((congrArg toHyperboloid hq).trans hsum)
  · obtain ⟨w, β, hw, hβ, hsum⟩ := hab.exists_combination
    refine Or.inr ⟨i, τ, hτ, F, hF, hFτ, γ⁻¹, S.Γ.inv_mem hγ, fun j => √(-lorentz v v) * w j,
      √(-lorentz v v) * β, fun j => mul_nonneg hr (hw j), mul_nonneg hr hβ, ?_⟩
    simp only [mul_smul, ← Finset.smul_sum, ← smul_add]
    refine hback ?_
    have h := congrArg (lorentzRep (moebius (C.g i))) hsum
    simp only [map_add, map_sum, map_smul, lorentzRep_toHyperboloid] at h
    have hcancel : ∀ q : UpperHalfSpace, moebius (C.g i) ((C.g i)⁻¹ • q) = q := fun q =>
      smul_inv_smul (C.g i) q
    simpa only [hcancel, cuspVector] using h

/-- The translations of a cusp shift its coordinate. -/
theorem inv_smul_zpow_mul_zpow (C : CuspSystem S k) (i : Fin k) (x y : ℤ)
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (o : UpperHalfSpace) :
    (C.g i)⁻¹ • ((C.m i).1 ^ x * (C.l i).1 ^ y * γ) o =
      UpperHalfSpace.shift (x * C.a i + y * C.b i) ((C.g i)⁻¹ • γ o) := by
  conv_lhs => rw [IsometryEquiv.mul_apply, ← smul_inv_smul (C.g i) (γ o),
    zpow_mul_zpow_apply_smul (C.apply_m i) (C.apply_l i), inv_smul_smul]

/-- **The label of a cusp.**  Some orbit point is highest in the coordinate of a cusp, infinitely
many are, and all values at its null vector are positive. -/
theorem exists_mem_labels_cuspVector (C : CuspSystem S k) (i : Fin k) (o : UpperHalfSpace) :
    (∃ γ, γ ∈ labels (distanceForm S.Γ o) (cuspVector (C.g i))) ∧
      (labels (distanceForm S.Γ o) (cuspVector (C.g i))).Infinite ∧
      ∀ γ, 0 < distanceForm S.Γ o γ (cuspVector (C.g i)) := by
  set t : S.Γ → ℝ := fun γ => ((C.g i)⁻¹ • γ.1 o).t
  have hval : ∀ γ, distanceForm S.Γ o γ (cuspVector (C.g i)) = 1 / t γ := fun γ =>
    distanceForm_cuspVector S (C.g i) o γ
  have hpos : ∀ γ, 0 < t γ := fun γ => UpperHalfSpace.t_pos _
  obtain ⟨M, -, hM⟩ := C.exists_forall_t_le o
  have hK := (isCompact_setOf_norm_z_le_and_t_mem_Icc (‖C.a i‖ + ‖C.b i‖) (hpos 1) M).image
    (moebius (C.g i)).continuous
  obtain ⟨D, hD⟩ := hK.isBounded.subset_closedBall o
  set F : Set S.Γ := Subtype.val ⁻¹'
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace | γ ∈ S.Γ ∧ dist o (γ o) ≤ max D 0}
  have hF : F.Finite := (S.finite_setOf_mem_dist_le o o _).preimage Subtype.val_injective.injOn
  -- an element no lower than the identity has a translate among finitely many
  have hrep : ∀ γ, t 1 ≤ t γ → ∃ δ ∈ F, t δ = t γ := fun γ hγ => by
    obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (C.linearIndependent i) ((C.g i)⁻¹ • γ.1 o).z
    have hδ := inv_smul_zpow_mul_zpow C i (-x) (-y) γ.1 o
    set δ : S.Γ := C.m i ^ (-x) * C.l i ^ (-y) * γ
    have hδc : δ.1 = (C.m i).1 ^ (-x) * (C.l i).1 ^ (-y) * γ.1 := by
      simp only [δ, Subgroup.coe_mul, Subgroup.coe_zpow]
    rw [← hδc] at hδ
    have htt : t δ = t γ := (congrArg UpperHalfSpace.t hδ).trans rfl
    refine ⟨δ, ⟨δ.2, ?_⟩, htt⟩
    rw [dist_comm]
    refine (hD ⟨(C.g i)⁻¹ • δ.1 o, ⟨?_, ?_, ?_⟩, smul_inv_smul (C.g i) (δ.1 o)⟩).trans
      (le_max_left _ _)
    · rw [hδ]
      refine le_of_eq_of_le (congrArg norm ?_) hxy
      show ((C.g i)⁻¹ • γ.1 o).z + _ = _
      push_cast
      ring
    · exact hγ.trans htt.ge
    · exact hM i δ.1 δ.2
  obtain ⟨γ₁, -, hmax⟩ := Set.exists_max_image F t hF
    ⟨1, S.Γ.one_mem, by simp⟩
  have h1 : t 1 ≤ t γ₁ := hmax 1 ⟨S.Γ.one_mem, by simp⟩
  have hbest : ∀ γ, t γ ≤ t γ₁ := fun γ => by
    rcases le_or_gt (t γ) (t 1) with h | h
    · exact h.trans h1
    · obtain ⟨δ, hδ, he⟩ := hrep γ h.le
      exact he.ge.trans (hmax δ hδ)
  have hlab : ∀ δ, t δ = t γ₁ → δ ∈ labels (distanceForm S.Γ o) (cuspVector (C.g i)) :=
    fun δ hδ γ => by
      rw [hval, hval, hδ]
      exact one_div_le_one_div_of_le (hpos γ) (hbest γ)
  refine ⟨⟨γ₁, hlab γ₁ rfl⟩, ?_, fun γ => (hval γ).symm ▸ one_div_pos.2 (hpos γ)⟩
  refine Set.infinite_of_injective_forall_mem (f := fun x : ℤ => C.m i ^ x * γ₁) ?_ fun x => ?_
  · intro x y hxy
    have h := congrArg (fun δ : S.Γ => ((C.g i)⁻¹ • δ.1 o).z) hxy
    have hs : ∀ z : ℤ, ((C.g i)⁻¹ • (C.m i ^ z * γ₁ : S.Γ).1 o).z =
        ((C.g i)⁻¹ • γ₁.1 o).z + (z * C.a i + (0 : ℤ) * C.b i) := fun z => by
      have := congrArg UpperHalfSpace.z (inv_smul_zpow_mul_zpow C i z 0 γ₁.1 o)
      simp only [zpow_zero, mul_one] at this
      rw [Subgroup.coe_mul, Subgroup.coe_zpow]
      exact this
    simp only [hs] at h
    have hne : C.a i ≠ 0 := fun e => (C.linearIndependent i).ne_zero 0 (by simp [e])
    simpa [hne] using h
  · refine hlab _ ?_
    have := congrArg UpperHalfSpace.t (inv_smul_zpow_mul_zpow C i x 0 γ₁.1 o)
    simp only [zpow_zero, mul_one] at this
    simp only [t, Subgroup.coe_mul, Subgroup.coe_zpow]
    exact this

end LowDimensionalTopology.Tower

end
