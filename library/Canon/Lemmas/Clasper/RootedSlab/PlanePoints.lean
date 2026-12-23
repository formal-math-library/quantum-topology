/-
Moving finitely many points of a connected open set of the plane by supported isotopies.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Carry
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Moving points of the plane

`Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected` moves finitely many points by a
diffeomorphism.  In the plane the diffeomorphism is here the end of a smooth isotopy with compact
support in the given connected open set.

## Main results

* `Clasper.RootedSlab.exists_planeIsotopy_forall_apply_eq`: finitely many points at once.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.RootedSlab

/-- A point is moved to every point near it by an isotopy supported near it. -/
theorem eventually_exists_planeIsotopy {a : ℂ} {W : Set ℂ} (hW : W ∈ 𝓝 a) :
    ∀ᶠ b in 𝓝 a, ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ, ψ.support ⊆ W ∧ ψ.toFun 1 a = b := by
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1 hW
  let χ : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨C, hC⟩ := (χ.contDiff (n := 1)).continuous_fderiv one_ne_zero
    |>.bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a)
  have hlim : Continuous fun b : ℂ => C * ‖b - a‖ := by fun_prop
  filter_upwards [(hlim.tendsto' a 0 (by simp)).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with b hb
  obtain ⟨ψ, hs, hψ⟩ := SupportedIsotopy.exists_ofDisplacement
    (g := fun p : ℝ × ℂ => (Real.smoothTransition p.1 * χ p.2) • (b - a))
    (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((χ.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd)).smul contDiff_const)
    (S := closedBall a r) (isCompact_closedBall a r)
    (fun x => by simp [Real.smoothTransition.zero])
    (fun t x hx => by
      have h : χ x = 0 := χ.zero_of_le_dist (le_of_lt (by simpa [mem_closedBall] using hx))
      simp [h])
    (fun t x => by
      have hd : HasFDerivAt (fun y => (Real.smoothTransition t * χ y) • (b - a))
          ((Real.smoothTransition t • fderiv ℝ χ x).smulRight (b - a)) x :=
        (((χ.contDiff (n := 1)).differentiable one_ne_zero x).hasFDerivAt.const_mul _).smul_const _
      rw [hd.fderiv, ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg t)]
      refine le_trans ?_ hb
      gcongr
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans (hC x))
  refine ⟨ψ, hs ▸ hrW, ?_⟩
  rw [hψ]
  simp [Real.smoothTransition.one, χ.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le)]

/-- A point of a connected open set is moved to any other by an isotopy supported in the set. -/
theorem exists_planeIsotopy_apply_eq {W : Set ℂ} (hWo : IsOpen W) (hW : IsPreconnected W)
    {a b : ℂ} (ha : a ∈ W) (hb : b ∈ W) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ, ψ.support ⊆ W ∧ ψ.toFun 1 a = b := by
  refine hW.induction₂'
    (fun x y => ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ, ψ.support ⊆ W ∧ ψ.toFun 1 x = y)
    (fun x hx => ?_) ?_ ha hb
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (eventually_exists_planeIsotopy (hWo.mem_nhds hx))] with y hy
    obtain ⟨ψ, hs, hψ⟩ := hy
    exact ⟨⟨ψ, hs, hψ⟩, ψ.symm, hs, by rw [SupportedIsotopy.symm_toFun, ← hψ, ψ.left_inv]⟩
  · rintro x y z - - - ⟨ψ, hs, hψ⟩ ⟨φ, hs', hφ⟩
    exact ⟨ψ.trans φ, union_subset hs hs', by rw [SupportedIsotopy.trans_toFun, hψ, hφ]⟩

/-- **Moving finitely many points.**  Finitely many distinct points of a connected open set of the
plane are moved to given distinct points of it by an isotopy supported in the set. -/
theorem exists_planeIsotopy_forall_apply_eq {W : Set ℂ} (hWo : IsOpen W) (hW : IsPreconnected W)
    {ι : Type*} [Finite ι] {x y : ι → ℂ} (hx : Injective x) (hy : Injective y)
    (hxW : ∀ i, x i ∈ W) (hyW : ∀ i, y i ∈ W) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ, ψ.support ⊆ W ∧ ∀ i, ψ.toFun 1 (x i) = y i := by
  classical
  cases nonempty_fintype ι
  suffices key : ∀ s : Finset ι, ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ, ψ.support ⊆ W ∧
      ∀ i ∈ s, ψ.toFun 1 (x i) = y i by
    obtain ⟨ψ, hs, hψ⟩ := key Finset.univ
    exact ⟨ψ, hs, fun i => hψ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨SupportedIsotopy.refl, empty_subset _, fun i hi => absurd hi (by simp)⟩
  | insert j s hj ih =>
    obtain ⟨ψ, hs, hψ⟩ := ih
    have hF : (y '' (s : Set ι)).Finite := s.finite_toSet.image y
    have hinj := LeftInverse.injective (ψ.left_inv 1)
    have hmem : ψ.toFun 1 (x j) ∈ W \ y '' (s : Set ι) := by
      refine ⟨?_, fun ⟨i, hi, hyi⟩ => hj (hx (hinj ((hψ i hi).trans hyi)) ▸ hi)⟩
      by_cases h : x j ∈ ψ.support
      · exact hs (ψ.mapsTo_support 1 h)
      · rw [ψ.fixed 1 _ h]
        exact hxW j
    obtain ⟨φ, hs', hφ⟩ := exists_planeIsotopy_apply_eq (hWo.sdiff hF.isClosed)
      (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
        (Module.one_lt_rank_of_one_lt_finrank
          (by rw [Complex.finrank_real_complex]; norm_num)) hWo hW
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hF) hmem
      (show y j ∈ W \ y '' (s : Set ι) from ⟨hyW j, fun ⟨i, hi, hyi⟩ => hj (hy hyi ▸ hi)⟩)
    refine ⟨ψ.trans φ, union_subset hs (hs'.trans sdiff_subset), fun i hi => ?_⟩
    rw [SupportedIsotopy.trans_toFun]
    rcases Finset.mem_insert.1 hi with rfl | his
    · exact hφ
    · rw [hψ i his]
      exact φ.fixed 1 _ fun h => (hs' h).2 ⟨i, his, rfl⟩

end Clasper.RootedSlab
