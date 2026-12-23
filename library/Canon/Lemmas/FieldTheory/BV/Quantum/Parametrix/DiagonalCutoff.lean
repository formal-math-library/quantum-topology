/-
Cut-off functions near the diagonal with proper support.
-/
import Canon.FieldTheory.BV.Parametrix
import Canon.Lemmas.FieldTheory.BV.Power
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cut-off functions near the diagonal

Every neighbourhood `W` of the diagonal in `M × M` holds the proper support of a smooth symmetric
function that is one near the diagonal: with a partition of unity `ρ` whose squares of supports lie
in `W`, it is a transition applied to `∑ ρ i x * ρ i y`, divided by its mean on the diagonal.

## Main results

* `BVTheory.exists_diagonal_cutoffs`: two such functions, the first one near the support of the
  second.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- **Cut-off functions near the diagonal**: a symmetric one with proper support in `W` and a
second one, one near the diagonal, on whose support the first is locally one. -/
theorem exists_diagonal_cutoffs {W : Set (Fin 2 → M)} (hW : IsDiagonalNhd W) :
    ∃ χ χ' : (Fin 2 → M) → ℝ, ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ χ ∧
      ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ χ' ∧ (∀ x, χ (x ∘ Equiv.swap (0 : Fin 2) 1) = χ x) ∧
      tsupport χ ⊆ W ∧ (∀ j C, IsCompact C → IsCompact (tsupport χ ∩ {x | x j ∈ C})) ∧
      (∀ p : M, χ' =ᶠ[𝓝 fun _ => p] 1) ∧ ∀ x ∈ tsupport χ', χ =ᶠ[𝓝 x] 1 := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  -- compact neighbourhoods with squares in `W`
  have hnear : ∀ p : M, ∃ N, IsCompact N ∧ p ∈ interior N ∧
      ∀ x : Fin 2 → M, x 0 ∈ N → x 1 ∈ N → x ∈ W := fun p => by
    obtain ⟨s, hs, hsW⟩ := isOpen_pi_iff'.1 hW.1 _ (hW.2 p)
    obtain ⟨N, hN, hNs, hNc⟩ := local_compact_nhds
      (((hs 0).1.inter (hs 1).1).mem_nhds ⟨(hs 0).2, (hs 1).2⟩)
    refine ⟨N, hNc, mem_interior_iff_mem_nhds.2 hN, fun x h0 h1 => hsW fun i _ => ?_⟩
    fin_cases i
    · exact (hNs h0).1
    · exact (hNs h1).2
  choose N hNc hpN hNW using hnear
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun p => interior (N p)) (fun _ => isOpen_interior) fun p _ => mem_iUnion.2 ⟨p, hpN p⟩
  let S : M → Set (Fin 2 → M) := fun i => {x | x 0 ∈ tsupport (ρ i) ∧ x 1 ∈ tsupport (ρ i)}
  have hlf : LocallyFinite fun i => tsupport (ρ i) := ρ.locallyFinite.closure
  have hSlf : LocallyFinite S :=
    (hlf.preimage_continuous (continuous_apply 0)).subset fun i x hx => hx.1
  have hSc : ∀ i, IsClosed (S i) := fun i =>
    ((isClosed_tsupport _).preimage (continuous_apply 0)).inter
      ((isClosed_tsupport _).preimage (continuous_apply 1))
  let s : (Fin 2 → M) → ℝ := fun x => ∑ᶠ i, ρ i (x 0) * ρ i (x 1)
  have hs : ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ s :=
    contMDiff_finsum (fun i => ((ρ i).contMDiff.comp (contMDiff_pow_apply 0)).mul
      ((ρ i).contMDiff.comp (contMDiff_pow_apply 1)))
      ((hlf.preimage_continuous (continuous_apply 0)).subset fun i x hx =>
        subset_tsupport _ (left_ne_zero_of_mul hx))
  let q : (Fin 2 → M) → ℝ := fun x => s (fun _ => x 0) + s fun _ => x 1
  have hq : ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ q :=
    (hs.comp (contMDiff_pow_iff.2 fun _ => contMDiff_pow_apply 0)).add
      (hs.comp (contMDiff_pow_iff.2 fun _ => contMDiff_pow_apply 1))
  have hpos : ∀ p : M, 0 < s fun _ => p := fun p => by
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ p)
    exact finsum_pos (fun j => mul_self_nonneg (ρ j p)) ⟨i, mul_pos hi hi⟩
      ((ρ.locallyFinite.point_finite p).subset fun j hj => left_ne_zero_of_mul hj)
  have hq0 : ∀ x, q x ≠ 0 := fun x => (add_pos (hpos (x 0)) (hpos (x 1))).ne'
  let z : (Fin 2 → M) → ℝ := fun x => 4 * s x / q x
  have hz : ContMDiff (powModel n 2) 𝓘(ℝ, ℝ) ∞ z := (contMDiff_const.mul hs).div₀ hq hq0
  have hzd : ∀ p : M, z (fun _ => p) = 2 := fun p => by
    have := (hpos p).ne'
    simp only [z, q]
    field_simp
    ring
  have hθ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.smoothTransition :=
    Real.smoothTransition.contDiff.contMDiff
  have hsub : tsupport (fun x => Real.smoothTransition (z x)) ⊆ ⋃ i, S i := by
    refine closure_minimal (fun x hx => ?_) (hSlf.isClosed_iUnion hSc)
    have : s x ≠ 0 := fun h0 => hx (by simp [z, h0])
    obtain ⟨i, hi⟩ := not_forall.1 fun h => this (finsum_eq_zero_of_forall_eq_zero h)
    exact mem_iUnion.2
      ⟨i, subset_tsupport _ (left_ne_zero_of_mul hi), subset_tsupport _ (right_ne_zero_of_mul hi)⟩
  refine ⟨fun x => Real.smoothTransition (z x), fun x => Real.smoothTransition (3 * z x - 4),
    hθ.comp hz, hθ.comp ((contMDiff_const.mul hz).sub contMDiff_const), fun x => ?_,
    ?_, fun j C hC => ?_, fun p => ?_, fun x hx => ?_⟩
  · have e : s (x ∘ Equiv.swap (0 : Fin 2) 1) = s x := finsum_congr fun i => by simp [mul_comm]
    simp [z, q, e, add_comm (s fun _ => x 1)]
  · exact hsub.trans (iUnion_subset fun i x hx =>
      hNW i x (interior_subset (hρ i hx.1)) (interior_subset (hρ i hx.2)))
  · refine ((hlf.finite_nonempty_inter_compact hC).isCompact_biUnion fun i _ =>
      isCompact_univ_pi fun _ : Fin 2 => hNc i).of_isClosed_subset
        ((isClosed_tsupport _).inter (hC.isClosed.preimage (continuous_apply j))) ?_
    rintro x ⟨hx, hxC⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
    have hall : ∀ l, x l ∈ tsupport (ρ i) := fun l => by
      fin_cases l
      · exact hi.1
      · exact hi.2
    exact mem_iUnion₂.2 ⟨i, ⟨x j, hall j, hxC⟩, fun l _ => interior_subset (hρ i (hall l))⟩
  · filter_upwards [hz.continuous.continuousAt.eventually_const_lt
      (show (5 / 3 : ℝ) < z fun _ => p by rw [hzd]; norm_num)] with x hx
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · have h43 : (4 / 3 : ℝ) ≤ z x := by
      refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const hz.continuous) hx
      by_contra h
      exact hy (Real.smoothTransition.zero_of_nonpos (by
        linarith [not_le.1 (show ¬(4 / 3 : ℝ) ≤ z y from h)]))
    filter_upwards [hz.continuous.continuousAt.eventually_const_lt
      (show (1 : ℝ) < z x by linarith)] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le

end BVTheory
