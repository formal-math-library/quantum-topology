/-
The tubes of a link in period one, and exchanges along them as Dehn surgeries.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.ExchangeReparam
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.DehnSurgery

/-!
# Exchanges along the tubes of a link

The tubes of a link, read in period one, are a system of tubes.  An exchange of the circle factors
along them is a Dehn surgery with coefficients `0/1`.

## Main results

* `Knot.Tube.isTubeSystem_periodOne`: the tubes of period one are a system of tubes.
* `Canon.IsSurgeryExchange.isDehnSurgeryVia`: an exchange is a Dehn surgery with coefficients
  `0/1`.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric

variable {n : ℕ}

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link (𝓡 3) M n}

/-- The parametrizations of a tube, read in period one. -/
def periodOne (T : Tube L) (i : Fin n) (p : ℝ × ℂ) : M :=
  T i (2 * π * p.1, p.2)

omit [IsManifold (𝓡 3) ∞ M] in
@[simp] theorem periodOne_apply (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.periodOne i (t, w) = T i (2 * π * t, w) := rfl

/-- The tubes of period one of a tube are a system of tubes. -/
theorem isTubeSystem_periodOne (T : Tube L) : Canon.IsTubeSystem T.periodOne where
  isLocalDiffeomorph i p := by
    let A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π) (by positivity))).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℂ)
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) (A p) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => T.contMDiff_self i y)
        (T.mfderiv_self_bijective i _)
    exact (A.toDiffeomorph.isLocalDiffeomorph p).comp _ _ h1
  periodic i t z := by simp [mul_add, T.periodic]
  eq_imp i j p q e := by
    obtain ⟨hij, hw, k, hk⟩ := T.injective (i := i) (j := j) e
    refine ⟨hij, hw, -k, mul_left_cancel₀ (by positivity : 2 * π ≠ 0) ?_⟩
    push_cast
    linear_combination -hk

omit [IsManifold (𝓡 3) ∞ M] in
/-- The cores of the tubes of period one lie in the open tube. -/
theorem tubeCores_periodOne_subset (T : Tube L) : Canon.tubeCores T.periodOne ⊆ T.openTube :=
  iUnion_subset fun i => range_subset_iff.2 fun _ => T.apply_mem_openTube_iff.2 (by simp)

end Knot.Tube

namespace Canon.IsSurgeryExchange

open Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {L : _root_.Knot.Link (𝓡 3) M n}
  {T : _root_.Knot.Tube L}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {σ : Fin n → ℝ × ℂ → N} {ψ : M → N}

omit [CompactSpace M] in
/-- A point of a new solid torus off its core is a point of the exterior map. -/
theorem onSolidTorus_eq (h : IsSurgeryExchange o o' T.periodOne σ ψ) (i : Fin n) (a b : Circle)
    {r : ℝ} (hr : 0 < r) :
    onSolidTorus (σ i) (a, r * b) = ψ (T i (Complex.arg b, r * a)) := by
  have := h.exchange i (Complex.arg a / (2 * π)) (Complex.arg b / (2 * π)) r hr
  rw [unitPoint_arg, unitPoint_arg, T.periodOne_apply,
    mul_div_cancel₀ _ (by positivity)] at this
  exact this

/-- An exchange along the tubes of period one, cut along the unit tori, is a Dehn surgery with
coefficients `0/1` along the tube. -/
theorem isDehnSurgeryVia [T2Space N] (h : IsSurgeryExchange o o' T.periodOne σ ψ) :
    Manifold3.IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) (fun q => ψ q)
      (fun i p => onSolidTorus (σ i) (p.2, (p.1 : ℂ))) := by
  have hout : T.exterior ⊆ (tubeCores T.periodOne)ᶜ :=
    compl_subset_compl.2 T.tubeCores_periodOne_subset
  have hoff : ∀ i (t : ℝ) (w : ℂ), w ≠ 0 → T i (t, w) ∈ (tubeCores T.periodOne)ᶜ := by
    intro i t w hw hm
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
    exact hw (T.injective hs).2.1.symm
  have hcirc : ∀ u : Circle, ‖(u : ℂ)‖ = 1 := Circle.norm_coe
  have hper := h.target_tubes.periodic
  have hσinj : ∀ i j p q, onSolidTorus (σ i) p = onSolidTorus (σ j) q → i = j ∧ p = q := by
    intro i j p q e
    obtain ⟨rfl, -⟩ := h.target_tubes.eq_imp i j _ _ e
    exact ⟨rfl, h.target_tubes.injective_onSolidTorus i e⟩
  have hcore : ∀ i a, onSolidTorus (σ i) (a, 0) ∈ tubeCores σ := fun i a =>
    mem_iUnion.2 ⟨i, _, rfl⟩
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  refine ⟨fun i u => ⟨Manifold3.tubeCurve T i 0 1 u, Manifold3.tubeCurve_mem_exterior T i 0 1 u⟩,
    fun _ _ => rfl, ?_, fun i => ?_, fun i k hik => ?_, ?_, fun i => ?_, fun i => ?_,
    fun i u => ?_⟩
  · refine Continuous.isClosedEmbedding ?_ fun p q hpq =>
      Subtype.ext (h.injOn (hout p.2) (hout q.2) hpq)
    exact continuous_iff_continuousAt.2 fun q =>
      (h.isLocalDiffeomorphAt q (hout q.2)).contMDiffAt.continuousAt.comp
        continuous_subtype_val.continuousAt
  · refine Continuous.isClosedEmbedding
      ((h.target_tubes.isLocalDiffeomorph_onSolidTorus i).contMDiff.continuous.comp
        (by fun_prop)) fun p q hpq => ?_
    obtain ⟨-, e⟩ := hσinj _ _ _ _ hpq
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.2) e.1
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hik (hσinj _ _ _ _ hq).1.symm
  · refine Set.eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ tubeCores σ
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact .inr (mem_iUnion.2 ⟨i, (⟨0, by simp⟩, (tubeCover (t, 0)).1),
        onSolidTorus_tubeCover (hper i) (t, 0)⟩)
    · obtain ⟨x, hx, rfl⟩ := h.image_compl.ge hy
      by_cases hxT : x ∈ T.exterior
      · exact .inl ⟨⟨x, hxT⟩, rfl⟩
      · rw [Knot.Tube.exterior, mem_compl_iff, not_not] at hxT
        obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxT
        have hw0 : w ≠ 0 := fun h0 => hx (mem_iUnion.2 ⟨i, s / (2 * π), by
          simp [mul_div_cancel₀ _ (two_mul π ▸ ne_of_gt (by positivity) : 2 * π ≠ 0), h0]⟩)
        obtain ⟨r, a, hr, rfl⟩ := IsSurgeryGluing.exists_polar hw0
        have hr1 : ‖(r : ℂ) * Circle.exp s‖ ≤ 1 := by
          have : r < 1 := by simpa [abs_of_pos hr, hcirc] using hw
          simpa [abs_of_pos hr, hcirc] using this.le
        refine .inr (mem_iUnion.2 ⟨i, (⟨_, mem_closedBall_zero_iff.2 hr1⟩, a), ?_⟩)
        show onSolidTorus (σ i) (a, _) = _
        rw [h.onSolidTorus_eq i a _ hr, T.apply_arg_exp]
  · ext x
    constructor
    · rintro ⟨⟨q, rfl⟩, ⟨z, a⟩, hza⟩
      have hza' : onSolidTorus (σ i) (a, (z : ℂ)) = ψ q := hza
      have hz0 : (z : ℂ) ≠ 0 := fun h0 => by
        have hm := hcore i a
        rw [← h0, hza'] at hm
        exact h.image_compl.le ⟨_, hout q.2, rfl⟩ hm
      obtain ⟨r, b, hr, hzb⟩ := IsSurgeryGluing.exists_polar hz0
      have hr1 : r ≤ 1 := by
        simpa [hzb, abs_of_pos hr, hcirc] using mem_closedBall_zero_iff.1 z.2
      rw [hzb, h.onSolidTorus_eq i a b hr] at hza'
      have hq := h.injOn (hoff _ _ _ (by simp [hr.ne'])) (hout q.2) hza'
      have hr2 : 1 ≤ r := by
        have := T.apply_mem_exterior_iff.1 (hq ▸ q.2)
        simpa [abs_of_pos hr, hcirc] using this
      obtain rfl := le_antisymm hr1 hr2
      refine ⟨q, ?_, rfl⟩
      rw [mem_preimage, ← hq]
      exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, by simp [hcirc]⟩
    · rintro ⟨q, ⟨⟨s, w⟩, ⟨-, hw⟩, hq⟩, rfl⟩
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      refine ⟨mem_range_self q, (⟨_, mem_closedBall_zero_iff.2 (hcirc (Circle.exp s)).le⟩,
        ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩), ?_⟩
      show onSolidTorus (σ i) (⟨w, _⟩, _) = _
      have := h.onSolidTorus_eq i ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩ (Circle.exp s) one_pos
      rw [Complex.ofReal_one, one_mul, one_mul, T.apply_arg_exp] at this
      rw [this]
      exact congrArg ψ hq
  · ext x
    constructor
    · rintro ⟨⟨z, a⟩, hz, rfl⟩
      obtain ⟨r, b, hr, hzb⟩ := IsSurgeryGluing.exists_polar (z := (z : ℂ))
        (norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero))
      have hr1 : r = 1 := by simpa [hzb, abs_of_pos hr, hcirc] using hz
      subst hr1
      have hmem : T i (Complex.arg b, (a : ℂ)) ∈ T.boundaryTorus i :=
        T.apply_mem_boundaryTorus_iff.2 ⟨rfl, hcirc a⟩
      refine ⟨⟨_, T.boundaryTorus_subset_exterior i hmem⟩, hmem, ?_⟩
      show ψ _ = onSolidTorus (σ i) (a, (z : ℂ))
      rw [hzb, h.onSolidTorus_eq i a b hr, Complex.ofReal_one, one_mul]
    · rintro ⟨q, ⟨⟨s, w⟩, ⟨-, hw⟩, hq⟩, rfl⟩
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      refine ⟨(⟨_, mem_closedBall_zero_iff.2 (hcirc (Circle.exp s)).le⟩,
        ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩), hcirc _, ?_⟩
      show onSolidTorus (σ i) (⟨w, _⟩, _) = _
      have := h.onSolidTorus_eq i ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩ (Circle.exp s) one_pos
      rw [Complex.ofReal_one, one_mul, one_mul, T.apply_arg_exp] at this
      rw [this]
      exact congrArg ψ hq
  · show onSolidTorus (σ i) ((1 : Circle), (u : ℂ)) = _
    have := h.onSolidTorus_eq i 1 u one_pos
    rw [Complex.ofReal_one, one_mul, one_mul] at this
    rw [this]
    refine congrArg ψ ?_
    simp [Manifold3.tubeCurve]

end Canon.IsSurgeryExchange
