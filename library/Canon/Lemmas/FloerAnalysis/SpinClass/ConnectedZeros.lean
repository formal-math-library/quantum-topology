/-
Zeros of a field on a three-manifold that cancel inside a connected open set.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.BallChangeExists
import Canon.Lemmas.Manifold.ChartTransport
import Canon.Lemmas.Manifold.MovePoints

/-!
# Zeros in a connected open set

Let the zeros of a field on a three-manifold be linear, half of them of each sign, and let them lie
in a connected open set. A diffeomorphism that rests off this set carries small balls to balls that
contain one zero of each sign. So the field can be changed inside the set into one without zeros.

## Main results

* `FloerAnalysis.SpinClass.exists_ne_zero_off_compact`
-/

open scoped Manifold ContDiff Topology
open Function Metric Set

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {w : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Zeros in a connected open set cancel**, if half of them have each sign. -/
theorem exists_ne_zero_off_compact {ι : Type*} [Finite ι]
    (hw : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)) {V : Set M} (hV : IsOpen V)
    (hVc : IsPreconnected V) {p q : ι → M} (hpq : Injective (Sum.elim p q)) (hp : ∀ i, p i ∈ V)
    (hq : ∀ i, q i ∈ V) (h0 : ∀ x, w x = 0 → ∃ i, x = p i ∨ x = q i)
    {e f : ι → OpenPartialHomeomorph M R3} {ε δ : ι → Fin 3 → ℝ}
    (he : ∀ i, IsLinearIn w (e i) (ε i)) (hpe : ∀ i, p i ∈ (e i).source) (hep : ∀ i, e i (p i) = 0)
    (hf : ∀ i, IsLinearIn w (f i) (δ i)) (hqf : ∀ i, q i ∈ (f i).source) (hfq : ∀ i, f i (q i) = 0)
    (hs : ∀ i, (∏ j, ε i j) * ∏ j, δ i j < 0) :
    ∃ u, SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u ∧
      ∃ C ⊆ V, IsCompact C ∧ ∀ x ∉ C, u x = w x := by
  classical
  have hpi : Injective p := hpq.comp Sum.inl_injective
  have hqi : Injective q := hpq.comp Sum.inr_injective
  have hpq' (i j : ι) : p i ≠ q j := fun h => Sum.inl_ne_inr (hpq (a₁ := .inl i) (a₂ := .inr j) h)
  -- small balls about the points `p i`
  obtain ⟨U, hU, hUd⟩ := (finite_range p).t2_separation
  have hball (i : ι) : ∃ r > 0, closedBall 0 r ⊆ (e i).target ∩ (e i).symm ⁻¹'
      ((U (p i) ∩ V) \ range q) := nhds_basis_closedBall.mem_iff.1 <|
    ((e i).isOpen_inter_preimage_symm
      (((hU _).2.inter hV).sdiff (finite_range q).isClosed)).mem_nhds ⟨hep i ▸ (e i).map_source
        (hpe i), by
          rw [mem_preimage, ← hep i, (e i).left_inv (hpe i)]
          exact ⟨⟨(hU _).1, hp i⟩, fun ⟨j, hj⟩ => hpq' i j hj.symm⟩⟩
  choose r hr hrt using hball
  set n : ι → R3 := fun i => (r i / 4) • EuclideanSpace.single 0 1
  have hn (i : ι) : ‖n i‖ = r i / 4 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by linarith [hr i])]
  have hn0 (i : ι) : n i ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; linarith [hr i])
  have hB (i : ι) : closedBall (n i) (3 * ‖n i‖) ⊆ closedBall 0 (r i) :=
    closedBall_subset_closedBall' (by rw [dist_zero_right, hn]; linarith)
  have h2 (i : ι) : (2 : ℝ) • n i ∈ closedBall (0 : R3) (r i) := by
    rw [mem_closedBall_zero_iff, norm_smul, hn, Real.norm_two]
    linarith [hr i]
  have h0r (i : ι) : (0 : R3) ∈ closedBall (0 : R3) (r i) := mem_closedBall_self (hr i).le
  have hp0 (i : ι) : (e i).symm 0 = p i := by rw [← hep i, (e i).left_inv (hpe i)]
  -- the points that are moved to the points `q i`
  set b : ι → M := fun i => (e i).symm ((2 : ℝ) • n i)
  have hUi {i j : ι} {y z : R3} (hy : y ∈ closedBall (0 : R3) (r i))
      (hz : z ∈ closedBall (0 : R3) (r j)) (h : (e i).symm y = (e j).symm z) : i = j := by
    by_contra hij
    exact disjoint_left.1 (hUd ⟨i, rfl⟩ ⟨j, rfl⟩ (hpi.ne hij)) (hrt i hy).2.1.1
      (h ▸ (hrt j hz).2.1.1)
  have hb : Injective (Sum.elim p b) := by
    have h3 (i j : ι) : p i ≠ b j := fun h => by
      rw [← hp0] at h
      obtain rfl := hUi (h0r i) (h2 j) h
      have h4 := (e i).symm.injOn (hrt i (h0r i)).1 (hrt i (h2 i)).1 h
      exact smul_ne_zero two_ne_zero (hn0 i) h4.symm
    rintro (i | i) (j | j) h
    exacts [congrArg _ (hpi h), absurd h (h3 i j), absurd h.symm (h3 j i),
      congrArg _ (hUi (h2 i) (h2 j) h)]
  obtain ⟨φ, hφ, hφV, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡 3) (by simp) hV hVc (fun x _ => BoundarylessManifold.isInteriorPoint) hb hpq
    (by rintro (i | i); exacts [hp i, (hrt i (h2 i)).2.1.2])
    (by rintro (i | i); exacts [hp i, hq i])
  have hφp (i : ι) : φ (p i) = p i := hφ (.inl i)
  have hφb (i : ι) : φ (b i) = q i := hφ (.inr i)
  have hφV' {x : M} (hx : x ∈ V) : φ x ∈ V := by
    by_contra h
    have h3 : φ x = x := φ.injective (hφV _ h)
    exact h (h3.symm ▸ hx)
  -- the charts
  set ψ : ι → OpenPartialHomeomorph M R3 := fun i => Manifold.chartMap φ.toHomeomorph (e i)
  have hψ (i : ι) : ψ i ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    Manifold.chartMap_mem_maximalAtlas φ le_rfl (he i).1
  have hψs (i : ι) (y : R3) : (ψ i).symm y = φ ((e i).symm y) := rfl
  have hψt (i : ι) : (ψ i).target = (e i).target := Manifold.chartMap_target _ _
  have hψ0 (i : ι) : (ψ i).symm 0 = p i := by rw [hψs, hp0, hφp]
  have hψ2 (i : ι) : (ψ i).symm ((2 : ℝ) • n i) = q i := hφb i
  have hmem (i : ι) : (0 : R3) ∈ ball (n i) (3 * ‖n i‖) ∧
      (2 : ℝ) • n i ∈ ball (n i) (3 * ‖n i‖) := by
    constructor <;> rw [mem_ball, dist_eq_norm]
    · rw [zero_sub, norm_neg, hn]
      linarith [hr i]
    · rw [two_smul, add_sub_cancel_right, hn]
      linarith [hr i]
  have hat (i : ι) {y : R3} (hy : y ∈ closedBall (0 : R3) (r i)) : (ψ i).symm y ∈ (ψ i).source ∧
      ψ i ((ψ i).symm y) = y :=
    have h3 : y ∈ (ψ i).target := hψt i ▸ (hrt i hy).1
    ⟨(ψ i).map_target h3, (ψ i).right_inv h3⟩
  choose A hA hAd using fun i => (he i).exists_hasFDerivAt_coordinates (hψ i) (hpe i) (hep i)
    (hψ0 i ▸ (hat i (h0r i)).1)
  choose B hB' hBd using fun i => (hf i).exists_hasFDerivAt_coordinates (hψ i) (hqf i) (hfq i)
    (hψ2 i ▸ (hat i (h2 i)).1)
  have hw0 {v : Fin 3 → ℝ} {g : OpenPartialHomeomorph M R3} (hg : IsLinearIn w g v) {x : M}
      (hx : x ∈ g.source) (h : g x = 0) : w x = 0 := by
    have h3 : g.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hg.1).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hg.1).mdifferentiableOn (by simp)⟩
    refine h3.mfderiv_injective hx (((hg.2 x hx).trans ?_).trans (map_zero _).symm)
    ext j
    simp [h]
  obtain ⟨u, hu, huw⟩ := exists_ne_zero_off_balls hw hψ hn0
    (fun i => (hB i).trans fun y hy => hψt i ▸ (hrt i hy).1)
    (fun i j hij => disjoint_left.2 fun x ⟨y, hy, hx⟩ ⟨z, hz, hx'⟩ => hij <|
      hUi (hB i hy) (hB j hz) (φ.injective (hx.trans hx'.symm)))
    (fun x hx => by
      obtain ⟨i, rfl | rfl⟩ := h0 x hx
      exacts [⟨i, 0, (hmem i).1, hψ0 i⟩, ⟨i, _, (hmem i).2, hψ2 i⟩])
    (fun i y hy hx => by
      obtain ⟨j, h3 | h3⟩ := h0 _ hx
      · rw [← hψ0 j] at h3
        obtain rfl := hUi (hB i hy) (h0r j) (φ.injective h3)
        exact Or.inl ((hat i (hB i hy)).2.symm.trans
          ((congrArg (ψ i) h3).trans (hat i (h0r i)).2))
      · rw [← hψ2 j] at h3
        obtain rfl := hUi (hB i hy) (h2 j) (φ.injective h3)
        exact Or.inr ((hat i (hB i hy)).2.symm.trans
          ((congrArg (ψ i) h3).trans (hat i (h2 i)).2)))
    (fun i => by rw [hψ0]; exact hw0 (he i) (hpe i) (hep i))
    (fun i => by rw [hψ2]; exact hw0 (hf i) (hqf i) (hfq i))
    (A := A) (B := B) (fun i => by rw [← (hat i (h0r i)).2, hψ0]; exact hA i)
    (fun i => by rw [← (hat i (h2 i)).2, hψ2]; exact hB' i)
    fun i => by rw [hAd, hBd, mul_comm]; exact hs i
  refine ⟨u, hu, _, iUnion_subset fun i => ?_, isCompact_iUnion fun i => ?_, huw⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hφV' (hrt i (hB i hy)).2.1.2
  · exact (isCompact_closedBall _ _).image_of_continuousOn
      ((ψ i).continuousOn_symm.mono fun y hy => hψt i ▸ (hrt i (hB i hy)).1)

end FloerAnalysis.SpinClass
