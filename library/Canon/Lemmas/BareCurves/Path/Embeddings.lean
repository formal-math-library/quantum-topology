/-
The embeddings of the resolved conifold along a deformation of a conormal.
-/
import Canon.Lemmas.BareCurves.Path.TorusFamily
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.FamilyIsotopy
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldEmbedding

/-!
# The identifications with the resolved conifold along a deformation

The Lagrangian of a knot in the resolved conifold deforms to the shifted conormal.  Let a manifold
be embedded onto the resolved conifold.  If the embedding moves instead, the threefold of the
manifold that is at first the Lagrangian of the knot stays fixed, and is the shifted conormal at the
end.

## Main result

* `BareCurves.exists_embeddings`
-/

open ConifoldTransition Function Manifold Set SkeinCount Topology
open Supplements (IsTorusDeformation)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The distance from the zero section, on a logarithmic scale. -/
private def logSize (y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : ℝ :=
  Real.log (1 + (∑ i, ∑ j, Complex.normSq (y.2 i j)) ^ 2)

private theorem contDiff_logSize : ContDiff ℝ ∞ logSize := by
  unfold logSize
  refine ContDiff.log ?_ fun y => by positivity
  simp only [Complex.normSq_eq_norm_sq]
  exact contDiff_const.add ((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ContDiff.norm_sq ℝ (by fun_prop)).pow 2)

private theorem norm_le_of_logSize_le {y : Coord} (hy : y ∈ resolvedConifold) {r : ℝ}
    (hr : logSize y ≤ r) : ‖y‖ ≤ Real.exp r + 1 := by
  have h1 : ∀ i j, Complex.normSq (y.2 i j) ≤ ∑ i, ∑ j, Complex.normSq (y.2 i j) := fun i j =>
    (Finset.single_le_sum (f := fun j => Complex.normSq (y.2 i j))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, Complex.normSq (y.2 i j))
        (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
  have h2 : 1 + (∑ i, ∑ j, Complex.normSq (y.2 i j)) ^ 2 ≤ Real.exp r := by
    rwa [← Real.log_le_iff_le_exp (by positivity)]
  have h3 := Real.exp_pos r
  refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)
  · have h4 : y.1 k * y.1 k ≤ y.1 ⬝ᵥ y.1 := Finset.single_le_sum (f := fun k => y.1 k * y.1 k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ k)
    rw [hy.1] at h4
    exact (abs_le_of_sq_le_sq (a := y.1 k) (b := 1) (by linarith) zero_le_one).trans (by linarith)
  · have h4 := h1 i j
    rw [Complex.normSq_eq_norm_sq] at h4
    set N := ∑ i, ∑ j, Complex.normSq (y.2 i j)
    exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (N - 1)]) (by positivity) |>.2

/-- The logarithmic scale changes at bounded speed when the speed is bounded at the scale of the
distance. -/
private theorem abs_deriv_log_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : ℝ → V} {s B : ℝ} (hk : DifferentiableAt ℝ k s) (hB : ‖deriv k s‖ ≤ B * (1 + ‖k s‖)) :
    |deriv (fun s => Real.log (1 + (4 * ‖k s‖) ^ 2)) s| ≤ 32 * |B| := by
  have h1 : HasDerivAt (fun s => Real.log (1 + (4 * ‖k s‖) ^ 2))
      (16 * (2 * inner ℝ (k s) (deriv k s)) / (1 + (4 * ‖k s‖) ^ 2)) s := by
    have h2 : (fun s => 1 + (4 * ‖k s‖) ^ 2) = fun s => 1 + 16 * ‖k s‖ ^ 2 :=
      funext fun s => by ring
    have h3 : HasDerivAt (fun s => 1 + (4 * ‖k s‖) ^ 2) (16 * (2 * inner ℝ (k s) (deriv k s))) s :=
      h2 ▸ (hk.hasDerivAt.norm_sq.const_mul 16).const_add 1
    exact h3.log (by positivity)
  rw [h1.deriv, abs_div, abs_of_pos (a := 1 + (4 * ‖k s‖) ^ 2) (by positivity),
    div_le_iff₀ (by positivity), abs_mul, abs_mul, abs_two, abs_of_pos (a := (16 : ℝ)) (by simp)]
  have h2 := abs_real_inner_le_norm (k s) (deriv k s)
  have h3 : ‖deriv k s‖ ≤ |B| * (1 + ‖k s‖) :=
    hB.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
  calc 16 * (2 * |inner ℝ (k s) (deriv k s)|) ≤ 16 * (2 * (‖k s‖ * (|B| * (1 + ‖k s‖)))) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = 32 * |B| * (‖k s‖ + ‖k s‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (‖k s‖ - 1), norm_nonneg (k s), sq_nonneg ‖k s‖]) (by positivity)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {i : thickening Homfly.Annulus.region → X} {γ : ℝ → EuclideanSpace ℝ (Fin 4)}

/-- A map into an embedded manifold is smooth if it is smooth in the vector space. -/
private theorem contMDiff_of_comp_eq {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] {e : X → V}
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) {G : P → X} {g : P → V} (hg : ContDiff ℝ ∞ g)
    (h : ∀ q, e (G q) = g q) : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ G := fun q => by
  refine contMDiffAt_of_immersion_comp he.contMDiff he.isEmbedding.isInducing
    (he.isImmersion.injective_mfderiv (by simp) _) ?_
  rw [show e ∘ G = g from funext h]
  exact hg.contMDiff q

/-- **The embeddings along a deformation.** The threefold is fixed and the identification with the
resolved conifold moves: from the Lagrangian of the knot back to the shifted conormal. -/
theorem exists_embeddings {β : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {δ : ℝ} {C : ℕ → ℝ}
    {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : IsTorusDeformation β γ δ C F) {e : X → Coord}
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    (hi : ∀ x, conifoldMap (F 1 x) = e (i (torusPoint x))) : ∃ e' : ℝ → X → Coord,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Coord) ∞ (fun q : ℝ × X => e' q.1 q.2) ∧
      IsProperMap (fun q : ℝ × X => (q.1, e' q.1 q.2)) ∧ (∀ t ≤ 0, e' t = e) ∧
      ∀ t, IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ (e' t) ∧ range (e' t) = resolvedConifold ∧
        ∀ x, e' t (i (torusPoint x)) = conifoldMap (F (1 - Real.smoothTransition t) x) := by
  have hemb := he.isEmbedding
  have hp := isProperMap_of_isSmoothEmbedding he hr
  have : T2Space X := hemb.t2Space
  have : SigmaCompactSpace X :=
    (IsClosedEmbedding.of_isEmbedding_isClosedMap hemb hp.isClosedMap).sigmaCompactSpace
  obtain ⟨K, hK, hKm, hK0, hK1, hKt, hKp, hKi, hKj, ⟨A, hA⟩, B, hB⟩ := exists_torusFamily h
  have hKG : ∀ s t x, ∃ y, e y = conifoldMap (K s t x) := fun s t x => by
    rw [← mem_range, hr]
    exact (conifoldMap_mem (hKm s t x).1 (hKm s t x).2).1
  choose G hG using hKG
  have hG2 : ∀ s t x, (e (G s t x)).2 ≠ 0 := fun s t x h0 => by
    have h1 := conifoldMap_mem (hKm s t x).1 (hKm s t x).2
    rw [← hG] at h1
    exact h1.2 ⟨h1.1, h0⟩
  have hGs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ × ℂ) 𝓘(ℝ, E) ∞
      fun q : ℝ × ℝ × ℝ × ℂ => G q.1 q.2.1 q.2.2 :=
    contMDiff_of_comp_eq he (g := conifoldMap ∘ fun q : ℝ × ℝ × ℝ × ℂ => K q.1 q.2.1 q.2.2)
      (contDiff_iff_contDiffAt.2 fun q =>
        (contDiffAt_conifoldMap (hKm q.1 q.2.1 q.2.2).1 (hKm q.1 q.2.1 q.2.2).2).comp q
          hK.contDiffAt) fun q => hG q.1 q.2.1 q.2.2
  have hGi : ∀ s t x, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) (G s t) x) := fun s t x => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) (G s t) x :=
      (hGs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contMDiff
        (f := fun x : ℝ × ℂ => (s, t, x))).mdifferentiable (by simp) x
    have h2 : MDifferentiableAt 𝓘(ℝ, E)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (conifoldInverse ∘ e)
        (G s t x) :=
      ((contDiffAt_conifoldInverse (hG2 s t x)).contMDiffAt.comp _
        (he.contMDiff _)).mdifferentiableAt (by simp)
    have h3 : K s t = (conifoldInverse ∘ e) ∘ G s t := funext fun x => by
      rw [comp_apply, comp_apply, hG, conifoldInverse_conifoldMap (hKm s t x).1 (hKm s t x).2]
    have h4 := mfderiv_comp x h2 h1
    have h5 := hKi s t x
    rw [← mfderiv_eq_fderiv, h3, h4] at h5
    exact Injective.of_comp h5
  have hπ := Real.pi_pos
  have hGp : ∀ s t x (k : ℤ), G s t (x + k • ((2 * Real.pi, 0) : ℝ × ℂ)) = G s t x :=
    fun s t x k => hemb.injective (by
      rw [hG, hG, ← hKp s t x.1 x.2 k]
      congr 2
      ext <;> simp)
  have hGj : ∀ s t x y, G s t x = G s t y → ∃ k : ℤ, x + k • ((2 * Real.pi, 0) : ℝ × ℂ) = y :=
    fun s t x y h => by
      have h1 := congrArg e h
      rw [hG, hG] at h1
      obtain ⟨h2, k, hk⟩ := hKj s t x y (injOn_conifoldMap (hKm s t x) (hKm s t y) h1)
      refine ⟨-k, Prod.ext ?_ ?_⟩
      · simp
        linarith
      · simp [h2]
  have hGc : ∀ (Q : Set X) (r : ℝ), IsCompact Q → ∃ D : Set (ℝ × ℂ), IsCompact D ∧ ∀ s t x,
      |s| ≤ r → |t| ≤ r → G s t x ∈ Q → ∃ k : ℤ, x + k • ((2 * Real.pi, 0) : ℝ × ℂ) ∈ D :=
    fun Q r hQ => by
      obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn
        (f := fun y => ∑ i, ∑ j, Complex.normSq ((e y).2 i j)) (by
          have := hemb.continuous
          simp only [Complex.normSq_apply]
          fun_prop)
      refine ⟨Icc (-Real.pi) Real.pi ×ˢ Metric.closedBall 0 (|A| * (1 + M)),
        isCompact_Icc.prod (isCompact_closedBall _ _), fun s t x _ _ hx => ?_⟩
      obtain ⟨k, hk⟩ := exists_abs_add_sub_le x.1 0
      have h1 := hM _ hx
      rw [hG, sum_normSq_conifoldMap (hKm s t x).1 (hKm s t x).2] at h1
      refine ⟨k, ?_, ?_⟩
      · simpa [abs_le] using hk
      · have h2 := hA s t x
        have h3 : ‖(K s t x).2‖ ≤ M := by
          rw [Real.norm_of_nonneg (by positivity)] at h1
          linarith [norm_nonneg (K s t x).2]
        simp
        refine h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)).trans ?_)
        gcongr
  obtain ⟨ψ, hψ, hψp, hψ0, hψ1⟩ := exists_isotopy_of_family hGs hGi hGp hGj hGc
    (ρ := fun y => logSize (e y)) (contDiff_logSize.contMDiff.comp he.contMDiff)
    (fun y => Real.log_nonneg (by linarith [sq_nonneg (∑ i, ∑ j, Complex.normSq ((e y).2 i j))]))
    (fun r => (isCompact_preimage_closedBall he hr (Real.exp r + 1)).of_isClosed_subset
      (isClosed_Iic.preimage (contDiff_logSize.continuous.comp hemb.continuous)) fun y hy =>
        mem_closedBall_zero_iff.2 (norm_le_of_logSize_le (hr ▸ mem_range_self y) hy))
    (C := 32 * |B|) (by positivity) (fun s t x => by
      have h1 : (fun s => logSize (e (G s t x))) =
          fun s => Real.log (1 + (4 * ‖(K s t x).2‖) ^ 2) := funext fun s => by
        rw [logSize, hG, sum_normSq_conifoldMap (hKm s t x).1 (hKm s t x).2]
      rw [h1]
      exact abs_deriv_log_le ((hK.comp (contDiff_id.prodMk contDiff_const)
        (f := fun s : ℝ => (s, t, x))).snd.differentiable (by simp) s) (hB s t x))
  refine ⟨fun t => e ∘ ψ t, he.contMDiff.comp hψ, (isProperMap_id.prodMap hp).comp hψp,
    fun t ht => funext fun y => ?_, fun t => ⟨he.comp_diffeomorph _, ?_, fun x => ?_⟩⟩
  · change e (ψ t y) = e y
    rw [hψ0]
    intro s x
    refine hemb.injective ?_
    rw [hG, hG, hKt t ht, hKt t ht]
  · exact ((ψ t).surjective.range_comp e).trans hr
  · change e (ψ t (i (torusPoint x))) = _
    rw [← show G 0 t x = i (torusPoint x) from hemb.injective (by rw [hG, hK0, hi]), hψ1, hG, hK1]

end BareCurves

end
