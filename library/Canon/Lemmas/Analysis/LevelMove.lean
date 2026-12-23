/-
Moving points smoothly to the levels of a map.
-/
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Moving points to the levels of a map

At a point where the derivative of a map to a finite-dimensional space is onto, the nearby points
can be moved smoothly to any nearby level.

## Main result

* `exists_moveToLevel`
-/

open Filter Topology Set
open scoped Manifold

/-- **Moving points to levels:** near a point where the derivative of a smooth map is onto, each
point can be moved smoothly to each level near its own; it is not moved if it lies there. -/
theorem exists_moveToLevel {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F}
    {a : E} {n : WithTop ℕ∞} (hf : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ n f x) (hn : n ≠ 0)
    (hs : Function.Surjective (fderiv ℝ f a)) :
    ∃ (ψ : E × F → E) (O : Set (E × F)), IsOpen O ∧ (a, f a) ∈ O ∧ ContDiffOn ℝ n ψ O ∧
      (∀ q ∈ O, f (ψ q) = q.2) ∧ ∀ᶠ x in 𝓝 a, ψ (x, f x) = x := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set f' := fderiv ℝ f a
  obtain ⟨R₀, hR₀⟩ := LinearMap.exists_rightInverse_of_surjective (f' : E →ₗ[ℝ] F)
    (LinearMap.range_eq_top.2 hs)
  let R : F →L[ℝ] E := R₀.toContinuousLinearMap
  have hR (w : F) : f' (R w) = w := LinearMap.congr_fun hR₀ w
  let G : E × F → E × F := fun q => (q.1, f (q.1 + R q.2))
  let T : (E × F) ≃L[ℝ] E × F := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ E F).prod (f'.coprod (ContinuousLinearMap.id ℝ F)))
    ((ContinuousLinearMap.fst ℝ E F).prod ((-f').coprod (ContinuousLinearMap.id ℝ F)))
    (fun q => by simp) fun q => by simp
  have h0 : a + R 0 = a := by simp
  have hj : ContDiff ℝ n fun q : E × F => q.1 + R q.2 :=
    contDiff_fst.add (R.contDiff.comp contDiff_snd)
  have hG : ∀ᶠ q in 𝓝 (a, (0 : F)), ContDiffAt ℝ n G q := by
    have h1 := hj.continuous.tendsto (a, (0 : F))
    rw [h0] at h1
    filter_upwards [h1.eventually hf] with q hq
    exact contDiffAt_fst.prodMk (ContDiffAt.comp q hq hj.contDiffAt)
  have hG' : HasFDerivAt G (T : E × F →L[ℝ] E × F) (a, 0) := by
    have h1 : HasFDerivAt f f' (a + R 0) := by
      rw [h0]
      exact (hf.self_of_nhds.differentiableAt hn).hasFDerivAt
    have h2 : HasFDerivAt (fun q : E × F => q.1 + R q.2) ((ContinuousLinearMap.fst ℝ E F) +
        R.comp (ContinuousLinearMap.snd ℝ E F)) (a, 0) :=
      hasFDerivAt_fst.add (R.hasFDerivAt.comp (a, (0 : F)) hasFDerivAt_snd)
    refine (hasFDerivAt_fst.prodMk (HasFDerivAt.comp (a, (0 : F)) h1 h2)).congr_fderiv ?_
    ext q <;> simp [T, hR]
  have hG0 (x : E) : G (x, 0) = (x, f x) := by simp [G]
  obtain ⟨Φ, ha, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (I := 𝓘(ℝ, E × F)) (J := 𝓘(ℝ, E × F)) hn (BoundarylessManifold.isInteriorPoint' (a, (0 : F)))
    (hG.mono fun q hq => hq.contMDiffAt) (by
      rw [mfderiv_eq_fderiv, hG'.fderiv]
      exact T.bijective)
  have hO : (a, f a) ∈ Φ.target := by
    rw [← hG0, hΦ ha]
    exact Φ.map_source' ha
  refine ⟨fun q => (Φ.invFun q).1 + R (Φ.invFun q).2, Φ.target, Φ.open_target, hO,
    hj.comp_contDiffOn Φ.contMDiffOn_invFun.contDiffOn, fun q hq => ?_, ?_⟩
  · exact congrArg Prod.snd ((hΦ (Φ.map_target' hq)).trans (Φ.right_inv' hq))
  · have h1 : Tendsto (fun x : E => (x, (0 : F))) (𝓝 a) (𝓝 (a, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto a
    filter_upwards [h1.eventually (Φ.open_source.mem_nhds ha)] with x hx
    have h2 : Φ.invFun (x, f x) = (x, 0) := by
      rw [← hG0, hΦ hx]
      exact Φ.left_inv' hx
    simp [h2]
