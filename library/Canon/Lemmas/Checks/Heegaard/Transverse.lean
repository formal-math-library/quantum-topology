/-
Circles of a Heegaard diagram are in general position when they meet transversally.
-/
import Canon.Lemmas.Checks.Heegaard.ComplexOrientation
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# Crossings of smooth circles and transversality

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, take
Heegaard diagrams in general position: the circles of the two handlebodies are smooth and meet
transversally.  The library asks for a coordinate system of the three-manifold which straightens
the two circles at each of their common points.  Here this is shown to be the same.

## Main results

* `Checks.Heegaard.exists_isHeegaardCrossing_iff`: two smooth circles on a Heegaard surface cross
  at a common point exactly when their velocities there are linearly independent.
* `Checks.Heegaard.isComplexHeegaardDiagram_iff`: a diagram with a complex structure is a pointed
  Heegaard diagram with smooth circles that meet transversally, and a complex structure on its
  surface.
-/

open Set Filter Topology Module Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

namespace Checks.Heegaard

section Velocity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A smoothly embedded circle has a velocity, not zero, at every parameter. -/
theorem exists_hasDerivAt_of_isSmoothEmbedding {α : Circle → M}
    (hα : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ α) (s : Circle) :
    ∃ u : E, u ≠ 0 ∧ HasDerivAt (fun θ : ℝ => chartAt E (α s) (α (s * Circle.exp θ))) u 0 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = s := ⟨Complex.arg s, Circle.exp_arg s⟩
  have hd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E) α (Circle.exp t) :=
    hα.contMDiff.mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have h1 := Manifold.mfderiv_comp_circleExp_ne_zero hd
    (hα.isImmersion.injective_mfderiv (by simp) _)
  let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (α ∘ Circle.exp) t
  have h2 : HasFDerivAt (fun θ : ℝ => chartAt E (α (Circle.exp t)) (α (Circle.exp θ))) L t := by
    have h := (hd.comp t he).hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h
    exact hasFDerivWithinAt_univ.1 h
  refine ⟨L 1, fun h => h1 (show L = 0 from ContinuousLinearMap.ext_ring h), ?_⟩
  have h4 := HasDerivAt.comp_const_add t 0 (by rw [add_zero]; exact h2.hasDerivAt)
  simpa only [Circle.exp_add] using h4

end Velocity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {H₁ H₂ : Set M}

/-- A curve of the manifold on the Heegaard surface, read in a ball in which the surface is the
horizontal plane. -/
theorem exists_curve_of_ball {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
    (hψ1 : ∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) (hψ2 : ∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) {a : Circle → M}
    (ha : ContMDiff (𝓡 1) (𝓡 3) ∞ a) (hr : range a ⊆ H₁ ∩ H₂) {s : Circle} (hs : ψ 0 = a s) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = 0 ∧ ∀ᶠ θ in 𝓝 0, ContDiffAt ℝ ∞ γ θ ∧ γ θ 2 = 0 ∧
      ψ (γ θ) = a (s * Circle.exp θ) := by
  let e := (hψ 0).localInverse
  have hmem : a s ∈ e.source := hs ▸ (hψ 0).localInverse_mem_source
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun θ : ℝ => a (s * Circle.exp θ) :=
    ha.comp (contMDiff_mul_left.comp (contMDiff_circleExp.of_le le_top))
  refine ⟨fun θ => e (a (s * Circle.exp θ)), ?_, ?_⟩
  · simp only [Circle.exp_zero, mul_one, ← hs]
    exact (hψ 0).localInverse_left_inv (hψ 0).localInverse_mem_target
  · filter_upwards [hc.continuous.continuousAt.eventually_mem
      (e.open_source.mem_nhds (by simpa using hmem))] with θ hθ
    have h1 : ψ (e (a (s * Circle.exp θ))) = a (s * Circle.exp θ) :=
      (hψ 0).localInverse_right_inv hθ
    refine ⟨?_, ?_, h1⟩
    · refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp θ ?_ hc.contMDiffAt)
      exact (hψ 0).localInverse_contMDiffOn.contMDiffAt (e.open_source.mem_nhds hθ)
    · have h2 := hr (mem_range_self (s * Circle.exp θ))
      rw [← h1, mem_inter_iff, hψ1, hψ2] at h2
      exact le_antisymm h2.1 h2.2

/-- The embedding of `ℝ³` as a ball about the origin, on the points of the axes. -/
theorem univBall_apply {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 3)) :
    OpenPartialHomeomorph.univBall 0 r v = (r * (√(1 + ‖v‖ ^ 2))⁻¹) • v := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  simp [OpenPartialHomeomorph.univUnitBall, OpenPartialHomeomorph.unitBallBall, smul_smul]

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ}

/-- Two circles on the Heegaard surface with linearly independent velocities at a common point cross
there, when the surface is the horizontal plane of a ball about this point: in the ball, the two
curves are the axes of new coordinates. -/
theorem exists_isHeegaardCrossing_of_ball (hsp : IsHeegaardSplitting g H₁ H₂)
    {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) (hψ1 : ∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0)
    (hψ2 : ∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) {a b : Circle → M}
    (ha : ContMDiff (𝓡 1) (𝓡 3) ∞ a) (hb : ContMDiff (𝓡 1) (𝓡 3) ∞ b) (hai : Function.Injective a)
    (hbi : Function.Injective b) (har : range a ⊆ H₁ ∩ H₂) (hbr : range b ⊆ H₁ ∩ H₂) {s t : Circle}
    (hs : ψ 0 = a s) (ht : ψ 0 = b t)
    (hv : LinearIndependent ℝ
      ![deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (ψ 0) (a (s * Circle.exp θ))) 0,
        deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (ψ 0) (b (t * Circle.exp θ))) 0]) :
    ∃ ε : ℤˣ, IsHeegaardCrossing o H₁ H₂ a b s t ε := by
  obtain ⟨γ, hγ0, hγ⟩ := exists_curve_of_ball hψ hψ1 hψ2 ha har hs
  obtain ⟨δ, hδ0, hδ⟩ := exists_curve_of_ball hψ hψ1 hψ2 hb hbr ht
  -- the two curves as axes of the plane
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    γ (v 0) + δ (v 1) + v 2 • EuclideanSpace.single 2 1
  have hF0 : F 0 = 0 := by simp [F, hγ0, hδ0]
  have hproj : ∀ (i : Fin 3) {p : ℝ → Prop}, (∀ᶠ θ in 𝓝 0, p θ) →
      ∀ᶠ v : EuclideanSpace ℝ (Fin 3) in 𝓝 0, p (v i) := fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto' 0 0 (by simp)).eventually
  have hFs : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ F v := by
    filter_upwards [hproj 0 hγ, hproj 1 hδ] with v h0 h1
    have hp : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v i) v := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    exact ((h0.1.comp v (hp 0)).add (h1.1.comp v (hp 1))).add ((hp 2).smul contDiffAt_const)
  have hF : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F 0 := by
    have hp : ∀ i : Fin 3, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) 0 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hd : ∀ (i : Fin 3) (f : ℝ → EuclideanSpace ℝ (Fin 3)), DifferentiableAt ℝ f 0 →
        HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => f (v i))
          ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (deriv f 0)) 0 := fun i f hf => by
      have h : HasFDerivAt f _ ((0 : EuclideanSpace ℝ (Fin 3)) i) := hf.hasDerivAt.hasFDerivAt
      exact h.comp (0 : EuclideanSpace ℝ (Fin 3)) (hp i)
    have hFd := ((hd 0 γ (hγ.self_of_nhds.1.differentiableAt (by simp))).add
      (hd 1 δ (hδ.self_of_nhds.1.differentiableAt (by simp)))).add
        ((hp 2).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    -- the velocities of the curves, in the manifold and in the ball
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) ψ 0
    have hA : HasFDerivAt (fun v => chartAt (EuclideanSpace ℝ (Fin 3)) (ψ 0) (ψ v)) A 0 := by
      have h := ((hψ.contMDiff 0).mdifferentiableAt (by simp)).hasMFDerivAt.2
      simp only [writtenInExtChartAt, chartAt_self_eq, mfld_simps] at h
      exact hasFDerivWithinAt_univ.1 h
    have hvel : ∀ {a : Circle → M} {s : Circle} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}, γ 0 = 0 →
        (∀ᶠ θ in 𝓝 0, ContDiffAt ℝ ∞ γ θ ∧ γ θ 2 = 0 ∧ ψ (γ θ) = a (s * Circle.exp θ)) →
        deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (ψ 0) (a (s * Circle.exp θ))) 0 =
          A (deriv γ 0) ∧ deriv γ 0 2 = 0 := by
      intro a s γ h0 h
      have hγd := (h.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
      refine ⟨((hA.comp_hasDerivAt_of_eq (0 : ℝ) hγd h0.symm).congr_of_eventuallyEq
        (h.mono fun θ hθ => by simp [hθ.2.2])).deriv, ?_⟩
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hγd).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (h.mono fun θ hθ => hθ.2.1))
    obtain ⟨h1, h2⟩ := hvel hγ0 hγ
    obtain ⟨h1', h2'⟩ := hvel hδ0 hδ
    rw [h1, h1', LinearIndependent.pair_iff] at hv
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective hFs hFd ?_
    refine (fun hi => ⟨hi, (LinearMap.injective_iff_surjective
      (f := ContinuousLinearMap.toLinearMap _)).1 hi⟩)
        ((injective_iff_map_eq_zero _).2 fun v hv0 => ?_)
    have e : v 0 • deriv γ 0 + v 1 • deriv δ 0 + v 2 • EuclideanSpace.single 2 1 = 0 := by
      simpa using hv0
    have e2 : v 2 = 0 := by
      simpa [h2, h2'] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) e
    have e01 := hv (v 0) (v 1) (by
      rw [← map_smul, ← map_smul, ← map_add, ← map_zero A, ← e, e2, zero_smul, add_zero])
    ext i
    fin_cases i
    exacts [e01.1, e01.2, e2]
  have hG : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ F) 0 := hF.comp _ _ (hψ (F 0))
  obtain ⟨P, hP0, hP⟩ := hG
  -- the ball about the origin in which they are used
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((P.open_source.eventually_mem hP0).and ((hproj 0 hγ).and ((hproj 1 hδ).and
      (continuous_norm.continuousAt.eventually_lt continuousAt_const
        (show ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < π by simpa using Real.pi_pos)))))
  let q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    OpenPartialHomeomorph.univBall 0 r
  have hq : ∀ v, q v ∈ Metric.ball 0 r := fun v => by
    have h := (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r).map_source
      (x := v) (by simp)
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at h
  have hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ψ ∘ F ∘ q) := fun v =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M
      ((Manifold.partialDiffeomorphUnivBall _ hr).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (by simp [Manifold.partialDiffeomorphUnivBall])) ⟨P, (hball _ (hq v)).1, hP⟩
  have hΦi : Function.Injective (ψ ∘ F ∘ q) := fun v w h =>
    (OpenPartialHomeomorph.univBall _ r).injOn (by simp) (by simp)
      (P.injOn (hball _ (hq v)).1 (hball _ (hq w)).1
        ((hP (hball _ (hq v)).1).symm.trans (h.trans (hP (hball _ (hq w)).1))))
  have hF2 : ∀ v, F (q v) 2 = q v 2 := fun v => by
    simp [F, (hball _ (hq v)).2.1.2.1, (hball _ (hq v)).2.2.1.2.1]
  have hq2 : ∀ v : EuclideanSpace ℝ (Fin 3), q v = (r * (√(1 + ‖v‖ ^ 2))⁻¹) • v := univBall_apply hr
  have hpos : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < r * (√(1 + ‖v‖ ^ 2))⁻¹ := fun v => by positivity
  have hcross : ∀ o' : Manifold.Orientation (𝓡 3) M,
      (Manifold.Orientation.euclidean 3).PreservesAt o' (ψ ∘ F ∘ q) 0 →
        IsHeegaardCrossing o' H₁ H₂ a b s t 1 := by
    intro o' ho'
    refine ⟨⟨inferInstance, g, hsp⟩, (ha.continuous.isClosedEmbedding hai).isEmbedding,
      (hb.continuous.isClosedEmbedding hbi).isEmbedding, har, hbr, ψ ∘ F ∘ q, hΦ.contMDiff, hΦi,
      fun v => ho'.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) isPreconnected_univ
        (fun y _ => hΦ y) (mem_univ 0) (mem_univ v), ?_, ?_, fun v => ?_, fun v => ?_, fun x => ?_,
      fun y => ?_⟩
    · simp [q, hF0, hs]
    · simp [q, hF0, ht]
    · rw [Function.comp_apply, Function.comp_apply, hψ1, hF2, hq2, PiLp.smul_apply, smul_eq_mul,
        ← neg_nonneg, ← mul_neg, mul_nonneg_iff_of_pos_left (hpos v), neg_nonneg]
    · rw [Function.comp_apply, Function.comp_apply, hψ2, hF2, hq2, PiLp.smul_apply, smul_eq_mul,
        mul_nonneg_iff_of_pos_left (hpos v)]
    · have h := hball _ (hq !₂[x, 0, 0])
      refine ⟨q !₂[x, 0, 0] 0, (PiLp.norm_apply_le _ 0).trans_lt h.2.2.2, ?_, ?_⟩
      · rw [hq2, PiLp.smul_apply, smul_eq_mul, mul_left_comm]
        exact mul_nonneg (hpos _).le (mul_self_nonneg x)
      · rw [← h.2.1.2.2]
        simp [F, hq2, hδ0]
    · have h := hball _ (hq !₂[0, y, 0])
      refine ⟨q !₂[0, y, 0] 1, (PiLp.norm_apply_le _ 1).trans_lt h.2.2.2, ?_, ?_⟩
      · rw [hq2, PiLp.smul_apply, smul_eq_mul, Units.val_one, Int.cast_one, one_mul, mul_left_comm]
        exact mul_nonneg (hpos _).le (mul_self_nonneg y)
      · rw [← h.2.2.1.2.2]
        simp [F, hq2, hγ0]
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o
    ((hΦ 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact ⟨1, hcross o h⟩
  · exact ⟨-1, by simpa [Manifold.Orientation.neg_neg] using (hcross (-o) h).neg_orientation⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {ι : S → M}

/-- **A crossing is a transversal intersection.** Two smoothly embedded circles on a Heegaard
surface cross at a common point, with some sign, exactly when their velocities there are linearly
independent. -/
theorem exists_isHeegaardCrossing_iff (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {a b : Circle → M}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ b) (har : range a ⊆ H₁ ∩ H₂)
    (hbr : range b ⊆ H₁ ∩ H₂) {s t : Circle} (hab : a s = b t) :
    (∃ ε : ℤˣ, IsHeegaardCrossing o H₁ H₂ a b s t ε) ↔
      LinearIndependent ℝ
        ![deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (a s) (a (s * Circle.exp θ))) 0,
          deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (a s) (b (t * Circle.exp θ))) 0] := by
  constructor
  · rintro ⟨ε, hx⟩
    obtain ⟨u, hu0, hu⟩ := exists_hasDerivAt_of_isSmoothEmbedding ha s
    obtain ⟨v, hv0, hv⟩ := exists_hasDerivAt_of_isSmoothEmbedding hb t
    rw [← hab] at hv
    obtain ⟨-, F, -, -, -, rfl, rfl, -⟩ := exists_frame hx hu hu0 hv hv0
    rw [hu.deriv, hv.deriv]
    have e : ![F 0, F 1] = F ∘ ![0, 1] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact F.linearIndependent.comp _ (by decide)
  · intro hv
    obtain ⟨x, hx⟩ : a s ∈ range ι := h.range_eq ▸ har (mem_range_self s)
    obtain ⟨ψ, hψ, -, -, hψx, -, hψ1, hψ2⟩ := FloerAnalysis.exists_ball_at_surface h x univ_mem
    rw [hx] at hψx
    exact exists_isHeegaardCrossing_of_ball h.isHeegaardSplitting hψ hψ1 hψ2 ha.contMDiff
      hb.contMDiff ha.isEmbedding.injective hb.isEmbedding.injective har hbr hψx (hψx.trans hab)
      (hψx ▸ hv)

/-- **General position is transversality.** A pointed Heegaard diagram in general position with a
complex structure is a pointed Heegaard diagram with smooth circles, in which every lower circle
meets every upper circle transversally, and a complex structure on the Heegaard surface. -/
theorem isComplexHeegaardDiagram_iff {k : ℕ} {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M} :
    IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι ↔
      IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧ IsSurfaceComplexStructure o g H₁ H₂ ι ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i)) ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)) ∧
      ∀ i j s t, α i s = β j t → LinearIndependent ℝ
        ![deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (α i s) (α i (s * Circle.exp θ))) 0,
          deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (α i s) (β j (t * Circle.exp θ))) 0] :=
  ⟨fun h => ⟨h.isPointed, h.complexStructure, h.lower_isSmoothEmbedding, h.upper_isSmoothEmbedding,
    fun i j s t e => (exists_isHeegaardCrossing_iff h.complexStructure (h.lower_isSmoothEmbedding i)
      (h.upper_isSmoothEmbedding j) (h.isPointed.lower_subset i) (h.isPointed.upper_subset j) e).1
        (h.exists_crossing i j s t e)⟩,
    fun ⟨hp, hc, hα, hβ, hx⟩ => ⟨hp, hc, hα, hβ, fun i j s t e => (exists_isHeegaardCrossing_iff hc
      (hα i) (hβ j) (hp.lower_subset i) (hp.upper_subset j) e).2 (hx i j s t e)⟩⟩

end Checks.Heegaard
