/-
Homotopic essential circles on a Riemann surface are smoothly isotopic.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.CurveSystem
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy
import Canon.Lemmas.Topology.DisjointConnectedFamilies

/-!
# Homotopic circles are isotopic

Two families of disjoint smooth circles on a Riemann surface, compact or not, are related by a
smooth isotopy through disjoint circles as soon as they are homotopic circle by circle and no
circle is null-homotopic; in particular when a continuous isotopy relates them.  The surface is
read over the half-plane, where this is the classification of smooth multicurves.  A
null-homotopic circle bounds an embedded disc.

## Main results

* `FloerAnalysis.MOV.isSmoothCircleIsotopy_of_homotopy`: the isotopy.
* `FloerAnalysis.MOV.exists_disc_of_loopHomotopic_const`: the disc.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real unitInterval

open FurtherProofs.CurveIsotopy

namespace FloerAnalysis.MOV

/-- A map of the circle read on the line with period `1`. -/
def unitLoop {X : Type*} (c : Circle → X) (s : ℝ) : X :=
  c (Circle.exp (2 * π * s))

/-- The reading has period `1`. -/
theorem periodic_unitLoop {X : Type*} (c : Circle → X) : Periodic (unitLoop c) 1 := fun s =>
  congrArg c ((congrArg Circle.exp (mul_add (2 * π) s 1)).trans (by simp [Circle.exp_two_pi]))

/-- The reading has the same points. -/
theorem range_unitLoop {X : Type*} (c : Circle → X) : range (unitLoop c) = range c := by
  refine (range_comp_subset_range (fun s => Circle.exp (2 * π * s)) c).antisymm ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨a, rfl⟩ := Circle.exp_surjective u
  exact ⟨a / (2 * π), congrArg (fun u => c (Circle.exp u)) (mul_div_cancel₀ a (by positivity))⟩

/-- An injective map of the circle is read injectively up to the period. -/
theorem exists_eq_add_of_unitLoop_eq {X : Type*} {c : Circle → X} (hc : Injective c) {s t : ℝ}
    (h : unitLoop c s = unitLoop c t) : ∃ n : ℤ, t = s + n := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc h)
  refine ⟨-m, mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) ?_⟩
  push_cast
  linarith

/-- A continuous map of the circle is read continuously. -/
theorem continuous_unitLoop {X : Type*} [TopologicalSpace X] {c : Circle → X} (hc : Continuous c) :
    Continuous (unitLoop c) :=
  hc.comp (by fun_prop)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] {n : ℕ}
  {γ γ' : Fin n → Circle → S}

/-- Disjoint smooth circles, run in either direction and read over the half-plane, form a curve
system. -/
theorem isCurveSystem_unitLoop [IsManifold (𝓡∂ 2) ∞ M]
    (Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡∂ 2⟯ M) (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) {δ : Fin n → ℝ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1) :
    Surface.IsCurveSystem fun i s => Φ (unitLoop (γ i) (δ i * s)) := by
  refine ⟨fun i => ?_, fun i s => congrArg Φ ?_, fun i t h0 => ?_, fun i j t t' he => ?_,
    fun i t => ((Φ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint⟩
  · exact Φ.contMDiff.comp ((((hγ i).comp_circleExp (by simp)).1.comp
      (contDiff_const.mul contDiff_id).contMDiff).comp
        (contDiff_const.mul contDiff_id).contMDiff)
  · rcases hδ i with h1 | h1 <;> rw [h1]
    · simpa using periodic_unitLoop (γ i) s
    · rw [show (-1 : ℝ) * (s + 1) = -1 * s - 1 by ring]
      exact (periodic_unitLoop (γ i)).sub_eq _
  · obtain ⟨hs, -, hne, -⟩ := (hγ i).comp_circleExp (by simp)
    have hk : 2 * π * δ i ≠ 0 :=
      mul_ne_zero (by positivity) (by rcases hδ i with h1 | h1 <;> simp [h1])
    set k := 2 * π * δ i
    have he : (fun s => Φ (unitLoop (γ i) (δ i * s))) =
        (Φ ∘ (γ i ∘ Circle.exp)) ∘ fun s : ℝ => k * s := by
      funext s
      simp only [Function.comp_apply, unitLoop, k, mul_assoc]
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => k * s) t
        (k • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (𝕜 := ℝ) t).const_mul k).hasMFDerivAt
    rw [he, mfderiv_comp t ((Φ.contMDiff.comp hs).mdifferentiableAt (by simp))
      hlin.mdifferentiableAt, hlin.mfderiv,
      mfderiv_comp (k * t) (Φ.mdifferentiable (by simp) _) (hs.mdifferentiableAt (by simp))] at h0
    refine hne (k * t) (ContinuousLinearMap.ext fun v => ?_)
    have h1 := DFunLike.congr_fun h0 (k⁻¹ • v)
    refine ((Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    rw [← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
    exact ((congrArg (fun w => mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Φ _ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (γ i ∘ Circle.exp) (k * t) w)) (smul_inv_smul₀ hk v).symm).trans h1).trans
        (map_zero _).symm
  · have hij : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (mem_range_self _) ⟨_, (Φ.injective he).symm⟩
    subst hij
    obtain ⟨k, hk⟩ := exists_eq_add_of_unitLoop_eq (hγ i).isEmbedding.injective (Φ.injective he)
    rcases hδ i with h1 | h1 <;> rw [h1] at hk
    · exact ⟨rfl, k, by linarith⟩
    · exact ⟨rfl, -k, by push_cast; linarith⟩

/-- **A null-homotopic circle bounds a disc.**  The open disc has the circle in its closure and,
with it, is compact. -/
theorem exists_disc_of_loopHomotopic_const {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {x : S}
    (h : Surface.LoopHomotopic (unitLoop c) fun _ => x) :
    ∃ Δ : Set S, IsOpen Δ ∧ IsCompact (Δ ∪ range c) ∧ Disjoint Δ (range c) ∧
      range c ⊆ closure Δ := by
  obtain ⟨o, -⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  obtain ⟨M, _, _, _, o', Φ, -⟩ :=
    Manifold.exists_overHalfSpace (m := 2) Complex.finrank_real_complex o
  have : T2Space M := Φ.toHomeomorph.t2Space
  have hsys := isCurveSystem_unitLoop Φ (γ := fun _ : Fin 1 => c) (fun _ => hc)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (δ := fun _ => 1) fun _ => .inl rfl
  -- otherwise the curve would be a multicurve, and no component of one is null-homotopic
  obtain ⟨e, -, -, hball, hC⟩ := by_contra fun hb => not_nullHomotopic o' hsys
    ⟨1, _, fun i => ⟨isSmoothSimpleClosedCurve hsys i, hb⟩, pairwise_disjoint_range hsys, rfl⟩ 0
    (Φ x) (by simpa [Function.comp_def] using h.comp Φ.continuous)
  have hr : range c = Φ.symm '' (e.symm '' Metric.sphere 0 1) := by
    rw [← hC, ← range_comp, ← range_unitLoop c]
    simp [Function.comp_def]
  set f : EuclideanSpace ℝ (Fin 2) → S := Φ.symm ∘ e.symm
  rw [image_image] at hr
  change range c = f '' Metric.sphere 0 1 at hr
  have hf : ContinuousOn f e.target := Φ.symm.continuous.comp_continuousOn e.symm.continuousOn
  refine ⟨f '' Metric.ball 0 1, ?_, ?_, ?_, ?_⟩
  · rw [show f '' _ = Φ.symm.toHomeomorph '' (e.symm '' Metric.ball 0 1) from image_comp _ _ _]
    exact Φ.symm.toHomeomorph.isOpenMap _
      (e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
        (Metric.ball_subset_closedBall.trans hball))
  · rw [hr, ← image_union, Metric.ball_union_sphere]
    exact (isCompact_closedBall _ _).image_of_continuousOn (hf.mono hball)
  · rw [hr, disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := e.symm.injOn (hball (Metric.sphere_subset_closedBall hb))
      (hball (Metric.ball_subset_closedBall ha)) (Φ.symm.injective hab)
    rw [this, mem_sphere_zero_iff_norm] at hb
    exact absurd hb (mem_ball_zero_iff.1 ha).ne
  · rw [hr]
    rintro _ ⟨b, hb, rfl⟩
    refine ((hf b (hball (Metric.sphere_subset_closedBall hb))).mono
        (Metric.ball_subset_closedBall.trans hball)).mem_closure_image ?_
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact Metric.sphere_subset_closedBall hb

/-- **Homotopic circles are isotopic.**  Let `γ`, `γ'` be families of disjoint smooth circles on
a Riemann surface, no circle of `γ` null-homotopic, and let each circle of `γ` be joined to the
one of `γ'` with the same number by a continuous family of closed curves which starts and ends
as injective parametrisations of them.  Then a smooth isotopy through disjoint circles relates
the two families. -/
theorem isSmoothCircleIsotopy_of_homotopy
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hγ' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ' i))
    (hd' : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j)))
    (hnull : ∀ i x, ¬ Surface.LoopHomotopic (unitLoop (γ i)) fun _ => x)
    (hhom : ∀ i, ∃ F : I × Circle → S, Continuous F ∧
      (Injective fun u => F (0, u)) ∧ (Injective fun u => F (1, u)) ∧
      (range fun u => F (0, u)) = range (γ i) ∧ (range fun u => F (1, u)) = range (γ' i)) :
    IsSmoothCircleIsotopy (∅ : Set S) γ γ' := by
  -- each circle is freely homotopic to its partner, run in one of the two directions
  have hloop : ∀ i, ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      Surface.LoopHomotopic (unitLoop (γ i)) fun s => unitLoop (γ' i) (δ * s) := fun i => by
    obtain ⟨F, hF, hi0, hi1, hr0, hr1⟩ := hhom i
    have hc : ∀ u : I, Continuous fun z => F (u, z) := fun u => hF.comp (Continuous.prodMk_right u)
    have hH : Surface.LoopHomotopic (unitLoop fun z => F (0, z)) (unitLoop fun z => F (1, z)) :=
      ⟨fun p => F (projIcc 0 1 zero_le_one p.1, Circle.exp (2 * π * p.2)),
        hF.comp ((continuous_projIcc.comp continuous_fst).prodMk (by fun_prop)),
        fun t => by simp [unitLoop], fun t => by simp [unitLoop],
        fun u t => periodic_unitLoop (fun z => F (projIcc 0 1 zero_le_one u, z)) t⟩
    obtain ⟨ε₀, hε₀, h0⟩ := Surface.LoopHomotopic.of_range_subset_range
      (continuous_unitLoop (hc 0)) (periodic_unitLoop _)
      (fun _ _ => exists_eq_add_of_unitLoop_eq hi0)
      (continuous_unitLoop (hγ i).contMDiff.continuous) (periodic_unitLoop _)
      (fun _ _ => exists_eq_add_of_unitLoop_eq (hγ i).isEmbedding.injective)
      (by rw [range_unitLoop, range_unitLoop, hr0])
    obtain ⟨ε₁, hε₁, h1⟩ := Surface.LoopHomotopic.of_range_subset_range
      (continuous_unitLoop (hc 1)) (periodic_unitLoop _)
      (fun _ _ => exists_eq_add_of_unitLoop_eq hi1)
      (continuous_unitLoop (hγ' i).contMDiff.continuous) (periodic_unitLoop _)
      (fun _ _ => exists_eq_add_of_unitLoop_eq (hγ' i).isEmbedding.injective)
      (by rw [range_unitLoop, range_unitLoop, hr1])
    refine ⟨ε₁ * ε₀, by rcases hε₀ with rfl | rfl <;> rcases hε₁ with rfl | rfl <;> simp, ?_⟩
    have h := ((h0.symm.trans hH).trans h1).comp_mul hε₀
    have hεε : ε₀ * ε₀ = 1 := by rcases hε₀ with rfl | rfl <;> norm_num
    simpa [← mul_assoc, hεε] using h
  choose δ hδ hloop using hloop
  obtain ⟨o, -⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  obtain ⟨M, _, _, _, o', Φ, -⟩ :=
    Manifold.exists_overHalfSpace (m := 2) Complex.finrank_real_complex o
  have : T2Space M := Φ.toHomeomorph.t2Space
  obtain ⟨-, Ψ, hΨ1, hΨ0, hΨ⟩ := smoothIsotopic_of_forall_not_loopHomotopic o'
    (isCurveSystem_unitLoop Φ hγ hd (δ := fun _ => 1) fun _ => .inl rfl)
    (isCurveSystem_unitLoop Φ hγ' hd' hδ)
    (fun i y hy => hnull i (Φ.symm y) (by
      simpa [Function.comp_def] using hy.comp Φ.symm.continuous))
    fun i => by simpa [Function.comp_def] using (hloop i).comp Φ.continuous
  have hrange : ∀ (c : Circle → S) (a : ℝ), (a = 1 ∨ a = -1) →
      (range fun s => Φ (unitLoop c (a * s))) = Φ '' range c := fun c a ha => by
    rw [← range_unitLoop c, ← range_comp]
    refine Function.Surjective.range_comp (g := Φ ∘ unitLoop c) (fun s => ⟨a * s, ?_⟩)
    rcases ha with rfl | rfl <;> simp
  simp only [hrange _ _ (Or.inl rfl), fun i => hrange (γ' i) _ (hδ i)] at hΨ
  -- the isotopy of the surface at each time
  let ψ : ℝ → M ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ M := fun t =>
    { toFun := fun x => (Ψ (t, x)).2
      invFun := fun x => (Ψ.symm (t, x)).2
      left_inv := fun x => by
        have : (t, (Ψ (t, x)).2) = Ψ (t, x) := Prod.ext (hΨ1 (t, x)).symm rfl
        simp [this]
      right_inv := fun x => by
        have h1 : (Ψ.symm (t, x)).1 = t := by simpa using (hΨ1 (Ψ.symm (t, x))).symm
        have : (t, (Ψ.symm (t, x)).2) = Ψ.symm (t, x) := Prod.ext h1.symm rfl
        simp [this]
      contMDiff_toFun := contMDiff_snd.comp (Ψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      contMDiff_invFun :=
        contMDiff_snd.comp (Ψ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) }
  let θ : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := fun t => (Φ.trans (ψ t)).trans Φ.symm
  refine ⟨fun i p => θ p.1 (γ i p.2), fun i => Φ.symm.contMDiff.comp (contMDiff_snd.comp
    (Ψ.contMDiff.comp (contMDiff_fst.prodMk (Φ.contMDiff.comp
      ((hγ i).contMDiff.comp contMDiff_snd))))), ?_, ?_, fun t _ => ⟨fun i => ?_, ?_⟩⟩
  · refine congrArg range (funext fun i => congrArg range (funext fun u => ?_))
    change Φ.symm (Ψ (0, Φ (γ i u))).2 = _
    simp [hΨ0]
  · -- two families of disjoint circles with one union have the same members
    have hu : (⋃ i, θ 1 '' range (γ i)) = ⋃ i, range (γ' i) := by
      have h := congrArg (image Φ.symm) hΨ
      simp only [image_iUnion, image_image] at h
      change (⋃ i, (fun x => Φ.symm (Ψ (1, Φ x)).2) '' range (γ i)) = _
      simpa using h
    have hA : ∀ i, IsConnected (θ 1 '' range (γ i)) := fun i =>
      (isConnected_range (hγ i).contMDiff.continuous).image _ (θ 1).continuous.continuousOn
    have hB : ∀ i, IsConnected (range (γ' i)) := fun i =>
      isConnected_range (hγ' i).contMDiff.continuous
    have hAc : ∀ i, IsClosed (θ 1 '' range (γ i)) := fun i =>
      ((isCompact_range (hγ i).contMDiff.continuous).image (θ 1).continuous).isClosed
    have hBc : ∀ i, IsClosed (range (γ' i)) := fun i =>
      (isCompact_range (hγ' i).contMDiff.continuous).isClosed
    have hAd : Pairwise (onFun Disjoint fun i => θ 1 '' range (γ i)) := fun i j hij =>
      disjoint_image_of_injective (θ 1).injective (hd hij)
    rw [show (fun i => range fun u => θ (1, u).1 (γ i (1, u).2)) = fun i => θ 1 '' range (γ i) from
      funext fun i => range_comp (θ 1) (γ i)]
    refine Subset.antisymm (range_subset_iff.2 fun i => ?_) (range_subset_iff.2 fun j => ?_)
    · obtain ⟨j, hj⟩ := (hA i).exists_subset_of_subset_iUnion hBc hd'
        ((subset_iUnion (fun i => θ 1 '' range (γ i)) i).trans hu.subset)
      obtain ⟨i', hi'⟩ := (hB j).exists_subset_of_subset_iUnion hAc hAd
        ((subset_iUnion (fun i => range (γ' i)) j).trans hu.superset)
      obtain rfl : i = i' := by
        by_contra hne
        obtain ⟨y, hy⟩ := (hA i).nonempty
        exact disjoint_left.1 (hAd hne) hy (hi' (hj hy))
      exact ⟨j, hi'.antisymm hj⟩
    · obtain ⟨i, hi⟩ := (hB j).exists_subset_of_subset_iUnion hAc hAd
        ((subset_iUnion (fun i => range (γ' i)) j).trans hu.superset)
      obtain ⟨j', hj'⟩ := (hA i).exists_subset_of_subset_iUnion hBc hd'
        ((subset_iUnion (fun i => θ 1 '' range (γ i)) i).trans hu.subset)
      obtain rfl : j = j' := by
        by_contra hne
        obtain ⟨y, hy⟩ := (hB j).nonempty
        exact disjoint_left.1 (hd' hne) hy (hj' (hi hy))
      exact ⟨i, hj'.antisymm hi⟩
  · exact ⟨(hγ i).diffeomorph_comp (θ t), disjoint_empty _⟩
  · intro i j hij
    change Disjoint (range (θ t ∘ γ i)) (range (θ t ∘ γ j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective (θ t).injective (hd hij)

end FloerAnalysis.MOV

end
