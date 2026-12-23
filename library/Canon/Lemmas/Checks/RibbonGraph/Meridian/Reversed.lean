import Canon.Lemmas.Checks.RibbonGraph.Meridian.FreelyHomotopic
import Canon.Lemmas.RibbonGraph.VoidComplement

/-!
# Meridians and the direction of an edge

If an edge has opposite directions in two ribbon graphs with the same points, its meridians for the
one graph are those for the other one run backwards.  So a cohomology class of degree one of the
complement takes opposite values on them.

* `Checks.RibbonGraph.isMeridian_of_reversed`
* `Checks.RibbonGraph.evalLoop_of_reversed`
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.InManifold Module
open AlgebraicTopology
open scoped ContDiff Manifold

universe v u w

noncomputable section

namespace Checks.RibbonGraph

/-- The half turn of space around the first axis. -/
def halfTurn : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (-ContinuousLinearMap.id ℝ (ℝ × ℝ))

/-- The half turn in coordinates. -/
theorem halfTurn_apply (x y t : ℝ) : halfTurn (x, y, t) = (x, -y, -t) := rfl

/-- The half turn is an involution. -/
theorem halfTurn_halfTurn (p : ℝ × ℝ × ℝ) : halfTurn (halfTurn p) = p := by
  obtain ⟨x, y, t⟩ := p
  simp [halfTurn_apply]

/-- The half turn preserves the orientation of space. -/
theorem preservesAt_halfTurn (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) halfTurn p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [halfTurn.fderiv]
  have h : ((halfTurn : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) =
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (-LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := rfl
  rw [ContinuousLinearMap.det, h, LinearMap.det_prodMap]
  rw [LinearMap.det_id, one_mul, ← neg_one_smul ℝ (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ),
    LinearMap.det_smul, LinearMap.det_id, finrank_prod, finrank_self]
  norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M] in
/-- Vectors at equal points are equal when they are so in the model space. -/
theorem sigma_eq {x y : M} (h : x = y) (v ν : E) (X : C) :
    (⟨x, v, ν, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) = ⟨y, v, ν, X⟩ := by
  subst h
  rfl

/-- **A meridian run backwards is a meridian of the edge with the opposite direction**: here `T` and
`T'` are ribbon graphs with the same points, and at every point of the edge `e` the opposite of the
direction of `T` is a direction of `T'`. -/
theorem isMeridian_of_reversed {C' : Type*} [Category C'] [MonoidalCategory C']
    [RightRigidCategory C'] {T : InManifold C o} {T' : InManifold C' o} {e : Set M}
    (hs : T'.support = T.support)
    (hd : ∀ x ∈ e, ∀ (τ ν : TangentSpace I x) (X : C), T.IsEdge e X →
      (⟨x, τ, ν, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands →
        ∃ (ν' : TangentSpace I x) (X' : C'), T'.IsEdge e X' ∧
          (⟨x, -τ, ν', X'⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C') ∈ T'.strands)
    {μ : C(Circle, ↥(T.support)ᶜ)} {μ' : C(Circle, ↥(T'.support)ᶜ)} (h : T.IsMeridian e μ)
    (hμ : ∀ z, (μ' z : M) = μ z⁻¹) : T'.IsMeridian e μ' := by
  obtain ⟨N, β, hN, hdisc, hβ, hinj, ho, hmeet, ⟨X, a, ν, hX, he, ha, hstr⟩, hval⟩ := h
  have hmaps : MapsTo halfTurn (halfTurn ⁻¹' N) N := fun _ hp => hp
  have hconj : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, (starRingEnd ℂ) w ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun w hw => by simpa using hw
  have hturn : ∀ w : ℂ, halfTurn (w.re, w.im, 0) =
      (((starRingEnd ℂ) w).re, ((starRingEnd ℂ) w).im, 0) := fun w => by
    simp [halfTurn_apply]
  have h0 : halfTurn 0 = 0 := map_zero _
  have hβ0 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 := by
    have h1 : (0 : ℝ × ℝ × ℝ) ∈ N := hdisc 0 (by simp)
    exact ((hβ 0 h1).contMDiffAt (hN.mem_nhds h1)).mdifferentiableAt (by simp)
  refine ⟨halfTurn ⁻¹' N, β ∘ halfTurn, hN.preimage halfTurn.continuous, fun w hw => ?_,
    hβ.comp halfTurn.contDiff.contMDiff.contMDiffOn hmaps,
    hinj.comp (fun p _ q _ hpq => by
      rw [← halfTurn_halfTurn p, hpq, halfTurn_halfTurn]) hmaps,
    fun p hp => ?_, fun w hw hw' => ?_, ?_, fun z => ?_⟩
  · rw [mem_preimage, hturn]
    exact hdisc _ (hconj w hw)
  · exact (ho _ hp).comp (preservesAt_halfTurn p)
      (((hβ _ hp).contMDiffAt (hN.mem_nhds hp)).mdifferentiableAt (by simp))
      halfTurn.differentiableAt.mdifferentiableAt
  · rw [Function.comp_apply, hturn, hs] at hw'
    exact (map_eq_zero (starRingEnd ℂ)).1 (hmeet _ (hconj w hw) hw')
  · obtain ⟨ν', X', hX', hstr'⟩ := hd _ he _ ν X hX hstr
    let D : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] E) := fun p => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β p
    have hD : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (β ∘ halfTurn) 0 : ℝ × ℝ × ℝ →L[ℝ] E) =
        (D 0).comp halfTurn := by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I β (halfTurn 0) := h0.symm ▸ hβ0
      have h2 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (β ∘ halfTurn) 0 : ℝ × ℝ × ℝ →L[ℝ] E) =
          (D (halfTurn 0)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) halfTurn 0) :=
        mfderiv_comp 0 h1 halfTurn.differentiableAt.mdifferentiableAt
      rw [h2, h0, mfderiv_eq_fderiv, halfTurn.fderiv]
      rfl
    refine ⟨X', halfTurn (-a), ν', hX', (congrArg (· ∈ e) (congrArg β h0)).mpr he, ?_, ?_⟩
    · obtain ⟨x, y, t⟩ := a
      simpa [halfTurn_apply] using ha
    · refine (congrArg (· ∈ T'.strands) (sigma_eq (congrArg β h0) _ _ X')).mpr ?_
      have h3 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (β ∘ halfTurn) 0 (halfTurn (-a)) : E) = -(D 0 a) := by
        have h4 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (β ∘ halfTurn) 0 (halfTurn (-a)) : E) =
            D 0 (halfTurn (halfTurn (-a))) := DFunLike.congr_fun hD (halfTurn (-a))
        rw [h4, halfTurn_halfTurn, map_neg]
      exact (congrArg (fun w : E => (⟨β 0, w, ν', X'⟩ :
        Σ x : M, TangentSpace I x × TangentSpace I x × C') ∈ T'.strands) h3).mpr hstr'
  · rw [hμ, hval, Function.comp_apply, hturn]
    simp

/-- The value of a class of degree one on a closed curve run backwards is the opposite value. -/
theorem evalLoop_inv {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] {A : Type*}
    [AddCommGroup A] [Module R A] (c : singularCohomologyB R X A 1) {μ μ' : C(Circle, X)}
    (h : ∀ z, μ' z = μ z⁻¹) :
    singularCohomologyB.evalLoop R A (FundamentalGroup.circleLoop μ') c =
      -singularCohomologyB.evalLoop R A (FundamentalGroup.circleLoop μ) c := by
  have hsymm : singularCohomologyB.evalLoop R A (FundamentalGroup.circleLoop μ).symm c =
      -singularCohomologyB.evalLoop R A (FundamentalGroup.circleLoop μ) c := by
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    have hφ : (φ : singularCochain X A 1) ∈ SingularCochain.oneCocyclesSubmodule R X A :=
      singularCocycles_one_eq R X A ▸ φ.2
    exact SingularCochain.map_ofPath_symm hφ _
  rw [← hsymm]
  refine singularCohomologyB.evalLoop_congr _ _ (fun t => ?_) c
  change μ' (Circle.exp (2 * Real.pi * t)) = μ (Circle.exp (2 * Real.pi * (1 - t)))
  rw [h, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]

/-- **On the meridians of an edge with the opposite direction a class takes the opposite value.**
Here `T` and `T'` have the same points, so `c` is a class of both complements, read through `ι`. -/
theorem evalLoop_of_reversed {T T' : InManifold C o} {e : Set M} {A : Type*} [AddCommGroup A]
    (hs : T'.support = T.support)
    (hd : ∀ x ∈ e, ∀ (τ ν : TangentSpace I x) (X : C), T'.IsEdge e X →
      (⟨x, τ, ν, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T'.strands →
        ∃ (ν' : TangentSpace I x) (X' : C), T.IsEdge e X' ∧
          (⟨x, -τ, ν', X'⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands)
    (c : singularCohomologyB ℤ ↥(T.support)ᶜ A 1) (ι : C(↥(T'.support)ᶜ, ↥(T.support)ᶜ))
    (hι : ∀ x, (ι x : M) = x) {μ : C(Circle, ↥(T.support)ᶜ)} {μ' : C(Circle, ↥(T'.support)ᶜ)}
    (h : T.IsMeridian e μ) (h' : T'.IsMeridian e μ') :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ')
        (singularCohomologyB.map ℤ A 1 ι c) =
      -singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) c := by
  let ν : C(Circle, ↥(T.support)ᶜ) := (ι.comp μ').comp ⟨fun z => z⁻¹, continuous_inv⟩
  have hν : T.IsMeridian e ν := isMeridian_of_reversed hs.symm hd h' fun z => hι _
  rw [singularCohomologyB.evalLoop_map, evalLoop_eq_of_isMeridian c h hν,
    evalLoop_inv (μ := ι.comp μ') (μ' := ν) c fun z => rfl, neg_neg]
  rfl

end Checks.RibbonGraph
