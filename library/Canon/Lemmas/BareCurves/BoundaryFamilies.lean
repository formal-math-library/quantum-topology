/-
The boundary of a moving curve as a family of closed curves.
-/
import Canon.Lemmas.BareCurves.BoundaryPoints
import Canon.Lemmas.BareCurves.CloseBoundary
import Canon.Lemmas.BareCurves.DoublePoints

/-!
# The boundary of a moving curve

Coordinates of the threefold near the boundary of a curve turn the boundaries of the curves near by
into closed curves in three-space, framed by a vector field.

## Main results

* `BareCurves.ChainSystem.isLinkFamily`: the boundaries of moving curves.
* `BareCurves.ChainSystem.isSkew_and_boundaryClass_eq`: the class of a boundary, seen through closed
  curves on another surface.
* `BareCurves.ChainSystem.exists_boundaryClass_eq`: the class depends on the framed points.
-/

open Filter Function Homfly Manifold Metric Set SkeinCount SkeinStructure.BandBridge Topology
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}
  {γ : Fin n → ℝ → S} {κ : X → R3} {U : Set X} {p : ℝ → S → X} {K : Set ℝ} {τ : ℝ → ℝ}

/-- The boundary of a moving curve stays in a neighbourhood. -/
theorem eventually_forall_boundary_mem {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    (hγ : IsBoundaryLoops γ) {O : Set Z} (hO : IsOpen O) {p : P → S → Z} {r₀ : P}
    (hp : ∀ x ∈ (𝓡∂ 2).boundary S, ContinuousAt (fun q : P × S => p q.1 q.2) (r₀, x))
    (hp0 : ∀ x ∈ (𝓡∂ 2).boundary S, p r₀ x ∈ O) :
    ∀ᶠ r in 𝓝 r₀, ∀ x ∈ (𝓡∂ 2).boundary S, p r x ∈ O := by
  have hγb (j : Fin n) (s : ℝ) : γ j s ∈ (𝓡∂ 2).boundary S := ((hγ.1 j).2 s).2.1
  have h1 : ∀ᶠ r in 𝓝 r₀, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, p r (γ j s) ∈ O :=
    eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
      (ContinuousAt.comp (g := fun q : P × S => p q.1 q.2) (f := fun q : P × ℝ => (q.1, γ j q.2))
        (hp _ (hγb j s)) (continuousAt_fst.prodMk ((hγ.1 j).1.continuous.continuousAt.comp
          continuousAt_snd))).eventually_mem (hO.mem_nhds (hp0 _ (hγb j s)))
  filter_upwards [h1] with r hr x hx
  obtain ⟨⟨j, s⟩, ⟨hs, rfl⟩, -⟩ := hγ.2 x hx
  exact hr j s ⟨hs.1, hs.2.le⟩

variable [ChartedSpace E X] {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X}
  {i : SkeinCount.thickening F → X} (C : ChainSystem part J i) (η : R3)

/-- The vector fields are smooth functions of the time and the point. -/
theorem ChainSystem.contDiffAt_direction {q : ℝ × R3} (hq : q.2 ∈ SkeinCount.thickening F) :
    ContDiffAt ℝ ∞ (fun q : ℝ × R3 => C.direction (q.1, η) q.2) q := by
  have hO : univ ×ˢ (SkeinCount.thickening F : Set R3) ∈ 𝓝 q :=
    (isOpen_univ.prod (SkeinCount.thickening F).isOpen).mem_nhds ⟨trivial, hq⟩
  exact ((C.contDiffOn_direction.contDiffAt hO).add
    ((C.contDiffOn_scale.contDiffAt hO).smul contDiffAt_const)).congr_of_eventuallyEq
      (.of_forall fun q => C.direction_eq q.1 η q.2)

/-- The vector fields at moving times. -/
theorem ChainSystem.eventually_contDiffAt_direction {ε : ℝ} (hε : 0 < ε)
    (hτ : ContDiffOn ℝ ∞ τ (ball 0 ε)) {m : R3} (hm : m ∈ SkeinCount.thickening F) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), m), ContDiffAt ℝ ∞ (fun q : ℝ × R3 => C.direction (τ q.1, η) q.2) q := by
  filter_upwards [prod_mem_nhds (ball_mem_nhds (0 : ℝ) hε)
    ((SkeinCount.thickening F).isOpen.mem_nhds hm)] with q hq
  exact ContDiffAt.comp q (C.contDiffAt_direction η (q := (τ q.1, q.2)) hq.2)
    ((ContDiffAt.comp q (hτ.contDiffAt (isOpen_ball.mem_nhds hq.1)) contDiffAt_fst).prodMk
      contDiffAt_snd)

/-- **The boundary of a moving curve** as a family of framed closed curves. -/
theorem ChainSystem.isLinkFamily (hγ : IsBoundaryLoops γ) (hU : IsOpen U)
    (hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, R3) ∞ κ U) (hκi : ∀ m, i m ∈ U → κ (i m) = m)
    (hτ : ∀ᶠ r in 𝓝 0, ContinuousAt τ r)
    (hp : ∀ x ∈ (𝓡∂ 2).boundary S, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × S => p q.1 q.2) (0, x))
    (hp0 : ∀ x ∈ (𝓡∂ 2).boundary S, p 0 x ∈ U ∩ range i)
    (hpK : ∀ᶠ r in 𝓝 0, r ∈ K → ∀ x ∈ (𝓡∂ 2).boundary S,
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (p r) x ∧ p r x ∈ range i) :
    IsLinkFamily K (fun r j s => κ (p r (γ j s)))
      fun r j s => C.direction (τ r, η) (κ (p r (γ j s))) := by
  have hγb (j : Fin n) (s : ℝ) : γ j s ∈ (𝓡∂ 2).boundary S := ((hγ.1 j).2 s).2.1
  have hper (r : ℝ) (j : Fin n) : Periodic (fun s => κ (p r (γ j s))) 1 := fun s =>
    congrArg (fun x => κ (p r x)) ((hγ.1 j).2 s).1
  have hF {x : X} (hx : x ∈ U ∩ range i) : κ x ∈ SkeinCount.thickening F := by
    obtain ⟨hx, m, rfl⟩ := hx
    rw [hκi m hx]
    exact m.2
  have h1 (j : Fin n) (s : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞
      (fun q : ℝ × ℝ => p q.1 (γ j q.2)) (0, s) :=
    ContMDiffAt.comp (g := fun q : ℝ × S => p q.1 q.2) (f := fun q : ℝ × ℝ => (q.1, γ j q.2)) (0, s)
      (hp _ (hγb j s)) ((contDiff_fst.contMDiff (0, s)).prodMk
        (((hγ.1 j).1 s).comp ((0 : ℝ), s) (contDiff_snd.contMDiff (0, s))))
  have h2 (j : Fin n) (s : ℝ) : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => κ (p q.1 (γ j q.2))) (0, s) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (f := fun q : ℝ × ℝ => p q.1 (γ j q.2)) (0, s)
      (hκ.contMDiffAt (hU.mem_nhds (hp0 _ (hγb j s)).1)) (h1 j s))
  have h3 (j : Fin n) (s : ℝ) : ∀ᶠ q in 𝓝 ((0 : ℝ), s),
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => κ (p q.1 (γ j q.2))) q ∧
        κ (p q.1 (γ j q.2)) ∈ SkeinCount.thickening F :=
    (((h2 j s).of_le (by simp)).eventually (by simp)).and ((h2 j s).continuousAt.eventually_mem
      ((SkeinCount.thickening F).isOpen.mem_nhds (hF (hp0 _ (hγb j s)))))
  refine ⟨fun j s => (h2 j s).of_le (by simp), fun j s => ?_, ?_, ?_⟩
  · filter_upwards [h3 j s, (continuous_fst.tendsto ((0 : ℝ), s)).eventually hτ] with q hq hq'
    have h4 : ContinuousAt (fun q : ℝ × ℝ => (τ q.1, κ (p q.1 (γ j q.2)))) q :=
      (ContinuousAt.comp hq' continuousAt_fst).prodMk hq.1.continuousAt
    exact ContinuousAt.comp (f := fun q : ℝ × ℝ => (τ q.1, κ (p q.1 (γ j q.2))))
      (C.contDiffAt_direction η hq.2).continuousAt h4
  · filter_upwards [eventually_forall_boundary_mem hγ hU (fun x hx => (hp x hx).continuousAt)
      fun x hx => (hp0 x hx).1, hpK] with r hr hr' hrK j
    have h4 : ContDiff ℝ ∞ fun s => κ (p r (γ j s)) := contDiff_iff_contDiffAt.2 fun s =>
      contMDiffAt_iff_contDiffAt.1 ((hκ.contMDiffAt (hU.mem_nhds (hr _ (hγb j s)))).comp s
        ((hr' hrK _ (hγb j s)).1.comp s ((hγ.1 j).1 s)))
    exact ⟨h4, (C.contDiffOn_direction_apply (τ r, η)).comp_contDiff h4 fun s =>
      hF ⟨hr _ (hγb j s), (hr' hrK _ (hγb j s)).2⟩⟩
  · exact .of_forall fun r _ j => ⟨hper r j, fun s => congrArg (C.direction (τ r, η)) (hper r j s)⟩

/-- Framed points are framed. -/
theorem linearIndependent_of_mem_framedPointsOn {c f : ℝ → R3} {A : Set ℝ}
    (h : ∀ s ∈ A, LinearIndependent ℝ ![deriv c s, f s]) {q : R3 × R3 × R3}
    (hq : q ∈ framedPointsOn c f A) : LinearIndependent ℝ ![q.2.1, q.2.2] := by
  obtain ⟨s, hs, a, e, b, ha, he, rfl⟩ := hq
  have h1 := h s hs
  rw [LinearIndependent.pair_iff] at h1 ⊢
  intro x y hxy
  have h2 := h1 (x * a + y * b) (y * e) (by
    rw [← hxy]
    module)
  have h3 : y = 0 := (mul_eq_zero.1 h2.2).resolve_right he.ne'
  have h4 := h2.1
  rw [h3, zero_mul, add_zero] at h4
  exact ⟨(mul_eq_zero.1 h4).resolve_right ha.ne', h3⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {q : ℝ × R3}
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {a : ι → Rˣ} {z : R}
  {Φ : ClosedLink F → V}

include hi in
/-- The class of the boundary of a curve is the value of a link with its framed points. -/
theorem ChainSystem.exists_boundaryClass_eq (hΦ : IsSkeinValue part a z Φ) {v : BareMap (range i)}
    (hv : IsClean E v) (h : C.IsSkew q v) :
    ∃ D : ClosedLink F, D.1.points = boundaryPoints (E := E) i (fun m => C.direction q m) v.toFun ∧
      C.boundaryClass Φ q v = Φ D := by
  obtain ⟨n, γ, c, hγ, hc, -, hcs, hcd⟩ := exists_boundaryCurves hi hv.1 v.mapsTo_boundary
  have h1 := C.isCurvesIn hi hv h hγ hc hcs hcd
  refine ⟨⟨closedCurves _ _, h1.isSurfaceTangle⟩, ?_, C.boundaryClass_eq hi hΦ hv.1 hγ hc h1⟩
  exact IsBoundaryLink.points_eq (D := ⟨closedCurves _ _, h1.isSurfaceTangle⟩)
    (hi.contMDiff.mdifferentiable (by simp)) hi.isEmbedding.injective
    (hi.isImmersion.injective_mfderiv (by simp)) (hv.1.mdifferentiable (by simp))
    ⟨γ, fun j => ⟨(hγ.1 j).1, fun s => ((hγ.1 j).2 s).1⟩, fun j s => ((hγ.1 j).2 s).2, hγ.2,
      fun j s => ⟨c j s, hc j s, rfl, rfl⟩⟩

variable [BorderedRiemannSurface S] [CompactSpace S]

include hi in
/-- **The boundary of a curve**, seen through closed curves on another surface. -/
theorem ChainSystem.isSkew_and_boundaryClass_eq (hΦ : IsSkeinValue part a z Φ)
    (hγ : IsBoundaryLoops γ) {v : BareMap (range i)} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun)
    {e : S → v.carrier} (he : IsOrientedDiffeo e) {c : Fin n → ℝ → R3}
    (hc : ∀ j s, ∃ h, i ⟨c j s, h⟩ = v.toFun (e (γ j s)))
    (h : IsCurvesIn F c fun j s => C.direction q (c j s)) :
    C.IsSkew q v ∧ C.boundaryClass Φ q v = Φ ⟨closedCurves _ _, h.isSurfaceTangle⟩ := by
  have hγ' := he.isBoundaryLoops hγ
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨⟨j, s⟩, ⟨-, rfl⟩, -⟩ := hγ'.2 p hp
    have hb (p : S) := he.mem_boundary_iff (p := p)
    obtain ⟨⟨Ψ, rfl⟩, ho⟩ := he
    have h1 := edgePoints_eq hi hγ isOpen_univ (mem_univ (γ j s)) Ψ.contMDiff.contMDiffOn
      (fun p _ => ho p) (fun p _ => (hb p).2) hv (C.direction q)
      ((h.1.contDiff j).differentiable (by simp) s) (.of_forall (hc j))
    refine exists_linearIndependent_of_edgePoints hi (V := C.direction q)
      (edgePoints_nonempty hi hv hp _) fun q' hq' => ?_
    exact linearIndependent_of_mem_framedPointsOn (fun s' _ => h.1.indep j s') (h1 ▸ hq')
  · exact C.boundaryClass_eq hi hΦ hv hγ' (c := fun j s => ⟨c j s, (hc j s).choose⟩)
      (fun j s => (hc j s).choose_spec) h

end BareCurves
