import Canon.Bridge.Proofs.Knot.Movie.TimeShift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Critical points in a flat part of a cobordism

Where a cobordism lies at a constant height over the plane, near a critical point of the time it is
the graph of a smooth function of the place in the plane: the tangent plane there is horizontal.

## Main definitions

* `Canon.flatPoint h z`: the point over `z` at the height `h`;
* `Canon.LinkCobordism.IsFlatGraph h p U f`: the surface near `p` is the graph of `f` at height `h`.

## Main results

* `Canon.LinkCobordism.IsCriticalPoint.exists_flatGraph`;
* `Canon.LinkCobordism.IsFlatGraph.fderiv_add_eq_zero`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

/-- The point over `z` at the height `h`. -/
def flatPoint (h : ℝ) (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[z.1, z.2, h]

@[simp] theorem flatPoint_apply_zero (h : ℝ) (z : ℝ × ℝ) : flatPoint h z 0 = z.1 := rfl
@[simp] theorem flatPoint_apply_one (h : ℝ) (z : ℝ × ℝ) : flatPoint h z 1 = z.2 := rfl
@[simp] theorem flatPoint_apply_two (h : ℝ) (z : ℝ × ℝ) : flatPoint h z 2 = h := rfl

/-- A point of height `h` is the one over its place in the plane. -/
theorem eq_flatPoint {h : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = h) :
    x = flatPoint h (x 0, x 1) := by
  ext i
  fin_cases i <;> simp [hx]

/-- The derivative of the lift of the plane to a height. -/
theorem hasFDerivAt_flatPoint (h : ℝ) (z : ℝ × ℝ) :
    ∃ D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, D v = flatPoint 0 v) ∧ HasFDerivAt (flatPoint h) D z := by
  let D : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := flatPoint 0
      map_add' := fun u v => by ext i; fin_cases i <;> simp [flatPoint]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [flatPoint] }
  refine ⟨LinearMap.toContinuousLinearMap D, fun v => rfl, ?_⟩
  have e : flatPoint h = fun z => LinearMap.toContinuousLinearMap D z + flatPoint h 0 := by
    funext w
    ext i
    fin_cases i <;> simp [flatPoint, D]
  rw [e]
  exact (LinearMap.toContinuousLinearMap D).hasFDerivAt.add_const _

/-- The lift of the plane to a height is smooth. -/
theorem contDiff_flatPoint (h : ℝ) : ContDiff ℝ ∞ (flatPoint h) :=
  contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [contDiff_fst, contDiff_snd, contDiff_const]

namespace LinkCobordism

variable {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁} {p : SpaceTime} {h : ℝ}

/-- Near the point `p` the surface is the graph of `f` over the open set `U` of the plane, at the
height `h`. -/
structure IsFlatGraph (S : LinkCobordism L₀ L₁) (h : ℝ) (p : SpaceTime) (U : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- It holds the place of the point. -/
  mem : shadowPoint p ∈ U
  /-- The function is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ f U
  /-- It takes the time of the point there. -/
  apply_shadowPoint : f (shadowPoint p) = p.2
  /-- The point is at the height `h`. -/
  height : p.1 2 = h
  /-- Its graph lies in the surface. -/
  mem_carrier : ∀ z ∈ U, ((flatPoint h z, f z) : SpaceTime) ∈ S.carrier
  /-- The surface near the point lies on the graph. -/
  eventually_mem : ∀ᶠ q in 𝓝[S.carrier] p,
    shadowPoint q ∈ U ∧ q.2 = f (shadowPoint q) ∧ q.1 2 = h

/-- Near a critical point inside the slab in a part at constant height the surface is a graph over
the plane. -/
theorem IsCriticalPoint.exists_flatGraph (hp : S.IsCriticalPoint p) (hint : p.2 ∈ Ioo (0 : ℝ) 1)
    (hflat : ∀ᶠ q in 𝓝[S.carrier] p, q.1 2 = h) :
    ∃ U f, S.IsFlatGraph h p U f := by
  obtain ⟨n, θ, hθ⟩ := S.exists_surfaceCharts
  obtain ⟨i, hi⟩ := hθ p hp.1 hint
  obtain ⟨hdom, hpθ⟩ := (θ i).right_inv p hi hp.1
  set φ := (θ i).toFun
  set y₀ := (θ i).inv p
  have hh : p.1 2 = h := hflat.self_of_nhdsWithin hp.1
  let P : SpaceTime →L[ℝ] ℝ × ℝ := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  let Q : SpaceTime →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  have hker : tangentSpan S.carrier p ≤ LinearMap.ker Q.toLinearMap :=
    tangentSpan_le_ker Q.hasFDerivAt (hflat.mono fun q hq => hq.trans hh.symm)
  have hinj : Injective (P.comp (fderiv ℝ φ y₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have hmem : fderiv ℝ φ y₀ u ∈ tangentSpan S.carrier p := by
      rw [← hpθ, (θ i).tangentSpan_eq hdom]
      exact ⟨u, rfl⟩
    have h2 : Q (fderiv ℝ φ y₀ u) = 0 := hker hmem
    have ht := hp.2 _ hmem
    have h01 := Prod.ext_iff.1 hu
    refine (injective_iff_map_eq_zero _).1 ((θ i).injective_fderiv hdom) u ?_
    refine Prod.ext ?_ ht
    ext k
    fin_cases k
    exacts [h01.1, h01.2, h2]
  let E : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (P.comp (fderiv ℝ φ y₀)).toLinearMap hinj).toContinuousLinearEquiv
  let g : ℝ × ℝ → ℝ × ℝ := fun y => shadowPoint (φ y)
  have hgd : ∀ y ∈ (θ i).dom, HasFDerivAt g (P.comp (fderiv ℝ φ y)) y := fun y hy =>
    (P.hasFDerivAt.comp y (((θ i).contDiffAt_toFun hy).differentiableAt (by simp)).hasFDerivAt)
  have hgs : ∀ y ∈ (θ i).dom, ContDiffAt ℝ ∞ g y := fun y hy =>
    P.contDiff.contDiffAt.comp y ((θ i).contDiffAt_toFun hy)
  have hgE : HasFDerivAt g (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) y₀ := by
    convert hgd y₀ hdom
    ext <;> rfl
  let e := (hgs y₀ hdom).toOpenPartialHomeomorph g hgE (by simp)
  have he : ⇑e = g := rfl
  have hy₀e : y₀ ∈ e.source := (hgs y₀ hdom).mem_toOpenPartialHomeomorph_source hgE (by simp)
  -- the parameters at which the projection is a diffeomorphism
  set R : Set (ℝ × ℝ →L[ℝ] ℝ × ℝ) := range ((↑) : ((ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) → ℝ × ℝ →L[ℝ] ℝ × ℝ)
  have hDc : ContinuousOn (fun y => P.comp (fderiv ℝ φ y)) (θ i).dom := fun y hy =>
    ((continuous_const.clm_comp continuous_id).continuousAt.comp
      (((θ i).contDiffAt_toFun hy).continuousAt_fderiv (by simp))).continuousWithinAt
  -- the parameters of points at the height `h`
  have hφc : ContinuousAt φ y₀ := ((θ i).contDiffAt_toFun hdom).continuousAt
  have hlevel : ∀ᶠ y in 𝓝 y₀, (φ y).1 2 = h := by
    have ht : Tendsto φ (𝓝 y₀) (𝓝[S.carrier] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hpθ ▸ hφc, ?_⟩
      filter_upwards [(θ i).isOpen_dom.mem_nhds hdom] with y hy using ((θ i).mapsTo y hy).2.1
    exact ht.eventually hflat
  obtain ⟨O, hOsub, hO, hy₀O⟩ := eventually_nhds_iff.1 hlevel
  set W : Set (ℝ × ℝ) :=
    ((θ i).dom ∩ (fun y => P.comp (fderiv ℝ φ y)) ⁻¹' R) ∩ (e.source ∩ O)
  have hW : IsOpen W := (hDc.isOpen_inter_preimage (θ i).isOpen_dom
    ContinuousLinearEquiv.isOpen).inter (e.open_source.inter hO)
  have hy₀W : y₀ ∈ W := ⟨⟨hdom, ⟨E, by ext <;> rfl⟩⟩, hy₀e, hy₀O⟩
  refine ⟨g '' W, fun z => (φ (e.symm z)).2, e.isOpen_image_of_subset_source hW fun y hy => hy.2.1,
    ⟨y₀, hy₀W, by show shadowPoint (φ y₀) = _; rw [hpθ]⟩, ?_, ?_, hh, ?_, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    have hey : e.symm (g y) = y := e.left_inv hy.2.1
    obtain ⟨E', hE'⟩ := hy.1.2
    have hsymm : ContDiffAt ℝ ∞ e.symm (g y) := by
      refine e.contDiffAt_symm (f₀' := E') (e.map_source hy.2.1) ?_ ?_
      · rw [hey, hE']
        exact hgd y hy.1.1
      · rw [hey]
        exact hgs y hy.1.1
    have hφ : ContDiffAt ℝ ∞ (fun w => (φ w).2) (e.symm (g y)) := by
      rw [hey]
      exact contDiffAt_snd.comp y ((θ i).contDiffAt_toFun hy.1.1)
    exact (hφ.comp (g y) hsymm).contDiffWithinAt
  · have : e.symm (g y₀) = y₀ := e.left_inv hy₀e
    show (φ (e.symm (shadowPoint p))).2 = p.2
    rw [show shadowPoint p = g y₀ by simp [g, hpθ], this, hpθ]
  · rintro z ⟨y, hy, rfl⟩
    show ((flatPoint h (g y), (φ (e.symm (g y))).2) : SpaceTime) ∈ S.carrier
    rw [show e.symm (g y) = y from e.left_inv hy.2.1]
    have hx : (φ y).1 = flatPoint h (g y) := eq_flatPoint (hOsub y hy.2.2)
    rw [← hx]
    exact ((θ i).mapsTo y hy.1.1).2.1
  · have hinv : ∀ᶠ q in 𝓝[S.carrier] p, q ∈ (θ i).source ∧ (θ i).inv q ∈ W := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      exact (((θ i).isOpen_source.eventually_mem hi).and
        (((θ i).contDiffAt_inv hi).continuousAt.eventually (hW.mem_nhds hy₀W)))
    filter_upwards [hinv, self_mem_nhdsWithin] with q ⟨hq, hqW⟩ hqS
    have hqθ : φ ((θ i).inv q) = q := ((θ i).right_inv q hq hqS).2
    have hgq : g ((θ i).inv q) = shadowPoint q := by
      show shadowPoint (φ _) = _
      rw [hqθ]
    refine ⟨⟨_, hqW, hgq⟩, ?_, by rw [← hqθ]; exact hOsub _ hqW.2.2⟩
    have hsy : e.symm (shadowPoint q) = (θ i).inv q := hgq ▸ e.left_inv hqW.2.1
    show q.2 = (φ (e.symm (shadowPoint q))).2
    rw [hsy, hqθ]

namespace IsFlatGraph

variable {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}

/-- The function of a graph is differentiable on its domain. -/
theorem differentiableAt (hG : S.IsFlatGraph h p U f) {z : ℝ × ℝ} (hz : z ∈ U) :
    DifferentiableAt ℝ f z :=
  (hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds hz)).differentiableAt (by simp)

/-- The tangent vectors of a graph lie in the tangent plane of the surface. -/
theorem mem_tangentSpan (hG : S.IsFlatGraph h p U f) {z : ℝ × ℝ} (hz : z ∈ U) (v : ℝ × ℝ) :
    ((flatPoint 0 v, fderiv ℝ f z v) : SpaceTime) ∈
      tangentSpan S.carrier (flatPoint h z, f z) := by
  obtain ⟨D, hDv, hD⟩ := hasFDerivAt_flatPoint h z
  have hline : HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hd := (hD.prodMk (hG.differentiableAt hz).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hline
    (by simp)
  have hmem := mem_tangentSpan_of_eventually (S := S.carrier) hd
    ((Continuous.tendsto' (f := fun r : ℝ => z + r • v) (by fun_prop) 0 z (by simp)).eventually
      (hG.isOpen.eventually_mem hz) |>.mono fun r hr => hG.mem_carrier _ hr)
  simpa [tangentSpan, hDv] using hmem

/-- At a stationary point of `t + δ B` on a graph the derivative of `f + δ B` on it vanishes. -/
theorem fderiv_add_eq_zero (hG : S.IsFlatGraph h p U f) {B : SpaceTime → ℝ} {δ : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ U) (hc : S.IsShearCritical B δ (flatPoint h z, f z)) (v : ℝ × ℝ) :
    fderiv ℝ f z v +
      δ * fderiv ℝ B (flatPoint h z, f z) (flatPoint 0 v, fderiv ℝ f z v) = 0 :=
  hc _ (hG.mem_tangentSpan hz v)

/-- The graph of a critical point is horizontal there. -/
theorem fderiv_eq_zero (hG : S.IsFlatGraph h p U f) (hp : S.IsCriticalPoint p) :
    fderiv ℝ f (shadowPoint p) = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have he : ((flatPoint h (shadowPoint p), f (shadowPoint p)) : SpaceTime) = p :=
    Prod.ext (eq_flatPoint hG.height).symm hG.apply_shadowPoint
  simpa using hp.2 _ (he ▸ hG.mem_tangentSpan hG.mem v)

end IsFlatGraph

end LinkCobordism

end Canon
