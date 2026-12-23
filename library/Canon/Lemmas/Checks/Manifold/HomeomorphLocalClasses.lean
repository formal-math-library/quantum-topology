/-
Orientation-preserving homeomorphisms are those that carry local classes to local classes.
-/
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Lasagna.HandleClass.Degree
import Canon.Lemmas.Manifold.HomeomorphLocalCycle
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Schoenflies.Smooth.Orientation
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Lemmas.Topology.LocalDegreeTransport

/-!
# Homeomorphisms and local orientation classes

A homeomorphism `h` of oriented manifolds preserves orientation when near every interior point its
chart expression can be deformed to a positive linear isomorphism.  An orientation at an interior
point `x` is also a generator of the homology of the manifold relative to the complement of `x`.
The homeomorphism preserves orientation exactly when it carries these generators to each other.

The reason is that near every point a homeomorphism can be deformed to some linear isomorphism, by
Hopf's theorem on maps of spheres; only the sign of this isomorphism is in question, and the local
class shows it.

## Main results

* `Checks.HomeomorphPreserves.exists_isOrientationPreservingAt_comp`: an injective continuous map
  followed by some linear isomorphism has local degree one.
* `Checks.HomeomorphPreserves.iff_forall_isLocalCycleAt`: orientation-preserving homeomorphisms are
  those that carry local classes to local classes.
-/

open AlgebraicTopology Filter Module Set
open scoped Manifold Topology

noncomputable section

namespace Checks.HomeomorphPreserves

section Degree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E} {U : Set E} {x : E}

/-- In dimension one an injective continuous map or its opposite has local degree one. -/
theorem isOrientationPreservingAt_or_neg (hE : finrank ℝ E = 1) (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) (hx : x ∈ U) :
    IsOrientationPreservingAt g x ∨ IsOrientationPreservingAt (fun y => -g y) x := by
  let Λ : E ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let f : ℝ → ℝ := fun s => Λ (g (Λ.symm s))
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hU.preimage Λ.symm.continuous).mem_nhds (show Λ x ∈ Λ.symm ⁻¹' U by simpa using hx))
  rw [Real.closedBall_eq_Icc] at hδU
  have hfc : ContinuousOn f (Icc (Λ x - δ) (Λ x + δ)) :=
    Λ.continuous.comp_continuousOn (hc.comp Λ.symm.continuous.continuousOn hδU)
  have hfi : InjOn f (Icc (Λ x - δ) (Λ x + δ)) := fun a ha b hb h =>
    Λ.symm.injective (hi (hδU ha) (hδU hb) (Λ.injective h))
  obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhds_iff.1 (Λ.continuous.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds (sub_lt_self (Λ x) hδ) (lt_add_of_pos_right (Λ x) hδ)))
  have hmem : ∀ y ∈ Metric.ball x ε, Λ y ∈ Icc (Λ x - δ) (Λ x + δ) := fun y hy => hεb hy
  have hΛx := hmem x (Metric.mem_ball_self hε)
  have hgc : ContinuousOn g (Metric.ball x ε) := hc.mono fun y hy => by
    simpa using hδU (hmem y hy)
  have hf : ∀ y, f (Λ y) = Λ (g y) := fun y => by simp [f]
  rcases hfc.strictMonoOn_of_injOn_Icc' (by linarith) hfi with hm | hm
  · refine Or.inl (isOrientationPreservingAt_of_segment hε hgc fun t ht y hy h0 => ?_)
    have h1 : (1 - t) * (f (Λ y) - f (Λ x)) + t * (Λ y - Λ x) = 0 := by
      simpa [hf] using congrArg Λ h0
    rcases lt_or_gt_of_ne (fun e => hy.2 (Λ.injective e) : Λ y ≠ Λ x) with hlt | hlt
    · have h2 := hm (hmem y hy.1) hΛx hlt
      rcases ht.1.eq_or_lt with rfl | h3
      · linarith
      · nlinarith [ht.2]
    · have h2 := hm hΛx (hmem y hy.1) hlt
      rcases ht.1.eq_or_lt with rfl | h3
      · linarith
      · nlinarith [ht.2]
  · refine Or.inr (isOrientationPreservingAt_of_segment hε hgc.neg fun t ht y hy h0 => ?_)
    have h1 : (1 - t) * (f (Λ x) - f (Λ y)) + t * (Λ y - Λ x) = 0 := by
      have := congrArg Λ h0
      simp only [map_add, map_smul, map_sub, map_neg, map_zero, smul_eq_mul, ← hf] at this
      linarith
    rcases lt_or_gt_of_ne (fun e => hy.2 (Λ.injective e) : Λ y ≠ Λ x) with hlt | hlt
    · have h2 := hm (hmem y hy.1) hΛx hlt
      rcases ht.1.eq_or_lt with rfl | h3
      · linarith
      · nlinarith [ht.2]
    · have h2 := hm hΛx (hmem y hy.1) hlt
      rcases ht.1.eq_or_lt with rfl | h3
      · linarith
      · nlinarith [ht.2]

/-- **An injective continuous map of an open set, followed by a suitable linear isomorphism, has
local degree one at a given point.** -/
theorem exists_isOrientationPreservingAt_comp (hU : IsOpen U) (hc : ContinuousOn g U)
    (hi : InjOn g U) (hx : x ∈ U) :
    ∃ L : E ≃L[ℝ] E, IsOrientationPreservingAt (fun y => L (g y)) x := by
  rcases lt_or_ge (finrank ℝ E) 2 with h | h
  · interval_cases hE : finrank ℝ E
    · have : Subsingleton E := finrank_zero_iff.1 hE
      exact ⟨.refl ℝ E, isOrientationPreservingAt_of_segment one_pos
        (continuous_of_const fun _ _ => Subsingleton.elim _ _).continuousOn
        fun t _ y hy => absurd (Subsingleton.elim y x) hy.2⟩
    · rcases isOrientationPreservingAt_or_neg hE hU hc hi hx with h1 | h1
      · exact ⟨.refl ℝ E, h1⟩
      · exact ⟨.neg ℝ, h1⟩
  · let Λ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    have : Nontrivial (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
      nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨R, hR⟩ := Schoenflies.exists_reflection (E := EuclideanSpace ℝ (Fin (finrank ℝ E)))
    let S : E ≃L[ℝ] E := (Λ.trans R.toContinuousLinearEquiv).trans Λ.symm
    have hS : LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
      rw [← hR, ← LinearMap.det_conj (R.toLinearEquiv : _ →ₗ[ℝ] _) Λ.toLinearEquiv.symm]
      rfl
    rcases LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg h hU hc hi hx S
        (by rw [hS]; norm_num) with h1 | h1
    · exact ⟨.refl ℝ E, h1⟩
    · exact ⟨S, h1⟩

end Degree

open Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M']

/-- **Near an interior point a homeomorphism can be deformed to a linear isomorphism**, through maps
which send only this point to its image. -/
theorem exists_deformation (h : M ≃ₜ M') {x : M} (hx : I.IsInteriorPoint x) :
    ∃ (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (h x)) (U : Set M) (G : M × ℝ → E),
      U ∈ 𝓝 x ∧ U ⊆ (extChartAt I x).source ∧ MapsTo h U (extChartAt I' (h x)).source ∧
        ContinuousOn G (U ×ˢ Icc (0 : ℝ) 1) ∧ ∀ y ∈ U,
          G (y, 0) = extChartAt I' (h x) (h y) ∧
          G (y, 1) - extChartAt I' (h x) (h x) = A (extChartAt I x y - extChartAt I x x) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, G (y, t) = extChartAt I' (h x) (h x) ↔ y = x := by
  set φ := extChartAt I x
  set ψ := extChartAt I' (h x)
  have hφx : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
  have hV : IsOpen (h ⁻¹' ψ.source) := (isOpen_extChartAt_source (h x)).preimage h.continuous
  let D : Set E := interior φ.target ∩ φ.symm ⁻¹' (h ⁻¹' ψ.source)
  have hD : IsOpen D :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage isOpen_interior hV
  have hpD : φ x ∈ D := ⟨I.isInteriorPoint_iff.1 hx, by
    rw [mem_preimage, hφx]
    exact mem_extChartAt_source (h x)⟩
  obtain ⟨L, hL⟩ := exists_isOrientationPreservingAt_comp (g := fun v => ψ (h (φ.symm v))) hD
    ((continuousOn_extChartAt (h x)).comp (h.continuous.comp_continuousOn
      ((continuousOn_extChartAt_symm x).mono fun v hv => interior_subset hv.1)) fun v hv => hv.2)
    (fun a ha b hb e => φ.symm.injOn (interior_subset ha.1) (interior_subset hb.1)
      (h.injective (ψ.injOn ha.2 hb.2 e))) hpD
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := hL.exists_ball_homotopy
  refine ⟨L.symm.toLinearEquiv, (φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε) ∩ h ⁻¹' ψ.source,
    fun z => ψ (h x) + L.symm (K (z.2, φ z.1)), inter_mem (inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)))
      (hV.mem_nhds (mem_extChartAt_source (h x))), fun y hy => hy.1.1, fun y hy => hy.2, ?_,
    fun y hy => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · refine continuousOn_const.add (L.symm.continuous.comp_continuousOn (hK.comp
      (continuousOn_snd.prodMk ((continuousOn_extChartAt x).comp continuousOn_fst
        fun z hz => hz.1.1.1)) fun z hz => ⟨hz.2, hz.1.1.2⟩))
  · show ψ (h x) + L.symm (K (0, φ y)) = _
    rw [(hK01 _ hy.1.2).1, φ.left_inv hy.1.1, hφx]
    simp
  · show ψ (h x) + L.symm (K (1, φ y)) - ψ (h x) = _
    rw [(hK01 _ hy.1.2).2, add_sub_cancel_left]
    rfl
  · show ψ (h x) + L.symm (K (t, φ y)) = ψ (h x) ↔ _
    rw [add_eq_left, L.symm.map_eq_zero_iff, hK0 t ht _ hy.1.2]
    exact ⟨fun e => φ.injOn hy.1.1 (mem_extChartAt_source x) e, fun e => by rw [e]⟩

variable [IsManifold I 1 M] [IsManifold I' 1 M'] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'}

/-- A map which is affine in the charts has its linear part as differential. -/
theorem hasMFDerivAt_chart_affine {x : M} {y : M'} (hy : I'.IsInteriorPoint y) (A : E ≃ₗ[ℝ] E) :
    HasMFDerivAt I I' (fun z => (extChartAt I' y).symm
      (extChartAt I' y y + A (extChartAt I x z - extChartAt I x x))) x
      (A.toContinuousLinearEquiv : E →L[ℝ] E) := by
  have h₁ : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x) x (ContinuousLinearMap.id ℝ E) := by
    have := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x)).hasMFDerivAt
    rwa [mfderiv_extChartAt_self] at this
  have h₂ : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v => extChartAt I' y y + A (v - extChartAt I x x))
      (extChartAt I x x) (A.toContinuousLinearEquiv : E →L[ℝ] E) :=
    ((A.toContinuousLinearEquiv.hasFDerivAt.comp (extChartAt I x x)
      ((hasFDerivAt_id _).sub_const _)).const_add (extChartAt I' y y)).hasMFDerivAt
  have h₃ : HasMFDerivAt 𝓘(ℝ, E) I' (extChartAt I' y).symm (extChartAt I' y y)
      (ContinuousLinearMap.id ℝ E) := by
    have := (mdifferentiableWithinAt_extChartAt_symm (I := I')
      (mem_extChartAt_target y)).hasMFDerivWithinAt
    rw [mfderivWithin_range_extChartAt_symm] at this
    exact this.hasMFDerivAt (mem_interior_iff_mem_nhds.1 hy)
  have h₄ : HasMFDerivAt 𝓘(ℝ, E) I' (extChartAt I' y).symm
      (extChartAt I' y y + A (extChartAt I x x - extChartAt I x x))
      (ContinuousLinearMap.id ℝ E) := by
    rwa [sub_self, map_zero, add_zero]
  exact h₄.comp x (h₂.comp x h₁)

/-- A chain which represents the orientation at `x` is carried to a chain which represents the
orientation at `h x`, when near `x` the homeomorphism `h` can be deformed to a linear isomorphism
carrying the one orientation to the other. -/
theorem exists_isLocalCycleAt_push {d : ℕ} (hE : finrank ℝ E = d + 1) (h : M ≃ₜ M') {x : M}
    (hx : I.IsInteriorPoint x) {A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (h x)} {U : Set M}
    {G : M × ℝ → E} (hA : _root_.Orientation.reindex ℝ (TangentSpace I' (h x))
      (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x)) = o'.toFun (h x))
    (hU : U ∈ 𝓝 x) (hUm : MapsTo h U (extChartAt I' (h x)).source)
    (hG : ContinuousOn G (U ×ˢ Icc (0 : ℝ) 1))
    (hGy : ∀ y ∈ U, G (y, 0) = extChartAt I' (h x) (h y) ∧
      G (y, 1) - extChartAt I' (h x) (h x) = A (extChartAt I x y - extChartAt I x x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G (y, t) = extChartAt I' (h x) (h x) ↔ y = x) :
    ∃ z : singularChain M (d + 1), IsLocalCycleAt o z x ∧
      IsLocalCycleAt o' (singularChainPush (d + 1) (h : C(M, M')) z) (h x) := by
  have hx' : I'.IsInteriorPoint (h x) :=
    (Brouwer.isInteriorPoint_iff_of_isOpenEmbedding I I' h.isOpenEmbedding x).2 hx
  set φ := extChartAt I x
  set ψ := extChartAt I' (h x)
  have hGx : ∀ t ∈ Icc (0 : ℝ) 1, G (x, t) = ψ (h x) := fun t ht =>
    ((hGy x (mem_of_mem_nhds hU)).2.2 t ht).2 rfl
  -- near `x` the deformation stays in the chart at `h x`
  have hev : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, G (y, t) ∈ ψ.target := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun y t => t ∈ Icc (0 : ℝ) 1 → G (y, t) ∈ ψ.target) (fun t ht => ?_) |>.mono
      fun y hy t ht => hy t ht ht
    have h1 : ∀ᶠ z in 𝓝[U ×ˢ Icc (0 : ℝ) 1] (x, t), G z ∈ ψ.target :=
      (hG (x, t) ⟨mem_of_mem_nhds hU, ht⟩).eventually_mem
        (by rw [hGx t ht]; exact mem_interior_iff_mem_nhds.1 (I'.isInteriorPoint_iff.1 hx'))
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1, continuousAt_fst.eventually_mem hU] with z hz hz' ht'
    exact hz ⟨hz', ht'⟩
  obtain ⟨W, hWs, hWo, hxW⟩ := eventually_nhds_iff.1 (hev.and hU)
  let V : TopologicalSpace.Opens M := ⟨W, hWo⟩
  let x₀ : V := ⟨x, hxW⟩
  let K : C(unitInterval × V, M') := ⟨fun z => ψ.symm (G (z.2, z.1)),
    (continuousOn_extChartAt_symm (h x)).comp_continuous
      (hG.comp_continuous (by fun_prop) fun z => ⟨(hWs _ z.2.2).2, z.1.2⟩)
      fun z => (hWs _ z.2.2).1 _ z.1.2⟩
  have hK : ∀ (y : V) (t : unitInterval), K (t, y) = h x → y = x₀ := fun y t e =>
    Subtype.ext ((((hGy y (hWs _ y.2).2).2.2 t t.2).1
      ((ψ.right_inv ((hWs _ y.2).1 t t.2)).symm.trans (congrArg ψ e))))
  let ι : C(V, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hK0 : homotopySlice K 0 = (h : C(M, M')).comp ι := ContinuousMap.ext fun y => by
    have hy := (hWs _ y.2).2
    exact (congrArg ψ.symm (hGy y hy).1).trans (ψ.left_inv (hUm hy))
  obtain ⟨c, -, hc, hcx⟩ := exists_isLocalCycleAt_mem (I := I) (x := x₀) hE hx univ_mem
    (o := o.restrictOpens V)
  obtain ⟨r, hr, -, hrm⟩ := exists_singularChainBoundary_prismOperator K (d + 1) c
  have hrel : HomologousRel {h x}ᶜ (singularChainPush (d + 1) (homotopySlice K 0) c)
      (singularChainPush (d + 1) (homotopySlice K 1) c) :=
    ⟨_, r, hrm {x₀}ᶜ _ (fun y hy t e => hy (hK y t e)) hc, hr⟩
  have h1 : IsLocalCycleAt o (singularChainPush (d + 1) ι c) x :=
    IsLocalCycleAt.push (x := x₀) (o' := o) hE ι hx hx
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (o.restrictOpens_preserves V x₀) (fun y hy => Subtype.ext hy) hcx
  -- at the end of the deformation the map is affine in the charts
  let A' : E ≃ₗ[ℝ] E := A
  have hd : HasMFDerivAt I I' (homotopySlice K 1) x₀ (A'.toContinuousLinearEquiv : E →L[ℝ] E) :=
    (hasMFDerivAt_chart_affine (I := I) (x := x₀) hx' A').congr_of_eventuallyEq
      (EventuallyEq.of_eq (funext fun y =>
        congrArg ψ.symm (sub_eq_iff_eq_add'.1 (hGy y (hWs _ y.2).2).2.1)))
  have hKx : homotopySlice K 1 x₀ = h x :=
    (congrArg ψ.symm (hGx 1 ⟨zero_le_one, le_rfl⟩)).trans (ψ.left_inv (mem_extChartAt_source (h x)))
  let s : M' → _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o'.toFun
  have hp : (o.restrictOpens V).PreservesAt o' (homotopySlice K 1) x₀ :=
    ⟨A', fun v => by rw [hd.mfderiv]; rfl, hA.trans (congrArg s hKx.symm)⟩
  have hKi : I'.IsInteriorPoint (homotopySlice K 1 x₀) := by rwa [hKx]
  have h2 : IsLocalCycleAt o' (singularChainPush (d + 1) (homotopySlice K 1) c)
      (homotopySlice K 1 x₀) :=
    IsLocalCycleAt.push hE _ hx hKi hd.mdifferentiableAt hp (fun y e => hK y 1 (e.trans hKx)) hcx
  rw [hKx] at h2
  refine ⟨_, h1, ?_⟩
  rw [← singularChainPush_comp, ← hK0]
  exact h2.of_homologousRel hrel.symm

/-- **A homeomorphism preserves orientation exactly when it carries local classes to local
classes**: the image of a chain which represents the orientation at an interior point represents the
orientation at the image of the point. -/
theorem iff_forall_isLocalCycleAt [T2Space M'] {d : ℕ} (hE : finrank ℝ E = d + 1) (h : M ≃ₜ M') :
    o.HomeomorphPreserves o' h ↔ ∀ x, I.IsInteriorPoint x → ∀ z : singularChain M (d + 1),
      IsLocalCycleAt o z x →
        IsLocalCycleAt o' (singularChainPush (d + 1) (h : C(M, M')) z) (h x) := by
  have hint : ∀ x, I.IsInteriorPoint x → I'.IsInteriorPoint (h x) := fun x hx =>
    (Brouwer.isInteriorPoint_iff_of_isOpenEmbedding I I' h.isOpenEmbedding x).2 hx
  refine ⟨fun hh x hx z hz => hz.push_homeomorphPreserves hE h hh hx (hint x hx),
    fun hh x hx => ?_⟩
  obtain ⟨A, U, G, hU, hUs, hUm, hG, hGy⟩ := exists_deformation (I := I) (I' := I') h hx
  have : FiniteDimensional ℝ (TangentSpace I' (h x)) := inferInstanceAs (FiniteDimensional ℝ E)
  rcases _root_.Orientation.eq_or_eq_neg
    (_root_.Orientation.reindex ℝ (TangentSpace I' (h x)) (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x))) (o'.toFun (h x))
    (Fintype.card_fin _) with e | e
  · exact ⟨A, U, G, e, hU, hUs, hUm, hG, hGy⟩
  -- a negative isomorphism would make the image of a local class its own negative
  obtain ⟨z, hz, h2⟩ := exists_isLocalCycleAt_push (o' := -o') hE h hx e hU hUm hG hGy
  have h1 := hh x hx z hz
  have h3 := h1.homologousRel hE (hint x hx)
    (h2.neg_of_toFun_eq_neg (o' := o') (neg_neg (o'.toFun (h x))).symm)
  refine absurd (h3.add (HomologousRel.refl _ (singularChainPush (d + 1) (h : C(M, M')) z))) ?_
  rw [neg_add_cancel, ← two_zsmul]
  exact h1.zsmul_not_homologousRel_zero hE (hint x hx) two_ne_zero

end Checks.HomeomorphPreserves
