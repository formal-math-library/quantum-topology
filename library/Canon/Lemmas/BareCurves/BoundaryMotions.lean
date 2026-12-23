/-
The boundary of a curve that moves through a node.
-/
import Canon.Lemmas.BareCurves.BoundaryFamilies
import Canon.Lemmas.BareCurves.LeftInverse
import Canon.Lemmas.BareCurves.NoHits
import Canon.Lemmas.BareCurves.SpaceFrames

/-!
# The boundary of a curve that moves through a node

## Main results

* `BareCurves.exists_boundary_inverse`: coordinates of the threefold near the boundary of a curve.
* `BareCurves.IsEdgeMotion.isLinkFamily`: the boundary as a family of closed curves.
* `BareCurves.exists_mfderiv_boundary_eq_smul`: its directions.
* `BareCurves.IsEdgeMotion.eventually_boundaryClass_eq`: its classes before and after the node.
-/

open Filter Function Homfly Manifold Metric Set SkeinCount SkeinStructure.BandBridge Topology
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X}
  {i : SkeinCount.thickening F → X} (C : ChainSystem part J i) {u : BareMap (range i)} {n : ℕ}
  {γ : Fin n → ℝ → u.carrier} {U : Set X} {κ : X → R3} {t₀ : ℝ} {w : ℝ → u.carrier → X}

/-- **The boundary of a moving curve**, after the time `t₀` and before it. -/
theorem IsEdgeMotion.isLinkFamily (hw : IsEdgeMotion J t₀ u w) (hγ : IsBoundaryLoops γ)
    (hU : IsOpen U) (hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, R3) ∞ κ U) (hκi : ∀ m, i m ∈ U → κ (i m) = m)
    (huU : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, u.toFun p ∈ U) (η : R3) (σ : ℝ) :
    IsLinkFamily (Ici 0) (fun r j s => κ (w (t₀ + σ * r) (γ j s)))
      fun r j s => C.direction (t₀ + σ * r, η) (κ (w (t₀ + σ * r) (γ j s))) := by
  have hτ : Continuous fun r : ℝ => t₀ + σ * r := by fun_prop
  have hw0 : w (t₀ + σ * 0) = u.toFun := by rw [mul_zero, add_zero, hw.2.1]
  refine C.isLinkFamily (p := fun r => w (t₀ + σ * r)) (τ := fun r => t₀ + σ * r) η hγ hU hκ hκi
    (.of_forall fun r => hτ.continuousAt) (fun x _ => ?_)
    (fun x hx => hw0 ▸ ⟨huU x hx, u.mapsTo_boundary hx⟩) ?_
  · have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun r : ℝ => t₀ + σ * r :=
      ContDiff.contMDiff (by fun_prop)
    exact (hw.1.comp ((h1.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt
  · have h2 : Tendsto (fun r : ℝ => t₀ + σ * r) (𝓝 0) (𝓝 t₀) := by
      simpa using hτ.tendsto 0
    filter_upwards [h2.eventually hw.2.2.2] with r ⟨v, e, hv, he, hve⟩ _ x hx
    exact ⟨(hw.1.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt,
      congrFun hve x ▸ v.mapsTo_boundary (he.mem_boundary_iff.2 hx)⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {R V : Type*}
  [CommRing R] [AddCommGroup V] [Module R V] {a : ι → Rˣ} {z : R} {Φ : ClosedLink F → V}

include hi

section Directions

variable (hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) (hγ : IsBoundaryLoops γ) (hU : IsOpen U)
  (hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, R3) ∞ κ U) (hκi : ∀ m, i m ∈ U → κ (i m) = m)
  (huU : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, u.toFun p ∈ U) (j : Fin n) (s : ℝ)

include hus hγ hU hκ hκi huU

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The boundary of a curve, seen in three-space, runs with the boundary of the surface. -/
theorem exists_mfderiv_boundary_eq_smul : ∃ m, i m = u.toFun (γ j s) ∧ κ (u.toFun (γ j s)) = m ∧
    ∃ b > (0 : ℝ),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (deriv (fun s => κ (u.toFun (γ j s))) s)) =
        b • (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (γ j s)
          (EuclideanSpace.single 1 (1 : ℝ))) := by
  have hγb (s : ℝ) : γ j s ∈ (𝓡∂ 2).boundary u.carrier := ((hγ.1 j).2 s).2.1
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ (fun s => κ (u.toFun (γ j s))) s :=
    (hκ.contMDiffAt (hU.mem_nhds (huU _ (hγb s)))).comp s ((hus _).comp s ((hγ.1 j).1 s))
  obtain ⟨m, h2, h3, h4⟩ := exists_mfderiv_eq_velocity_of_eq (g := fun s => u.toFun (γ j s))
    ((contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp))
    (fun m _ => hi.contMDiff.mdifferentiable (by simp) m) (.of_forall fun s => by
      obtain ⟨m, hm⟩ := u.mapsTo_boundary (hγb s)
      have h2 : κ (u.toFun (γ j s)) = m := hm ▸ hκi m (hm ▸ huU _ (hγb s))
      exact ⟨h2 ▸ m.2, by simpa only [h2] using hm⟩)
  obtain ⟨b, hb, h5⟩ := exists_mfderiv_eq_smul_of_boundary hγ isOpen_univ (mem_univ (γ j s))
    (e := id) contMDiff_id.contMDiffOn (fun p _ => Manifold.Orientation.preservesAt_id _ p)
    (fun p _ hp => hp) hus
  exact ⟨m, h3, h2.symm, b, hb, h4.trans h5⟩

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A vector field that is nowhere tangent to the boundary of a curve frames it. -/
theorem ChainSystem.linearIndependent_boundary {q : ℝ × R3} (h : C.IsSkew q u) :
    κ (u.toFun (γ j s)) ∈ SkeinCount.thickening F ∧ LinearIndependent ℝ
      ![deriv (fun s => κ (u.toFun (γ j s))) s, C.direction q (κ (u.toFun (γ j s)))] := by
  obtain ⟨m, hm, h1, b, hb, h2⟩ := exists_mfderiv_boundary_eq_smul hi hus hγ hU hκ hκi huU j s
  obtain ⟨m', hm', h3⟩ := h _ ((hγ.1 j).2 s).2.1
  obtain rfl : m' = m := hi.isEmbedding.injective (hm'.trans hm.symm)
  let D : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m'
  rw [h1]
  exact ⟨m'.2, linearIndependent_pair_of_apply D hb.ne' h2 h3⟩

end Directions

include C in
/-- **The boundary of a moving curve** has one class before the time `t₀`, and one class after. -/
theorem IsEdgeMotion.eventually_boundaryClass_eq (hΦ : IsSkeinValue part a z Φ)
    (hw : IsEdgeMotion J t₀ u w) (hγ : IsBoundaryLoops γ) (hU : IsOpen U)
    (hκi : ∀ m, i m ∈ U → κ (i m) = m)
    (huU : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, u.toFun p ∈ U) {η : R3}
    {κ₀ : ℤˣ → Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅))}
    (h : ∀ σ : ℤˣ, ∀ᶠ r in 𝓝[>] 0, ∃ h, curveClass F
      (fun j s => κ (w (t₀ + ((σ : ℤ) : ℝ) * r) (γ j s)))
      (fun j s => C.direction (t₀ + ((σ : ℤ) : ℝ) * r, η) (κ (w (t₀ + ((σ : ℤ) : ℝ) * r) (γ j s))))
      h = κ₀ σ) :
    ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier), IsOrientedDiffeo e →
      v.toFun ∘ e = w t → C.IsSkew (t, η) v ∧
        C.boundaryClass Φ (t, η) v = Quot.lift Φ hΦ.isotopic (κ₀ (if t < t₀ then -1 else 1)) := by
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (𝓡∂ 2).boundary u.carrier, w t x ∈ U := by
    have h2 := eventually_forall_boundary_mem (p := fun r => w (t₀ + r)) hγ hU (fun x _ => by
      exact (hw.1.continuous.comp ((continuous_const.add continuous_fst).prodMk
        continuous_snd)).continuousAt) fun x hx => by
      rw [add_zero, hw.2.1]
      exact huU x hx
    have h3 : Tendsto (fun t => t - t₀) (𝓝 t₀) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto (x := t₀) (f := fun t => t - t₀)
    exact (h3.eventually h2).mono fun t ht => by simpa using ht
  have key (σ : ℤˣ) {l : Filter ℝ} {r : ℝ → ℝ} (hr : Tendsto r l (𝓝[>] 0)) (hl : l ≤ 𝓝 t₀)
      (hrt : ∀ t, t = t₀ + ((σ : ℤ) : ℝ) * r t) : ∀ᶠ t in l, ∀ (v : BareMap (range i))
        (e : u.carrier → v.carrier), IsOrientedDiffeo e → v.toFun ∘ e = w t →
          C.IsSkew (t, η) v ∧ C.boundaryClass Φ (t, η) v = Quot.lift Φ hΦ.isotopic (κ₀ σ) := by
    filter_upwards [hr.eventually (h σ), hl h1] with t ht htU v e he hve
    rw [← hrt t] at ht
    obtain ⟨hc, hc'⟩ := ht
    have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun := by
      obtain ⟨Ψ, hΨ⟩ := he.1
      have h2 : v.toFun = w t ∘ Ψ.symm := by
        rw [← hve, ← hΨ]
        exact funext fun x => congrArg v.toFun (Ψ.apply_symm_apply x).symm
      rw [h2]
      exact (hw.1.comp (contMDiff_const.prodMk contMDiff_id)).comp Ψ.symm.contMDiff
    obtain ⟨h2, h3⟩ := C.isSkew_and_boundaryClass_eq hi hΦ hγ hv he (fun j s => by
      have h4 := ((hγ.1 j).2 s).2.1
      obtain ⟨m, hm⟩ := v.mapsTo_boundary (he.mem_boundary_iff.2 h4)
      have h5 : i m = w t (γ j s) := hm.trans (congrFun hve _)
      have h6 : κ (w t (γ j s)) = m := h5 ▸ hκi m (h5 ▸ htU _ h4)
      exact ⟨h6 ▸ m.2, by simpa only [h6] using hm⟩) hc
    exact ⟨h2, h3.trans (hc' ▸ rfl)⟩
  have h2 (c : ℝ) : Tendsto (fun t => c * (t - t₀)) (𝓝 t₀) (𝓝 0) := by
    have h3 : Continuous fun t => c * (t - t₀) := by fun_prop
    simpa using h3.tendsto t₀
  rw [← nhdsLT_sup_nhdsGT]
  refine eventually_sup.2 ⟨?_, ?_⟩
  · filter_upwards [key (-1) (r := fun t => -1 * (t - t₀))
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((h2 (-1)).mono_left
        nhdsWithin_le_nhds) (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [mem_Ioi]
          linarith [mem_Iio.1 ht])) nhdsWithin_le_nhds (fun t => by simp), self_mem_nhdsWithin]
      with t ht ht'
    rwa [if_pos (mem_Iio.1 ht')]
  · filter_upwards [key 1 (r := fun t => 1 * (t - t₀))
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((h2 1).mono_left
        nhdsWithin_le_nhds) (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [mem_Ioi]
          linarith [mem_Ioi.1 ht])) nhdsWithin_le_nhds (fun t => by simp), self_mem_nhdsWithin]
      with t ht ht'
    rwa [if_neg (mem_Ioi.1 ht').le.not_gt]

variable [FiniteDimensional ℝ E]

include C in
/-- A threefold with chains and flat coordinates lies in a space of six dimensions. -/
theorem ChainSystem.finrank_eq {J₀ : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)}
    (h : IsFlatChart J₀ i φ U) {r : ℝ} {m : SkeinCount.thickening F} (hm : (r, i m) ∈ U) :
    Module.finrank ℝ E = 6 := by
  let D : E →L[ℝ] (Fin 3 → ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ r) (i m)
  have hE : Module.finrank ℝ E ≤ 6 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := (D : E →ₗ[ℝ] (Fin 3 → ℂ)))
      (h.injective_mfderiv _ hm)
    rw [Module.finrank_pi_fintype] at h1
    simpa using h1
  have h1 := ((C.isLocalDiffeomorphAt_room hi.contMDiff hE m).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv.finrank_eq
  exact h1.trans (show Module.finrank ℝ Room = 6 by simp)

/-- **Coordinates of the threefold near the boundary** of a curve, and near one more point. -/
theorem exists_boundary_inverse [T2Space X] (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (m : SkeinCount.thickening F) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → u.carrier) (U : Set X) (κ : X → R3), IsBoundaryLoops γ ∧ IsOpen U ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, R3) ∞ κ U ∧ (∀ m, i m ∈ U → κ (i m) = m) ∧ i m ∈ U ∧
      ∀ p ∈ (𝓡∂ 2).boundary u.carrier, u.toFun p ∈ U := by
  obtain ⟨n, γ, c, hγ, hc, -, hcs, -⟩ := exists_boundaryCurves hi hu u.mapsTo_boundary
  have hK : IsCompact (insert m (⋃ j, c j '' Icc 0 1)) := (isCompact_iUnion fun j =>
    isCompact_Icc.image (continuous_induced_rng.2 (hcs j).continuous)).insert m
  obtain ⟨U, κ, hU, hKU, hκ, hκi⟩ := exists_leftInverse_of_isCompact hi Subtype.val
    contMDiff_subtype_val hK
  refine ⟨n, γ, U, κ, hγ, hU, hκ, hκi, hKU ⟨m, mem_insert _ _, rfl⟩, fun p hp => ?_⟩
  obtain ⟨⟨j, s⟩, ⟨hs, rfl⟩, -⟩ := hγ.2 p hp
  exact hc j s ▸ hKU ⟨_, .inr (mem_iUnion.2 ⟨j, s, ⟨hs.1, hs.2.le⟩, rfl⟩), rfl⟩

end BareCurves
