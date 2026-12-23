/-
Dual tubes: the surgered based manifold with the tube of the dual knot.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTurn
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# Dual tubes

A dual tube of a tube `T` in a based three-manifold `X` is a based three-manifold `X'` with a
tube `T'` and a bijection `X' ≃ X` that carries the core to the core, is an orientation-preserving
diffeomorphism off the cores and reads, in polar coordinates of the two tubes, as the twist
`Knot.Tube.dualTurn`.

## Main definition

* `FloerAnalysis.DualTube X X' T`.

## Main results

* `FloerAnalysis.DualTube.exists_norm_eq_iff`: corresponding points have the same radius.
* `FloerAnalysis.DualTube.last`: after two dual tubes the first tube is the third.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

/-- Membership in the closed solid torus of a knot. -/
theorem Knot.Tube.mem_closedTube_iff_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Knot.Link (𝓡 3) M 1} (T : Knot.Tube L)
    {y : M} : y ∈ T.closedTube ↔ ∃ p, ‖p.2‖ ≤ 1 ∧ T 0 p = y := by
  constructor
  · intro h
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    exact ⟨p, mem_closedBall_zero_iff.1 hp.2, by rw [Subsingleton.elim i 0]⟩
  · rintro ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩

/-- The core is where the disc coordinate vanishes. -/
theorem Knot.Tube.apply_mem_range_core_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Knot.Link (𝓡 3) M 1} (T : Knot.Tube L)
    {p : ℝ × ℂ} : T 0 p ∈ range (L 0) ↔ p.2 = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    rw [← T.core 0 s] at hs
    exact (T.injective (s := s) (t := p.1) hs).2.1.symm
  · intro h
    exact ⟨p.1, by rw [← T.core, ← h]⟩

namespace FloerAnalysis

open Knot.Tube

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}

/-- A dual tube of the tube `T` in `X`: the manifold `X'` with a tube and its identification
with `X` off the cores. -/
structure DualTube (X X' : BasedThreeManifold) {K : Knot.Link (𝓡 3) X.carrier 1}
    (T : Knot.Tube K) where
  /-- The dual knot. -/
  knot : Knot.Link (𝓡 3) X'.carrier 1
  /-- The tube of the dual knot. -/
  tube : Knot.Tube knot
  preservesOrientation : tube.PreservesOrientation X'.orientation
  /-- The identification, a bijection carrying core to core. -/
  toBase : X'.carrier ≃ X.carrier
  toBase_dualPolarMap : ∀ q, toBase (tube 0 (dualPolarMap q)) = T 0 (dualPolarMap (dualTurn q))
  toBase_mem_core_iff : ∀ y, toBase y ∈ range (K 0) ↔ y ∈ range (knot 0)
  contMDiffAt_toBase : ∀ y, y ∉ range (knot 0) → ContMDiffAt (𝓡 3) (𝓡 3) ∞ toBase y
  preservesAt_toBase : ∀ y, y ∉ range (knot 0) →
    X'.orientation.PreservesAt X.orientation toBase y
  toBase_basepoint : toBase X'.basepoint = X.basepoint

namespace DualTube

variable {T : Knot.Tube K} (D : DualTube X X' T)

/-- The identification backwards in polar coordinates. -/
theorem toBase_symm_dualPolarMap (q : ℝ × ℂ) :
    D.toBase.symm (T 0 (dualPolarMap q)) = D.tube 0 (dualPolarMap (dualTurn.symm q)) := by
  rw [Equiv.symm_apply_eq, D.toBase_dualPolarMap, ContinuousLinearEquiv.apply_symm_apply]

/-- Corresponding points lie in the tubes at the same radius. -/
theorem exists_norm_eq_iff (y : X'.carrier) (r : ℝ) :
    (∃ p, ‖p.2‖ = r ∧ D.tube 0 p = y) ↔ ∃ p, ‖p.2‖ = r ∧ T 0 p = D.toBase y := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    by_cases hp : p.2 = 0
    · obtain ⟨t, ht⟩ := (D.toBase_mem_core_iff _).2 (D.tube.apply_mem_range_core_iff.2 hp)
      exact ⟨(t, 0), by simp [hp], (T.core 0 t).trans ht⟩
    · obtain ⟨q, rfl⟩ : ∃ q, dualPolarMap q = p := ⟨_, dualPolarMap_log hp⟩
      exact ⟨_, norm_snd_dualPolarMap_dualTurn q, (D.toBase_dualPolarMap q).symm⟩
  · rintro ⟨p, rfl, hp'⟩
    by_cases hp : p.2 = 0
    · obtain ⟨t, ht⟩ := (D.toBase_mem_core_iff y).1 (hp' ▸ T.apply_mem_range_core_iff.2 hp)
      exact ⟨(t, 0), by simp [hp], (D.tube.core 0 t).trans ht⟩
    · obtain ⟨q, rfl⟩ : ∃ q, dualPolarMap q = p := ⟨_, dualPolarMap_log hp⟩
      refine ⟨dualPolarMap (dualTurn.symm q), ?_, ?_⟩
      · rw [← norm_snd_dualPolarMap_dualTurn (dualTurn.symm q),
          ContinuousLinearEquiv.apply_symm_apply]
      · rw [← D.toBase_symm_dualPolarMap, hp', Equiv.symm_apply_apply]

/-- The identification carries the tube onto the tube. -/
theorem toBase_mem_range_iff (y : X'.carrier) :
    D.toBase y ∈ range (T 0) ↔ y ∈ range (D.tube 0) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨p', -, hp'⟩ := (D.exists_norm_eq_iff y _).2 ⟨p, rfl, hp⟩
    exact ⟨p', hp'⟩
  · rintro ⟨p, hp⟩
    obtain ⟨p', -, hp'⟩ := (D.exists_norm_eq_iff y _).1 ⟨p, rfl, hp⟩
    exact ⟨p', hp'⟩

/-- The identification carries the closed solid torus onto the closed solid torus. -/
theorem toBase_mem_closedTube_iff (y : X'.carrier) :
    D.toBase y ∈ T.closedTube ↔ y ∈ D.tube.closedTube := by
  rw [Knot.Tube.mem_closedTube_iff_one, Knot.Tube.mem_closedTube_iff_one]
  constructor
  · rintro ⟨p, hle, hp⟩
    obtain ⟨p', hn, hp'⟩ := (D.exists_norm_eq_iff y _).2 ⟨p, rfl, hp⟩
    exact ⟨p', hn ▸ hle, hp'⟩
  · rintro ⟨p, hle, hp⟩
    obtain ⟨p', hn, hp'⟩ := (D.exists_norm_eq_iff y _).1 ⟨p, rfl, hp⟩
    exact ⟨p', hn ▸ hle, hp'⟩

/-- If the base point of `X` is off the closed solid torus, so is that of `X'`. -/
theorem basepoint_notMem (D : DualTube X X' T) (h : X.basepoint ∉ T.closedTube) :
    X'.basepoint ∉ D.tube.closedTube := by
  rwa [← D.toBase_mem_closedTube_iff, D.toBase_basepoint]

/-- The identification is a local diffeomorphism off the core. -/
theorem isLocalDiffeomorphAt_toBase {y : X'.carrier} (hy : y ∉ range (D.knot 0)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D.toBase y :=
  (D.preservesAt_toBase y hy).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
    ((Knot.Tube.isOpen_compl_range D.knot 0).mem_nhds hy |> fun h =>
      Filter.mem_of_superset h fun z hz => D.contMDiffAt_toBase z hz)

/-- The inverse of a bijection is smooth where it is inverse to a local diffeomorphism. -/
theorem contMDiffAt_symm_of_isLocalDiffeomorphAt {Y Y' : BasedThreeManifold}
    {j : Y'.carrier ≃ Y.carrier} {x : Y.carrier}
    (h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j (j.symm x)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ j.symm x := by
  have h1 := h.localInverse_contMDiffAt
  rw [j.apply_symm_apply] at h1
  refine h1.congr_of_eventuallyEq ?_
  have h2 := h.localInverse_eventuallyEq_right
  rw [j.apply_symm_apply] at h2
  filter_upwards [h2] with z hz
  rw [Equiv.symm_apply_eq]
  exact hz.symm

/-- After two dual tubes the first tube is a dual tube of the second. -/
def last {X₀ X₁ : BasedThreeManifold} (hT : T.PreservesOrientation X.orientation)
    (D₀ : DualTube X X₀ T) (D₁ : DualTube X₀ X₁ D₀.tube) : DualTube X₁ X D₁.tube where
  knot := K
  tube := T
  preservesOrientation := hT
  toBase := (D₁.toBase.trans D₀.toBase).symm
  toBase_dualPolarMap q := by
    rw [Equiv.symm_apply_eq, Equiv.trans_apply, D₁.toBase_dualPolarMap, D₀.toBase_dualPolarMap,
      dualTurn_cube]
  toBase_mem_core_iff x := by
    rw [← D₁.toBase_mem_core_iff, ← D₀.toBase_mem_core_iff, ← Equiv.trans_apply,
      Equiv.apply_symm_apply]
  contMDiffAt_toBase x hx := by
    set j := D₁.toBase.trans D₀.toBase with hj
    obtain ⟨hy₁, hy₀⟩ : j.symm x ∉ range (D₁.knot 0) ∧ D₁.toBase (j.symm x) ∉ range (D₀.knot 0) := by
      rw [← D₁.toBase_mem_core_iff, ← D₀.toBase_mem_core_iff, ← Equiv.trans_apply, ← hj,
        j.apply_symm_apply]
      exact ⟨hx, hx⟩
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j (j.symm x) :=
      IsLocalDiffeomorphAt.comp _ _ (D₁.isLocalDiffeomorphAt_toBase hy₁)
        (D₀.isLocalDiffeomorphAt_toBase hy₀)
    exact contMDiffAt_symm_of_isLocalDiffeomorphAt hl
  preservesAt_toBase x hx := by
    set j := D₁.toBase.trans D₀.toBase with hj
    obtain ⟨hy₁, hy₀⟩ : j.symm x ∉ range (D₁.knot 0) ∧ D₁.toBase (j.symm x) ∉ range (D₀.knot 0) := by
      rw [← D₁.toBase_mem_core_iff, ← D₀.toBase_mem_core_iff, ← Equiv.trans_apply, ← hj,
        j.apply_symm_apply]
      exact ⟨hx, hx⟩
    have hd₁ := (D₁.isLocalDiffeomorphAt_toBase hy₁).mdifferentiableAt (by simp)
    have hd₀ := (D₀.isLocalDiffeomorphAt_toBase hy₀).mdifferentiableAt (by simp)
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j (j.symm x) :=
      IsLocalDiffeomorphAt.comp _ _ (D₁.isLocalDiffeomorphAt_toBase hy₁)
        (D₀.isLocalDiffeomorphAt_toBase hy₀)
    have hsm : MDifferentiableAt (𝓡 3) (𝓡 3) j.symm x :=
      (contMDiffAt_symm_of_isLocalDiffeomorphAt hl).mdifferentiableAt (by simp)
    refine Manifold.Orientation.PreservesAt.of_comp_left
      ((D₀.preservesAt_toBase _ hy₀).comp (D₁.preservesAt_toBase _ hy₁) hd₀ hd₁) ?_
      (hd₀.comp _ hd₁) hsm
    refine (Manifold.Orientation.preservesAt_id X.orientation x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => ?_)
    exact (j.apply_symm_apply z).symm
  toBase_basepoint := by
    rw [Equiv.symm_apply_eq, Equiv.trans_apply, D₁.toBase_basepoint, D₀.toBase_basepoint]

end DualTube

end FloerAnalysis

end
