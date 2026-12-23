import Canon.Lemmas.ComplementaryLemmas.BundlePowers.TensorData
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Exterior powers of complex vector bundles

The exterior powers of the fibres of a complex vector bundle are the fibres of a vector bundle for
which the exterior product of vectors is continuous.

## Main definitions

* `ComplementaryLemmas.BundlePowers.exteriorBundle k ξ`: the `k`-th exterior power of the bundle `ξ`.
-/

noncomputable section

open Bundle Topology TensorProduct Supplements.AlgebraClasses ComplexVectorBundle

namespace ComplementaryLemmas.BundlePowers

/-- A multilinear map on a complex space of finite dimension is continuous. -/
theorem continuous_multilinear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}
    (f : MultilinearMap ℂ (fun _ : Fin k => E) F) : Continuous f := by
  set b := Module.finBasis ℂ E
  have h : ⇑f = fun u => ∑ r : Fin k → Fin (Module.finrank ℂ E),
      (∏ i, b.repr (u i) (r i)) • f fun i => b (r i) := by
    funext u
    conv_lhs => rw [show u = fun i => ∑ j, b.repr (u i) j • b j from
      funext fun i => (b.sum_repr (u i)).symm]
    rw [f.map_sum]
    exact Finset.sum_congr rfl fun r _ => f.map_smul_univ _ _
  rw [h]
  exact continuous_finsetSum _ fun r _ => (continuous_finsetProd _ fun i _ =>
    (b.coord (r i)).continuous_of_finiteDimensional.comp
      (continuous_apply (A := fun _ : Fin k => E) i)).smul continuous_const

variable {X : Type} [TopologicalSpace X] {ξ η : ComplexVectorBundle X} (k : ℕ)

section Charts

variable (c : LocalChart ξ)

/-- The coordinates of the exterior power of a coordinate space. -/
def powerBasis (n : ℕ) : ⋀[ℂ]^k (Fin n → ℂ) ≃ₗ[ℂ]
    (Fin (Module.finrank ℂ (⋀[ℂ]^k (Fin n → ℂ))) → ℂ) :=
  (Module.finBasis ℂ _).equivFun

/-- The coordinates of the exterior power of a fibre. -/
def powerCoord (x : X) : ⋀[ℂ]^k (ξ.E x) →ₗ[ℂ]
    (Fin (Module.finrank ℂ (⋀[ℂ]^k (Fin c.rank → ℂ))) → ℂ) :=
  (powerBasis k c.rank).toLinearMap ∘ₗ exteriorPower.map k (c.coord x)

/-- The vector of an exterior power with given coordinates. -/
def powerVec (x : X) : (Fin (Module.finrank ℂ (⋀[ℂ]^k (Fin c.rank → ℂ))) → ℂ) →ₗ[ℂ]
    ⋀[ℂ]^k (ξ.E x) :=
  exteriorPower.map k (c.vec x) ∘ₗ (powerBasis k c.rank).symm.toLinearMap

/-- Over the domain of a chart, the coordinates determine the vectors of an exterior power. -/
theorem powerVec_powerCoord {x : X} (hx : x ∈ c.dom) (v : ⋀[ℂ]^k (ξ.E x)) :
    powerVec k c x (powerCoord k c x v) = v := by
  have h : exteriorPower.map k (c.vec x) ∘ₗ exteriorPower.map k (c.coord x) = .id := by
    rw [← exteriorPower.map_comp, show c.vec x ∘ₗ c.coord x = .id from
      LinearMap.ext (c.vec_coord x hx), exteriorPower.map_id]
  simpa [powerVec, powerCoord] using LinearMap.congr_fun h v

/-- Over the domain of a chart, all coordinates occur. -/
theorem powerCoord_powerVec {x : X} (hx : x ∈ c.dom) (v) :
    powerCoord k c x (powerVec k c x v) = v := by
  have h : exteriorPower.map k (c.coord x) ∘ₗ exteriorPower.map k (c.vec x) = .id := by
    rw [← exteriorPower.map_comp, show c.coord x ∘ₗ c.vec x = .id from
      LinearMap.ext (c.coord_vec x hx), exteriorPower.map_id]
  have h' := LinearMap.congr_fun h ((powerBasis k c.rank).symm v)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h'
  simp [powerVec, powerCoord, h']

/-- The coordinates of an exterior product of continuous vectors are continuous. -/
theorem continuousAt_powerCoord {x : X} (hx : x ∈ c.dom) {s : Fin k → ∀ y, ξ.E y}
    (hs : ∀ i, IsSectionAt ξ x (s i)) :
    ContinuousAt (fun y => powerCoord k c y (exteriorPower.ιMulti ℂ k fun i => s i y)) x := by
  have h := (continuous_multilinear ((powerBasis k c.rank).toLinearMap.compAlternatingMap
    (exteriorPower.ιMulti ℂ k)).toMultilinearMap).continuousAt.comp
      (f := fun y i => c.coord y (s i y))
      (continuousAt_pi.2 fun i => (IsSectionAt.iff_coord c hx).1 (hs i))
  refine h.congr (.of_forall fun y => ?_)
  simp [powerCoord, exteriorPower.map_apply_ιMulti, Function.comp_def]

/-- The changes of coordinates are continuous. -/
theorem continuousAt_powerVec (d : LocalChart ξ) {x : X} (hc : x ∈ c.dom) (hd : x ∈ d.dom) (w) :
    ContinuousAt (fun y => powerCoord k d y (powerVec k c y w)) x := by
  have hw : (powerBasis k c.rank).symm w ∈ Submodule.span ℂ
      (Set.range (exteriorPower.ιMulti ℂ k)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  suffices h : ∀ u ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ k)), ContinuousAt
      (fun y => powerCoord k d y (exteriorPower.map k (c.vec y) u)) x from h _ hw
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, rfl⟩ := hu
    simp only [exteriorPower.map_apply_ιMulti]
    exact continuousAt_powerCoord k d hd (s := fun i y => c.vec y (v i)) fun i =>
      c.continuousAt_vec hc continuousAt_id continuousAt_const
  | zero => simpa only [map_zero] using continuousAt_const
  | add u v _ _ hu hv =>
    exact (hu.add hv).congr (.of_forall fun y => by simp only [Pi.add_apply, map_add])
  | smul a u _ hu =>
    exact (hu.const_smul a).congr (.of_forall fun y => by simp only [Pi.smul_apply, map_smul])

end Charts

/-- The exterior powers of the fibres of a bundle, with their local coordinates. -/
def powerFamily (ξ : ComplexVectorBundle X) : ChartedFamily fun x => ⋀[ℂ]^k (ξ.E x) where
  dom i := (exists_localChart ξ i).choose.dom
  rank _ := _
  coord i := powerCoord k (exists_localChart ξ i).choose
  vec i := powerVec k (exists_localChart ξ i).choose
  isOpen_dom _ := LocalChart.isOpen_dom _
  mem_dom i := (exists_localChart ξ i).choose_spec
  vec_coord _ _ hy := powerVec_powerCoord k _ hy
  coord_vec _ _ hy := powerCoord_powerVec k _ hy
  continuousAt_change _ _ w _ hy := continuousAt_powerVec k _ _ hy.1 hy.2 w

/-- **The `k`-th exterior power of a bundle**, with the exterior powers of the fibres as fibres. -/
abbrev exteriorBundle (ξ : ComplexVectorBundle X) : ComplexVectorBundle X :=
  (powerFamily k ξ).toBundle

variable {k}

/-- The exterior product of continuous sections. -/
theorem isSectionAt_ιMulti {x : X} {s : Fin k → ∀ y, ξ.E y} (hs : ∀ i, IsSectionAt ξ x (s i)) :
    IsSectionAt (exteriorBundle k ξ) x fun y => exteriorPower.ιMulti ℂ k fun i => s i y :=
  (IsSectionAt.iff_coord ((powerFamily k ξ).localChart x) ((powerFamily k ξ).mem_dom x)).2
    (continuousAt_powerCoord k _ ((powerFamily k ξ).mem_dom x) hs)

end ComplementaryLemmas.BundlePowers
