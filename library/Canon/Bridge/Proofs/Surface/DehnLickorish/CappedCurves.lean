/-
Curves off the cut curve, read on the capped surface.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap

/-!
# Curves of the capped surface

A curve missing the cut curve gives a curve of the capped surface, and transversality and the
common points are kept.

* `Canon.SimpleClosedCurve.CutAndCap.exists_curve_toFun`: the image curve;
* `Canon.SimpleClosedCurve.CutAndCap.isTransverse_toFun`: transversality.
-/

noncomputable section

open Set Function
open scoped Topology ContDiff Manifold

namespace Canon.SimpleClosedCurve.CutAndCap

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}
  {c : γ.CutAndCap}

/-- The differential of the map to the capped surface is bijective off the curve. -/
theorem bijective_differential_toFun {x : S.carrier} (hx : x ∉ γ.range) :
    Bijective (mfderiv (𝓡 2) (𝓡 2) c.toFun x) := by
  have ht := (contMDiffAt_toFun (c := c) hx).mdifferentiableAt (by simp)
  have hid : mfderiv (𝓡 2) (𝓡 2) (c.invFun ∘ c.toFun) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    have hev : c.invFun ∘ c.toFun =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hx)
        fun z hz => c.leftInvOn hz
    exact hev.mfderiv_eq.trans mfderiv_id
  rw [mfderiv_comp x ((contMDiffAt_invFun (c.mapsTo_toFun hx)).mdifferentiableAt (by simp)) ht]
    at hid
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) c.toFun x
  have hinj : Injective A := LeftInverse.injective
    (g := fun w => mfderiv (𝓡 2) (𝓡 2) c.invFun (c.toFun x) w) fun v =>
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) hid
  exact ⟨hinj, LinearMap.surjective_of_injective (f := A.toLinearMap) hinj⟩

/-- The velocity of the image of a curve. -/
theorem velocity_toFun {δ : SimpleClosedCurve (𝓡 2) S.carrier}
    {δ' : SimpleClosedCurve (𝓡 2) c.surface.carrier} (hoff : δ.range ⊆ γ.rangeᶜ)
    (h : ∀ t, δ' t = c.toFun (δ t)) (t : ℝ) :
    δ'.velocity t = mfderiv (𝓡 2) (𝓡 2) c.toFun (δ t) (δ.velocity t) := by
  have e : δ'.toFun = c.toFun ∘ δ.toFun := funext h
  rw [velocity, velocity, e, mfderiv_comp t
    ((contMDiffAt_toFun (c := c) (hoff ⟨t, rfl⟩)).mdifferentiableAt (by simp))
    (δ.contMDiff_toFun.mdifferentiableAt (by simp))]
  rfl

variable (c) in
/-- A curve missing the cut curve, on the capped surface. -/
theorem exists_curve_toFun (δ : SimpleClosedCurve (𝓡 2) S.carrier)
    (hoff : δ.range ⊆ γ.rangeᶜ) :
    ∃ δ' : SimpleClosedCurve (𝓡 2) c.surface.carrier,
      (∀ t, δ' t = c.toFun (δ t)) ∧ δ'.range = c.toFun '' δ.range := by
  refine ⟨⟨c.toFun ∘ δ.toFun,
    fun t => (contMDiffAt_toFun (hoff ⟨t, rfl⟩)).comp t δ.contMDiff_toFun.contMDiffAt,
    fun t => congrArg c.toFun (δ.periodic t),
    fun s t h => δ.injective_mod s t (c.leftInvOn.injOn (hoff ⟨s, rfl⟩) (hoff ⟨t, rfl⟩) h),
    fun t h => ?_⟩, fun t => rfl, range_comp c.toFun δ.toFun⟩
  rw [mfderiv_comp t ((contMDiffAt_toFun (c := c) (hoff ⟨t, rfl⟩)).mdifferentiableAt (by simp))
    (δ.contMDiff_toFun.mdifferentiableAt (by simp))] at h
  exact δ.immersion t ((bijective_differential_toFun (c := c) (hoff ⟨t, rfl⟩)).1
    (h.trans (map_zero _).symm))

/-- Transversality is kept on the capped surface. -/
theorem isTransverse_toFun {δ ε : SimpleClosedCurve (𝓡 2) S.carrier}
    {δ' ε' : SimpleClosedCurve (𝓡 2) c.surface.carrier} (ht : δ.IsTransverse ε)
    (hδ : δ.range ⊆ γ.rangeᶜ) (hε : ε.range ⊆ γ.rangeᶜ) (h : ∀ t, δ' t = c.toFun (δ t))
    (h' : ∀ t, ε' t = c.toFun (ε t)) : δ'.IsTransverse ε' := by
  intro s t hst
  have he : δ s = ε t := c.leftInvOn.injOn (hδ ⟨s, rfl⟩) (hε ⟨t, rfl⟩) (by rw [← h, hst, h'])
  rw [velocity_toFun hδ h, velocity_toFun hε h', show ε t = δ s from he.symm]
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) c.toFun (δ s) with hD
  change Submodule.span ℝ {D (δ.velocity s), D (ε.velocity t)} = ⊤
  rw [← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image, ht s t he,
    Submodule.map_top]
  exact LinearMap.range_eq_top.2 (bijective_differential_toFun (c := c) (hδ ⟨s, rfl⟩)).2

/-- The common points of two curves missing the cut curve are kept on the capped surface. -/
theorem ncard_inter_image_toFun {A B : Set S.carrier} (hA : A ⊆ γ.rangeᶜ) (hB : B ⊆ γ.rangeᶜ) :
    (c.toFun '' A ∩ c.toFun '' B).ncard = (A ∩ B).ncard := by
  rw [← c.leftInvOn.injOn.image_inter hA hB,
    (c.leftInvOn.injOn.mono (inter_subset_left.trans hA)).ncard_image]

end Canon.SimpleClosedCurve.CutAndCap
