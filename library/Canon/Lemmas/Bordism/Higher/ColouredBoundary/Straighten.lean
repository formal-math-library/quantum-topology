/-
Manifolds with boundary on a hyperplane, straightened near the boundary.
-/
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.CollaredStructure
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.CollarMap

/-!
# Straightened manifolds with boundary

The preimages of manifolds with boundary on a hyperplane under a map that straightens them are
manifolds with boundary and a specified collar.

## Main definition and result

* `HigherBord.IsCollarMap.straighten`: the preimages.
* `HigherBord.IsCollarMap.mem_verticalSpace_iff`: their vertical tangent spaces.
-/

open Set Function Filter Topology
open CobordismProgram.LongManifold (finrank_verticalSpace mem_verticalSpace_of_tendsto)
open CobordismSingularities.Looping
open scoped ContDiff

noncomputable section

namespace HigherBord

variable {r n d l m : ℕ} {D : CutDomain d l} {S : Fin m → Set (Total (r + 1) d l)}
  {Ψ : Ambient (r + 1) d l → Ambient (r + 1) d l}

namespace IsCollarMap

/-- Points off the hyperplane go to such points. -/
theorem pos (h : IsCollarMap D S Ψ) {x : Total (r + 1) d l} (hx : x.2 ∈ D.base)
    (hx0 : 0 < x.1 0) : 0 < (imagePoint Ψ x).1 0 :=
  sign_eq_one_iff.1 ((h.sign x hx).trans (sign_pos hx0))

/-- Only points over the base go to such points. -/
theorem mem_base_of_mem (h : IsCollarMap D S Ψ) {x : Total (r + 1) d l}
    (hx : (imagePoint Ψ x).2 ∈ D.base) : x.2 ∈ D.base := by
  obtain ⟨K', hK', -, h1⟩ := h.exists_isCompact ‖x.1‖ _ (singleton_subset_iff.2 hx)
    isCompact_singleton
  exact hK' (h1 x le_rfl rfl)

/-- Along the hyperplane the vectors that point towards the half-space are sent to such vectors. -/
theorem sign_imageVec (h : IsCollarMap D S Ψ) {x : Total (r + 1) d l} (hx : x.2 ∈ D.base)
    (hx0 : x.1 0 = 0) (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    SignType.sign ((imageVec Ψ x v).1 0) = SignType.sign (v.1 0) := by
  -- the sign of the first coordinate along a line
  have h1 (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) : ∃ φ : ℝ → ℝ,
      HasDerivAt φ ((imageVec Ψ x v).1 0) 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), SignType.sign (φ t) = SignType.sign (t * v.1 0) := by
    let z (t : ℝ) : Total (r + 1) d l := (x.1 + t • v.1, x.2.1 + t • v.2, x.2.2)
    have hz : Continuous z := by fun_prop
    have hline : HasDerivAt (fun t : ℝ => x.toAmbient + t • (v.1, v.2, (0 : Fin (l + 1) → ℝ)))
        (v.1, v.2, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v.1, v.2, (0 : Fin (l + 1) → ℝ))).const_add
        x.toAmbient
    have h2 := (h.contDiff.differentiable (by simp) x.toAmbient).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline (by simp)
    refine ⟨_, hasDerivAt_pi.1 h2.fst 0, ?_⟩
    have h3 : z 0 = x := Total.toAmbient_injective (by simp [z, Total.toAmbient])
    filter_upwards [(D.isOpen_base.preimage (continuous_snd.comp hz)).mem_nhds
      (show (z 0).2 ∈ D.base from h3.symm ▸ hx)] with t ht
    have h4 := h.sign (z t) ht
    simp only [z, Pi.add_apply, Pi.smul_apply, hx0, zero_add, smul_eq_mul] at h4
    rw [← h4]
    simp [imagePoint, Total.toAmbient]
  have h2 (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) (hv : v.1 0 = 0) : (imageVec Ψ x v).1 0 = 0 := by
    obtain ⟨φ, hφ, hφs⟩ := h1 v
    refine hφ.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hφs] with t ht
    exact sign_eq_zero_iff.1 (ht.trans (by simp [hv]))
  obtain ⟨c, hc⟩ : ∃ c, (imageVec Ψ x (Pi.single 0 1, 0)).1 0 = c := ⟨_, rfl⟩
  have h3 (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) : (imageVec Ψ x v).1 0 = v.1 0 * c := by
    have h3 := h2 (v - v.1 0 • (Pi.single 0 1, 0)) (by simp)
    rw [map_sub, map_smul] at h3
    simp only [Prod.fst_sub, Pi.sub_apply, Prod.smul_fst, Pi.smul_apply, hc, smul_eq_mul] at h3
    exact sub_eq_zero.1 h3
  have h4 : 0 < c := by
    rcases lt_trichotomy c 0 with h4 | h4 | h4
    · obtain ⟨φ, hφ, hφs⟩ := h1 (Pi.single 0 1, 0)
      rw [hc] at hφ
      have h5 : φ 0 = 0 := sign_eq_zero_iff.1 (hφs.self_of_nhds.trans (by simp))
      have h6 := (eventually_nhdsWithin_sign_eq_of_deriv_neg (hφ.deriv.symm ▸ h4) h5).and hφs
      obtain ⟨t, ⟨h6, h7⟩, ht⟩ := ((h6.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
        self_mem_nhdsWithin).exists
      have h8 := h6.symm.trans h7
      rw [sign_neg (by simpa using ht), sign_pos (by simpa using ht)] at h8
      cases h8
    · obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (f := (imageVec Ψ x).toLinearMap)
        (imageVec_injective h.contDiff h.simplex (h.injective_fderiv x hx)) (Pi.single 0 1, 0)
      have h5 := (h3 v).symm.trans (congrArg (fun v => v.1 0) hv)
      simp [h4] at h5
    · exact h4
  rw [h3, sign_mul, sign_pos h4, mul_one]

/-- Off the hyperplane the preimages of the manifolds with boundary have equations. -/
theorem hasEquationAt_preimage (h : IsCollarMap D S Ψ) (hS : ∀ β, IsHalfFamily n D (S β))
    {β : Fin m} {x : Total (r + 1) d l} (hx : imagePoint Ψ x ∈ S β) (hx0 : 0 < x.1 0) :
    HasEquationAt n (D.dirs x.2) {x | 0 ≤ x.1 0 ∧ imagePoint Ψ x ∈ S β} x := by
  have hxI := h.mem_base_of_mem ((hS β).subset_base _ hx)
  refine (h.hasEquationAt hxI (M := S β) ?_ ((hS β).hasEquationAt hx (h.pos hxI hx0))).1
  have h1 : ∀ᶠ y in 𝓝 x, 0 < y.1 0 := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hx0
  filter_upwards [h1] with y hy
  exact and_iff_right hy.le

/-- The preimage of a manifold with boundary, as a manifold with boundary and a specified collar. -/
def straighten (h : IsCollarMap D S Ψ) (hS : ∀ β, IsHalfFamily n D (S β)) (β : Fin m) :
    CollaredFamily r n D where
  M := {x | 0 ≤ x.1 0 ∧ imagePoint Ψ x ∈ S β}
  subset_base x hx := h.mem_base_of_mem ((hS β).subset_base _ hx.2)
  nonneg x hx := hx.1
  exists_collar := ⟨1, one_pos, fun x hx hx1 a ha ha1 =>
    ⟨ha.trans_eq (update_self (0 : Fin (r + 1)) a x.1).symm, h.collar β x a hx.1 hx1 ha ha1 hx.2⟩⟩
  isClosed x hx hxI := by
    have h1 : IsClosed {x : Total (r + 1) d l | 0 ≤ x.1 0} :=
      isClosed_le continuous_const (by fun_prop)
    exact ⟨closure_minimal (fun _ hy => hy.1) h1 hx, (hS β).isClosed _ ((continuous_imagePoint
      h.contDiff).closure_preimage_subset _ (closure_mono (fun _ hy => hy.2) hx))
        (h.mem_base x hxI)⟩
  hasEquationAt _ hx hx0 := h.hasEquationAt_preimage hS hx.2 hx0

/-- The vertical tangent spaces of the preimages of the manifolds with boundary are the preimages of
the vertical tangent spaces. -/
theorem mem_verticalSpace_iff (h : IsCollarMap D S Ψ) (hS : ∀ β, IsHalfFamily n D (S β)) {β : Fin m}
    {x : Total (r + 1) d l} (hx : x ∈ (h.straighten hS β).M) {N : Set (Total (r + 1) d l)}
    (hN : IsHalfAt n D (S β) N (imagePoint Ψ x)) (a : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    a ∈ verticalSpace (h.straighten hS β).cylinder x ↔
      imageVec Ψ x a ∈ verticalSpace N (imagePoint Ψ x) := by
  set σ := h.straighten hS β
  have hinj {y : Total (r + 1) d l} (hy : y ∈ σ.M) : Injective (imageVec Ψ y) :=
    imageVec_injective h.contDiff h.simplex (h.injective_fderiv y (σ.subset_base y hy))
  -- off the hyperplane
  have h1 {y : Total (r + 1) d l} (hy : y ∈ σ.M) (hy0 : 0 < y.1 0) (a) :
      a ∈ verticalSpace σ.cylinder y ↔ imageVec Ψ y a ∈ verticalSpace (S β) (imagePoint Ψ y) := by
    have hyI := σ.subset_base y hy
    refine (h.hasEquationAt hyI ?_ ((hS β).hasEquationAt hy.2 (h.pos hyI hy0))).2
      ((σ.mem_cylinder_iff hy0.le).2 hy) a
    have h1 : ∀ᶠ z in 𝓝 y, 0 < z.1 0 := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hy0
    filter_upwards [h1] with z hz
    exact (σ.mem_cylinder_iff hz.le).trans (and_iff_right hz.le)
  have h2 : ∀ᶠ y in 𝓝 (imagePoint Ψ x), 0 < y.1 0 →
      verticalSpace (S β) y = verticalSpace N y := by
    filter_upwards [hN.eventually_iff.eventually_nhds] with y hy hy0
    rw [verticalSpace, verticalSpace, tangentSpace_image_congr]
    have h1 : ∀ᶠ z in 𝓝 y, 0 < z.1 0 := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hy0
    filter_upwards [hy, h1] with z hz hz0
    exact hz hz0.le
  rcases hx.1.lt_or_eq with hx0 | hx0
  · rw [h1 hx hx0, h2.self_of_nhds (h.pos (σ.subset_base x hx) hx0)]
  -- on the hyperplane, go to the limit along the collar
  obtain ⟨ε, hε, hcol⟩ := σ.exists_hasCollar
  have hxσ := (σ.mem_cylinder_iff hx0.le).2 hx
  have hxε := hx0.symm.trans_lt hε
  let y (t : ℝ) : Total (r + 1) d l := (update x.1 0 t, x.2)
  have hy : Continuous y := by
    have h3 : Continuous fun t : ℝ => update x.1 0 t := continuous_const.update 0 continuous_id
    exact h3.prodMk continuous_const
  have hy0 : y 0 = x := Prod.ext ((congrArg _ hx0).trans (update_eq_self ..)) rfl
  have hyΨ : Tendsto (fun t => imagePoint Ψ (y t)) (𝓝[>] 0) (𝓝 (imagePoint Ψ x)) :=
    (((continuous_imagePoint h.contDiff).comp hy).tendsto' 0 _
      (congrArg (imagePoint Ψ) hy0)).mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), imagePoint Ψ (y t) ∈ N ∧ y t ∈ σ.M ∧
      ∀ a, a ∈ verticalSpace σ.cylinder x ↔
        imageVec Ψ (y t) a ∈ verticalSpace N (imagePoint Ψ (y t)) := by
    filter_upwards [Ioo_mem_nhdsGT hε, hyΨ.eventually (h2.and hN.eventually_iff)] with t ht h4
    have h5 : (y t).1 0 = t := update_self (0 : Fin (r + 1)) t x.1
    have h6 := (σ.mem_cylinder_iff (ht.1.le.trans_eq h5.symm)).1 (hcol x hxσ hxε t ht.2)
    have h7 := h.pos (σ.subset_base _ h6) (ht.1.trans_eq h5.symm)
    refine ⟨(h4.2 h7.le).1 h6.2, h6, fun a => ?_⟩
    rw [← h4.1 h7, ← h1 h6 (ht.1.trans_eq h5.symm), σ.verticalSpace_update hcol hxσ hxε ht.2]
  have h4 : verticalSpace σ.cylinder x ≤
      (verticalSpace N (imagePoint Ψ x)).comap (imageVec Ψ x).toLinearMap := fun a ha =>
    mem_verticalSpace_of_tendsto hN.isSubmersed hN.mem hyΨ (h3.mono fun t ht => ht.1)
      (h3.mono fun t ht => (ht.2.2 a).1 ha)
      ((((continuous_imageVec h.contDiff).comp hy).clm_apply continuous_const).tendsto' 0 _
        (by simp [hy0]) |>.mono_left nhdsWithin_le_nhds)
  have hfin {y} (hy : y ∈ σ.M) (W : Submodule ℝ ((Fin (r + 1) → ℝ) × (Fin d → ℝ))) :
      Module.finrank ℝ (W.comap (imageVec Ψ y).toLinearMap) = Module.finrank ℝ W :=
    (LinearEquiv.ofSubmodule' (LinearEquiv.ofInjectiveEndo _ (hinj hy)) W).finrank_eq
  obtain ⟨t, h5, h6, h7⟩ := h3.exists
  exact SetLike.ext_iff.1 (Submodule.eq_of_le_of_finrank_eq h4 (by
    rw [hfin hx, finrank_verticalSpace hN.isSubmersed hN.mem, show verticalSpace σ.cylinder x =
      (verticalSpace N (imagePoint Ψ (y t))).comap (imageVec Ψ (y t)).toLinearMap from
        Submodule.ext h7, hfin h6, finrank_verticalSpace hN.isSubmersed h5])) a

end IsCollarMap

end HigherBord

end
