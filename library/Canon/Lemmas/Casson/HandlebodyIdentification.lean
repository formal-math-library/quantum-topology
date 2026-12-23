/-
Identifications of a handlebody in an oriented manifold with the standard one that keep the
orientation.
-/
import Canon.Lemmas.Casson.ChartTransition
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.Manifold3.HandlebodyInteriorConnected
import Mathlib.Analysis.Complex.Isometry

/-!
# Orientation-compatible identifications of a handlebody

A homeomorphism of the first piece of a Heegaard splitting with the standard handlebody has one
local sign on the open handlebody, which is connected.  If this sign is `-1`, the identification
is followed by complex conjugation of the disc with holes, which carries the standard handlebody
to itself and reverses the orientation of space.

## Main results

* `Manifold3.IsHeegaardSplitting.exists_positive_identification`: the first piece has an
  identification with the standard handlebody that carries the surface to the frontier and has
  local sign `1` at every point of the open handlebody.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate

namespace Manifold3

/-- Conjugation of the plane factor carries the standard handlebody to itself. -/
theorem conj_mem_handlebody_iff (g : ℕ) (q : ℂ × ℝ) :
    (conj q.1, q.2) ∈ handlebody g ↔ q ∈ handlebody g := by
  have e : ∀ k : ℕ, ‖conj q.1 - k‖ = ‖q.1 - k‖ := fun k => by
    rw [← Complex.norm_conj (q.1 - k), map_sub, map_natCast]
  simp only [handlebody, discWithHoles, mem_prod, mem_ofPred_eq, Complex.norm_conj, e]

/-- Conjugation of the plane factor, as a linear automorphism of space in the coordinates of
`Casson.planeSplit`. -/
def planeConj : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Casson.planeSplit.trans
    (Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))).trans Casson.planeSplit.symm

/-- The value of the conjugation, in the coordinates of `Casson.planeSplit`. -/
theorem planeSplit_planeConj (y : EuclideanSpace ℝ (Fin 3)) :
    Casson.planeSplit (planeConj y) =
      (conj (Casson.planeSplit y).1, (Casson.planeSplit y).2) := by
  simp [planeConj]

/-- Conjugation of the plane factor reverses the orientation of space. -/
theorem det_planeConj_neg : LinearMap.det planeConj.toLinearEquiv.toLinearMap < 0 := by
  have h : planeConj.toLinearEquiv.toLinearMap =
      Casson.planeSplit.toLinearEquiv.symm.toLinearMap ∘ₗ
        (LinearMap.prodMap Complex.conjAe.toLinearMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) ∘ₗ
          Casson.planeSplit.toLinearEquiv.toLinearMap) :=
    LinearMap.ext fun y => rfl
  have hc := LinearMap.det_conj
    (LinearMap.prodMap Complex.conjAe.toLinearMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    Casson.planeSplit.toLinearEquiv.symm
  rw [LinearEquiv.symm_symm] at hc
  rw [h, hc, LinearMap.det_prodMap, Complex.det_conjAe, LinearMap.det_id]
  norm_num

namespace IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {g : ℕ} {H₁ H₂ : Set M}

/-- The first piece of a Heegaard splitting of an oriented manifold has a homeomorphism with the
standard handlebody that carries the surface to the frontier and, read backwards from space, has
local sign `1` at every point of the open handlebody. -/
theorem exists_positive_identification (h : IsHeegaardSplitting g H₁ H₂)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (e : H₁ ≃ₜ handlebody g) (f : EuclideanSpace ℝ (Fin 3) → M),
      (∀ x : H₁, (x : M) ∈ H₂ ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g)) ∧
      (∀ y (hy : Casson.planeSplit y ∈ handlebody g), f y = e.symm ⟨_, hy⟩) ∧
      ∀ y, Casson.planeSplit y ∈ interior (handlebody g) → o.HasLocalSign f y 1 := by
  classical
  obtain ⟨e, he⟩ := h.exists_homeomorph_fst
  obtain ⟨x₀, hx₀⟩ := h.inter_nonempty
  let f : EuclideanSpace ℝ (Fin 3) → M := fun y =>
    if hy : Casson.planeSplit y ∈ handlebody g then (e.symm ⟨_, hy⟩ : M) else x₀
  have hf : ∀ y (hy : Casson.planeSplit y ∈ handlebody g), f y = e.symm ⟨_, hy⟩ :=
    fun y hy => dif_pos hy
  set V := Casson.planeSplit ⁻¹' interior (handlebody g) with hV
  have hVo : IsOpen V := isOpen_interior.preimage Casson.planeSplit.continuous
  have hVs : ∀ y ∈ V, Casson.planeSplit y ∈ handlebody g := fun y hy => interior_subset hy
  have hVc : IsPreconnected V := by
    rw [hV, ← ContinuousLinearEquiv.image_symm_eq_preimage]
    exact (isPreconnected_interior_handlebody g).image _
      Casson.planeSplit.symm.continuous.continuousOn
  have hc : ContinuousOn f V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : V.domRestrict f = fun y : V => (e.symm ⟨_, hVs y y.2⟩ : M) :=
      funext fun y => hf y (hVs y y.2)
    rw [this]
    exact continuous_subtype_val.comp (e.symm.continuous.comp
      ((Casson.planeSplit.continuous.comp continuous_subtype_val).subtype_mk _))
  have hi : InjOn f V := fun y hy z hz hyz => by
    rw [hf y (hVs y hy), hf z (hVs z hz)] at hyz
    exact Casson.planeSplit.injective (congrArg Subtype.val (e.symm.injective (Subtype.ext hyz)))
  obtain ⟨q, hq⟩ := interior_handlebody_nonempty g
  have hy₀ : Casson.planeSplit.symm q ∈ V := by simpa [hV] using hq
  obtain ⟨s, hs⟩ :=
    Manifold.Orientation.exists_hasLocalSign (by norm_num) o hVo hc hi hy₀
  have hall : ∀ y ∈ V, o.HasLocalSign f y s := fun y hy =>
    hs.of_isPreconnected (by norm_num) hVo hc hi hVc subset_rfl hy₀ hy
  rcases hs.eq_one_or_neg_one with rfl | rfl
  · exact ⟨e, f, he, hf, hall⟩
  -- conjugate the plane factor
  let c : (ℂ × ℝ) ≃ₜ ℂ × ℝ :=
    (Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toHomeomorph
  have hcap : ∀ q, c q = (conj q.1, q.2) := fun q => rfl
  have hcm : c ⁻¹' handlebody g = handlebody g :=
    Set.ext fun q => conj_mem_handlebody_iff g q
  let cH : handlebody g ≃ₜ handlebody g :=
    c.subtype fun q => by rw [← mem_preimage, hcm]
  refine ⟨e.trans cH, fun y => f (planeConj y), fun x => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · refine (he x).trans ?_
    show _ ↔ (e x : ℂ × ℝ) ∈ c ⁻¹' frontier (handlebody g)
    rw [c.preimage_frontier, hcm]
  · have hy' : Casson.planeSplit (planeConj y) ∈ handlebody g := by
      rw [planeSplit_planeConj]; exact (conj_mem_handlebody_iff g _).2 hy
    show f (planeConj y) = _
    rw [hf _ hy']
    refine congrArg (fun z => ((e.symm z : H₁) : M)) (Subtype.ext ?_)
    show Casson.planeSplit (planeConj y) = c.symm (Casson.planeSplit y)
    rw [Homeomorph.eq_symm_apply, planeSplit_planeConj, hcap]
    simp
  · have hyV : planeConj y ∈ V := by
      show Casson.planeSplit (planeConj y) ∈ interior (handlebody g)
      rw [planeSplit_planeConj, ← hcap, ← mem_preimage, c.preimage_interior, hcm]
      exact hy
    have hsign : o.HasLocalSign f (planeConj y + 0) (-1) := by rw [add_zero]; exact hall _ hyV
    simpa using hsign.comp_linear_add planeConj 0 (Or.inr ⟨rfl, det_planeConj_neg⟩)

end IsHeegaardSplitting

end Manifold3

end
