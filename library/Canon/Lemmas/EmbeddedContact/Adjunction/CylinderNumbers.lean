/-
The numbers of the cylinders over orbits.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernNumber
import Canon.Lemmas.EmbeddedContact.Index.IntersectionExists
import Canon.Lemmas.EmbeddedContact.Index.Pieces

/-!
# The numbers of cylinders over orbits

## Main results

* `EmbeddedContact.HasRelativeIntersection.eq_zero`: the relative intersection number of two
  cylinders is zero.
* `EmbeddedContact.HasRelativeChernNumber.eq_zero`: the relative Chern number of a cylinder is zero.
-/

open Filter Manifold3 Set Topology
open BorderedFloer.Strips.Adjunction (hasOrder_const)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M} {C C' : Set M}

/-- The relative intersection number of two cylinders over orbits is zero. -/
theorem HasRelativeIntersection.eq_zero [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {q : ℤ}
    (h : HasRelativeIntersection α ψ u v q) (hC : C ∈ reebOrbits α) (hC' : C' ∈ reebOrbits α)
    (hψ : IsFrameOn α ψ C') (hu : u.image = univ ×ˢ C) (hv : v.image = univ ×ˢ C') : q = 0 := by
  obtain ⟨hu', hv', P, hP, hP0, hPd, hev⟩ := h
  have hM : IsMotion P ψ := ⟨hP, hP0, hPd⟩
  obtain ⟨σ, D, hD⟩ := hu'.exists_ends hα
  obtain ⟨σ', D', hD'⟩ := hv'.exists_ends hα
  obtain ⟨hu1, hu2, hu3, hus, -⟩ := id hu'
  obtain ⟨hv1, hv2, hv3, hvs, -⟩ := id hv'
  have hoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, ∀ x ∈ D' p',
      P ε x ∉ D p :=
    (Finset.eventually_all _).2 fun p hp => (Finset.eventually_all _).2 fun p' hp' =>
      hM.eventually_notMem hα (hD p hp).2.1 (hD' p' hp').2.1 (hD' p' hp').2.2
  obtain ⟨ε, ⟨g, S, hg, hS, hS0, hq⟩, hε, h1⟩ :=
    (hev.and (hoff.and (hM.eventually_notMem hα hC hC' hψ))).exists
  have hPs : Continuous (P ε) :=
    (hP.comp (contMDiff_const.prodMk contMDiff_id) : ContMDiff (𝓡 3) (𝓡 3) ∞ (P ε)).continuous
  have h2 := hg.hasIntersectionNumber (fun p hp => (hD p hp).1) (fun p hp => (hD' p hp).1) hus
    hPs (fun p hp p' hp' _ => hε p hp p' hp') hS hS0
  rw [← hq]
  refine h2.unique hα he (u.isOpen_interior.prod v.isOpen_interior)
    ((hus.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
      ((continuousOn_moved hvs.continuousOn hPs).comp continuousOn_snd fun r hr => hr.2))
    (hasIntersectionNumber_zero fun r hr h3 => ?_)
  have h4 : u.map r.1 ∈ univ ×ˢ C := hu ▸ mem_image_of_mem u.map hr.1
  have h5 : v.map r.2 ∈ univ ×ˢ C' := hv ▸ mem_image_of_mem v.map hr.2
  have h6 : (u.map r.1).2 = P ε (v.map r.2).2 := congrArg Prod.snd h3
  exact h1 _ h5.2 (h6 ▸ h4.2)

/-- The relative Chern number of the cylinder over an orbit is zero. -/
theorem HasRelativeChernNumber.eq_zero (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {c : ℤ} (hc : HasRelativeChernNumber α ψ u c)
    (hC : IsFrameOn α ψ C) (hu : u.image = univ ×ˢ C) : c = 0 := by
  have := hc.1.2.2.1
  have h1 : ∀ z ∈ u.interior, (u.map z).2 ∈ C := fun z hz =>
    (hu ▸ mem_image_of_mem u.map hz : u.map z ∈ univ ×ˢ C).2
  have h2 := hc.eq_sum hα hJ (s := fun z => ψ (u.map z).2) (Z := ∅) (n := 0) (by simp)
    ((hψ.continuous.comp_continuousOn (hc.1.2.2.2.1.continuousOn.snd)).mono sdiff_subset)
    (fun z _ => hψα _) (fun z hz => (hC _ (h1 z hz.1)).2) (by simp) fun p hp => ?_
  · simpa using h2
  · refine (hasOrder_const one_ne_zero _).congr ((tendsto_chartAt_symm p).eventually
      (p := fun z => frameCoord α J ψ (u.map z).2 (ψ (u.map z).2) = 1) ?_)
    filter_upwards [nhdsNE_le_cofinite p u.punctures.finite_toSet.compl_mem_cofinite] with z hz
    have h3 := hC _ (h1 z hz)
    exact (mul_eq_left₀ (frameCoord_ne_zero hα hJ h3 h3.1 h3.2)).1
      (frameCoord_mul hα hJ h3 h3 h3.1).symm

end EmbeddedContact
