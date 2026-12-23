/-
Holomorphic curves with a common piece have the same image.
-/
import Canon.Lemmas.EmbeddedContact.Local.Image

/-!
# Holomorphic curves with a common piece

A holomorphic curve in a symplectisation with a piece in the image of another one lies there, since
near each point over which the other curve is immersed it stays in the image or leaves it.  If both
are somewhere injective, the images are equal.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.image_eq_of_eventually`
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Parametrisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {u v : Parametrisation M} {z : u.Domain} [T2Space M]

namespace IsTamedCurve

variable (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X) (hv : v.IsTamedCurve α X)
  (hz : z ∈ u.interior)
include hX hu hv hz

/-- Near a point a curve takes the values of isolated points of another one only there. -/
theorem eventually_forall_map_ne_map {Z : Set v.Domain}
    (hZ : ∀ w ∈ v.interior, ∀ᶠ y in 𝓝[≠] w, y ∉ Z) :
    ∀ᶠ y in 𝓝[≠] z, ∀ c ∈ Z, c ∈ v.interior → u.map y ≠ v.map c := by
  let K := {w ∈ v.interior | |(v.map w).1| ≤ |(u.map z).1| + 1}
  have hc := hu.continuousAt hz
  have hK : (K \ Zᶜ).Finite := (hv.isCompact_height _).finite_sdiff_of_mem_codiscreteWithin
    (mem_codiscreteWithin.2 fun x hx => disjoint_principal_right.2 (by
      filter_upwards [hZ x hx.1] with y hy h using hy (not_not.1 h.2)))
  have h1 : ∀ᶠ y in 𝓝[≠] z, ∀ c ∈ K \ Zᶜ, u.map y ≠ v.map c := by
    refine (eventually_all_finite hK).2 fun c _ => ?_
    by_cases h : u.map z = v.map c
    · exact h ▸ hu.eventually_map_ne hX hz
    · exact (hc.eventually_ne h).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, mem_nhdsWithin_of_mem_nhds (hc.fst.abs.eventually_lt_const
    (lt_add_one |(u.map z).1|))] with y h2 h3 c hcZ hci h4
  exact h2 c ⟨⟨hci, h4 ▸ h3.le⟩, not_not.2 hcZ⟩ h4

/-- Near a point over which another curve is immersed a curve is a reparametrisation of one of its
branches, or leaves its image. -/
theorem exists_branch_or_notMem_image
    (hi : ∀ w ∈ v.interior, v.map w = u.map z → curveDeriv v w ≠ 0) :
    (∃ ψ : u.Domain → v.Domain, ContinuousAt ψ z ∧ ψ z ∈ v.interior ∧
      ∀ᶠ y in 𝓝 z, u.map y = v.map (ψ y)) ∨ ∀ᶠ y in 𝓝[≠] z, u.map y ∉ v.image := by
  refine or_iff_not_imp_right.2 fun h0 => ?_
  have := hv.1
  have := hv.2.2.1
  choose! g hg using fun y (h : u.map y ∈ v.image) => h
  let l := 𝓝[≠] z ⊓ 𝓟 {y | u.map y ∈ v.image}
  have : l.NeBot := frequently_mem_iff_neBot.1 h0
  have hl : ∀ᶠ y in l, y ≠ z ∧ g y ∈ v.interior ∧ v.map (g y) = u.map y := by
    filter_upwards [inter_mem_inf self_mem_nhdsWithin (mem_principal_self _)] with y h1
    exact ⟨h1.1, hg y h1.2⟩
  have hlz : l ≤ 𝓝 z := inf_le_left.trans nhdsWithin_le_nhds
  obtain ⟨w, hw⟩ := exists_clusterPt_of_compactSpace (Filter.map g l)
  have := hv.2.1
  obtain ⟨h1, h2⟩ := map_eq_of_mapClusterPt hv.2.2.2.2.1.continuousOn hv.2.2.2.2.2.2.1
    (hl.mono fun y h => h.2.1)
    (((hu.continuousAt hz).mono_left hlz).congr' (hl.mono fun y h => h.2.2.symm)) hw
  rcases hu.exists_factor hX hv hz h1 h2.symm (hi w h1 h2) with
    ⟨N, hN, N', hN', h3⟩ | ⟨ψ, hψ, rfl, h3⟩
  · obtain ⟨y, h4, h5, h6⟩ := ((mapClusterPt_iff_frequently.1 hw N' hN').and_eventually
      ((eventually_mem_set.2 (hlz hN)).and hl)).exists
    exact absurd (h3 y h5 _ h4 h6.2.2.symm) h6.1
  · exact ⟨ψ, hψ.continuousAt, h1, h3⟩

/-- A curve with a piece in the image of another one lies there. -/
theorem image_subset_of_eventually (h : ∀ᶠ y in 𝓝 z, u.map y ∈ v.image) : u.image ⊆ v.image := by
  have := neBot_nhdsNE (D := u.Domain)
  let B : Set u.Domain := {y | ∃ c, curveDeriv v c = 0 ∧ c ∈ v.interior ∧ u.map y = v.map c}
  have hB : ∀ z ∈ u.interior, ∀ᶠ y in 𝓝[≠] z, y ∉ B := fun z hz =>
    (hu.eventually_forall_map_ne_map hX hv hz (Z := {c | curveDeriv v c = 0})
      fun y hy => hv.eventually_curveDeriv_ne_zero hX hy).mono
      fun y hy ⟨c, h1, h2, h3⟩ => hy c h1 h2 h3
  have h1 : ∀ y ∈ u.interior \ B, u.map y ∈ v.image := by
    refine (forall_or_forall_eventually (isPreconnected_diff_of_isolated hu.isOpen_interior
      hu.isPreconnected_interior hB) (P := fun y => u.map y ∈ v.image) fun y hy => ?_).resolve_right
        fun h1 => ?_
    · refine (hu.exists_branch_or_notMem_image hX hv hy.1 fun w hw hwy h0 =>
        hy.2 ⟨w, h0, hw, hwy.symm⟩).imp_left fun ⟨ψ, hψ, hψy, h2⟩ => ?_
      filter_upwards [h2, hψ.eventually_mem (hv.isOpen_interior.mem_nhds hψy)] with y' h3 h4
      exact h3 ▸ mem_image_of_mem _ h4
    · obtain ⟨y, h2, h3, h4⟩ := ((hB z hz).and (nhdsWithin_le_nhds (h.eventually_nhds.and
        (hu.isOpen_interior.eventually_mem hz)))).exists
      obtain ⟨y', h5, h6⟩ := ((h1 y ⟨h4, h2⟩).and (nhdsWithin_le_nhds h3)).exists
      exact h5 h6
  rintro _ ⟨y, hy, rfl⟩
  by_cases h2 : y ∈ B
  · obtain ⟨c, -, h3, h4⟩ := h2
    exact h4 ▸ mem_image_of_mem _ h3
  · exact h1 y ⟨hy, h2⟩

/-- **Curves with a common piece have the same image.** -/
theorem image_eq_of_eventually (h : ∀ᶠ y in 𝓝 z, u.map y ∈ v.image) : u.image = v.image := by
  have := neBot_nhdsNE (D := u.Domain)
  have hs := hu.image_subset_of_eventually hX hv hz h
  -- a point where both curves are immersed
  obtain ⟨y, ⟨h1, h2⟩, h3⟩ := (((hu.eventually_forall_map_ne_map hX hv hz
    (Z := {c | curveDeriv v c = 0}) fun y hy => hv.eventually_curveDeriv_ne_zero hX hy).and
      (hu.eventually_curveDeriv_ne_zero hX hz)).and
        (nhdsWithin_le_nhds (hu.isOpen_interior.eventually_mem hz))).exists
  obtain ⟨ψ, hψ, hψy, h4⟩ := (hu.exists_branch_or_notMem_image hX hv h3 fun w hw hwy h0 =>
    h1 w h0 hw hwy.symm).resolve_right fun h4 => by
      obtain ⟨y', h5, h6⟩ := (h4.and (nhdsWithin_le_nhds
        (hu.isOpen_interior.eventually_mem h3))).exists
      exact h5 (hs (mem_image_of_mem _ h6))
  refine hs.antisymm (hv.image_subset_of_eventually hX hu hψy ?_)
  rcases hv.exists_factor hX hu hψy h3 h4.self_of_nhds.symm h2 with
    ⟨N, hN, N', hN', h5⟩ | ⟨φ, hφ, hφy, h5⟩
  · obtain ⟨y', h6, h7, h8, h9⟩ := ((hu.eventually_map_ne hX h3).and (nhdsWithin_le_nhds
      (h4.and ((hψ.eventually_mem hN).and (eventually_mem_set.2 hN'))))).exists
    exact absurd (h7.trans ((congrArg v.map (h5 _ h8 _ h9 h7.symm)).trans h4.self_of_nhds.symm)) h6
  · filter_upwards [h5, hφ.continuousAt.eventually_mem (hu.isOpen_interior.mem_nhds (by rwa [hφy]))]
      with w h6 h7
    exact h6 ▸ mem_image_of_mem _ h7

end IsTamedCurve

theorem IsCurve.image_eq_of_eventually (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hu : u.IsCurve α J) (hv : v.IsCurve α J) (hz : z ∈ u.interior)
    (h : ∀ᶠ y in 𝓝 z, u.map y ∈ v.image) : u.image = v.image :=
  (hu.isTamedCurve hα hJ).image_eq_of_eventually
    (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure (hv.isTamedCurve hα hJ) hz h

end EmbeddedContact.Parametrisation
