/-
Sides of punctured surfaces in three-manifolds.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.DiscCut
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Sides of punctured surfaces

A level side holds a closed oriented surface without finitely many points as a regular level of a
smooth function on an open set of a three-manifold, together with the part where the function is
not negative.  This side is locally simply connected, and a closed curve of the surface that is
null in it but not after a map of the surface gives a collared disc there.

## Main definitions

* `CyclicSurgery.LevelSide`: the level side.
* `CyclicSurgery.LevelSide.side`, `CyclicSurgery.LevelSide.inclusion`: the side and its surface.

## Main results

* `CyclicSurgery.LevelSide.exists_simplyConnected_nhd`
* `CyclicSurgery.LevelSide.homeoLevel`
-/

noncomputable section

open Set Metric Function Topology Canon
open scoped Manifold ContDiff

namespace CyclicSurgery

/-- A closed oriented surface without a finite set, as a regular level of a function on an open
set of a three-manifold. -/
structure LevelSide (S : ClosedOrientedManifold 2) (P : Set S.carrier) (N : Type*)
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] where
  /-- The open set. -/
  domain : Set N
  /-- The function. -/
  height : N → ℝ
  /-- The map of the surface. -/
  incl : S.carrier → N
  finite : P.Finite
  isOpen_domain : IsOpen domain
  contMDiffOn_height : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ height domain
  regular : ∀ y ∈ domain, height y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) height y ≠ 0
  contMDiffOn_incl : ContMDiffOn (𝓡 2) (𝓡 3) ∞ incl Pᶜ
  injective_mfderiv : ∀ x ∉ P, Injective (mfderiv (𝓡 2) (𝓡 3) incl x)
  isEmbedding : IsEmbedding (Pᶜ.domRestrict incl)
  image_eq : incl '' Pᶜ = {y | y ∈ domain ∧ height y = 0}
  isPathConnected : IsPathConnected {y | y ∈ domain ∧ 0 ≤ height y}

namespace LevelSide

variable {S : ClosedOrientedManifold 2} {P : Set S.carrier} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (L : LevelSide S P N)

/-- The side. -/
abbrev side : Type _ := {y : N // y ∈ L.domain ∧ 0 ≤ L.height y}

theorem mem_level (x : (Pᶜ : Set S.carrier)) :
    L.incl x ∈ L.domain ∧ L.height (L.incl x) = 0 :=
  L.image_eq.subset (mem_image_of_mem _ x.2)

/-- The surface in its side. -/
def inclusion : C((Pᶜ : Set S.carrier), L.side) :=
  ⟨fun x => ⟨L.incl x, (L.mem_level x).1, (L.mem_level x).2.ge⟩,
    L.isEmbedding.continuous.subtype_mk _⟩

theorem range_inclusion : range L.inclusion = {y : L.side | L.height y = 0} := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    exact (L.mem_level x).2
  · obtain ⟨x, hx, hxy⟩ := L.image_eq.superset (show (y : N) ∈ _ from ⟨y.2.1, hy⟩)
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem isClosedEmbedding_inclusion : IsClosedEmbedding L.inclusion := by
  refine ⟨IsEmbedding.of_comp L.inclusion.continuous continuous_subtype_val L.isEmbedding, ?_⟩
  rw [L.range_inclusion]
  exact isClosed_eq (L.contMDiffOn_height.continuousOn.comp_continuous continuous_subtype_val
    fun y => y.2.1) continuous_const

/-- The punctured surface is the level. -/
def homeoLevel : (Pᶜ : Set S.carrier) ≃ₜ {y : N // y ∈ L.domain ∧ L.height y = 0} :=
  L.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_domRestrict, L.image_eq]; rfl))

theorem homeoLevel_apply (x : (Pᶜ : Set S.carrier)) : (L.homeoLevel x : N) = L.incl x :=
  rfl

theorem pathConnectedSpace : PathConnectedSpace L.side :=
  isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected

variable [IsManifold (𝓡 3) ∞ N]

/-- Each point of the side has arbitrarily small simply connected open neighbourhoods. -/
theorem exists_simplyConnected_nhd (x : L.side) {O : Set L.side} (hO : O ∈ 𝓝 x) :
    ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U := by
  rw [nhds_induced, Filter.mem_comap] at hO
  obtain ⟨O', hO', hsub⟩ := hO
  rcases eq_or_lt_of_le x.2.2 with h0 | hpos
  · let := spaceHalfCharts N
    have := isManifold_spaceHalfCharts N
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L.height x v ≠ (0 : ℝ) := by
      by_contra! hall
      exact L.regular x x.2.1 h0.symm (ContinuousLinearMap.ext hall)
    obtain ⟨e, -, hxe, heU, he⟩ := exists_levelChart L.isOpen_domain
      (contMDiffOn_spaceHalfCharts L.contMDiffOn_height) x.2.1
      ⟨_, fun hb => absurd hb (by simp [boundary_halfSpaceChartedSpace (𝓡 3)
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))]),
        fun h => hv ((mfderiv_spaceHalfCharts_apply L.isOpen_domain L.contMDiffOn_height x.2.1
          v).trans h)⟩
    obtain ⟨W, hW, hWeq⟩ : ∃ W : Set (EuclideanSpace ℝ (Fin 3)), IsOpen W ∧
        Subtype.val ⁻¹' W = e.target ∩ e.symm ⁻¹' interior O' :=
      isOpen_induced_iff.1 (e.isOpen_inter_preimage_symm isOpen_interior)
    have hxW : (e x).val ∈ W := hWeq.superset
      ⟨e.map_source hxe, by
        rw [mem_preimage, e.left_inv hxe]; exact mem_interior_iff_mem_nhds.2 hO'⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW _ hxW
    let C : Set (EuclideanSpace ℝ (Fin 3)) := ball (e x).val r ∩ {z | 0 ≤ z 0} ∩ {z | 0 ≤ z 2}
    have hC : Convex ℝ C := ((convex_ball _ _).inter
      (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)).inter
        (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
    have hxC : (e x).val ∈ C :=
      ⟨⟨mem_ball_self hr, (e x).2⟩, show 0 ≤ (e x).val 2 by rw [he x hxe, ← h0]⟩
    have hmem : ∀ z (hz : z ∈ C), (⟨z, hz.1.2⟩ : EuclideanHalfSpace 3) ∈ e.target ∧
        e.symm ⟨z, hz.1.2⟩ ∈ interior O' := fun z hz => hWeq.subset (hball hz.1.1)
    let U : Set L.side := {y | (y : N) ∈ e.source ∧ (e y).val ∈ ball (e x).val r}
    have hU : IsOpen U := (e.isOpen_inter_preimage
      (isOpen_ball.preimage continuous_subtype_val)).preimage continuous_subtype_val
    have hsym : ∀ z : C, e.symm ⟨z, z.2.1.2⟩ ∈ L.domain ∧ 0 ≤ L.height (e.symm ⟨z, z.2.1.2⟩) :=
      fun z => ⟨heU (e.map_target (hmem z z.2).1), by
        rw [← he _ (e.map_target (hmem z z.2).1), e.right_inv (hmem z z.2).1]
        exact z.2.2⟩
    let φ : C → L.side := fun z => ⟨e.symm ⟨z, z.2.1.2⟩, hsym z⟩
    have hφU : ∀ z, φ z ∈ U := fun z => ⟨e.map_target (hmem z z.2).1, by
      show (e (e.symm _)).val ∈ _
      rw [e.right_inv (hmem z z.2).1]
      exact z.2.1.1⟩
    let Φ : C ≃ₜ U :=
      { toFun := fun z => ⟨φ z, hφU z⟩
        invFun := fun y => ⟨(e (y : L.side)).val, ⟨y.2.2, (e (y : L.side)).2⟩,
          show 0 ≤ (e (y : L.side)).val 2 by rw [he _ y.2.1]; exact (y : L.side).2.2⟩
        left_inv := fun z => Subtype.ext
          (show (e (e.symm ⟨z, z.2.1.2⟩)).val = (z : EuclideanSpace ℝ (Fin 3)) by
          rw [e.right_inv (hmem z z.2).1])
        right_inv := fun y => Subtype.ext (Subtype.ext (e.left_inv y.2.1))
        continuous_toFun := ((e.continuousOn_symm.comp_continuous
          (continuous_subtype_val.subtype_mk _) fun z => (hmem z z.2).1).subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp (e.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2.1)).subtype_mk _ }
    refine ⟨U, fun y hy => hsub ?_, hU, ⟨hxe, mem_ball_self hr⟩, ?_⟩
    · have := (hWeq.subset (show e (y : N) ∈ Subtype.val ⁻¹' W from hball hy.2)).2
      rw [mem_preimage, e.left_inv hy.1] at this
      exact (interior_subset this : (y : N) ∈ O')
    · have : ContractibleSpace C := hC.contractibleSpace ⟨_, hxC⟩
      have : SimplyConnectedSpace U := Φ.symm.toHomotopyEquiv.simplyConnectedSpace
      exact this
  · obtain ⟨U, hU, hUo, hxU, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 3) (x : N)
      (O' ∩ (L.domain ∩ L.height ⁻¹' Ioi 0))
      (Filter.inter_mem hO' ((L.contMDiffOn_height.continuousOn.isOpen_inter_preimage
        L.isOpen_domain isOpen_Ioi).mem_nhds ⟨x.2.1, hpos⟩))
    refine ⟨Subtype.val ⁻¹' U, fun y hy => hsub (hU hy).1, hUo.preimage continuous_subtype_val,
      hxU, ?_⟩
    have hsub' : U ⊆ range (Subtype.val : L.side → N) := fun y hy =>
      ⟨⟨y, (hU hy).2.1, (show 0 < L.height y from (hU hy).2.2).le⟩, rfl⟩
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, image_preimage_eq_of_subset hsub']
    exact hs

theorem locallyPathConnectedSpace : LocallyPathConnectedSpace L.side := by
  refine ⟨fun x => Filter.hasBasis_self.2 fun O hO => ?_⟩
  obtain ⟨U, hUO, hU, hxU, hs⟩ := L.exists_simplyConnected_nhd x hO
  exact ⟨U, hU.mem_nhds hxU, hs.isPathConnected, hUO⟩

theorem exists_nhds_loops_nullhomotopic (x : L.side) :
    ∃ U ∈ 𝓝 x, ∀ (a : L.side) (l : Path a a), range l ⊆ U → l.Homotopic (Path.refl a) := by
  obtain ⟨U, -, hU, hxU, hs⟩ := L.exists_simplyConnected_nhd x Filter.univ_mem
  refine ⟨U, hU.mem_nhds hxU, fun a l hl => ?_⟩
  have := hs.simplyConnectedSpace
  let l' : Path (⟨a, hl ⟨0, l.source⟩⟩ : U) ⟨a, hl ⟨0, l.source⟩⟩ :=
    ⟨⟨fun t => ⟨l t, hl (mem_range_self t)⟩, l.continuous.subtype_mk _⟩, Subtype.ext l.source,
      Subtype.ext l.target⟩
  exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, L.side))

end LevelSide

end CyclicSurgery

end
