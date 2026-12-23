/-
The loop condition for two-sided surfaces in 3-manifolds that need not be second countable.
-/
import Canon.Bridge.Proofs.Surface.DiscOfLoop
import Canon.Bridge.Proofs.Surface.LoopCondition
import Canon.Bridge.Proofs.Surface.Saturation
import Canon.Bridge.Proofs.Surface.Submanifold

/-!
# Two-sided surfaces on second-countable pieces

The other part of the library proves the equivalence of the loop condition and injectivity on fundamental
groups for second-countable manifolds. A proper two-sided surface in an arbitrary Hausdorff
3-manifold is cut down around a compact set to an open piece in which it is such a surface and
whose closed curves are null-homotopic in the piece when they are so in the surface.

## Main results

* `Manifold3.IsTwoSided.exists_piece`: the piece;
* `Manifold3.loopCondition_iff_injective`: the loop condition for proper two-sided surfaces.
-/

open Set Metric Topology TopologicalSpace
open scoped Manifold unitInterval

namespace Manifold3

/-- The restriction of a map of the closed disc to its rim is null-homotopic. -/
theorem nullhomotopic_comp_rim {X : Type*} [TopologicalSpace X]
    (g : C(closedBall (0 : ℂ) 1, X)) :
    (g.comp ⟨fun z : Circle => ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩,
      by fun_prop⟩).Nullhomotopic := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let rim : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, by fun_prop⟩
  exact ((id_nullhomotopic _).comp_left rim).comp_right g

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : Set M}

/-- Around a compact set a proper two-sided surface has a second-countable open piece in which it
is a properly embedded two-sided surface, and in which its closed curves are null-homotopic as
soon as they are so in the surface. -/
theorem IsTwoSided.exists_piece (h2 : IsTwoSided S)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) {K : Set M} (hK : IsCompact K) :
    ∃ U : Opens M, K ⊆ U ∧ Canon.IsTopologicalManifoldWithBoundary 3 U ∧
      Canon.IsProperlyEmbeddedSurface (Subtype.val ⁻¹' S : Set U) ∧
      Canon.IsTwoSided (Subtype.val ⁻¹' S : Set U) ∧
      ∀ f : C(Circle, (Subtype.val ⁻¹' S : Set U)),
        ((⟨S.restrictPreimage Subtype.val, continuous_subtype_val.restrictPreimage⟩ :
          C((Subtype.val ⁻¹' S : Set U), S)).comp f).Nullhomotopic → f.Nullhomotopic := by
  have h3 : SecondCountableTopology (EuclideanHalfSpace 3) :=
    IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  have h2' : SecondCountableTopology (EuclideanHalfSpace 2) :=
    IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  obtain ⟨c, hc, hmid⟩ := h2.exists_open_bicollar hS
  choose sch hsch using hS.exists_surfaceChart
  let _ : ChartedSpace (EuclideanHalfSpace 2) S :=
    { atlas := range sch, chartAt := sch, mem_chart_source := hsch,
      chart_mem_atlas := fun p => mem_range_self p }
  obtain ⟨U₀, hKU, hU₀⟩ :=
    TopManifold.exists_secondCountable_opens_superset (H := EuclideanHalfSpace 3) hK
  let V₀ : Opens S := ⟨Subtype.val ⁻¹' U₀, U₀.isOpen.preimage continuous_subtype_val⟩
  have hV₀ : SecondCountableTopology V₀ := by
    let f : V₀ → U₀ := fun z => ⟨z.1.1, z.2⟩
    have hf : IsEmbedding f := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      ((IsEmbedding.subtypeVal (p := (· ∈ S))).comp (IsEmbedding.subtypeVal (p := (· ∈ V₀))))
    exact hf.isInducing.secondCountableTopology
  obtain ⟨V, hV₀V, hV, hsat⟩ := TopManifold.exists_saturated_opens (𝓡∂ 2) V₀ hV₀
  let d : V × Ioo (-1 : ℝ) 1 → M := c ∘ Prod.map Subtype.val id
  have hd : IsOpenEmbedding d :=
    hc.comp (V.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  let W : Opens M := ⟨range d, hd.isOpen_range⟩
  have hW : SecondCountableTopology W :=
    hd.isEmbedding.toHomeomorph.symm.secondCountableTopology
  let U : Opens M := ⨆ b : Bool, cond b U₀ W
  have hU : SecondCountableTopology U :=
    TopManifold.secondCountable_iUnion_opens _ (by rintro (_ | _); exacts [hW, hU₀])
  have hSV : ∀ z : (Subtype.val ⁻¹' S : Set U), (⟨z.1.1, z.2⟩ : S) ∈ V := by
    intro z
    obtain ⟨_ | _, hb⟩ := Opens.mem_iSup.1 z.1.2
    · obtain ⟨⟨v, t⟩, hvt⟩ := hb
      have := congrArg Prod.fst (hc.injective (hvt.trans (hmid ⟨z.1.1, z.2⟩).symm))
      exact (show v.1 = ⟨z.1.1, z.2⟩ from this) ▸ v.2
    · exact hV₀V hb
  have hVU : ∀ v : V, (v.1 : M) ∈ U :=
    fun v => Opens.mem_iSup.2 ⟨false, (v, ⟨0, by simp⟩), hmid v.1⟩
  refine ⟨U, fun x hx => Opens.mem_iSup.2 ⟨true, hKU hx⟩, ?_, ?_, ?_, fun f hf => ?_⟩
  · exact ⟨inferInstance, hU, fun q =>
      ⟨(U.openPartialHomeomorphSubtypeCoe ⟨q⟩).trans (chartAt (EuclideanHalfSpace 3) q.1),
        mem_univ q, mem_chart_source _ q.1⟩⟩
  · exact hS.isProperlyEmbeddedSurface_preimage U
  · have hj : IsOpenEmbedding (S.restrictPreimage (Subtype.val : U → M)) :=
      U.isOpen.isOpenEmbedding_subtypeVal.restrictPreimage S
    let c' : (Subtype.val ⁻¹' S : Set U) × Ioo (-1 : ℝ) 1 → U := fun q =>
      ⟨c (S.restrictPreimage Subtype.val q.1, q.2),
        Opens.mem_iSup.2 ⟨false, (⟨_, hSV q.1⟩, q.2), rfl⟩⟩
    exact ⟨c', U.isOpen.isOpenEmbedding_subtypeVal.of_comp c'
      (hc.comp (hj.prodMap IsOpenEmbedding.id)), fun x => Subtype.ext (hmid ⟨x.1.1, x.2⟩)⟩
  · let toV : C((Subtype.val ⁻¹' S : Set U), V) := ⟨fun z => ⟨_, hSV z⟩, by fun_prop⟩
    let ofV : C(V, (Subtype.val ⁻¹' S : Set U)) :=
      ⟨fun v => ⟨⟨v.1, hVU v⟩, v.1.2⟩, by fun_prop⟩
    exact (hsat (toV.comp f) hf).comp_right ofV

/-- For a proper two-sided surface in a Hausdorff 3-manifold, the loop condition is injectivity
on fundamental groups at every point, whatever its components are. -/
theorem loopCondition_iff_injective (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (h2 : IsTwoSided S) :
    (∀ γ : Set S, Surface.IsSimpleClosedCurve γ →
        (∃ d : closedBall (0 : ℂ) 1 → M, IsEmbedding d ∧
          d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = Subtype.val '' γ ∧
          range d ∩ S = Subtype.val '' γ) →
        Surface.BoundsDisk γ) ↔
      ∀ x : S, Function.Injective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x) := by
  let rim : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, by fun_prop⟩
  have hrimi : Function.Injective rim := fun a b h =>
    Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h)
  have hrim : range rim = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    ext z
    exact ⟨fun ⟨a, ha⟩ => ha ▸ Circle.norm_coe a,
      fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩
  rw [TopManifold.injective_fundamentalGroup_map_iff_nullhomotopic]
  constructor
  · intro hloop f hf
    by_contra hne
    obtain ⟨y, ⟨H⟩⟩ := hf
    obtain ⟨U, hKU, hUM, hUS, hU2, hsat⟩ :=
      h2.exists_piece hS (isCompact_range (map_continuous H))
    let i : C((Subtype.val ⁻¹' S : Set U), S) :=
      ⟨S.restrictPreimage Subtype.val, continuous_subtype_val.restrictPreimage⟩
    let f' : C(Circle, (Subtype.val ⁻¹' S : Set U)) :=
      ⟨fun z => ⟨⟨(f z).1, hKU ⟨(0, z), H.apply_zero z⟩⟩, (f z).2⟩, by fun_prop⟩
    have hninj : ¬ Canon.IsPi1Injective (Subtype.val ⁻¹' S : Set U) := by
      intro hinj
      refine hne ((((TopManifold.injective_fundamentalGroup_map_iff_nullhomotopic _).1 hinj f'
        ⟨⟨y, hKU ⟨(1, 1), H.apply_one 1⟩⟩, ⟨{
          toFun := fun q => ⟨H q, hKU (mem_range_self q)⟩
          continuous_toFun := H.continuous.subtype_mk _
          map_zero_left := fun z => Subtype.ext (H.apply_zero z)
          map_one_left := fun z => Subtype.ext (H.apply_one z) }⟩⟩)).comp_right i)
    refine hninj ((isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hUM hUS hU2).1 ?_)
    intro d hd hpre
    let dr : C(Circle, S) :=
      ⟨fun z => ⟨(d (rim z)).1, hpre.ge (Circle.norm_coe z)⟩, by fun_prop⟩
    have hdri : Function.Injective dr := fun a b h =>
      hrimi (hd.injective (Subtype.ext (congrArg (fun s : S => (s : M)) h)))
    have hγ : Subtype.val '' range dr =
        (Subtype.val ∘ d) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
      rw [← hrim, ← range_comp, ← range_comp]
      rfl
    obtain ⟨b, hb, hbim⟩ := hloop (range dr)
      ⟨dr, (dr.continuous.isClosedEmbedding hdri).isEmbedding, rfl⟩
      ⟨Subtype.val ∘ d, IsEmbedding.subtypeVal.comp hd, hγ.symm, by
        rw [hγ]
        ext x
        constructor
        · rintro ⟨⟨z, rfl⟩, hx⟩
          exact ⟨z, hpre.le hx, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨mem_range_self z, hpre.ge hz⟩⟩
    have hbr : ∀ z, b (rim z) ∈ range dr :=
      fun z => hbim ▸ mem_image_of_mem b (Circle.norm_coe z)
    let R : C(Circle, (Subtype.val ⁻¹' S : Set U)) :=
      ⟨fun z => ⟨⟨(b (rim z)).1, by
        obtain ⟨w, hw⟩ := hbr z
        exact hw ▸ (d (rim w)).2⟩, (b (rim z)).2⟩, by fun_prop⟩
    have hRn : R.Nullhomotopic := hsat R (nullhomotopic_comp_rim ⟨b, hb.continuous⟩)
    have hRi : Function.Injective R := fun a c h => hrimi (hb.injective
      (Subtype.ext (congrArg (fun s : (Subtype.val ⁻¹' S : Set U) => (s.1 : M)) h)))
    have hrange : range R = Subtype.val ⁻¹'
        (d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨w, hw⟩ := hbr z
        exact ⟨rim w, Circle.norm_coe w, Subtype.ext (congrArg (fun s : S => (s : M)) hw)⟩
      · rintro ⟨z, hz, hzx⟩
        have hx : i x ∈ b '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
          rw [hbim]
          exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩,
            Subtype.ext (congrArg (fun u : U => (u : M)) hzx)⟩
        obtain ⟨w, hw, hwx⟩ := hx
        exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩,
          Subtype.ext (Subtype.ext (congrArg (fun s : S => (s : M)) hwx))⟩
    exact hrange ▸ boundsDisk_range_of_nullhomotopic hUS.isSurface hRi hRn
  · rintro hnull γ - ⟨d, hd, hdγ, -⟩
    have hdS : ∀ z, d (rim z) ∈ S := fun z => by
      have : d (rim z) ∈ Subtype.val '' γ := hdγ ▸ mem_image_of_mem d (Circle.norm_coe z)
      obtain ⟨w, -, hw⟩ := this
      exact hw ▸ w.2
    let R : C(Circle, S) :=
      ⟨fun z => ⟨d (rim z), hdS z⟩, (hd.continuous.comp rim.continuous).subtype_mk _⟩
    obtain ⟨U, hKU, -, hUS, -, hsat⟩ :=
      h2.exists_piece hS (isCompact_range (continuous_subtype_val.comp R.continuous))
    let R' : C(Circle, (Subtype.val ⁻¹' S : Set U)) :=
      ⟨fun z => ⟨⟨(R z).1, hKU (mem_range_self z)⟩, (R z).2⟩, by fun_prop⟩
    obtain ⟨g, hg, hgim⟩ := boundsDisk_range_of_nullhomotopic hUS.isSurface (R := R')
      (fun a b h => hrimi (hd.injective
        (congrArg (fun s : (Subtype.val ⁻¹' S : Set U) => (s.1 : M)) h)))
      (hsat R' (hnull R (nullhomotopic_comp_rim ⟨d, hd.continuous⟩)))
    refine ⟨S.restrictPreimage Subtype.val ∘ g,
      (U.isOpen.isOpenEmbedding_subtypeVal.restrictPreimage S).isEmbedding.comp hg, ?_⟩
    rw [image_comp, hgim, ← range_comp]
    refine Subtype.val_injective.image_injective ?_
    rw [← hdγ, ← hrim, ← range_comp, ← range_comp]
    rfl

end Manifold3
