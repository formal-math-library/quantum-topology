/-
Two families of incompressible surfaces with disjoint rims in a side are moved to cross in
essential circles.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.Transverse
import Canon.Other.Proofs.Lemmas.Manifold.Compressing.Slab
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.NoDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.RimCircles

/-!
# Position of surfaces with disjoint rims

In a side whose open part has spheres that bound balls, let two smooth surfaces that are
injective on groups, each component of which meets the edge or, in the second, has a non-trivial
group, have no common point on the edge.
An isotopy that is still on the edge makes them cross in circles, all off the edge, and injective
on groups, so null-homotopic nowhere in the side: the circles that bound discs in the first are
pushed away across balls.

## Main results

* `Manifold3.SeifertIsotopy.exists_position_side`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Canon (manifoldBoundary manifoldInterior)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {h : N → ℝ} [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
  [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]

omit [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] in
/-- The interior points of the side are those off the edge. -/
private theorem mem_interior_iff
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0}) (x : {x // 0 ≤ h x}) :
    x ∈ manifoldInterior 3 {x // 0 ≤ h x} ↔ 0 < h x.1 :=
  ⟨fun hx => x.2.lt_of_ne fun e => absurd hx (hbd.ge e.symm : x ∈ manifoldBoundary 3 _),
    fun hx => by_contra fun hx' => hx.ne' (hbd.le hx')⟩

omit [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] in
/-- The part off the edge of a properly embedded surface of the side has plane charts. -/
private theorem hasPlaneCharts_pos
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0}) {S : Set {x // 0 ≤ h x}}
    (hSp : Canon.IsProperlyEmbeddedSurface S) :
    Canon.HasPlaneCharts ↥(Subtype.val '' (S ∩ manifoldInterior 3 {x // 0 ≤ h x}) ∩ {x | 0 < h x}) := by
  have hX : Canon.HasPlaneCharts (manifoldInterior 2 S) :=
    Canon.hasPlaneCharts_of_manifoldInterior_eq_univ (Canon.manifoldInterior_manifoldInterior 2)
  have hb : ∀ x : S, (x : {x // 0 ≤ h x}) ∈ manifoldInterior 3 {x // 0 ≤ h x} ↔
      x ∈ manifoldInterior 2 S := fun x =>
    not_iff_not.1 ⟨fun hx => by
      obtain ⟨y, hy, e⟩ := hSp.boundary_eq.ge ⟨x.2, hx⟩
      exact Subtype.ext e ▸ hy, fun hx => (hSp.boundary_eq.le (mem_image_of_mem _ hx)).2⟩
  let j : manifoldInterior 2 S → N := fun x => x.1.1.1
  have hj : IsEmbedding j :=
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hr : range j =
      Subtype.val '' (S ∩ manifoldInterior 3 {x // 0 ≤ h x}) ∩ {x | 0 < h x} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.1.1, ⟨x.1.2, (hb x.1).2 x.2⟩, rfl⟩,
        (mem_interior_iff hbd _).1 ((hb x.1).2 x.2)⟩
    · rintro ⟨⟨x, ⟨hx, hxi⟩, rfl⟩, -⟩
      exact ⟨⟨⟨x, hx⟩, (hb ⟨x, hx⟩).1 hxi⟩, rfl⟩
  exact hX.of_isOpenEmbedding
    (hj.toHomeomorph.trans (Homeomorph.setCongr hr)).symm.isOpenEmbedding

/-- **Position in a side.** Two smooth π₁-injective surfaces of a side in whose open part spheres
bound balls, their components meeting the edge (or, for the second, not simply connected) and no
two of their points meeting on it, cross
after an isotopy of the second that fixes the edge in circles off the edge that are injective on
groups. -/
theorem exists_position_side (o : Canon.ManifoldOrientation (𝓡 3) N)
    (hh : Canon.Chartwise.IsCompactSide h)
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0})
    (hB : Canon.Chartwise.SpheresBoundBalls {x | 0 < h x})
    {S T : Set {x // 0 ≤ h x}} (hS : Canon.IsSmoothTwoSidedSurface S)
    (hSinj : Canon.IsPi1Injective S)
    (hSmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty)
    (hT : Canon.IsSmoothTwoSidedSurface T) (hTinj : Canon.IsPi1Injective T)
    (hTns : ∀ x ∈ T, (connectedComponentIn T x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty ∨
      ¬ IsSimplyConnected (connectedComponentIn T x))
    (hd : ∀ x ∈ S ∩ T, h x.1 ≠ 0) :
    ∃ ψ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x},
      Canon.IsIsotopicToIdRel {x : {x // 0 ≤ h x} | h x.1 = 0} ψ ∧
      (∀ x ∈ S ∩ ψ '' T, 0 < h x.1) ∧
      Nonempty (Canon.Crossing (Subtype.val '' (S ∩ manifoldInterior 3 {x // 0 ≤ h x}))
        (Subtype.val '' (ψ '' T ∩ manifoldInterior 3 {x // 0 ≤ h x})) {x | 0 < h x}) ∧
      (∀ x ∈ S ∩ ψ '' T, ∃ γ : C(Circle, {x // 0 ≤ h x}),
        Injective γ ∧ x ∈ range γ ∧ range γ ⊆ S ∩ ψ '' T) ∧
      Canon.IsPi1Injective (S ∩ ψ '' T) ∧
      ∀ γ : C(Circle, {x // 0 ≤ h x}), Injective γ → range γ ⊆ S ∩ ψ '' T → ¬ γ.Nullhomotopic := by
  have hcpt : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have hhc : Continuous h := hh.contMDiff.continuous
  have hpos := mem_interior_iff hbd
  -- transverse, the second moved
  obtain ⟨φ, hφ, hint, ⟨X⟩, hcirc⟩ := exists_transverse hT hS (disjoint_left.2 fun x hx hxb =>
    hd x ⟨hx.2, hx.1⟩ (hbd.subset hxb))
  rw [hbd] at hφ
  have hφb : ∀ x, h x.1 = 0 → φ x = x := fun x hx => by
    obtain ⟨H, -, -, h1, hA⟩ := hφ
    exact congrArg Prod.snd ((h1 x).symm.trans (hA 1 x hx))
  set T₁ := φ '' T with hT₁
  -- read in the ambient manifold
  set O : Set N := {x | 0 < h x}
  have hO : IsOpen O := hh.isOpen_pos
  have hF : IsOpenEmbedding fun x : manifoldInterior 3 {x // 0 ≤ h x} => (x.1.1 : N) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert hO using 1
    ext z
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (hpos x.1).1 x.2,
      fun hz => ⟨⟨⟨z, le_of_lt (α := ℝ) hz⟩, (hpos _).2 hz⟩, rfl⟩⟩
  have hval : Subtype.val '' manifoldInterior 3 {x // 0 ≤ h x} = O := by
    ext z
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ (hpos x).1 hx,
      fun hz => ⟨⟨z, le_of_lt (α := ℝ) hz⟩, (hpos _).2 hz, rfl⟩⟩
  obtain ⟨C₀, -⟩ := X.exists_map Canon.isOpen_manifoldInterior hF
  rw [hval] at C₀
  set S' := Subtype.val '' (S ∩ manifoldInterior 3 {x // 0 ≤ h x})
  set T' := Subtype.val '' (T₁ ∩ manifoldInterior 3 {x // 0 ≤ h x})
  have hmem : ∀ {A : Set {x // 0 ≤ h x}} {z : N},
      z ∈ Subtype.val '' (A ∩ manifoldInterior 3 {x // 0 ≤ h x}) ↔
        ∃ hz : 0 < h z, (⟨z, hz.le⟩ : {x // 0 ≤ h x}) ∈ A := fun {A z} =>
    ⟨fun ⟨x, hx, e⟩ => by subst e; exact ⟨(hpos x).1 hx.2, hx.1⟩,
      fun ⟨hz, hzA⟩ => ⟨⟨z, hz.le⟩, ⟨hzA, (hpos _).2 hz⟩, rfl⟩⟩
  have hcirc' : ∀ p ∈ S' ∩ T' ∩ O,
      ∃ γ : C(Circle, N), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S' ∩ T' ∩ O := by
    rintro p ⟨⟨hpS, hpT⟩, hp⟩
    obtain ⟨hp₀, hpS⟩ := hmem.1 hpS
    obtain ⟨γ, hγ, ⟨u, hu⟩, hr⟩ := hcirc ⟨p, hp₀.le⟩ ⟨⟨(hmem.1 hpT).2, hpS⟩, (hpos _).2 hp⟩
    refine ⟨⟨fun w => (γ w).1, by fun_prop⟩, fun a b e => hγ (Subtype.ext e),
      ⟨u, congrArg Subtype.val hu⟩, range_subset_iff.2 fun w => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hr ⟨w, rfl⟩
    exact ⟨⟨mem_image_of_mem _ ⟨h2, h3⟩, mem_image_of_mem _ ⟨h1, h3⟩⟩, (hpos _).1 h3⟩
  -- discs retreat into the moved surface
  have hT₁e : T₁ ∩ manifoldInterior 3 {x // 0 ≤ h x} = T₁ \ {x | h x.1 = 0} := by
    ext x
    exact ⟨fun hx => ⟨hx.1, ((hpos x).1 hx.2).ne'⟩,
      fun hx => ⟨hx.1, (hpos x).2 (x.2.lt_of_ne (Ne.symm hx.2))⟩⟩
  have hTO : T' ∩ O = T' := inter_eq_left.2 fun z hz => (hmem.1 hz).1
  have hr : Canon.Chartwise.DiscsRetreat O (T' ∩ O) := by
    rw [hTO]
    simp only [T', hT₁e]
    exact Canon.discsRetreat_surface_pos hbd (hT.isProperlyEmbeddedSurface.image φ)
      (hTinj.image φ)
  have hns : ∀ x ∈ T' ∩ O, IsCompact (connectedComponentIn (T' ∩ O) x) →
      ¬ IsSimplyConnected (connectedComponentIn (T' ∩ O) x) := by
    rw [hTO]
    simp only [T', hT₁e]
    have := hT.locallyConnectedSpace
    have : LocallyConnectedSpace T₁ := (φ.image T).symm.isOpenEmbedding.locallyConnectedSpace
    rintro y hy hc
    obtain ⟨_, ⟨⟨x, hx, rfl⟩, hx0⟩, rfl⟩ := id hy
    set K := connectedComponentIn (Subtype.val '' (T₁ \ {x | h x.1 = 0})) (φ x).1
    set C₁ := connectedComponentIn T₁ (φ x) with hC₁
    have hx₁ : φ x ∈ T₁ := ⟨x, hx, rfl⟩
    have hC : φ '' connectedComponentIn T x = C₁ := φ.image_connectedComponentIn hx
    have hKC : K ⊆ Subtype.val '' (C₁ \ {x | h x.1 = 0}) := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := connectedComponentIn_subset _ _ hz
      refine ⟨w, ⟨?_, hw.2⟩, rfl⟩
      refine IsPreconnected.subset_connectedComponentIn (s := Subtype.val ⁻¹' K) ?_
        (mem_connectedComponentIn hy) (fun v hv => ?_) hz
      · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        exact (image_preimage_eq_of_subset (f := Subtype.val) (s := K)
          ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))).symm ▸
          isPreconnected_connectedComponentIn
      · obtain ⟨v', hv', e⟩ := connectedComponentIn_subset _ _ hv
        exact Subtype.ext e ▸ hv'.1
    by_cases hedge : ∃ b ∈ C₁, h b.1 = 0
    · obtain ⟨b, hb, hb0⟩ := hedge
      have : LocallyConnectedSpace C₁ := IsOpenEmbedding.locallyConnectedSpace
        (f := inclusion (connectedComponentIn_subset T₁ (φ x)))
        ⟨IsEmbedding.inclusion (connectedComponentIn_subset T₁ (φ x)), by
            rw [range_inclusion]
            convert isOpen_connectedComponent (x := (⟨φ x, hx₁⟩ : T₁)) using 1
            ext v
            rw [mem_setOf_eq, hC₁, connectedComponentIn_eq_image hx₁,
              Subtype.val_injective.mem_set_image]⟩
      have hK : K = connectedComponentIn (Subtype.val '' (C₁ \ {x | h x.1 = 0})) (φ x).1 :=
        Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hy) hKC) (connectedComponentIn_mono _
            (image_mono (sdiff_subset_sdiff_left (connectedComponentIn_subset T₁ (φ x)))))
      rw [hK] at hc
      refine absurd hc (Canon.not_isCompact_component_pos hhc (fun v hv => ⟨b, ?_, hb0⟩)
        (mem_image_of_mem _ ⟨mem_connectedComponentIn hx₁, hx0⟩))
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hv subset_rfl hb
    · have hKeq : K = Subtype.val '' (φ '' connectedComponentIn T x) := by
        rw [hC]
        refine (hKC.trans (image_mono sdiff_subset)).antisymm ?_
        refine (isPreconnected_connectedComponentIn.image _
          continuous_subtype_val.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn hx₁)) (image_mono fun v hv =>
            ⟨connectedComponentIn_subset _ _ hv, fun hv0 => hedge ⟨v, hv, hv0⟩⟩)
      rw [hKeq, image_image]
      refine fun hsc => ((hTns x hx).resolve_left fun ⟨b, hb, hb0⟩ => hedge
        ⟨φ b, hC.subset (mem_image_of_mem φ hb), ?_⟩) ?_
      · have hb0' : h b.1 = 0 := hbd.le hb0
        rw [hφb b hb0', hb0']
      · exact ((IsEmbedding.subtypeVal.comp φ.isEmbedding).isSimplyConnected_image).1 hsc
  have hTYc : closure T' ∩ O ⊆ T' := by
    rintro z ⟨hz, hzO⟩
    have hcl : IsClosed (Subtype.val '' T₁) :=
      (isClosed_le continuous_const hhc).isClosedEmbedding_subtypeVal.isClosedMap _
        (φ.isClosedMap T hT.1)
    obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono inter_subset_left) hcl hz
    exact hmem.2 ⟨hzO, hx⟩
  have hTY : Canon.HasPlaneCharts ↥(T' ∩ O) :=
    hasPlaneCharts_pos hbd (hT.isProperlyEmbeddedSurface.image φ)
  have hY : Canon.HasPlaneCharts ↥(S' ∩ O) := hasPlaneCharts_pos hbd hS.isProperlyEmbeddedSurface
  obtain ⟨K, χ, -, hK, hχ, ⟨C₁, -⟩, hcirc₁, hno⟩ := C₀.swap.exists_push_circles o hO hO
    subset_rfl hB hY hTY hTYc hcirc' hr hns
  have hedge : {x | h x = 0} ⊆ Kᶜ := fun x hx hxK => (show 0 < h x from hK hxK).ne' hx
  obtain ⟨ψ₁, hψ₁, hψv⟩ := hχ.exists_subtype hhc hedge
  have hψb : ∀ x, h x.1 = 0 → ψ₁ x = x := fun x hx => by
    obtain ⟨H, -, -, h1, hA⟩ := hψ₁
    exact congrArg Prod.snd ((h1 x).symm.trans (hA 1 x (hedge hx)))
  set ψ := φ.trans ψ₁
  have himg : ψ '' T = ψ₁ '' T₁ := by
    rw [hT₁, ← image_comp]
    rfl
  have hT'' : χ '' T' = Subtype.val '' (ψ '' T ∩ manifoldInterior 3 {x // 0 ≤ h x}) := by
    rw [himg]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy₀, hyT⟩ := hmem.1 hy
      refine hmem.2 ⟨?_, ⟨⟨y, hy₀.le⟩, hyT, Subtype.ext (hψv _)⟩⟩
      have h1 := hψv ⟨y, hy₀.le⟩
      rw [← h1]
      exact (ψ₁ _).2.lt_of_ne fun e0 =>
        hy₀.ne' (congrArg (fun v => h v.1) (ψ₁.injective (hψb _ e0.symm)) ▸ e0.symm)
    · intro hz
      obtain ⟨hz₀, w, hw, e⟩ := hmem.1 hz
      refine ⟨w.1, hmem.2 ⟨w.2.lt_of_ne fun e0 => ?_, hw⟩,
        (hψv w).symm.trans (congrArg Subtype.val e)⟩
      rw [hψb w e0.symm] at e
      exact hz₀.ne (e0.trans (congrArg (fun v => h v.1) e))
  rw [hT''] at C₁ hcirc₁ hno
  -- the common points are off the edge
  have hoff : ∀ x ∈ S ∩ ψ '' T, 0 < h x.1 := by
    rw [himg]
    rintro x ⟨hxS, w, hw, rfl⟩
    refine (ψ₁ w).2.lt_of_ne fun e0 => ?_
    have hwe : ψ₁ w = w := ψ₁.injective (hψb _ e0.symm)
    rw [hwe] at e0 hxS
    exact e0.not_lt ((hpos w).1 (hint ⟨hw, hxS⟩))
  have hclopen : ∀ γ : C(Circle, {x // 0 ≤ h x}), Injective γ → range γ ⊆ S ∩ ψ '' T →
      IsClopen (Subtype.val ⁻¹' range γ : Set ↥(S ∩ ψ '' T)) := by
    intro γ hγ hr
    convert (C₁.isClopen_of_mem_circlesIn hY (c := range fun w => (γ w).1)
      ⟨⟨fun w => (γ w).1, by fun_prop⟩, fun a b e => hγ (Subtype.ext e), rfl,
        range_subset_iff.2 fun w => ⟨⟨hmem.2 ⟨hoff _ (hr ⟨w, rfl⟩), (hr ⟨w, rfl⟩).1⟩,
          hmem.2 ⟨hoff _ (hr ⟨w, rfl⟩), (hr ⟨w, rfl⟩).2⟩⟩, hoff _ (hr ⟨w, rfl⟩)⟩⟩).preimage
      (f := fun w : ↥(S ∩ ψ '' T) => (⟨w.1.1,
        ⟨hmem.2 ⟨hoff _ w.2, w.2.1⟩, hmem.2 ⟨hoff _ w.2, w.2.2⟩⟩, hoff _ w.2⟩ :
        ↥(S' ∩ Subtype.val '' (ψ '' T ∩ manifoldInterior 3 {x // 0 ≤ h x}) ∩ O)))
      (by fun_prop) using 1
    ext w
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  have hcircX : ∀ x ∈ S ∩ ψ '' T, ∃ γ : C(Circle, {x // 0 ≤ h x}),
      Injective γ ∧ x ∈ range γ ∧ range γ ⊆ S ∩ ψ '' T ∧
      IsClopen (Subtype.val ⁻¹' range γ : Set ↥(S ∩ ψ '' T)) := by
    intro x hx
    have hx₀ := hoff x hx
    obtain ⟨γ, hγ, ⟨u, hu⟩, hr⟩ := hcirc₁ x.1
      ⟨⟨hmem.2 ⟨hx₀, hx.1⟩, hmem.2 ⟨hx₀, hx.2⟩⟩, hx₀⟩
    have hγ₀ : ∀ w, 0 < h (γ w) := fun w => (hr ⟨w, rfl⟩).2
    have hsub : range (fun w => (⟨γ w, (hγ₀ w).le⟩ : {x // 0 ≤ h x})) ⊆ S ∩ ψ '' T :=
      range_subset_iff.2 fun w => ⟨(hmem.1 (hr ⟨w, rfl⟩).1.1).2, (hmem.1 (hr ⟨w, rfl⟩).1.2).2⟩
    exact ⟨⟨fun w => ⟨γ w, (hγ₀ w).le⟩, by fun_prop⟩, fun a b e => hγ (congrArg Subtype.val e),
      ⟨u, Subtype.ext hu⟩, hsub, hclopen _ (fun a b e => hγ (congrArg Subtype.val e)) hsub⟩
  refine ⟨ψ, hφ.trans (hψ₁.mono (fun x hx => hedge hx : {x : {x // 0 ≤ h x} | h x.1 = 0} ⊆ Subtype.val ⁻¹' Kᶜ)), hoff, ⟨C₁⟩,
    fun x hx => (hcircX x hx).imp fun γ hγ => ⟨hγ.1, hγ.2.1, hγ.2.2.1⟩, ?_⟩
  suffices hinj : Canon.IsPi1Injective (S ∩ ψ '' T) from
    ⟨hinj, fun γ hγ hr => Canon.IsPi1Injective.not_nullhomotopic_circle hinj hγ hr (hclopen γ hγ hr)⟩
  have hSp := hS.isProperlyEmbeddedSurface
  refine Canon.IsPi1Injective.of_circles_of_no_disc
    (Y := S ∩ manifoldInterior 3 {x // 0 ≤ h x}) ?_ ?_
    (fun x hx => ⟨hx.1, (hpos x).2 (hoff x hx)⟩) hcircX ?_
  · intro y
    let i : C(↥(S ∩ manifoldInterior 3 {x // 0 ≤ h x}), S) :=
      ⟨inclusion inter_subset_left, continuous_inclusion _⟩
    let j : C(S, {x // 0 ≤ h x}) := ⟨Subtype.val, continuous_subtype_val⟩
    have h12 : Injective (FundamentalGroup.map (j.comp i) y) := fun a b e => by
      refine hSp.interior_inclusion_injective y (hSinj (i y) ?_)
      induction a using Path.Homotopic.Quotient.ind
      induction b using Path.Homotopic.Quotient.ind
      exact e
    exact h12
  · intro y
    have := hS.isFreeGroup_fundamentalGroup hSmeet (⟨y.1, y.2.1⟩ : S)
    have := Canon.isMulTorsionFree_of_isFreeGroup (G := FundamentalGroup S ⟨y.1, y.2.1⟩)
    exact (hSp.interior_inclusion_injective y).isMulTorsionFree _
  rintro ⟨F, hFc, hFm, hFi, hFA⟩
  refine hno ⟨fun z => (F z).1, continuous_subtype_val.comp_continuousOn hFc,
    fun z hz => ⟨mem_image_of_mem _ (hFm hz), (hpos _).1 (hFm hz).2⟩,
    fun u hu v hv e => hFi hu hv (Subtype.ext e), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hmem.2 ⟨hoff _ (hFA ⟨u, hu, rfl⟩), (hFA ⟨u, hu, rfl⟩).2⟩

end Manifold3.SeifertIsotopy

end
