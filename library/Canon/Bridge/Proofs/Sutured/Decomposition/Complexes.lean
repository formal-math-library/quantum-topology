/-
The complex of a decomposed diagram is that of the outer generators.
-/
import Canon.Bridge.Proofs.Sutured.Decomposition.DomainBijection
import Canon.Lemmas.RiemannSurface.LocalBiholomorphism
import Canon.Lemmas.Sutured.CappedDiagram.Counts
import Canon.Lemmas.Sutured.Decomposition.CountedDomains
import Canon.Lemmas.Sutured.Decomposition.OuterGenerators
import Canon.Lemmas.Sutured.Decomposition.PicturePairs

/-!
# The complexes over a nice picture

When the differential of a diagram and of the decomposed diagram count, modulo two, the domains
of index one that are non-negative and vanish in the outer regions, as generic paths do for nice
diagrams, a nice picture identifies the complex of the decomposed diagram with that of the outer
generators: projection is a bijection of the generators, and both sets of domains are in bijection
with the domains of index one in the picture.

## Main results

* `Sutured.BalancedDiagram.NicePicture.LiftedPair.not_isCompact_regionOf`: a region over a marked
  point has non-compact closure.
* `Sutured.BalancedDiagram.NicePicture.nonempty_homologyModTwo_equiv`: the isomorphism.
-/

noncomputable section

open Set Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram.NicePicture

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {N : NicePicture D C}

namespace LiftedPair

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] (L : N.LiftedPair T)

/-- **A region over a marked point has non-compact closure**: its image contains the whole outer
region of the marked point. -/
theorem not_isCompact_regionOf {z : T} (hz : L.proj z ∈ N.marked) :
    ¬IsCompact (closure (L.pair.regionOf z)) := by
  intro hK
  obtain ⟨p, hp⟩ := L.mem_range z
  have hout := N.mem_outerRegions p (hp.symm ▸ hz)
  refine (D.mem_outerRegions_iff_not_isCompact hout.1).1 hout ?_
  set R := connectedComponentIn (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ p
  have hsub : N.inclusion '' R ⊆ N.coarse.off := by
    rintro _ ⟨r, hr, rfl⟩
    have hrU := connectedComponentIn_subset _ _ hr
    refine N.coarse.mem_off_iff.2 fun c hc => hrU ?_
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hc
    cases c
    · rw [N.coarse_false] at ht
      exact Or.inl (mem_iUnion.2 ⟨i, t, N.injective ht⟩)
    · rw [N.coarse_true] at ht
      exact Or.inr (mem_iUnion.2 ⟨i, t, N.injective ht⟩)
  have hc := L.isLocalDiffeomorph.isLocalHomeomorph.continuous
  set A := L.proj '' L.pair.regionOf z
  set B := L.proj '' closure (L.pair.regionOf z)
  have hB : IsCompact B := hK.image hc
  have hzoff : z ∈ L.pair.off :=
    Sheet.mem_off_of_mem_off L.curve_eq (N.marked_subset_coarse_off hz)
  have hRA : R ⊆ N.inclusion ⁻¹' A := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      ((L.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (L.pair.isOpen_regionOf z)).preimage
        N.isOpenEmbedding.continuous) ⟨p, mem_connectedComponentIn hout.1, ?_⟩ ?_
    · exact ⟨z, mem_connectedComponentIn hzoff, hp.symm⟩
    rintro r ⟨hr, hrR⟩
    have hrB : N.inclusion r ∈ B :=
      closure_minimal (image_mono subset_closure) hB.isClosed
        ((N.isOpenEmbedding.continuous.closure_preimage_subset A) hr)
    obtain ⟨w, hw, hwr⟩ := hrB
    have hwoff : w ∈ L.pair.off :=
      Sheet.mem_off_of_mem_off L.curve_eq (hwr.symm ▸ hsub ⟨r, hrR, rfl⟩)
    obtain ⟨v, hvw, hvz⟩ := mem_closure_iff.1 hw _ (L.pair.isOpen_regionOf w)
      (mem_connectedComponentIn hwoff)
    refine ⟨w, ?_, hwr⟩
    have heq : L.pair.regionOf w = L.pair.regionOf z :=
      (connectedComponentIn_eq hvw).trans (connectedComponentIn_eq hvz).symm
    exact heq ▸ mem_connectedComponentIn hwoff
  refine IsCompact.of_isClosed_subset (N.isOpenEmbedding.isInducing.isCompact_preimage' hB
    (image_subset_iff.2 fun w _ => L.mem_range w)) isClosed_closure ?_
  exact closure_minimal (fun r hr => image_mono subset_closure (hRA hr))
    (hB.isClosed.preimage N.isOpenEmbedding.continuous)

variable [Nonempty T] {O : Set T}
  (hO : ∀ z, z ∈ O ↔ z ∈ L.pair.off ∧ ¬IsCompact (closure (L.pair.regionOf z)))
  {K : Set T} (hK : IsCompact K) (hKO : ∀ z ∈ L.pair.off, z ∉ K → z ∈ O)
include hO hK hKO

/-- The counted domains are those that vanish on the regions with non-compact closure. -/
theorem indexOneDomains_eq (x y : SymmetricProductSpace T D.size) :
    L.indexOneDomains x y =
      FloerAnalysis.indexOneDomains (L.pair.circles false) (L.pair.circles true) O x y := by
  ext f
  constructor
  · rintro ⟨hf, ⟨φ, hφ, hμ⟩, hpos, ⟨K', hK', hsupp⟩, -⟩
    refine ⟨hf, hpos, fun z hz => ?_, φ, hφ, hμ⟩
    by_contra hne
    obtain ⟨hoff, hnc⟩ := (hO z).1 hz
    refine hnc (hK'.of_isClosed_subset isClosed_closure
      (closure_minimal (fun w hw => ?_) hK'.isClosed))
    by_contra hwK
    exact hne (((L.pair.isRegionConstant_of_isDomain hφ) z hoff w hw).symm.trans
      (hsupp w (connectedComponentIn_subset _ _ hw) hwK))
  · rintro ⟨hf, hpos, hzero, φ, hφ, hμ⟩
    exact ⟨hf, ⟨φ, hφ, hμ⟩, hpos, ⟨K, hK, fun z hz hzK => hzero z (hKO z hz hzK)⟩,
      fun z hz => hzero z ((hO z).2 ⟨Sheet.mem_off_of_mem_off L.curve_eq
        (N.marked_subset_coarse_off hz), L.not_isCompact_regionOf hz⟩)⟩

end LiftedPair

section Count

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'} {E : BalancedDiagram γ'} [Nonempty E.Surface]
  (L : N.LiftedPair E.Surface)

/-- The domains of index one that vanish in the outer regions of a diagram over the picture are
as many as those in the picture. -/
theorem ncard_indexOneDomains
    (hU : Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper = L.pair.offᶜ)
    (T : SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper))
    {x y : SymmetricProductSpace E.Surface D.size}
    (hx : x ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
    (hy : y ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
    (hout : ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
      L.proj p ∉ closure (N.inclusion '' C.region))
    (hedge : ∀ b, C.freeEdge b ⊆ frontier C.region)
    (hsep : (∀ z ∈ (L.sheet false).source ∩ (L.sheet true).source, ∀ p ∈ interior C.region,
      L.proj z ≠ N.inclusion p) ∨ Function.Injective L.proj)
    (hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C.freeEdge b) :
    (FloerAnalysis.indexOneDomains (L.pair.circles false) (L.pair.circles true) E.outerRegions
        x y).ncard =
      (N.indexOneDomains (SymmetricProductSpace.map L.proj x)
        (SymmetricProductSpace.map L.proj y)).ncard := by
  obtain ⟨K, hK, -, hKO⟩ := E.exists_compact_inner T
  have hO : ∀ z, z ∈ E.outerRegions ↔
      z ∈ L.pair.off ∧ ¬IsCompact (closure (L.pair.regionOf z)) := by
    intro z
    have hreg : connectedComponentIn (Manifold3.circleSet E.lower ∪
        Manifold3.circleSet E.upper)ᶜ z = L.pair.regionOf z := by
      rw [hU, compl_compl]; rfl
    rw [← hreg]
    refine ⟨fun h => ⟨?_, (E.mem_outerRegions_iff_not_isCompact h.1).1 h⟩,
      fun h => (E.mem_outerRegions_iff_not_isCompact ?_).2 h.2⟩
    · have h1 := h.1
      rwa [hU, mem_compl_iff, not_not] at h1
    · rw [hU]; exact fun hn => hn h.1
  rw [← L.indexOneDomains_eq hO hK (fun z hz hzK => hKO z hzK (by rw [hU]; exact fun hn => hn hz))
    x y]
  have hb := L.bijOn_indexOneDomains hx hy hout hedge hsep hfree
  rw [← hb.image_eq, hb.injOn.ncard_image]

end Count

/-- The points of two tori carried by a homeomorphism. -/
def torusMapEquiv {T U : Type} [TopologicalSpace T] [TopologicalSpace U] {d : ℕ} (e : T ≃ₜ U)
    {a b : Fin d → Set T} {a' b' : Fin d → Set U} (ha : ∀ k, e '' a k = a' k)
    (hb : ∀ k, e '' b k = b' k) : ↥(torus a ∩ torus b) ≃ ↥(torus a' ∩ torus b') where
  toFun x := ⟨SymmetricProductSpace.map e x.1, by
    obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := x.2
    exact ⟨⟨e ∘ p, fun k => ha k ▸ mem_image_of_mem e (hp k), by
        rw [← hp', SymmetricProductSpace.map_mk]⟩,
      ⟨e ∘ q, fun k => hb k ▸ mem_image_of_mem e (hq k), by
        rw [← hq', SymmetricProductSpace.map_mk]⟩⟩⟩
  invFun x := ⟨SymmetricProductSpace.map e.symm x.1, by
    obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := x.2
    refine ⟨⟨e.symm ∘ p, fun k => ?_, by rw [← hp', SymmetricProductSpace.map_mk]⟩,
      ⟨e.symm ∘ q, fun k => ?_, by rw [← hq', SymmetricProductSpace.map_mk]⟩⟩
    · obtain ⟨z, hz, hzp⟩ := (ha k).symm ▸ hp k
      simpa [← hzp] using hz
    · obtain ⟨z, hz, hzp⟩ := (hb k).symm ▸ hq k
      simpa [← hzp] using hz⟩
  left_inv x := Subtype.ext <| by
    show SymmetricProductSpace.map e.symm (SymmetricProductSpace.map e x.1) = x.1
    rw [SymmetricProductSpace.map_map, e.symm_comp_self]
    exact SymmetricProductSpace.map_id' _
  right_inv x := Subtype.ext <| by
    show SymmetricProductSpace.map e (SymmetricProductSpace.map e.symm x.1) = x.1
    rw [SymmetricProductSpace.map_map, e.self_comp_symm]
    exact SymmetricProductSpace.map_id' _

variable (N)
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'} {D' : BalancedDiagram γ'} [Nonempty D'.Surface] [Nonempty D.Surface]

include N in
/-- **The complex of the decomposed diagram is that of the outer generators**, when both
paths count the domains. -/
theorem nonempty_homologyModTwo_equiv (hfr : frontier C.region = C.edgeA ∪ C.edgeB)
    (hlow : ∀ k, Disjoint (range (D.lower k)) C.edgeB)
    (hup : ∀ k, Disjoint (range (D.upper k)) C.edgeA) (hd : D'.size = D.size)
    (e : D'.Surface ≃ₜ C.Decomposed) (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e))
    (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
    (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
    (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (J : T.Path) (J' : T'.Path)
    (hcount : D.CountsDomains J.1 {x | ∀ p ∈ SymmetricProductSpace.points x.1, p ∉ C.region})
    (hcount' : D'.CountsDomains J'.1 univ) :
    Nonempty (D'.homologyModTwo T' J' ≃ₗ[ZMod 2] D.homologyModTwoOn T J
      {x | ∀ p ∈ SymmetricProductSpace.points x.1, p ∉ C.region}) := by
  have hε := RiemannSurfaceInverse.isLocalDiffeomorph_of_mdifferentiable
    (C.isLocalDiffeomorph_proj.isLocalHomeomorph.comp e.isLocalHomeomorph) he
  set L := N.decomposedPair e hε hlow hup with hL
  have hedge : ∀ b, C.freeEdge b ⊆ frontier C.region := fun b =>
    hfr ▸ C.freeEdge_subset b
  have hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C.freeEdge b := by
    rintro b i t ⟨p, hp, hpt⟩
    cases b
    · rw [N.coarse_false] at hpt
      exact disjoint_left.1 (hlow i) ⟨t, (N.injective hpt).symm⟩ hp
    · rw [N.coarse_true] at hpt
      exact disjoint_left.1 (hup i) ⟨t, (N.injective hpt).symm⟩ hp
  -- the circles of the decomposed pair
  have hcl : ∀ k, e '' L.pair.circles false k = C.lowerLift (range ∘ D.lower) k := fun k =>
    (N.circles_decomposedPair e hε hlow hup k).1
  have hcu : ∀ k, e '' L.pair.circles true k = C.upperLift (range ∘ D.upper) k := fun k =>
    (N.circles_decomposedPair e hε hlow hup k).2
  have hl' : ∀ k, (range ∘ D'.lower) k = L.pair.circles false (Fin.cast hd k) := fun k =>
    e.injective.image_injective ((hel k).trans (hcl _).symm)
  have hu' : ∀ k, (range ∘ D'.upper) k = L.pair.circles true (Fin.cast hd k) := fun k =>
    e.injective.image_injective ((heu k).trans (hcu _).symm)
  have hU : Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper = L.pair.offᶜ := by
    show _ = (((⋃ i, L.pair.circles false i) ∪ ⋃ i, L.pair.circles true i)ᶜ)ᶜ
    rw [compl_compl]
    refine congrArg₂ (· ∪ ·) (Subset.antisymm ?_ ?_) (Subset.antisymm ?_ ?_)
    · exact iUnion_subset fun k => (hl' k).subset.trans
        (subset_iUnion (L.pair.circles false) (Fin.cast hd k))
    · refine iUnion_subset fun k => ?_
      rw [show L.pair.circles false k = range (D'.lower (Fin.cast hd.symm k)) from
        (hl' (Fin.cast hd.symm k)).symm]
      exact subset_iUnion (fun j => range (D'.lower j)) _
    · exact iUnion_subset fun k => (hu' k).subset.trans
        (subset_iUnion (L.pair.circles true) (Fin.cast hd k))
    · refine iUnion_subset fun k => ?_
      rw [show L.pair.circles true k = range (D'.upper (Fin.cast hd.symm k)) from
        (hu' (Fin.cast hd.symm k)).symm]
      exact subset_iUnion (fun j => range (D'.upper j)) _
  -- the generators
  obtain ⟨Ψ, -, hΨ⟩ := FloerAnalysis.exists_equiv_indexOneDomains (S := D'.Surface) hd hl' hu'
  let G := {x : D.Generator | ∀ p ∈ SymmetricProductSpace.points x.1, p ∉ C.region}
  let Φ : D'.Generator ≃ ↥G := Ψ.trans ((torusMapEquiv e hcl hcu).trans
    (C.outerEquiv (range ∘ D.lower) (range ∘ D.upper)))
  have hproj : ∀ x, SymmetricProductSpace.map L.proj (Ψ x).1 =
      SymmetricProductSpace.map N.inclusion (Φ x).1.1 := by
    intro x
    show _ = SymmetricProductSpace.map N.inclusion
      (SymmetricProductSpace.map C.proj (SymmetricProductSpace.map e (Ψ x).1))
    rw [SymmetricProductSpace.map_map, SymmetricProductSpace.map_map]
    rfl
  unfold BalancedDiagram.homologyModTwo BalancedDiagram.homologyModTwoOn
  refine ComplexTransport.nonempty_differentialHomology_equiv (Finsupp.domLCongr Φ) fun v => ?_
  refine ComplexTransport.linearCombination_domLCongr Φ (fun x y => ?_) v
  rw [hcount _ (Φ x).2 _ (Φ y).2, hcount' x trivial y trivial, hΨ D'.outerRegions x y]
  congr 1
  have h₁ := ncard_indexOneDomains N.surfacePair ?_ T (Φ x).1.2 (Φ y).1.2 ?_ hedge
    (Or.inr N.injective_surfacePair) hfree
  · rw [ncard_indexOneDomains L hU T' (Ψ x).2 (Ψ y).2 ?_ hedge
      (Or.inl (N.sep_decomposedPair e hε hlow hup)) hfree, hproj x, hproj y]
    · exact h₁
    rintro p hp hmem
    have hr : C.proj (e p) ∈ C.region := N.mem_bounded_iff.1 hmem
    have key : ∀ w : D'.Generator, p ∈ SymmetricProductSpace.points (Ψ w).1 →
        C.proj (e p) ∈ SymmetricProductSpace.points (Φ w).1.1 := fun w hw => by
      show _ ∈ SymmetricProductSpace.points
        (SymmetricProductSpace.map C.proj (SymmetricProductSpace.map e (Ψ w).1))
      rw [SymmetricProductSpace.points_map, SymmetricProductSpace.points_map]
      exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hw)
    rcases hp with hp | hp
    exacts [(Φ x).2 _ (key x hp) hr, (Φ y).2 _ (key y hp) hr]
  · exact (compl_compl _).symm
  · rintro p hp hmem
    have hr := N.mem_bounded_iff.1 hmem
    rcases hp with hp | hp
    exacts [(Φ x).2 p hp hr, (Φ y).2 p hp hr]

end Sutured.BalancedDiagram.NicePicture
