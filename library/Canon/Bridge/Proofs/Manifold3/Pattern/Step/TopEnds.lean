/-
A lifted side of finite index makes both copies of the surface carry the cut manifold.
-/
import Canon.Bridge.Proofs.Export.Manifold.SmoothModelThree
import Canon.Bridge.Proofs.Manifold3.Lifted.Rim
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.TopProduct
import Canon.Manifold3.Hyperbolisation.Proofs.TopPiece.Ends

/-!
# The ends of a cut along a connected surface

A manifold cut along a connected proper surface of negative Euler characteristic has two copies
of the surface as ends, and the rest of its boundary is a surface without discs, as the surface is
`π₁`-injective, and without spheres.  So if a lifted surface has finite index beside a lifted
piece, both ends carry the group of the cut manifold: the piece would be a product.

## Main results

* `Manifold3.IsSplitting.surjective_sides_of_relIndex_ne_zero`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology TopManifold MulAction
open scoped Manifold ContDiff Pointwise

universe u

namespace Manifold3.IsSplitting

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] [T2Space X] [CompactSpace X']
  {q : X' → X} {A B : Set X'} {C : Canon.TwoSidedCut X}

omit [T2Space X] [CompactSpace X'] in
/-- The copies exchange their names. -/
theorem swap {S : Set X} (hq : IsSplitting q S A B) : IsSplitting q S B A where
  continuous := hq.continuous
  surjective := hq.surjective
  isClosed_left := hq.isClosed_right
  isClosed_right := hq.isClosed_left
  disjoint := hq.disjoint.symm
  image_left := hq.image_right
  image_right := hq.image_left
  injOn_left := hq.injOn_right
  injOn_right := hq.injOn_left
  preimage_eq := hq.preimage_eq.trans (union_comm _ _)
  injOn_compl := hq.injOn_compl
  boundary_eq := hq.boundary_eq.trans (union_right_comm _ _ _)

/-- The left copy is the surface. -/
theorem exists_leftHomeomorph (hq : IsSplitting q C.surface A B) :
    ∃ F : A ≃ₜ C.surface, ∀ y : A, (F y : X) = q y := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hq.isClosed_left.isCompact
  let f : A → C.surface := fun y => ⟨q y, hq.image_left.le (mem_image_of_mem q y.2)⟩
  have hf : Bijective f :=
    ⟨fun y y' h => Subtype.ext (hq.injOn_left y.2 y'.2 (congrArg Subtype.val h)), fun s => by
      obtain ⟨y, hy, hys⟩ := hq.image_left.ge s.2
      exact ⟨⟨y, hy⟩, Subtype.ext hys⟩⟩
  have hfc : Continuous f := (hq.continuous.comp continuous_subtype_val).subtype_mk _
  exact ⟨hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf), fun _ => rfl⟩

/-- The left copy is `π₁`-injective in the cut manifold. -/
theorem injective_map_left (hq : IsSplitting q C.surface A B)
    (hinj : Canon.IsPi1Injective C.surface) (a : A) : Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X')) a) := by
  obtain ⟨F, hF⟩ := hq.exists_leftHomeomorph
  intro g g' h
  refine (FundamentalGroup.map_homeomorph_bijective F a).1 (hinj (F a) ?_)
  have key : ∀ g : FundamentalGroup A a, FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, X)) (F a)
        (FundamentalGroup.map (F : C(A, C.surface)) a g) =
      (Path.Homotopic.Quotient.map (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X')) a g)
          ⟨q, hq.continuous⟩).cast (hF a) (hF a) := fun g => by
    induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hF (l t)))
  rw [key, key, h]

variable (hS : IsTopologicalManifold 2 C.surface)

include hS in
/-- The left copy is a surface with boundary on the rest of the boundary. -/
theorem left_end (hq : IsSplitting q C.surface A B) :
    IsTopologicalManifold 2 A ∧ boundary 2 A = Subtype.val ⁻¹' (q ⁻¹' boundary 3 X) := by
  obtain ⟨F, hF⟩ := hq.exists_leftHomeomorph
  refine ⟨hS.of_homeomorph F.symm, Set.ext fun a => ?_⟩
  rw [← mem_boundary_iff_of_isOpenEmbedding F.isOpenEmbedding a, ← C.mem_boundary_iff hS, hF]
  rfl

variable [CompactSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [ConnectedSpace X'] {W : Type} [TopologicalSpace W] [LocallyPathConnectedSpace W] {p : W → X}

include hS in
/-- **A side of finite index makes both ends carry the group.** -/
theorem surjective_sides_of_relIndex_ne_zero (hq : IsSplitting q C.surface A B)
    (hp : Canon.IsUniversalCover p) (hX : IsTopologicalManifold 3 X)
    (hX' : IsTopologicalManifold 3 X') (hor : Canon.IsOrientableManifold 3 X')
    (hc : IsConnected C.surface) (hb : (C.surface ∩ boundary 3 X).Nonempty)
    (hinj : Canon.IsPi1Injective C.surface) {χ : ℤ} (hχ : χ < 0)
    (hχS : Canon.HasEulerChar C.surface χ)
    (hsph : ∀ x ∈ boundary 3 X,
      IsEmpty (connectedComponentIn (boundary 3 X) x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {e v : W} (hv : p v ∉ C.surface)
    (hmeet : (closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v) ∩
      connectedComponentIn (p ⁻¹' C.surface) e).Nonempty)
    (hrel : (stabilizer (Canon.deckTransformations p)
        (connectedComponentIn (p ⁻¹' C.surface) e)).relIndex
      (stabilizer (Canon.deckTransformations p)
        (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v)) ≠ 0) :
    (∀ a : A, Surjective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X')) a)) ∧
      ∀ b : B, Surjective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X')) b) := by
  have := hX'.t2Space
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hc
  obtain ⟨s₀, hs₀, hs₀b⟩ := hb
  have hb' : ∀ s : C.surface, (connectedComponent s ∩ boundary 2 C.surface).Nonempty := fun s =>
    ⟨⟨s₀, hs₀⟩, PreconnectedSpace.connectedComponent_eq_univ s ▸ mem_univ _,
      (C.mem_boundary_iff hS ⟨s₀, hs₀⟩).1 hs₀b⟩
  obtain ⟨S', hS', a, hfi⟩ := hq.exists_finiteIndex_side hp hX' hX hS hb' hinj hv hmeet hrel
  suffices key : ∀ (A B : Set X'), IsSplitting q C.surface A B → ∀ a : A,
      (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X')) a).range.FiniteIndex →
      (∀ a : A, Surjective
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X')) a)) ∧
        ∀ b : B, Surjective
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X')) b) by
    rcases hS' with rfl | rfl
    exacts [key _ _ hq a hfi, (key _ _ hq.swap a hfi).symm]
  clear! S' A B
  intro S' B hq a hfi
  obtain ⟨Y, _, _, _, ⟨κ⟩⟩ := Export.exists_halfSpaceModel_of_isTopologicalManifold hX'
  let _ : ChartedSpace (EuclideanHalfSpace 3) X' := κ.isLocalHomeomorph.pullbackChartedSpace
  have : IsManifold (𝓡∂ 3) ∞ X' := κ.isLocalHomeomorph.isManifold_pullbackChartedSpace _ _
  obtain ⟨F₀, hF₀⟩ := hq.exists_leftHomeomorph
  obtain ⟨F₁, hF₁⟩ := hq.swap.exists_leftHomeomorph
  obtain ⟨hA2, hbA⟩ := hq.left_end hS
  obtain ⟨hB2, hbB⟩ := hq.swap.left_end hS
  set R := q ⁻¹' boundary 3 X
  have hR : IsClosed R := (TopManifold.isClosed_boundary_of_forall_exists_chart
    hX.exists_halfSpace_chart).preimage hq.continuous
  have hR2 := hq.isTopologicalManifold_rim hX' hX hS
  have hbR := hq.boundary_rim hX' hX hS
  rw [hA2.boundary_eq_other] at hbA
  rw [hB2.boundary_eq_other] at hbB
  rw [hR2.boundary_eq_other] at hbR
  have hbd : Canon.manifoldBoundary 3 X' = S' ∪ R ∪ B := by
    rw [← hX'.boundary_eq_other, hq.boundary_eq, union_comm R S']
  have hcA : IsConnected S' := isConnected_iff_connectedSpace.2
    (F₀.symm.surjective.connectedSpace F₀.symm.continuous)
  have hcB : IsConnected B := isConnected_iff_connectedSpace.2
    (F₁.symm.surjective.connectedSpace F₁.symm.continuous)
  have hχA : Canon.HasEulerChar S' χ := hχS.of_homeomorph F₀.symm
  have hχB : Canon.HasEulerChar B χ := hχS.of_homeomorph F₁.symm
  have hinjA := hq.injective_map_left hinj
  have hinjB := hq.swap.injective_map_left hinj
  have hχR : ∀ y ∈ R, ∀ w : ℤ, Canon.HasEulerChar (connectedComponentIn R y) w → w ≤ 0 := by
    intro y hy w hw
    by_contra! hpos
    rcases Canon.sphere_or_contractible_end hor hbd hq.isClosed_left hq.isClosed_right hR
        hq.disjoint hA2.toOther hB2.toOther hR2.toOther hbA hbB hbR hcA hcB hinjA hinjB hy hw hpos
      with ⟨hdis, ⟨φ⟩⟩ | ⟨S, S'', hcase, -, -, -, -, hcontr⟩
    · -- a sphere off the ends is a component of the old boundary
      set K := connectedComponentIn R y
      have hKc : IsClosed K := (Canon.component_facts hR hR2.toOther hy).1
      have hoff : ∀ z ∈ K, q z ∉ C.surface := fun z hz h =>
        disjoint_left.1 hdis hz (hq.preimage_eq.le h)
      have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
      have himg : connectedComponentIn (boundary 3 X) (q y) = q '' K := by
        refine Subset.antisymm ?_ ?_
        · set J := connectedComponentIn (boundary 3 X) (q y)
          have hsurf : IsClosed (q '' ((R ∩ (S' ∪ B)) ∪ (R \ K))) := by
            refine hq.continuous.isClosedMap _ (IsClosed.union
              (hR.inter (hq.isClosed_left.union hq.isClosed_right)) ?_)
            obtain ⟨-, hKo, -, -⟩ := Canon.component_facts hR hR2.toOther hy
            convert hR.isClosedEmbedding_subtypeVal.isClosedMap _ hKo.isClosed_compl using 1
            ext z
            simp [R, K]
          have hcov : J ⊆ q '' K ∪ q '' ((R ∩ (S' ∪ B)) ∪ (R \ K)) := fun z hz => by
            obtain ⟨z', rfl⟩ := hq.surjective z
            by_cases hzK : z' ∈ K
            · exact .inl (mem_image_of_mem q hzK)
            · exact .inr (mem_image_of_mem q
                (.inr ⟨connectedComponentIn_subset (boundary 3 X) (q y) hz, hzK⟩))
          have hdisj : Disjoint (q '' K) (q '' ((R ∩ (S' ∪ B)) ∪ (R \ K))) :=
            disjoint_left.2 fun z ⟨k, hk, hkz⟩ ⟨r, hr, hrz⟩ => by
              have hr' : r ∈ R ∧ q r ∉ C.surface := ⟨hr.elim And.left And.left,
                hrz.trans hkz.symm ▸ hoff k hk⟩
              have hkr : k = r := hq.injOn_compl (hoff k hk) hr'.2 (hkz.trans hrz.symm)
              subst hkr
              rcases hr with ⟨-, h⟩ | ⟨-, h⟩
              · exact disjoint_left.1 hdis hk h
              · exact h hk
          intro z hz
          by_contra hzK
          obtain ⟨u, -, hu, hu'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
            _ _ (hKc.isCompact.image hq.continuous).isClosed hsurf hcov
            ⟨q y, mem_connectedComponentIn (show q y ∈ boundary 3 X from hy),
              mem_image_of_mem q (mem_connectedComponentIn hy)⟩
            ⟨z, hz, (hcov hz).resolve_left hzK⟩
          exact disjoint_left.1 hdisj hu hu'
        · exact (isPreconnected_connectedComponentIn.image q
            hq.continuous.continuousOn).subset_connectedComponentIn
            (mem_image_of_mem q (mem_connectedComponentIn hy))
            (image_subset_iff.2 (connectedComponentIn_subset R y))
      let f : K → ↥(connectedComponentIn (boundary 3 X) (q y)) :=
        fun z => ⟨q z, himg.ge (mem_image_of_mem q z.2)⟩
      have hf : Bijective f := ⟨fun z z' h => Subtype.ext (hq.injOn_compl (hoff z z.2)
          (hoff z' z'.2) (congrArg Subtype.val h)), fun z => by
        obtain ⟨k, hk, hkz⟩ := himg.le z.2
        exact ⟨⟨k, hk⟩, Subtype.ext hkz⟩⟩
      have hfc : Continuous f := (hq.continuous.comp continuous_subtype_val).subtype_mk _
      exact (hsph (q y) hy).false
        ((hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)).symm.trans φ)
    · have hcS : Canon.HasEulerChar S χ := by
        rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
      have := hcS.unique Canon.hasEulerChar_of_contractible
      omega
  obtain ⟨h₀, h₁⟩ := Canon.bijective_map_ends_of_finiteIndex hor hbd hq.isClosed_left
    hq.isClosed_right hR hq.disjoint hA2.toOther hB2.toOther hR2.toOther hbA hbB hbR hcA hcB
    (F₀.trans F₁.symm) hχ hχA hχR hinjA hinjB a
  exact ⟨fun x => (h₀ x).2, fun x => (h₁ x).2⟩

end Manifold3.IsSplitting

end
