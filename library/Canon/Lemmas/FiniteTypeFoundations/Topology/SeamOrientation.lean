/-
The fundamental class of two oriented manifolds glued along a surface in their boundaries.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamHomology
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.RelativeFundamentalClass
import Canon.Lemmas.TopManifold.RelativeFundamentalClassSum

/-!
# The orientation of a glued manifold

Let two compact manifolds with fundamental classes be glued along surfaces in their boundaries
which get opposite classes from the two sides.  The sum of the two classes, a class modulo the
boundary and the seam, then comes from a class of the glued manifold modulo its boundary, and
this class is a fundamental class: at an interior point of a piece it is that of the piece, and
the interior of a connected manifold is connected.

Route: two exact sequences of pairs in place of that of a triple.

## Main results

* `FiniteTypeFoundations.IsSeamGluing.exists_fundamentalClass`: the glued class.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations.IsSeamGluing

variable {F A B P : Type} [TopologicalSpace F] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace P] {α : C(F, A)} {β : C(F, B)} {jA : C(A, P)} {jB : C(B, P)}
  (h : IsSeamGluing α β jA jB)

include h

/-- The boundary of the first piece lies in the boundary of the glued space and the seam. -/
theorem mapsTo_boundary_left :
    MapsTo jA (boundary 3 A) (boundary 3 P ∪ jA '' range α) := fun u hu => by
  by_cases hr : u ∈ range α
  · exact Or.inr ⟨u, hr, rfl⟩
  · exact Or.inl (h.isTopologicalManifold.2.symm.subset
      (Or.inl ⟨u, ⟨hu, fun hm => hr (image_subset_range _ _ hm)⟩, rfl⟩))

/-- The boundary of the second piece lies in the boundary of the glued space and the seam. -/
theorem mapsTo_boundary_right :
    MapsTo jB (boundary 3 B) (boundary 3 P ∪ jA '' range α) := fun v hv => by
  by_cases hr : v ∈ range β
  · obtain ⟨x, rfl⟩ := hr
    exact Or.inr ⟨α x, ⟨x, rfl⟩, h.glue x⟩
  · exact Or.inl (h.isTopologicalManifold.2.symm.subset
      (Or.inr ⟨v, ⟨hv, fun hm => hr (image_subset_range _ _ hm)⟩, rfl⟩))

/-- The part of the boundary of the first piece outside the interior of the seam lies in the
boundary of the glued space. -/
theorem mapsTo_outside_left :
    MapsTo jA (boundary 3 A \ α '' (boundary 2 F)ᶜ) (boundary 3 P) := fun u hu =>
  h.isTopologicalManifold.2.symm.subset (Or.inl ⟨u, hu, rfl⟩)

/-- The part of the boundary of the second piece outside the interior of the seam lies in the
boundary of the glued space. -/
theorem mapsTo_outside_right :
    MapsTo jB (boundary 3 B \ β '' (boundary 2 F)ᶜ) (boundary 3 P) := fun v hv =>
  h.isTopologicalManifold.2.symm.subset (Or.inr ⟨v, hv, rfl⟩)

/-- The local homology of the first piece at an interior point is that of the glued space. -/
theorem bijective_map_local {u : A} (hu : u ∉ boundary 3 A)
    (hm : MapsTo jA ({u}ᶜ : Set A) ({jA u}ᶜ : Set P)) :
    Function.Bijective (relativeHomology.map ℤ jA (subset_univ ({u}ᶜ : Set A))
      (subset_univ ({jA u}ᶜ : Set P)) (mapsTo_univ _ _) hm 3).hom := by
  have := h.t2Space
  have := h.left.isTopologicalManifold.t2Space
  have hY : IsClosed (boundary 3 A) := isClosed_boundary_of_forall_exists_chart fun x =>
    h.left.isTopologicalManifold.exists_halfSpace_chart x
  have hjY : IsOpen (jA '' (boundary 3 A)ᶜ) := by
    have := h.isOpen_union_image hY.isOpen_compl (isOpen_empty (X := B)) fun x =>
      iff_of_false (fun a => a (h.left.range_subset ⟨x, rfl⟩)) (notMem_empty _)
    rwa [image_empty, union_empty] at this
  let ι : C(↥(boundary 3 A)ᶜ, A) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hY.isOpen_compl.isOpenEmbedding_subtypeVal
  have hjι : IsOpenEmbedding (jA.comp ι) := by
    refine ⟨h.isClosedEmbedding_left.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    convert hjY using 1
    ext z
    exact ⟨fun ⟨w, hw⟩ => ⟨w.1, w.2, hw⟩, fun ⟨w, hw, e⟩ => ⟨⟨w, hw⟩, e⟩⟩
  let w₀ : ↥(boundary 3 A)ᶜ := ⟨u, hu⟩
  have hm₁ : MapsTo ι ({w₀}ᶜ : Set ↥(boundary 3 A)ᶜ) ({u}ᶜ : Set A) :=
    fun w hw e => hw (Subtype.ext e)
  have hm₂ : MapsTo (jA.comp ι) ({w₀}ᶜ : Set ↥(boundary 3 A)ᶜ) ({jA u}ᶜ : Set P) :=
    fun w hw e => hw (Subtype.ext (h.injective_left e))
  have h1 := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ ι hι w₀
    isClosed_singleton hm₁ 3
  have h2 := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ (jA.comp ι) hjι w₀
    isClosed_singleton hm₂ 3
  rw [relativeHomology.map_comp ℤ ι jA (subset_univ _) (subset_univ ({u}ᶜ : Set A))
    (subset_univ ({jA u}ᶜ : Set P)) (mapsTo_univ _ _) hm₁
    (mapsTo_univ _ _) hm 3, ModuleCat.hom_comp, LinearMap.coe_comp] at h2
  exact (Function.Bijective.of_comp_iff _ h1).1 h2

/-- **The fundamental class of the glued manifold.**  If the fundamental classes of the pieces
give opposite classes to the seam, their sum modulo the boundary and the seam comes from a
fundamental class of the glued manifold. -/
theorem exists_fundamentalClass [ConnectedSpace A] [ConnectedSpace B] [Nonempty F]
    {zA : relativeHomology ℤ (univ : Set A) (boundary 3 A) (subset_univ _) 3}
    (hzA : ∀ u (hu : u ∉ boundary 3 A),
      Submodule.span ℤ {(pairRestriction ℤ (boundary 3 A) u hu).hom zA} = ⊤)
    {zB : relativeHomology ℤ (univ : Set B) (boundary 3 B) (subset_univ _) 3}
    (ζ : relativeHomology ℤ (univ : Set F) (boundary 2 F) (subset_univ _) 2)
    (hαU : MapsTo α univ (boundary 3 A))
    (hαB : MapsTo α (boundary 2 F) (boundary 3 A \ α '' (boundary 2 F)ᶜ))
    (hA : (relativeHomology.fromAbsolute ℤ (boundary 3 A) _ sdiff_subset 2).hom
      ((relativeHomology.boundary ℤ univ (boundary 3 A) (subset_univ _) 2).hom zA) =
        (relativeHomology.map ℤ α (subset_univ _) sdiff_subset hαU hαB 2).hom ζ)
    (hβU : MapsTo β univ (boundary 3 B))
    (hβB : MapsTo β (boundary 2 F) (boundary 3 B \ β '' (boundary 2 F)ᶜ))
    (hB : (relativeHomology.fromAbsolute ℤ (boundary 3 B) _ sdiff_subset 2).hom
      ((relativeHomology.boundary ℤ univ (boundary 3 B) (subset_univ _) 2).hom zB) =
        -(relativeHomology.map ℤ β (subset_univ _) sdiff_subset hβU hβB 2).hom ζ)
    (hm : MapsTo (ContinuousMap.id P) (boundary 3 P) (boundary 3 P ∪ jA '' range α)) :
    ∃ z : relativeHomology ℤ (univ : Set P) (manifoldBoundary 3 P) (subset_univ _) 3,
      (∃ μ, IsRelativeFundamentalClass μ z) ∧
      (relativeHomology.map ℤ (ContinuousMap.id P) (subset_univ _) (subset_univ _)
          (mapsTo_univ _ _) hm 3).hom z =
        (relativeHomology.map ℤ jA (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
          h.mapsTo_boundary_left 3).hom zA +
        (relativeHomology.map ℤ jB (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
          h.mapsTo_boundary_right 3).hom zB := by
  set K : Set P := boundary 3 P ∪ jA '' range α with hK
  set pA := relativeHomology.map ℤ jA (subset_univ (boundary 3 A)) (subset_univ K)
    (mapsTo_univ _ _) h.mapsTo_boundary_left 3
  set pB := relativeHomology.map ℤ jB (subset_univ (boundary 3 B)) (subset_univ K)
    (mapsTo_univ _ _) h.mapsTo_boundary_right 3
  set c := pA.hom zA + pB.hom zB with hc
  have hPK : boundary 3 P ⊆ K := subset_union_left
  -- the boundary of the sum dies modulo the boundary
  have push : ∀ {C : Type} [TopologicalSpace C] (γ : C(F, C)) (j : C(C, P))
      (hjY : MapsTo j (boundary 3 C) K) (hjO : MapsTo j (boundary 3 C \ γ '' (boundary 2 F)ᶜ)
        (boundary 3 P)) (hγU : MapsTo γ univ (boundary 3 C))
      (hγB : MapsTo γ (boundary 2 F) (boundary 3 C \ γ '' (boundary 2 F)ᶜ))
      (w : relativeHomology ℤ (univ : Set C) (boundary 3 C) (subset_univ _) 3),
      (relativeHomology.fromAbsolute ℤ K (boundary 3 P) hPK 2).hom
        ((relativeHomology.boundary ℤ univ K (subset_univ _) 2).hom
          ((relativeHomology.map ℤ j (subset_univ _) (subset_univ K) (mapsTo_univ _ _) hjY
            3).hom w)) =
      (relativeHomology.map ℤ j sdiff_subset hPK hjY hjO 2).hom
        ((relativeHomology.fromAbsolute ℤ (boundary 3 C) _ sdiff_subset 2).hom
          ((relativeHomology.boundary ℤ univ (boundary 3 C) (subset_univ _) 2).hom w)) := by
    intro C _ γ j hjY hjO hγU hγB w
    have e1 := congrArg (fun φ => φ.hom w) (relativeHomology.boundary_naturality ℤ j
      (subset_univ (boundary 3 C)) (subset_univ K) (mapsTo_univ _ _) hjY 2)
    have e2 := congrArg
      (fun φ => φ.hom ((relativeHomology.boundary ℤ univ (boundary 3 C) (subset_univ _) 2).hom w))
      (relativeHomology.fromAbsolute_naturality ℤ j
        (sdiff_subset : boundary 3 C \ γ '' (boundary 2 F)ᶜ ⊆ boundary 3 C) hPK hjY hjO 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1 e2
    rw [← e1, e2]
  have hseam : MapsTo (jA.comp α) (boundary 2 F) (boundary 3 P) :=
    h.mapsTo_outside_left.comp hαB
  have hd : (relativeHomology.fromAbsolute ℤ K (boundary 3 P) hPK 2).hom
      ((relativeHomology.boundary ℤ univ K (subset_univ _) 2).hom c) = 0 := by
    rw [hc, map_add, map_add, push α jA h.mapsTo_boundary_left h.mapsTo_outside_left hαU hαB zA,
      push β jB h.mapsTo_boundary_right h.mapsTo_outside_right hβU hβB zB, hA, hB, map_neg,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← relativeHomology.map_comp,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← relativeHomology.map_comp]
    exact add_neg_eq_zero.2 (congrArg (fun φ => φ.hom ζ) (relativeHomology.map_congr ℤ
      (ContinuousMap.ext h.glue : jA.comp α = jB.comp β) (subset_univ (boundary 2 F)) hPK
      _ _ _ _ 2))
  -- lift the sum to a class modulo the boundary
  have hid : MapsTo (ContinuousMap.id P) (univ : Set P) univ := mapsTo_univ _ _
  obtain ⟨w, hw⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ K (boundary 3 P) hPK 2 _).1 hd
  have hincl : inclusionHomologyMap ℤ K (boundary 3 P) hPK 2 ≫
      inclusionHomologyMap ℤ univ K (subset_univ _) 2 =
        inclusionHomologyMap ℤ univ (boundary 3 P) (subset_univ _) 2 := by
    rw [inclusionHomologyMap, inclusionHomologyMap, inclusionHomologyMap,
      ← HomologicalComplex.homologyMap_comp, inclusionChainMap, inclusionChainMap,
      inclusionChainMap, ← Functor.map_comp]
    rfl
  have hw0 : (inclusionHomologyMap ℤ univ (boundary 3 P) (subset_univ _) 2).hom w = 0 := by
    rw [← hincl, ModuleCat.hom_comp, LinearMap.comp_apply, hw]
    exact (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ _ _ _ 2 _).2 ⟨c, rfl⟩
  obtain ⟨z₁, hz₁⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ _ _ _ 2 _).1 hw0
  set res := relativeHomology.map ℤ (ContinuousMap.id P) (subset_univ (boundary 3 P))
    (subset_univ K) hid hm 3
  have hdiff : (relativeHomology.boundary ℤ univ K (subset_univ _) 2).hom
      (c - res.hom z₁) = 0 := by
    have e := congrArg (fun φ => φ.hom z₁) (relativeHomology.boundary_naturality ℤ
      (ContinuousMap.id P) (subset_univ (boundary 3 P)) (subset_univ K) hid hm 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
    rw [map_sub, sub_eq_zero, ← hw, ← e, hz₁]
    rfl
  obtain ⟨v, hv⟩ := (relativeHomology.boundary_eq_zero_iff ℤ _ _ _ 2 _).1 hdiff
  let z : relativeHomology ℤ (univ : Set P) (manifoldBoundary 3 P) (subset_univ _) 3 :=
    z₁ + (relativeHomology.fromAbsolute ℤ univ (boundary 3 P) (subset_univ _) 3).hom v
  have hz : res.hom z = c := by
    show res.hom (z₁ + _) = c
    rw [map_add, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      relativeHomology.fromAbsolute_comp_map_id, hv, add_sub_cancel]
  refine ⟨z, ?_, hz⟩
  -- the class is a generator at an interior point of the first piece
  have := h.compactSpace
  have := h.t2Space
  have := h.left.compactSpace
  have := h.connectedSpace
  obtain ⟨hX, hbd⟩ := h.isTopologicalManifold
  have hY : IsClosed (boundary 3 P) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  obtain ⟨x₀⟩ := ‹Nonempty F›
  obtain ⟨G, -, hG, -⟩ := exists_push_off_boundary h.left.isTopologicalManifold
  set u := G (α x₀, 1)
  have hu : u ∉ boundary 3 A := hG _
  have huB : jA u ∉ range jB := fun ⟨b, hb⟩ => by
    obtain ⟨x, hx, -⟩ := h.meet u b hb.symm
    exact hu (h.left.range_subset ⟨x, hx.symm⟩)
  have huP : jA u ∉ boundary 3 P := fun hp => by
    rcases hbd.subset hp with ⟨u', hu', e⟩ | ⟨b, -, e⟩
    · exact hu (h.injective_left e ▸ hu'.1)
    · exact huB ⟨b, e⟩
  have huK : jA u ∉ K := by
    rintro (hp | ⟨u', ⟨x, rfl⟩, e⟩)
    · exact huP hp
    · exact hu (h.injective_left e ▸ h.left.range_subset ⟨x, rfl⟩)
  have hKx : MapsTo (ContinuousMap.id P) K ({jA u}ᶜ : Set P) := fun y hy e => huK (e ▸ hy)
  have hju : MapsTo jA ({u}ᶜ : Set A) ({jA u}ᶜ : Set P) := fun y hy e => hy (h.injective_left e)
  have hres : (pairRestriction ℤ (boundary 3 P) (jA u) huP).hom z =
      (relativeHomology.map ℤ jA (subset_univ ({u}ᶜ : Set A)) (subset_univ ({jA u}ᶜ : Set P))
        (mapsTo_univ _ _) hju 3).hom ((pairRestriction ℤ (boundary 3 A) u hu).hom zA) := by
    have e1 : pairRestriction ℤ (boundary 3 P) (jA u) huP (n := 3) =
        res ≫ relativeHomology.map ℤ (ContinuousMap.id P) (subset_univ K)
          (subset_univ ({jA u}ᶜ : Set P)) (mapsTo_univ _ _) hKx 3 :=
      (relativeHomology.map_id_comp_map_id ℤ _ _ _ _ _ _ _ _ _ 3).symm
    rw [e1, ModuleCat.hom_comp, LinearMap.comp_apply, hz, hc, map_add,
      relativeHomology.map_id_map_eq_zero_of_notMem_range ℤ jB h.mapsTo_boundary_right huB hKx 3,
      add_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]
    exact congrArg (fun φ => φ.hom zA) (relativeHomology.map_comp_map_eq ℤ jA
      (ContinuousMap.id P) (ContinuousMap.id A) jA rfl (subset_univ (boundary 3 A))
      (subset_univ K) (subset_univ ({u}ᶜ : Set A)) (subset_univ ({jA u}ᶜ : Set P))
      (mapsTo_univ _ _) h.mapsTo_boundary_left (mapsTo_univ _ _) hKx (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val ⟨u, hu⟩) (mapsTo_univ _ _) hju 3)
  have hgen : Submodule.span ℤ {(pairRestriction ℤ (boundary 3 P) (jA u) huP).hom z} = ⊤ := by
    rw [hres]
    exact LinearMap.span_singleton_apply_eq_top _ (h.bijective_map_local hu hju).2 (hzA u hu)
  have hall := span_pairRestriction_eq_top_of_isPreconnected ℤ hX hY
    (isPreconnected_compl_boundary hX) z huP hgen
  obtain ⟨μ, hμ⟩ := exists_rOrientation_of_span_map_eq_top
    (B := manifoldBoundary 3 P) hY z fun x => hall x.1 x.2
  exact ⟨μ, fun x => (hμ x).symm⟩

end FiniteTypeFoundations.IsSeamGluing
