/-
Spaces modelled on convex sets: local exactness of cocycles and finite generation over cyclic
coverings.
-/
import Canon.Lemmas.CyclicCover.FiniteChart
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.SingularCohomology.Reindex

/-!
# Spaces modelled on convex sets

Let every point of a space `X` lie in the domain of a chart with values in a convex subset of a
real normed space, as in a manifold with boundary and in its boundary.  Then `X` is locally path
connected, every `1`-cocycle is exact near every point, and, when `X` is compact and Hausdorff,
the homology of every infinite cyclic covering of `X` is shift finitely generated.  Covering
spaces are modelled on the same convex sets.

## Main results

* `Knot.CassonGordon.locallyPathConnectedSpace_of_convexModel`.
* `Knot.CassonGordon.exists_primitive_near`.
* `Knot.CassonGordon.isShiftFG_top_of_convexModel`.
* `Knot.CassonGordon.convexModel_of_isLocalHomeomorph`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology

noncomputable section

namespace Knot.CassonGordon

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {C : Set F}

/-- The preimage of a nonempty convex set inside the target of a chart with values in a convex
set is contractible. -/
theorem contractibleSpace_preimage_of_convex (Φ : OpenPartialHomeomorph X C) {K : Set F}
    (hK : Convex ℝ K) (hne : K.Nonempty) (hKC : K ⊆ C)
    (hKt : ∀ c : C, (c : F) ∈ K → c ∈ Φ.target) :
    ContractibleSpace ↥(Φ.source ∩ Φ ⁻¹' (Subtype.val ⁻¹' K)) := by
  let e : ↥(Φ.source ∩ Φ ⁻¹' (Subtype.val ⁻¹' K)) ≃ₜ K :=
    { toFun := fun y => ⟨(Φ y : F), y.2.2⟩
      invFun := fun k => ⟨Φ.symm ⟨k, hKC k.2⟩, Φ.map_target (hKt _ k.2), by
        rw [Set.mem_preimage, Set.mem_preimage, Φ.right_inv (hKt _ k.2)]
        exact k.2⟩
      left_inv := fun y => Subtype.ext (Φ.left_inv y.2.1)
      right_inv := fun k => Subtype.ext
        (show ((Φ (Φ.symm ⟨k, hKC k.2⟩) : C) : F) = k by rw [Φ.right_inv (hKt _ k.2)])
      continuous_toFun := (continuous_subtype_val.comp
        (Φ.continuousOn.comp_continuous continuous_subtype_val fun y => y.2.1)).subtype_mk _
      continuous_invFun := (Φ.continuousOn_symm.comp_continuous
        (continuous_subtype_val.subtype_mk fun k => hKC k.2) fun k => hKt _ k.2).subtype_mk _ }
  have := hK.contractibleSpace hne
  exact e.contractibleSpace

variable (hX : ∀ x : X, ∃ (C : Set F), Convex ℝ C ∧
  ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
include hX

/-- Every point has arbitrarily small contractible open neighbourhoods. -/
theorem exists_contractible_subset {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ s ∧ ContractibleSpace U := by
  obtain ⟨C, hC, Φ, hx⟩ := hX x
  obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 hs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Φ.isOpen_inter_preimage_symm hO) (Φ x)
    ⟨Φ.map_source hx, by rwa [Set.mem_preimage, Φ.left_inv hx]⟩
  refine ⟨_, Φ.isOpen_inter_preimage
      ((Metric.isOpen_ball.preimage continuous_subtype_val) :
        IsOpen (Subtype.val ⁻¹' Metric.ball (Φ x : F) r)), ⟨hx, Metric.mem_ball_self hr⟩,
    fun y hy => hOs ?_, ?_⟩
  · have h := (hball hy.2).2
    rwa [Set.mem_preimage, Φ.left_inv hy.1] at h
  · have heq : Φ.source ∩ Φ ⁻¹' (Subtype.val ⁻¹' Metric.ball (Φ x : F) r) =
        Φ.source ∩ Φ ⁻¹' (Subtype.val ⁻¹' (Metric.ball (Φ x : F) r ∩ C)) := by
      simp
    rw [heq]
    exact contractibleSpace_preimage_of_convex Φ ((convex_ball _ r).inter hC)
      ⟨Φ x, Metric.mem_ball_self hr, (Φ x).2⟩ Set.inter_subset_right fun c hc => (hball hc.1).1

/-- A space modelled on convex sets is locally path connected. -/
theorem locallyPathConnectedSpace_of_convexModel : LocallyPathConnectedSpace X := by
  refine LocallyPathConnectedSpace.of_bases (ι := Set X)
    (p := fun x U => IsOpen U ∧ x ∈ U ∧ ContractibleSpace U) (s := fun _ U => U)
    (fun x => ⟨fun t => ⟨fun ht => ?_, fun ⟨U, ⟨hU, hxU, _⟩, hUt⟩ =>
      Filter.mem_of_superset (hU.mem_nhds hxU) hUt⟩⟩) fun x U hU => ?_
  · obtain ⟨U, hU, hxU, hUt, hc⟩ := exists_contractible_subset hX ht
    exact ⟨U, ⟨hU, hxU, hc⟩, hUt⟩
  · have := hU.2.2
    exact isPathConnected_iff_pathConnectedSpace.2 inferInstance

/-- **Every cocycle of degree one is exact near every point.** -/
theorem exists_primitive_near {G : Type} [AddCommGroup G] {a : singularCochain X G 1}
    (ha : a ∈ singularCocyclesB ℤ X G 1) (x : X) :
    ∃ U ∈ 𝓝 x, ∃ f : X → G, ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌,
      (∀ s, toMap e s ∈ U) →
        a e = f (toMap e (stdSimplex.vertex 1)) - f (toMap e (stdSimplex.vertex 0)) := by
  classical
  obtain ⟨U, hU, hxU, -, hc⟩ := exists_contractible_subset hX (Filter.univ_mem : _ ∈ 𝓝 x)
  have : Subsingleton (singularCohomologyB ℤ U G 1) := subsingleton_singularCohomology_one ℤ U G
  let r := singularCocycleMap ℤ G 1 (subsetInclusion U) ⟨a, ha⟩
  have h : (r : singularCochain U G 1) ∈ SingularCochain.oneCoboundaries U G := by
    have h1 := singularCohomologyB.mk_eq_zero_iff.1
      (Subsingleton.elim (α := singularCohomologyB ℤ U G 1) (Submodule.Quotient.mk r) 0)
    exact (singularCoboundaries_one_eq ℤ U G).le h1
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨U, hU.mem_nhds hxU,
    fun y => if hy : y ∈ U then ψ (ofMap (ContinuousMap.const _ ⟨y, hy⟩)) else 0, fun e he => ?_⟩
  have key : ∀ (i : Fin 2) (j : Fin 2), Fin.succAbove i 0 = j →
      (TopCat.toSSet.obj (TopCat.of U)).δ i (restrictSimplex e he) =
        ofMap (ContinuousMap.const _ ⟨toMap e (stdSimplex.vertex j), he _⟩) := fun i j hij =>
    ext_toMap fun z => Subtype.ext (by
      rw [toMap_ofMap, δ_eq_reindex, reindex, toMap_ofMap]
      refine (toMap_restrictSimplex e he _).trans (congrArg (toMap e) ?_)
      rw [Subsingleton.elim z (stdSimplex.vertex 0)]
      exact (stdSimplex.map_vertex _ _).trans (congrArg _ hij))
  have h1 := hψ (restrictSimplex e he)
  rw [coe_singularCocycleMap, singularCochainMap_apply,
    key 0 1 rfl, key 1 0 rfl] at h1
  simp only [dif_pos (he _)]
  rw [← h1]
  exact congrArg a (singularSimplexMap_restrictSimplex e he).symm

open CyclicCovering in
/-- **Finite generation over a compact space modelled on convex sets.** -/
theorem isShiftFG_top_of_convexModel [T2Space X] [CompactSpace X] {E : Type} [TopologicalSpace E]
    [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) (k : ℕ) :
    (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y,
            hp.continuous_const_vadd 1⟩)).hom.toAddMonoidHom := by
  classical
  have hnear : IsShiftFiniteNear hp id (Set.univ : Set X) := by
    refine isShiftFiniteNear_of_forall_exists_isOpen hp continuous_id isCompact_univ fun x _ => ?_
    obtain ⟨C, hC, Φ, hx⟩ := hX x
    refine ⟨Φ.source, Φ.open_source, hx, fun L hLs _ hL => ?_⟩
    refine isShiftFiniteNear_of_forall_exists_isShiftFinite hp _ fun N hN hLN => ?_
    have hball : ∀ y ∈ L, ∃ r : ℝ, 0 < r ∧
        Metric.ball (Φ y) r ⊆ Φ.target ∩ Φ.symm ⁻¹' N := fun y hy =>
      Metric.isOpen_iff.1 (Φ.isOpen_inter_preimage_symm hN) (Φ y)
        ⟨Φ.map_source (hLs hy), by rw [Set.mem_preimage, Φ.left_inv (hLs hy)]; exact hLN hy⟩
    choose! r hr hrN using hball
    let V : X → Set X := fun y => Φ.source ∩ Φ ⁻¹' (Subtype.val ⁻¹' Metric.ball (Φ y : F) (r y))
    have hVo : ∀ y, IsOpen (V y) := fun y =>
      Φ.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_subtype_val)
    obtain ⟨t, htL, ht⟩ := hL.elim_nhds_subcover V fun y hy =>
      (hVo y).mem_nhds ⟨hLs hy, Metric.mem_ball_self (hr y hy)⟩
    refine ⟨⋃ y ∈ t, V y, isOpen_biUnion fun y _ => hVo y, ht, ?_, ?_⟩
    · refine Set.iUnion₂_subset fun y hy z hz => ?_
      have h := (hrN y (htL y hy) hz.2).2
      rwa [Set.mem_preimage, Φ.left_inv hz.1] at h
    let 𝒢 : Set (Set X) := Set.ofPred fun G => ∃ O : Set F, IsOpen O ∧ Convex ℝ O ∧
      (∀ c : C, (c : F) ∈ O → c ∈ Φ.target) ∧ G = Φ.source ∩ Φ ⁻¹' (Subtype.val ⁻¹' O)
    have h𝒢 : ∀ G ∈ 𝒢, IsOpen G ∧ IsShiftFinite hp G := by
      rintro _ ⟨O, hO, hOc, hOt, rfl⟩
      refine ⟨Φ.isOpen_inter_preimage (hO.preimage continuous_subtype_val), ?_⟩
      rw [show Φ.source ∩ Φ ⁻¹' (Subtype.val ⁻¹' O) = Φ.source ∩ Φ ⁻¹' (Subtype.val ⁻¹' (O ∩ C))
        by simp]
      rcases (O ∩ C).eq_empty_or_nonempty with h0 | hne
      · rw [h0, Set.preimage_empty, Set.preimage_empty, Set.inter_empty]
        exact isShiftFinite_empty hp
      · refine isShiftFinite_of_isSimpleOpen hp ⟨?_, ?_⟩
        · simpa using Φ.isOpen_inter_preimage (hO.preimage continuous_subtype_val)
        · exact contractibleSpace_preimage_of_convex Φ (hOc.inter hC) hne Set.inter_subset_right
            fun c hc => hOt c hc.1
    have hinter : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ∩ G' ∈ 𝒢 := by
      rintro _ ⟨O, hO, hOc, hOt, rfl⟩ _ ⟨O', hO', hOc', -, rfl⟩
      refine ⟨O ∩ O', hO.inter hO', hOc.inter hOc', fun c hc => hOt c hc.1, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      tauto
    rw [Set.preimage_id, show ⋃ y ∈ t, V y = ⋃₀ ((t.image V : Finset (Set X)) : Set (Set X)) by
      rw [Finset.coe_image, Set.sUnion_image]; rfl]
    refine isShiftFinite_sUnion hp h𝒢 hinter _ fun G hG => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hG)
    exact ⟨_, Metric.isOpen_ball, convex_ball _ _, fun c hc => (hrN y (htL y hy) hc).1, rfl⟩
  refine isShiftFG_top_of_isShiftFinite_univ hp (fun k => ?_) k
  obtain ⟨N', -, hN', hsub, hfg⟩ := hnear Set.univ isOpen_univ subset_rfl
  obtain rfl : N' = Set.univ := Set.univ_subset_iff.1 hN'
  exact (hfg k).mono fun x _ => ⟨x, preimageHomologyMap_self _ k x⟩

/-- A space over `X` by a local homeomorphism is modelled on the same convex sets. -/
theorem convexModel_of_isLocalHomeomorph {E : Type} [TopologicalSpace E] {p : E → X}
    (hp : IsLocalHomeomorph p) (y : E) :
    ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph E C, y ∈ Φ.source := by
  obtain ⟨e, hy, rfl⟩ := hp y
  obtain ⟨C, hC, Φ, hΦ⟩ := hX (e y)
  exact ⟨C, hC, e.trans Φ, hy, hΦ⟩

end Knot.CassonGordon
