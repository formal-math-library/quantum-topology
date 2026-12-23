/-
Correcting a diffeomorphism on the components without boundary.
-/
import Canon.Lemmas.BordismPresentation.Signature.Laws.Regroup
import Canon.Lemmas.Bordism.TwoGluingSegments
import Canon.Lemmas.BordismPresentation.Signature.Parts
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Correcting a diffeomorphism on closed components

A diffeomorphism between two manifolds which receive maps from a third, local diffeomorphisms in
the interior, can be changed on the components without boundary so that it matches the two maps up
to components.  For bordisms between bordisms the new map still respects the four collars.

## Main results

* `BordismPresentation.Signature.exists_diffeomorph_of_closedPart`: for manifolds.
* `BordismPresentation.Signature.exists_diffeomorph_matching`: for bordisms.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

section Part

variable {X : Type*} [TopologicalSpace X] (S : Set X)

/-- The points whose component does not meet the set `S`. -/
def partAway : Set X :=
  {z | ∀ b ∈ S, z ∉ connectedComponent b}

/-- The part away from a set is made of components. -/
theorem partAway_mem_iff {a b : X} (h : a ∈ connectedComponent b) :
    a ∈ partAway S ↔ b ∈ partAway S := by
  have hab : connectedComponent a = connectedComponent b := (connectedComponent_eq h).symm
  simp only [partAway, mem_ofPred_eq]
  refine forall₂_congr fun c _ => not_congr ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [connectedComponent_eq hc, hab]
    exact mem_connectedComponent
  · rw [connectedComponent_eq hc]
    exact h

/-- The part away from a set is open and closed. -/
theorem isClopen_partAway [LocallyConnectedSpace X] : IsClopen (partAway S) := by
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun z hz => ?_),
    isOpen_iff_forall_mem_open.2 fun z hz => ?_⟩ <;>
  refine ⟨connectedComponent z, fun a ha => ?_, isOpen_connectedComponent,
    mem_connectedComponent⟩
  · exact fun h => hz ((partAway_mem_iff S ha).1 h)
  · exact (partAway_mem_iff S ha).2 hz

end Part

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W Z Z' : Type} [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace Z']
  [ChartedSpace H W] [ChartedSpace H Z] [ChartedSpace H Z']
  [IsManifold I ∞ W] [IsManifold I ∞ Z] [IsManifold I ∞ Z']
  [CompactSpace W] [T2Space Z] [LocallyConnectedSpace W] [LocallyConnectedSpace Z]
  {oW : Orientation I W} {oZ : Orientation I Z} {oZ' : Orientation I Z'}

omit [IsManifold I ∞ W] [IsManifold I ∞ Z] [LocallyConnectedSpace Z] in
/-- A map which is a local diffeomorphism in the interior, carries boundary points to components
with boundary and meets every component maps the part without boundary onto that of the
target. -/
theorem mem_partAway_boundary_iff {j : W → Z}
    (hj : ∀ w, I.IsInteriorPoint w → IsLocalDiffeomorphAt I I ∞ j w) (hjc : Continuous j)
    (hbd : ∀ w ∈ I.boundary W, j w ∉ partAway (I.boundary Z)) (w : W) :
    j w ∈ partAway (I.boundary Z) ↔ w ∈ partAway (I.boundary W) := by
  refine ⟨fun h b hb hwb => hbd b hb
    ((partAway_mem_iff _ (mem_connectedComponent_map hjc hwb)).1 h), fun h b hb hwb => ?_⟩
  have hint : ∀ a ∈ connectedComponent w, I.IsInteriorPoint a := fun a ha =>
    (I.isInteriorPoint_or_isBoundaryPoint a).resolve_right fun hab =>
      (partAway_mem_iff _ ha).2 h a hab mem_connectedComponent
  have hopen : IsOpen (j '' connectedComponent w) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨e, he, hje⟩ := hj a (hint a ha)
    refine Filter.mem_of_superset ((e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (e.open_source.inter isOpen_connectedComponent) inter_subset_left).mem_nhds
        ⟨a, ⟨he, ha⟩, (hje he).symm⟩) ?_
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, hc.2, hje hc.1⟩
  have hclosed : IsClosed (j '' connectedComponent w) :=
    (isClosed_connectedComponent.isCompact.image hjc).isClosed
  obtain ⟨a, ha, hab⟩ : b ∈ j '' connectedComponent w :=
    IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ ⟨w, mem_connectedComponent, rfl⟩
      ((connectedComponent_eq hwb) ▸ mem_connectedComponent)
  subst hab
  exact Set.disjoint_left.1 I.disjoint_interior_boundary
    (((hj a (hint a ha)).isInteriorPoint_iff (by simp)).1 (hint a ha)) hb

omit [IsManifold I ∞ W] [IsManifold I ∞ Z] [LocallyConnectedSpace Z] in
/-- The part without boundary of the target is the image of that of the source. -/
theorem image_partAway_boundary {j : W → Z}
    (hj : ∀ w, I.IsInteriorPoint w → IsLocalDiffeomorphAt I I ∞ j w) (hjc : Continuous j)
    (hbd : ∀ w ∈ I.boundary W, j w ∉ partAway (I.boundary Z))
    (hcov : ∀ z, ∃ w, j w ∈ connectedComponent z) :
    j '' partAway (I.boundary W) = partAway (I.boundary Z) := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact (mem_partAway_boundary_iff hj hjc hbd w).2 hw
  have hK := isClopen_partAway (I.boundary W)
  have hopen : IsOpen (j '' partAway (I.boundary W)) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have hai : I.IsInteriorPoint a := (I.isInteriorPoint_or_isBoundaryPoint a).resolve_right
      fun hab => ha a hab mem_connectedComponent
    obtain ⟨e, he, hje⟩ := hj a hai
    refine Filter.mem_of_superset ((e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (e.open_source.inter hK.2) inter_subset_left).mem_nhds ⟨a, ⟨he, ha⟩, (hje he).symm⟩) ?_
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, hc.2, hje hc.1⟩
  obtain ⟨w, hw⟩ := hcov z
  exact IsClopen.connectedComponent_subset
    ⟨(hK.1.isCompact.image hjc).isClosed, hopen⟩
    ⟨w, (mem_partAway_boundary_iff hj hjc hbd w).1 ((partAway_mem_iff _ hw).2 hz), rfl⟩
    ((connectedComponent_eq hw) ▸ mem_connectedComponent)

variable [T2Space Z']

/-- **Correction on the components without boundary.**  The new map is `ψ` on every component
which meets the boundary, and carries `j w` into the component of `j' w`. -/
theorem exists_diffeomorph_of_closedPart (ψ : Z ≃ₘ^∞⟮I, I⟯ Z') (hψ : oZ.Preserves oZ' ψ)
    {j : W → Z} {j' : W → Z'} (hjc : Continuous j) (hjc' : Continuous j')
    (hji : Injective j) (hji' : Injective j')
    (hj : ∀ w, I.IsInteriorPoint w → IsLocalDiffeomorphAt I I ∞ j w ∧ oW.PreservesAt oZ j w)
    (hj' : ∀ w, I.IsInteriorPoint w → IsLocalDiffeomorphAt I I ∞ j' w ∧ oW.PreservesAt oZ' j' w)
    (hbd : ∀ w ∈ I.boundary W, ∃ b ∈ I.boundary Z,
      j w ∈ connectedComponent b ∧ j' w ∈ connectedComponent (ψ b))
    (hcov : ∀ z, ∃ w, j w ∈ connectedComponent z)
    (hcov' : ∀ z, ∃ w, j' w ∈ connectedComponent z) :
    ∃ χ : Z ≃ₘ^∞⟮I, I⟯ Z', oZ.Preserves oZ' χ ∧
      (∀ z, z ∉ partAway (I.boundary Z) → χ z = ψ z) ∧
      ∀ w, χ (j w) ∈ connectedComponent (j' w) := by
  classical
  have hψb : ∀ z, ψ z ∈ I.boundary Z' ↔ z ∈ I.boundary Z := fun z =>
    ((ψ.isLocalDiffeomorph z).isBoundaryPoint_iff (by simp)).symm
  have hψU : ∀ z, ψ z ∈ partAway (I.boundary Z') ↔ z ∈ partAway (I.boundary Z) := fun z => by
    refine ⟨fun h b hb hzb => h (ψ b) ((hψb b).2 hb)
      (mem_connectedComponent_map ψ.continuous hzb), fun h b hb hzb => ?_⟩
    obtain ⟨a, rfl⟩ := ψ.surjective b
    refine h a ((hψb a).1 hb) ?_
    have := mem_connectedComponent_map ψ.symm.continuous hzb
    rw [ψ.symm_apply_apply] at this
    exact ψ.symm_apply_apply a ▸ this
  have hb₁ : ∀ w ∈ I.boundary W, j w ∉ partAway (I.boundary Z) := fun w hw h => by
    obtain ⟨b, hb, hwb, -⟩ := hbd w hw
    exact h b hb hwb
  have hb₂ : ∀ w ∈ I.boundary W, j' w ∉ partAway (I.boundary Z') := fun w hw h => by
    obtain ⟨b, hb, -, hwb⟩ := hbd w hw
    exact h (ψ b) ((hψb b).2 hb) hwb
  have hU := image_partAway_boundary (fun w hw => (hj w hw).1) hjc hb₁ hcov
  have hU' := image_partAway_boundary (fun w hw => (hj' w hw).1) hjc' hb₂ hcov'
  let f : Z → Z' := fun z =>
    if h : z ∈ j '' partAway (I.boundary W) then j' h.choose else ψ z
  have hf₁ : ∀ w ∈ partAway (I.boundary W), f (j w) = j' w := fun w hw => by
    have h : j w ∈ j '' partAway (I.boundary W) := ⟨w, hw, rfl⟩
    simp only [f, dif_pos h]
    rw [hji h.choose_spec.2]
  have hf₂ : ∀ z, z ∉ partAway (I.boundary Z) → f z = ψ z := fun z hz => dif_neg (hU ▸ hz)
  have hbij : Bijective f := by
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · by_cases ha : a ∈ partAway (I.boundary Z) <;> by_cases hb : b ∈ partAway (I.boundary Z)
      · rw [← hU] at ha hb
        obtain ⟨v, hv, rfl⟩ := ha
        obtain ⟨w, hw, rfl⟩ := hb
        rw [hf₁ v hv, hf₁ w hw] at hab
        rw [hji' hab]
      · rw [← hU] at ha
        obtain ⟨v, hv, rfl⟩ := ha
        rw [hf₁ v hv, hf₂ b hb] at hab
        exact absurd ((hψU b).1 (hab ▸ hU' ▸ ⟨v, hv, rfl⟩)) hb
      · rw [← hU] at hb
        obtain ⟨v, hv, rfl⟩ := hb
        rw [hf₁ v hv, hf₂ a ha] at hab
        exact absurd ((hψU a).1 (hab.symm ▸ hU' ▸ ⟨v, hv, rfl⟩)) ha
      · rw [hf₂ a ha, hf₂ b hb] at hab
        exact ψ.injective hab
    · by_cases hz : z ∈ partAway (I.boundary Z')
      · rw [← hU'] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact ⟨j w, hf₁ w hw⟩
      · obtain ⟨a, rfl⟩ := ψ.surjective z
        exact ⟨a, hf₂ a fun h => hz ((hψU a).2 h)⟩
  have hloc : ∀ z, IsLocalDiffeomorphAt I I ∞ f z ∧ oZ.PreservesAt oZ' f z := fun z => by
    by_cases hz : z ∈ partAway (I.boundary Z)
    · rw [← hU] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hwi : I.IsInteriorPoint w := (I.isInteriorPoint_or_isBoundaryPoint w).resolve_right
        fun h => hw w h mem_connectedComponent
      have hev : ∀ᶠ u in 𝓝 w, f (j u) = j' u :=
        Filter.eventually_of_mem ((isClopen_partAway _).2.mem_nhds hw) hf₁
      have hd := isLocalDiffeomorphAt_of_eventually_comp_eq (hj w hwi).1 (hj' w hwi).1 hev
      exact ⟨hd, Orientation.PreservesAt.of_comp_right (hj w hwi).2
        ((hj' w hwi).2.congr_of_eventuallyEq (hev.mono fun u hu => hu.symm))
        (hd.mdifferentiableAt (by simp)) ((hj w hwi).1.mdifferentiableAt (by simp))⟩
    · have hev : f =ᶠ[𝓝 z] ψ :=
        Filter.eventually_of_mem ((isClopen_partAway _).compl.2.mem_nhds hz) hf₂
      exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq (ψ.isLocalDiffeomorph z) hev.symm,
        (hψ z).congr_of_eventuallyEq hev.symm⟩
  refine ⟨(show IsLocalDiffeomorph I I ∞ f from fun z => (hloc z).1).diffeomorphOfBijective hbij,
    fun z => (hloc z).2, hf₂, fun w => ?_⟩
  show f (j w) ∈ connectedComponent (j' w)
  by_cases hw : w ∈ partAway (I.boundary W)
  · rw [hf₁ w hw]
    exact mem_connectedComponent
  simp only [partAway, mem_ofPred_eq, not_forall, not_not] at hw
  obtain ⟨b, hb, hwb⟩ := hw
  obtain ⟨a, ha, hja, hja'⟩ := hbd b hb
  have hjw := mem_connectedComponent_trans (mem_connectedComponent_map hjc hwb) hja
  rw [hf₂ _ fun h => h a ha hjw]
  have hj'w := mem_connectedComponent_trans (mem_connectedComponent_map hjc' hwb) hja'
  rw [← connectedComponent_eq hj'w]
  exact mem_connectedComponent_map ψ.continuous hjw

/-- **Correction of a diffeomorphism of bordisms.**  The new map still respects the four collars
and carries `j p` into the component of `j' p`, as soon as this can be arranged at the boundary
and both maps meet every component. -/
theorem exists_diffeomorph_matching {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T : BordismB M N} {M' N' : ClosedOrientedManifold m} {S' T' : BordismB M' N'}
    {W : TwoBordism S' T'} {Z Z' : TwoBordism S T}
    (ψ : Z.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Z'.carrier)
    (hψ : Z.orientation.Preserves Z'.orientation ψ) {ε : ℝ}
    (hs : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      ψ (Z.sourceCollar p) = Z'.sourceCollar p)
    (ht : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      ψ (Z.targetCollar p) = Z'.targetCollar p)
    (hin : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
      ψ (Z.inCollar p) = Z'.inCollar p)
    (hout : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
      ψ (Z.outCollar p) = Z'.outCollar p)
    {j : W.carrier → Z.carrier} {j' : W.carrier → Z'.carrier} (hjc : Continuous j)
    (hjc' : Continuous j') (hji : Injective j) (hji' : Injective j')
    (hj : ∀ w, ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsInteriorPoint w →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j w ∧
        W.orientation.PreservesAt Z.orientation j w)
    (hj' : ∀ w, ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsInteriorPoint w →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j' w ∧
        W.orientation.PreservesAt Z'.orientation j' w)
    (hbd : ∀ w ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier,
      ∃ b ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary Z.carrier,
        j w ∈ connectedComponent b ∧ j' w ∈ connectedComponent (ψ b))
    (hcov : ∀ z, ∃ w, j w ∈ connectedComponent z)
    (hcov' : ∀ z, ∃ w, j' w ∈ connectedComponent z) :
    ∃ χ : Z.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Z'.carrier,
      Z.orientation.Preserves Z'.orientation χ ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        χ (Z.sourceCollar p) = Z'.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
        χ (Z.targetCollar p) = Z'.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
        χ (Z.inCollar p) = Z'.inCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
        χ (Z.outCollar p) = Z'.outCollar p) ∧
      ∀ w, χ (j w) ∈ connectedComponent (j' w) := by
  have hlc : ∀ (X : Type) [TopologicalSpace X]
      [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) X],
      LocallyConnectedSpace X := fun X _ _ => by
    have hI := ((𝓡∂ 1).prod (𝓡∂ (m + 1))).isClosedEmbedding.isEmbedding.toHomeomorph
    have := ((𝓡∂ 1).prod (𝓡∂ (m + 1))).convex_range.locallyPathConnectedSpace
    have := hI.locallyConnectedSpace
    exact ChartedSpace.locallyConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) X
  have := hlc W.carrier
  have := hlc Z.carrier
  obtain ⟨χ, hχ, hoff, hmatch⟩ :=
    exists_diffeomorph_of_closedPart ψ hψ hjc hjc' hji hji' hj hj' hbd hcov hcov'
  -- a collar joins each of its points to the boundary
  have key : ∀ {F : Type} [TopologicalSpace F] {c : EuclideanHalfSpace 1 × F → Z.carrier},
      Continuous c → (∀ y, c (halfLineMk 0, y) ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary Z.carrier) →
      ∀ p, c p ∉ partAway (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary Z.carrier) :=
    fun {F} _ {c} hc h0 p h => h _ (h0 p.2) (by
      have := mem_connectedComponent_map (f := fun t : ℝ => c (halfLineMk t, p.2))
        (hc.comp (continuous_halfLineMk.prodMk continuous_const)) (b := 0) (a := halfLineCoord p.1)
        (PreconnectedSpace.connectedComponent_eq_univ (0 : ℝ) ▸ mem_univ _)
      rwa [halfLineMk_coord] at this)
  have h0 : (halfLineMk 0).1 0 = 0 := (halfLine_coord_eq_zero_iff _).2 rfl
  refine ⟨χ, hχ, fun p hp => (hoff _ ?_).trans (hs p hp), fun p hp => (hoff _ ?_).trans (ht p hp),
    fun p hp => (hoff _ ?_).trans (hin p hp), fun p hp => (hoff _ ?_).trans (hout p hp), hmatch⟩
  on_goal 1 => refine key Z.forget.continuous_sourceCollar (fun y => ?_) p
  on_goal 2 => refine key Z.forget.continuous_targetCollar (fun y => ?_) p
  on_goal 3 => refine key Z.forget.continuous_inCollar (fun y => ?_) p
  on_goal 4 => refine key Z.forget.continuous_outCollar (fun y => ?_) p
  all_goals rw [Z.boundary_eq]
  exacts [Or.inl (Or.inl ⟨_, h0, rfl⟩), Or.inl (Or.inr ⟨_, h0, rfl⟩),
    Or.inr (Or.inl ⟨_, h0, rfl⟩), Or.inr (Or.inr ⟨_, h0, rfl⟩)]

end BordismPresentation.Signature

end
