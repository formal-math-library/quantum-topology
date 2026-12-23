/-
The components with boundary of a compressed tubed surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Annuli
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.Surface
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Minimal
import Canon.Bridge.Proofs.Manifold3.EssentialSystem
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam

/-!
# The components with boundary of a compressed tubed surface

If what compressing leaves within the first piece, with fewer circles of the slope than the split,
is boundary parallel, a component with boundary of an injective two-coloured surface whose trace
is deformed to the circles left by one tube, with the groups of its components inside that of the
first piece, is an annulus: it has exactly two of the circles and each of them generates its
group.

## Main results

* `CyclicSurgery.Split.exists_annulus_component`
* `CyclicSurgery.Split.nullhomotopic_circle_iff`
-/

open Set Function Topology Real FundamentalGroup
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace CyclicSurgery.Split

section

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- All circles are homotopic, so one is null-homotopic when another is. -/
theorem nullhomotopic_circle_iff (k : ℕ) :
    (S.circle k).Nullhomotopic ↔ (S.circle 0).Nullhomotopic := by
  have h : (S.circle 0).Homotopic (S.circle k) := ⟨{
    toFun := fun p => S.torus (p.2, Circle.exp (π * ((p.1 : ℝ) * k) / S.num))
    continuous_toFun := S.torus.continuous.comp (by fun_prop)
    map_zero_left := fun u => by simp [circle]
    map_one_left := fun u => by simp [circle] }⟩
  exact ⟨fun ⟨y, hy⟩ => ⟨y, h.trans hy⟩, fun ⟨y, hy⟩ => ⟨y, h.symm.trans hy⟩⟩

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  {τ : Circle × Circle → M} (hτ : IsEmbedding τ) {Ψ : Circle × Circle ≃ₜ Circle × Circle}
  (hP : ∀ q, S.torus q = τ (Ψ q)) {a b : ℤ}
  (hΨ : ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
    ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
  (hmin : ∀ G' : Set M, Canon.IsSmoothTwoSidedSurface G' → IsConnected G' →
    (G' ∩ range τ).Nonempty → HasSlope τ a b G' → Manifold3.IsPi1Injective G' →
    IsCompressedWithin τ a b G' S.pieceOne (2 * S.num) →
    Nat.card (ConnectedComponents (τ ⁻¹' G')) < 2 * S.num →
      Manifold3.IsBoundaryParallel G')
  (hess : ¬ (S.circle 0).Nullhomotopic)
  {l : ℕ} {T : Set M} (hT : Canon.IsSmoothTwoSidedSurface T) (hinj : Canon.IsPi1Injective T)
  {γ : S.otherCircles l → C(Circle, T)}
  (htrace : ∀ d : T, (d : M) ∈ range S.torus ↔ ∃ k, d ∈ range (γ k))
  (hγi : ∀ k, Injective (γ k))
  (hγd : ∀ k k', ∀ u v, γ k u = γ k' v → (k : ℕ) ≡ k' [MOD 2 * S.num])
  (hγp : ∀ k k' : S.otherCircles l, (k : ℕ) ≡ k' [MOD 2 * S.num] → γ k = γ k')
  (hL : ∀ k : S.otherCircles l, ∃ L : C(I × Circle, M),
    (∀ u, L (0, u) = S.circle k u ∧ L (1, u) = γ k u) ∧ ∀ p, L p ∈ range S.torus)
  (hwithin : ∀ p ∈ T, IsGroupWithin (connectedComponentIn T p) S.pieceOne)
  (hcol : IsTwoColoured T (range S.torus))

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] in
include hτ hP hΨ htrace hγi hγd hγp hL in
/-- A set in the trace has the slope, and meets the torus in fewer circles than the split. -/
theorem hasSlope_and_card_lt {G : Set M} (hG : G ⊆ T) (hc : ∀ k u, (γ k u : M) ∈ G →
      ∀ v, (γ k v : M) ∈ G) :
    HasSlope τ a b G ∧ Nat.card (ConnectedComponents (τ ⁻¹' G)) < 2 * S.num := by
  classical
  have hrange : range τ = range S.torus := by
    rw [show ⇑S.torus = τ ∘ Ψ from funext hP, Ψ.surjective.range_comp]
  -- one index for each circle
  let Idx := {i : Fin (2 * S.num) // (i : ℕ) ∈ S.otherCircles l}
  let circ : Idx → C(Circle, T) := fun i => γ ⟨i.1, i.2⟩
  have hn : 0 < 2 * S.num := by have := S.num_pos; omega
  have hcover : ∀ k, ∃ i : Idx, γ k = circ i := fun k => by
    have hmod := Nat.mod_modEq (k : ℕ) (2 * S.num)
    exact ⟨⟨⟨k % (2 * S.num), Nat.mod_lt _ hn⟩, fun h => k.2.1 (hmod.symm.trans h),
      fun h => k.2.2 (hmod.symm.trans h)⟩, hγp _ _ hmod.symm⟩
  have hon : ∀ q, τ q ∈ G → ∃ i u, (circ i u : M) = τ q := fun q hq => by
    obtain ⟨k, u, hu⟩ := (htrace ⟨τ q, hG hq⟩).1 (hrange ▸ mem_range_self q)
    obtain ⟨i, hi⟩ := hcover k
    exact ⟨i, u, by rw [← hi, hu]⟩
  -- the circles read on the torus
  have hmem : ∀ i u, (circ i u : M) ∈ range τ := fun i u =>
    hrange ▸ (htrace _).2 ⟨_, mem_range_self u⟩
  let g : Idx → C(Circle, Circle × Circle) := fun i => ⟨fun u => hτ.toHomeomorph.symm ⟨_, hmem i u⟩,
    hτ.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp (circ i).continuous).subtype_mk _)⟩
  have hg : ∀ i u, τ (g i u) = circ i u := fun i u =>
    congrArg Subtype.val (hτ.toHomeomorph.apply_symm_apply ⟨_, hmem i u⟩)
  have hgi : ∀ i, Injective (g i) := fun i u v h =>
    hγi _ (Subtype.ext ((hg i u).symm.trans ((congrArg τ h).trans (hg i v))))
  have hcase : ∀ f : C(Circle, Circle × Circle),
      f.Homotopic ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
        f.Homotopic ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩ →
      (f.comp Circle.invMap).Homotopic ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
        (f.comp Circle.invMap).Homotopic ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩ := by
    rintro f (h | h)
    · refine Or.inr ?_
      convert h.comp (ContinuousMap.Homotopic.refl Circle.invMap) using 1
      ext z <;> simp [Circle.invMap]
    · refine Or.inl ?_
      convert h.comp (ContinuousMap.Homotopic.refl Circle.invMap) using 1
      ext z <;> simp [Circle.invMap]
  -- each has the slope
  have hgs : ∀ i, (g i).Homotopic ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
      (g i).Homotopic ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩ := fun i => by
    obtain ⟨L, hL01, hLT⟩ := hL ⟨i.1, i.2⟩
    have hback : ∀ q, hτ.toHomeomorph.symm ⟨τ q, mem_range_self q⟩ = q := fun q =>
      hτ.toHomeomorph.symm_apply_apply q
    let c₀ : C(Circle, Circle × Circle) := (Ψ : C(Circle × Circle, Circle × Circle)).comp
      ⟨fun u => (u, Circle.exp (π * (i.1 : ℕ) / S.num)), by fun_prop⟩
    have h₁ : c₀.Homotopic (g i) := ⟨{
      toFun := fun p => hτ.toHomeomorph.symm ⟨L p, hrange ▸ hLT p⟩
      continuous_toFun := hτ.toHomeomorph.symm.continuous.comp (L.continuous.subtype_mk _)
      map_zero_left := fun u => by
        refine Eq.trans (congrArg _ (Subtype.ext ?_)) (hback (c₀ u))
        exact (hL01 u).1.trans (hP _)
      map_one_left := fun u => congrArg _ (Subtype.ext (hL01 u).2) }⟩
    have h₂ : c₀.Homotopic ((Ψ : C(Circle × Circle, Circle × Circle)).comp
        ⟨fun u => (u, 1), by fun_prop⟩) :=
      (ContinuousMap.Homotopic.refl _).comp ⟨{
        toFun := fun p => (p.2, Circle.exp ((1 - (p.1 : ℝ)) * (π * (i.1 : ℕ) / S.num)))
        continuous_toFun := by fun_prop
        map_zero_left := fun u => by simp
        map_one_left := fun u => by simp }⟩
    exact hΨ.imp (fun h => (h₁.symm.trans h₂).trans h) fun h => (h₁.symm.trans h₂).trans h
  have hgd : Pairwise fun i j => Disjoint (range (g i)) (range (g j)) := fun i j hij =>
    disjoint_left.2 <| by
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      have h := hγd _ _ _ _ (Subtype.ext ((hg j v).symm.trans ((congrArg τ hv).trans (hg i u))))
      exact hij (Subtype.ext (Fin.ext (Nat.ModEq.eq_of_lt_of_lt h.symm i.1.isLt j.1.isLt)))
  refine ⟨fun f hf hfG => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := BordismPresentation.Markings.exists_range_eq_of_subset_iUnion
      (γ := fun i => ⇑(g i)) (fun i => (g i).continuous) hgi hgd
      f.continuous hf (by
        rintro _ ⟨z, rfl⟩
        obtain ⟨i, u, hu⟩ := hon _ (hfG z)
        exact mem_iUnion.2 ⟨i, u, hτ.injective ((hg i u).trans hu)⟩)
    have hemb : IsEmbedding (g i) := ((g i).continuous.isClosedEmbedding (hgi i)).isEmbedding
    let φ : C(Circle, Circle) := ⟨fun z => hemb.toHomeomorph.symm
      ⟨f z, hi ▸ mem_range_self z⟩, hemb.toHomeomorph.symm.continuous.comp
        (f.continuous.subtype_mk _)⟩
    have hφ : f = (g i).comp φ := ContinuousMap.ext fun z =>
      (congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨f z, hi ▸ mem_range_self z⟩)).symm
    have hφi : Injective φ := fun z w h => hf (by rw [hφ]; exact congrArg (g i) h)
    rcases Circle.homotopic_id_or_inv_of_injective φ hφi with h | h
    · have h' := (ContinuousMap.Homotopic.refl (g i)).comp h
      rw [ContinuousMap.comp_id, ← hφ] at h'
      exact (hgs i).imp h'.trans h'.trans
    · have h' := (ContinuousMap.Homotopic.refl (g i)).comp h
      rw [← hφ] at h'
      exact (hcase _ (hgs i)).imp h'.trans h'.trans
  · let Idx' := {i : Idx // (circ i 1 : M) ∈ G}
    let comp : Idx' → ConnectedComponents (τ ⁻¹' G) := fun i =>
      ConnectedComponents.mk ⟨g i.1 1, show τ (g i.1 1) ∈ G from (hg i.1 1).symm ▸ i.2⟩
    have hsurj : Surjective comp := fun D => by
      obtain ⟨⟨q, hq⟩, rfl⟩ := ConnectedComponents.surjective_coe D
      obtain ⟨i, u, hu⟩ := hon q hq
      have hall : ∀ v, (circ i v : M) ∈ G := hc _ u (by
        show (circ i u : M) ∈ G
        rw [hu]; exact hq)
      let f : Circle → τ ⁻¹' G := fun v =>
        ⟨g i v, show τ (g i v) ∈ G from (hg i v).symm ▸ hall v⟩
      have hfc : Continuous f := (g i).continuous.subtype_mk _
      refine ⟨⟨i, hall 1⟩, ConnectedComponents.coe_eq_coe'.2
        ((isPreconnected_range hfc).subset_connectedComponent ⟨u, ?_⟩ ⟨1, rfl⟩)⟩
      exact Subtype.ext (hτ.injective ((hg i u).trans hu))
    calc Nat.card (ConnectedComponents (τ ⁻¹' G)) ≤ Nat.card Idx' :=
          Nat.card_le_card_of_surjective comp hsurj
      _ ≤ Nat.card Idx := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ < 2 * S.num := by
        rw [Nat.card_eq_fintype_card]
        refine lt_of_lt_of_eq (Fintype.card_subtype_lt (x := (⟨l % (2 * S.num), Nat.mod_lt _ hn⟩ :
          Fin (2 * S.num))) fun h => h.1 (Nat.mod_modEq l _)) (Fintype.card_fin _)

include hor hbd hτ hP hΨ hmin hess hT hinj htrace hγi hγd hγp hL hwithin hcol in
/-- **A component with boundary is an annulus.** It has exactly two circles of the trace, and
its group is generated by either. -/
theorem exists_annulus_component (k₀ : S.otherCircles l) :
    (∃ k, ConnectedComponents.mk (γ k 1) = ConnectedComponents.mk (γ k₀ 1) ∧
      ¬ (k : ℕ) ≡ k₀ [MOD 2 * S.num]) ∧
    (∀ k k', ConnectedComponents.mk (γ k 1) = ConnectedComponents.mk (γ k₀ 1) →
      ConnectedComponents.mk (γ k' 1) = ConnectedComponents.mk (γ k₀ 1) →
      (k : ℕ) ≡ k₀ [MOD 2 * S.num] ∨ (k' : ℕ) ≡ k₀ [MOD 2 * S.num] ∨
        (k : ℕ) ≡ k' [MOD 2 * S.num]) ∧
    ∀ d : T, ConnectedComponents.mk d = ConnectedComponents.mk (γ k₀ 1) →
      ∃ w : FundamentalGroup T d, Subgroup.zpowers w = ⊤ ∧
        ∀ k, ConnectedComponents.mk (γ k 1) = ConnectedComponents.mk (γ k₀ 1) →
          ∀ z, RepresentsLoop z (γ k) → z = w ∨ z = w⁻¹ := by
  have hrange : range τ = range S.torus := by
    rw [show ⇑S.torus = τ ∘ Ψ from funext hP, Ψ.surjective.range_comp]
  set p : M := (γ k₀ 1 : M) with hp
  have hC' := (show Canon.IsSmoothTwoSidedSurface T from hT).component p
  -- the component, as a set and as a class
  have hiff : ∀ d : T, (d : M) ∈ connectedComponentIn T p ↔
      ConnectedComponents.mk d = ConnectedComponents.mk (γ k₀ 1) := fun d => by
    rw [connectedComponentIn_eq_image (γ k₀ 1).2, Subtype.val_injective.mem_set_image,
      ConnectedComponents.coe_eq_coe']
  have hsub := connectedComponentIn_subset T p
  have hcirc : ∀ k u, ConnectedComponents.mk (γ k u) = ConnectedComponents.mk (γ k 1) :=
    fun k u => ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range
      (γ k).continuous).subset_connectedComponent (mem_range_self 1) (mem_range_self u))
  have hall : ∀ k, ConnectedComponents.mk (γ k 1) = ConnectedComponents.mk (γ k₀ 1) →
      ∀ u, (γ k u : M) ∈ connectedComponentIn T p := fun k hk u =>
    (hiff _).2 ((hcirc k u).trans hk)
  obtain ⟨hslope, hcard⟩ := S.hasSlope_and_card_lt hτ hP hΨ htrace hγi hγd hγp hL hsub
    fun k u hu v => (hiff _).2 ((hcirc k v).trans ((hcirc k u).symm.trans ((hiff _).1 hu)))
  have hpT : p ∈ T := (γ k₀ 1).2
  obtain ⟨hTslope, hTcard⟩ := S.hasSlope_and_card_lt hτ hP hΨ htrace hγi hγd hγp hL subset_rfl
    fun k u _ v => (γ k v).2
  have hpb : p ∈ range S.torus := (htrace _).2 ⟨k₀, mem_range_self _⟩
  have hpar := hmin _ hC'
    (isConnected_connectedComponentIn_iff.2 hpT) ⟨p, mem_connectedComponentIn hpT, hrange ▸ hpb⟩
    hslope (hinj.connectedComponentIn p)
    ⟨hwithin p hpT, T, hT, hinj, hTslope, hrange ▸ hcol, hTcard, p, hpT, rfl⟩ hcard
  -- a circle of it is not trivial
  let lift : ∀ k, ConnectedComponents.mk (γ k 1) = ConnectedComponents.mk (γ k₀ 1) →
      C(Circle, connectedComponentIn T p) := fun k hk =>
    ⟨fun u => ⟨γ k u, hall k hk u⟩,
      (continuous_subtype_val.comp (γ k).continuous).subtype_mk _⟩
  have hlifti : ∀ k hk, Injective (lift k hk) := fun k hk u v h =>
    hγi k (Subtype.ext (congrArg (fun x : connectedComponentIn T p => (x : M)) h))
  let u₀ : connectedComponentIn T p := lift k₀ rfl 1
  have : Nontrivial (FundamentalGroup (connectedComponentIn T p) u₀) := by
    refine ⟨⟨circleClass (lift k₀ rfl), 1, fun h => hess ((S.nullhomotopic_circle_iff k₀).1 ?_)⟩⟩
    have hz := (representsLoop_circleClass (lift k₀ rfl)).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn T p, M))
    obtain ⟨L, hL01, -⟩ := hL k₀
    refine (hz.of_homotopic (γ' := S.circle k₀) ⟨{
      toFun := fun q => L (σ q.1, q.2)
      continuous_toFun := L.continuous.comp (by fun_prop)
      map_zero_left := fun u => by simp only [unitInterval.symm_zero]; exact (hL01 u).2
      map_one_left := fun u => by
        simp only [unitInterval.symm_one]; exact (hL01 u).1 }⟩).eq_one_iff_nullhomotopic.1 ?_
    exact (congrArg _ h).trans (map_one _)
  obtain ⟨e, he⟩ := Compress.exists_annulus_of_isBoundaryParallel hT hinj hor
    (τ := S.torus) (by
      rw [show ⇑S.torus = τ ∘ Ψ from funext hP]
      exact hτ.comp Ψ.isEmbedding)
    (hbd.trans TopManifold.boundary_eq_modelBoundary) hpT hpb hpar (u := u₀)
  -- each circle lies in an end
  have hend : ∀ k hk, ∃ t : I, (t = 0 ∨ t = 1) ∧ ∀ u, (e (lift k hk u)).2 = t := by
    intro k hk
    have hpm : ∀ u, (e (lift k hk u)).2 = 0 ∨ (e (lift k hk u)).2 = 1 := fun u =>
      (he _).1 ((htrace _).2 ⟨k, mem_range_self u⟩)
    refine ⟨(e (lift k hk 1)).2, hpm 1, fun u => ?_⟩
    by_contra hne
    refine (isPreconnected_range (f := fun u => (e (lift k hk u)).2) (by fun_prop)
      |>.infinite_of_nontrivial ⟨_, ⟨u, rfl⟩, _, ⟨1, rfl⟩, hne⟩)
      (Set.Finite.subset (toFinite {0, 1}) ?_)
    rintro _ ⟨v, rfl⟩
    exact hpm v
  -- circles in one end are one
  have hsame : ∀ k hk k' hk' t, (∀ u, (e (lift k hk u)).2 = t) →
      (∀ u, (e (lift k' hk' u)).2 = t) → (k : ℕ) ≡ k' [MOD 2 * S.num] := by
    intro k hk k' hk' t ht ht'
    obtain ⟨v, hv⟩ := Circle.surjective_of_continuous_of_injective
      (g := fun v => (e (lift k' hk' v)).1) (by fun_prop) (fun v w h => hlifti k' hk'
        (e.injective (Prod.ext h ((ht' v).trans (ht' w).symm))))
      (e (lift k hk 1)).1
    have : lift k' hk' v = lift k hk 1 := e.injective (Prod.ext hv ((ht' v).trans (ht 1).symm))
    exact (hγd _ _ _ _ (Subtype.ext
      (congrArg (fun x : connectedComponentIn T p => (x : M)) this))).symm
  obtain ⟨t₀, ht₀, hlev₀⟩ := hend k₀ rfl
  refine ⟨?_, fun k k' hk hk' => ?_, fun d hd => ?_⟩
  · obtain ⟨t₁, ht₁, hne⟩ : ∃ t : I, (t = 0 ∨ t = 1) ∧ t ≠ t₀ := by
      rcases ht₀ with rfl | rfl
      exacts [⟨1, Or.inr rfl, one_ne_zero⟩, ⟨0, Or.inl rfl, zero_ne_one⟩]
    have hb₁ : ((e.symm (1, t₁) : connectedComponentIn T p) : M) ∈ range S.torus :=
      (he _).2 (by rwa [e.apply_symm_apply])
    obtain ⟨k, u, hu⟩ := (htrace ⟨_, hsub (e.symm (1, t₁)).2⟩).1 hb₁
    have hk : ConnectedComponents.mk (γ k 1) = ConnectedComponents.mk (γ k₀ 1) :=
      (hcirc k u).symm.trans ((hiff _).1 (hu ▸ (e.symm (1, t₁)).2))
    refine ⟨k, hk, fun hmod => hne ?_⟩
    have h₁ : lift k₀ rfl u = e.symm (1, t₁) := Subtype.ext (by
      show (γ k₀ u : M) = _
      rw [← hγp _ _ hmod, hu])
    rw [← hlev₀ u, h₁, e.apply_symm_apply]
  · obtain ⟨t, ht, hlev⟩ := hend k hk
    obtain ⟨t', ht', hlev'⟩ := hend k' hk'
    rcases eq_or_ne t t₀ with rfl | hne
    · exact Or.inl (hsame k hk k₀ rfl _ hlev hlev₀)
    rcases eq_or_ne t' t₀ with rfl | hne'
    · exact Or.inr (Or.inl (hsame k' hk' k₀ rfl _ hlev' hlev₀))
    refine Or.inr (Or.inr (hsame k hk k' hk' t hlev ?_))
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> rcases ht₀ with rfl | rfl <;>
      first | exact hlev' | exact absurd rfl hne | exact absurd rfl hne'
  · let d' : connectedComponentIn T p := ⟨d, (hiff d).2 hd⟩
    let j : C(connectedComponentIn T p, T) := ⟨Set.inclusion hsub, continuous_inclusion _⟩
    have hj : Surjective (FundamentalGroup.map j d') := fun q => by
      obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      have hq : ∀ s, (q s : M) ∈ connectedComponentIn T p := fun s =>
        (hiff _).2 ((ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range
          q.continuous).subset_connectedComponent ⟨0, q.source⟩ (mem_range_self s))).trans hd)
      exact ⟨Path.Homotopic.Quotient.mk
        { toFun := fun s => (⟨q s, hq s⟩ : connectedComponentIn T p)
          continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
          source' := Subtype.ext (congrArg (fun x : T => (x : M)) q.source)
          target' := Subtype.ext (congrArg (fun x : T => (x : M)) q.target) }, rfl⟩
    have : ContractibleSpace I :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
    have : PathConnectedSpace (connectedComponentIn T p) :=
      e.symm.surjective.pathConnectedSpace e.symm.continuous
    obtain ⟨z₀, hz₀⟩ := exists_representsLoop d' (lift k₀ rfl)
    have htop := (Compress.zpowers_and_eq_or_eq_inv_of_ends e hz₀ hz₀
      (hlifti k₀ rfl) (hlifti k₀ rfl) hlev₀ hlev₀).1
    have htop' : Subgroup.zpowers (FundamentalGroup.map j d' z₀) = ⊤ := by
      rw [← MonoidHom.map_zpowers, htop, Subgroup.map_top_of_surjective _ hj]
    refine ⟨_, htop', fun k hk z hz => ?_⟩
    obtain ⟨z', hz'⟩ := exists_representsLoop d' (lift k hk)
    obtain ⟨t, -, hlev⟩ := hend k hk
    have hpm := (Compress.zpowers_and_eq_or_eq_inv_of_ends e hz₀ hz'
      (hlifti k₀ rfl) (hlifti k hk) hlev₀ hlev).2
    obtain ⟨c, hc⟩ := isConj_iff.1 ((hz'.map j).isConj
      (show RepresentsLoop z (j.comp (lift k hk)) from hz))
    have hcomm : Commute c (FundamentalGroup.map j d' z') := by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (htop' ▸ Subgroup.mem_top c)
      rcases hpm with h | h <;> rw [h]
      · exact (Commute.refl _).zpow_left m
      · rw [map_inv]; exact ((Commute.refl _).zpow_left m).inv_right
    rw [hcomm.eq, mul_inv_cancel_right] at hc
    subst hc
    exact hpm.imp (congrArg _) fun h => by rw [h, map_inv]

end CyclicSurgery.Split

end
