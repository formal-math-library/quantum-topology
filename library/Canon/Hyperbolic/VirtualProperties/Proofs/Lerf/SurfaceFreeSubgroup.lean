/-
Finitely generated subgroups of infinite index of closed surface groups are free.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.FibreIndex
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.TorusType
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCoverRange

/-!
# Free subgroups of surface groups

A subgroup of infinite index of the group of a closed surface is the group of a non-compact
covering surface, whose compact parts lie in compact domains with free groups.  So each relation
between the fewest generators of the subgroup holds in a free group with no fewer generators,
where it is trivial.

## Main results

* `LowDimensionalTopology.exists_mulEquiv_freeGroup_of_not_finiteIndex`
-/

noncomputable section

open Function Set Topology Canon
open scoped Manifold ContDiff

namespace LowDimensionalTopology

/-- A finitely generated group every relation of which holds in a free group above it is free, on
no more generators than it has. -/
private theorem exists_mulEquiv_freeGroup {G : Type*} [Group G] {n : ℕ} (v : Fin n → G)
    (hv : Subgroup.closure (range v) = ⊤)
    (h : ∀ (r : ℕ) (p : FreeGroup (Fin r) →* G) (w : FreeGroup (Fin r)), p w = 1 →
      ∃ (L : Type) (_ : Group L) (_ : IsFreeGroup L) (q : FreeGroup (Fin r) →* L) (j : L →* G),
        j.comp q = p ∧ q w = 1) :
    ∃ k ≤ n, Nonempty (G ≃* FreeGroup (Fin k)) := by
  classical
  have hn : ∃ p : FreeGroup (Fin n) →* G, Surjective p := ⟨FreeGroup.lift v, by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, hv]⟩
  have hex : ∃ k, ∃ p : FreeGroup (Fin k) →* G, Surjective p := ⟨n, hn⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, Nat.find_min' hex hn,
    ⟨(MulEquiv.ofBijective p ⟨(injective_iff_map_eq_one p).2 fun w hw => ?_, hp⟩).symm⟩⟩
  obtain ⟨L, _, _, q, j, hjq, hq⟩ := h _ p w hw
  let ι := IsFreeGroup.Generators q.range
  let e : q.range ≃* FreeGroup ι := IsFreeGroup.toFreeGroup q.range
  set π := e.toMonoidHom.comp q.rangeRestrict with hπdef
  have hπ : Surjective π := e.surjective.comp q.rangeRestrict_surjective
  -- parities bound the number of generators of the free image
  let par : (ι → Multiplicative (ZMod 2)) → (Fin (Nat.find hex) → Multiplicative (ZMod 2)) :=
    fun x => FreeGroup.lift.symm ((FreeGroup.lift x).comp π)
  have hpar : Injective par := fun x y hxy => FreeGroup.lift.injective
    ((MonoidHom.cancel_right hπ).1 (FreeGroup.lift.symm.injective hxy))
  have hfin : Finite ι := by
    have := Finite.of_injective par hpar
    refine Finite.of_injective (fun i => (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)) :
      ι → Multiplicative (ZMod 2))) fun i i' hii => ?_
    by_contra hne
    simpa [hne] using congrFun hii i
  have hcard : Nat.card ι ≤ Nat.find hex := by
    simpa [Nat.card_fun, Nat.pow_le_pow_iff_right one_lt_two] using
      Nat.card_le_card_of_injective par hpar
  let c : FreeGroup ι ≃* FreeGroup (Fin (Nat.card ι)) :=
    FreeGroup.freeGroupCongr (Finite.equivFin ι)
  have hsur : Surjective ((j.comp q.range.subtype).comp (e.trans c).symm.toMonoidHom) := fun x => by
    obtain ⟨y, rfl⟩ := hp x
    exact ⟨c (π y), by simp [hπdef, ← hjq]⟩
  have hk : Nat.card ι = Nat.find hex := hcard.antisymm (Nat.find_min' hex ⟨_, hsur⟩)
  let c' := c.trans (FreeGroup.freeGroupCongr (finCongr hk))
  have hinj := FreeGroup.injective_of_surjective_endomorphism (f := c'.toMonoidHom.comp π)
    (c'.surjective.comp hπ)
  exact hinj (by simp [hπdef, show q.rangeRestrict w = 1 from Subtype.ext hq])

/-- The group of a non-compact surface without boundary: a finitely generated group isomorphic to
it is free, on no more generators than it has. -/
private theorem exists_mulEquiv_freeGroup_of_noncompact {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {y : Y} {n : ℕ}
    (v : Fin n → FundamentalGroup Y y) (hv : Subgroup.closure (range v) = ⊤) :
    ∃ k ≤ n, Nonempty (FundamentalGroup Y y ≃* FreeGroup (Fin k)) := by
  refine exists_mulEquiv_freeGroup v hv fun r p w hw => ?_
  choose l hl using fun i => Path.Homotopic.Quotient.mk_surjective (p (FreeGroup.of i))
  -- the loops of the generators
  set C : Set Y := {y} ∪ ⋃ i, range (l i) with hCdef
  have hy : y ∈ C := Or.inl rfl
  have hCc : IsCompact C :=
    isCompact_singleton.union (isCompact_iUnion fun i => isCompact_range (l i).continuous)
  have hsub : ∀ i t, l i t ∈ C := fun i t =>
    Or.inr (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  have hCn : IsConnected C := ⟨⟨y, hy⟩, isPreconnected_of_forall y fun z hz => by
    rcases hz with rfl | hz
    · exact ⟨{z}, by simpa using hy, rfl, rfl, isPreconnected_singleton⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact ⟨range (l i), range_subset_iff.2 (hsub i), ⟨0, (l i).source⟩, hi,
        (isConnected_range (l i).continuous).isPreconnected⟩⟩
  let a : Fin r → FundamentalGroup C ⟨y, hy⟩ := fun i => FundamentalGroup.fromPath (.mk
    { toFun := fun t => ⟨l i t, hsub i t⟩
      continuous_toFun := (l i).continuous.subtype_mk _
      source' := Subtype.ext (l i).source
      target' := Subtype.ext (l i).target })
  let incl : ∀ S : Set Y, C(S, Y) := fun S => ⟨Subtype.val, continuous_subtype_val⟩
  have ha : (FundamentalGroup.map (incl C) ⟨y, hy⟩).comp (FreeGroup.lift a) = p :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, ← hl i]
      rfl
  -- a null homotopy of the relation
  obtain ⟨Q, hQ⟩ := Path.Homotopic.Quotient.mk_surjective (FreeGroup.lift a w)
  have h1 : FundamentalGroup.map (incl C) ⟨y, hy⟩ (FreeGroup.lift a w) = 1 :=
    (DFunLike.congr_fun ha w).trans hw
  rw [← hQ] at h1
  obtain ⟨F⟩ := Path.Homotopic.Quotient.exact (q := Path.refl y)
    (p := Q.map (incl C).continuous) h1
  have hT : IsConnected (C ∪ range F) := IsConnected.union
    ⟨y, hy, (0, 0), (F.apply_zero 0).trans (congrArg Subtype.val Q.source)⟩ hCn
    (isConnected_range F.continuous)
  obtain ⟨D, hD, hD', hTD, _, _, z, hz⟩ :=
    exists_compactDomain (hCc.union (isCompact_range F.continuous)) hT
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  have : ConnectedSpace D := isConnected_iff_connectedSpace.1 hD'
  have hyD : y ∈ D := hTD (Or.inl hy)
  let i : C(C, D) := ⟨inclusion (subset_union_left.trans hTD), continuous_inclusion _⟩
  refine ⟨FundamentalGroup D ⟨y, hyD⟩, inferInstance,
    SurfaceCells.isFreeGroup_of_not_mem_interior (I := 𝓡∂ 2) finrank_euclideanSpace_fin hz _,
    (FundamentalGroup.map i ⟨y, hy⟩).comp (FreeGroup.lift a),
    FundamentalGroup.map (incl D) ⟨y, hyD⟩, ?_, ?_⟩
  · rw [← ha]
    refine MonoidHom.ext fun u => ?_
    obtain ⟨b, hb⟩ := Path.Homotopic.Quotient.mk_surjective (FreeGroup.lift a u)
    simp only [MonoidHom.comp_apply]
    rw [← hb]
    rfl
  · rw [MonoidHom.comp_apply, ← hQ]
    exact Quotient.sound ⟨
      { toFun := fun t => ⟨F t, hTD (Or.inr (mem_range_self t))⟩
        continuous_toFun := F.continuous.subtype_mk _
        map_zero_left := fun t => Subtype.ext (F.apply_zero t)
        map_one_left := fun t => Subtype.ext (F.apply_one t)
        prop' := fun t s hs => Subtype.ext (F.eq_fst t hs) }⟩

/-- **Free subgroups of surface groups**: a subgroup of infinite index of the group of a closed
orientable surface generated by `n` elements is free on at most `n` generators. -/
theorem exists_mulEquiv_freeGroup_of_not_finiteIndex {U : Type*} [Group U] {g : ℕ}
    (e : U ≃* PresentedGroup {SurfaceWord.orientableWord g}) {B : Subgroup U}
    (hB : ¬ B.FiniteIndex) {n : ℕ} (v : Fin n → U) (hv : Subgroup.closure (range v) = B) :
    ∃ k ≤ n, Nonempty (B ≃* FreeGroup (Fin k)) := by
  have hT : Surface.IsOfType (Surface.standard g) g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hT.compactSpace
  have hT2 : T2Space (Surface.standard g) := hT.t2Space
  have := hT.connectedSpace
  let x : Surface.standard g := Classical.arbitrary _
  have hint : manifoldInterior 2 (Surface.standard g) = univ :=
    eq_univ_of_forall (Surface.StandardModel.exists_chart g)
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hint
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Surface.standard g)
  have : PathConnectedSpace (Surface.standard g) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨c⟩ := hT.nonempty_mulEquiv_surfaceGroup x
  let d : U ≃* FundamentalGroup (Surface.standard g) x := e.trans c.symm
  set H := B.map d.toMonoidHom
  obtain ⟨W, _, p, hp, hps, hW⟩ :=
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2)
      (Surface.standard g)).exists_isCoveringMap_simplyConnectedSpace
  obtain ⟨Y, _, π, hπ, y, hY, hrange⟩ :=
    (IsUniversalCover.mk hp hps hW).exists_isCoveringMap_range_eq x H
  let _ := hπ.isLocalHomeomorph.pullbackChartedSpace (H := EuclideanSpace ℝ (Fin 2))
  have : IsManifold (𝓡 2) ∞ Y := hπ.isLocalHomeomorph.isManifold_pullbackChartedSpace (𝓡 2) ∞
  have : T2Space Y := hπ.t2Space
  have : SecondCountableTopology Y := secondCountableTopology_of_isCoveringMap hπ
  have hinj : Injective (FundamentalGroup.mapOfEq ⟨π, hπ.continuous⟩ y.2) := by
    intro u u' huv
    have hxa : (⟨π, hπ.continuous⟩ : C(Y, Surface.standard g)) (y : Y) = x := y.2
    have huv' := ((FundamentalGroup.mapOfEq_apply _ hxa u).symm.trans huv).trans
      (FundamentalGroup.mapOfEq_apply _ hxa u')
    exact hπ.injective_path_homotopic_map _ _ (eq_of_heq
      (((Path.Homotopic.Quotient.cast_heq _ _).symm.trans (heq_of_eq huv')).trans
        (Path.Homotopic.Quotient.cast_heq _ _)))
  let f : B ≃* FundamentalGroup Y (y : Y) := (d.subgroupMap B).trans
    ((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)).symm
  have : NoncompactSpace Y := not_compactSpace_iff.1 fun hc => hB ⟨by
    have := (hπ x).1
    have : CompactSpace (π ⁻¹' {x}) :=
      isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hπ.continuous).isCompact
    have hfib : Finite (π ⁻¹' {x}) := finite_of_compact_of_discrete
    rw [← B.index_map_equiv d, show B.map (d : U →* _) = H from rfl, ← hrange,
      ← hπ.natCard_fiber_eq_index_range_mapOfEq y]
    exact Nat.card_ne_zero.2 ⟨⟨y⟩, hfib⟩⟩
  let v' : Fin n → B := fun i => ⟨v i, hv ▸ Subgroup.subset_closure (mem_range_self i)⟩
  have hv' : Subgroup.closure (range v') = ⊤ := Subgroup.map_injective B.subtype_injective (by
    rw [MonoidHom.map_closure, ← range_comp, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact hv)
  obtain ⟨k, hk, ⟨b⟩⟩ := exists_mulEquiv_freeGroup_of_noncompact (f ∘ v') (by
    rw [range_comp, show (f : B → _) = f.toMonoidHom from rfl, ← MonoidHom.map_closure, hv',
      ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 f.surjective])
  exact ⟨k, hk, ⟨f.trans b⟩⟩

end LowDimensionalTopology
