import Canon.CyclicExpansion.Proofs.Existence.Regions
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Complements
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents

/-!
# The Euler characteristics of the regions of a curve system

The surface cut along all curves and capped is a closed surface. A region is one of its components
without the centres of some of the discs, at least one for each curve next to the region. So the
Euler characteristic of a region is at most two less the number of its curves, and the
characteristics of all regions add up to that of the surface.

## Main results

* `Canon.CurveSystem.exists_hasEulerChar_region`: a region has an Euler characteristic, which
  with the number of its curves is at most two.
* `Canon.CurveSystem.finsum_regions_eq`: the characteristics of the regions sum to `2 - 2g`.
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [T1Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- An open set of a surface without finitely many of its points has as Euler characteristic that
of the set less their number. -/
theorem HasEulerChar.diff_finset {U : Set M} (hU : IsOpen U) (P : Finset M)
    (hP : (P : Set M) ⊆ U) {χ : ℤ} (h : HasEulerChar U χ) :
    HasEulerChar ↥(U \ (P : Set M)) (χ - P.card) := by
  classical
  induction P using Finset.induction with
  | empty => simpa using h.of_homeomorph (Homeomorph.setCongr (by simp : U = U \ ↑(∅ : Finset M)))
  | @insert a P ha ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hP
    let W : TopologicalSpace.Opens M := ⟨U \ P, hU.sdiff P.finite_toSet.isClosed⟩
    let a' : W := ⟨a, hP.1, ha⟩
    have hW : HasEulerChar W (χ - P.card) := ih hP.2
    have hemb : IsEmbedding fun v : ({a'}ᶜ : Set W) => ((v : W) : M) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hrange : range (fun v : ({a'}ᶜ : Set W) => ((v : W) : M)) =
        U \ ((insert a P : Finset M) : Set M) := by
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨⟨⟨y, hy⟩, hya⟩, rfl⟩
        simp only [Finset.coe_insert, Set.mem_sdiff, mem_insert_iff, not_or]
        exact ⟨hy.1, fun h => hya (Subtype.ext h), hy.2⟩
      · simp only [Finset.coe_insert, Set.mem_sdiff, mem_insert_iff, not_or] at hy
        exact ⟨⟨⟨y, hy.1, hy.2.2⟩, fun h => hy.2.1 (congrArg Subtype.val h)⟩, rfl⟩
    refine (congrArg (HasEulerChar _) ?_).mp
      ((hW.compl_point (a := a') (manifoldInterior_eq_univ_of_chartedSpace.ge
        (mem_univ a'))).of_homeomorph (hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)))
    rw [Finset.card_insert_of_notMem ha, Nat.cast_succ]
    ring

/-- An open connected set of a surface stays connected without finitely many points. -/
theorem IsPreconnected.sdiff_finite_surface {U : Set M} (hU : IsOpen U) (hc : IsPreconnected U)
    {P : Set M} (hP : P.Finite) : IsPreconnected (U \ P) := by
  induction P, hP using Set.Finite.induction_on with
  | empty => rwa [sdiff_empty]
  | @insert a P ha hPf ih =>
    rw [insert_eq, union_comm, ← sdiff_sdiff]
    by_cases haU : a ∈ U \ P
    swap
    · rwa [sdiff_singleton_eq_self haU]
    obtain ⟨d, hd, hd0, hdU⟩ := exists_isOpenEmbedding_disc (hU.sdiff hPf.isClosed) haU
    refine IsPreconnected.diff_of_ring ih isClosed_singleton hd.isOpen_range
      (singleton_subset_iff.2 ⟨0, hd0⟩) hdU ?_
    have : range d \ {a} = d '' {0}ᶜ := by
      ext y
      constructor
      · rintro ⟨⟨v, rfl⟩, hv⟩
        exact ⟨v, fun h0 => hv (show d v = a by rw [mem_singleton_iff.1 h0, hd0]), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, rfl⟩, fun h => hv (hd.injective (h.trans hd0.symm))⟩
    rw [this]
    exact ((isPathConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isConnected.image d
      hd.continuous.continuousOn).isPreconnected

namespace BandCapping

variable {S : ClosedOrientedManifold 2} {n : ℕ} {e : Fin n → ℝ × ℝ → S.carrier}
  (D : BandCapping S e)

/-- A set off the curves is its image in the capped surface. -/
def homeomorphImage {A : Set S.carrier} (hA : A ⊆ coreCompl e) : A ≃ₜ D.toFun '' A :=
  have hinv : ∀ y : D.toFun '' A, D.invFun y ∈ A ∧ D.toFun (D.invFun y) = y ∧
      (y : D.surface.carrier) ∈ (range fun k => D.disc k 0)ᶜ := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨(D.leftInvOn (hA hx)).symm ▸ hx, congrArg D.toFun (D.leftInvOn (hA hx)),
      D.mapsTo_toFun (hA hx)⟩
  { toFun := fun x => ⟨D.toFun x, x, x.2, rfl⟩
    invFun := fun y => ⟨D.invFun y, (hinv y).1⟩
    left_inv := fun x => Subtype.ext (D.leftInvOn (hA x.2))
    right_inv := fun y => Subtype.ext (hinv y).2.1
    continuous_toFun := (D.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
      fun x => hA x.2).subtype_mk _
    continuous_invFun := (D.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtype_val
      fun y => (hinv y).2.2).subtype_mk _ }

open Classical in
/-- The centres of the discs of the capping. -/
def centres : Finset D.surface.carrier := Finset.univ.image fun k => D.disc k 0

theorem coe_centres : (D.centres : Set D.surface.carrier) = range fun k => D.disc k 0 := by
  simp [centres]

theorem card_centres : D.centres.card = 2 * n := by
  classical
  rw [centres, Finset.card_image_of_injective _ fun k k' h => by_contra fun hne =>
    disjoint_left.1 (D.disjoint_disc hne) (mem_range_self 0) ⟨0, h.symm⟩]
  simp [mul_comm]

/-- The curves are the centres in the capped surface: off them the surfaces agree. -/
theorem image_coreCompl : D.toFun '' coreCompl e = (D.centres : Set D.surface.carrier)ᶜ := by
  rw [coe_centres]
  exact Subset.antisymm (image_subset_iff.2 fun x hx => D.mapsTo_toFun hx)
    fun y hy => ⟨D.invFun y, D.mapsTo_invFun hy, D.rightInvOn hy⟩

end BandCapping

namespace CurveSystem

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {o : ManifoldOrientation (𝓡 2) X} {C : CurveSystem X} {e : Fin C.numCurves → ℝ × ℝ → X}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- The cores of bands about the curves are the curves. -/
theorem coreCompl_eq (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t) :
    coreCompl e = C.supportᶜ := by
  ext y
  simp only [coreCompl, mem_ofPred_eq, (he _).2, support, mem_compl_iff, mem_iUnion, not_exists]
  exact ⟨fun h i ⟨t, ht⟩ => h i t ht, fun h i t ht => h i ⟨t, ht⟩⟩

variable (D : BandCapping (S := ({ carrier := X, orientation := o } : ClosedOrientedManifold 2))
  e)

/-- A region is a component of the capped surface without the centres. -/
theorem image_region (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t)
    {P : Set X} (hP : P ∈ C.regions) {x : X} (hx : x ∈ P) :
    D.toFun '' P =
      connectedComponent (D.toFun x) \ (D.centres : Set D.surface.carrier) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) D.surface.carrier
  have hPc : P ⊆ coreCompl e := (isConnected_region hP).2.trans_eq (coreCompl_eq he).symm
  have hPT : D.toFun '' P ⊆ (D.centres : Set D.surface.carrier)ᶜ :=
    (image_mono hPc).trans_eq (D.image_coreCompl)
  refine Subset.antisymm (fun y hy => ⟨((isConnected_region hP).1.isPreconnected.image _
    (D.contMDiffOn_toFun.continuousOn.mono hPc)).subset_connectedComponent ⟨x, hx, rfl⟩ hy,
      hPT hy⟩) fun y hy => ?_
  have hc : IsPreconnected (D.invFun ''
      (connectedComponent (D.toFun x) \ (D.centres : Set D.surface.carrier))) :=
    (IsPreconnected.sdiff_finite_surface isOpen_connectedComponent
      isPreconnected_connectedComponent D.centres.finite_toSet).image _
        (D.contMDiffOn_invFun.continuousOn.mono fun z hz => by
          rw [← BandCapping.coe_centres]; exact hz.2)
  have hy' : y ∈ (range fun k => D.disc k 0)ᶜ := D.coe_centres ▸ hy.2
  refine ⟨D.invFun y, subset_region hP hc ?_ ⟨D.toFun x, ⟨mem_connectedComponent,
    hPT ⟨x, hx, rfl⟩⟩, D.leftInvOn (hPc hx)⟩ hx ⟨y, hy, rfl⟩, D.rightInvOn hy'⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [← coreCompl_eq he]
  exact D.mapsTo_invFun (D.coe_centres ▸ hz.2)

/-- A region has an Euler characteristic, which with the number of curves next to it is at most
two. -/
theorem exists_hasEulerChar_region (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X)
    {P : Set X} (hP : P ∈ C.regions) : ∃ χ : ℤ, HasEulerChar P χ ∧ χ + C.degree P ≤ 2 := by
  classical
  obtain ⟨e, he, hd⟩ := C.exists_bands o
  obtain ⟨D⟩ := nonempty_bandCapping
    (S := ({ carrier := X, orientation := o } : ClosedOrientedManifold 2)) e (fun i => (he i).1) hd
  obtain ⟨x, hx⟩ := (isConnected_region hP).1.nonempty
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) D.surface.carrier
  set W := connectedComponent (D.toFun x)
  -- the component is a closed surface
  let U : TopologicalSpace.Opens D.surface.carrier := ⟨W, isOpen_connectedComponent⟩
  have : CompactSpace U :=
    isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := D.toFun x)).isCompact
  let T : ClosedOrientedManifold 2 :=
    { carrier := U, orientation := D.surface.orientation.restrict U }
  have : ConnectedSpace T.carrier :=
    Subtype.connectedSpace (isConnected_connectedComponent (x := D.toFun x))
  obtain ⟨χW, hχW, hle⟩ := T.exists_hasEulerChar_le_two
  set PW := D.centres.filter (· ∈ W)
  have hdiff : W \ (PW : Set D.surface.carrier) =
      W \ (D.centres : Set D.surface.carrier) := by
    ext y
    simp [PW]
    tauto
  have hPc : P ⊆ coreCompl e := (isConnected_region hP).2.trans_eq (coreCompl_eq he).symm
  refine ⟨χW - PW.card, ((HasEulerChar.diff_finset isOpen_connectedComponent PW
    (fun y hy => (Finset.mem_filter.1 hy).2) hχW).of_homeomorph
      (Homeomorph.setCongr (hdiff.trans (image_region D he hP hx).symm))).of_homeomorph
        (D.homeomorphImage hPc).symm, ?_⟩
  -- a centre for each curve next to the region
  have hdeg : C.degree P ≤ PW.card := by
    have hone : ∀ i, ((C.curve i).range ∩ closure P).Nonempty → ∃ b, D.disc (i, b) 0 ∈ W := by
      rintro i ⟨y, ⟨t, rfl⟩, hy⟩
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := mem_closure_iff.1 hy _ (he i).1.isLocalDiffeomorph.isOpen_range
        ⟨(t, 0), (he i).2 t⟩
      have h0 : q.2 ≠ 0 := fun h => (isConnected_region hP).2 hq ((band_mem_support_iff he hd).2 h)
      obtain ⟨b, hb⟩ : ∃ b, 0 < coreSide b * q.2 := by
        rcases h0.lt_or_gt with h | h
        · exact ⟨false, by simpa [coreSide] using h⟩
        · exact ⟨true, by simpa [coreSide] using h⟩
      have hmem : D.toFun (e i q) ∈ W :=
        ((image_region D he hP hx).le ⟨_, hq, rfl⟩).1
      refine ⟨b, ?_⟩
      change D.disc (i, b) 0 ∈ connectedComponent (D.toFun x)
      rw [connectedComponent_eq hmem]
      exact (isPreconnected_range (D.isLocalDiffeomorph_disc (i, b)).contMDiff.continuous)
        |>.subset_connectedComponent ⟨_, (D.toFun_band i b q hb).symm⟩ ⟨0, rfl⟩
    choose b hb using hone
    rw [CurveSystem.degree, ← Nat.card_coe_set_eq, ← Fintype.card_coe PW,
      ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun i => ⟨D.disc (i.1, b i.1 i.2) 0,
      Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hb i.1 i.2⟩⟩)
      fun i j h => Subtype.ext (congrArg Prod.fst (by_contra fun hne => disjoint_left.1
        (D.disjoint_disc hne) (mem_range_self 0) ⟨0, (congrArg Subtype.val h).symm⟩))
  omega

/-- The Euler characteristics of the regions add up to that of the surface. -/
theorem finsum_regions_eq [ConnectedSpace X] (o : ManifoldOrientation (𝓡 2) X) {g : ℕ}
    (hX : IsSurfaceOfType g 0 X) (C : CurveSystem X) {n : Set X → ℤ}
    (hn : ∀ V ∈ C.regions, HasEulerChar V (n V)) :
    ∑ᶠ V ∈ C.regions, n V = 2 - 2 * (g : ℤ) := by
  classical
  obtain ⟨e, he, hd⟩ := C.exists_bands o
  obtain ⟨D⟩ := nonempty_bandCapping
    (S := ({ carrier := X, orientation := o } : ClosedOrientedManifold 2)) e (fun i => (he i).1) hd
  have hX' : HasEulerChar X (2 - 2 * (g : ℤ)) := by
    have h := hX.hasEulerChar_compl ∅
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at h
    exact h.of_homeomorph ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ X))
  have h1 := HasEulerChar.diff_finset isOpen_univ D.centres (subset_univ _)
    ((D.hasEulerChar _ hX').of_homeomorph (Homeomorph.Set.univ _).symm)
  rw [BandCapping.card_centres] at h1
  have h2 : HasEulerChar ↥(C.supportᶜ) (2 - 2 * (g : ℤ)) := by
    have h := (h1.of_homeomorph (Homeomorph.setCongr ((compl_eq_univ_sdiff _).symm.trans
      (D.image_coreCompl).symm))).of_homeomorph (D.homeomorphImage subset_rfl).symm
    push_cast at h
    rw [show 2 - 2 * (g : ℤ) + 2 * C.numCurves - 2 * C.numCurves = 2 - 2 * (g : ℤ) by ring] at h
    exact h.of_homeomorph (Homeomorph.setCongr (coreCompl_eq he))
  have := (C.finite_regions o).fintype
  have h3 := HasEulerChar.iUnion_sum (fun V : C.regions => (V : Set X))
    (fun V => isOpen_region V.2) Finset.univ
    (fun V _ W _ h => disjoint_regions V.2 W.2 fun h' => h (Subtype.ext h'))
    (fun V => n V) fun V _ => hn V V.2
  rw [finsum_mem_eq_finite_toFinset_sum _ (C.finite_regions o)]
  rw [Finset.sum_subtype _ (fun V => (C.finite_regions o).mem_toFinset) n]
  refine ((h2.of_homeomorph (Homeomorph.setCongr ?_)).unique h3).symm
  rw [← sUnion_regions]
  ext y
  simp

end CurveSystem

end Canon

end
