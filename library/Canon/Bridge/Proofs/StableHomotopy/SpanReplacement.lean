import Canon.Bridge.Proofs.StableHomotopy.JoinColimit
import Canon.Bridge.Proofs.StableHomotopy.StableInclusion
import Canon.Bridge.Proofs.StableHomotopy.TheoryTransport
import Canon.Lemmas.StableHomotopy.SpanTheories
import Canon.Lemmas.StableHomotopy.UniversalBundleEquivalence

/-!
# Equivalent forms of the map to the stable span

The bulk of a span may be taken over the join of `Ĥ_{n+k}` itself; then the map from the span in
dimension `n` to the stable span is the map into the colimits. In the other part of the library the stage with
no added coordinates has the coordinates `0, …, n - 1`, so the stabilisation is, up to an
isomorphism, the inclusion of that stage.

## Main definitions

* `SymmetryType.Stabilization.ReflectionLift.joinSpan`, `joinStableSpan`, `joinToStableSpan`: the
  spans over the joins of the groups themselves and the map between them.
* `Canon.StableHomotopy.StableSymmetryType.Splitting.stageZeroInclusion`: the inclusion of the
  stage without added coordinates into the stable span.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.bijective_restrict_toStableSpan_of_join`,
  `SymmetryType.Stabilization.ReflectionLift.bijective_restrict_stageZeroInclusion`.
-/

noncomputable section

open CategoryTheory

open Canon.StableHomotopy (borelEquivalences stableEquivalences TwoGroup borelColimitInclusion)

namespace Canon.StableHomotopy.StableSymmetryType

variable {P : StableSymmetryType}

namespace Splitting

variable {s a : ℕ} {hs : Disjoint {s} (auxiliary a)} (σ : P.Splitting s a hs)
  {S T : Finset ℕ} (hS : Disjoint S (auxiliary a)) (hT : Disjoint T (auxiliary a))
  (hsS : s ∈ S) (hsT : s ∈ T)

/-- The map of spans of equal sets of coordinates is an isomorphism. -/
theorem isIso_spanMap (e : S = T) : IsIso (σ.spanMap hS hT hsS hsT e.subset) := by
  subst e
  have h : σ.spanMap hS hT hsS hsT (le_refl S) = 𝟙 (σ.span hS hsS) :=
    PositivitySpan.hom_ext
      (Action.Hom.ext (ThomDatum.Map.spectrumMap_id _ (fun _ => Subtype.ext rfl)
        fun _ => Subtype.ext (Prod.ext rfl (P.incl_refl _ _))))
      (Action.Hom.ext (ThomDatum.Map.spectrumMap_id _ (fun _ => Subtype.ext rfl)
        fun _ => Prod.ext (Subtype.ext (P.incl_refl _ _)) rfl))
      (ThomDatum.Map.spectrumMap_id _ (fun _ => Subtype.ext rfl)
        fun _ => Subtype.ext (P.incl_refl _ _))
  exact (congrArg IsIso h).mpr inferInstance

end Splitting

theorem stageCoords_zero (n : ℕ) : stageCoords n 0 = Finset.range n := by
  simp [stageCoords]

namespace Splitting

variable {n : ℕ} (hn : 0 < n) (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- The inclusion of the stage without added coordinates into the stable span. -/
def stageZeroInclusion :
    σ.span (disjoint_stageCoords n 0) (last_mem_stageCoords hn 0) ⟶ σ.stableSpan hn where
  bulk := borelColimitInclusion (P.bulkSequence hn) 0
  boundary := borelColimitInclusion (σ.boundarySequence hn) 0
  positive := P.toStable _
  incl_comm := Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl))
  proj_comm := Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl))

/-- The stabilisation is the isomorphism to the stage without added coordinates followed by its
inclusion. -/
theorem stabilisation_eq_spanMap_comp :
    σ.stabilisation hn = σ.spanMap (disjoint_range_auxiliary n) (disjoint_stageCoords n 0)
        (last_mem_range hn) (last_mem_stageCoords hn 0) (range_subset_stageCoords n 0) ≫
      σ.stageZeroInclusion hn :=
  PositivitySpan.hom_ext rfl rfl (P.bordismMap_toStable _).symm

end Splitting

end Canon.StableHomotopy.StableSymmetryType

namespace SymmetryType.Stabilization.ReflectionLift

open Canon.StableHomotopy (StableSymmetryType)

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- Restriction along the inclusion of the stage without added coordinates, read here, is bijective
on classes into the span of the target. -/
theorem bijective_restrict_stageZeroInclusion (hS : m = 0 → Function.Surjective S.ρ)
    {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0) :
    Function.Bijective (PositivitySpan.restrict
      (PositivitySpan.ofOtherSpan.map (L.toSplitting.stageZeroInclusion (Nat.succ_pos m))) :
      PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences
        (PositivitySpan.ofOtherSpan.obj (L.toSplitting.stableSpan (Nat.succ_pos m)))
        (targetSpan (SequentialSpectrum.suspension^[m + 1 + 1] J)) → _) := by
  have : IsIso
      (L.toSplitting.spanMap _ _ _ _ (StableSymmetryType.range_subset_stageCoords (m + 1) 0)) :=
    L.toSplitting.isIso_spanMap (StableSymmetryType.disjoint_range_auxiliary (m + 1))
      (StableSymmetryType.disjoint_stageCoords (m + 1) 0)
      (StableSymmetryType.last_mem_range (Nat.succ_pos m))
      (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) 0)
      (StableSymmetryType.stageCoords_zero (m + 1)).symm
  let i := PositivitySpan.spanEquivalences.Q.mapIso
    (PositivitySpan.ofOtherSpan.mapIso (asIso (L.toSplitting.spanMap
      (StableSymmetryType.disjoint_range_auxiliary (m + 1))
      (StableSymmetryType.disjoint_stageCoords (m + 1) 0)
      (StableSymmetryType.last_mem_range (Nat.succ_pos m))
      (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) 0)
      (StableSymmetryType.range_subset_stageCoords (m + 1) 0))))
  refine PositivitySpan.bijective_restrict_congr _ _ (Iso.refl _) i.symm (Iso.refl _) ?_
    (L.bijective_restrict_ofOtherSpan_stabilisation hS hJ)
  rw [Iso.symm_hom, Iso.inv_comp_eq]
  refine (congrArg
    (fun f => PositivitySpan.spanEquivalences.Q.map (PositivitySpan.ofOtherSpan.map f))
    (L.toSplitting.stabilisation_eq_spanMap_comp (Nat.succ_pos m))).trans ?_
  exact (congrArg PositivitySpan.spanEquivalences.Q.map (Functor.map_comp _ _ _)).trans
    ((Functor.map_comp _ _ _).trans (congrArg (i.hom ≫ ·) (Category.comp_id _).symm))

/-- The span in dimension `n + k` with the bulk over the join of `Ĥ_{n+k}` itself. -/
abbrev joinSpan (k : ℕ) : PositivitySpan GSpectrum.signLoopFunctor :=
  { L.span k with bulk := GSpectrum.madsenTillmannSuspension (T.extendedRep k),
                  incl := L.splitToJoin k }

/-- The stable span with the bulk over the joins of the groups themselves. -/
abbrev joinStableSpan : PositivitySpan GSpectrum.signLoopFunctor :=
  { L.stableSpan with
    bulk := GSpectrum.colimit (fun k => GSpectrum.madsenTillmannSuspension (T.extendedRep k))
      T.joinStabilization
    incl := L.stableSpan.incl ≫ T.joinColimitIso.inv }

/-- The map from the span in dimension `n` to the stable span, over the joins. -/
def joinToStableSpan : L.joinSpan 0 ⟶ L.joinStableSpan where
  bulk := GSpectrum.colimitIncl _ T.joinStabilization 0
  boundary := L.stageToStableSpan.boundary
  positive := L.stageToStableSpan.positive
  incl_comm := (L.colimitIncl_incl_joinColimitIso_inv 0).symm
  proj_comm := L.stageToStableSpan.proj_comm

/-- Restriction along the map to the stable span is bijective when it is over the joins. -/
theorem bijective_restrict_toStableSpan_of_join {Z : PositivitySpan GSpectrum.signLoopFunctor}
    (h : Function.Bijective (PositivitySpan.restrict L.joinToStableSpan :
      PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences L.joinStableSpan Z → _)) :
    Function.Bijective (PositivitySpan.restrict L.stageToStableSpan :
      PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences L.stableSpan Z → _) := by
  let u : L.joinSpan 0 ⟶ L.span 0 :=
    { bulk := T.universalBundleComparison 0, boundary := 𝟙 _, positive := 𝟙 _
      incl_comm := (L.splitToJoin_comp_universalBundleComparison 0).trans (Category.id_comp _).symm
      proj_comm := (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  let v : L.joinStableSpan ⟶ L.stableSpan :=
    { bulk := T.joinColimitIso.hom, boundary := 𝟙 _, positive := 𝟙 _
      incl_comm := (Category.assoc _ _ _).trans ((congrArg (L.stableSpan.incl ≫ ·)
        T.joinColimitIso.inv_hom_id).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
      proj_comm := (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  let a := Localization.Construction.wIso (W := PositivitySpan.spanEquivalences) u
    ⟨T.borelWeakEquivalences_universalBundleComparison 0, MorphismProperty.id_mem _ _,
      MorphismProperty.id_mem _ _⟩
  let b := Localization.Construction.wIso (W := PositivitySpan.spanEquivalences) v
    ⟨MorphismProperty.of_isIso _ T.joinColimitIso.hom, MorphismProperty.id_mem _ _,
      MorphismProperty.id_mem _ _⟩
  refine PositivitySpan.bijective_restrict_congr _ L.joinToStableSpan b.symm a.symm (Iso.refl _)
    ?_ h
  have e : u ≫ L.stageToStableSpan = L.joinToStableSpan ≫ v :=
    PositivitySpan.Hom.ext (T.colimitIncl_joinColimitIso_hom 0).symm
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact ((PositivitySpan.spanEquivalences.Q.map_comp _ _).symm.trans
    ((congrArg _ e.symm).trans (PositivitySpan.spanEquivalences.Q.map_comp _ _)))

end SymmetryType.Stabilization.ReflectionLift
