/-
Bordisms between bordisms with an open part of the interior removed.
-/
import Canon.Bordism.Empty
import Canon.Bordism.TwoBordism
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# An open part of the interior removed

A tube in a bordism between bordisms is an open subset of the interior together with a band of
its frontier by a closed manifold.  The complement of the open subset is again a manifold with
corners: it has the charts of the complement of the closure and those of the half of the band
which lies outside.

## Main definitions

* `BordismB.TwoBordism.HandleCalculus.Tube W y`: the data.
* `BordismB.TwoBordism.HandleCalculus.Tube.Carrier`: the complement, a manifold with corners.

## Main results

* `BordismB.TwoBordism.HandleCalculus.Tube.contMDiffAt_of_incl`: a map into the complement is
  smooth when it is
  smooth as a map into the bordism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace TwoBordism

open Manifold

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- An open part of the interior of `W` with a band of its frontier by `y`, negative inside. -/
structure HandleCalculus.Tube (W : TwoBordism S T)
    (y : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)) where
  /-- The band. -/
  band : ℝ × y.carrier → W.carrier
  /-- The open part. -/
  inside : Set W.carrier
  isLocalDiffeomorph_band : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1)))
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ band
  injective_band : Injective band
  preserves_band : (halfLine.prod y.orientation).Preserves W.orientation
    fun q : EuclideanHalfSpace 1 × y.carrier => band (halfLineCoord q.1, q.2)
  isOpen_inside : IsOpen inside
  band_mem_inside : ∀ p, band p ∈ inside ↔ p.1 < 0
  closure_inside : closure inside ⊆ inside ∪ band '' {p | p.1 = 0}
  isInteriorPoint : ∀ x ∈ closure (inside ∪ range band),
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).IsInteriorPoint x

namespace HandleCalculus.Tube

variable {W : TwoBordism S T}
  {y : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)}
  (D : HandleCalculus.Tube W y)

/-- What is left of the bordism. -/
def Carrier : Type := {x : W.carrier // x ∉ D.inside}

instance : TopologicalSpace D.Carrier :=
  inferInstanceAs (TopologicalSpace {x : W.carrier // x ∉ D.inside})

instance : T2Space D.Carrier :=
  inferInstanceAs (T2Space {x : W.carrier // x ∉ D.inside})

instance : CompactSpace D.Carrier :=
  isCompact_iff_compactSpace.1 D.isOpen_inside.isClosed_compl.isCompact

/-- The inclusion. -/
def incl (x : D.Carrier) : W.carrier := Subtype.val x

/-- A point outside the removed part. -/
def point (w : W.carrier) (h : w ∉ D.inside) : D.Carrier := ⟨w, h⟩

/-- The inclusion avoids the removed part. -/
theorem incl_notMem (x : D.Carrier) : D.incl x ∉ D.inside := Subtype.property x

/-- The inclusion is injective. -/
theorem injective_incl : Injective D.incl := Subtype.val_injective

/-- The inclusion is continuous. -/
theorem continuous_incl : Continuous D.incl := continuous_subtype_val

/-- A map into the complement is continuous when it is continuous into the bordism. -/
theorem continuous_of_incl {A : Type*} [TopologicalSpace A] {f : A → D.Carrier}
    (h : Continuous (D.incl ∘ f)) : Continuous f :=
  IsEmbedding.subtypeVal.continuous_iff.2 h

/-- The half of the band outside, seen in the bordism. -/
def halfBand (q : EuclideanHalfSpace 1 × y.carrier) : W.carrier :=
  D.band (halfLineCoord q.1, q.2)

/-- The half band avoids the removed part. -/
theorem halfBand_notMem (q : EuclideanHalfSpace 1 × y.carrier) : D.halfBand q ∉ D.inside :=
  fun h => not_lt.2 (halfLineCoord_nonneg q.1) ((D.band_mem_inside _).1 h)

/-- A point of the band is in the closure of the removed part exactly when it is not outside. -/
theorem band_mem_closure_iff (p : ℝ × y.carrier) : D.band p ∈ closure D.inside ↔ p.1 ≤ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases D.closure_inside h with h | ⟨q, hq, e⟩
    · exact ((D.band_mem_inside p).1 h).le
    · rw [← D.injective_band e]
      exact (show q.1 = 0 from hq).le
  · have h1 : p ∈ closure (Iio (0 : ℝ) ×ˢ (univ : Set y.carrier)) := by
      rw [closure_prod_eq, closure_univ, closure_Iio]
      exact ⟨h, mem_univ _⟩
    refine closure_mono ?_ (mem_closure_image
      D.isLocalDiffeomorph_band.contMDiff.continuous.continuousAt h1)
    rintro _ ⟨q, hq, rfl⟩
    exact (D.band_mem_inside q).2 hq.1

/-- The open piece. -/
def outside : TopologicalSpace.Opens W.carrier :=
  ⟨(closure D.inside)ᶜ, isClosed_closure.isOpen_compl⟩

/-- The open piece mapped to the complement. -/
def outsideMap (u : D.outside) : D.Carrier := D.point u.1 fun h => u.2 (subset_closure h)

/-- The half band mapped to the complement. -/
def bandMap (q : EuclideanHalfSpace 1 × y.carrier) : D.Carrier :=
  D.point (D.halfBand q) (D.halfBand_notMem q)

/-- The half band is injective. -/
theorem injective_bandMap : Injective D.bandMap := fun _ _ h => by
  have h' := D.injective_band (congrArg D.incl h)
  exact Prod.ext (halfLine_ext (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2

/-- The half band is smooth. -/
theorem contMDiff_halfBand :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ D.halfBand :=
  D.isLocalDiffeomorph_band.contMDiff.comp
    ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The open piece is openly embedded. -/
theorem isOpenEmbedding_outsideMap : IsOpenEmbedding D.outsideMap := by
  have h1 : IsOpenEmbedding (D.incl ∘ D.outsideMap) :=
    D.outside.isOpen.isOpenEmbedding_subtypeVal
  have hc : Continuous D.outsideMap := D.continuous_of_incl continuous_subtype_val
  refine (isOpenEmbedding_iff _).2
    ⟨IsEmbedding.of_comp hc D.continuous_incl h1.isEmbedding, ?_⟩
  have hr : range D.outsideMap = D.incl ⁻¹' (D.outside : Set W.carrier) := by
    ext x
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hx => ⟨⟨D.incl x, hx⟩, rfl⟩⟩
  rw [hr]
  exact D.outside.isOpen.preimage D.continuous_incl

/-- The half band is openly embedded. -/
theorem isOpenEmbedding_bandMap : IsOpenEmbedding D.bandMap := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (D.continuous_of_incl D.contMDiff_halfBand.continuous) D.injective_bandMap ?_
  refine isOpenMap_of_local_sections fun q => ?_
  have hβ := D.isLocalDiffeomorph_band (halfLineCoord q.1, q.2)
  have hl : hβ.localInverse (D.incl (D.bandMap q)) = (halfLineCoord q.1, q.2) :=
    hβ.localInverse_left_inv hβ.localInverse_mem_target
  have hc : ContinuousAt (fun x : D.Carrier => hβ.localInverse (D.incl x)) (D.bandMap q) :=
    ContinuousAt.comp (g := hβ.localInverse) hβ.localInverse_contMDiffAt.continuousAt
      D.continuous_incl.continuousAt
  refine ⟨fun x => (halfLineMk (hβ.localInverse (D.incl x)).1, (hβ.localInverse (D.incl x)).2),
    (continuous_halfLineMk.continuousAt.comp (continuous_fst.continuousAt.comp hc)).prodMk
      (continuous_snd.continuousAt.comp hc), ?_, ?_⟩
  · simp only [hl, halfLineMk_coord]
  · have e0 : ∀ᶠ w in 𝓝 (D.incl (D.bandMap q)), D.band (hβ.localInverse w) = w :=
      hβ.localInverse_eventuallyEq_right
    have e1 : ∀ᶠ x in 𝓝 (D.bandMap q), D.band (hβ.localInverse (D.incl x)) = D.incl x :=
      D.continuous_incl.continuousAt.eventually e0
    filter_upwards [e1] with x hx
    refine D.injective_incl (Eq.trans ?_ hx)
    show D.band (halfLineCoord (halfLineMk _), _) = _
    rw [halfLineCoord_mk_of_nonneg (not_lt.1 fun h => D.incl_notMem x (hx ▸
      (D.band_mem_inside _).2 h))]

/-- The map from the pieces. -/
def pieceMap : D.outside ⊕ EuclideanHalfSpace 1 × y.carrier → D.Carrier :=
  Sum.elim D.outsideMap D.bandMap

/-- The pieces cover the complement. -/
theorem surjective_pieceMap : Surjective D.pieceMap := by
  intro x
  by_cases hx : D.incl x ∈ closure D.inside
  · rcases D.closure_inside hx with h | ⟨p, hp, e⟩
    · exact absurd h (D.incl_notMem x)
    · refine ⟨Sum.inr (halfLineMk 0, p.2), D.injective_incl ?_⟩
      show D.band (halfLineCoord (halfLineMk 0), p.2) = D.incl x
      rw [halfLineCoord_mk_of_nonneg le_rfl, ← show p.1 = 0 from hp]
      exact e
  · exact ⟨Sum.inl ⟨D.incl x, hx⟩, rfl⟩

/-- The map from the pieces is a local homeomorphism. -/
theorem isLocalHomeomorph_pieceMap : IsLocalHomeomorph D.pieceMap :=
  isLocalHomeomorph_sumElim D.isOpenEmbedding_outsideMap.isLocalHomeomorph
    D.isOpenEmbedding_bandMap.isLocalHomeomorph

/-- Away from the middle the half band is a local diffeomorphism into the bordism. -/
theorem isLocalDiffeomorphAt_halfBand {q : EuclideanHalfSpace 1 × y.carrier}
    (hq : 0 < halfLineCoord q.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      D.halfBand q :=
  IsLocalDiffeomorphAt.comp _ _
    (isLocalDiffeomorphAt_prod_comp_halfLineCoord (κ := id) contDiff_id
      (fun t => by simp) hq)
    (D.isLocalDiffeomorph_band _)

/-- Where two pieces overlap the inclusion after them is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl_pieceMap_of_ne
    {a b : D.outside ⊕ EuclideanHalfSpace 1 × y.carrier}
    (h : D.pieceMap a = D.pieceMap b) (hne : a ≠ b) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (D.incl ∘ D.pieceMap) a := by
  rcases a with u | q
  · exact (isLocalDiffeomorphAt_comp_inl_iff (f := D.incl ∘ D.pieceMap) (x := u)).1
      (isLocalDiffeomorph_subtype_val D.outside u)
  · rcases b with u | q'
    · refine (isLocalDiffeomorphAt_comp_inr_iff (f := D.incl ∘ D.pieceMap) (x := q)).1
        (D.isLocalDiffeomorphAt_halfBand (not_le.1 fun hle => u.2 ?_))
      show (u : W.carrier) ∈ closure D.inside
      rw [show (u : W.carrier) = D.halfBand q from (congrArg D.incl h).symm]
      exact (D.band_mem_closure_iff _).2 hle
    · exact absurd (congrArg Sum.inr (D.injective_bandMap h)) hne

/-- The orientation of the pieces. -/
def pieceOrientation : Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
    (D.outside ⊕ EuclideanHalfSpace 1 × y.carrier) :=
  (W.orientation.restrictOpens D.outside).sum (halfLine.prod y.orientation)

/-- The inclusion after the pieces preserves orientation. -/
theorem preserves_incl_pieceMap :
    D.pieceOrientation.Preserves W.orientation (D.incl ∘ D.pieceMap) :=
  (Orientation.preserves_sum_iff _ _ _ _).2
    ⟨W.orientation.restrictOpens_preserves D.outside, D.preserves_band⟩

/-- The changes of pieces are smooth and preserve orientation. -/
theorem exists_transition_pieceMap {a b : D.outside ⊕ EuclideanHalfSpace 1 × y.carrier}
    (h : D.pieceMap a = D.pieceMap b) :
    ∃ φ : D.outside ⊕ EuclideanHalfSpace 1 × y.carrier →
        D.outside ⊕ EuclideanHalfSpace 1 × y.carrier,
      ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ φ a ∧ φ a = b ∧
        (∀ᶠ z in 𝓝 a, D.pieceMap (φ z) = D.pieceMap z) ∧
          D.pieceOrientation.PreservesAt D.pieceOrientation φ a := by
  classical
  by_cases hne : a = b
  · subst hne
    exact ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl,
      Orientation.preservesAt_id _ _⟩
  · let ι : W.carrier → D.Carrier := fun w =>
      if hw : w ∈ D.inside then D.pieceMap a else D.point w hw
    have hι : ∀ z, D.pieceMap z = ι ((D.incl ∘ D.pieceMap) z) := fun z => by
      simp only [ι, comp_apply, dif_neg (D.incl_notMem _)]
      rfl
    exact exists_preservesAt_transition (by simp)
      (D.isLocalDiffeomorphAt_incl_pieceMap_of_ne h hne)
      (D.isLocalDiffeomorphAt_incl_pieceMap_of_ne h.symm (Ne.symm hne))
      (congrArg D.incl h) hι (D.preserves_incl_pieceMap a) (D.preserves_incl_pieceMap b)

/-- The changes of pieces are smooth. -/
theorem hasContMDiffTransitions_pieceMap :
    HasContMDiffTransitions ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ D.pieceMap := fun _ _ h => by
  obtain ⟨φ, h1, h2, h3, -⟩ := D.exists_transition_pieceMap h
  exact ⟨φ, h1, h2, h3⟩

instance : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1)))
    D.Carrier :=
  D.isLocalHomeomorph_pieceMap.chartedSpace D.surjective_pieceMap

instance : IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ D.Carrier :=
  isManifold_chartedSpace _ _ D.hasContMDiffTransitions_pieceMap

/-- The map from the pieces is a local diffeomorphism. -/
theorem isLocalDiffeomorph_pieceMap : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ D.pieceMap :=
  isLocalDiffeomorph_chartedSpace _ _ D.hasContMDiffTransitions_pieceMap

/-- The orientation of the complement, that of the bordism. -/
def orientation : Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) D.Carrier :=
  (Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    D.pieceOrientation D.isLocalDiffeomorph_pieceMap D.surjective_pieceMap fun a b h => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := D.exists_transition_pieceMap h
      exact ⟨φ, h2, h3, h1.mdifferentiableAt (by simp), h4⟩).exists.choose

/-- The map from the pieces preserves orientation. -/
theorem preserves_pieceMap : D.pieceOrientation.Preserves D.orientation D.pieceMap :=
  (Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    D.pieceOrientation D.isLocalDiffeomorph_pieceMap D.surjective_pieceMap fun a b h => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := D.exists_transition_pieceMap h
      exact ⟨φ, h2, h3, h1.mdifferentiableAt (by simp), h4⟩).exists.choose_spec

/-- The inclusion is smooth. -/
theorem contMDiff_incl :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ D.incl :=
  (D.isLocalDiffeomorph_pieceMap.contMDiff_comp_iff D.surjective_pieceMap).1 (by
    rw [show D.incl ∘ D.pieceMap = Sum.elim (Subtype.val : D.outside → W.carrier) D.halfBand from
      funext fun z => by cases z <;> rfl]
    exact ContMDiff.sumElim contMDiff_subtype_val D.contMDiff_halfBand)

/-- The inclusion preserves orientation. -/
theorem preserves_incl : D.orientation.Preserves W.orientation D.incl := by
  intro x
  obtain ⟨a, rfl⟩ := D.surjective_pieceMap x
  exact Orientation.PreservesAt.of_comp_right (j := D.pieceMap) (ψ := D.incl) (w := a)
    (D.preserves_pieceMap _) (D.preserves_incl_pieceMap _)
    ((D.contMDiff_incl _).mdifferentiableAt (by simp))
    ((D.isLocalDiffeomorph_pieceMap.contMDiff _).mdifferentiableAt (by simp))

/-- Off the closure of the removed part the inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl {x : D.Carrier} (hx : D.incl x ∉ closure D.inside) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ D.incl x :=
  isLocalDiffeomorphAt_of_comp_right (j := D.pieceMap) (ψ := D.incl)
    (w := Sum.inl ⟨D.incl x, hx⟩) (D.isLocalDiffeomorph_pieceMap _)
    ((isLocalDiffeomorphAt_comp_inl_iff (f := D.incl ∘ D.pieceMap)).1
      (isLocalDiffeomorph_subtype_val D.outside _))

/-- The half band is a local diffeomorphism into the complement. -/
theorem isLocalDiffeomorph_bandMap :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ D.bandMap :=
  fun q => (isLocalDiffeomorphAt_comp_inr_iff (f := D.pieceMap) (x := q)).2
    (D.isLocalDiffeomorph_pieceMap _)

/-- A map into the complement is smooth at a point as soon as it is smooth there as a map into
the bordism. -/
theorem contMDiffAt_of_incl {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {A : Type} [TopologicalSpace A]
    [ChartedSpace H' A] {f : A → D.Carrier} {a : A}
    (h : ContMDiffAt J ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (D.incl ∘ f) a) :
    ContMDiffAt J ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ f a := by
  have hc : ContinuousAt f a := IsEmbedding.subtypeVal.continuousAt_iff.2 h.continuousAt
  by_cases hx : D.incl (f a) ∈ closure D.inside
  · rcases D.closure_inside hx with h' | ⟨p, hp, e⟩
    · exact absurd h' (D.incl_notMem _)
    · have hβ := D.isLocalDiffeomorph_band p
      have hr : ContMDiffAt J (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ∞
          (hβ.localInverse ∘ (D.incl ∘ f)) a := by
        refine ContMDiffAt.comp a ?_ h
        rw [comp_apply, ← e]
        exact hβ.localInverse_contMDiffAt
      have e1 : ∀ᶠ z in 𝓝 a,
          D.band (hβ.localInverse (D.incl (f z))) = D.incl (f z) := by
        have h1 : ∀ᶠ w in 𝓝 (D.incl (f a)), D.band (hβ.localInverse w) = w :=
          e ▸ hβ.localInverse_eventuallyEq_right
        exact h.continuousAt.eventually h1
      have e2 : ∀ᶠ z in 𝓝 a, halfLineCoord (halfLineMk (hβ.localInverse (D.incl (f z))).1) =
          (hβ.localInverse (D.incl (f z))).1 := by
        filter_upwards [e1] with z hz
        exact halfLineCoord_mk_of_nonneg (not_lt.1 fun hlt =>
          D.incl_notMem (f z) (hz ▸ (D.band_mem_inside _).2 hlt))
      refine ((D.isLocalDiffeomorph_bandMap _).contMDiffAt.comp a
        (f := fun z => ((halfLineMk (hβ.localInverse (D.incl (f z))).1,
          (hβ.localInverse (D.incl (f z))).2) : EuclideanHalfSpace 1 × y.carrier))
        (ContMDiffAt.prodMk ?_ hr.snd)).congr_of_eventuallyEq ?_
      · exact contMDiffAt_iff_halfLineCoord_comp.2 (hr.fst.congr_of_eventuallyEq e2)
      · filter_upwards [e1, e2] with z hz hz'
        refine D.injective_incl ?_
        show D.incl (f z) = D.band (halfLineCoord _, _)
        rw [hz']
        exact hz.symm
  · exact ((D.isLocalDiffeomorphAt_incl hx).contMDiffAt_comp_iff_left hc).1 h

end HandleCalculus.Tube

end TwoBordism

end BordismB
