/-
The complement of a tube as a bordism between bordisms, with a larger source.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Removed
import Canon.Lemmas.Bordism.CollarRelabel
import Canon.Lemmas.Manifold.SumCollar

/-!
# The complement of a tube as a bordism

The complement of a tube by `y` in a bordism from `S` to `T` is a bordism to `T` from any bordism
`S'` which is the disjoint union of `y` and `S`: the half band is a collar of the new part of the
source, and the collars of `W` are squeezed until they avoid the tube.

## Main definitions

* `BordismB.TwoBordism.HandleCalculus.SourceSplit`: a bordism `S'` split as `y` and `S`.
* `BordismB.TwoBordism.HandleCalculus.Tube.bordism`: the complement as a bordism from `S'` to `T`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace TwoBordism

open Manifold

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The bordism `S'` is the disjoint union of the closed bordism `y` and of `S`, which keeps the
collars of the two ends. -/
structure HandleCalculus.SourceSplit (y : BordismB (ClosedOrientedManifold.empty m)
    (ClosedOrientedManifold.empty m)) (S S' : BordismB M N) where
  /-- The identification. -/
  toDiffeomorph : (y.carrier ⊕ S.carrier) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S'.carrier
  preserves : (y.orientation.sum S.orientation).Preserves S'.orientation toDiffeomorph
  inCollar_eq : ∀ q, S'.inCollar q = toDiffeomorph (Sum.inr (S.inCollar q))
  outCollar_eq : ∀ q, S'.outCollar q = toDiffeomorph (Sum.inr (S.outCollar q))

/-- A collar whose end avoids a closed set avoids it near the end. -/
theorem HandleCalculus.exists_collar_avoids {A F : Type*} [TopologicalSpace A] [TopologicalSpace F]
    [CompactSpace F] {c : EuclideanHalfSpace 1 × F → A} (hc : Continuous c) {K : Set A}
    (hK : IsClosed K) (h0 : ∀ p, halfLineCoord p.1 = 0 → c p ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, halfLineCoord p.1 < δ → c p ∉ K := by
  have hi : Continuous fun q : Icc (0 : ℝ) 1 × F =>
      ((halfLineMk q.1.1, q.2) : EuclideanHalfSpace 1 × F) :=
    (continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hF : IsCompact ((fun q : Icc (0 : ℝ) 1 × F =>
      ((halfLineMk q.1.1, q.2) : EuclideanHalfSpace 1 × F)) ⁻¹' (c ⁻¹' K)) :=
    (hK.preimage (hc.comp hi)).isCompact
  rcases ((fun q : Icc (0 : ℝ) 1 × F =>
      ((halfLineMk q.1.1, q.2) : EuclideanHalfSpace 1 × F)) ⁻¹' (c ⁻¹' K)).eq_empty_or_nonempty
    with he | hne
  · refine ⟨1, one_pos, fun p hp hmem => ?_⟩
    have h : (⟨halfLineCoord p.1, halfLineCoord_nonneg _, hp.le⟩, p.2) ∈
        ((fun q : Icc (0 : ℝ) 1 × F =>
          ((halfLineMk q.1.1, q.2) : EuclideanHalfSpace 1 × F)) ⁻¹' (c ⁻¹' K)) := by
      simpa [halfLineMk_coord] using hmem
    rw [he] at h
    exact h
  · obtain ⟨q₀, hq₀, hmin⟩ := hF.exists_isMinOn hne
      (continuous_subtype_val.comp continuous_fst).continuousOn
    have hpos : 0 < (q₀.1 : ℝ) := lt_of_le_of_ne q₀.1.2.1 fun e => h0 (halfLineMk q₀.1.1, q₀.2)
      (by rw [halfLineCoord_mk_of_nonneg q₀.1.2.1]; exact e.symm) hq₀
    refine ⟨q₀.1, hpos, fun p hp hmem => ?_⟩
    have h : (⟨halfLineCoord p.1, halfLineCoord_nonneg _, hp.le.trans q₀.1.2.2⟩, p.2) ∈
        ((fun q : Icc (0 : ℝ) 1 × F =>
          ((halfLineMk q.1.1, q.2) : EuclideanHalfSpace 1 × F)) ⁻¹' (c ⁻¹' K)) := by
      simpa [halfLineMk_coord] using hmem
    exact not_lt.2 (isMinOn_iff.1 hmin _ h) hp

namespace HandleCalculus.Tube

variable {W : TwoBordism S T}
  {y : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)}
  (D : HandleCalculus.Tube W y)

/-- A closed set around the tube. -/
def core : Set W.carrier := closure (D.inside ∪ range D.band)

/-- The boundary avoids the tube. -/
theorem notMem_core {x : W.carrier}
    (hx : x ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) : x ∉ D.core := fun h =>
  ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (D.isInteriorPoint x h)) hx

/-- The four collars avoid the tube near the boundary. -/
theorem exists_room : ∃ δ : ℝ, 0 < δ ∧
    (∀ p, halfLineCoord p.1 < δ → W.sourceCollar p ∉ D.core) ∧
    (∀ p, halfLineCoord p.1 < δ → W.targetCollar p ∉ D.core) ∧
    (∀ p, halfLineCoord p.1 < δ → W.inCollar p ∉ D.core) ∧
    ∀ p, halfLineCoord p.1 < δ → W.outCollar p ∉ D.core := by
  obtain ⟨a, ha, h₁⟩ := exists_collar_avoids W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous
    (K := D.core) isClosed_closure fun p hp => D.notMem_core (W.boundary_eq ▸
      Or.inl (Or.inl ⟨p, hp, rfl⟩))
  obtain ⟨b, hb, h₂⟩ := exists_collar_avoids W.isLocalDiffeomorph_targetCollar.contMDiff.continuous
    (K := D.core) isClosed_closure fun p hp => D.notMem_core (W.boundary_eq ▸
      Or.inl (Or.inr ⟨p, hp, rfl⟩))
  obtain ⟨c, hc, h₃⟩ := exists_collar_avoids W.isLocalDiffeomorph_inCollar.contMDiff.continuous
    (K := D.core) isClosed_closure fun p hp => D.notMem_core (W.boundary_eq ▸
      Or.inr (Or.inl ⟨p, hp, rfl⟩))
  obtain ⟨d, hd, h₄⟩ := exists_collar_avoids W.isLocalDiffeomorph_outCollar.contMDiff.continuous
    (K := D.core) isClosed_closure fun p hp => D.notMem_core (W.boundary_eq ▸
      Or.inr (Or.inr ⟨p, hp, rfl⟩))
  exact ⟨min (min a b) (min c d), lt_min (lt_min ha hb) (lt_min hc hd),
    fun p hp => h₁ p (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
    fun p hp => h₂ p (hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
    fun p hp => h₃ p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
    fun p hp => h₄ p (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- The room left by the tube in the collars. -/
def room : ℝ := D.exists_room.choose

/-- The squeeze of the collars. -/
def profile : ℝ → ℝ := (exists_contDiff_squeeze D.exists_room.choose_spec.1).choose

/-- The squeeze is smooth, increasing, the identity near zero, and below the room. -/
theorem profile_spec : ContDiff ℝ ∞ D.profile ∧ (∀ t, 0 < deriv D.profile t) ∧
    (∀ t, t ≤ D.room / 4 → D.profile t = t) ∧ ∀ t, D.profile t < D.room :=
  (exists_contDiff_squeeze D.exists_room.choose_spec.1).choose_spec

/-- The room is positive. -/
theorem room_pos : 0 < D.room := D.exists_room.choose_spec.1

/-- The squeeze fixes zero. -/
theorem profile_zero : D.profile 0 = 0 := D.profile_spec.2.2.1 0 (by linarith [D.room_pos])

/-- The squeeze keeps the half line. -/
theorem profile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D.profile t :=
  D.profile_zero ▸ (strictMono_of_deriv_pos D.profile_spec.2.1).monotone ht

/-- A squeezed collar. -/
def squeeze {F : Type} (c : EuclideanHalfSpace 1 × F → W.carrier) :
    EuclideanHalfSpace 1 × F → W.carrier :=
  c ∘ Prod.map (halfLineMap D.profile) id

/-- Near zero the squeeze does nothing. -/
theorem squeeze_of_le {F : Type} (c : EuclideanHalfSpace 1 × F → W.carrier)
    {p : EuclideanHalfSpace 1 × F} (hp : halfLineCoord p.1 ≤ D.room / 4) :
    D.squeeze c p = c p := by
  show c (halfLineMk (D.profile (halfLineCoord p.1)), p.2) = c p
  rw [D.profile_spec.2.2.1 _ hp, halfLineMk_coord]

/-- A squeezed collar avoids the tube. -/
theorem squeeze_notMem {F : Type} {c : EuclideanHalfSpace 1 × F → W.carrier}
    (hc : ∀ p, halfLineCoord p.1 < D.room → c p ∉ D.core) (p : EuclideanHalfSpace 1 × F) :
    D.squeeze c p ∉ D.core :=
  hc _ (by
    show halfLineCoord (halfLineMk (D.profile (halfLineCoord p.1))) < D.room
    rw [halfLineCoord_mk_of_nonneg (D.profile_nonneg (halfLineCoord_nonneg _))]
    exact D.profile_spec.2.2.2 _)

/-- A squeezed collar, in the complement. -/
def avoiding {F : Type} (c : EuclideanHalfSpace 1 × F → W.carrier)
    (hc : ∀ p, halfLineCoord p.1 < D.room → c p ∉ D.core) (p : EuclideanHalfSpace 1 × F) :
    D.Carrier :=
  D.point (D.squeeze c p) fun h => D.squeeze_notMem hc p (subset_closure (Or.inl h))

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {c : EuclideanHalfSpace 1 × F → W.carrier}

/-- A squeezed collar is injective. -/
theorem injective_avoiding {F : Type} {c : EuclideanHalfSpace 1 × F → W.carrier}
    (hi : Injective c) (hc : ∀ p, halfLineCoord p.1 < D.room → c p ∉ D.core) :
    Injective (D.avoiding c hc) := fun _ _ h =>
  injective_prodMap_halfLineMap (strictMono_of_deriv_pos D.profile_spec.2.1) D.profile_zero
    (hi (congrArg D.incl h))

/-- A squeezed collar is a local diffeomorphism into the complement. -/
theorem isLocalDiffeomorph_avoiding
    (hl : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ c)
    (hc : ∀ p, halfLineCoord p.1 < D.room → c p ∉ D.core) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (D.avoiding c hc) := fun p =>
  isLocalDiffeomorphAt_of_comp_left D.injective_incl
    (D.isLocalDiffeomorphAt_incl fun h => D.squeeze_notMem hc p
      (closure_mono subset_union_left h))
    (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos
      D.profile_spec.1 D.profile_spec.2.1 D.profile_zero p) (hl _))

/-- A squeezed collar keeps the behaviour on orientations. -/
theorem preserves_avoiding [FiniteDimensional ℝ E'] [IsManifold J 1 F]
    {oF : Orientation J F} {ε : Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier}
    {ε' : Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) D.Carrier} (hε : ε'.Preserves ε D.incl)
    (hl : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ c)
    (ho : (halfLine.prod oF).Preserves ε c)
    (hc : ∀ p, halfLineCoord p.1 < D.room → c p ∉ D.core) :
    (halfLine.prod oF).Preserves ε' (D.avoiding c hc) := fun p =>
  Orientation.PreservesAt.of_comp_left (g := D.incl) (hε _)
    (Orientation.PreservesAt.comp (g := c) (ho _)
      (Orientation.preserves_prodMap_halfLineMap oF D.profile_spec.1 D.profile_spec.2.1
        (by linarith [D.room_pos]) D.profile_spec.2.2.1 p)
      ((hl _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos
        D.profile_spec.1 D.profile_spec.2.1 D.profile_zero p).mdifferentiableAt (by simp)))
    ((D.contMDiff_incl _).mdifferentiableAt (by simp))
    ((D.isLocalDiffeomorph_avoiding hl hc p).mdifferentiableAt (by simp))

/-- The source of the complement: the half band and the squeezed source. -/
def sourcePair : EuclideanHalfSpace 1 × (y.carrier ⊕ S.carrier) → D.Carrier :=
  Sum.elim id id ∘ Manifold.sumCollar D.bandMap
    (D.avoiding W.sourceCollar D.exists_room.choose_spec.2.1)

/-- A squeezed collar never meets the half band. -/
theorem avoiding_ne_bandMap {F : Type} {c : EuclideanHalfSpace 1 × F → W.carrier}
    (hc : ∀ p, halfLineCoord p.1 < D.room → c p ∉ D.core) (p : EuclideanHalfSpace 1 × F)
    (q : EuclideanHalfSpace 1 × y.carrier) : D.avoiding c hc p ≠ D.bandMap q := fun h =>
  D.squeeze_notMem hc p (subset_closure (Or.inr ⟨_, (congrArg D.incl h).symm⟩))

/-- The source of the complement is injective. -/
theorem injective_sourcePair : Injective D.sourcePair := by
  rintro ⟨t, a | a⟩ ⟨t', b | b⟩ h
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (D.injective_bandMap (a₁ := (t, a)) (a₂ := (t', b)) h)
    exact Prod.ext h1 (congrArg Sum.inl h2)
  · exact absurd h.symm (D.avoiding_ne_bandMap D.exists_room.choose_spec.2.1 (t', b) (t, a))
  · exact absurd h (D.avoiding_ne_bandMap D.exists_room.choose_spec.2.1 (t, a) (t', b))
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (D.injective_avoiding W.injective_sourceCollar D.exists_room.choose_spec.2.1
        (a₁ := (t, a)) (a₂ := (t', b)) h)
    exact Prod.ext h1 (congrArg Sum.inr h2)

/-- The source of the complement is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sourcePair : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ D.sourcePair := by
  rintro ⟨t, a | a⟩
  · exact isLocalDiffeomorphAt_of_comp_prodMap_id_inl (D.isLocalDiffeomorph_bandMap (t, a))
  · exact isLocalDiffeomorphAt_of_comp_prodMap_id_inr
      (D.isLocalDiffeomorph_avoiding W.isLocalDiffeomorph_sourceCollar
        D.exists_room.choose_spec.2.1 (t, a))

/-- The half band preserves orientation into the complement. -/
theorem preserves_bandMap : (halfLine.prod y.orientation).Preserves D.orientation D.bandMap :=
  ((Orientation.preserves_sum_iff _ _ _ _).1 D.preserves_pieceMap).2

/-- The source of the complement preserves orientation. -/
theorem preserves_sourcePair :
    (halfLine.prod (y.orientation.sum S.orientation)).Preserves D.orientation D.sourcePair := by
  intro p
  have h := Orientation.preserves_sumCollar (oP := halfLine) D.preserves_bandMap
    (D.preserves_avoiding D.preserves_incl W.isLocalDiffeomorph_sourceCollar
      W.preserves_sourceCollar D.exists_room.choose_spec.2.1)
  refine Orientation.PreservesAt.comp (g := Sum.elim id id) ?_ (h p) ?_ ?_
  · exact (Orientation.preserves_sum_iff D.orientation D.orientation D.orientation
      (Sum.elim id id)).2 ⟨fun x => Orientation.preservesAt_id D.orientation x,
        fun x => Orientation.preservesAt_id D.orientation x⟩ _
  · exact ((contMDiff_id.sumElim contMDiff_id).contMDiffAt
      (n := ∞)).mdifferentiableAt (by simp)
  · exact (isLocalDiffeomorph_sumCollar D.isLocalDiffeomorph_bandMap
      (D.isLocalDiffeomorph_avoiding W.isLocalDiffeomorph_sourceCollar
        D.exists_room.choose_spec.2.1) p).mdifferentiableAt (by simp)

/-- An identity of two collars near their ends survives their squeezing. -/
theorem avoiding_eq_avoiding {F G : Type} {c : EuclideanHalfSpace 1 × F → W.carrier}
    {d : EuclideanHalfSpace 1 × G → W.carrier}
    (hc : ∀ p, halfLineCoord p.1 < D.room → c p ∉ D.core)
    (hd : ∀ p, halfLineCoord p.1 < D.room → d p ∉ D.core)
    {p : EuclideanHalfSpace 1 × F} {q : EuclideanHalfSpace 1 × G}
    (hp : halfLineCoord p.1 ≤ D.room / 4) (hq : halfLineCoord q.1 ≤ D.room / 4) (h : c p = d q) :
    D.avoiding c hc p = D.avoiding d hd q :=
  D.injective_incl ((D.squeeze_of_le c hp).trans (h.trans (D.squeeze_of_le d hq).symm))

/-- The complement of the tube, a bordism from a split source to the old target. -/
def bordism {S' : BordismB M N} (Φ : HandleCalculus.SourceSplit y S S') : TwoBordism S' T where
  carrier := D.Carrier
  orientation := D.orientation
  sourceCollar := D.sourcePair ∘ Prod.map id Φ.toDiffeomorph.symm
  targetCollar := D.avoiding W.targetCollar D.exists_room.choose_spec.2.2.1
  inCollar := D.avoiding W.inCollar D.exists_room.choose_spec.2.2.2.1
  outCollar := D.avoiding W.outCollar D.exists_room.choose_spec.2.2.2.2
  isLocalDiffeomorph_sourceCollar :=
    isLocalDiffeomorph_collar_comp Φ.toDiffeomorph.symm D.isLocalDiffeomorph_sourcePair
  injective_sourceCollar :=
    injective_collar_comp Φ.toDiffeomorph.symm.toEquiv D.injective_sourcePair
  preserves_sourceCollar :=
    preserves_collar_comp Φ.toDiffeomorph.symm
      (Φ.preserves.of_inverse Φ.toDiffeomorph.apply_symm_apply
        (Φ.toDiffeomorph.mdifferentiable (by simp))
        (Φ.toDiffeomorph.symm.mdifferentiable (by simp)))
      D.isLocalDiffeomorph_sourcePair D.preserves_sourcePair
  isLocalDiffeomorph_targetCollar :=
    D.isLocalDiffeomorph_avoiding W.isLocalDiffeomorph_targetCollar _
  injective_targetCollar := D.injective_avoiding W.injective_targetCollar _
  reverses_targetCollar :=
    D.preserves_avoiding (Orientation.neg_preserves_iff.2
      (Orientation.reverses_neg_iff.2 D.preserves_incl))
      W.isLocalDiffeomorph_targetCollar W.reverses_targetCollar _
  isLocalDiffeomorph_inCollar := D.isLocalDiffeomorph_avoiding W.isLocalDiffeomorph_inCollar _
  injective_inCollar := D.injective_avoiding W.injective_inCollar _
  isLocalDiffeomorph_outCollar := D.isLocalDiffeomorph_avoiding W.isLocalDiffeomorph_outCollar _
  injective_outCollar := D.injective_avoiding W.injective_outCollar _
  disjoint_range_sourceCollar_targetCollar := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨t, p⟩, rfl⟩ ⟨q, hq⟩
    show False
    rcases h : Φ.toDiffeomorph.symm p with a | a
    · exact D.avoiding_ne_bandMap D.exists_room.choose_spec.2.2.1 q (t, a)
        (hq.trans (by simp [sourcePair, Manifold.sumCollar, h]))
    · have e : D.avoiding W.targetCollar D.exists_room.choose_spec.2.2.1 q =
          D.avoiding W.sourceCollar D.exists_room.choose_spec.2.1 (t, a) :=
        hq.trans (by simp [sourcePair, Manifold.sumCollar, h])
      exact Set.disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar ⟨_, rfl⟩
        ⟨_, congrArg D.incl e⟩
  disjoint_range_inCollar_outCollar := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact Set.disjoint_left.1 W.disjoint_range_inCollar_outCollar ⟨_, rfl⟩
      ⟨_, congrArg D.incl hq⟩
  exists_sourceCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
    refine ⟨min ε (D.room / 4), lt_min hε (by linarith [D.room_pos]), fun s t x hs ht => ?_⟩
    show D.sourcePair (s, Φ.toDiffeomorph.symm (S'.inCollar (t, x))) = _
    rw [Φ.inCollar_eq, Diffeomorph.symm_apply_apply]
    exact D.avoiding_eq_avoiding D.exists_room.choose_spec.2.1
      D.exists_room.choose_spec.2.2.2.1 (hs.le.trans (min_le_right _ _))
      (ht.le.trans (min_le_right _ _))
      (h s t x (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)))
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
    refine ⟨min ε (D.room / 4), lt_min hε (by linarith [D.room_pos]), fun s t x hs ht => ?_⟩
    show D.sourcePair (s, Φ.toDiffeomorph.symm (S'.outCollar (t, x))) = _
    rw [Φ.outCollar_eq, Diffeomorph.symm_apply_apply]
    exact D.avoiding_eq_avoiding D.exists_room.choose_spec.2.1
      D.exists_room.choose_spec.2.2.2.2 (hs.le.trans (min_le_right _ _))
      (ht.le.trans (min_le_right _ _))
      (h s t x (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)))
  exists_targetCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
    exact ⟨min ε (D.room / 4), lt_min hε (by linarith [D.room_pos]), fun s t x hs ht =>
      D.avoiding_eq_avoiding _ _ (hs.le.trans (min_le_right _ _))
        (ht.le.trans (min_le_right _ _))
        (h s t x (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)))⟩
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
    exact ⟨min ε (D.room / 4), lt_min hε (by linarith [D.room_pos]), fun s t x hs ht =>
      D.avoiding_eq_avoiding _ _ (hs.le.trans (min_le_right _ _))
        (ht.le.trans (min_le_right _ _))
        (h s t x (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)))⟩
  boundary_eq := by
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hz : ∀ {F : Type} (c : EuclideanHalfSpace 1 × F → W.carrier)
        (p : EuclideanHalfSpace 1 × F), p.1.1 0 = 0 → D.squeeze c p = c p := fun c p hp =>
      D.squeeze_of_le c (by
        show p.1.1 0 ≤ _
        rw [hp]
        linarith [D.room_pos])
    ext x
    constructor
    · intro hx
      by_cases hc : D.incl x ∈ closure D.inside
      · rcases D.closure_inside hc with h | ⟨p, hp, e⟩
        · exact absurd h (D.incl_notMem x)
        · refine Or.inl (Or.inl ⟨(halfLineMk 0, Φ.toDiffeomorph (Sum.inl p.2)),
            halfLineCoord_mk_of_nonneg le_rfl, ?_⟩)
          show D.sourcePair (halfLineMk 0, Φ.toDiffeomorph.symm _) = x
          rw [Diffeomorph.symm_apply_apply]
          refine D.injective_incl ?_
          show D.band (halfLineCoord (halfLineMk 0), p.2) = D.incl x
          rw [halfLineCoord_mk_of_nonneg le_rfl, ← show p.1 = 0 from hp]
          exact e
      · have hb := ((D.isLocalDiffeomorphAt_incl hc).isBoundaryPoint_iff hn).1 hx
        change D.incl x ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier at hb
        rw [W.boundary_eq] at hb
        rcases hb with (⟨p, hp, e⟩ | ⟨p, hp, e⟩) | (⟨p, hp, e⟩ | ⟨p, hp, e⟩)
        · refine Or.inl (Or.inl ⟨(p.1, Φ.toDiffeomorph (Sum.inr p.2)), hp, ?_⟩)
          show D.sourcePair (p.1, Φ.toDiffeomorph.symm _) = x
          rw [Diffeomorph.symm_apply_apply]
          exact D.injective_incl ((hz _ p hp).trans e)
        · exact Or.inl (Or.inr ⟨p, hp, D.injective_incl ((hz _ p hp).trans e)⟩)
        · exact Or.inr (Or.inl ⟨p, hp, D.injective_incl ((hz _ p hp).trans e)⟩)
        · exact Or.inr (Or.inr ⟨p, hp, D.injective_incl ((hz _ p hp).trans e)⟩)
    · rintro ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩))
      · exact ((isLocalDiffeomorph_collar_comp Φ.toDiffeomorph.symm
          D.isLocalDiffeomorph_sourcePair) p).isBoundaryPoint_iff hn |>.1
            (isBoundaryPoint_halfLine_prod hp)
      · exact ((D.isLocalDiffeomorph_avoiding W.isLocalDiffeomorph_targetCollar _ p)
          |>.isBoundaryPoint_iff hn).1 (isBoundaryPoint_halfLine_prod hp)
      · exact ((D.isLocalDiffeomorph_avoiding W.isLocalDiffeomorph_inCollar _ p)
          |>.isBoundaryPoint_iff hn).1 (isBoundaryPoint_halfLine_prod hp)
      · exact ((D.isLocalDiffeomorph_avoiding W.isLocalDiffeomorph_outCollar _ p)
          |>.isBoundaryPoint_iff hn).1 (isBoundaryPoint_halfLine_prod hp)

end HandleCalculus.Tube

end TwoBordism

end BordismB
