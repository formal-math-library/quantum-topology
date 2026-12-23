/-
The two-handles of a framed surgery, glued to the product of the manifold with the line.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.BordismPresentation.Signature.FourBound.FourModel
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceModel

/-!
# The handles of a framed surgery

For a surgery gluing of a 3-manifold `N` along finitely many framed tubes, the product of the
line with `N`, off the half lines of non-negative time over the cores, is glued with one
`ℂ × ℂ` for each tube: `(X, Y)` with `X ≠ 0` is the point at time `|Y|² - |X|²` over the point
`(X / |X|, |X| Y)` of the tube. The result is an open oriented 4-manifold with a height.

## Main definitions

* `BordismPresentation.Signature.HandleCobordism.Carrier g`, with the charts `level g` and
  `handle g i`, the orientation and the height.

## Main results

* `BordismPresentation.Signature.HandleCobordism.handle_eq_level`: the gluing.
* `BordismPresentation.Signature.HandleCobordism.exists_level_or_cocore`: the covering.
-/

open scoped Manifold ContDiff Topology
open Set Function Module TopologicalSpace BordismB
open Canon (coreCircle IsFramedSurgeryGluing)
open Canon.RokhlinTrace

noncomputable section

namespace BordismPresentation.Signature.HandleCobordism

variable {N N' : ClosedOrientedManifold 3} {ι : Type} {τ : ι → Circle × ℂ → N.carrier}
  {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}

/-- The line times three-space has dimension four. -/
theorem finrank_lineSpace : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
  simp

/-- The height and the point of the tube over which a point of a handle lies. -/
def timeTube (t : Circle × ℂ → N.carrier) (p : ℂ × ℂ) : ℝ × N.carrier :=
  ((handleTube p).2, t (handleTube p).1)

variable (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)

include g in
/-- The cores are closed. -/
theorem isClosed_cores : IsClosed (⋃ i, coreCircle (τ i)) := by
  have := g.link.finite
  exact isClosed_iUnion_of_finite fun i => (isCompact_range
    ((g.link.tube i).isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)))
    |>.isClosed

include g in
/-- A tube point off the core is off every core. -/
theorem tube_notMem_cores (i : ι) {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    τ i q ∉ ⋃ j, coreCircle (τ j) := by
  intro h
  obtain ⟨j, z, hz⟩ := mem_iUnion.1 h
  obtain rfl : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (g.link.disjoint hne) (mem_range_self q) ⟨(z, 0), hz⟩
  exact hq (congrArg Prod.snd ((g.link.tube i).isOpenEmbedding.injective hz)).symm

/-- The product of the line and `N` off the half lines of non-negative time over the cores. -/
def levelDomain : Opens (ℝ × N.carrier) :=
  ⟨{q | q.1 < 0 ∨ q.2 ∉ ⋃ i, coreCircle (τ i)},
    (isOpen_lt continuous_fst continuous_const).union
      ((isClosed_cores g).isOpen_compl.preimage continuous_snd)⟩

/-- The product of the line and `N` off those half lines, as a manifold over four-space. -/
abbrev Levels : Type := OverFour (𝓘(ℝ, ℝ).prod (𝓡 3)) finrank_lineSpace (levelDomain g)

/-- A point of a tube and a height, on the target of the handle, are off the half lines. -/
theorem mem_levelDomain_tube (i : ι) {q : (Circle × ℂ) × ℝ} (hq : q ∈ handleTarget) :
    (q.2, τ i q.1) ∈ levelDomain g :=
  hq.elim (fun h => .inr (tube_notMem_cores g i h)) .inl

/-- The point of a handle off the cocore lies over the domain of the levels. -/
theorem timeTube_mem_levelDomain (i : ι) {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    timeTube (τ i) p ∈ levelDomain g :=
  mem_levelDomain_tube g i (handleTube_mem hp)

/-- The place of a tube among the handles. -/
def handleIndex (i : ι) : Fin (Nat.card ι + 1) :=
  haveI := g.link.finite
  (Finite.equivFin ι i).castSucc

/-- Different tubes have different handles. -/
theorem handleIndex_injective : Injective (handleIndex g) := by
  have := g.link.finite
  exact (Fin.castSucc_injective _).comp (Finite.equivFin ι).injective

/-- The handles in use. -/
def usedHandles : Set (Handles (Nat.card ι + 1)) :=
  {b | ∃ i, slot b = handleIndex g i}

/-- Being in use depends on the handle alone. -/
theorem isOpen_usedHandles : IsOpen (usedHandles g) :=
  isOpen_iff_mem_nhds.2 fun b hb => by
    filter_upwards [eventually_slot_eq b] with c hc
    exact hb.imp fun _ h => hc.trans h

/-- The handles in use off their cocores. -/
def attachDomain : Opens (Handles (Nat.card ι + 1)) :=
  ⟨usedHandles g ∩ {b | (handleCoord b).1 ≠ 0}, (isOpen_usedHandles g).inter
    (isOpen_ne.preimage (continuous_fst.comp contMDiff_handleCoord.continuous))⟩

variable [Nonempty N.carrier]

/-- A point of the product, as a point of the levels. -/
def levelPoint (q : ℝ × N.carrier) : Levels g :=
  open Classical in
  OverFour.diffeomorph _ finrank_lineSpace (levelDomain g)
    (if h : q ∈ levelDomain g then ⟨q, h⟩ else
      ⟨(-1, Classical.arbitrary _), .inl neg_one_lt_zero⟩)

/-- The point of the product which a point of a handle is attached to. -/
def attachPoint (b : Handles (Nat.card ι + 1)) : ℝ × N.carrier :=
  open Classical in
  if h : ∃ i, slot b = handleIndex g i then timeTube (τ h.choose) (handleCoord b)
  else (-1, Classical.arbitrary _)

/-- The attaching point on the handle of a given tube. -/
theorem attachPoint_of_slot {b : Handles (Nat.card ι + 1)} {i : ι}
    (hb : slot b = handleIndex g i) : attachPoint g b = timeTube (τ i) (handleCoord b) := by
  have h : ∃ i, slot b = handleIndex g i := ⟨i, hb⟩
  rw [attachPoint, dif_pos h, handleIndex_injective g (h.choose_spec.symm.trans hb)]

/-- A point of the domain, as a point of the levels. -/
theorem levelPoint_of_mem {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) :
    levelPoint g q = OverFour.diffeomorph _ finrank_lineSpace (levelDomain g) ⟨q, hq⟩ := by
  rw [levelPoint, dif_pos hq]

/-- The points of the levels are those of the domain, once each. -/
theorem injOn_levelPoint : InjOn (levelPoint g) (levelDomain g) := fun q hq q' hq' h => by
  rw [levelPoint_of_mem g hq, levelPoint_of_mem g hq'] at h
  exact congrArg Subtype.val ((OverFour.diffeomorph _ _ _).injective h)

/-- The passage to the levels is a local diffeomorphism on the domain. -/
theorem isLocalDiffeomorphAt_levelPoint {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (levelPoint g) q :=
  Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (Manifold.isLocalDiffeomorph_subtype_val (levelDomain g) ⟨q, hq⟩)
    ((OverFour.diffeomorph _ finrank_lineSpace (levelDomain g)).isLocalDiffeomorph ⟨q, hq⟩)
    (Filter.Eventually.of_forall fun u => levelPoint_of_mem g u.2)

/-- The orientation of the levels: the line first. -/
def levelOrientation : Manifold.Orientation (𝓡 4) (Levels g) :=
  OverFour.orientation _ finrank_lineSpace (levelDomain g)
    ((Manifold.lineOrientation.prod N.orientation).restrictOpens (levelDomain g))

/-- The passage to the levels preserves orientation on the domain. -/
theorem preservesAt_levelPoint {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) :
    (Manifold.lineOrientation.prod N.orientation).PreservesAt (levelOrientation g)
      (levelPoint g) q := by
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (w := ⟨q, hq⟩)
    ((Manifold.Orientation.restrictOpens_preserves _ _) _) ?_
    ((isLocalDiffeomorphAt_levelPoint g hq).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  exact (OverFour.preserves_diffeomorph _ finrank_lineSpace (levelDomain g) _ _
    ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => (levelPoint_of_mem g u.2).symm)

omit [Nonempty N.carrier] in
include g in
/-- Where a point of a handle is attached, a tube is read through the model. -/
theorem isLocalDiffeomorphAt_timeTube (i : ι) {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (timeTube (τ i)) p := by
  have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ∞ handleTube p :=
    ⟨handleChart, hp, fun _ _ => rfl⟩
  have h₂ := ((g.link.tube i).isLocalDiffeomorph (handleTube p).1).prodMap
    ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph (handleTube p).2)
  exact ((h₁.comp _ _ h₂).comp _ _
    ((Diffeomorph.prodComm (𝓡 3) 𝓘(ℝ, ℝ) N.carrier ℝ ∞).isLocalDiffeomorph _)
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

/-- The attaching map. -/
def attach (b : Handles (Nat.card ι + 1)) : Levels g := levelPoint g (attachPoint g b)

/-- A point of the handles is attached over the domain. -/
theorem attachPoint_mem {b : Handles (Nat.card ι + 1)} (hb : b ∈ attachDomain g) :
    attachPoint g b ∈ levelDomain g := by
  obtain ⟨⟨i, hi⟩, hb⟩ := hb
  exact attachPoint_of_slot g hi ▸ timeTube_mem_levelDomain g i hb

/-- Attaching is injective. -/
theorem injOn_attach : InjOn (attach g) (attachDomain g) := by
  intro b hb c hc h
  have h := injOn_levelPoint g (attachPoint_mem g hb) (attachPoint_mem g hc) h
  obtain ⟨⟨i, hi⟩, hb⟩ := hb
  obtain ⟨⟨j, hj⟩, hc⟩ := hc
  rw [attachPoint_of_slot g hi, attachPoint_of_slot g hj] at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain rfl : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (g.link.disjoint hne) (mem_range_self _) ⟨_, h₂.symm⟩
  exact handleCoord_injective (hi.trans hj.symm) (handleChart.injOn hb hc
    (Prod.ext ((g.link.tube i).isOpenEmbedding.injective h₂) h₁))

/-- Near a point of the handle of a tube the attaching point is read through that tube. -/
theorem eventually_attachPoint {b : Handles (Nat.card ι + 1)} {i : ι}
    (hb : slot b = handleIndex g i) :
    attachPoint g =ᶠ[𝓝 b] timeTube (τ i) ∘ handleCoord := by
  filter_upwards [eventually_slot_eq b] with c hc
  exact attachPoint_of_slot g (hc.trans hb)

/-- Attaching is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_attach {b : Handles (Nat.card ι + 1)} (hb : b ∈ attachDomain g) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (attach g) b := by
  have hmem := attachPoint_mem g hb
  obtain ⟨⟨i, hi⟩, hb⟩ := hb
  exact ((((isLocalDiffeomorph_handleCoord b).comp _ _ (isLocalDiffeomorphAt_timeTube g i hb)
    ).congr_of_eventuallyEq (eventually_attachPoint g hi)).comp _ _
      (isLocalDiffeomorphAt_levelPoint g hmem))

instance : Nonempty (Handles (Nat.card ι + 1)) := ⟨handlePoint (Fin.last _) 0⟩

/-- The gluing data of the handles and the levels. -/
def gluingData : Manifold.OpenGluing (Handles (Nat.card ι + 1)) (Levels g) :=
  (Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt (attachDomain g) (attach g)
    (injOn_attach g) fun _ h => isLocalDiffeomorphAt_attach g h).choose

/-- The gluing data: the domain, the image, the map and their smoothness. -/
theorem gluingData_spec : (gluingData g).U = attachDomain g ∧
    ((gluingData g).V : Set (Levels g)) = attach g '' attachDomain g ∧
    (gluingData g).σ = attach g ∧ (gluingData g).IsSmooth (𝓡 4) ∞ :=
  (Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt (attachDomain g) (attach g)
    (injOn_attach g) fun _ h => isLocalDiffeomorphAt_attach g h).choose_spec

/-- The gluing data are smooth. -/
theorem isSmooth_gluingData : (gluingData g).IsSmooth (𝓡 4) ∞ := (gluingData_spec g).2.2.2

instance : IsManifold (𝓡 4) ∞ (gluingData g).Space :=
  Manifold.OpenGluing.isManifold (isSmooth_gluingData g)

/-- The levels with the handles in use. -/
def usedPart : Opens (gluingData g).Space :=
  ⟨range (gluingData g).inr ∪ (gluingData g).inl '' usedHandles g,
    (gluingData g).isOpenEmbedding_inr.isOpen_range.union
      ((gluingData g).isOpenEmbedding_inl.isOpenMap _ (isOpen_usedHandles g))⟩

/-- The points of the levels and of the handles of the surgery. -/
abbrev Carrier : Type := usedPart g

/-- The point at a time over a point of `N`. -/
def level (q : ℝ × N.carrier) : Carrier g :=
  ⟨(gluingData g).inr (levelPoint g q), .inl (mem_range_self _)⟩

/-- The point of a handle with given coordinates. -/
def handle (i : ι) (p : ℂ × ℂ) : Carrier g :=
  ⟨(gluingData g).inl (handlePoint (handleIndex g i) p),
    .inr (mem_image_of_mem _ ⟨i, slot_handlePoint _ _⟩)⟩

/-- The coordinates of a handle lie on it. -/
theorem attachPoint_handlePoint (i : ι) (p : ℂ × ℂ) :
    attachPoint g (handlePoint (handleIndex g i) p) = timeTube (τ i) p := by
  rw [attachPoint_of_slot g (slot_handlePoint _ _), handleCoord_handlePoint]

omit [Nonempty N.carrier] in
/-- The coordinates with non-zero first part are in the attaching domain. -/
theorem handlePoint_mem_attachDomain {i : ι} {p : ℂ × ℂ} :
    handlePoint (handleIndex g i) p ∈ attachDomain g ↔ p.1 ≠ 0 := by
  constructor
  · exact fun h => by simpa [handleCoord_handlePoint] using h.2
  · exact fun h => ⟨⟨i, slot_handlePoint _ _⟩, by simpa [handleCoord_handlePoint] using h⟩

/-- Off the cocore a handle is glued to the tube times the line. -/
theorem handle_eq_level (i : ι) {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    handle g i p = level g ((handleTube p).2, τ i (handleTube p).1) := by
  obtain ⟨hU, -, hσ, -⟩ := gluingData_spec g
  refine Subtype.ext
    (((gluingData g).inr_σ (x := handlePoint (handleIndex g i) p) ?_).symm.trans ?_)
  · rw [hU]
    exact (handlePoint_mem_attachDomain g).2 hp
  · rw [hσ, attach, attachPoint_handlePoint]
    rfl

/-- A point of the levels is a point of a handle exactly where they are glued. -/
theorem level_eq_handle_iff {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) {i : ι} {p : ℂ × ℂ} :
    level g q = handle g i p ↔ p.1 ≠ 0 ∧ q = ((handleTube p).2, τ i (handleTube p).1) := by
  refine ⟨fun h => ?_, fun ⟨hp, h⟩ => h ▸ (handle_eq_level g i hp).symm⟩
  obtain ⟨hU, -, hσ, -⟩ := gluingData_spec g
  obtain ⟨h₁, h₂⟩ := (gluingData g).inl_eq_inr_iff.1 (congrArg Subtype.val h).symm
  rw [hU, handlePoint_mem_attachDomain g] at h₁
  rw [hσ, attach, attachPoint_handlePoint] at h₂
  exact ⟨h₁, (injOn_levelPoint g (timeTube_mem_levelDomain g i h₁) hq h₂).symm⟩

/-- The levels are embedded. -/
theorem injOn_level : InjOn (level g) (levelDomain g) := fun _ hq _ hq' h =>
  injOn_levelPoint g hq hq' ((gluingData g).inr_injective (congrArg Subtype.val h))

/-- The handles are embedded and disjoint. -/
theorem handle_eq_iff {i j : ι} {p q : ℂ × ℂ} : handle g i p = handle g j q ↔ i = j ∧ p = q := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have h := (gluingData g).inl_injective (congrArg Subtype.val h)
  refine ⟨handleIndex_injective g ?_, ?_⟩
  · simpa only [slot_handlePoint] using congrArg slot h
  · simpa only [handleCoord_handlePoint] using congrArg handleCoord h

/-- Every point is over the domain of the levels or on a cocore. -/
theorem exists_level_or_cocore (x : Carrier g) :
    (∃ q ∈ levelDomain g, level g q = x) ∨ ∃ i w, handle g i (0, w) = x := by
  rcases x with ⟨x, ⟨y, rfl⟩ | ⟨b, ⟨i, hi⟩, rfl⟩⟩
  · set d := (OverFour.diffeomorph _ finrank_lineSpace (levelDomain g)).symm y
    refine .inl ⟨d, d.2, Subtype.ext (congrArg (gluingData g).inr ?_)⟩
    rw [levelPoint_of_mem g d.2]
    exact (OverFour.diffeomorph _ _ _).apply_symm_apply y
  · have hb : handlePoint (handleIndex g i) (handleCoord b) = b := hi ▸ handlePoint_handleCoord b
    by_cases hz : (handleCoord b).1 = 0
    · exact .inr ⟨i, (handleCoord b).2, Subtype.ext (congrArg (gluingData g).inl
        ((congrArg _ (show ((0, (handleCoord b).2) : ℂ × ℂ) = handleCoord b from
          Prod.ext hz.symm rfl)).trans hb))⟩
    · exact .inl ⟨_, timeTube_mem_levelDomain g i hz, (handle_eq_level g i hz).symm.trans
        (Subtype.ext (congrArg (gluingData g).inl hb))⟩

/-- The inclusion of the levels is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_level {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (level g) q := by
  have h := (isLocalDiffeomorphAt_levelPoint g hq).comp _ _
    ((gluingData g).isLocalDiffeomorphAt_inr (isSmooth_gluingData g) _)
  exact IsLocalDiffeomorphAt.of_comp
    (Manifold.isLocalDiffeomorph_subtype_val (usedPart g) (level g q))
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.contMDiffAt.continuousAt) h

/-- The inclusion of a handle is a local diffeomorphism. -/
theorem isLocalDiffeomorph_handle (i : ι) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (handle g i) := by
  intro p
  have hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (handlePoint (handleIndex g i)) p :=
    IsLocalDiffeomorphAt.of_comp (isLocalDiffeomorph_handleCoord _)
      (contMDiff_handlePoint _).continuous.continuousAt
      (((Diffeomorph.refl 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ∞).isLocalDiffeomorph p).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (handleCoord_handlePoint _)))
  have h := hc.comp _ _ ((gluingData g).isLocalDiffeomorphAt_inl (isSmooth_gluingData g) _)
  exact IsLocalDiffeomorphAt.of_comp
    (Manifold.isLocalDiffeomorph_subtype_val (usedPart g) (handle g i p))
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.contMDiffAt.continuousAt) h

/-- A fixed orientation of the coordinates of a handle. -/
abbrev pairOrientation : Manifold.Orientation 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  Manifold.Orientation.ofModel _ (finBasis ℝ (ℂ × ℂ)).orientation

/-- The handles whose attaching map preserves the fixed orientation. -/
def IsPositiveSlot (k : Fin (Nat.card ι + 1)) : Prop :=
  ∀ i, k = handleIndex g i → ∀ p : ℂ × ℂ, p.1 ≠ 0 →
    pairOrientation.PreservesAt (Manifold.lineOrientation.prod N.orientation) (timeTube (τ i)) p

/-- The coordinates of the handles, oriented by the fixed orientation. -/
def coordOrientation (n : ℕ) : Manifold.Orientation (𝓡 4) (Handles n) :=
  pairOrientation.comap handleCoord (contMDiff_handleCoord.of_le (by simp)) fun b =>
    ((isLocalDiffeomorph_handleCoord b).mfderivToContinuousLinearEquiv (by simp)).bijective

open Classical in
/-- The orientation of the handles for which attaching preserves orientation. -/
def handlesOrientation : Manifold.Orientation (𝓡 4) (Handles (Nat.card ι + 1)) where
  toFun b := if IsPositiveSlot g (slot b) then (coordOrientation _).toFun b
    else (-coordOrientation _).toFun b
  locally_const b := by
    filter_upwards [(coordOrientation _).locally_const b,
      (-coordOrientation (Nat.card ι + 1)).locally_const b, eventually_slot_eq b] with c h₁ h₂ hc
    rw [hc]
    split_ifs
    · exact h₁
    · exact h₂

/-- Attaching preserves orientation. -/
theorem preservesAt_attach {b : Handles (Nat.card ι + 1)} (hb : b ∈ attachDomain g) :
    (handlesOrientation g).PreservesAt (levelOrientation g) (attach g) b := by
  classical
  have hmem := attachPoint_mem g hb
  obtain ⟨⟨i, hi⟩, hb⟩ := hb
  have hd := (isLocalDiffeomorph_handleCoord b).contMDiffAt.mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have ht := (isLocalDiffeomorphAt_timeTube g i hb).contMDiffAt.mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hp : (handlesOrientation g).PreservesAt (Manifold.lineOrientation.prod N.orientation)
      (timeTube (τ i) ∘ handleCoord) b := by
    have hcoord := Manifold.Orientation.preserves_comap pairOrientation
      (handleCoord (n := Nat.card ι + 1)) (contMDiff_handleCoord.of_le (by simp))
      (fun c => ((isLocalDiffeomorph_handleCoord c).mfderivToContinuousLinearEquiv
        (by simp)).bijective) b
    rw [Manifold.Orientation.preservesAt_iff_carriesOrientation]
    simp only [handlesOrientation]
    split_ifs with h
    · exact ((h i hi _ hb).comp hcoord ht hd)
    · have hU : IsPreconnected {p : ℂ × ℂ | p.1 ≠ 0} := by
        have h0 := (isConnected_compl_singleton_of_one_lt_rank
          (by simp [Complex.rank_real_complex]) (0 : ℂ)).isPreconnected.prod
            (isPreconnected_univ (α := ℂ))
        exact (Set.ext fun p => by simp : ({0}ᶜ : Set ℂ) ×ˢ univ = {p : ℂ × ℂ | p.1 ≠ 0}) ▸ h0
      rcases pairOrientation.forall_preservesAt_or_forall_neg
          (Manifold.lineOrientation.prod N.orientation) (n := ∞) (by simp) hU
          (fun p hp => isLocalDiffeomorphAt_timeTube g i hp) with h' | h'
      · refine absurd (fun j hj => ?_) h
        obtain rfl := handleIndex_injective g (hi.symm.trans hj)
        exact h'
      · have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2 ((h' _ hb).comp hcoord ht hd)
        exact Manifold.Orientation.neg_neg (Manifold.lineOrientation.prod N.orientation) ▸ h2
  exact ((preservesAt_levelPoint g hmem).comp (hp.congr_of_eventuallyEq
    (eventually_attachPoint g hi).symm)
      ((isLocalDiffeomorphAt_levelPoint g hmem).contMDiffAt.mdifferentiableAt (by simp))
      ((ht.comp b hd).congr_of_eventuallyEq (eventually_attachPoint g hi)))

/-- The glued space has an orientation which is that of the handles and that of the levels. -/
theorem exists_spaceOrientation : ∃ o : Manifold.Orientation (𝓡 4) (gluingData g).Space,
    (handlesOrientation g).Preserves o (gluingData g).inl ∧
      (levelOrientation g).Preserves o (gluingData g).inr := by
  obtain ⟨hU, -, hσ, -⟩ := gluingData_spec g
  refine Manifold.OpenGluing.exists_orientation
    ⟨fun x hx => ((isSmooth_gluingData g).1 x hx).of_le (by simp),
      fun x hx => ((isSmooth_gluingData g).2 x hx).of_le (by simp)⟩ _ _ fun x hx => ?_
  rw [hσ]
  exact preservesAt_attach g (hU ▸ hx)

/-- The orientation of the handles and levels. -/
def orientation : Manifold.Orientation (𝓡 4) (Carrier g) :=
  (exists_spaceOrientation g).choose.restrictOpens (usedPart g)

/-- The inclusion of the levels preserves orientation, the line first. -/
theorem preservesAt_level {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) :
    (Manifold.lineOrientation.prod N.orientation).PreservesAt (orientation g) (level g) q := by
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    (Manifold.Orientation.restrictOpens_preserves _ _ _)
    (((exists_spaceOrientation g).choose_spec.2 _).comp (preservesAt_levelPoint g hq)
      (((gluingData g).isLocalDiffeomorphAt_inr (isSmooth_gluingData g) _
        ).contMDiffAt.mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_levelPoint g hq).contMDiffAt.mdifferentiableAt (by simp)))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_level g hq).contMDiffAt.mdifferentiableAt (by simp))

open Classical in
/-- The height: the time on the levels, `|Y|² - |X|²` on the handles. -/
def height (x : Carrier g) : ℝ :=
  (gluingData g).desc (fun b => (handleTube (handleCoord b)).2)
    (fun y => ((OverFour.diffeomorph _ finrank_lineSpace (levelDomain g)).symm y).1.1) x.1

/-- The two readings of the height agree where the pieces are glued. -/
theorem height_compatible {b : Handles (Nat.card ι + 1)} (hb : b ∈ (gluingData g).U) :
    (handleTube (handleCoord b)).2 = ((OverFour.diffeomorph _ finrank_lineSpace
      (levelDomain g)).symm ((gluingData g).σ b)).1.1 := by
  obtain ⟨hU, -, hσ, -⟩ := gluingData_spec g
  rw [hU] at hb
  rw [hσ, attach, levelPoint_of_mem g (attachPoint_mem g hb), Diffeomorph.symm_apply_apply]
  obtain ⟨⟨i, hi⟩, -⟩ := hb
  exact (congrArg Prod.fst (attachPoint_of_slot g hi)).symm

/-- The height on a handle. -/
theorem height_handle (i : ι) (p : ℂ × ℂ) :
    height g (handle g i p) = ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 := by
  simp [height, handle, handleCoord_handlePoint, handleTube]

/-- The height on the levels is the time. -/
theorem height_level {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) : height g (level g q) = q.1 := by
  simp only [height, level]
  rw [Manifold.OpenGluing.desc_inr _ (fun _ h => height_compatible g h), levelPoint_of_mem g hq,
    Diffeomorph.symm_apply_apply]

/-- The height is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (height g) :=
  (Manifold.OpenGluing.contMDiff_desc (isSmooth_gluingData g)
    (fun _ h => height_compatible g h)
    (((contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)).contMDiff.comp contMDiff_handleCoord)
    (contMDiff_fst.comp (contMDiff_subtype_val.comp
      (OverFour.diffeomorph _ finrank_lineSpace (levelDomain g)).symm.contMDiff))).comp
        contMDiff_subtype_val

/-- The glued space is Hausdorff. -/
instance : T2Space (gluingData g).Space := by
  obtain ⟨hU, hV, hσ, -⟩ := gluingData_spec g
  refine Manifold.OpenGluing.t2Space _ fun b y hb hy => ?_
  rw [hU] at hb
  set d := (OverFour.diffeomorph _ finrank_lineSpace (levelDomain g)).symm y with hd
  have hdy : levelPoint g d.1 = y := by
    rw [levelPoint_of_mem g d.2]
    exact (OverFour.diffeomorph _ _ _).apply_symm_apply y
  by_cases hu : b ∈ usedHandles g
  swap
  · refine ⟨{c | slot c = slot b}, univ, isOpen_iff_mem_nhds.2 fun c (hc : slot c = slot b) => by
      filter_upwards [eventually_slot_eq c] with e he using he.trans hc, isOpen_univ, rfl,
      mem_univ _, fun c hc hcU => absurd ?_ hu⟩
    rw [hU] at hcU
    obtain ⟨i, hi⟩ := hcU.1
    exact ⟨i, hc ▸ hi⟩
  have hz : (handleCoord b).1 = 0 := by
    by_contra hne
    exact hb ⟨hu, hne⟩
  have := g.link.finite
  let K := ⋃ i, τ i '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (g.link.tube i).isOpenEmbedding.continuous).isClosed
  have hdK : d.1.2 ∉ K := fun hm => by
    obtain ⟨i, r, -, hr⟩ := mem_iUnion.1 hm
    refine hy ?_
    rw [← SetLike.mem_coe, hV]
    have ht : (r, d.1.1) ∈ handleTarget := by
      rcases d.2 with h | h
      · exact .inr h
      · exact .inl fun h0 => h (mem_iUnion.2 ⟨i, r.1, hr ▸ congrArg _ (Prod.ext rfl h0.symm)⟩)
    refine ⟨handlePoint (handleIndex g i) (handleUntube (r, d.1.1)),
      (handlePoint_mem_attachDomain g).2 (handleChart.map_target ht), ?_⟩
    rw [attach, attachPoint_handlePoint, timeTube, handleTube_handleUntube ht, ← hdy]
    exact congrArg _ (Prod.ext rfl hr)
  have hc : Continuous fun c : Handles (Nat.card ι + 1) =>
      ‖(handleCoord c).1‖ * ‖(handleCoord c).2‖ :=
    ((continuous_fst.norm).mul continuous_snd.norm).comp contMDiff_handleCoord.continuous
  refine ⟨{c | ‖(handleCoord c).1‖ * ‖(handleCoord c).2‖ < 1},
    {z | ((OverFour.diffeomorph _ finrank_lineSpace (levelDomain g)).symm z).1.2 ∉ K},
    isOpen_lt hc continuous_const,
    hK.isOpen_compl.preimage (continuous_snd.comp (continuous_subtype_val.comp
      (OverFour.diffeomorph _ finrank_lineSpace (levelDomain g)).symm.continuous)),
    by simp [hz], hdK, fun c (hc : _ < (1 : ℝ)) hcU hcK => hcK ?_⟩
  rw [hU] at hcU
  obtain ⟨i, hi⟩ := hcU.1
  rw [hσ, attach, levelPoint_of_mem g (attachPoint_mem g hcU), Diffeomorph.symm_apply_apply]
  refine mem_iUnion.2 ⟨i, (handleTube (handleCoord c)).1, ⟨mem_univ _, ?_⟩, ?_⟩
  · simpa [handleTube] using hc.le
  · exact (congrArg Prod.snd (attachPoint_of_slot g hi)).symm

end BordismPresentation.Signature.HandleCobordism
