/-
Composites that differ in the diagram of one hole by a renaming of its darts.
-/
import Canon.BarNatan.MovieCode
import Canon.Lemmas.BarNatan.TangleAct
import Canon.Lemmas.BarNatan.MovieSameCurve
import Canon.Lemmas.BarNatan.PlanarMapId
import Canon.Lemmas.BarNatan.PlanarUnit

/-!
# Composites with transferred darts

A renaming of the darts of a tangle diagram that carries its arcs to those of a second diagram in
the same disk carries the arcs of a composite with the first diagram in the hole `0` to those of the
composite with the second, and the closed curves without crossings to such curves.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.DartTransfer`: such a renaming.
* `BarNatan.OrientedPlanarArcCode.compositeDart`: the darts of a composite, by the pieces.
* `BarNatan.OrientedPlanarArcCode.composite_pair_transfer`: arcs of composites go to arcs.
* `BarNatan.OrientedPlanarArcCode.loopTransfer`: the closed curves without crossings go along.
* `BarNatan.OrientedPlanarArcCode.actLoop_iff`, `not_loopOnStrand`: the persistent closed curves
  of the step between the composites are those that correspond.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

/-- A renaming of the darts of a tangle diagram that carries its arcs to those of a second one,
the ends of the disk being kept. -/
structure DartTransfer {s : List Bool} (L L' : OrientedTangleDiagram s) where
  /-- The renaming. -/
  dart : (Σ _ : Fin L.numCrossings, Fin 4) ≃ (Σ _ : Fin L'.numCrossings, Fin 4)
  /-- Arcs go to arcs. -/
  pair_map : ∀ x, L'.arcs.pair (Sum.map id dart x) = Sum.map id dart (L.arcs.pair x)
  /-- The two diagrams have as many closed curves without crossings. -/
  loops_eq : L.arcs.loops = L'.arcs.loops

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

/-- The dart of a composite diagram at a dart of one of its pieces. -/
def compositeDart {d : ℕ} {ss : Fin d → List Bool} (T : ∀ i, OrientedTangleDiagram (ss i))
    {k : ℕ} (x : Σ i, Σ _ : Fin (T i).numCrossings, Fin 4) :
    ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) k :=
  Sum.inr ⟨finSigmaFinEquiv ⟨x.1, x.2.1⟩, x.2.2⟩

theorem compositeDart_injective {d : ℕ} {ss : Fin d → List Bool}
    (T : ∀ i, OrientedTangleDiagram (ss i)) {k : ℕ} :
    Function.Injective (compositeDart T (k := k)) := by
  rintro ⟨i, c, p⟩ ⟨j, e, r⟩ h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj (Sum.inr_injective h)
  obtain ⟨rfl, h₃⟩ := Sigma.mk.inj (finSigmaFinEquiv.injective h₁)
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₂
  rfl

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (φ : L.DartTransfer L')
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- The renaming of the darts piece by piece. -/
def pieceTransfer : ∀ i, (Σ _ : Fin (withActive L T i).numCrossings, Fin 4) ≃
    (Σ _ : Fin (withActive L' T i).numCrossings, Fin 4) :=
  Fin.cases φ.dart fun _ => Equiv.refl _

/-- The renaming of all marked points of an arc diagram and its pieces. -/
def seamTransfer :
    SubstEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0
        (fun i => Fin (withActive L T i).numCrossings) (fun _ _ => 4) ≃
      SubstEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0
        (fun i => Fin (withActive L' T i).numCrossings) (fun _ _ => 4) :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sigmaCongrRight fun i => Equiv.sumCongr (Equiv.refl _) (pieceTransfer φ T i))

theorem pair_pieceTransfer (i : Fin (d + 1))
    (x : ArcEnd (Fin (withActive L T i).numCrossings) (fun _ => 4)
      (withActiveString s₀ ss i).length) :
    (withActive L' T i).arcs.pair (Sum.map id (pieceTransfer φ T i) x) =
      Sum.map id (pieceTransfer φ T i) ((withActive L T i).arcs.pair x) := by
  refine Fin.cases (fun x => ?_) (fun j x => ?_) i x
  · exact φ.pair_map x
  · exact (congrArg _ (congrFun Sum.map_id_id x)).trans (congrFun Sum.map_id_id _).symm

theorem seamTransfer_substArc
    (z : SubstEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0
      (fun i => Fin (withActive L T i).numCrossings) (fun _ _ => 4)) :
    seamTransfer φ T (substArc D.toPlanarArcCode.toArcDiagram
        (fun i => (withActive L T i).arcs) z) =
      substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive L' T i).arcs)
        (seamTransfer φ T z) := by
  rcases z with x | ⟨i, x⟩
  · rfl
  · exact congrArg (fun y => (Sum.inr ⟨i, y⟩ : SubstEnd (Fin (d + 1))
      (fun i => (withActiveString s₀ ss i).length) 0
      (fun i => Fin (withActive L' T i).numCrossings) (fun _ _ => 4)))
      (pair_pieceTransfer φ T i x).symm

theorem seamTransfer_substSeam
    (z : SubstEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0
      (fun i => Fin (withActive L T i).numCrossings) (fun _ _ => 4)) :
    seamTransfer φ T (substSeam z) = substSeam (seamTransfer φ T z) := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩ <;> rfl

section Composite

variable {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}

/-- The arc of a composite at a dart of a piece, followed from seam to seam. -/
theorem exists_composite_pair_eq (x : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4) :
    ∃ y, (D.composite (withActive L T) J ν hJ).arcs.pair (compositeDart _ x) = compositeDart _ y ∧
      through (substArc D.toPlanarArcCode.toArcDiagram fun i => (withActive L T i).arcs) substSeam
          (Sum.inr ⟨x.1, Sum.inr x.2⟩) = Sum.inr ⟨y.1, Sum.inr y.2⟩ := by
  obtain ⟨i, c, p⟩ := x
  have h : reindexEndSymm (ι := Σ i, Fin (withActive L T i).numCrossings) (ks := fun _ => 4)
      (k := 0) finSigmaFinEquiv
      (compositeDart (k := 0) (withActive L T) ⟨i, c, p⟩) = Sum.inr ⟨⟨i, c⟩, p⟩ :=
    congrArg Sum.inr (Sigma.ext (finSigmaFinEquiv.symm_apply_apply _) HEq.rfl)
  have hs : (D.composite (withActive L T) J ν hJ).arcs.pair (compositeDart _ ⟨i, c, p⟩) =
      reindexEnd finSigmaFinEquiv ((D.toPlanarArcCode.toArcDiagram.subst
        fun i => (withActive L T i).arcs).pair (Sum.inr ⟨⟨i, c⟩, p⟩)) := by
    exact congrArg (fun w => reindexEnd finSigmaFinEquiv
      ((D.toPlanarArcCode.toArcDiagram.subst fun i => (withActive L T i).arcs).pair w)) h
  have ht := substIncl_subst_pair D.toPlanarArcCode.toArcDiagram
    (fun i => (withActive L T i).arcs) (Sum.inr ⟨⟨i, c⟩, p⟩)
  rcases hy : (D.toPlanarArcCode.toArcDiagram.subst fun i => (withActive L T i).arcs).pair
      (Sum.inr ⟨⟨i, c⟩, p⟩) with q | ⟨⟨j, e⟩, r⟩
  · exact q.elim0
  · rw [hy] at hs ht
    exact ⟨⟨j, e, r⟩, hs, ht.symm⟩

/-- The arcs of two composites correspond under the renaming of the darts. -/
theorem composite_pair_transfer {x y : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4}
    (h : (D.composite (withActive L T) J ν hJ).arcs.pair (compositeDart _ x) =
      compositeDart _ y) :
    (D.composite (withActive L' T) J' ν' hJ').arcs.pair
        (compositeDart _ ⟨x.1, pieceTransfer φ T x.1 x.2⟩) =
      compositeDart _ ⟨y.1, pieceTransfer φ T y.1 y.2⟩ := by
  obtain ⟨y₀, hy, ht⟩ := exists_composite_pair_eq (D := D) (J := J) (ν := ν) (hJ := hJ) T x
  obtain ⟨z, hz, ht'⟩ := exists_composite_pair_eq (D := D) (J := J') (ν := ν') (hJ := hJ') T
    ⟨x.1, pieceTransfer φ T x.1 x.2⟩
  have e : y₀ = y := compositeDart_injective _ (hy.symm.trans h)
  subst e
  have := congrArg (seamTransfer φ T) ht
  rw [apply_through (seamTransfer φ T) (seamTransfer_substArc D φ T)
    (seamTransfer_substSeam φ T)] at this
  obtain ⟨i, w⟩ := z
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj (Sum.inr_injective (ht'.symm.trans this))
  obtain rfl := h₁
  obtain rfl := Sum.inr_injective (eq_of_heq h₂)
  exact hz

/-- An arc inside the diagram of the hole is an arc of the composite. -/
theorem composite_pair_active {x y : Σ _ : Fin L.numCrossings, Fin 4}
    (h : L.arcs.pair (Sum.inr x) = Sum.inr y) :
    (D.composite (withActive L T) J ν hJ).arcs.pair (compositeDart _ ⟨0, x⟩) =
      compositeDart _ ⟨0, y⟩ := by
  obtain ⟨z, hz, ht⟩ := exists_composite_pair_eq (D := D) (J := J) (ν := ν) (hJ := hJ) T ⟨0, x⟩
  have ha : substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive L T i).arcs)
      (Sum.inr ⟨0, Sum.inr x⟩) = Sum.inr ⟨0, Sum.inr y⟩ :=
    congrArg (fun w => (Sum.inr ⟨0, w⟩ : SubstEnd (Fin (d + 1))
      (fun i => (withActiveString s₀ ss i).length) 0
      (fun i => Fin (withActive L T i).numCrossings) (fun _ _ => 4))) h
  have e := through_eq_of_iterate (substArc_involutive D.toPlanarArcCode.toArcDiagram
    fun i => (withActive L T i).arcs) substSeam_involutive
    (z := Sum.inr ⟨0, Sum.inr x⟩) (y := Sum.inr ⟨0, Sum.inr y⟩) rfl 0 ha rfl
  rw [e] at ht
  obtain ⟨i, w⟩ := z
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj (Sum.inr_injective ht)
  obtain rfl := h₁
  obtain rfl := Sum.inr_injective (eq_of_heq h₂)
  exact hz

/-! ### Closed curves without crossings -/

/-- The closed curves through the seams of the two composites. -/
def seamLoopTransfer : D.SeamLoop (withActive L T) ≃ D.SeamLoop (withActive L' T) :=
  closedCurveEquiv _ _ _ _ (seamTransfer φ T) (seamTransfer_substArc D φ T)
    (seamTransfer_substSeam φ T)

theorem mk_eq_seamLoopTransfer_iff (γ : D.SeamLoop (withActive L T))
    (z : ArcEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0) :
    Quotient.mk _ (Sum.inl z) = (seamLoopTransfer D φ T γ).1 ↔
      Quotient.mk _ (Sum.inl z) = γ.1 :=
  mk_eq_closedCurveEquiv_iff _ _ _ _ (seamTransfer φ T) (seamTransfer_substArc D φ T)
    (seamTransfer_substSeam φ T) (Sum.inl z) γ

/-- The closed curves without crossings of the pieces. -/
def pieceLoopTransfer : ∀ i, Fin (withActive L T i).arcs.loops ≃
    Fin (withActive L' T i).arcs.loops :=
  Fin.cases (finCongr φ.loops_eq) fun _ => Equiv.refl _

/-- The closed curves without crossings of two composites that correspond under the renaming. -/
def loopTransfer : Fin (D.composite (withActive L T) J ν hJ).arcs.loops ≃
    Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops :=
  (D.loopKind _ ν).trans ((Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sigmaCongrRight (pieceLoopTransfer φ T))) (seamLoopTransfer D φ T)).trans
      (D.loopKind _ ν').symm)

end Composite

/-- The closed curves through the seams do not meet a hole whose diagram joins every end of its
disk to a dart. -/
theorem seamLoop_ne_active (hL : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
    (γ : D.SeamLoop (withActive L T)) (p : Fin s₀.length) :
    Quotient.mk _ (Sum.inl (Sum.inr ⟨0, p⟩)) ≠ γ.1 := by
  intro h
  obtain ⟨x, hx⟩ := hL p
  refine γ.2 (Sum.inr ⟨0, Sum.inr x⟩) ?_ rfl
  rw [← h]
  refine Quotient.sound (Setoid.symm' _ (Setoid.trans' _ (curveSetoid_apply_b _ _ _) ?_))
  have e : substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive L T i).arcs)
      (Sum.inr ⟨0, Sum.inl p⟩) = Sum.inr ⟨0, Sum.inr x⟩ :=
    congrArg (fun w => (Sum.inr ⟨0, w⟩ : SubstEnd (Fin (d + 1))
      (fun i => (withActiveString s₀ ss i).length) 0
      (fun i => Fin (withActive L T i).numCrossings) (fun _ _ => 4))) hx
  exact e ▸ curveSetoid_apply_a (substArc_involutive _ _) substSeam_involutive _

variable (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}

/-- The closed curve number of a kind. -/
theorem val_loopKind_symm
    (k : (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕
      (Σ i, Fin (withActive L T i).arcs.loops)) ⊕ D.SeamLoop (withActive L T)) :
    ((D.loopKind _ ν).symm k : ℕ) = Sum.elim (Sum.elim
      (fun a : Fin D.toPlanarArcCode.toArcDiagram.loops => (a : ℕ))
      (fun y : Σ i, Fin (withActive L T i).arcs.loops =>
        D.toPlanarArcCode.toArcDiagram.loops + (finSigmaFinEquiv y : ℕ)))
      (fun γ => D.toPlanarArcCode.toArcDiagram.loops + ∑ i, (withActive L T i).arcs.loops +
        (ν.symm γ : ℕ)) k := by
  rcases k with (a | y) | γ <;> rfl

variable (hJ hJ') in
/-- Without loops in the changed hole, the closed curves of the step that persist are the ones
that correspond under the renaming. -/
theorem actLoop_iff (h0 : L.arcs.loops = 0) (hL : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
    (n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops)
    (n' : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops) :
    actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν' n n' ↔
      loopTransfer D φ T (J := J) (hJ := hJ) (J' := J') (hJ' := hJ') (ν := ν) (ν' := ν') n
        = n' := by
  obtain ⟨k, rfl⟩ := (D.loopKind _ ν).symm.surjective n
  obtain ⟨k', rfl⟩ := (D.loopKind _ ν').symm.surjective n'
  have hv := val_loopKind_symm D T ν k
  have hv' := val_loopKind_symm D T ν' k'
  have ha : ∀ a : Fin D.toPlanarArcCode.toArcDiagram.loops,
      (a : ℕ) < D.toPlanarArcCode.toArcDiagram.loops := fun a => a.2
  have hb : ∀ {K : OrientedTangleDiagram s₀}
      (y : Σ i, Fin (withActive K T i).arcs.loops),
      (finSigmaFinEquiv y : ℕ) < ∑ i, (withActive K T i).arcs.loops := fun y => Fin.is_lt _
  rw [show loopTransfer D φ T ((D.loopKind _ ν).symm k) = (D.loopKind _ ν').symm k' ↔ _ from
    (Equiv.symm_apply_eq _).trans (Iff.of_eq (congrArg₂ _ rfl
      (Equiv.apply_symm_apply (D.loopKind _ ν') k')))]
  simp only [Equiv.apply_symm_apply]
  constructor
  · rintro (⟨h, e⟩ | ⟨j, l, h, e⟩ | ⟨q, q', z, h, e, hz, hz', -⟩)
    · rw [hv] at h e
      rw [hv'] at e
      rcases k with (a | y) | γ <;> rcases k' with (a' | y') | γ' <;> simp only [Sum.elim_inl,
        Sum.elim_inr] at h e <;> try (first
        | (have := hb y; omega) | (have := hb y'; omega) | omega)
      exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext e.symm)
    · rw [hv] at h
      rw [hv'] at e
      have h₁ := hb (K := L) ⟨j.succ, l⟩
      have h₂ := hb (K := L') ⟨j.succ, l⟩
      rcases k with (a | y) | γ <;> rcases k' with (a' | y') | γ' <;> simp only [Sum.elim_inl,
        Sum.elim_inr] at h e <;> try (first
        | (have := ha a; omega) | (have := ha a'; omega) | omega)
      obtain rfl : y = ⟨j.succ, l⟩ :=
        finSigmaFinEquiv.injective (Fin.ext (Nat.add_left_cancel h))
      obtain rfl : y' = ⟨j.succ, l⟩ :=
        finSigmaFinEquiv.injective (Fin.ext (Nat.add_left_cancel e))
      rfl
    · replace h : ((D.loopKind _ ν).symm k : ℕ) = D.toPlanarArcCode.toArcDiagram.loops +
          ∑ i, (withActive L T i).arcs.loops + q := h
      replace e : ((D.loopKind _ ν').symm k' : ℕ) = D.toPlanarArcCode.toArcDiagram.loops +
          ∑ i, (withActive L' T i).arcs.loops + q' := e
      rw [hv] at h
      rw [hv'] at e
      rcases k with (a | y) | γ <;> rcases k' with (a' | y') | γ' <;> simp only [Sum.elim_inl,
        Sum.elim_inr] at h e <;> try (first
        | (have := ha a; omega) | (have := hb y; omega) | (have := ha a'; omega)
        | (have := hb y'; omega) | omega)
      obtain rfl : ν.symm γ = q := Fin.ext (Nat.add_left_cancel h)
      obtain rfl : ν'.symm γ' = q' := Fin.ext (Nat.add_left_cancel e)
      rw [Equiv.apply_symm_apply] at hz hz'
      exact congrArg Sum.inr (Subtype.ext
        (((mk_eq_seamLoopTransfer_iff D φ T γ z).2 hz).symm.trans hz'))
  · intro e
    rcases k with (a | ⟨i, l⟩) | γ <;> subst e
    · exact .inl ⟨hv ▸ a.2, hv'.trans hv.symm⟩
    · revert l hv hv'
      refine Fin.cases (fun l => absurd l.2 ?_) (fun j l hv hv' => .inr (.inl ⟨j, l, hv, hv'⟩)) i
      show ¬(l : ℕ) < L.arcs.loops
      omega
    · obtain ⟨z, hz⟩ := ArcDiagram.exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram
        (fun i => (withActive L T i).arcs) γ
      refine .inr (.inr ⟨ν.symm γ, ν'.symm (seamLoopTransfer D φ T γ), z, hv, hv', ?_, ?_, ?_⟩)
      · exact hz.trans (congrArg Subtype.val (ν.apply_symm_apply γ)).symm
      · exact ((mk_eq_seamLoopTransfer_iff D φ T γ z).2 hz).trans
          (congrArg Subtype.val (ν'.apply_symm_apply _)).symm
      · intro p h
        rw [Equiv.apply_symm_apply] at h
        exact seamLoop_ne_active D T hL γ p h

include φ in
/-- No closed curve without crossings of one composite lies on a strand of the other. -/
theorem not_loopOnStrand (through : Bool)
    (n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops)
    (y : Fin (∑ i, (pieces L' T i).numCrossings) × ZMod 4) :
    ¬D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces L T) (pieces L' T) ν through n y := by
  rintro ⟨q, z, -, hz, hs⟩
  let P : SubstEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0
      (fun i => Fin (withActive L' T i).numCrossings) (fun _ _ => 4) → Prop :=
    fun w => Quotient.mk _ w = (seamLoopTransfer D φ T (ν q)).1
  have h : ∀ a b, ArcDiagram.OnStrand D.toPlanarArcCode.toArcDiagram (pieces L' T) through a b →
      (P a ↔ P b) := by
    intro a b hab
    rw [OnStrand, curveSetoid_iff_eqvGen] at hab
    induction hab with
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact Eq.congr_left (Quotient.sound (curveSetoid_apply_a _ _ u))
      · rcases u with x | ⟨i, (p | ⟨c, p⟩)⟩
        · exact Eq.congr_left (Quotient.sound (curveSetoid_apply_b _ _ _))
        · exact Eq.congr_left (Quotient.sound (curveSetoid_apply_b _ _ _))
        · exact iff_of_false (fun h => (seamLoopTransfer D φ T (ν q)).2 _ h rfl)
            fun h => (seamLoopTransfer D φ T (ν q)).2 _ h rfl
  exact (seamLoopTransfer D φ T (ν q)).2 _
    ((h _ _ hs).1 ((mk_eq_seamLoopTransfer_iff D φ T (ν q) z).2 hz)) rfl

end OrientedPlanarArcCode

end BarNatan
