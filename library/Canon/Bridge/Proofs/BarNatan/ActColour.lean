/-
The colours of composites whose diagrams in one hole differ by a renaming of darts.
-/
import Canon.Bridge.Proofs.BarNatan.ActTransfer
import Canon.Bridge.Proofs.BarNatan.RecordColour
import Canon.Lemmas.BarNatan.TangleComposite

/-!
# Colours of composites with transferred darts

When the colourings of the regions of a disk go along with a renaming of its darts, the
checkerboard colourings of two composites agree at the darts outside the changed hole, at its
darts on the arcs to the ends of the disk and at the closed curves without crossings.

## Main results

* `BarNatan.OrientedTangleDiagram.DartTransfer.KeepsColours`;
* `BarNatan.OrientedPlanarArcCode.pointLeftColour_transfer`;
* `BarNatan.OrientedPlanarArcCode.leftRegion_transfer`.
-/

namespace BarNatan

open ArcDiagram

/-- Every colouring of the regions that alternates round the crossings gives one after the
renaming with the same colours at the ends, at the base point and at the darts on the arcs to the
ends, which alternates along the arcs inside the disk. -/
def OrientedTangleDiagram.DartTransfer.KeepsColours {s : List Bool}
    {L L' : OrientedTangleDiagram s} (φ : L.DartTransfer L') : Prop :=
  ∀ f : Fin L.regions → Bool,
    (∀ c (p : Fin 4), f (L.region (Sum.inr ⟨c, p + 1⟩)) = !f (L.region (Sum.inr ⟨c, p⟩))) →
    ∃ g : Fin L'.regions → Bool,
      (∀ q, g (L'.region (Sum.inl q)) = f (L.region (Sum.inl q))) ∧
      g (L'.base none) = f (L.base none) ∧
      (∀ x y, L.arcs.pair (Sum.inr x) = Sum.inr y →
        g (L'.region (Sum.inr (φ.dart y))) = !g (L'.region (Sum.inr (φ.dart x)))) ∧
      ∀ x q, L.arcs.pair (Sum.inr x) = Sum.inl q →
        g (L'.region (Sum.inr (φ.dart x))) = f (L.region (Sum.inr x))

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (φ : L.DartTransfer L')
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}

/-- The region of a composite at a dart of a piece. -/
theorem region_compositeDart (x : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4) :
    (D.composite (withActive L T) J ν hJ).region (compositeDart _ x) =
      J (Sum.inr ⟨x.1, (withActive L T x.1).region (Sum.inr x.2)⟩) := by
  have h : ∀ s : Σ i, Fin (withActive L T i).numCrossings, s = ⟨x.1, x.2.1⟩ →
      J (Sum.inr ⟨s.1, (withActive L T s.1).region (Sum.inr ⟨s.2, x.2.2⟩)⟩) =
        J (Sum.inr ⟨x.1, (withActive L T x.1).region (Sum.inr x.2)⟩) := by
    rintro _ rfl
    rfl
  exact h _ (finSigmaFinEquiv.symm_apply_apply _)

/-- The direction of a composite at a dart of a piece. -/
theorem start_compositeDart (x : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4) :
    (D.composite (withActive L T) J ν hJ).start (compositeDart _ x) =
      (withActive L T x.1).start (Sum.inr x.2) := by
  have h : ∀ s : Σ i, Fin (withActive L T i).numCrossings, s = ⟨x.1, x.2.1⟩ →
      (withActive L T s.1).start (Sum.inr ⟨s.2, x.2.2⟩) =
        (withActive L T x.1).start (Sum.inr x.2) := by
    rintro _ rfl
    rfl
  exact h _ (finSigmaFinEquiv.symm_apply_apply _)

/-- The dart of a piece is not joined to another dart of the changed hole inside that hole. -/
def IsOuterDart (x : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4) : Prop :=
  ∀ w y, x = ⟨0, w⟩ → L.arcs.pair (Sum.inr w) ≠ Sum.inr y

/-- The regions on the two sides of a curve through the seams, at a marked point of the arc
diagram. -/
theorem seamCrossing_eq {z : ArcEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0}
    {γ : D.SeamLoop (withActive L T)} (h : Quotient.mk _ (Sum.inl z) = γ.1) :
    seamCrossing hJ γ = D.arcSides (withActive L T) J (Sum.inl z) := by
  show Quotient.lift _ _ γ.1 = _
  rw [← h]
  rfl

/-- The two sides of a closed curve through the seams, at a marked point of the arc diagram. -/
theorem seamSides_eq {z : ArcEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0}
    {γ : D.SeamLoop (withActive L T)} (h : Quotient.mk _ (Sum.inl z) = γ.1) :
    s((seamCrossing hJ γ).1, (seamCrossing hJ γ).2) =
      s(J (Sum.inl (D.toPlanarArcCode.region z)),
        J (Sum.inl (D.toPlanarArcCode.region (D.toPlanarArcCode.toArcDiagram.pair z)))) := by
  have key : ∀ (b : Bool) (u v : Fin m), s((if b = true then (u, v) else (v, u)).1,
      (if b = true then (u, v) else (v, u)).2) = s(u, v) := by
    rintro (_ | _) u v
    exacts [Sym2.eq_swap, rfl]
  rw [D.seamCrossing_eq T h]
  exact key _ _ _

section

variable (g : Fin L'.regions → Bool)

/-- The colours of the regions of the arc diagram and the pieces after the renaming. -/
noncomputable def transferredColour : D.PieceRegion (withActive L' T) → Bool :=
  Sum.elim (fun a => (D.composite (withActive L T) J ν hJ).regionColour (J (Sum.inl a)))
    fun y => Fin.cases (motive := fun i => Fin (withActive L' T i).regions → Bool) g
      (fun j b => (D.composite (withActive L T) J ν hJ).regionColour (J (Sum.inr ⟨j.succ, b⟩)))
      y.1 y.2

end

/-- **The checkerboard colourings of the two composites correspond.** -/
theorem exists_transferred_regionColour (hφ : φ.KeepsColours) (h0 : L.arcs.loops = 0) :
    (∀ a, (D.composite (withActive L' T) J' ν' hJ').regionColour (J' (Sum.inl a)) =
        (D.composite (withActive L T) J ν hJ).regionColour (J (Sum.inl a))) ∧
      (∀ j b, (D.composite (withActive L' T) J' ν' hJ').regionColour (J' (Sum.inr ⟨Fin.succ j, b⟩))
        = (D.composite (withActive L T) J ν hJ).regionColour (J (Sum.inr ⟨Fin.succ j, b⟩))) ∧
      ∀ x, IsOuterDart T x →
        (D.composite (withActive L' T) J' ν' hJ').regionColour
            ((D.composite (withActive L' T) J' ν' hJ').region
              (compositeDart _ ⟨x.1, pieceTransfer φ T x.1 x.2⟩)) =
          (D.composite (withActive L T) J ν hJ).regionColour
            ((D.composite (withActive L T) J ν hJ).region (compositeDart _ x)) := by
  classical
  let f : D.PieceRegion (withActive L T) → Bool := fun a =>
      (D.composite (withActive L T) J ν hJ).regionColour (J a)
  obtain ⟨g, g_end, g_base, g_in, g_out⟩ := hφ (fun r => f (Sum.inr ⟨0, r⟩)) fun c p => by
    have h := (D.composite (withActive L T) J ν hJ).regionColour_succ (finSigmaFinEquiv ⟨0, c⟩) p
    rwa [show (Sum.inr ⟨finSigmaFinEquiv ⟨0, c⟩, p + 1⟩ : ArcEnd
        (Fin (D.composite (withActive L T) J ν hJ).numCrossings)
        (fun _ => 4) 0) = compositeDart (withActive L T) ⟨0, c, p + 1⟩ from rfl,
      show (Sum.inr ⟨finSigmaFinEquiv ⟨0, c⟩, p⟩ : ArcEnd
          (Fin (D.composite (withActive L T) J ν hJ).numCrossings) (fun _ => 4) 0) =
        compositeDart (withActive L T) ⟨0, c, p⟩ from rfl,
      D.region_compositeDart T, D.region_compositeDart T] at h
  let f' := transferredColour D T (J := J) (ν := ν) (hJ := hJ) g
  have outer : ∀ x, IsOuterDart T x →
      f' (Sum.inr ⟨x.1, (withActive L' T x.1).region (Sum.inr (pieceTransfer φ T x.1 x.2))⟩) =
        f (Sum.inr ⟨x.1, (withActive L T x.1).region (Sum.inr x.2)⟩) := by
    rintro ⟨i, w⟩ hw
    revert w hw
    refine Fin.cases (fun w hw => ?_) (fun j w _ => rfl) i
    rcases hq : L.arcs.pair (Sum.inr w) with q | y
    · exact g_out w q hq
    · exact absurd hq (hw w y rfl)
  have seam : ∀ i p, f' (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))) =
      f' (Sum.inr ⟨i, (withActive L' T i).region
        (rotPerm (Fin (withActive L' T i).numCrossings) _ _ (Sum.inl p))⟩) := by
    intro i p
    have h : f (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))) = f (Sum.inr ⟨i,
        (withActive L T i).region (rotPerm (Fin (withActive L T i).numCrossings) _ _
            (Sum.inl p))⟩) :=
      congrArg (D.composite (withActive L T) J ν hJ).regionColour (hJ.2.1 i p)
    revert p h
    exact Fin.cases (fun p h => h.trans (g_end _).symm) (fun j p h => h) i
  have base : ∀ i, f' (Sum.inl (D.toPlanarArcCode.base (some i))) =
      f' (Sum.inr ⟨i, (withActive L' T i).base none⟩) := by
    intro i
    have h : f (Sum.inl (D.toPlanarArcCode.base (some i))) =
        f (Sum.inr ⟨i, (withActive L T i).base none⟩) := congrArg (D.composite (withActive L T) J ν
            hJ).regionColour (hJ.2.2.1 i)
    revert h
    exact Fin.cases (fun h => h.trans g_base.symm) (fun j h => h) i
  let u : Fin m' → Bool := fun r => f' (Function.surjInv hJ'.1 r)
  have hu : ∀ a, u (J' a) = f' a := fun a =>
    hJ'.2.2.2 f' seam base _ _ (Function.surjInv_eq hJ'.1 _)
  let fm : Fin m → Bool := fun a => (D.composite (withActive L T) J ν hJ).regionColour a
  have hsides : ∀ l, ¬((compositeSides hJ ν l).map fm).IsDiag :=
    (D.composite (withActive L T) J ν hJ).not_isDiag_regionColour_sides
  have back : ∀ {x y},
      (D.composite (withActive L T) J ν hJ).arcs.pair (compositeDart _ x) = compositeDart _ y →
      (D.composite (withActive L T) J ν hJ).arcs.pair (compositeDart _ y) = compositeDart _ x :=
    fun h => (congrArg _ h).symm.trans ((D.composite (withActive L T) J ν hJ).arcs.pair_pair _)
  have hu' : u = (D.composite (withActive L' T) J' ν' hJ').regionColour := by
    refine (D.composite (withActive L' T) J' ν' hJ').eq_regionColour ?_ (fun z => ?_) fun l => ?_
    · exact (hu (Sum.inl (D.toPlanarArcCode.base none))).trans (D.composite (withActive L T) J ν
        hJ).regionColour_base
    · obtain ⟨⟨i, w⟩, rfl⟩ : ∃ x, compositeDart (withActive L' T) x = z := by
        rcases z with q | ⟨c, p⟩
        · exact q.elim0
        · exact ⟨⟨(finSigmaFinEquiv.symm c).1, (finSigmaFinEquiv.symm c).2, p⟩,
            congrArg Sum.inr (Sigma.ext (finSigmaFinEquiv.apply_symm_apply c) HEq.rfl)⟩
      obtain ⟨w, rfl⟩ := (pieceTransfer φ T i).surjective w
      obtain ⟨⟨j, v⟩, hv, -⟩ := exists_composite_pair_eq (D := D) (J := J) (ν := ν) (hJ := hJ) T
        ⟨i, w⟩
      have hY' := composite_pair_transfer D φ T (J' := J') (ν' := ν') (hJ' := hJ') hv
      show u ((D.composite (withActive L' T) J' ν' hJ').region
          ((D.composite (withActive L' T) J' ν' hJ').arcs.pair _)) =
          !u ((D.composite (withActive L' T) J' ν' hJ').region _)
      rw [hY', D.region_compositeDart T, D.region_compositeDart T, hu, hu]
      by_cases hin : IsOuterDart T (L := L) ⟨i, w⟩
      · have hout : IsOuterDart T (L := L) ⟨j, v⟩ := by
          intro a b e hab
          rw [e] at hv
          obtain ⟨rfl, hw⟩ := Sigma.mk.inj (compositeDart_injective _
            ((back hv).symm.trans (composite_pair_active D T (J := J) (ν := ν) (hJ := hJ) hab)))
          obtain rfl := eq_of_heq hw
          refine hin w a rfl ?_
          rw [← hab, L.arcs.pair_pair]
        rw [outer _ hout, outer _ hin]
        have h := (D.composite (withActive L T) J ν hJ).regionColour_pair (compositeDart _ ⟨i, w⟩)
        rwa [hv, D.region_compositeDart T, D.region_compositeDart T] at h
      · simp only [IsOuterDart, not_forall, not_not] at hin
        obtain ⟨a, b, e, hab⟩ := hin
        obtain ⟨rfl, he⟩ := Sigma.mk.inj e
        obtain rfl := eq_of_heq he
        obtain ⟨rfl, hw⟩ := Sigma.mk.inj (compositeDart_injective _
          (hv.symm.trans (composite_pair_active D T (J := J) (ν := ν) (hJ := hJ) hab)))
        obtain rfl := eq_of_heq hw
        exact g_in _ _ hab
    · obtain ⟨k, rfl⟩ := (D.loopKind _ ν').symm.surjective l
      show ¬((compositeSides hJ' ν' _).map u).IsDiag
      rw [D.compositeSides_symm]
      rcases k with (a | ⟨i, a⟩) | γ'
      · have h := hsides ((D.loopKind _ ν).symm (.inl (.inl a)))
        rw [D.compositeSides_symm] at h
        simp only [Sum.elim_inl, Sym2.map_map, Function.comp_def, hu] at h ⊢
        exact h
      · revert a
        refine Fin.cases (fun a => absurd a.2 ?_) (fun j a => ?_) i
        · show ¬(a : ℕ) < L'.arcs.loops
          have := φ.loops_eq
          omega
        · have h := hsides ((D.loopKind _ ν).symm (.inl (.inr ⟨j.succ, a⟩)))
          rw [D.compositeSides_symm] at h
          simp only [Sum.elim_inl, Sum.elim_inr, Sym2.map_map, Function.comp_def, hu] at h ⊢
          exact h
      · obtain ⟨γ, rfl⟩ := (seamLoopTransfer D φ T).surjective γ'
        obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram
          (fun i => (withActive L T i).arcs) γ
        have h := hsides ((D.loopKind _ ν).symm (.inr γ))
        rw [D.compositeSides_symm] at h
        simp only [Sum.elim_inr, D.seamSides_eq T hz,
          D.seamSides_eq T ((mk_eq_seamLoopTransfer_iff D φ T γ z).2 hz), Sym2.map_mk, hu] at h ⊢
        exact h
  refine ⟨fun a => ?_, fun j b => ?_, fun x hx => ?_⟩ <;> rw [← hu']
  · exact hu _
  · exact hu _
  · rw [D.region_compositeDart T, D.region_compositeDart T, hu]
    exact outer x hx

/-- The colours on the left at the outer darts of the two composites agree. -/
theorem pointLeftColour_transfer (hφ : φ.KeepsColours) (h0 : L.arcs.loops = 0)
    {x : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4} (hx : IsOuterDart T x) :
    (D.composite (withActive L' T) J' ν' hJ').pointLeftColour
        (compositeDart _ ⟨x.1, pieceTransfer φ T x.1 x.2⟩) =
      (D.composite (withActive L T) J ν hJ).pointLeftColour (compositeDart _ x) := by
  unfold OrientedTangleDiagram.pointLeftColour
  rw [(exists_transferred_regionColour D φ T (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
    (hJ' := hJ') hφ h0).2.2 x hx, D.start_compositeDart T,
    D.start_compositeDart T]
  congr 1
  obtain ⟨i, w⟩ := x
  revert w hx
  refine Fin.cases (fun w hw => ?_) (fun j w _ => rfl) i
  rcases hq : L.arcs.pair (Sum.inr w) with q | y
  · have h := φ.pair_map (Sum.inr w)
    rw [hq] at h
    have e' := L'.start_pair (Sum.inr (φ.dart w))
    have e := L.start_pair (Sum.inr w)
    rw [show L'.arcs.pair (Sum.inr (φ.dart w)) = Sum.inl q from h, L'.start_outer] at e'
    rw [hq, L.start_outer] at e
    exact Bool.not_inj (e'.symm.trans e)
  · exact absurd hq (hw w y rfl)

/-- The regions on the left of the closed curves without crossings of the two composites have
one colour. -/
theorem leftRegion_transfer (hφ : φ.KeepsColours) (h0 : L.arcs.loops = 0)
    (n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops) :
    (D.composite (withActive L' T) J' ν' hJ').regionColour
        ((D.composite (withActive L' T) J' ν' hJ').left
          (loopTransfer D φ T (J' := J') (ν' := ν') (hJ' := hJ') n)) =
      (D.composite (withActive L T) J ν hJ).regionColour
        ((D.composite (withActive L T) J ν hJ).left n) := by
  obtain ⟨hD, hT, -⟩ := exists_transferred_regionColour D φ T (J := J) (ν := ν) (hJ := hJ)
    (J' := J') (ν' := ν') (hJ' := hJ') hφ h0
  obtain ⟨k, rfl⟩ := (D.loopKind _ ν).symm.surjective n
  have hn : loopTransfer D φ T (J' := J') (ν' := ν') (hJ' := hJ') (J := J) (hJ := hJ) (ν := ν)
      ((D.loopKind _ ν).symm k) = (D.loopKind _ ν').symm (Sum.map (Sum.map id
        (Sigma.map id fun i => pieceLoopTransfer φ T i)) (seamLoopTransfer D φ T) k) := by
    refine congrArg (D.loopKind _ ν').symm ?_
    rw [Equiv.apply_symm_apply]
    rcases k with (a | y) | γ <;> rfl
  rw [hn]
  show (D.composite _ J' ν' hJ').regionColour (compositeLeft hJ' ν' _) =
    (D.composite _ J ν hJ).regionColour (compositeLeft hJ ν _)
  erw [compositeLeft_symm hJ' ν', compositeLeft_symm hJ ν]
  clear hn
  rcases k with (a | ⟨i, a⟩) | γ
  · exact hD _
  · revert a
    refine Fin.cases (fun a => absurd a.2 ?_) (fun j a => hT j _) i
    show ¬(a : ℕ) < L.arcs.loops
    omega
  · obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram
      (fun i => (withActive L T i).arcs) γ
    simp only [Sum.elim_inr, Sum.map_inr, D.seamCrossing_eq T hz,
      D.seamCrossing_eq T ((mk_eq_seamLoopTransfer_iff D φ T γ z).2 hz)]
    have key : ∀ (c : Bool) (u v : Fin m) (u' v' : Fin m'),
        (D.composite (withActive L' T) J' ν' hJ').regionColour u' =
          (D.composite (withActive L T) J ν hJ).regionColour u →
        (D.composite (withActive L' T) J' ν' hJ').regionColour v' =
          (D.composite (withActive L T) J ν hJ).regionColour v →
        (D.composite (withActive L' T) J' ν' hJ').regionColour
            (if c = true then (u', v') else (v', u')).2 =
          (D.composite (withActive L T) J ν hJ).regionColour
            (if c = true then (u, v) else (v, u)).2 := by
      rintro (_ | _) u v u' v' h h'
      exacts [h, h']
    exact key _ _ _ _ _ (hD _) (hD _)

end OrientedPlanarArcCode

end BarNatan
