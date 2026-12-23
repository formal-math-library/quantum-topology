import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PartialIntegral
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SeriesTranslation
import Canon.Lemmas.FiniteTypeFoundations.Join.KernelGluing
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GlueJoin
import Canon.Lemmas.Jacobi.Forest.FuseForest

/-!
# The lift of a series with some strands turned

Turning strands of a chord diagram upside down, with the sign of their end points, is turning the
intervals of its Jacobi diagram. The symmetrisation commutes with the turning, and on open
diagrams turning only changes the sign of each colour of a turned strand.

## Main definitions and results

* `FiniteTypeFoundations.turnTangle r κ`: turning the sites with `r`.
* `FiniteTypeFoundations.chordsToJacobi_turn`: on chord diagrams it is turning the strands.
* `FiniteTypeFoundations.intervalEquiv_turnTangle`: it commutes with the symmetrisation.
* `FiniteTypeFoundations.turnColours r`: the change of colours `x ↦ ± x`.
* `FiniteTypeFoundations.ofOpenSeries_canonicalLift_turn`: **the lift of a turned series**.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord StrandChord.Diagram

variable {X : Type} (r : X → Bool)

/-- The sign of a diagram under turning the sites with `r`: one factor for each leg. -/
def turnWeight (D : TangleDiagram X) : ℚ :=
  ∏ l : D.L, if r (D.site l) then -1 else 1

/-- A list read backwards if the flag is set. -/
def turnList {α : Type*} (b : Bool) (l : List α) : List α :=
  if b then l.reverse else l

theorem mem_turnList {α : Type*} {b : Bool} {l : List α} {a : α} : a ∈ turnList b l ↔ a ∈ l := by
  cases b <;> simp [turnList]

theorem map_turnList {α β : Type*} (f : α → β) (b : Bool) (l : List α) :
    (turnList b l).map f = turnList b (l.map f) := by
  cases b <;> simp [turnList]

theorem length_turnList {α : Type*} (b : Bool) (l : List α) :
    (turnList b l).length = l.length := by
  cases b <;> simp [turnList]

/-- Lists placed in the same way are, read backwards, placed in the same way. -/
theorem sameLegs_turnList {α : Type*} {κ : SiteKind} (b : Bool) {l l' : List α}
    (h : κ.SameLegs l l') : κ.SameLegs (turnList b l) (turnList b l') := by
  cases b
  · exact h
  · cases κ
    · exact congrArg List.reverse h
    · exact List.IsRotated.reverse h
    · exact (List.reverse_perm l).trans (h.trans (List.reverse_perm l').symm)
    · exact (List.reverse_perm l).trans (h.trans (List.reverse_perm l').symm)

/-- The diagram with the lists of the sites with `r` read backwards. -/
def turnDiagram (D : TangleDiagram X) : TangleDiagram X :=
  { D with
    legs := fun x => turnList (r x) (D.legs x)
    legs_nodup := fun x => by
      cases r x
      · exact D.legs_nodup x
      · exact List.nodup_reverse.mpr (D.legs_nodup x)
    legs_disjoint := fun x y hxy a ha hb =>
      D.legs_disjoint x y hxy (mem_turnList.mp ha) (mem_turnList.mp hb)
    legs_cover := fun l => (D.legs_cover l).imp fun _ h => mem_turnList.mpr h }

/-- Names kept on both sides commute with a map of the half-edges. -/
theorem refl_halfEdgeEquiv {V L : Type} (f : HalfEdge V L → HalfEdge V L) (x : HalfEdge V L) :
    f (TangleDiagram.halfEdgeEquiv (Equiv.refl V) (Equiv.refl L) x) =
      TangleDiagram.halfEdgeEquiv (Equiv.refl V) (Equiv.refl L) (f x) := by
  simp [TangleDiagram.halfEdgeEquiv_refl]

/-- Turning keeps the sites of the legs. -/
theorem site_turnDiagram (D : TangleDiagram X) (l : D.L) : (turnDiagram r D).site l = D.site l :=
  TangleDiagram.site_eq_of_mem _ (mem_turnList.mpr (D.mem_legs_site l))

/-- Turning respects the identifications, with the sign. -/
theorem turn_iso {κ : X → SiteKind} {D E : TangleDiagram X} (h : TangleDiagram.Iso κ D E) :
    turnWeight r E • TangleSpace.of ℚ κ (turnDiagram r E) =
      turnWeight r D • TangleSpace.of ℚ κ (turnDiagram r D) := by
  obtain ⟨f, g, hG, hl⟩ := h
  have hw : turnWeight r E = turnWeight r D := by
    refine (Fintype.prod_equiv g _ _ fun l => ?_).symm
    rw [TangleDiagram.site_of_iso g hl]
  rw [hw, TangleSpace.of_iso (D := turnDiagram r D) (E := turnDiagram r E)
    ⟨f, g, hG, fun x => ?_⟩]
  exact (map_turnList g (r x) (D.legs x)).symm ▸ sameLegs_turnList (r x) (hl x)

/-- A renaming of the legs passes turning. -/
theorem of_turnDiagram_permLegs {κ : X → SiteKind} (D : TangleDiagram X) (σ : Equiv.Perm D.L) :
    TangleSpace.of ℚ κ (turnDiagram r (D.permLegs σ)) =
      TangleSpace.of ℚ κ ((turnDiagram r D).permLegs σ) := by
  refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair
    (D := turnDiagram r (D.permLegs σ)) (E := (turnDiagram r D).permLegs σ)
    (Equiv.refl _) (Equiv.refl _)
    (fun x => refl_halfEdgeEquiv _ x)
    fun x => SiteKind.SameLegs.of_eq _ ?_)).symm
  change (turnList (r x) (D.legs x)).map σ = (turnList (r x) ((D.legs x).map σ)).map id
  rw [List.map_id, map_turnList]

/-- Renamings that keep the sites keep the sign. -/
theorem turnWeight_permLegs (D : TangleDiagram X) (σ : Equiv.Perm D.L)
    (h : ∀ l, D.site (σ l) = D.site l) : turnWeight r (D.permLegs σ) = turnWeight r D := by
  refine (Fintype.prod_equiv σ _ _ fun l => ?_).symm
  rw [← h l, show (D.permLegs σ).site (σ l) = D.site l from
    TangleDiagram.site_eq_of_mem _ (List.mem_map.mpr ⟨l, D.mem_legs_site l, rfl⟩), h]

/-- Legs taken out of a list do not see an exchange of two legs following each other. -/
theorem filterMap_map_swap_legs (D : TangleDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) (y : X) :
    ((D.legs y).map (Equiv.swap p q)).filterMap
        (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) =
      (D.legs y).filterMap
        (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) := by
  have hfix : ∀ l : List D.L, p ∉ l → q ∉ l → l.map (Equiv.swap p q) = l := fun l hp hq =>
    TangleDiagram.map_eq_self fun a ha =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hp (h ▸ ha)) fun h => hq (h ▸ ha)
  by_cases hxy : y = x
  · subst hxy
    have hnd := D.legs_nodup y
    rw [hl] at hnd ⊢
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨-, ⟨⟨-, hp⟩, hq, -⟩, hd⟩ := hnd
    have h₁ : p ∉ l₁ ∧ q ∉ l₁ :=
      ⟨fun h => hd p h p (Or.inl rfl) rfl, fun h => hd q h q (Or.inr (Or.inl rfl)) rfl⟩
    rw [List.map_append, List.map_cons, List.map_cons, hfix l₁ h₁.1 h₁.2, hfix l₂ hp hq,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp [hpq]
  · rw [hfix _ (fun h => D.legs_disjoint y x hxy h (hl ▸ by simp))
      fun h => D.legs_disjoint y x hxy h (hl ▸ by simp)]

/-- Turning respects STU: on a turned site the two legs come in the other order, which the sign
makes up for. -/
theorem turn_stu {κ : X → SiteKind} (D : TangleDiagram X) {x : X} {l₁ l₂ : List D.L}
    {p q : D.L} (hpq : p ≠ q) (hx : κ x = SiteKind.interval ∨ κ x = SiteKind.circle)
    (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    turnWeight r (D.fuse p q hpq) • TangleSpace.of ℚ κ (turnDiagram r (D.fuse p q hpq)) =
      turnWeight r D • TangleSpace.of ℚ κ (turnDiagram r D) -
        turnWeight r (D.permLegs (Equiv.swap p q)) •
          TangleSpace.of ℚ κ (turnDiagram r (D.permLegs (Equiv.swap p q))) := by
  have hp : D.site p = x := D.site_eq_of_mem (hl ▸ by simp)
  have hq : D.site q = x := D.site_eq_of_mem (hl ▸ by simp)
  have hsite : ∀ l, D.site (Equiv.swap p q l) = D.site l := fun l => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hw : turnWeight r D = turnWeight r (D.fuse p q hpq) * if r x then -1 else 1 := by
    unfold turnWeight
    rw [← hq, ← Finset.prod_erase_mul _ _ (Finset.mem_univ q),
      Finset.prod_subtype (p := fun l => l ≠ q) (Finset.univ.erase q) (fun l => by simp)]
    exact congrArg (· * _) (Finset.prod_congr rfl fun l _ => by rw [TangleDiagram.fuse_site])
  rw [turnWeight_permLegs r D _ hsite, of_turnDiagram_permLegs r D, hw]
  cases hr : r x with
  | false =>
    have hl' : (turnDiagram r D).legs x = l₁ ++ p :: q :: l₂ := by
      change turnList (r x) (D.legs x) = _
      rw [hr, hl]
      rfl
    have e : TangleSpace.of ℚ κ (turnDiagram r (D.fuse p q hpq)) =
        TangleSpace.of ℚ κ ((turnDiagram r D).fuse p q hpq) := by
      refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair
        (D := turnDiagram r (D.fuse p q hpq)) (E := (turnDiagram r D).fuse p q hpq)
        (Equiv.refl _) (Equiv.refl _)
        (fun z => refl_halfEdgeEquiv _ z)
        fun y => SiteKind.SameLegs.of_eq _ ?_)).symm
      change (turnList (r y) (D.legs y)).filterMap
          (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) =
        (turnList (r y) ((D.legs y).filterMap
          fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none)).map id
      cases r y <;> simp [turnList, List.filterMap_reverse]
    rw [e, TangleSpace.of_stu (turnDiagram r D) hpq hx hl', smul_sub]
    simp
    rfl
  | true =>
    let U := (turnDiagram r D).permLegs (Equiv.swap p q)
    have h₁ : U.legs x = (l₂.map (Equiv.swap p q)).reverse ++
        p :: q :: (l₁.map (Equiv.swap p q)).reverse := by
      change (turnList (r x) (D.legs x)).map (Equiv.swap p q) = _
      rw [hr, hl]
      simp [turnList, List.map_reverse]
    have e : TangleSpace.of ℚ κ (turnDiagram r (D.fuse p q hpq)) =
        TangleSpace.of ℚ κ (U.fuse p q hpq) := by
      refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair
        (D := turnDiagram r (D.fuse p q hpq)) (E := U.fuse p q hpq)
        (Equiv.refl _) (Equiv.refl _)
        (fun z => refl_halfEdgeEquiv _ z)
        fun y => SiteKind.SameLegs.of_eq _ ?_)).symm
      change ((turnList (r y) (D.legs y)).map (Equiv.swap p q)).filterMap
          (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) =
        (turnList (r y) ((D.legs y).filterMap
          fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none)).map id
      cases r y <;>
        simp only [turnList, Bool.false_eq_true, if_false, if_true, List.map_reverse,
          List.filterMap_reverse, List.map_id, filterMap_map_swap_legs D hpq hl]
    have h₂ : TangleSpace.of ℚ κ (U.permLegs (Equiv.swap p q)) =
        TangleSpace.of ℚ κ (turnDiagram r D) := by
      refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair
        (D := U.permLegs (Equiv.swap p q)) (E := turnDiagram r D)
        (Equiv.refl _) (Equiv.refl _)
        (fun z => refl_halfEdgeEquiv _ z)
        fun y => SiteKind.SameLegs.of_eq _ ?_)).symm
      change turnList (r y) (D.legs y) =
        (((turnList (r y) (D.legs y)).map (Equiv.swap p q)).map (Equiv.swap p q)).map id
      rw [List.map_id, List.map_map]
      exact (TangleDiagram.map_eq_self fun a _ => Equiv.swap_apply_self p q a).symm
    rw [e, TangleSpace.of_stu U hpq hx h₁, h₂, smul_sub]
    simp only [U, if_true, mul_neg, mul_one, neg_smul, sub_neg_eq_add]
    exact sub_eq_neg_add _ _

/-- Turning the sites with `r`: every leg on them changes the sign, and on the skeleton their
orders are reversed. -/
def turnTangle (κ : X → SiteKind) (hκ : ∀ x, κ x ≠ SiteKind.circledAsterisk) :
    TangleSpace ℚ κ →ₗ[ℚ] TangleSpace ℚ κ :=
  TangleSpace.lift (fun D => turnWeight r D • TangleSpace.of ℚ κ (turnDiagram r D))
    (fun _ _ h => turn_iso r h)
    (fun D v i j hij => by
      rw [show turnWeight r (D.swapSlots v i j) = turnWeight r D from rfl,
        show turnDiagram r (D.swapSlots v i j) = (turnDiagram r D).swapSlots v i j from rfl,
        TangleSpace.of_swapSlots (turnDiagram r D) v hij, smul_neg])
    (fun D v w hD hvw => by
      rw [TangleSpace.of_ihx (turnDiagram r D) hD hvw, smul_add]
      rfl)
    (fun D _ _ _ _ _ hpq hx hl => turn_stu r D hpq hx hl)
    (fun _ s _ hs => absurd hs (hκ s))

/-- The value on a diagram. -/
theorem turnTangle_of {κ : X → SiteKind} (hκ : ∀ x, κ x ≠ SiteKind.circledAsterisk)
    (D : TangleDiagram X) :
    turnTangle r κ hκ (TangleSpace.of ℚ κ D) =
      turnWeight r D • TangleSpace.of ℚ κ (turnDiagram r D) :=
  TangleSpace.lift_of _ _ _ _ _ _ D

variable [DecidableEq X]

/-- **Turning strands of a chord diagram turns the intervals.** -/
theorem chordsToJacobi_turn (a : ChordAlgebra ℚ X) :
    chordsToJacobi ℚ (fun _ : X => false) (ChordAlgebra.glue ℚ (fun x : X => (x, 0)) r a) =
      turnTangle r (skeletonKinds fun _ : X => false) (fun _ h => nomatch h)
        (chordsToJacobi ℚ (fun _ : X => false) a) := by
  have hp : Function.Injective fun x : X => (x, 0) := fun _ _ h => (Prod.mk.inj h).1
  induction a using ChordAlgebra.induction_smul_of with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of c D =>
    simp only [map_smul, ChordAlgebra.glue_of ℚ hp, map_zsmul, chordsToJacobi_of, turnTangle_of]
    refine congrArg (c • ·) ?_
    set M := 2 * D.degree
    set φ := gluePt (fun x : X => (x, 0)) r M
    have hlt : ∀ z : {z // z ∈ Raw.points D.chords}, z.1.2 < M := fun z =>
      D.snd_lt_two_mul_degree z.2
    have hinj : Function.Injective fun z : {z // z ∈ Raw.points D.chords} => φ z.1 :=
      fun a b h => Subtype.ext (gluePt_injOn hp r (hlt a) (hlt b) h)
    have hT : Raw.IsValid (D.chords.image (Sym2.map φ)) :=
      D.isValid_chords.image fun x hx y hy h =>
        gluePt_injOn hp r (D.snd_lt_two_mul_degree hx) (D.snd_lt_two_mul_degree hy) h
    have hiso : TangleDiagram.Iso (skeletonKinds fun _ : X => false) (turnDiagram r (chordTangle D))
        (chordTangle (D.glue (fun x : X => (x, 0)) r)) := by
      refine TangleDiagram.Iso.trans ?_ (chordTangle_ofRaw_iso
        (partner_involutive D.isValid_chords) (partner_ne D.isValid_chords) hinj hT
        (fun a => Finset.mem_image.mpr ⟨_, mk_partner_mem a, rfl⟩) (fun z hz => ?_) _)
      · refine TangleDiagram.Iso.of_pair (D := turnDiagram r (chordTangle D))
          (E := placedTangle (fun z : {z // z ∈ Raw.points D.chords} => φ z.1) partner
            (partner_involutive D.isValid_chords) (partner_ne D.isValid_chords))
          (Equiv.refl _) (Equiv.refl _) ?_ fun x => SiteKind.SameLegs.of_eq _ ?_
        · rintro (⟨v, _⟩ | (a : {z // z ∈ Raw.points D.chords}))
          · exact (v : Fin 0).elim0
          · rfl
        · change sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => φ z.1) x =
            (turnList (r x) (sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1) x)).map id
          rw [List.map_id]
          refine eq_of_increasing (key := fun z : {z // z ∈ Raw.points D.chords} => φ z.1)
            (pairwise_sortByHeight hinj x) ?_ fun z => ?_
          · have h0 := pairwise_sortByHeight
              (Subtype.val_injective (p := (· ∈ Raw.points D.chords))) x
            cases hr : r x with
            | false =>
              simp only [turnList, Bool.false_eq_true, if_false]
              refine h0.imp_of_mem fun {a b} ha hb h => ?_
              rw [mem_sortByHeight] at ha hb
              exact (gluePt_lt_iff hp r (hlt a) (hlt b) (ha.trans hb.symm)).mpr
                (Or.inr ⟨ha.trans hb.symm, by rw [ha, hr]; exact h⟩)
            | true =>
              simp only [turnList, if_true]
              refine List.pairwise_reverse.mpr (h0.imp_of_mem fun {a b} ha hb h => ?_)
              rw [mem_sortByHeight] at ha hb
              exact (gluePt_lt_iff hp r (hlt b) (hlt a) (hb.trans ha.symm)).mpr
                (Or.inr ⟨hb.trans ha.symm, by rw [hb, hr]; exact h⟩)
          · rw [mem_turnList, mem_sortByHeight, mem_sortByHeight]
            rfl
      · rw [Raw.points_image] at hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨⟨y, hy⟩, rfl⟩
    have hw : ((D.glueSign r : ℤ) : ℚ) = turnWeight r (chordTangle D) := by
      have hs : ∀ l : (chordTangle D).L, (chordTangle D).site l = l.1.1 := fun l =>
        TangleDiagram.site_eq_of_mem _ ((mem_sortByHeight _).mpr rfl)
      rw [turnWeight, glueSign, Int.cast_pow, Int.cast_neg, Int.cast_one]
      simp only [hs]
      change _ = ∏ l : {z // z ∈ Raw.points D.chords}, if r l.1.1 then (-1 : ℚ) else 1
      rw [Finset.prod_coe_sort (Raw.points D.chords) fun z => if r z.1 then (-1 : ℚ) else 1,
        Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [← TangleSpace.of_iso hiso, ← hw, Int.cast_smul_eq_zsmul]

variable [Fintype X]

/-- **Symmetrisation commutes with turning.** -/
theorem intervalEquiv_turnTangle (x : TangleSpace ℚ (fun _ : X => SiteKind.asterisk)) :
    intervalEquiv (turnTangle r (fun _ : X => SiteKind.asterisk) (fun _ h => nomatch h) x) =
      turnTangle r (skeletonKinds fun _ : X => false) (fun _ h => nomatch h)
        (intervalEquiv x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    rw [turnTangle_of, map_smul, intervalEquiv_of, intervalEquiv_of, map_smul, map_sum,
      smul_comm, Finset.smul_sum]
    have hn : ∀ x, (turnDiagram r D).numLegs x = D.numLegs x := fun x => length_turnList _ _
    simp only [hn]
    refine congrArg _ ?_
    have hs : (turnDiagram r D).site = D.site := funext (site_turnDiagram r D)
    have hperm : legPerms (turnDiagram r D) (Finset.univ : Finset X).toList =
        (legPerms D (Finset.univ : Finset X).toList : Finset (Equiv.Perm D.L)) :=
      Finset.ext fun π => (mem_legPerms.trans (by rw [hs]; rfl)).trans mem_legPerms.symm
    rw [hperm]
    refine Finset.sum_congr rfl fun π hπ => ?_
    rw [turnTangle_of]
    exact (congrArg₂ (· • ·)
      (turnWeight_permLegs r D π.symm fun l => (mem_legPerms.mp (symm_mem_legPerms hπ) l).1)
      (of_turnDiagram_permLegs r D π.symm)).symm

/-- The change of colours that changes the sign of the colours with `r`. -/
def turnColours : X → X → ℚ :=
  fun x => Pi.single x (if r x then -1 else 1)

/-- Open diagrams with turned sites have their colours changed in sign. -/
theorem ofOpenSpace_turnTangle (x : TangleSpace ℚ (fun _ : X => SiteKind.asterisk)) :
    ofOpenSpace X (turnTangle r (fun _ : X => SiteKind.asterisk) (fun _ h => nomatch h) x) =
      DiagramSpace.mix (turnColours r) (ofOpenSpace X x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    classical
    rw [turnTangle_of, map_smul, ofOpenSpace_of, ofOpenSpace_of]
    change _ = DiagramSpace.mixHom (turnColours r) (DiagramSpace.of ℚ D.graph D.site)
    rw [DiagramSpace.mixHom_of, Finset.sum_eq_single (a := D.site)]
    · rw [funext (site_turnDiagram r D)]
      simp [turnColours, turnWeight]
      rfl
    · intro f _ hf
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hf
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [turnColours, hl]), zero_smul]
    · simp

/-- **The lift of a series with strands turned** is the lift with the signs of their colours
changed. -/
theorem ofOpenSeries_canonicalLift_turn (a : CompletedChordAlgebra ℚ X) :
    ofOpenSeries X (canonicalLift (CompletedChordAlgebra.glue ℚ (fun x : X => (x, 0)) r a)) =
      JacobiSeries.mix (turnColours r) (ofOpenSeries X (canonicalLift a)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofOpenSeries, JacobiSeries.mix, GradedCompletion.component_map,
    component_ofOpenSeries, ← ofOpenSpace_turnTangle]
  refine congrArg _ (intervalEquiv.injective ?_)
  change intervalEquiv (intervalEquiv.symm _) =
    intervalEquiv (turnTangle r _ _ (intervalEquiv.symm _))
  rw [intervalEquiv_turnTangle, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    completedChordsToJacobi_apply, completedChordsToJacobi_apply,
    CompletedChordAlgebra.component_glue, chordsToJacobi_turn]

end FiniteTypeFoundations

end
