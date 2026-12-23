import Canon.Jacobi.GluingPairing
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.PlacedStruts
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.TripodCoeff
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.FurtherTheory.Jacobi.GluingPairingExamples

/-!
# Tests of the gluing pairing

The pairing vanishes unless the two diagrams have equally many legs of each label; the empty
open diagram pairs a diagram without labelled legs to itself; for one label the pairing is the
part on the skeleton of the diagrammatic differential operator. Two edges from an interval to
legs with one label, paired with a strut, give twice the chord; a strut with both ends labelled
paired with a strut closes a circle and gives zero; with two labels the colours must match.

The gluing itself: a tripod carried along three edges keeps its cyclic order; an edge runs on
through as many struts as it meets, and only the ways that close a circle drop out; a strut and a
diagram of two components are kept; a component with no leg on the skeleton gives zero; the ends
on the skeleton keep their order, so that alternating labels give crossing chords.
-/

namespace Jacobi

namespace GluingPairingSanity

open TangleDiagram SmallDiagram

section general

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S Y : Type} (κ : S ⊕ Y → SiteKind)
  (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨
    (κ (Sum.inr y) = SiteKind.circledAsterisk ∧ Subsingleton Y))

/-- The pairing is zero when the open diagram has more legs of some label than the mixed
diagram: its legs of that label cannot all be joined to different legs. -/
theorem gluingPairing_eq_zero_of_numLegs_lt (C : TangleDiagram (S ⊕ Y)) (D : TangleDiagram Y)
    {y : Y} (h : C.numLegs (Sum.inr y) < D.numLegs y) :
    gluingPairing k κ hy (TangleSpace.of k κ C) (TangleSpace.of k _ D) = 0 := by
  have h0 : D.joinSum k κ C = 0 := by
    unfold TangleDiagram.joinSum
    refine Finset.sum_eq_zero fun φ _ => dif_neg fun hφ => ?_
    have hsub : ((D.legs y).map φ).Subperm (C.legs (Sum.inr y)) := by
      refine List.subperm_of_subset ((D.legs_nodup y).map φ.injective) fun x hx => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact hφ.1 y l hl
    have hle := hsub.length_le
    rw [List.length_map] at hle
    exact absurd h (not_lt.mpr hle)
  rw [gluingPairing_of_of, h0, map_zero]

/-- The pairing is zero when the mixed diagram has more legs of some label than the open
diagram: every way of joining leaves a labelled leg, so no diagram on the skeleton arises. -/
theorem gluingPairing_eq_zero_of_numLegs_gt (C : TangleDiagram (S ⊕ Y)) (D : TangleDiagram Y)
    {y : Y} (h : D.numLegs y < C.numLegs (Sum.inr y)) :
    gluingPairing k κ hy (TangleSpace.of k κ C) (TangleSpace.of k _ D) = 0 := by
  classical
  rw [gluingPairing_of_of]
  unfold TangleDiagram.joinSum
  rw [map_sum]
  refine Finset.sum_eq_zero fun φ _ => ?_
  by_cases hφ : D.IsJoining C φ
  · rw [dif_pos hφ, TangleSpace.skeletonPart_of]
    refine dif_neg fun h0 => ?_
    obtain ⟨l, hl, hun⟩ : ∃ l ∈ C.legs (Sum.inr y), ¬ ∃ l', φ l' = l := by
      by_contra hnot
      have hall : ∀ x ∈ C.legs (Sum.inr y), ∃ l', φ l' = x := fun x hx => by
        by_contra hne
        exact hnot ⟨x, hx, hne⟩
      have hsub : (C.legs (Sum.inr y)).Subperm ((D.legs y).map φ) := by
        refine List.subperm_of_subset (C.legs_nodup _) fun x hx => ?_
        obtain ⟨l', rfl⟩ := hall x hx
        obtain ⟨y', hy'⟩ := D.legs_cover l'
        have h2 : (Sum.inr y' : S ⊕ Y) = Sum.inr y := by
          by_contra hne
          exact C.legs_disjoint _ _ hne (hφ.1 y' l' hy') hx
        rw [Sum.inr_injective h2] at hy'
        exact List.mem_map.mpr ⟨l', hy', rfl⟩
      have hle := hsub.length_le
      rw [List.length_map] at hle
      exact absurd h (not_lt.mpr hle)
    have hm : Diagram.matching φ (Sum.inr l) = Sum.inr l :=
      Diagram.matching_inr_of_not_exists φ hun
    have hmem : (⟨Sum.inr l, hm⟩ : {x : D.L ⊕ C.L // Diagram.matching φ x = x})
        ∈ (D.forgetColours.glueInto C φ hφ.2).legs (Sum.inr y) :=
      (mem_glueInto_legs (C := D.forgetColours) (D := C) φ hφ.2 (Sum.inr y) _).mpr hl
    have hnil := h0 y
    rw [TangleDiagram.numLegs, List.length_eq_zero_iff] at hnil
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  · rw [dif_neg hφ, map_zero]

/-- The empty open diagram pairs a diagram without labelled legs to itself, read as a diagram on
the skeleton: there is one way of joining no legs. -/
theorem gluingPairing_empty (C : TangleDiagram (S ⊕ Y)) (h : ∀ y, C.numLegs (Sum.inr y) = 0) :
    gluingPairing k κ hy (TangleSpace.of k κ C) (TangleSpace.of k _ (TangleDiagram.empty Y))
      = TangleSpace.of k _ (C.skeletonPart h) := by
  classical
  have : IsEmpty (TangleDiagram.empty Y).forgetColours.V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty Y).forgetColours.L := inferInstanceAs (IsEmpty Empty)
  have h0 : (TangleDiagram.empty Y).joinSum k κ C = TangleSpace.of k κ C := by
    unfold TangleDiagram.joinSum
    have φ₀ : (TangleDiagram.empty Y).forgetColours.L ↪ C.L :=
      ⟨fun c => isEmptyElim c, fun c => isEmptyElim c⟩
    rw [Fintype.sum_eq_single φ₀
        (fun φ hφ => absurd (DFunLike.ext _ _ fun c => isEmptyElim c) hφ),
      dif_pos ⟨fun _ c => isEmptyElim c, glueAdmissible_of_isEmpty _ C φ₀⟩]
    exact TangleSpace.of_iso (iso_glueInto_of_isEmpty _ C φ₀ κ _)
  rw [gluingPairing_of_of, h0, TangleSpace.skeletonPart_of, dif_pos h]

/-- The pairing is zero when the open diagram has legs and at least as many as the mixed diagram
has in all: if every leg is used, either a closed circle without vertices arises, as when a
strut is joined to a strut with both ends labelled, or a component without legs. -/
theorem gluingPairing_eq_zero_of_card_le (C : TangleDiagram (S ⊕ Y)) (D : TangleDiagram Y)
    (hD : Nonempty D.L) (h : Fintype.card C.L ≤ Fintype.card D.L) :
    gluingPairing k κ hy (TangleSpace.of k κ C) (TangleSpace.of k _ D) = 0 := by
  have h0 : D.joinSum k κ C = 0 := by
    unfold TangleDiagram.joinSum
    refine Finset.sum_eq_zero fun φ _ => dif_neg ?_
    rintro ⟨-, hv, hp, hl⟩
    have hsurj : Function.Surjective φ :=
      ((Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨φ.injective, le_antisymm (Fintype.card_le_of_injective φ φ.injective) h⟩).2
    have hmoved : ∀ x : D.L ⊕ C.L, Diagram.matching φ x ≠ x := by
      rintro (l | y) hx
      · exact Sum.inr_ne_inl hx
      · obtain ⟨l, rfl⟩ := hsurj y
        rw [Diagram.matching, dif_pos ⟨l, rfl⟩] at hx
        exact Sum.inl_ne_inr hx
    obtain ⟨l⟩ := hD
    have hpl := hp (Sum.inl l)
    generalize (D.forgetColours.graph.sum C.graph).chase (Diagram.matching φ) _
      (Sum.inr (Sum.inl l)) = y at hpl
    rcases y with ⟨v, i⟩ | x
    · obtain ⟨l', -⟩ := hl v
      exact hmoved l'.1 l'.2
    · exact hmoved x (Sum.inr_injective hpl)
  rw [gluingPairing_of_of, h0, map_zero]

/-- The open diagram with its colours forgotten is the open diagram itself, up to the order in
which its legs are listed. -/
theorem iso_forgetColours (D : TangleDiagram Unit) :
    Iso (fun _ : Unit => SiteKind.asterisk) D D.forgetColours := by
  refine ⟨Equiv.refl _, Equiv.refl _, Diagram.eq_map_sumCongr_refl _, fun u => ?_⟩
  refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    ((D.legs_nodup u).map (Equiv.refl D.L).injective)).mpr fun l => ?_
  obtain ⟨u', hu'⟩ := D.legs_cover l
  exact ⟨fun _ => List.mem_map.mpr ⟨l, hu', rfl⟩, fun _ => Finset.mem_toList.mpr (Finset.mem_univ l)⟩

/-- For one label the pairing is the part on the skeleton of the diagrammatic differential
operator: `⟨C, D⟩_y` is what is left of `∂_D C`, taken at the label `y`, when the diagrams that
keep a leg with the label are dropped. -/
theorem gluingPairing_eq_skeletonPart_diffOp {S : Type} (κ : S ⊕ Unit → SiteKind)
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨
      (κ (Sum.inr y) = SiteKind.circledAsterisk ∧ Subsingleton Unit)) :
    gluingPairing k κ hy = (diffOp k (Sum.inr ()) ((hy ()).imp id And.left)).flip.compr₂
      (TangleSpace.skeletonPart k κ fun y => (hy y).imp id And.left) :=
  TangleSpace.hom_ext fun C => TangleSpace.hom_ext fun D => by
    rw [gluingPairing_of_of, LinearMap.compr₂_apply, LinearMap.flip_apply, diffOp_of_of]
    refine congrArg _ ((joinSum_eq_glueSum k κ D C).trans (Eq.trans ?_
      (diffOp_iso_left k κ (Sum.inr ()) (iso_forgetColours D) C)))
    exact glueSum_const D.forgetColours C k κ (Sum.inr ())

end general

section values

variable (k : Type*) [CommRing k]

/-- When a strut is joined to a diagram of two struts on one skeleton component so that every
labelled leg is used, what is left on the skeleton is a strut: the chord. -/
theorem skeletonPart_glueInto_eq_strut {Y : Type} (κ : Unit ⊕ Y → SiteKind)
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨ κ (Sum.inr y) = SiteKind.circledAsterisk)
    (E : TangleDiagram Unit) (C : TangleDiagram (Unit ⊕ Y)) (φ : E.L ↪ C.L)
    (h : E.GlueAdmissible C φ) (hV : Fintype.card E.V + Fintype.card C.V = 0)
    (hL : Fintype.card C.L = Fintype.card E.L + 2)
    (hall : ∀ y, ∀ l ∈ C.legs (Sum.inr y), ∃ l', φ l' = l) :
    TangleSpace.skeletonPart k κ hy (TangleSpace.of k κ (E.glueInto C φ h))
      = TangleSpace.of k _ strut := by
  classical
  have h0 : ∀ y, (E.glueInto C φ h).numLegs (Sum.inr y) = 0 := fun y => by
    rw [TangleDiagram.numLegs, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro w hw
    obtain ⟨l', hl'⟩ := hall y _ ((mem_glueInto_legs φ h (Sum.inr y) w).mp hw)
    obtain ⟨z, hz, hne⟩ := (Diagram.matching_eq_self_iff φ w.1).mp w.2
    exact hne ⟨l', hl'.trans (Sum.inr_injective ((inr_gluedLeg φ w).trans hz))⟩
  rw [TangleSpace.skeletonPart_of, dif_pos h0]
  have hL' := card_L_glueInto E C φ h
  exact TangleSpace.of_iso (iso_strut_of_card _ ((E.glueInto C φ h).skeletonPart h0)
    ((card_V_glueInto E C φ h).trans hV) (by
      change Fintype.card (E.glueInto C φ h).L = 2
      omega))

variable [Invertible (2 : k)]

/-- The pairing of a diagram of two struts on one skeleton component with a strut counts the
ways of joining the ends of the strut to labelled legs of the right labels, when each of these
ways is admissible and uses every labelled leg: each gives the chord. -/
theorem gluingPairing_eq_length_smul_strut {Y : Type} (κ : Unit ⊕ Y → SiteKind)
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨
      (κ (Sum.inr y) = SiteKind.circledAsterisk ∧ Subsingleton Y))
    (D : TangleDiagram Y) (C : TangleDiagram (Unit ⊕ Y))
    (hV : Fintype.card D.V + Fintype.card C.V = 0) (hL : Fintype.card C.L = Fintype.card D.L + 2)
    (Φ : List (D.forgetColours.L ↪ C.L)) (hΦ : Φ.Nodup)
    (h1 : ∀ φ : D.forgetColours.L ↪ C.L,
      (∀ y, ∀ l ∈ D.legs y, φ l ∈ C.legs (Sum.inr y)) → φ ∈ Φ)
    (h2 : ∀ φ ∈ Φ, D.IsJoining C φ)
    (h3 : ∀ φ ∈ Φ, ∀ y, ∀ l ∈ C.legs (Sum.inr y), ∃ l', φ l' = l) :
    gluingPairing k κ hy (TangleSpace.of k κ C) (TangleSpace.of k _ D)
      = Φ.length • TangleSpace.of k _ strut := by
  classical
  rw [gluingPairing_of_of]
  unfold TangleDiagram.joinSum
  rw [map_sum]
  have hterm : ∀ φ : D.forgetColours.L ↪ C.L,
      TangleSpace.skeletonPart k κ (fun y => (hy y).imp id And.left)
        (if h : D.IsJoining C φ
          then TangleSpace.of k κ (D.forgetColours.glueInto C φ h.2) else 0)
      = if φ ∈ Φ.toFinset then TangleSpace.of k _ strut else 0 := by
    intro φ
    by_cases hφ : φ ∈ Φ
    · rw [dif_pos (h2 φ hφ), if_pos (List.mem_toFinset.mpr hφ)]
      exact skeletonPart_glueInto_eq_strut k κ _ D.forgetColours C φ (h2 φ hφ).2 hV hL (h3 φ hφ)
    · rw [dif_neg fun h => hφ (h1 φ h.1), if_neg fun h => hφ (List.mem_toFinset.mp h), map_zero]
  rw [Finset.sum_congr rfl fun φ _ => hterm φ, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, List.toFinset_card_of_nodup hΦ]

/-- The legs `1` and `3` of four legs are different. -/
theorem one_ne_three : (1 : Fin 4) ≠ 3 := by decide

/-- The legs `3` and `1` of four legs are different. -/
theorem three_ne_one : (3 : Fin 4) ≠ 1 := by decide

/-- A way of joining the two ends of a strut to two legs of a diagram of two struts is given by
the legs that the ends `0` and `1` go to. -/
theorem eq_strutInto {α : Type} (φ : Fin 2 ↪ α) {a b : α} (hab : a ≠ b) (ha : φ 0 = a)
    (hb : φ 1 = b) : φ = Function.Embedding.embFinTwo hab := by
  ext i
  fin_cases i
  · exact ha
  · exact hb

/-- Two edges from an interval to legs with the label `y`, paired with a strut: the two ends of
the strut are joined to the two labelled legs in two ways, and each way gives the chord on the
interval. -/
theorem gluingPairing_labelledEdges_strut :
    gluingPairing k intervalLabelKinds (fun y => Or.inr ⟨intervalLabelKinds_inr y, inferInstance⟩)
        (TangleSpace.of k _ labelledEdges) (TangleSpace.of k _ strut)
      = 2 • TangleSpace.of k _ strut := by
  have hne : (strutInto 1 3 one_ne_three : strut.forgetColours.L ↪ labelledEdges.L)
      ≠ strutInto 3 1 three_ne_one :=
    fun e => one_ne_three (congrArg (fun φ : Fin 2 ↪ Fin 4 => φ 0) e)
  refine gluingPairing_eq_length_smul_strut k _ _ strut labelledEdges rfl rfl
    [(strutInto 1 3 one_ne_three : strut.forgetColours.L ↪ labelledEdges.L),
      strutInto 3 1 three_ne_one]
    (List.nodup_cons.mpr ⟨fun h => hne (List.mem_singleton.mp h), List.nodup_singleton _⟩)
    (fun φ hp => ?_) (fun φ hφ => ?_) (fun φ hφ => ?_)
  · have h0 : φ (0 : Fin 2) ∈ ([1, 3] : List (Fin 4)) :=
      hp () (0 : Fin 2) (by decide : (0 : Fin 2) ∈ ([0, 1] : List (Fin 2)))
    have h1 : φ (1 : Fin 2) ∈ ([1, 3] : List (Fin 4)) :=
      hp () (1 : Fin 2) (by decide : (1 : Fin 2) ∈ ([0, 1] : List (Fin 2)))
    have hinj : φ (0 : Fin 2) ≠ φ (1 : Fin 2) :=
      φ.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    rcases List.mem_cons.mp h0 with h0 | h0 <;> rcases List.mem_cons.mp h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hinj
    · exact List.mem_cons.mpr (Or.inl (eq_strutInto φ one_ne_three h0 (List.mem_singleton.mp h1)))
    · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr
        (eq_strutInto φ three_ne_one (List.mem_singleton.mp h0) h1)))
    · exact absurd ((List.mem_singleton.mp h0).trans (List.mem_singleton.mp h1).symm) hinj
  · rcases List.mem_cons.mp hφ with rfl | hφ
    · exact ⟨fun _ => (by decide : ∀ l ∈ ([0, 1] : List (Fin 2)),
          Function.Embedding.embFinTwo one_ne_three l ∈ ([1, 3] : List (Fin 4))),
        (glueAdmissible_strutInto_iff 1 3 one_ne_three).mpr (by decide)⟩
    · rw [List.mem_singleton.mp hφ]
      exact ⟨fun _ => (by decide : ∀ l ∈ ([0, 1] : List (Fin 2)),
          Function.Embedding.embFinTwo three_ne_one l ∈ ([1, 3] : List (Fin 4))),
        (glueAdmissible_strutInto_iff 3 1 three_ne_one).mpr (by decide)⟩
  · rcases List.mem_cons.mp hφ with rfl | hφ
    · exact (by decide : ∀ (y : Unit) (l : Fin 4),
        l ∈ (Sum.elim (fun _ => [0, 2]) fun _ => [1, 3] : Unit ⊕ Unit → List (Fin 4)) (Sum.inr y)
          → ∃ l' : Fin 2, Function.Embedding.embFinTwo one_ne_three l' = l)
    · rw [List.mem_singleton.mp hφ]
      exact (by decide : ∀ (y : Unit) (l : Fin 4),
        l ∈ (Sum.elim (fun _ => [0, 2]) fun _ => [1, 3] : Unit ⊕ Unit → List (Fin 4)) (Sum.inr y)
          → ∃ l' : Fin 2, Function.Embedding.embFinTwo three_ne_one l' = l)

/-- The pairing of the two labelled edges with the strut is twice the chord and not the chord:
both ways of joining are counted, and the sum is not averaged. -/
theorem gluingPairing_labelledEdges_strut_ne :
    gluingPairing ℚ intervalLabelKinds (fun y => Or.inr ⟨intervalLabelKinds_inr y, inferInstance⟩)
        (TangleSpace.of ℚ _ labelledEdges) (TangleSpace.of ℚ _ strut)
      ≠ TangleSpace.of ℚ _ strut := by
  rw [gluingPairing_labelledEdges_strut, two_nsmul]
  intro h
  exact TangleSpace.of_ne_zero_of_card_eq_zero ℚ _ strut rfl (add_eq_right.mp h)

/-- A strut with both ends labelled, paired with a strut: both have two legs with the label, but
either way of joining them closes a circle without vertices, so the pairing is zero. -/
theorem gluingPairing_labelledStrut_strut :
    gluingPairing k intervalLabelKinds (fun y => Or.inr ⟨intervalLabelKinds_inr y, inferInstance⟩)
        (TangleSpace.of k _ labelledStrut) (TangleSpace.of k _ strut) = 0 :=
  gluingPairing_eq_zero_of_card_le k _ _ labelledStrut strut ⟨(0 : Fin 2)⟩ le_rfl

/-- The two labelled edges paired with the empty open diagram give zero: the two labelled legs
are left, and no diagram on the interval arises. -/
theorem gluingPairing_labelledEdges_empty :
    gluingPairing k intervalLabelKinds (fun y => Or.inr ⟨intervalLabelKinds_inr y, inferInstance⟩)
        (TangleSpace.of k _ labelledEdges) (TangleSpace.of k _ (TangleDiagram.empty Unit)) = 0 :=
  gluingPairing_eq_zero_of_numLegs_gt k _ _ labelledEdges (TangleDiagram.empty Unit) (y := ())
    (by decide)

/-- Two labels: the edges from the interval to a leg labelled `true` and to a leg labelled
`false`, paired with the strut that has one end of each colour, give the chord once: the ends
can be joined to the labelled legs in one way only, colour to colour. -/
theorem gluingPairing_twoLabelEdges_bicolouredStrut :
    gluingPairing k intervalTwoLabelKinds (fun y => Or.inl (intervalTwoLabelKinds_inr y))
        (TangleSpace.of k _ twoLabelEdges) (TangleSpace.of k _ bicolouredStrut)
      = TangleSpace.of k _ strut := by
  refine (gluingPairing_eq_length_smul_strut k _ _ bicolouredStrut twoLabelEdges rfl rfl
    [(strutInto 1 3 one_ne_three : bicolouredStrut.forgetColours.L ↪ twoLabelEdges.L)]
    (List.nodup_singleton _) (fun φ hp => ?_) (fun φ hφ => ?_) (fun φ hφ => ?_)).trans
    (one_nsmul _)
  · have h0 : φ (0 : Fin 2) ∈ ([1] : List (Fin 4)) :=
      hp true (0 : Fin 2) (by decide : (0 : Fin 2) ∈ ([0] : List (Fin 2)))
    have h1 : φ (1 : Fin 2) ∈ ([3] : List (Fin 4)) :=
      hp false (1 : Fin 2) (by decide : (1 : Fin 2) ∈ ([1] : List (Fin 2)))
    exact List.mem_singleton.mpr
      (eq_strutInto φ one_ne_three (List.mem_singleton.mp h0) (List.mem_singleton.mp h1))
  · rw [List.mem_singleton.mp hφ]
    exact ⟨(by decide : ∀ (y : Bool), ∀ l ∈ (fun b => if b then [0] else [1] :
          Bool → List (Fin 2)) y, Function.Embedding.embFinTwo one_ne_three l
        ∈ (Sum.elim (fun _ => [0, 2]) fun b => if b then [1] else [3] :
          Unit ⊕ Bool → List (Fin 4)) (Sum.inr y)),
      (glueAdmissible_strutInto_iff 1 3 one_ne_three).mpr (by decide)⟩
  · rw [List.mem_singleton.mp hφ]
    exact (by decide : ∀ (y : Bool) (l : Fin 4),
      l ∈ (Sum.elim (fun _ => [0, 2]) fun b => if b then [1] else [3] :
        Unit ⊕ Bool → List (Fin 4)) (Sum.inr y)
        → ∃ l' : Fin 2, Function.Embedding.embFinTwo one_ne_three l' = l)

/-- Two labels: the same two edges paired with the strut both of whose ends have the colour
`true` give zero, although both diagrams have two labelled legs in all: the numbers of legs with
the label `true` differ. -/
theorem gluingPairing_twoLabelEdges_trueStrut :
    gluingPairing k intervalTwoLabelKinds (fun y => Or.inl (intervalTwoLabelKinds_inr y))
        (TangleSpace.of k _ twoLabelEdges) (TangleSpace.of k _ trueStrut) = 0 :=
  gluingPairing_eq_zero_of_numLegs_lt k _ _ twoLabelEdges trueStrut (y := true) (by decide)

end values

section core

open FurtherTheory.GluingPairing

variable (k : Type*) [CommRing k]

/-- A diagram on the skeleton is the glued diagram when its vertices and legs correspond to the
vertices and free legs of the latter so that each edge ends where the chain of glued edges ends
and the skeleton lists the legs in the same way. -/
theorem iso_skeletonPart_glueInto {S Y : Type} (κ : S ⊕ Y → SiteKind) (D : TangleDiagram Unit)
    (C : TangleDiagram (S ⊕ Y)) (φ : D.L ↪ C.L) (h : D.GlueAdmissible C φ)
    (h0 : ∀ y, (D.glueInto C φ h).numLegs (Sum.inr y) = 0) (E : TangleDiagram S)
    (v : E.V ≃ D.V ⊕ C.V) (pos : E.L → C.L) (hinj : Function.Injective pos)
    (hfree : ∀ i l, φ l ≠ pos i) (hall : ∀ x, (∃ l, φ l = x) ∨ ∃ i, pos i = x)
    (hpair : ∀ x, (D.graph.sum C.graph).glueEnd (Diagram.matching φ)
        (Sum.map (fun a : E.V × Fin 3 => (v a.1, a.2)) (fun i => Sum.inr (pos i)) x)
      = Sum.map (fun a : E.V × Fin 3 => (v a.1, a.2)) (fun i => Sum.inr (pos i))
          (E.graph.pair x))
    (hlegs : ∀ s, (κ (Sum.inl s)).SameLegs (C.legs (Sum.inl s)) ((E.legs s).map pos)) :
    Iso (fun s => κ (Sum.inl s)) E ((D.glueInto C φ h).skeletonPart h0) := by
  have hfix : ∀ i, Diagram.matching φ (Sum.inr (pos i)) = Sum.inr (pos i) := fun i =>
    Diagram.matching_inr_of_not_exists φ fun ⟨l, hl⟩ => hfree i l hl
  have hbij : Function.Bijective
      (fun i => (⟨Sum.inr (pos i), hfix i⟩ : {x : D.L ⊕ C.L // Diagram.matching φ x = x})) := by
    refine ⟨fun i j e => hinj (Sum.inr_injective (congrArg Subtype.val e)), fun w => ?_⟩
    obtain ⟨y, hy, hne⟩ := (Diagram.matching_eq_self_iff φ w.1).mp w.2
    obtain ⟨i, hi⟩ := (hall y).resolve_left hne
    exact ⟨i, Subtype.ext ((congrArg Sum.inr hi).trans hy.symm)⟩
  have hincl : ∀ x : HalfEdge E.V E.L,
      Diagram.glueIncl (Diagram.matching φ) (halfEdgeEquiv v (Equiv.ofBijective _ hbij) x)
        = Sum.map (fun a : E.V × Fin 3 => (v a.1, a.2)) (fun i => Sum.inr (pos i)) x := by
    rintro (⟨a, i⟩ | i) <;> rfl
  refine Iso.of_pair v (Equiv.ofBijective _ hbij) (fun x => ?_) (fun s => ?_)
  · change ((D.graph.sum C.graph).glue (Diagram.matching φ) h.fst).pair
      (halfEdgeEquiv v (Equiv.ofBijective _ hbij) x)
        = halfEdgeEquiv v (Equiv.ofBijective _ hbij) (E.graph.pair x)
    apply Diagram.glueIncl_injective (Diagram.matching φ)
    rw [Diagram.glueIncl_glue_pair, hincl, hincl, hpair]
  · change (κ (Sum.inl s)).SameLegs ((D.glueInto C φ h).legs (Sum.inl s)) _
    refine ((hlegs s).filterMap _).trans (SiteKind.SameLegs.of_eq _ ?_)
    refine List.filterMap_map.trans ?_
    exact (List.filterMap_congr fun i _ => dif_pos (hfix i)).trans
      (congrFun List.filterMap_eq_map _)

variable [Invertible (2 : k)]

/-- If `f` runs through all labelled legs of the mixed diagram, every joining that uses them all
is `f` after a permutation of the legs of the open diagram; so when the joinings are the
permutations in `J` and each gives the diagram `E`, the pairing is `#J` times `E`. -/
theorem gluingPairing_eq_card_smul {S Y : Type} (κ : S ⊕ Y → SiteKind)
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨
      (κ (Sum.inr y) = SiteKind.circledAsterisk ∧ Subsingleton Y))
    (D : TangleDiagram Y) (C : TangleDiagram (S ⊕ Y)) (f : D.forgetColours.L ↪ C.L)
    (hf : ∀ y, ∀ x ∈ C.legs (Sum.inr y), ∃ l, f l = x) (J : Finset (Equiv.Perm D.L))
    (hJ : ∀ σ : Equiv.Perm D.forgetColours.L, D.IsJoining C (σ.toEmbedding.trans f) ↔ σ ∈ J)
    (E : TangleDiagram S)
    (hE : ∀ σ : Equiv.Perm D.forgetColours.L, σ ∈ J →
      ∀ (h : D.forgetColours.GlueAdmissible C (σ.toEmbedding.trans f))
        (h0 : ∀ y, (D.forgetColours.glueInto C (σ.toEmbedding.trans f) h).numLegs (Sum.inr y) = 0),
        Iso (fun s => κ (Sum.inl s)) E
          ((D.forgetColours.glueInto C (σ.toEmbedding.trans f) h).skeletonPart h0)) :
    gluingPairing k κ hy (TangleSpace.of k κ C) (TangleSpace.of k _ D)
      = J.card • TangleSpace.of k _ E := by
  classical
  let ψ : Equiv.Perm D.L → (D.L ↪ C.L) := fun σ => σ.toEmbedding.trans f
  have hψ : Function.Injective ψ := fun σ τ e => Equiv.ext fun l =>
    f.injective (DFunLike.congr_fun e l)
  rw [gluingPairing_of_of]
  unfold TangleDiagram.joinSum
  rw [map_sum]
  have hterm : ∀ φ : D.L ↪ C.L,
      TangleSpace.skeletonPart k κ (fun y => (hy y).imp id And.left)
        (if h : D.IsJoining C φ
          then TangleSpace.of k κ (D.forgetColours.glueInto C φ h.2) else 0)
      = if φ ∈ J.image ψ then TangleSpace.of k _ E else 0 := by
    intro φ
    by_cases hφ : D.IsJoining C φ
    · have hex : ∀ l, ∃ l', f l' = φ l := fun l => by
        obtain ⟨y, hl⟩ := D.legs_cover l
        exact hf y _ (hφ.1 y l hl)
      choose σ₀ hσ₀ using hex
      have hinj : Function.Injective σ₀ := fun a b e =>
        φ.injective (by rw [← hσ₀ a, ← hσ₀ b, e])
      obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm D.L, ψ σ = φ :=
        ⟨Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
          Function.Embedding.ext hσ₀⟩
      have hσ : σ ∈ J := (hJ σ).mp hφ
      rw [dif_pos hφ, if_pos (Finset.mem_image_of_mem ψ hσ), TangleSpace.skeletonPart_of]
      have h0 : ∀ y, (D.forgetColours.glueInto C (ψ σ) hφ.2).numLegs (Sum.inr y) = 0 :=
        fun y => by
        rw [TangleDiagram.numLegs, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
        intro w hw
        obtain ⟨l, hl⟩ := hf y _ ((mem_glueInto_legs (C := D.forgetColours) (D := C) (ψ σ) hφ.2
          (Sum.inr y) w).mp hw)
        obtain ⟨z, hz, hne⟩ := (Diagram.matching_eq_self_iff (ψ σ) w.1).mp w.2
        refine hne ⟨σ.symm l, Eq.trans (congrArg f (σ.apply_symm_apply l)) ?_⟩
        exact hl.trans (Sum.inr_injective
          ((inr_gluedLeg (C := D.forgetColours) (D := C) (ψ σ) w).trans hz))
      rw [dif_pos h0]
      exact TangleSpace.of_iso (k := k) (hE σ hσ hφ.2 h0)
    · rw [dif_neg hφ, map_zero, if_neg]
      rintro hm
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hm
      exact hφ ((hJ σ).mpr hσ)
  rw [Finset.sum_congr rfl fun φ _ => hterm φ, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Finset.card_image_of_injective _ hψ]

/-- The tripod with one leg of each of three labels, paired with three edges from the labels to
three colours, is the tripod at these colours with the same cyclic order at its vertex. -/
theorem gluingPairing_tripodEdges_strandTripod :
    gluingPairing k (plainKinds (Fin 3 ⊕ Fin 3)) (fun _ => Or.inl rfl)
        (TangleSpace.of k _ tripodEdges) (TangleSpace.of k _ (strandTripod (0 : Fin 3) 1 2))
      = TangleSpace.of k (plainKinds (Fin 3)) (strandTripod (0 : Fin 3) 1 2) := by
  refine (gluingPairing_eq_card_smul k (plainKinds (Fin 3 ⊕ Fin 3)) (fun _ => Or.inl rfl)
    (strandTripod (0 : Fin 3) 1 2) tripodEdges
    ⟨fun l : Fin 3 => (Sum.inr l : Fin 3 ⊕ Fin 3), fun _ _ e => Sum.inr_injective e⟩
    (fun y x hx => ⟨y, (List.mem_singleton.mp hx).symm⟩) {1} (fun σ => ?_)
    (strandTripod (0 : Fin 3) 1 2) (fun σ hσ h h0 => ?_)).trans
    ((congrArg (· • _) (Finset.card_singleton _)).trans (one_nsmul _))
  · constructor
    · intro hσ
      refine Finset.mem_singleton.mpr (Equiv.ext fun l => ?_)
      have hl : (Sum.inr (σ l) : Fin 3 ⊕ Fin 3) ∈ ([Sum.inr l] : List (Fin 3 ⊕ Fin 3)) :=
        hσ.1 l l ((by decide : ∀ l : Fin 3, l ∈ (if l = 0 then [0] else [] : List (Fin 3)) ++
          ((if l = 1 then [1] else []) ++ (if l = 2 then [2] else []))) l)
      exact Sum.inr_injective (List.mem_singleton.mp hl)
    · intro hσ
      rw [Finset.mem_singleton.mp hσ]
      refine ⟨fun y l hl => ?_, by decide⟩
      have e : l = y := (by decide : ∀ (y l : Fin 3), l ∈ (if y = 0 then [0] else [] :
        List (Fin 3)) ++ ((if y = 1 then [1] else []) ++ (if y = 2 then [2] else [])) → l = y)
        y l hl
      exact List.mem_singleton.mpr (congrArg Sum.inr e)
  · obtain rfl := Finset.mem_singleton.mp hσ
    refine iso_skeletonPart_glueInto _ _ tripodEdges _ h h0 _ (Equiv.sumEmpty Unit Empty).symm
      (fun i : Fin 3 => (Sum.inl i : Fin 3 ⊕ Fin 3)) Sum.inl_injective (fun i l => Sum.inr_ne_inl)
      (fun x => ?_) (by decide) (fun s => ?_)
    · rcases x with i | l
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl ⟨l, rfl⟩
    · refine SiteKind.SameLegs.of_eq _ ?_
      change ([Sum.inl s] : List (Fin 3 ⊕ Fin 3)) = ((if s = 0 then [0] else [] : List (Fin 3)) ++
        ((if s = 1 then [1] else []) ++ (if s = 2 then [2] else []))).map Sum.inl
      revert s
      decide

/-- The tripod obtained by gluing is not the tripod with the opposite cyclic order. -/
theorem gluingPairing_tripodEdges_strandTripod_ne_neg :
    gluingPairing ℚ (plainKinds (Fin 3 ⊕ Fin 3)) (fun _ => Or.inl rfl)
        (TangleSpace.of ℚ _ tripodEdges) (TangleSpace.of ℚ _ (strandTripod (0 : Fin 3) 1 2))
      ≠ - TangleSpace.of ℚ (plainKinds (Fin 3)) (strandTripod (0 : Fin 3) 1 2) := by
  rw [gluingPairing_tripodEdges_strandTripod]
  intro h
  have h1 := congrArg (TangleSpace.tripodCoeff ℚ) h
  rw [map_neg, TangleSpace.tripodCoeff_of_strandTripod] at h1
  norm_num at h1

/-- The joinings of two struts to the labelled legs of two edges and a labelled strut, given as
permutations of the four labelled legs: all but those that close a circle. -/
abbrev chainJoinings : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun σ =>
    openStrutPair.GlueAdmissible edgesAndLabelledStrut (σ.toEmbedding.trans chainLegs)

/-- An edge runs on through the glued struts: two edges from the interval and a labelled strut,
paired with two struts, give sixteen chords. Of the twenty-four ways of joining four legs to
four, eight close a circle; each of the others makes one chord out of five edges. -/
theorem gluingPairing_edgesAndLabelledStrut_openStrutPair :
    gluingPairing k intervalLabelKinds (fun y => Or.inr ⟨intervalLabelKinds_inr y, inferInstance⟩)
        (TangleSpace.of k _ edgesAndLabelledStrut) (TangleSpace.of k _ openStrutPair)
      = 16 • TangleSpace.of k _ strut := by
  refine (gluingPairing_eq_card_smul k intervalLabelKinds _ openStrutPair edgesAndLabelledStrut
    chainLegs (fun _ => (by decide : ∀ x : Fin 6, x ∈ ([1, 3, 4, 5] : List (Fin 6)) →
      ∃ l, chainLegs l = x)) chainJoinings (fun σ => ?_) strut (fun σ hσ h h0 => ?_)).trans
    (congrArg (· • TangleSpace.of k _ strut) (by decide +kernel : chainJoinings.card = 16))
  · refine Iff.trans ?_ (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ σ))).symm
    refine and_iff_right fun y l _ => ?_
    exact (by decide : ∀ i, chainLegs i ∈ ([1, 3, 4, 5] : List (Fin 6))) (σ l)
  · refine iso_skeletonPart_glueInto _ _ edgesAndLabelledStrut _ h h0 _
      (Equiv.equivOfIsEmpty Empty (Empty ⊕ Empty)) (![0, 2] : Fin 2 → Fin 6)
      (by decide : Function.Injective (![0, 2] : Fin 2 → Fin 6))
      ((by decide : ∀ (σ : Equiv.Perm (Fin 4)) i l,
        σ.toEmbedding.trans chainLegs l ≠ (![0, 2] : Fin 2 → Fin 6) i) σ)
      ((by decide : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 6),
        (∃ l, σ.toEmbedding.trans chainLegs l = x) ∨ ∃ i, (![0, 2] : Fin 2 → Fin 6) i = x) σ)
      ?_ fun _ => rfl
    rintro (⟨v, -⟩ | i)
    · exact v.elim
    · exact (by decide : ∀ σ ∈ chainJoinings, ∀ i : Fin 2,
        (openStrutPair.graph.sum edgesAndLabelledStrut.graph).glueEnd
            (Diagram.matching (σ.toEmbedding.trans chainLegs))
            (Sum.inr (Sum.inr ((![0, 2] : Fin 2 → Fin 6) i)))
          = Sum.inr (Sum.inr ((![0, 2] : Fin 2 → Fin 6) (Equiv.swap 0 1 i)))) σ hσ i

/-- Two edges from one colour to two labels, joined by a strut, give a strut of that colour: an
edge made of glued edges only is a component like any other. -/
theorem gluingPairing_plain_twoLabelEdges_bicolouredStrut :
    gluingPairing k (plainKinds (Unit ⊕ Bool)) (fun _ => Or.inl rfl)
        (TangleSpace.of k _ twoLabelEdges) (TangleSpace.of k _ bicolouredStrut)
      = TangleSpace.of k (plainKinds Unit) strut := by
  refine (gluingPairing_eq_length_smul_strut k _ _ bicolouredStrut twoLabelEdges rfl rfl
    [(strutInto 1 3 one_ne_three : bicolouredStrut.forgetColours.L ↪ twoLabelEdges.L)]
    (List.nodup_singleton _) (fun φ hp => ?_) (fun φ hφ => ?_) (fun φ hφ => ?_)).trans
    (one_nsmul _)
  · have h0 : φ (0 : Fin 2) ∈ ([1] : List (Fin 4)) :=
      hp true (0 : Fin 2) (by decide : (0 : Fin 2) ∈ ([0] : List (Fin 2)))
    have h1 : φ (1 : Fin 2) ∈ ([3] : List (Fin 4)) :=
      hp false (1 : Fin 2) (by decide : (1 : Fin 2) ∈ ([1] : List (Fin 2)))
    exact List.mem_singleton.mpr
      (eq_strutInto φ one_ne_three (List.mem_singleton.mp h0) (List.mem_singleton.mp h1))
  · rw [List.mem_singleton.mp hφ]
    exact ⟨(by decide : ∀ (y : Bool), ∀ l ∈ (fun b => if b then [0] else [1] :
          Bool → List (Fin 2)) y, Function.Embedding.embFinTwo one_ne_three l
        ∈ (Sum.elim (fun _ => [0, 2]) fun b => if b then [1] else [3] :
          Unit ⊕ Bool → List (Fin 4)) (Sum.inr y)),
      (glueAdmissible_strutInto_iff 1 3 one_ne_three).mpr (by decide)⟩
  · rw [List.mem_singleton.mp hφ]
    exact (by decide : ∀ (y : Bool) (l : Fin 4),
      l ∈ (Sum.elim (fun _ => [0, 2]) fun b => if b then [1] else [3] :
        Unit ⊕ Bool → List (Fin 4)) (Sum.inr y)
        → ∃ l' : Fin 2, Function.Embedding.embFinTwo one_ne_three l' = l)

/-- With a strut of the colour beside the two edges the result has two components, and it is
kept: each component has a leg, and no more is asked. -/
theorem gluingPairing_edgesAndColouredStrut_openBicolouredStrut :
    gluingPairing k (plainKinds (Unit ⊕ Bool)) (fun _ => Or.inl rfl)
        (TangleSpace.of k _ edgesAndColouredStrut) (TangleSpace.of k _ openBicolouredStrut)
      = TangleSpace.of k (plainKinds Unit) parallelChords := by
  refine (gluingPairing_eq_card_smul k (plainKinds (Unit ⊕ Bool)) _ openBicolouredStrut
    edgesAndColouredStrut colouredLegs
    (by decide : ∀ (y : Bool), ∀ x ∈ (Sum.elim (fun _ => [0, 2, 4, 5])
        fun b => if b then [1] else [3] : Unit ⊕ Bool → List (Fin 6)) (Sum.inr y),
      ∃ l : Fin 2, colouredLegs l = x)
    {1} (fun σ => ?_) parallelChords (fun σ hσ h h0 => ?_)).trans
    ((congrArg (· • _) (Finset.card_singleton _)).trans (one_nsmul _))
  · constructor
    · exact fun hσ => Finset.mem_singleton.mpr ((by decide : ∀ σ : Equiv.Perm (Fin 2),
        colouredLegs (σ 0) ∈ ([1] : List (Fin 6)) →
          σ = 1) σ (hσ.1 true (0 : Fin 2) (List.mem_singleton_self _)))
    · intro hσ
      rw [Finset.mem_singleton.mp hσ]
      exact ⟨(by decide : ∀ (y : Bool), ∀ l ∈ (fun b => if b then [0] else [1] :
            Bool → List (Fin 2)) y, colouredLegs l
          ∈ (Sum.elim (fun _ => [0, 2, 4, 5]) fun b => if b then [1] else [3] :
            Unit ⊕ Bool → List (Fin 6)) (Sum.inr y)),
        (by decide : openBicolouredStrut.forgetColours.GlueAdmissible edgesAndColouredStrut
          colouredLegs)⟩
  · obtain rfl := Finset.mem_singleton.mp hσ
    refine iso_skeletonPart_glueInto _ _ edgesAndColouredStrut _ h h0 _
      (Equiv.equivOfIsEmpty Empty (Empty ⊕ Empty)) (![0, 2, 4, 5] : Fin 4 → Fin 6)
      (by decide : Function.Injective (![0, 2, 4, 5] : Fin 4 → Fin 6))
      (by decide) (by decide : ∀ x : Fin 6, (∃ l : Fin 2, colouredLegs l = x) ∨
        ∃ i, (![0, 2, 4, 5] : Fin 4 → Fin 6) i = x) ?_ fun _ => SiteKind.SameLegs.of_eq _ rfl
    rintro (⟨v, -⟩ | i)
    · exact v.elim
    · exact (by decide : ∀ i : Fin 4, (openBicolouredStrut.graph.sum
            edgesAndColouredStrut.graph).glueEnd (Diagram.matching colouredLegs)
          (Sum.inr (Sum.inr ((![0, 2, 4, 5] : Fin 4 → Fin 6) i)))
        = Sum.inr (Sum.inr ((![0, 2, 4, 5] : Fin 4 → Fin 6)
            ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) i)))) i

/-- A component that keeps no leg on the skeleton gives zero: a tripod with three labelled legs
beside a chord, paired with a tripod, has equally many labelled legs, and every joining leaves
the chord and a component without legs. -/
theorem gluingPairing_chordAndLabelledTripod_openTripod :
    gluingPairing k intervalLabelKinds (fun y => Or.inr ⟨intervalLabelKinds_inr y, inferInstance⟩)
        (TangleSpace.of k _ chordAndLabelledTripod) (TangleSpace.of k _ openTripod) = 0 := by
  refine (gluingPairing_eq_card_smul k intervalLabelKinds _ openTripod chordAndLabelledTripod
    tripodLegs (fun _ => (by decide : ∀ x : Fin 5, x ∈ ([2, 3, 4] : List (Fin 5)) →
      ∃ l, tripodLegs l = x)) ∅ (fun σ => ?_) strut
    (fun _ hσ => absurd hσ (Finset.notMem_empty _))).trans
    ((congrArg (· • _) Finset.card_empty).trans (zero_nsmul _))
  refine ⟨fun hσ => absurd hσ.2 ?_, fun hσ => absurd hσ (Finset.notMem_empty _)⟩
  exact (by decide : ∀ σ : Equiv.Perm (Fin 3),
    ¬ openTripod.GlueAdmissible chordAndLabelledTripod (σ.toEmbedding.trans tripodLegs)) σ

/-- The joinings of the two one-coloured struts to the four labelled legs of alternating edges,
given as permutations: those that keep the labels. -/
abbrev alternatingJoinings : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun σ => ∀ l : Fin 4, ((σ l : Fin 4) : ℕ) / 2 = (l : ℕ) / 2

/-- The ends on the interval keep their order: four edges whose labels alternate along the
interval, paired with a strut for each label, give four times the crossing chords. -/
theorem gluingPairing_alternatingEdges_sameColourStruts :
    gluingPairing k (Sum.elim (fun _ : Unit => SiteKind.interval) fun _ : Bool => SiteKind.asterisk)
        (fun _ => Or.inl rfl)
        (TangleSpace.of k _ alternatingEdges) (TangleSpace.of k _ sameColourStruts)
      = 4 • TangleSpace.of k (fun _ : Unit => SiteKind.interval) crossedChords := by
  refine (gluingPairing_eq_card_smul k _ _ sameColourStruts alternatingEdges alternatingLegs
    (by decide : ∀ (y : Bool), ∀ x ∈ (Sum.elim (fun _ => [0, 2, 4, 6])
        fun b => if b then [1, 5] else [3, 7] : Unit ⊕ Bool → List (Fin 8)) (Sum.inr y),
      ∃ l, alternatingLegs l = x) alternatingJoinings (fun σ => ?_) crossedChords
    (fun σ hσ h h0 => ?_)).trans
    (congrArg (· • _) (by decide +kernel : alternatingJoinings.card = 4))
  · refine Iff.trans ?_ (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ σ))).symm
    refine ⟨fun hσ => (by decide : ∀ σ : Equiv.Perm (Fin 4), (∀ (y : Bool),
        ∀ l ∈ (fun b => if b then [0, 1] else [2, 3] : Bool → List (Fin 4)) y,
        alternatingLegs (σ l) ∈ (Sum.elim (fun _ => [0, 2, 4, 6])
          fun b => if b then [1, 5] else [3, 7] : Unit ⊕ Bool → List (Fin 8)) (Sum.inr y)) →
        ∀ l, ((σ l : Fin 4) : ℕ) / 2 = (l : ℕ) / 2) σ hσ.1, fun hσ => ⟨?_, ?_⟩⟩
    · exact (by decide : ∀ σ ∈ alternatingJoinings, ∀ (y : Bool),
        ∀ l ∈ (fun b => if b then [0, 1] else [2, 3] : Bool → List (Fin 4)) y,
        alternatingLegs (σ l) ∈ (Sum.elim (fun _ => [0, 2, 4, 6])
          fun b => if b then [1, 5] else [3, 7] : Unit ⊕ Bool → List (Fin 8)) (Sum.inr y))
        σ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩)
    · exact (by decide : ∀ σ ∈ alternatingJoinings,
        openStrutPair.GlueAdmissible alternatingEdges (σ.toEmbedding.trans alternatingLegs))
        σ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩)
  · refine iso_skeletonPart_glueInto _ _ alternatingEdges _ h h0 _
      (Equiv.equivOfIsEmpty Empty (Empty ⊕ Empty)) (![0, 2, 4, 6] : Fin 4 → Fin 8)
      (by decide : Function.Injective (![0, 2, 4, 6] : Fin 4 → Fin 8))
      ((by decide : ∀ (σ : Equiv.Perm (Fin 4)) i l,
        σ.toEmbedding.trans alternatingLegs l ≠ (![0, 2, 4, 6] : Fin 4 → Fin 8) i) σ)
      ((by decide : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 8),
        (∃ l, σ.toEmbedding.trans alternatingLegs l = x) ∨
          ∃ i, (![0, 2, 4, 6] : Fin 4 → Fin 8) i = x) σ)
      ?_ fun _ => rfl
    rintro (⟨v, -⟩ | i)
    · exact v.elim
    · exact (by decide : ∀ σ ∈ alternatingJoinings, ∀ i : Fin 4,
        (openStrutPair.graph.sum alternatingEdges.graph).glueEnd
            (Diagram.matching (σ.toEmbedding.trans alternatingLegs))
            (Sum.inr (Sum.inr ((![0, 2, 4, 6] : Fin 4 → Fin 8) i)))
          = Sum.inr (Sum.inr ((![0, 2, 4, 6] : Fin 4 → Fin 8)
              ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i)))) σ hσ i

/-- The alternating edges do not give chords side by side. -/
theorem gluingPairing_alternatingEdges_sameColourStruts_ne :
    gluingPairing ℚ (Sum.elim (fun _ : Unit => SiteKind.interval) fun _ : Bool => SiteKind.asterisk)
        (fun _ => Or.inl rfl)
        (TangleSpace.of ℚ _ alternatingEdges) (TangleSpace.of ℚ _ sameColourStruts)
      ≠ 4 • TangleSpace.of ℚ (fun _ : Unit => SiteKind.interval) parallelChords := by
  rw [gluingPairing_alternatingEdges_sameColourStruts]
  intro h
  have h' : (4 : ℚ) • TangleSpace.of ℚ (fun _ : Unit => SiteKind.interval) crossedChords
      = (4 : ℚ) • TangleSpace.of ℚ (fun _ : Unit => SiteKind.interval) parallelChords :=
    (Nat.cast_smul_eq_nsmul ℚ 4 _).trans (Eq.trans h (Nat.cast_smul_eq_nsmul ℚ 4 _).symm)
  exact of_line_crossedChords_ne ℚ (smul_right_injective _ (by norm_num) h')

end core

end GluingPairingSanity

end Jacobi
