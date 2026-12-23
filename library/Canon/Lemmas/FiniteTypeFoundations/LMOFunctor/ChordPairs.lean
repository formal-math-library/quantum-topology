import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.Bubble
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ZigzagProbe
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder

/-!
# Crossing chords minus chords side by side

On an interval this difference is, by two STU relations and antisymmetry, minus half the bubble.

## Main definitions

* `LMOExamples.bubbleDiagram`: the bubble on the interval, as it comes out of the two merges.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open StrandChord Jacobi

/-- The pairing `0—1, 2—3`. -/
abbrev sidePairing : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- The pairing `0—2, 1—3`. -/
abbrev crossPairing : Fin 4 → Fin 4 := ![2, 3, 0, 1]

theorem sidePairing_involutive : Function.Involutive sidePairing := by
  unfold Function.Involutive; decide

theorem crossPairing_involutive : Function.Involutive crossPairing := by
  unfold Function.Involutive; decide

/-- Four points on the interval, in their order, joined in pairs. -/
def fourPoints (τ : Fin 4 → Fin 4) (h : Function.Involutive τ) (h' : ∀ x, τ x ≠ x) :
    TangleDiagram (Fin 1) :=
  pairingFamily τ h h' (fun _ => [0, 1, 2, 3]) (fun _ => by decide)
    (fun s t hst => absurd (Subsingleton.elim s t) hst) (fun x => ⟨0, by revert x; decide⟩)

/-- Two chords one above the other, as four points. -/
abbrev sideDiagram : TangleDiagram (Fin 1) := fourPoints sidePairing sidePairing_involutive (by decide)

/-- Two crossing chords, as four points. -/
abbrev crossDiagram : TangleDiagram (Fin 1) :=
  fourPoints crossPairing crossPairing_involutive (by decide)

/-- Four points by height read as a chord diagram. -/
theorem of_chordTangle_fourPoints (κ : Fin 1 → SiteKind) (τ : Fin 4 → Fin 4)
    (h : Function.Involutive τ) (h' : ∀ x, τ x ≠ x) {T : Finset (Sym2 (Fin 1 × ℕ))}
    (hT : Raw.IsValid T) (hmem : ∀ a : Fin 4, s(((0 : Fin 1), (a : ℕ)), (0, (τ a : ℕ))) ∈ T)
    (hcov : ∀ z ∈ Raw.points T, ∃ a : Fin 4, ((0 : Fin 1), (a : ℕ)) = z) :
    TangleSpace.of ℚ κ (chordTangle (StrandChord.Diagram.ofRaw T)) =
      TangleSpace.of ℚ κ (fourPoints τ h h') := by
  have hinj : Function.Injective fun a : Fin 4 => ((0 : Fin 1), (a : ℕ)) :=
    fun a b e => Fin.ext (congrArg Prod.snd e)
  refine (TangleSpace.of_iso (k := ℚ) (chordTangle_ofRaw_iso h h' hinj hT hmem hcov κ)).trans ?_
  refine (TangleSpace.of_iso (k := ℚ) (κ := κ) (TangleDiagram.Iso.of_pair (D := placedTangle _ τ h h')
    (E := fourPoints τ h h') (Equiv.refl (Fin 0)) (Equiv.refl (Fin 4)) ?_ fun x => ?_)).symm
  · rintro (⟨v, -⟩ | (a : Fin 4))
    · exact v.elim0
    · rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    refine eq_of_increasing (key := fun a : Fin 4 => ((0 : Fin 1), (a : ℕ))) ?_ ?_ ?_
    · have hp : List.Pairwise (fun a b : Fin 4 => (a : ℕ) < (b : ℕ)) [0, 1, 2, 3] := by decide
      exact hp
    · refine List.pairwise_map.2 ?_
      exact (pairwise_sortByHeight hinj x).imp fun h => h
    · intro a
      refine ⟨fun _ => List.mem_map.2 ⟨a, (mem_sortByHeight _).2 (Subsingleton.elim _ _), rfl⟩,
        fun _ => ?_⟩
      exact (show ∀ b : Fin 4, b ∈ [0, 1, 2, 3] by decide) a

/-- A number read as a leg of the side diagram. -/
abbrev point (i : Fin 4) : sideDiagram.L := i

theorem point_one_ne_two : point 1 ≠ point 2 := show (1 : Fin 4) ≠ 2 by decide

/-- The first merge. -/
abbrev firstMerge : TangleDiagram (Fin 1) := sideDiagram.fuse (point 1) (point 2) point_one_ne_two

/-- The lower leg of the first merge. -/
abbrev lowLeg : firstMerge.L := ⟨point 0, show (0 : Fin 4) ≠ 2 by decide⟩

/-- The merged leg of the first merge. -/
abbrev midLeg : firstMerge.L := ⟨point 1, point_one_ne_two⟩

theorem lowLeg_ne_midLeg : lowLeg ≠ midLeg := fun h =>
  absurd (congrArg Subtype.val h) (show (0 : Fin 4) ≠ 1 by decide)

/-- The second merge: the bubble. -/
abbrev bubbleDiagram : TangleDiagram (Fin 1) := firstMerge.fuse lowLeg midLeg lowLeg_ne_midLeg

theorem card_bubbleDiagram : Fintype.card bubbleDiagram.V = 2 := rfl

/-- **Crossing minus side by side is minus half the bubble.** -/
theorem two_smul_crossMinusSide :
    (2 : ℚ) • chordsToJacobi ℚ (fun _ : Fin 1 => false) crossMinusSide.1 =
      -TangleSpace.of ℚ _ bubbleDiagram := by
  set κ : Fin 1 → SiteKind := skeletonKinds fun _ : Fin 1 => false with hκ
  have hi : ∀ x, κ x = SiteKind.interval ∨ κ x = SiteKind.circle := fun x => Or.inl rfl
  have hc : TangleSpace.of ℚ κ (chordTangle crossPair) = TangleSpace.of ℚ κ crossDiagram :=
    of_chordTangle_fourPoints κ _ _ _ (by decide) (by decide) (by decide)
  have hs : TangleSpace.of ℚ κ (chordTangle sidePair) = TangleSpace.of ℚ κ sideDiagram :=
    of_chordTangle_fourPoints κ _ _ _ (by decide) (by decide) (by decide)
  have h1 := TangleSpace.of_stu (k := ℚ) (κ := κ) sideDiagram (s := (0 : Fin 1))
    (l₁ := [point 0]) (l₂ := [point 3]) (p := point 1) (q := point 2)
    point_one_ne_two (hi 0) rfl
  have hswap : TangleSpace.of ℚ κ (sideDiagram.permLegs (Equiv.swap (point 1) (point 2))) =
      TangleSpace.of ℚ κ crossDiagram := by
    refine (TangleSpace.of_iso (k := ℚ) (κ := κ) (TangleDiagram.Iso.of_pair
      (D := sideDiagram.permLegs (Equiv.swap (point 1) (point 2))) (E := crossDiagram)
      (Equiv.refl (Fin 0)) (Equiv.swap (point 1) (point 2)) ?_ fun x => SiteKind.SameLegs.of_eq _ ?_)).symm
    · rintro (⟨v, -⟩ | (a : Fin 4))
      · exact v.elim0
      · revert a; decide
    · rfl
  have h2 := TangleSpace.of_stu (k := ℚ) (κ := κ) firstMerge (s := (0 : Fin 1))
    (l₁ := []) (l₂ := [(⟨point 3, show (3 : Fin 4) ≠ 2 by decide⟩ : firstMerge.L)]) (p := lowLeg) (q := midLeg)
    lowLeg_ne_midLeg (hi 0) rfl
  have has : TangleSpace.of ℚ κ (firstMerge.permLegs (Equiv.swap lowLeg midLeg)) =
      -TangleSpace.of ℚ κ firstMerge := by
    rw [← TangleSpace.of_swapSlots (k := ℚ) (κ := κ) firstMerge none
      (show (0 : Fin 3) ≠ 2 by decide)]
    refine (TangleSpace.of_iso (k := ℚ) (κ := κ) (TangleDiagram.Iso.of_pair
      (D := firstMerge.permLegs (Equiv.swap lowLeg midLeg)) (E := firstMerge.swapSlots none 0 2)
      (Equiv.refl _) (Equiv.swap lowLeg midLeg) ?_ fun x => SiteKind.SameLegs.of_eq _ ?_)).symm
    · decide
    · rfl
  simp only [crossMinusSide, map_sub, chordsToJacobi_of]
  rw [← hκ, hc, hs, ← hswap, h2, has, h1]
  module

/-- The bubble diagram is the bubble. -/
theorem of_bubbleDiagram :
    DiagramSpace.of ℚ bubbleDiagram.graph bubbleDiagram.site =
      DiagramSpace.of ℚ bubble fun _ : Fin 2 => (0 : Fin 1) := by
  let f : bubbleDiagram.V ≃ Fin 2 :=
    { toFun := fun o => Option.elim o 1 fun _ => 0
      invFun := ![some none, none]
      left_inv := fun o => by
        rcases o with _ | (_ | o)
        · rfl
        · rfl
        · exact Fin.elim0 o
      right_inv := fun i => by fin_cases i <;> rfl }
  let g : bubbleDiagram.L ≃ Fin 2 :=
    { toFun := fun l => if l.1 = lowLeg then 0 else 1
      invFun := ![⟨lowLeg, lowLeg_ne_midLeg⟩, ⟨⟨point 3, show (3 : Fin 4) ≠ 2 by decide⟩,
        fun h => absurd (congrArg Subtype.val h) (show (3 : Fin 4) ≠ 1 by decide)⟩]
      left_inv := by unfold Function.LeftInverse; decide
      right_inv := by unfold Function.RightInverse Function.LeftInverse; decide }
  rw [← DiagramSpace.of_map bubbleDiagram.graph f g bubbleDiagram.site (fun _ : Fin 2 => (0 : Fin 1))
    fun l => Subsingleton.elim _ _]
  refine congrArg (fun G => DiagramSpace.of ℚ G _) (Jacobi.Diagram.ext fun z => ?_)
  revert z
  decide

end FiniteTypeFoundations.LMOExamples

end
