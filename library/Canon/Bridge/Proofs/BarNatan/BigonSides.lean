import Canon.Bridge.Proofs.BarNatan.MoveTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Circles

/-!
# The sides of the bigon of a second move

The ends of the two sides of the bigon of a second Reidemeister move are the slots inside it.
When such a move is drawn over a set, the points that follow the free circles are off them.

## Main definitions

* `Canon.LinkHomology.DressedStep.HasOuterPoints`.

## Main results

* `Canon.LinkHomology.ReidemeisterTwoData.isNewSide_iff`;
* `Canon.LinkHomology.DressedStep.hasOuterPoints_of_isSweptOut`.
-/

noncomputable section

namespace Canon.LinkHomology

open UnorientedDiagram BarNatan

variable {D D' : LinkDiagram}

namespace ReidemeisterTwoData

variable (M : ReidemeisterTwoData D D')

/-- The edge of a slot inside the bigon leads to such a slot. -/
theorem exists_isInner_edge {y : Fin D'.numCrossings × Fin 4} (h : M.IsInner y) :
    M.IsInner (D'.edge y) := by
  rcases h with rfl | rfl | rfl | rfl
  exacts [by simp [M.edge_s, IsInner], by simp [M.edge_s_add_three, IsInner],
    by simp [M.edge_t, IsInner], by simp [M.edge_t_add_one, IsInner]]

/-- The ends of the sides are the slots of the bigon. -/
theorem isNewSide_iff (y : Fin D'.numCrossings × Fin 4) :
    (ReidemeisterMove.two M).IsNewSide y ↔ M.IsInner y := by
  simp only [ReidemeisterMove.IsNewSide, ReidemeisterMove.newSides, List.mem_cons,
    List.not_mem_nil, or_false, IsInner]
  constructor
  · rintro ((h | h) | (h | h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (by rw [← D'.edge_edge y, h, M.edge_s])))
    · exact .inr (.inr (.inr (by rw [← D'.edge_edge y, h, M.edge_s_add_three])))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [.inl (.inl rfl), .inl (.inr rfl), .inr (.inl M.edge_t), .inr (.inr M.edge_t_add_one)]

end ReidemeisterTwoData

/-- In a second move drawn over a set the points on the free circles are off the bigon. -/
theorem not_isNewSide_of_isDrawnOver {L L' : Link} {V : D.Drawing L} {V' : D'.Drawing L'}
    {U : Set (ℝ × ℝ)} {M : ReidemeisterTwoData D D'}
    (h : (ReidemeisterMove.two M).IsDrawnOver V V' U) (k : Fin D.numFreeCircles)
    (x : Fin D'.numCrossings × Fin 4) (hk : M.freeCircle k = .inl x) :
    ¬ (ReidemeisterMove.two M).IsNewSide x := fun hx => by
  obtain ⟨⟨-, -, -, hcirc, -⟩, -, hnew, -, -⟩ :=
    (ReidemeisterMove.isDrawnOver_iff_footprint _).1 h
  obtain ⟨p, p', -, hp', hU, he⟩ := hcirc k
  change V'.LiesOn (M.freeCircle k) p' at hp'
  rw [hk] at hp'
  exact ReidemeisterMove.shadow_notMem_of_curve_eq he hU (hnew x hx p' hp')

/-- In a dressed second move the points that follow the free circles are off the bigon. -/
def DressedStep.HasOuterPoints (μ : DressedStep D D') : Prop :=
  match μ.step with
  | .move (.two M) | .unmove (.two M) =>
    ∀ k x, M.freeCircle k = .inl x → ¬ (ReidemeisterMove.two M).IsNewSide x
  | _ => True

/-- A reading swept out over a disc has its points on the free circles off the bigon. -/
theorem DressedStep.hasOuterPoints_of_isSweptOut {D D' : LinkDiagram} {L L' L₀ L₁ : Link}
    {T : LinkCobordism L₀ L₁} {a b : ℝ} (ν : DressedStep D D') {V : ν.source.Drawing L}
    {V' : ν.target.Drawing L'} (hw : ν.step.IsSweptOut T a b V V') : ν.HasOuterPoints := by
  obtain ⟨E, E', pre, step, post⟩ := ν
  cases step with
  | move m =>
    cases m with
    | two M =>
      obtain ⟨_, _, -, hd⟩ := hw
      exact fun k x hk => not_isNewSide_of_isDrawnOver hd k x hk
    | _ => trivial
  | unmove m =>
    cases m with
    | two M =>
      obtain ⟨_, _, -, hd⟩ := hw
      exact fun k x hk => not_isNewSide_of_isDrawnOver hd k x hk
    | _ => trivial
  | _ => trivial

end Canon.LinkHomology

end
