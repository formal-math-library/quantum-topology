import Canon.AlgebraicTopology.EilenbergMacLane.KG1

universe u u_1

namespace EilenbergMacLaneOne.FormChecks

/-- helper; no printed notion. The type of the constructor `IsEilenbergMacLaneOne.mk`, built
from the text of the three fields. -/
abbrev MkType' : Prop :=
  ∀ {G : Type u_1} [Group G] {X : Type u} [TopologicalSpace X],
    PathConnectedSpace X → (∀ x : X, Nonempty (FundamentalGroup X x ≃* G)) →
      (∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X),
        IsCoveringMap p ∧ ContractibleSpace E) →
      IsEilenbergMacLaneOne G X

/-- helper; no printed notion. The type of the projection `pathConnectedSpace`, from the former
text of the field. -/
abbrev PathConnectedSpaceType' : Prop :=
  ∀ {G : Type u_1} [Group G] {X : Type u} [TopologicalSpace X],
    IsEilenbergMacLaneOne G X → PathConnectedSpace X

/-- helper; no printed notion. The projection `pathConnectedSpace` as the former structure
generated it: the first field of a proof of `IsEilenbergMacLaneOne G X`. -/
theorem pathConnectedSpace' : PathConnectedSpaceType'.{u, u_1} :=
  fun {_G} [_] {_X} [_] self => self.1

/-- helper; no printed notion. The type of the projection `nonempty_mulEquiv`, from the former
text of the field. -/
abbrev NonemptyMulEquivType' : Prop :=
  ∀ {G : Type u_1} [Group G] {X : Type u} [TopologicalSpace X],
    IsEilenbergMacLaneOne G X → ∀ x : X, Nonempty (FundamentalGroup X x ≃* G)

/-- helper; no printed notion. The type of the projection `exists_contractible_cover`
(the cover's total space in the universe `u` of `X`). -/
abbrev ExistsContractibleCoverType' : Prop :=
  ∀ {G : Type u_1} [Group G] {X : Type u} [TopologicalSpace X],
    IsEilenbergMacLaneOne G X →
      ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X), IsCoveringMap p ∧ ContractibleSpace E

example : type_of% @IsEilenbergMacLaneOne.{u, u_1} =
    ((G : Type u_1) → [Group G] → (X : Type u) → [TopologicalSpace X] → Prop) := rfl

example (G : Type u_1) [Group G] (X : Type u) [TopologicalSpace X] :
    IsEilenbergMacLaneOne.{u, u_1} G X = IsEilenbergMacLaneOne G X := rfl

example : type_of% @IsEilenbergMacLaneOne.mk.{u, u_1} = MkType'.{u, u_1} := rfl

example : @pathConnectedSpace'.{u, u_1} = @IsEilenbergMacLaneOne.pathConnectedSpace.{u, u_1} :=
  rfl

example : type_of% @pathConnectedSpace'.{u, u_1} =
    type_of% @IsEilenbergMacLaneOne.pathConnectedSpace.{u, u_1} := rfl

example : type_of% @IsEilenbergMacLaneOne.nonempty_mulEquiv.{u, u_1} =
    NonemptyMulEquivType'.{u, u_1} := rfl

example : type_of% @IsEilenbergMacLaneOne.exists_contractible_cover.{u, u_1} =
    ExistsContractibleCoverType'.{u, u_1} := rfl

section

variable (G : Type u) [Group G]

/-- helper; no printed notion. The points of the disjoint union
of the simplices of `EG`, an ordered tuple of elements of `G` and a point of the standard
simplex of that dimension. -/
abbrev Cells' : Type u :=
  Σ p : Σ n : ℕ, Fin (n + 1) → G, stdSimplex ℝ (Fin (p.1 + 1))

end

example : @Cells'.{u} = @EG.Cells.{u} := rfl

example : type_of% @Cells'.{u} = type_of% @EG.Cells.{u} := rfl

end EilenbergMacLaneOne.FormChecks
