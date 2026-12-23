import Canon.Bridge.Proofs.ShadowStateSum.Rows.JointVectors

/-!
# The vectors at consecutive steps

The legs at a bundle are those at the next one, in the same order at a theta and with two
exchanged at a cross.  So a member of the basis at the next bundle, moved or transposed, is the
member with the same index at the bundle.

## Main results

* `Canon.ShadowRow.recast_stepBasis`, `Canon.ShadowRow.swapLast_stepBasis`,
  `Canon.ShadowRow.swapFirst_stepBasis`: consecutive bases.
-/

noncomputable section

open CategoryTheory MonoidalCategory Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

open TensorCat (multiplicitySpace swapFirst swapLast)

universe w v u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)

theorem stateAt_eq_apply (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    stateAt ε F g.1.1 g.1.2 j =
      ((germSteps ε F g.1.1 g.1.2).get j).apply (stateAt ε F g.1.1 g.1.2 (j + 1)) :=
  stateFrom_eq_apply _ _ j

/-- At a theta or where a sector goes in the legs keep their order. -/
theorem stepListing_of_ne_cross (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length)
    (h : ∀ high, (germSteps ε F g.1.1 g.1.2).get j ≠ .cross high) :
    stepListing ε F g (j + 1) = stepListing ε F g j := by
  unfold stepListing
  rw [stateAt_eq_apply ε F g j]
  cases e : (germSteps ε F g.1.1 g.1.2).get j with
  | theta => rfl
  | cross high => exact absurd e (h high)
  | mid => rfl

/-- A cross exchanges two legs. -/
theorem stepListing_of_cross (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length)
    {high : Bool} (h : (germSteps ε F g.1.1 g.1.2).get j = .cross high) :
    stepListing ε F g (j + 1) =
      cond high ![stepListing ε F g j 1, stepListing ε F g j 0, stepListing ε F g j 2]
        ![stepListing ε F g j 0, stepListing ε F g j 2, stepListing ε F g j 1] := by
  unfold stepListing
  rw [stateAt_eq_apply ε F g j, h]
  funext i
  cases high <;> fin_cases i <;> simp [GermStep.apply, Equiv.swap_apply_def]

open Classical in
/-- The listing at a core. -/
theorem stepListing_zero (g : Germ T) :
    stepListing ε F g 0 =
      F.side g.1.1 g.1.2 ∘ (if IsTurnedGerm F g.1.1 g.1.2 then ![1, 2, 0] else id) := by
  obtain ⟨ho, -⟩ := stateFrom_zero (decide (IsTurnedGerm F g.1.1 g.1.2))
    (fun i ↦ decide (HasSector ε F g.1.1 g.1.2 i)) (bijective_edgeOrder F g)
  simp only [stepListing, stateAt, germSteps, ho]
  by_cases h : IsTurnedGerm F g.1.1 g.1.2 <;> simp [h]

/-- The listing at an edge. -/
theorem stepListing_length (g : Germ T) :
    stepListing ε F g (germSteps ε F g.1.1 g.1.2).length =
      F.side g.1.1 g.1.2 ∘ edgeOrder F g.1.1 g.1.2 := by
  simp only [stepListing, stateAt, stateFrom_length]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [TensorCat.IsFusion k C] {r : SimpleClass C → k}
  (hθ : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C))
  (htw : ∀ a : SimpleClass C,
    (twistIso : 𝟭 C ≅ 𝟭 C).hom.app a.rep = r a ^ 2 • 𝟙 a.rep)
  (hr : ∀ a, r a ≠ 0) (col : Finset E → SimpleClass C)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RibbonCategory C] [TensorCat.IsFusion k C] in
/-- A vector relisted and moved to the same legs. -/
theorem recast_relist (leg : E → SimpleClass C × Bool) {p q q' : Fin 3 → E} (h : q = q')
    (f : multiplicitySpace colourObj (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    (recast colourObj (relist k colourObj r leg p q f) :
        multiplicitySpace colourObj (leg (q' 0)) (leg (q' 1)) (leg (q' 2))) =
      relist k colourObj r leg p q' f := by
  subst h
  exact recast_self colourObj _

/-- A member of a basis at a bundle in the listing of another. -/
theorem recast_stepBasis (g : Germ T) {i j : ℕ} (hi : i ≤ (germSteps ε F g.1.1 g.1.2).length)
    (hj : j ≤ (germSteps ε F g.1.1 g.1.2).length)
    (h : stepListing ε F g i = stepListing ε F g j) (l : EdgeIndex ε F k col (germEdge F g)) :
    recast colourObj (stepBasis ε F hθ htw hr col g i hi l) =
      stepBasis ε F hθ htw hr col g j hj l := by
  rw [stepBasis_apply, stepBasis_apply]
  exact recast_relist _ h _

/-- The last two legs exchanged. -/
theorem swapLast_stepBasis (g : Germ T) {i j : ℕ} (hi : i ≤ (germSteps ε F g.1.1 g.1.2).length)
    (hj : j ≤ (germSteps ε F g.1.1 g.1.2).length)
    (h : stepListing ε F g i =
      ![stepListing ε F g j 0, stepListing ε F g j 2, stepListing ε F g j 1])
    (l : EdgeIndex ε F k col (germEdge F g)) :
    swapLast k colourObj r
        (recast colourObj (stepBasis ε F hθ htw hr col g i hi l) :
          multiplicitySpace colourObj (germLeg ε col g.1.1 g.1.2 (stepListing ε F g j 0))
            (germLeg ε col g.1.1 g.1.2 (stepListing ε F g j 2))
            (germLeg ε col g.1.1 g.1.2 (stepListing ε F g j 1))) =
      stepBasis ε F hθ htw hr col g j hj l := by
  rw [stepBasis_apply, stepBasis_apply]
  refine (congrArg (swapLast k colourObj r) (recast_relist _ h _)).trans ?_
  refine (congrArg (swapLast k colourObj r) (relist_swapLast hθ htw hr _ (F.side_spec _ _ g.2).1
    (injective_stepListing ε F g hj)
    (fun m => (range_stepListing ε F g hj) ▸ ⟨m, rfl⟩) _)).trans ?_
  exact TensorCat.Shadow.swapLast_swapLast (V := colourObj) (r := r) hθ htw hr _

/-- The first two legs exchanged. -/
theorem swapFirst_stepBasis (g : Germ T) {i j : ℕ} (hi : i ≤ (germSteps ε F g.1.1 g.1.2).length)
    (hj : j ≤ (germSteps ε F g.1.1 g.1.2).length)
    (h : stepListing ε F g i =
      ![stepListing ε F g j 1, stepListing ε F g j 0, stepListing ε F g j 2])
    (l : EdgeIndex ε F k col (germEdge F g)) :
    swapFirst k colourObj r
        (recast colourObj (stepBasis ε F hθ htw hr col g i hi l) :
          multiplicitySpace colourObj (germLeg ε col g.1.1 g.1.2 (stepListing ε F g j 1))
            (germLeg ε col g.1.1 g.1.2 (stepListing ε F g j 0))
            (germLeg ε col g.1.1 g.1.2 (stepListing ε F g j 2))) =
      stepBasis ε F hθ htw hr col g j hj l := by
  rw [stepBasis_apply, stepBasis_apply]
  refine (congrArg (swapFirst k colourObj r) (recast_relist _ h _)).trans ?_
  refine (congrArg (swapFirst k colourObj r) (relist_swapFirst hθ htw hr _ (F.side_spec _ _ g.2).1
    (injective_stepListing ε F g hj)
    (fun m => (range_stepListing ε F g hj) ▸ ⟨m, rfl⟩) _)).trans ?_
  exact TensorCat.Shadow.swapFirst_swapFirst (V := colourObj) (r := r) hθ htw hr _

end Canon.ShadowRow

end
