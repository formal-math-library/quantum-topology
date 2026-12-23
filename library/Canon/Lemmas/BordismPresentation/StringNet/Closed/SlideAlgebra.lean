import Canon.Lemmas.BordismPresentation.StringNet.Closed.Resolution
import Canon.Lemmas.StringNet.ThetaRotation

/-!
# The loop slides over a strand: the dual bases

Dual bases of the vertices that join two strands into one give, unbent, dual bases for the values
closed along all their legs.  That pairing does not see which of the three legs was the single
one, so a bilinear function of the two values has one sum over the dual bases of the resolution
of either pair of neighbouring strands.

## Main results

* `BordismPresentation.StringNets.isDualPair_unbend`: dual bases for the closed pairing.
* `BordismPresentation.StringNets.sum_resolution_eq`: the two resolutions give one sum.
-/

open _root_.BordismPresentation.StringNet (lineObj opposite castLine)

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorNetwork StateSum

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

/-- Bending as a linear map. -/
def bendLinear (Z : List (C × Bool)) {Z' : List (C × Bool)} (e : Z' = revFlip opposite Z) :
    (𝟙_ C ⟶ lineObj Z') →ₗ[k] (lineObj Z ⟶ 𝟙_ C) where
  toFun b := linePairing.bend Z (e.trans (List.append_nil _).symm) b
  map_add' := linePairing.bend_add Z _
  map_smul' := linePairing.bend_smul Z _

/-- The scalar of two values on opposite words closed along all their legs. -/
noncomputable def closedPairing (Z : List (C × Bool)) {Z' : List (C × Bool)}
    (e : Z' = revFlip opposite Z) :
    (𝟙_ C ⟶ lineObj Z) →ₗ[k] (𝟙_ C ⟶ lineObj Z') →ₗ[k] k :=
  (tracePairing (scalarTraceForm k) (𝟙_ C) (lineObj Z)).compl₂ (bendLinear k Z e)

/-- The closed pairing is the scalar of the closed composite. -/
theorem closedPairing_apply (hC : IsFusion k C) (Z : List (C × Bool)) {Z' : List (C × Bool)}
    (e : Z' = revFlip opposite Z) (a : 𝟙_ C ⟶ lineObj Z) (b : 𝟙_ C ⟶ lineObj Z') :
    closedPairing k Z e a b =
      PivotalCategoryB.scalarTrace k (linePairing.closed e a b : 𝟙_ C ⟶ 𝟙_ C) :=
  scalarTraceForm_apply k hC.unit_end _

/-- **Dual bases for the closed pairing**: dual bases of the morphisms between a leg and a word
give, unbent, dual bases of the values on the word next to the opposite leg and its opposite. -/
theorem isDualPair_unbend (hC : IsFusion k C) (a : C × Bool) (X : List (C × Bool))
    {ι : Type*} [Fintype ι] (f : ι → (lineObj X ⟶ lineObj [a]))
    (g : ι → (lineObj [a] ⟶ lineObj X))
    (hfg : IsDualPair (tracePairing (scalarTraceForm k) (lineObj [a]) (lineObj X)) g f)
    (e : revFlip opposite X ++ [a] = revFlip opposite (revFlip opposite [a] ++ X)) :
    IsDualPair (closedPairing k (revFlip opposite [a] ++ X) e)
      (fun t => linePairing.unbend (g t)) (fun t => linePairing.unbend (f t)) := by
  have hsymm := _root_.StringNet.isDualPair_tracePairing_symm k hfg
  let Φ : (lineObj X ⟶ lineObj [a]) →ₗ[k] (𝟙_ C ⟶ lineObj (revFlip opposite X ++ [a])) :=
    { toFun := linePairing.unbend
      map_add' := linePairing.unbend_add
      map_smul' := fun r x => linePairing.unbend_smul r x }
  let Ψ : (lineObj [a] ⟶ lineObj X) →ₗ[k] (𝟙_ C ⟶ lineObj (revFlip opposite [a] ++ X)) :=
    { toFun := linePairing.unbend
      map_add' := linePairing.unbend_add
      map_smul' := fun r x => linePairing.unbend_smul r x }
  refine hsymm.map_flip Φ Ψ (fun y => ?_) (fun y => ?_) fun x y => ?_
  · exact ⟨linePairing.bend X rfl y, (linePairing.unbend_bend _ _).trans (Category.comp_id y)⟩
  · exact ⟨linePairing.bend [a] rfl y, (linePairing.unbend_bend _ _).trans (Category.comp_id y)⟩
  · rw [closedPairing_apply k hC, tracePairing_apply, scalarTraceForm_apply k hC.unit_end,
      PivotalCategoryB.scalarTrace_comp_comm]
    refine Eq.trans ?_ (endScalar_wordTrace_singleton k a (y ≫ x))
    rw [PivotalCategoryB.scalarTrace, PivotalCategoryB.leftTrace_unit, PivotalCategoryB.dim_unit,
      Category.id_comp]
    exact congrArg (endScalar k) (linePairing.closed_unbend y x e)

/-- **The two resolutions give one sum**: a bilinear function of the values of the two vertices
of a window has the same sum over dual bases of the resolution of the strand on the right next
to the loop and over those of the resolution of the strand on the left next to it. -/
theorem sum_resolution_eq (hC : IsFusion k C) (a : C × Bool) (i r : C) {N : Type*}
    [AddCommGroup N] [Module k N]
    (F : (𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]) →ₗ[k]
      (𝟙_ C ⟶ lineObj [(i, false), opposite a, (r, true)]) →ₗ[k] N)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → (lineObj [a, (i, true)] ⟶ lineObj [(r, true)]))
    (g : ι → (lineObj [(r, true)] ⟶ lineObj [a, (i, true)]))
    (hfg : IsDualPair (tracePairing (scalarTraceForm k) (lineObj [(r, true)])
      (lineObj [a, (i, true)])) g f)
    (f' : κ → (lineObj [opposite a, (r, true)] ⟶ lineObj [(i, true)]))
    (g' : κ → (lineObj [(i, true)] ⟶ lineObj [opposite a, (r, true)]))
    (hfg' : IsDualPair (tracePairing (scalarTraceForm k) (lineObj [(i, true)])
      (lineObj [opposite a, (r, true)])) g' f') :
    ∑ t, F (linePairing.unbend (g t))
        (linePairing.unbend (f t) ≫ castLine (by simp [revFlip, opposite])) =
      ∑ t, F (linePairing.unbend (f' t) ≫ castLine (by simp [revFlip, opposite]))
        (linePairing.unbend (g' t)) := by
  obtain ⟨A, _ | _⟩ := a
  all_goals
    have h₁ := isDualPair_unbend k hC (r, true) _ f g hfg rfl
    have h₂ := isDualPair_unbend k hC (i, true) _ f' g' hfg' rfl
    refine (Finset.sum_congr rfl fun t _ => congrArg (F _) (Category.comp_id _)).trans
      (Eq.trans ?_ (Finset.sum_congr rfl fun t _ =>
        congrArg (fun z => F z _) (Category.comp_id _).symm))
    refine _root_.StringNet.sum_apply_eq_of_isDualPair k h₁
      (h₂.map_flip LinearMap.id LinearMap.id Function.surjective_id Function.surjective_id
        fun x y => ?_) F
    exact (closedPairing_apply k hC _ _ _ _).trans ((congrArg (PivotalCategoryB.scalarTrace k)
      (LetterPairing.closed_comm linePairing_isCyclic _ _ _ _)).trans
      (closedPairing_apply k hC _ _ _ _).symm)

end BordismPresentation.StringNets
