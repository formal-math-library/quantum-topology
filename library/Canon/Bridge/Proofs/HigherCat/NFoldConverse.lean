import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# n-fold Segal spaces from the second definition to the first

A Segal space, or an n-fold Segal space, of the library `HigherCat` whose levels are Kan
complexes is one of the library `Canon.MultiSimplicialSpace`.

## Main results

* `HigherCat.Bridge.canon_isSegalSpace`
* `HigherCat.Bridge.canon_isNFoldSegalSpace`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- A homotopy pullback square of Kan complexes under the second definition is one under the first. -/
theorem canon_isHomotopyPullback {W X Y Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (w : a ≫ f = b ≫ g)
    (h : IsHomotopyPullback a b f g) : Canon.IsHomotopyPullback a b w := by
  refine (isWeakEquivalence_iff _).2 ?_
  have := isIso_fibreProductComparison f g
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_of_isIso (fibreProductComparison f g)) ?_
  rw [lift_fibreProductComparison a b w]
  exact h.isWeakEquivalence_lift

/-- A Segal space of the second definition is one of the first. -/
theorem canon_isSegalSpace {X : SimplicialObject SSet.{u}} (h : IsSegalSpace X) :
    Canon.SimplicialSpace.IsSegalSpace X := by
  have k : ∀ a, SSet.KanComplex (X.obj a) := fun a => h.1 a.unop.len
  refine ⟨k, fun m l => ?_⟩
  have hp := h.2 m l
  rw [← frontIncl_eq, ← backIncl_eq] at hp
  exact canon_isHomotopyPullback _ hp

/-- An n-fold Segal space of the second definition with Kan levels is one of the first. -/
theorem canon_isNFoldSegalSpace {n : ℕ} {X : NUpleSimplicialSpace.{u} n} (h : IsNFoldSegal X)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) : Canon.MultiSimplicialSpace.IsNFoldSegalSpace X := by
  refine ⟨⟨kX, fun i k => canon_isSegalSpace (h.1 i k)⟩, fun i M hM => ?_⟩
  have hz : ∀ j, ¬ j < i → Canon.MultiSimplicialSpace.zeroAbove i M j = ⦋0⦌ := fun j hj => by
    rw [Canon.MultiSimplicialSpace.zeroAbove]
    split_ifs with h'
    · rfl
    · rw [le_antisymm (not_lt.1 h') (not_lt.1 hj), hM]
  have e : (freezeFunctor i M).obj M = M := by
    funext j
    simp only [freezeFunctor, Functor.pi'_obj]
    split_ifs with h₁ h₂
    · rfl
    · exact (h₂ ▸ hM).symm
    · rfl
  have e' : (freezeFunctor i M).obj (zeroIndex n) = Canon.MultiSimplicialSpace.zeroAbove i M := by
    funext j
    by_cases hj : j < i
    · rw [Canon.MultiSimplicialSpace.zeroAbove, if_neg (not_lt.2 hj.le)]
      simp only [freezeFunctor, Functor.pi'_obj, if_pos hj]
      rfl
    · rw [hz j hj]
      simp only [freezeFunctor, Functor.pi'_obj, if_neg hj]
      split_ifs <;> rfl
  have hmap : Canon.MultiSimplicialSpace.toZeroAbove i M =
      eqToHom e.symm ≫ (freezeFunctor i M).map (toZero M) ≫ eqToHom e' := by
    funext j
    by_cases hj : j < i
    · have hL : (freezeFunctor i M).map (toZero M) j = eqToHom (by
          simp only [freezeFunctor, Functor.pi'_obj, if_pos hj]; rfl) := by
        have key : ∀ {F : (Fin n → SimplexCategory) ⥤ SimplexCategory}
            (_ : F = (Functor.const _).obj (M j)) (hh : F.obj M = F.obj (zeroIndex n)),
            F.map (toZero M) = eqToHom hh := by
          rintro F rfl hh
          rfl
        exact key (if_pos hj) _
      rw [Pi.comp_apply, Pi.comp_apply, hL, Functor.eqToHom_proj, Functor.eqToHom_proj,
        eqToHom_trans, eqToHom_trans, Canon.MultiSimplicialSpace.toZeroAbove,
        dif_neg (not_lt.2 hj.le)]
    · have := hz j hj
      generalize Canon.MultiSimplicialSpace.toZeroAbove i M j = a
      generalize (eqToHom e.symm ≫ (freezeFunctor i M).map (toZero M) ≫ eqToHom e') j = b
      revert a b
      rw [this]
      intro a b
      exact Subsingleton.elim _ _
  rw [isWeakEquivalence_iff, hmap, op_comp, op_comp, X.map_comp, X.map_comp]
  exact ((isWeakEquivalence_of_isIso _).comp (h.2 i M M)).comp (isWeakEquivalence_of_isIso _)

end HigherCat.Bridge
