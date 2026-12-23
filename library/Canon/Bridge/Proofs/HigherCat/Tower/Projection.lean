import Canon.Bridge.Proofs.HigherCat.Tower.Interleaved
import Canon.HigherCat.LevelwiseHolim

/-!
# Projections of homotopy limits of towers

Every projection of the homotopy limit of a tower of weak equivalences is a weak equivalence: the
projection to a stage followed by a map of the tower is homotopic to the projection to the later
stage.

## Main results

* `HigherCat.Bridge.homotopyClass_evalAt_map`: evaluation along an arrow of the shape.
* `HigherCat.Bridge.isWeakEquivalence_evalAt_of_transitions` and its level form
  `HigherCat.Bridge.isWeakEquivalence_levelwiseHolim_π`, whose transitions are asked from the
  stage `1` on only.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace HigherCat.Bridge

/-- Evaluation commutes with restriction along a functor of shapes. -/
theorem reindex_evalAt {E J : Type} [SmallCategory E] [SmallCategory J] (Φ : E ⥤ J)
    (X : J ⥤ SSet.{u}) (d : E) :
    coherentNat.reindex Φ (𝟙_ (J ⥤ SSet.{u})) X ≫ coherentNat.evalAt d PUnit.unit =
      coherentNat.evalAt (Φ.obj d) PUnit.unit := by
  ext Δ φ
  have e : ComposableArrows.mk₀ d ⋙ Φ = ComposableArrows.mk₀ (Φ.obj d) :=
    ComposableArrows.ext₀ rfl
  have key : ∀ σ τ : ComposableArrows J 0, σ = τ →
      (CartesianMonoidalCategory.lift
          (SSet.const (X := SSet.stdSimplex.obj Δ.unop)
            (PUnit.unit : ((𝟙_ (J ⥤ SSet.{u})).obj σ.left) _⦋0⦌))
          (CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) ≫
        φ.1 0 σ) ≍
      (CartesianMonoidalCategory.lift
          (SSet.const (X := SSet.stdSimplex.obj Δ.unop)
            (PUnit.unit : ((𝟙_ (J ⥤ SSet.{u})).obj τ.left) _⦋0⦌))
          (CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) ≫
        φ.1 0 τ) := by
    rintro σ _ rfl
    rfl
  exact congrArg SSet.yonedaEquiv (eq_of_heq (key _ _ e))

/-- Evaluation at the source of an arrow followed by the arrow is homotopic to evaluation at its
target. -/
theorem homotopyClass_evalAt_map {J : Type} [SmallCategory J] (X : J ⥤ SSet.{u}) {i j : J}
    (f : i ⟶ j) :
    HomotopyClass.mk (coherentNat.evalAt (F := 𝟙_ (J ⥤ SSet.{u})) (G := X) i PUnit.unit ≫
        X.map f) =
      HomotopyClass.mk (coherentNat.evalAt (F := 𝟙_ (J ⥤ SSet.{u})) (G := X) j PUnit.unit) := by
  have h := HomotopyClass.mk_comp_congr_left
    (coherentNat.homotopyClass_prism
      (arrowFunctor ((Functor.const (Discrete PUnit.{1})).map f)) (𝟙_ (J ⥤ SSet.{u})) X)
    (coherentNat.evalAt (⟨⟨⟩⟩ : Discrete PUnit.{1}) PUnit.unit)
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg HomotopyClass.mk ?_
    rw [Category.assoc, coherentNat.postcomp_evalAt, ← Category.assoc]
    refine congrArg₂ (· ≫ ·)
      (reindex_evalAt (prismEnd (arrowFunctor ((Functor.const (Discrete PUnit.{1})).map f)) 0)
        X ⟨⟨⟩⟩).symm (congrArg X.map ?_)
    exact (Category.comp_id f).symm
  · refine congrArg HomotopyClass.mk ?_
    refine Eq.trans ?_ (reindex_evalAt _ X _)
    ext Δ φ
    rfl

/-- Every projection of the homotopy limit of a tower of weak equivalences is one. -/
theorem isWeakEquivalence_evalAt_of_transitions {P : ℕᵒᵖ ⥤ SSet.{u}}
    (hP : ∀ j, SSet.KanComplex (P.obj j)) (hw : ∀ m, IsWeakEquivalence (transition P m)) (m : ℕ) :
    IsWeakEquivalence
      (coherentNat.evalAt (F := 𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) (G := P) (op m) PUnit.unit) := by
  induction m with
  | zero => exact isWeakEquivalence_π_of_transitions hP hw
  | succ m ih =>
    exact (hw m).of_comp_right (ih.of_homotopyClass_eq (homotopyClass_evalAt_map P _).symm)

/-- Restriction of the homotopy limit of a tower along the successor is a weak equivalence: the
transitions give an inverse up to homotopy. -/
theorem isWeakEquivalence_towerRestrict (P : ℕᵒᵖ ⥤ SSet.{u}) :
    IsWeakEquivalence (towerRestrict P) := by
  refine isWeakEquivalence_of_homotopyInverse _ (coherentNat.postcomp _ (shiftMap P))
    (homotopyClass_towerRestrict_postcomp P) ?_
  rw [postcomp_towerRestrict]
  have e : Functor.whiskerLeft succFunctor.op (shiftMap P) = shiftMap (succFunctor.op ⋙ P) :=
    NatTrans.ext (funext fun _ => congrArg P.map (Subsingleton.elim _ _))
  rw [e]
  exact homotopyClass_towerRestrict_postcomp _

/-- The projection to the stage `1` of the levelwise homotopy limit of a tower is a weak
equivalence when the transitions above that stage are. -/
theorem isWeakEquivalence_levelwiseHolim_π {n : ℕ} (X : ℕᵒᵖ ⥤ NUpleSimplicialSpace.{u} n)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (hX : ∀ j, SSet.KanComplex ((X.obj j).obj K))
    (hw : ∀ m : ℕ, IsWeakEquivalence ((X.map (homOfLE (Nat.le_succ (m + 1))).op).app K)) :
    IsWeakEquivalence ((levelwiseHolim.π X (op 1)).app K) := by
  let P : ℕᵒᵖ ⥤ SSet.{u} := X ⋙ (evaluation _ _).obj K
  refine (congrArg IsWeakEquivalence (reindex_evalAt succFunctor.op P (op 0))).mp ?_
  exact (isWeakEquivalence_towerRestrict P).comp
    (isWeakEquivalence_evalAt_of_transitions (P := succFunctor.op ⋙ P) (fun _ => hX _) hw 0)

end HigherCat.Bridge
