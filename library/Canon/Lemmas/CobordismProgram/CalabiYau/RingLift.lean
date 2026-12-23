import Canon.Lemmas.CobordismProgram.CalabiYau.RingCounit
import Canon.Lemmas.CobordismProgram.CalabiYau.TrivialLift

/-!
# Traces on the free module of rank one

In the 2-category of the free module of rank one over a ring the unit object is dualizable with
`dim = R`, and an element `r` is the trace `x ↦ r * x` on it.  On every disc it gives a lift over the
round discs.  This lift is a counit exactly when `r = 1`, that is exactly when `r` is invertible
when `1` is the only unit.

## Main definitions

* `CobordismProgram.traceLift E r`: the lift of the trace `r`.

## Main results

* `CobordismProgram.isCounitLift_traceLift_one`
* `CobordismProgram.eq_one_of_isCounitLift_traceLift`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord Bundle
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

/-- The top of the shape of a 2-morphism is the unit square. -/
def cellTopToSquare : cellTop.2.unop ⟶ fun _ : Fin (1 + 1) => (⦋1⦌ : SimplexCategory) :=
  Fin.cases (𝟙 _) (Fin.cases (𝟙 _) fun i => i.elim0)

section Cells

variable {M : Type w} [CommMonoid M]

/-- The endomorphism `r` of the identity of the unit. -/
def traceCell (r : M) : ((Functor.uncurry.obj (ringTarget M)).obj cellTop) _⦋0⦌ :=
  show Fin 1 → boxSubmonoid (Additive M) cellTop.2.unop from fun _ =>
    boxSubmonoid.comap cellTopToSquare ⟨_, (barSet.ofCube (Additive M) (Additive.ofMul r)).2⟩

/-- A face at an end of one of the two directions has an index `0`. -/
theorem exists_len_eq_zero (w : Ends × UnitalArrowShape)
    (h : w.1 ≠ none ∨ w.2.obj.2 ≠ none) :
    ∃ i, ((unitalCellIndex.obj w).2.unop i).len = 0 := by
  obtain ⟨b, ⟨g, a⟩, hw⟩ := w
  rcases b with _ | j
  · rcases a with _ | v
    · exact absurd h (by simp)
    · exact ⟨(0 : Fin 2), rfl⟩
  · exact ⟨(1 : Fin 2), rfl⟩

/-- The faces of the endomorphism `r`, on the shape of a 2-morphism with unital sides. -/
def traceCellFaces (r : M) {K : SSet.{w}} :
    (Functor.const (Ends × UnitalArrowShape)).obj K ⟶
      unitalCellIndex ⋙ Functor.uncurry.obj (ringTarget M) where
  app w := SSet.const (((Functor.uncurry.obj (ringTarget M)).map (topHom w)).app _ (traceCell r))
  naturality w w' f := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine congrArg SSet.const ?_
    refine Eq.trans ?_ (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (traceCell r))
      ((Functor.uncurry.obj (ringTarget M)).map_comp (topHom w) (unitalCellIndex.map f)))
    obtain ⟨g₀, e, h⟩ := topHom_comp f
    rw [e]
    obtain ⟨b', ⟨g', a'⟩, hw'⟩ := w'
    rcases h with h | ⟨v, hv, h⟩
    · rw [h]
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
      obtain ⟨i, hi⟩ := exists_len_eq_zero (b', ⟨(1, some v), hw'⟩) (Or.inr (by simp))
      exact ringTarget.eq_of_len_eq_zero hi _ _

variable (M) in
/-- The unit of the empty product. -/
def ringTargetUnit : ((ringTarget M).obj (0 : ℕ)).Obj :=
  show Fin 0 → boxSubmonoid (Additive M) (zeroIndex (1 + 1)) from fun i => i.elim0

end Cells

variable {M : Type} [CommMonoid M]

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

variable (M) in
/-- The values of the trivial theory on the faces of the discs. -/
def ringUnitFaces : (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}) ⟶
    unitalCellIndex ⋙ Functor.uncurry.obj (ringTarget M) :=
  roundDiscFaces E ≫ Functor.whiskerLeft unitalCellIndex
    (oneCell (ncPart E) ≫ fst _ _ ≫
      Functor.uncurry.map (unitTransFrom (ncPart E) (ringTarget M) (ringTargetUnit M)))

variable (M) in
/-- The trivial theory with values in the free module of rank one. -/
def ringUnitTheory : (symmMonoidalFun (ncPart E) (ringTarget M)).core _⦋0⦌ :=
  symmMonoidalFun.ofNatTrans (unitTransFrom (ncPart E) (ringTarget M) (ringTargetUnit M))

/-- The family of the trivial theory is that of a natural transformation. -/
theorem discValues_ringUnitTheory :
    (discValues E (ringTarget M)).app _ (ringUnitTheory M E) =
      coherentNat.ofNatTrans (ringUnitFaces M E) := by
  show (coherentNat.precomp (roundDiscFaces E) _).app _
    ((coherentNat.reindex unitalCellIndex _ _).app _
      ((coherentNat.precomp (oneCell (ncPart E)) _).app _ (coherentNat.ofNatTrans _))) = _
  rw [coherentNat.precomp_ofNatTrans, reindex_ofNatTrans, coherentNat.precomp_ofNatTrans]
  rfl

/-- The horizontal faces of every trace are those of the unit. -/
theorem traceCellFaces_height (r : M) (j : Fin 2) (w : UnitalArrowShape) :
    (traceCellFaces r (K := (roundDiscs E : SSet.{0}))).app ((some j : Ends), w) =
      (ringUnitFaces M E).app ((some j : Ends), w) := by
  obtain ⟨i, hi⟩ := exists_len_eq_zero ((some j : Ends), w) (Or.inl (by simp))
  exact NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p =>
    ringTarget.eq_of_len_eq_zero hi _ _)

/-- The family of a trace has the faces of the trivial theory. -/
theorem cellFace_traceCellFaces (r : M) (j : Fin 2) :
    (cellFace E (ringTarget M) j).app _ (coherentNat.ofNatTrans (traceCellFaces r)) =
      (theoryFace E (ringTarget M) j).app _
        ((theoryRestrict E (ringTarget M)).app _ (ringUnitTheory M E)) := by
  refine Eq.trans ?_ (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
    (ringUnitTheory M E)) (discValues_cellFace E (ringTarget M) j))
  show _ = (cellFace E (ringTarget M) j).app _ ((discValues E (ringTarget M)).app _ _)
  rw [discValues_ringUnitTheory]
  show (coherentNat.postcomp _ _).app _ ((coherentNat.reindex _ _ _).app _ _) =
    (coherentNat.postcomp _ _).app _ ((coherentNat.reindex _ _ _).app _ _)
  rw [reindex_ofNatTrans, reindex_ofNatTrans]
  refine congrArg _ (congrArg coherentNat.ofNatTrans (NatTrans.ext (funext fun w => ?_)))
  exact traceCellFaces_height E r j w

variable [Subsingleton Mˣ]

/-- The lift of a trace: the unit object and the endomorphism `r` on every disc. -/
def traceLift (r : M) :
    (circleLifts E (ringTarget M) (isSymmetricMonoidalComplete_ringTarget M)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift
    (SSet.yonedaEquiv.symm (coherentNat.ofNatTrans (traceCellFaces r)))
    (SSet.yonedaEquiv.symm ((theoryRestrict E (ringTarget M)).app _ (ringUnitTheory M E)))
    (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact Prod.ext (cellFace_traceCellFaces E r 0) (cellFace_traceCellFaces E r 1)))

/-- The family of the lift of a trace. -/
theorem traceLift_family (r : M) :
    (circleLifts.family E (ringTarget M) (isSymmetricMonoidalComplete_ringTarget M)).app _
      (traceLift E r) = coherentNat.ofNatTrans (traceCellFaces r) := by
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _))

/-- The value of the lift of `r` on a disc is `r`. -/
theorem traceLift_value (r : M) (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    ringTarget.entry ((((ringTarget M).obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
      ((coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (roundDiscs E : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj (ringTarget M))
        (none, ⟨(1, none), Or.inl rfl⟩) k).app _
          ((circleLifts.family E (ringTarget M) (isSymmetricMonoidalComplete_ringTarget M)).app _
            (traceLift E r)))) 0 1 0 1 = r := by
  rw [traceLift_family, coherentNat.evalAt_ofNatTrans]
  have htop : topHom (none, ⟨(1, none), Or.inl rfl⟩) = 𝟙 cellTop :=
    Prod.ext rfl (squareIndex.map_id _)
  show ringTarget.entry ((((ringTarget M).obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
    (((Functor.uncurry.obj (ringTarget M)).map (topHom (none, ⟨(1, none), Or.inl rfl⟩))).app _
      (traceCell r))) 0 1 0 1 = r
  rw [htop, CategoryTheory.Functor.map_id]
  rfl

/-- A trace whose lift is a counit is `1`, as soon as there is a disc with a cut circle. -/
theorem eq_one_of_isCounitLift_traceLift {r : M} (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)
    (hcut : IsCircleCut E k T)
    (h : IsCounitLift E (ringTarget M) (isSymmetricMonoidalComplete_ringTarget M)
      (traceLift E r)) : r = 1 :=
  (traceLift_value E r k).symm.trans (ringTarget.discValue_eq_one_of_isCounitLift E h k T hcut)

/-- The trace `1` gives the lift of the trivial theory. -/
theorem traceLift_one :
    traceLift E (1 : M) =
      (evalDiscs E (ringTarget M) (isSymmetricMonoidalComplete_ringTarget M)).app _
        (ringUnitTheory M E) := by
  have hf : traceCellFaces (1 : M) (K := (roundDiscs E : SSet.{0})) = ringUnitFaces M E := by
    refine NatTrans.ext (funext fun w => ?_)
    obtain ⟨b, ⟨g, a⟩, hw⟩ := w
    rcases b with _ | j
    · rcases a with _ | v
      · obtain rfl : g = 1 := by simpa using hw
        have htop : topHom ((none : Ends), ⟨(1, none), hw⟩) = 𝟙 cellTop :=
          Prod.ext rfl (squareIndex.map_id _)
        show SSet.const (((Functor.uncurry.obj (ringTarget M)).map
          (topHom ((none : Ends), ⟨(1, none), hw⟩))).app _ (traceCell (1 : M))) = _
        rw [htop, CategoryTheory.Functor.map_id]
        refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_)
        refine funext fun (n : Fin 1) => Subtype.ext (funext fun x => funext fun y => ?_)
        refine Eq.trans (b := (0 : Additive M)) ?_ ?_
        · show @Eq (Additive M) (if ∀ i, (GridVertex.map cellTopToSquare x) i < (GridVertex.map cellTopToSquare y) i then
            (Additive.ofMul (1 : M)) else 0) 0
          exact ite_self _
        · rfl
      · obtain ⟨i, hi⟩ := exists_len_eq_zero ((none : Ends), ⟨(g, some v), hw⟩) (Or.inr (by simp))
        exact NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p =>
          ringTarget.eq_of_len_eq_zero hi _ _)
    · exact traceCellFaces_height E 1 j ⟨(g, a), hw⟩
  apply SSet.yonedaEquiv.symm.injective
  refine (Equiv.symm_apply_apply SSet.yonedaEquiv _).trans (pullback.hom_ext ?_ ?_)
  · rw [pullback.lift_fst]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, hf, ← discValues_ringUnitTheory]
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
    refine Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply _ _)).symm
    exact (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (ringUnitTheory M E))
      (pullback.lift_fst _ _ _ : evalDiscs E (ringTarget M)
        (isSymmetricMonoidalComplete_ringTarget M) ≫ _ = discValues E (ringTarget M))).symm
  · rw [pullback.lift_snd]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
    refine Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply _ _)).symm
    exact (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (ringUnitTheory M E))
      (pullback.lift_snd _ _ _ : evalDiscs E (ringTarget M)
        (isSymmetricMonoidalComplete_ringTarget M) ≫ _ = theoryRestrict E (ringTarget M))).symm

/-- **The trace `1` gives a counit.** -/
theorem isCounitLift_traceLift_one :
    IsCounitLift E (ringTarget M) (isSymmetricMonoidalComplete_ringTarget M)
      (traceLift E (1 : M)) := by
  rw [traceLift_one]
  exact isCounitLift_unit _ (ringTargetUnit M)

end CobordismProgram
