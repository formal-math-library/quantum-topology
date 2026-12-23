import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.CalabiYau.EvalValues
import Canon.Lemmas.CobordismProgram.CalabiYau.ZeroCounit
import Canon.Lemmas.HigherCat.UnitCell
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete

/-!
# A lift that is no counit

In the 2-category of the unit and `Z` with both directions of 2-morphisms the trivial
one-dimensional theory and the zero endomorphism of the identity of the unit, on every disc,
make a lift over the round discs.

## Main definitions

* `CobordismProgram.zeroLift E`: this lift.

## Main results

* `CobordismProgram.not_isCounitLift_zeroLift`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord Bundle
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

/-- The zero endomorphism of the identity of the unit. -/
def zeroCellSquare : ZeroLineSquare 1 1 where
  val a b u v := decide (a = b ∨ u = v)
  symm₁ := by decide
  symm₂ := by decide
  and₁ := by decide
  and₂ := by decide
  glob := by decide

/-- The zero endomorphism as a vertex of the top of the shape of a 2-morphism. -/
def zeroCell : ((Functor.uncurry.obj zeroSquareGamma).obj cellTop) _⦋0⦌ :=
  (MonoidChain.ofList [zeroCellSquare] 1 : MonoidChain (ZeroLineSquare 1 1) 1)

/-- The sides of the zero endomorphism are those of the unit. -/
theorem zeroCell_side (b : Ends) (v : Fin 2) :
    ((Functor.uncurry.obj zeroSquareGamma).map (topHom (b, ⟨(1, some v), Or.inl rfl⟩))).app
        (op ⦋0⦌) zeroCell =
      ((Functor.uncurry.obj zeroSquareGamma).map
        (Prod.mkHom (SegalGamma.zeroHom (1 : ℕ) ≫ SegalGamma.unitHom (1 : ℕ))
          (topHom (b, ⟨(1, some v), Or.inl rfl⟩)).2)).app (op ⦋0⦌) zeroCell := by
  rcases b with _ | j
  · fin_cases v <;> exact zeroSquareNerve.ext_val (i := 0) (j := 1) (by decide)
  · fin_cases v <;> fin_cases j <;> exact zeroSquareNerve.ext_val (i := 0) (j := 0) (by decide)

/-- The faces of the zero endomorphism, on the shape of a 2-morphism with unital sides. -/
def zeroCellFaces {K : SSet.{0}} :
    (Functor.const (Ends × UnitalArrowShape)).obj K ⟶
      unitalCellIndex ⋙ Functor.uncurry.obj zeroSquareGamma where
  app w := SSet.const (((Functor.uncurry.obj zeroSquareGamma).map (topHom w)).app _ zeroCell)
  naturality w w' f := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine congrArg SSet.const ?_
    refine Eq.trans ?_ (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) zeroCell)
      ((Functor.uncurry.obj zeroSquareGamma).map_comp (topHom w) (unitalCellIndex.map f)))
    obtain ⟨g₀, e, h⟩ := topHom_comp f
    rw [e]
    obtain ⟨b', ⟨g', a'⟩, hw'⟩ := w'
    rcases h with h | ⟨v, hv, h⟩
    · rw [h]
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
      obtain rfl := eq_of_heq h
      exact zeroCell_side b' v

/-- Restriction takes the vertex of a natural transformation to that of the restriction. -/
theorem reindex_ofNatTrans {D D' : Type} [SmallCategory D] [SmallCategory D'] (Φ : D' ⥤ D)
    {F G : D ⥤ SSet.{0}} (α : F ⟶ G) :
    (coherentNat.reindex Φ F G).app _ (coherentNat.ofNatTrans α) =
      coherentNat.ofNatTrans (Functor.whiskerLeft Φ α) :=
  rfl

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The unit of the empty product. -/
def emptyUnit : (zeroSquareGamma.obj (0 : ℕ)).Obj :=
  (MonoidChain.unit (ZeroLineSquare 0 0) 0 : MonoidChain (ZeroLineSquare 0 0) 0)

/-- The trivial theory with values in that 2-category. -/
def zeroTargetTheory : (symmMonoidalFun (ncPart E) zeroSquareGamma).core _⦋0⦌ :=
  symmMonoidalFun.ofNatTrans (unitTransFrom (ncPart E) zeroSquareGamma emptyUnit)

/-- The values of the trivial theory on the faces of the discs. -/
def unitFaces : (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}) ⟶
    unitalCellIndex ⋙ Functor.uncurry.obj zeroSquareGamma :=
  roundDiscFaces E ≫ Functor.whiskerLeft unitalCellIndex
    (oneCell (ncPart E) ≫ fst _ _ ≫
      Functor.uncurry.map (unitTransFrom (ncPart E) zeroSquareGamma emptyUnit))

/-- The family of the trivial theory is that of a natural transformation. -/
theorem discValues_zeroTargetTheory :
    (discValues E zeroSquareGamma).app _ (zeroTargetTheory E) =
      coherentNat.ofNatTrans (unitFaces E) := by
  show (coherentNat.precomp (roundDiscFaces E) _).app _
    ((coherentNat.reindex unitalCellIndex _ _).app _
      ((coherentNat.precomp (oneCell (ncPart E)) _).app _ (coherentNat.ofNatTrans _))) = _
  rw [coherentNat.precomp_ofNatTrans, reindex_ofNatTrans, coherentNat.precomp_ofNatTrans]
  rfl

/-- There is only one chain of no entries. -/
theorem chain_zero_eq {M : Type} [CommMonoid M] (c c' : MonoidChain M 0) : c = c' :=
  Subtype.ext (funext fun P => funext fun Q =>
    have h : Q ≤ P := ((Fin.fin_one_eq_zero Q).trans (Fin.fin_one_eq_zero P).symm).le
    (c.2.1 P Q h).trans (c'.2.1 P Q h).symm)

/-- The horizontal faces of the zero endomorphism are those of the unit. -/
theorem zeroCellFaces_height (j : Fin 2) (w : UnitalArrowShape) :
    (zeroCellFaces (K := (roundDiscs E : SSet.{0}))).app ((some j : Ends), w) =
      (unitFaces E).app ((some j : Ends), w) := by
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_)
  obtain ⟨⟨g, a⟩, hw⟩ := w
  fin_cases g
  · exact chain_zero_eq (M := ZeroLineSquare _ _) _ _
  · rcases a with _ | v
    · fin_cases j <;> refine zeroSquareNerve.ext_val (i := 1) (j := 0) (fun a b u w => ?_) <;>
        fin_cases u <;> fin_cases w <;> fin_cases a <;> fin_cases b <;> rfl
    · fin_cases j <;> fin_cases v <;>
        refine zeroSquareNerve.ext_val (i := 0) (j := 0) (fun a b u w => ?_) <;>
        fin_cases u <;> fin_cases w <;> fin_cases a <;> fin_cases b <;> rfl

/-- The family of zero endomorphisms has the faces of the trivial theory. -/
theorem cellFace_zeroCellFaces (j : Fin 2) :
    (cellFace E zeroSquareGamma j).app _ (coherentNat.ofNatTrans zeroCellFaces) =
      (theoryFace E zeroSquareGamma j).app _
        ((theoryRestrict E zeroSquareGamma).app _ (zeroTargetTheory E)) := by
  refine Eq.trans ?_ (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
    (zeroTargetTheory E)) (discValues_cellFace E zeroSquareGamma j))
  show _ = (cellFace E zeroSquareGamma j).app _ ((discValues E zeroSquareGamma).app _ _)
  rw [discValues_zeroTargetTheory]
  show (coherentNat.postcomp _ _).app _ ((coherentNat.reindex _ _ _).app _ _) =
    (coherentNat.postcomp _ _).app _ ((coherentNat.reindex _ _ _).app _ _)
  rw [reindex_ofNatTrans, reindex_ofNatTrans]
  refine congrArg _ (congrArg coherentNat.ofNatTrans (NatTrans.ext (funext fun w => ?_)))
  exact zeroCellFaces_height E j w

/-- The lift: the trivial theory and the zero endomorphism on every disc. -/
def zeroLift : (circleLifts E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift
    (SSet.yonedaEquiv.symm (coherentNat.ofNatTrans zeroCellFaces))
    (SSet.yonedaEquiv.symm ((theoryRestrict E zeroSquareGamma).app _ (zeroTargetTheory E)))
    (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact Prod.ext (cellFace_zeroCellFaces E 0) (cellFace_zeroCellFaces E 1)))

/-- The family of the lift. -/
theorem zeroLift_family :
    (circleLifts.family E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _
      (zeroLift E) =
      coherentNat.ofNatTrans zeroCellFaces := by
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _))

/-- The theory of the lift. -/
theorem zeroLift_theory :
    (circleLifts.theory E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _
      (zeroLift E) =
      (theoryRestrict E zeroSquareGamma).app _ (zeroTargetTheory E) := by
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ _))

/-- **The lift is no counit**, as soon as there is a disc with a cut circle. -/
theorem not_isCounitLift_zeroLift (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)
    (hcut : IsCircleCut E k T) :
    ¬ IsCounitLift E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma (zeroLift E) := by
  intro h
  obtain ⟨v, q, e, ⟨-, u, -, hu⟩, -, he, hc⟩ := h k T hcut
  have ht : cutValue E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma (zeroLift E) T =
      ((zeroSquareGamma.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _
        (unitCell zeroSquareGamma emptyUnit (1 : ℕ)
          ((appendZeroFunctor 1 1).op.obj (op fun _ => ⦋2⦌))) := by
    refine congrArg (((zeroSquareGamma.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _) ?_
    rw [zeroLift_theory]
    have e : evalDiscs E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma ≫
      circleLifts.theory E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma =
        theoryRestrict E zeroSquareGamma := pullback.lift_snd _ _ _
    rw [← e]
    exact ((congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (zeroTargetTheory E))
      (evalDiscs_theory_evalAt E zeroSquareGamma
      isSymmetricMonoidalComplete_zeroSquareGamma (op fun _ => ⦋2⦌) T)).trans
      (coherentNat.evalAt_ofNatTrans _ _ _)).trans (unitTransFrom_app_app (ncPart E)
        zeroSquareGamma emptyUnit (1 : ℕ)
        ((appendZeroFunctor 1 1).op.obj (op fun _ => ⦋2⦌)) T)
  refine zeroTarget.not_isCounitArrow (fun a b => ?_) _ ?_ hc
  · rw [ht]
    revert a b
    decide
  · rw [zeroTarget.nonzero_iff_of_isComposite he, zeroTarget.nonzero_iff_of_isComposite hu]
    rintro ⟨⟨-, he⟩, -⟩
    rw [zeroLift_family, coherentNat.evalAt_ofNatTrans] at he
    exact Bool.false_ne_true ((zeroTarget.nonzero_ofEdge_iff _ 0 1).1 he)

end CobordismProgram
