import Canon.Bordism.Higher.PointEvaluation
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.FramedBridge
import Canon.CobordismLow.Powers.Proofs.Principle

/-!
# The continuous model of framed bordisms in any dimension

Smooth families of framed bordisms over extended simplices restrict to continuous families over
topological simplices, and the restriction is a weak equivalence at every level.  The continuous
families form a symmetric monoidal `n`-fold Segal space: their levels are Kan complexes, the Segal
maps are weak equivalences in every direction and for disjoint union, and they are globular.  So
framed field theories are coherent transformations out of the continuous model, and evaluation
at the point becomes evaluation at the continuous point.

## Main definitions

* `CobordismLow.continuousBord n`: the continuous framed bordisms, on `Γ`.
* `CobordismLow.toContinuousBord n`: restriction of smooth families, as a map of diagrams.

## Main results

* `CobordismLow.isSymmetricMonoidal_continuousBord`
* `CobordismLow.isWeakEquivalence_toContinuousBord_app`
* `CobordismLow.exists_coreToContinuousBord`: field theories as coherent transformations out of
  the continuous model.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism MonoidalCategory
  CartesianMonoidalCategory

namespace CobordismLow

variable (n : ℕ)

/-- The continuous framed `n`-dimensional bordisms, as a functor from Segal's category. -/
noncomputable abbrev continuousBord : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  Bridge.ofGammaSpace (Canon.PBordFr n)

/-- The continuous framed bordisms form a symmetric monoidal `n`-fold Segal space: Segal in every
direction, globular, and with Segal maps of disjoint union. -/
theorem isSymmetricMonoidal_continuousBord : IsSymmetricMonoidal (continuousBord n) :=
  Bridge.isSymmetricMonoidal_ofGammaSpace (Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr n)

/-- Restriction of smooth families to topological simplices, as a map of diagrams. -/
noncomputable def toContinuousBord :
    Functor.uncurry.obj (PBordFrGamma n n) ⟶ Functor.uncurry.obj (continuousBord n) :=
  Functor.uncurry.map (framedComparison n)

/-- The restriction to topological simplices is a weak equivalence at every index. -/
theorem isWeakEquivalence_toContinuousBord_app
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toContinuousBord n).app d) :=
  isWeakEquivalence_framedComparison_app n d.1 d.2

/-- The index `(⟨1⟩, (0, …, 0))` of the objects. -/
abbrev objectIndex : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ :=
  ((1 : ℕ), op (zeroIndex n))

/-- The positively framed point of the continuous model. -/
noncomputable def continuousPoint :
    ((Functor.uncurry.obj (continuousBord n)).obj (objectIndex n)) _⦋0⦌ :=
  Canon.PBordFr.point n

/-- Restriction sends the point with its standard framing to the positively framed point. -/
theorem toContinuousBord_app_point :
    ((toContinuousBord n).app (objectIndex n)).app (op ⦋0⦌) (PBordFrGamma.point n) =
      continuousPoint n :=
  toOfDim_point n

/-- The diagram of a functor is that of its product with the cell of multi-index zero. -/
theorem isIso_pointCell_app (F : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    IsIso ((symmMonoidalFun.pointCell F).app d) := by
  have := Powers.isIso_fst_zeroCell (n := n) (Functor.uncurry.obj F)
  exact IsIso.of_isIso_fac_right (congrArg (fun t : Functor.uncurry.obj F ⟶ Functor.uncurry.obj F =>
    t.app d) (lift_fst (𝟙 _) (symmMonoidalFun.toZeroCell _)))

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- **Field theories are coherent transformations out of the continuous model**, and evaluation
at the point is evaluation at the continuous point. -/
theorem exists_coreToContinuousBord (hC : IsSymmetricMonoidalComplete C) :
    ∃ E : (symmMonoidalFun (PBordFrGamma n n) C).core ⟶
        coherentNat (Functor.uncurry.obj (continuousBord n)) (Functor.uncurry.obj C),
      IsWeakEquivalence E ∧ HomotopyClass.mk (PBordFrGamma.evalPoint n C) =
        HomotopyClass.mk (E ≫ coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex n)
          (continuousPoint n)) := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have hto := Bridge.isWeakEquivalence_precomp (α := toContinuousBord n)
    (G := Functor.uncurry.obj C) (isWeakEquivalence_toContinuousBord_app n) hK
  have hpt := Bridge.isWeakEquivalence_precomp
    (α := symmMonoidalFun.pointCell (PBordFrGamma n n)) (G := Functor.uncurry.obj C)
    (fun d => have := isIso_pointCell_app n (PBordFrGamma n n) d
      isWeakEquivalence_of_isIso _) hK
  have := Bridge.kanComplex_coherentNat (Functor.uncurry.obj (PBordFrGamma n n)) hK
  have := Bridge.kanComplex_coherentNat (Functor.uncurry.obj (continuousBord n)) hK
  obtain ⟨r, hr, hr'⟩ := hto.exists_homotopyInverse
  have hrw : IsWeakEquivalence r := isWeakEquivalence_of_homotopyInverse r _ hr' hr
  refine ⟨coherentNat.precomp (symmMonoidalFun.pointCell (PBordFrGamma n n))
    (Functor.uncurry.obj C) ≫ r, hpt.comp hrw, ?_⟩
  have h₁ : PBordFrGamma.evalPoint n C =
      coherentNat.precomp (symmMonoidalFun.pointCell (PBordFrGamma n n))
        (Functor.uncurry.obj C) ≫
      coherentNat.evalAt (F := Functor.uncurry.obj (PBordFrGamma n n)) (objectIndex n)
        (PBordFrGamma.point n) := by
    refine (symmMonoidalFun.evalObj_eq C _).trans (Eq.trans ?_
      (coherentNat.precomp_evalAt (symmMonoidalFun.pointCell (PBordFrGamma n n)) (objectIndex n)
        (PBordFrGamma.point n)).symm)
    rfl
  refine (congrArg HomotopyClass.mk h₁).trans (Eq.trans ?_
    (congrArg HomotopyClass.mk (Category.assoc _ _ _).symm))
  refine HomotopyClass.mk_comp_congr_right _ ?_
  rw [← toContinuousBord_app_point, ← coherentNat.precomp_evalAt (toContinuousBord n)]
  refine Eq.trans ?_ (congrArg HomotopyClass.mk (Category.assoc _ _ _))
  exact (congrArg HomotopyClass.mk (Category.id_comp _)).symm.trans
    (HomotopyClass.mk_comp_congr_left hr'.symm _)

end CobordismLow
