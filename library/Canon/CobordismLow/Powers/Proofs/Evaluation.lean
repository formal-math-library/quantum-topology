import Canon.CobordismLow.Powers.Proofs.Cotensor

/-!
# Evaluations and constant objects of powers

A point of the shape of a power at an index evaluates the power there, naturally in the index;
the constant objects evaluate to themselves.

## Main definitions and results

* `CobordismLow.Powers.evalPow`: the evaluation of a power at a point of the shape.
* `CobordismLow.Powers.constPow`: the constant objects of a power.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CobordismLow.Powers

open Canon Canon.GammaSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ} (Z : GammaSpace.{0} n) {W : MultiSimplicialSpace.{0} n}

/-- The evaluation of a power at a point of the shape. -/
noncomputable def evalPow (W : MultiSimplicialSpace.{0} n)
    (p : SegalGamma × (MultiSimplex n)ᵒᵖ) (w : (W.obj p.2) _⦋0⦌) :
    (cotensor Z W).obj p ⟶ Z.obj p :=
  CartesianMonoidalCategory.lift (SSet.const (Y := (constantLevels W).obj p) w) (𝟙 _) ≫
    ((ihom.ev (constantLevels W)).app Z).app p

/-- The evaluations are natural in the index. -/
theorem map_comp_evalPow {p p' : SegalGamma × (MultiSimplex n)ᵒᵖ} (u : p ⟶ p')
    {w : (W.obj p.2) _⦋0⦌} {w' : (W.obj p'.2) _⦋0⦌} (h : (W.map u.2).app _ w = w') :
    (cotensor Z W).map u ≫ evalPow Z W p' w' = evalPow Z W p w ≫ Z.map u := by
  subst h
  let V := constantLevels W
  have e : (cotensor Z W).map u ≫
        CartesianMonoidalCategory.lift (SSet.const (Y := V.obj p') ((W.map u.2).app _ w)) (𝟙 _) =
      CartesianMonoidalCategory.lift (SSet.const (Y := V.obj p) w) (𝟙 _) ≫
        (V.map u ⊗ₘ (cotensor Z W).map u) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [V, SSet.comp_const, SSet.const_comp]
    · simp
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
    ((Category.assoc _ _ _).trans ((congrArg (CartesianMonoidalCategory.lift _ _ ≫ ·)
      (((ihom.ev V).app Z).naturality u)).trans (Category.assoc _ _ _).symm)))

/-- The constant objects of a power. -/
noncomputable def constPow (W : MultiSimplicialSpace.{0} n) : Z ⟶ cotensor Z W :=
  MonoidalClosed.curry (snd (constantLevels W) Z)

/-- A constant object evaluates to itself. -/
theorem constPow_app_comp_evalPow (W : MultiSimplicialSpace.{0} n)
    (p : SegalGamma × (MultiSimplex n)ᵒᵖ) (w : (W.obj p.2) _⦋0⦌) :
    (constPow Z W).app p ≫ evalPow Z W p w = 𝟙 _ := by
  have h : (constantLevels W ◁ constPow Z W) ≫ (ihom.ev (constantLevels W)).app Z = snd _ _ := by
    rw [← MonoidalClosed.uncurry_eq, constPow, MonoidalClosed.uncurry_curry]
  have e : (constPow Z W).app p ≫
        CartesianMonoidalCategory.lift (SSet.const (Y := (constantLevels W).obj p) w) (𝟙 _) =
      CartesianMonoidalCategory.lift (SSet.const (Y := (constantLevels W).obj p) w) (𝟙 (Z.obj p)) ≫
        (constantLevels W ◁ constPow Z W).app p := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [SSet.comp_const]
    · simp
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (CartesianMonoidalCategory.lift _ _ ≫ ·) (NatTrans.congr_app h p)).trans
        (CartesianMonoidalCategory.lift_snd _ _))))

/-- Composition with the constant objects is restriction along the projection. -/
theorem postcomp_constPow_comp_diagramExpIso (X : GammaSpace.{0} n)
    (W : MultiSimplicialSpace.{0} n) :
    mapSpace.postcomp X (constPow Z W) ≫
        (mapSpace.diagramExpIso (constantLevels W) X Z).hom =
      mapSpace.precomp (snd (constantLevels W) X) Z := by
  ext l φ
  let V := constantLevels W
  let K := SSet.stdSimplex.obj.{0} l.unop
  let φ' : X ⋙ tensorRight K ⟶ Z := φ
  change (mapSpace.tensorAssocIso V X K).hom ≫
      MonoidalClosed.uncurry (φ' ≫ constPow Z W) =
    Functor.whiskerRight (snd V X) (tensorRight K) ≫ φ'
  refine (congrArg (_ ≫ ·) ((MonoidalClosed.uncurry_natural_left φ' _).trans
    ((congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans
      (CartesianMonoidalCategory.whiskerLeft_snd V φ')))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ φ') (NatTrans.ext (funext fun d => ?_))
  change (α_ (V.obj d) (X.obj d) K).hom ≫ snd (V.obj d) (X.obj d ⊗ K) =
    snd (V.obj d) (X.obj d) ▷ K
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

end CobordismLow.Powers
