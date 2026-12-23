import Canon.FurtherTheorems.TangleHypothesis.Proofs.VanishingPoints

/-!
# Evaluation of the powers by an index at a common successor

The power of a diagram `Z` by an index `p` has at `q` the value `Z.obj r` when `r` is the coproduct
of `p` and `q`: the corepresented diagrams are then multiplied by taking coproducts of indices.

## Main definitions and results

* `FurtherTheorems.TangleHypothesis.expEval`: the value of an exponential at a point of the exponent.
* `FurtherTheorems.TangleHypothesis.jointEval`, `isIso_jointEval`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (lift toUnit)

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon CobordismProgram.Powers

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {J : Type} [SmallCategory J] (Z : J ⥤ SSet.{0})

/-- The value of an exponential at a point of the exponent. -/
def expEval (W : J ⥤ SSet.{0}) (p : J) (w : (W.obj p) _⦋0⦌) :
    (diagramExp W Z).obj p ⟶ Z.obj p :=
  lift (SSet.const w) (𝟙 _) ≫ ((ihom.ev W).app Z).app p

/-- The values are natural in the index. -/
theorem map_comp_expEval (W : J ⥤ SSet.{0}) {p p' : J} (u : p ⟶ p') {w : (W.obj p) _⦋0⦌}
    {w' : (W.obj p') _⦋0⦌} (h : (W.map u).app (op ⦋0⦌) w = w') :
    (diagramExp W Z).map u ≫ expEval Z W p' w' = expEval Z W p w ≫ Z.map u := by
  subst h
  have e : (diagramExp W Z).map u ≫ lift (SSet.const ((W.map u).app _ w)) (𝟙 _) =
      lift (SSet.const w) (𝟙 _) ≫ (W.map u ⊗ₘ (diagramExp W Z).map u) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [SSet.comp_const, SSet.const_comp]
    · simp
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
    ((Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·)
      (((ihom.ev W).app Z).naturality u)).trans (Category.assoc _ _ _).symm)))

variable {p q r : J} (a : p ⟶ r) (b : q ⟶ r)

/-- The value of an exponential by a corepresented diagram at a common successor of the indices. -/
def jointEval : (diagramExp (mapSpace.corep p) Z).obj q ⟶ Z.obj r :=
  (diagramExp (mapSpace.corep p) Z).map b ≫ expEval Z (mapSpace.corep p) r a

theorem evalCorep_comp_jointEval :
    (mapSpace.evalCorep q (diagramExp (mapSpace.corep p) Z)).hom ≫ jointEval Z a b =
      (mapSpace.diagramExpIso (mapSpace.corep p) (mapSpace.corep q) Z).hom ≫
        mapSpace.precomp (lift (mapSpace.corepMap a) (mapSpace.corepMap b)) Z ≫
          (mapSpace.evalCorep r Z).hom := by
  rw [jointEval, ← reassoc_of% precomp_corepMap]
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  let φ' : mapSpace.corep q ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶
    diagramExp (mapSpace.corep p) Z := φ
  exact congrArg (fun t : p ⟶ r => (((ihom.ev (mapSpace.corep p)).app Z).app r).app l
    ((t, (φ'.app r).app l (b ≫ 𝟙 r, mapSpace.idSimplex l)) :
      ((mapSpace.corep p).obj r).obj l × _)) (Category.comp_id a).symm

/-- The value at a common successor is symmetric in the two indices. -/
theorem powerLevel_comp_jointEval : (powerLevel Z p q).hom ≫ jointEval Z a b = jointEval Z b a := by
  refine (cancel_epi (mapSpace.evalCorep p ((indexPower Z).obj q)).hom).1 ?_
  have e : lift (mapSpace.corepMap a) (mapSpace.corepMap b) ≫
      (β_ (mapSpace.corep q) (mapSpace.corep p)).inv =
        lift (mapSpace.corepMap b) (mapSpace.corepMap a) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have h := evalCorep_comp_jointEval Z b a
  refine Eq.trans ?_ h.symm
  rw [powerLevel, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, ← e,
    precomp_comp]
  change ((mapSpace.diagramExpIso (mapSpace.corep q) (mapSpace.corep p) Z).hom ≫
    mapSpace.precomp (β_ (mapSpace.corep q) (mapSpace.corep p)).inv Z ≫
      (mapSpace.diagramExpIso (mapSpace.corep p) (mapSpace.corep q) Z).inv ≫
        (mapSpace.evalCorep q (diagramExp (mapSpace.corep p) Z)).hom) ≫ jointEval Z a b = _
  simp only [Category.assoc]
  rw [evalCorep_comp_jointEval, Iso.inv_hom_id_assoc]

/-- At a coproduct of the indices nothing is lost. -/
theorem isIso_jointEval (h : ∀ c, Function.Bijective fun g : r ⟶ c => (a ≫ g, b ≫ g)) :
    IsIso (jointEval Z a b) := by
  have hL : IsIso (lift (mapSpace.corepMap a) (mapSpace.corepMap b)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro c
    rw [NatTrans.isIso_iff_isIso_app]
    intro l
    exact (isIso_iff_bijective _).2 (h c)
  have : IsIso (mapSpace.precomp (lift (mapSpace.corepMap a) (mapSpace.corepMap b)) Z) :=
    Iso.isIso_inv (mapSpaceIso (asIso (lift (mapSpace.corepMap a) (mapSpace.corepMap b))) Z)
  have e := evalCorep_comp_jointEval Z a b
  exact IsIso.of_isIso_fac_left e

/-- The values at common successors along simplicial objects of indices. -/
def jointEvalAlong {s s' : SimplexCategoryᵒᵖ ⥤ J} (a : (Functor.const _).obj p ⟶ s') (b : s ⟶ s') :
    expAlong s (mapSpace.corep p) Z ⟶ s' ⋙ Z where
  app x := jointEval Z (a.app x) (b.app x)
  naturality x y t := by
    have ha : ((mapSpace.corep p).map (s'.map t)).app (op ⦋0⦌) (a.app x) = a.app y :=
      (a.naturality t).symm.trans (Category.id_comp _)
    change (diagramExp (mapSpace.corep p) Z).map (s.map t) ≫
      (diagramExp (mapSpace.corep p) Z).map (b.app y) ≫ expEval Z _ _ _ = _
    rw [← Functor.map_comp_assoc, b.naturality, Functor.map_comp_assoc,
      map_comp_expEval Z _ (s'.map t) ha]
    exact (Category.assoc _ _ _).symm

end FurtherTheorems.TangleHypothesis
