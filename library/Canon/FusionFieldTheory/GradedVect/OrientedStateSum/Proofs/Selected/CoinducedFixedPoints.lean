/-
Homotopy fixed points of a coinduced space as fixed points of the subgroup.
-/
import Canon.FusionFieldTheory.Proofs.FixedPoints.InducedEval
import Canon.Lemmas.FusionFieldTheory.FixedPoints.ConstantFixedPoint
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison

/-!
# Homotopy fixed points of coinduced spaces

A simplicial group `H` acting freely on `G` by left multiplication with the images of its
simplices at the unit maps the universal space of `H` to that of `G`. So a homotopy fixed point of
`G` on the `H`-equivariant maps from `G` to `Y` gives one of `H` on `Y`, by evaluation at the unit:
for an adjunct, the restriction of a fixed point to the subgroup.

* `FusionFieldTheory.coinducedFixedPoints`: the map of homotopy fixed points.
* `FusionFieldTheory.coinducedFixedPoints_constant`: constant fixed points go to constant ones.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory

open homotopyFixedPoints (universalSpace)

variable {H G Y : SSet.{u}} [GrpObj H] [GrpObj G] [ModObj H G] [ModObj H Y]

/-- A family of simplices of the subgroup as a family of simplices of the group. -/
def subgroupFamily {c : SimplexCategoryᵒᵖ} (e : (universalSpace H).obj c) :
    (universalSpace G).obj c :=
  fun i => smulApp H G (e i) (oneApp G c)

/-- Translation of a family of the subgroup is translation by the image at the unit. -/
theorem subgroupFamily_smul
    (hG : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (x g : G.obj c),
      smulApp H G h (mulApp G x g) = mulApp G (smulApp H G h x) g)
    {c : SimplexCategoryᵒᵖ} (h : H.obj c) (e : (universalSpace H).obj c) :
    subgroupFamily (G := G) (smulApp H (universalSpace H) h e) =
      smulApp G (universalSpace G) (smulApp H G h (oneApp G c)) (subgroupFamily e) := by
  funext i
  change smulApp H G (mulApp H h (e i)) (oneApp G c) =
    mulApp G (smulApp H G h (oneApp G c)) (smulApp H G (e i) (oneApp G c))
  rw [mulApp_smulApp, ← hG, oneApp_mulApp]

/-- **Fixed points of a coinduced space**, evaluated at the unit along the universal space of the
subgroup. -/
def coinducedFixedPoints
    (hG : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (x g : G.obj c),
      smulApp H G h (mulApp G x g) = mulApp G (smulApp H G h x) g) :
    letI := coinducedModObj (Y := Y) hG
    homotopyFixedPoints G (equivariantHom H G Y).toSSet ⟶ homotopyFixedPoints H Y :=
  letI := coinducedModObj (Y := Y) hG
  { app := fun n => ↾fun a =>
      ⟨{ app := fun c b => ↾fun e => coinducedEval.app c (a.1.app c b (subgroupFamily e))
         naturality := fun {c d} θ b => by
          ext e
          refine Eq.trans ?_ (NatTrans.naturality_apply coinducedEval θ _)
          refine congrArg (coinducedEval.app d) ((congrArg (a.1.app d (b ≫ θ)) ?_).trans
            (ihom_app_map a.1 b θ (subgroupFamily e)))
          funext i
          exact ((map_smulApp H G θ _ _).trans
            (congrArg (smulApp H G _) (map_oneApp G θ))).symm },
        fun c b h e => by
          change coinducedEval.app c (a.1.app c b (subgroupFamily _)) =
            smulApp H Y h (coinducedEval.app c (a.1.app c b (subgroupFamily e)))
          rw [subgroupFamily_smul hG, a.2 c b]
          change (a.1.app c b (subgroupFamily e)).1.app c (𝟙 c)
              (mulApp G (oneApp G c) (G.map (𝟙 c) (smulApp H G h (oneApp G c)))) = _
          rw [oneApp_mulApp, Functor.map_id_apply]
          exact (a.1.app c b (subgroupFamily e)).2 c (𝟙 c) h (oneApp G c)⟩
    naturality := fun n m θ => by
      ext a
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext e
      rfl }

/-- Constant fixed points go to constant fixed points at the value at the unit. -/
theorem coinducedFixedPoints_constant
    (hG : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (x g : G.obj c),
      smulApp H G h (mulApp G x g) = mulApp G (smulApp H G h x) g)
    (r : (equivariantHom H G Y).toSSet _⦋0⦌)
    (hr : letI := coinducedModObj (Y := Y) hG
      ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
        smulApp G (equivariantHom H G Y).toSSet g
            ((equivariantHom H G Y).toSSet.map (c.unop.const ⦋0⦌ 0).op r) =
          (equivariantHom H G Y).toSSet.map (c.unop.const ⦋0⦌ 0).op r)
    (hr' : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c),
      smulApp H Y h (Y.map (c.unop.const ⦋0⦌ 0).op (coinducedEval.app _ r)) =
        Y.map (c.unop.const ⦋0⦌ 0).op (coinducedEval.app _ r)) :
    letI := coinducedModObj (Y := Y) hG
    (coinducedFixedPoints hG).app (op ⦋0⦌) (constantFixedPoint r hr) =
      constantFixedPoint (coinducedEval.app _ r) hr' := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext e
  exact NatTrans.naturality_apply coinducedEval _ r

end FusionFieldTheory
