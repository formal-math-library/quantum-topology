import Canon.CobordismSingularities.Proofs.Looping.SuspensionAction
import Canon.CobordismSingularities.Structured.Proofs.Looping.SuspensionProduct

/-!
# The suspension is the iterated suspension equivariantly

A simplicial group that acts on a diagram acts on its suspension and on its iterated suspension,
on both through the values, and the isomorphism between the two commutes with the actions.

## Main results

* `CobordismSingularities.Looping.isModHom_suspensionIso_hom`
* `CobordismSingularities.Looping.isModHom_suspensionIso_inv`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow CobordismLow.Local

noncomputable section

namespace CobordismSingularities.Looping

variable {d k : ℕ} (G : SSet.{0}) [GrpObj G] (A : Local.Index d ⥤ Mod SSet.{0} G)

/-- The action on a value of a diagram with actions. -/
local instance modObjOfMod (Y : Local.Index d) : ModObj G ((A ⋙ Mod.forget G).obj Y) :=
  (A.obj Y).mod

/-- Its structure maps are equivariant. -/
local instance isModHom_ofMod (Y Y' : Local.Index d) (f : Y ⟶ Y') :
    IsModHom G ((A ⋙ Mod.forget G).map f) :=
  (A.map f).isModHom

/-- **The product with the cell of the tower, on simplices**: the group keeps the morphism and
moves the value. -/
theorem iterSuspProductIso_smulApp (i : ℕ) (X : Local.Index (d + i)) (L : SimplexCategoryᵒᵖ)
    (g : G.obj L) (p : (((iterSusp i).obj (A ⋙ Mod.forget G)).obj X).obj L) :
    letI := iterSuspModObj G (A ⋙ Mod.forget G) i X
    letI q : (pointedProductObj (towerPart (objectPart d) i)
        (restrictIndex (shiftPlace d i) ⋙ A ⋙ Mod.forget G) X).obj L :=
      ((iterSuspProductIso (A ⋙ Mod.forget G) i).hom.app X).app L p
    ((iterSuspProductIso (A ⋙ Mod.forget G) i).hom.app X).app L (smulApp G _ g p) =
      (show (pointedProductObj (towerPart (objectPart d) i)
          (restrictIndex (shiftPlace d i) ⋙ A ⋙ Mod.forget G) X).obj L from
        ⟨(q.1.1, smulApp G ((A ⋙ Mod.forget G).obj _) g q.1.2),
          fun h => (app_smulApp G (A ⋙ Mod.forget G) _ g q.1.2).trans
            (congrArg (smulApp G _ g) (q.2 h))⟩) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine Subtype.ext ?_
    exact congrArg
      (fun q : (pointedProductObj (towerPart (objectPart d) i)
          (restrictIndex (shiftPlace d i) ⋙ A ⋙ Mod.forget G)
            ((tailIndex (d + i)).obj X)).obj L =>
        (headTail (show HeadPair ((iterSusp i).obj (A ⋙ Mod.forget G)) X L from p).1.1 q.1.1,
          q.1.2))
      (ih ((tailIndex (d + i)).obj X)
        (show HeadPair ((iterSusp i).obj (A ⋙ Mod.forget G)) X L from p).1.2)

variable {G A}

/-- A renaming of the last directions keeps the action. -/
theorem eqToHom_smulApp {M : ℕ} {σ σ' : Fin d → Fin M} (e : σ = σ')
    (he : restrictIndex σ ⋙ A ⋙ Mod.forget G = restrictIndex σ' ⋙ A ⋙ Mod.forget G)
    (X : Local.Index M) (L : SimplexCategoryᵒᵖ) (g : G.obj L)
    (a : ((A ⋙ Mod.forget G).obj ((restrictIndex σ).obj X)).obj L) :
    ((eqToHom he).app X).app L (smulApp G ((A ⋙ Mod.forget G).obj _) g a) =
      smulApp G ((A ⋙ Mod.forget G).obj ((restrictIndex σ').obj X)) g
        (((eqToHom he).app X).app L a) := by
  subst e
  rw [eqToHom_refl]
  rfl

variable (G) in
/-- The inverse of an equivariant isomorphism is equivariant. -/
theorem isModHom_inv {M N : SSet.{0}} [ModObj G M] [ModObj G N] (e : M ≅ N)
    (he : IsModHom G e.hom) : IsModHom G e.inv := by
  have hm := (isModHom_iff_smulApp G _ _ _).1 he
  have hi : ∀ L y, e.hom.app L (e.inv.app L y) = y := fun L y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id L) y
  have hh : ∀ L x, e.inv.app L (e.hom.app L x) = x := fun L x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id L) x
  refine (isModHom_iff_smulApp G _ _ _).2 fun L g y => ?_
  refine Eq.trans ?_ (hh L (smulApp G _ g (e.inv.app L y)))
  refine congrArg (e.inv.app L) (Eq.trans ?_ (hm L g (e.inv.app L y)).symm)
  exact congrArg (smulApp G _ g) (hi L y).symm

variable (G A)

/-- **The suspension is the iterated suspension equivariantly.** -/
theorem isModHom_suspensionIso_hom (h : k + d = d + k) (X : Local.Index (d + k)) :
    letI := iterSuspModObj G (A ⋙ Mod.forget G) k X
    letI : ModObj G ((cubeProductUnitOnBoundary h (A ⋙ Mod.forget G)).obj X) :=
      ((cubeProductUnitOnBoundaryMod G k h A).obj X).mod
    IsModHom G ((suspensionIso h (A ⋙ Mod.forget G)).hom.app X) := by
  let _ := iterSuspModObj G (A ⋙ Mod.forget G) k X
  let _ : ModObj G ((cubeProductUnitOnBoundary h (A ⋙ Mod.forget G)).obj X) :=
    ((cubeProductUnitOnBoundaryMod G k h A).obj X).mod
  refine (isModHom_iff_smulApp G _ _ _).2 fun L g p => ?_
  refine (congrArg (fun q => ((pointedProductIso (eqToIso (towerIndex_morphismIndex_zero d k))
    (mem_looped_towerIndex d k) (eqToIso (restrictIndex_shiftPlace_comp h _))).hom.app X).app L q)
      (iterSuspProductIso_smulApp G A k X L g p)).trans (Subtype.ext (Prod.ext rfl ?_))
  exact eqToHom_smulApp (shiftPlace_eq_lastDirection h) (restrictIndex_shiftPlace_comp h _) X L g _

/-- Its inverse is equivariant. -/
theorem isModHom_suspensionIso_inv (h : k + d = d + k) (X : Local.Index (d + k)) :
    letI := iterSuspModObj G (A ⋙ Mod.forget G) k X
    letI : ModObj G ((cubeProductUnitOnBoundary h (A ⋙ Mod.forget G)).obj X) :=
      ((cubeProductUnitOnBoundaryMod G k h A).obj X).mod
    IsModHom G ((suspensionIso h (A ⋙ Mod.forget G)).inv.app X) := by
  let _ := iterSuspModObj G (A ⋙ Mod.forget G) k X
  let _ : ModObj G ((cubeProductUnitOnBoundary h (A ⋙ Mod.forget G)).obj X) :=
    ((cubeProductUnitOnBoundaryMod G k h A).obj X).mod
  exact isModHom_inv G ((suspensionIso h (A ⋙ Mod.forget G)).app X)
    (isModHom_suspensionIso_hom G A h X)

end CobordismSingularities.Looping
