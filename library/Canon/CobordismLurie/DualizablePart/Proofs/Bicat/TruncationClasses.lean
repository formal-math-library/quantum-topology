import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.Classes
import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.NamedPairing
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.FirstDirection

/-!
# Classes of morphisms of the truncation to one direction

For the truncation to one direction of a 3-fold space, the component of a morphism among the cells
of the bar construction is the class of the arrow it comes from.

## Main results

* `CobordismLurie.DualizablePart.raise_barClass`
* `CobordismLurie.DualizablePart.arrClass_eq_edgeClassOf`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (truncOne truncArrowClass edgeClassOf edgeLevelMap truncEdge
  truncLevel isSymmetricMonoidalComplete_truncOne cells_one_truncOne hom_three_ext)

noncomputable section

namespace CobordismLurie.DualizablePart

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidalComplete A)

/-- The cells of the bar construction of the truncation, as those of the bar construction. -/
def truncCells (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    (deloopingSpace (truncOne A)).cells 1 ⟶ (deloopingSpace A).cells 1 :=
  eqToHom (cells_one_truncOne A)

/-- **The component of a morphism of the truncation, raised, is the class of its arrow.** -/
theorem raise_barClass {p q : gammaLevel (hoDiagram (truncOne A)) 1} (f : p ⟶ q) :
    raise (SSet.mapπ₀ (((truncCells A).app (op ⦋1⦌)).app (op ⦋1⦌))
        (barClass (isSymmetricMonoidalComplete_truncOne hA) f)) =
      SSet.mapπ₀ (((deloopingCells A one_pos).app (op ⦋1⦌)).app (op ⦋0⦌))
        (truncArrowClass hA f) := by
  have h : ((truncCells A).app (op ⦋1⦌)).app (op ⦋1⦌) = eqToHom (congrArg
      (fun W : SimplicialObject (SimplicialObject SSet.{0}) => (W _⦋1⦌) _⦋1⦌)
      (cells_one_truncOne A)) := by
    rw [truncCells, eqToHom_app, eqToHom_app]
  unfold barClass truncArrowClass
  rw [h]
  generalize (levelArrow (isSymmetricMonoidalComplete_truncOne hA).1 f).edgeClass = c
  obtain ⟨e, rfl⟩ := c.mk_surjective
  refine ((congrArg (fun c => raise (SSet.mapπ₀ _ c)) (SSet.mapπ₀_mk _ _)).trans
    ((congrArg raise (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _))).trans ?_
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ e)).trans (SSet.mapπ₀_mk _ _)).symm
  refine congrArg SSet.π₀.mk ?_
  let K : Fin 3 → SimplexCategory := truncLevel fun j : Fin 1 =>
    (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋1⦌) j.succ
  let σ : K ⟶ truncLevel ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) :=
    (appendZeroFunctor 2 1).map ((appendZeroFunctor 1 1).map (barIndexIso.app (⦋1⦌, ⦋1⦌)).hom)
  have hK : (cellIndexFunctor 1 (3 + 1)).obj (⦋1⦌, ⦋1⦌) =
      (Canon.MultiSimplex.cons 3).obj (⦋1⦌, K) := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  let D := deloopingSpace A
  let J := joinFirstLevel (SegalGamma.ofSimplex ⋙ A)
  have h₁ : (((barSpaceIso (truncOne A)).inv.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) e =
      (D.map ((Canon.MultiSimplex.cons 3).map (Prod.mkHom (𝟙 ⦋1⦌) σ)).op).app (op ⦋0⦌) e :=
    congrArg (fun k => k.app (op ⦋0⦌) e) (J.naturality σ.op)
  have h₂ : eqToHom (congrArg
      (fun W : SimplicialObject (SimplicialObject SSet.{0}) => (W _⦋1⦌) _⦋1⦌)
      (cells_one_truncOne A)) = D.map (eqToHom hK).op := by
    rw [eqToHom_op, eqToHom_map]
    rfl
  refine (congrArg ((D.map _).app (op ⦋0⦌)) (Eq.trans
    (congrArg (fun k => (ConcreteCategory.hom (k.app (op ⦋0⦌)))
      ((((barSpaceIso (truncOne A)).inv.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) e)) h₂)
    (congrArg ((D.map (eqToHom hK).op).app (op ⦋0⦌)) h₁))).trans ?_
  refine ((congrArg ((D.map _).app (op ⦋0⦌)) (map_map_app_point D _ _ _)).trans
    (map_map_app_point D _ _ _)).trans ?_
  refine Eq.trans ?_ (deloopingCells_app_map A one_pos ⦋1⦌ ⦋0⦌ truncEdge e).symm
  let e' : (D.obj (op ((Canon.MultiSimplex.cons 3).obj
      (⦋1⦌, truncLevel ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))))) _⦋0⦌ := e
  refine congrArg (fun v => (D.map (Quiver.Hom.op v)).app (op ⦋0⦌) e') ?_
  funext i
  have key : ∀ {a b : Fin (3 + 1) → SimplexCategory} (h : a = b) (i : Fin (3 + 1)),
      eqToHom h i = eqToHom (congrFun h i) := fun h i => by subst h; rfl
  refine (congrArg₂ (· ≫ ·) (key _ i) (congrArg₂ (· ≫ ·) (key hK i) rfl)).trans ?_
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  | ⟨2, _⟩ => exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _
  | ⟨3, _⟩ => exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _

/-- The class of an arrow is that of its morphism of the homotopy category. -/
theorem arrClass_eq_edgeClassOf (hX : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {x y : (A.obj (1 : ℕ)).Obj} (a : ((A.obj (1 : ℕ)).homSpace x y).Obj) :
    arrClass hX (deloopingCells A one_pos) a =
      SSet.mapπ₀ (((deloopingCells A one_pos).app (op ⦋1⦌)).app (op ⦋0⦌))
        (edgeClassOf hX (hoCat.homMk a)) := by
  refine (arrClass_eq hX _ a).trans (Eq.symm ?_)
  refine (congrArg (fun c => SSet.mapπ₀ _ (SSet.mapπ₀ (edgeLevelMap _) c))
    (FusionFieldTheory.Dualizable.arrowClass_homMk hX a)).trans ?_
  refine ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _)).trans ?_
  refine congrArg SSet.π₀.mk (congrArg _ ?_)
  exact congrArg (fun v => ((A.obj (1 : ℕ)).map (Quiver.Hom.op v)).app (op ⦋0⦌) _)
    (hom_three_ext rfl (Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _)
      (Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _))

end CobordismLurie.DualizablePart
