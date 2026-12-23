import Canon.CobordismGeneral.Values.Proofs.CapGood.Shapes
import Canon.CobordismGeneral.Values.Proofs.Reversed.Sections
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Slice

/-!
# The plane of three directions

The cells of a diagram on three directions at last index zero are those of the diagram read in its
first two directions.  Under this identification an edge of the last two directions over an edge
of the first is itself a square of the plane.

## Main definitions and results

* `CobordismGeneral.Values.planeIso`: the identification.
* `CobordismGeneral.Values.planeIso_sliceIso_edge`: edges over an edge as plane squares.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange (diagramTriple sliceIso)

noncomputable section

namespace CobordismGeneral.Values

/-- The index of a level of the plane of three directions. -/
abbrev planeLevel (a b : SimplexCategory) : Fin 3 → SimplexCategory :=
  (DualPart.replaceFunctor 0 3).obj (a, (cellIndexFunctor 2 3).obj (b, ⦋0⦌))

/-- A level of the plane has the index of the two directions with a zero appended. -/
theorem planeLevel_eq (a b : SimplexCategory) :
    planeLevel a b = (appendZeroFunctor 2 1).obj ((cellIndexFunctor 1 2).obj (a, b)) :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- The identifications of indices are natural. -/
theorem planeLevel_naturality {a a' b b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    eqToHom (planeLevel_eq a b).symm ≫
      (DualPart.replaceFunctor 0 3).map (Prod.mkHom f ((cellIndexFunctor 2 3).map
        (Prod.mkHom g (𝟙 ⦋0⦌)))) =
      (appendZeroFunctor 2 1).map ((cellIndexFunctor 1 2).map (Prod.mkHom f g)) ≫
        eqToHom (planeLevel_eq a' b').symm := by
  have he : ∀ {x y : Fin 3 → SimplexCategory} (h : x = y) i,
      eqToHom h i = eqToHom (congrFun h i) := fun h i ↦ by subst h; rfl
  funext i
  rw [Pi.comp_apply, Pi.comp_apply, he, he]
  fin_cases i <;> exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The index of a level of the plane, as an index of the diagram. -/
def planeIndexIso (a b : SimplexCategory) :
    (((1 : ℕ), op (planeLevel a b)) : Local.Index 3) ≅
      (Slices.appendLast 2).obj (Local.Index.mk 1 ((cellIndexFunctor 1 2).obj (a, b))) :=
  Iso.prod (Iso.refl _) (eqToIso (planeLevel_eq a b).symm).op

variable (Z : Local.Diagram 3)

/-- **The plane of a diagram on three directions** is the cells of its first two. -/
def planeIso : plane (diagramTriple Z) ≅ diagramCells (Slices.appendLast 2 ⋙ Z) :=
  NatIso.ofComponents (fun a ↦ NatIso.ofComponents
    (fun b ↦ Z.mapIso (planeIndexIso a.unop b.unop))
    fun {b b'} g ↦ by
      refine (Z.map_comp _ _).symm.trans (Eq.trans (congrArg Z.map ?_) (Z.map_comp _ _))
      refine Prod.ext ?_ (Quiver.Hom.unop_inj ?_)
      · exact (Category.id_comp _).trans rfl
      · exact planeLevel_naturality (𝟙 _) g.unop)
    fun {a a'} f ↦ by
      refine NatTrans.ext (funext fun b ↦ ?_)
      refine (Z.map_comp _ _).symm.trans (Eq.trans (congrArg Z.map ?_) (Z.map_comp _ _))
      refine Prod.ext ?_ (Quiver.Hom.unop_inj ?_)
      · exact (Category.id_comp _).trans rfl
      · have h := planeLevel_naturality f.unop (𝟙 b.unop)
        erw [(cellIndexFunctor 2 3).map_id] at h
        exact h

/-- **An edge over an edge of the first direction is a square of the plane.** -/
theorem planeIso_sliceIso_edge
    (e : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 1) :
    (((planeIso Z).hom.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((((sliceIso Z).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e) = planeEdge e := by
  refine (NatTrans.comp_app_apply
    (((sliceIso Z).inv.app (op ⦋1⦌)).app (op ⦋0⦌))
    (((planeIso Z).hom.app (op ⦋1⦌)).app (op ⦋1⦌)) _ _).symm.trans ?_
  refine congrArg (fun t : Z.obj _ ⟶ Z.obj _ ↦ t.app (op ⦋0⦌) e) ?_
  refine (Z.map_comp _ _).symm.trans (congrArg Z.map ?_)
  have h₃ : ∀ {x y : (Fin 3 → SimplexCategory)ᵒᵖ} (h : x = y),
      (Prod.mkHom (CategoryStruct.id (obj := SegalGamma) (1 : ℕ)) (eqToHom h) :
        (((1 : ℕ), x) : Local.Index 3) ⟶ ((1 : ℕ), y)) = eqToHom (congrArg (Prod.mk _) h) :=
    fun h ↦ by subst h; rfl
  simp only [planeIndexIso, eqToIso.hom, Iso.prod_hom, Iso.op_hom]
  simp [eqToHom_app, eqToHom_op]
  erw [h₃, h₃, eqToHom_trans]

end CobordismGeneral.Values
