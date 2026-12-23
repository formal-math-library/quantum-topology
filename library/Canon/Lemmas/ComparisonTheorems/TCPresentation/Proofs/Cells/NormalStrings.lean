import Canon.Bridge.Proofs.TensorCat.TC.Flip
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.VerticesLift
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.PointClass

/-!
# Normal strings

A string of level diagrams is normal when its edges from each vertex to itself are identities, with
identity comparisons.  Every string is isomorphic to a normal one, and isomorphic normal points are
equal; the cells of finite tensor categories are normal.

## Main definitions

* `ComparisonTheorems.TCPresentation.constPoints`: the constant points of a diagram of strings.
* `ComparisonTheorems.TCPresentation.normalMorita`: the diagram of normal strings of the Morita
  3-category.
* `ComparisonTheorems.TCPresentation.normalMoritaCellData`: its cell data.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.LevelCondition

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k]

/-- The constant points of a diagram of strings. -/
def constPoints (C : LevelCondition k) : PointClass C.stringDiagram where
  mem {γ a} x := ∃ L : C.Obj γ.card (Fin (a.unop.len + 1)), x = constString L
  map_mem := fun _ _ _ ↦ by
    rintro ⟨L, rfl⟩
    exact ⟨_, restrictStrings_constString L _ _ _⟩

variable {C : LevelCondition k}

/-- Every string is isomorphic to one with constant vertices. -/
theorem isNormalForm_constPoints : (constPoints C).strings.IsNormalForm where
  exists_iso {X} x := by
    have h := exists_lift_vertices (C := C) (m := X.1.card) (P := Fin (X.2.1.unop.len + 1))
      (Q := Fin 1) (κ := Empty) (R := Fin (X.2.2.unop.len + 1)) id Function.injective_id
      (fun j ↦ j.elim) x (fun i ↦ constString (x.1 i))
      (fun i ↦ (C.stringIncl _).mapIso (LevelString.nonempty_iso_of_subsingleton _ _).some)
      fun _ j ↦ j.elim
    obtain ⟨y, u, hy, -⟩ := h
    refine ⟨y, fun i ↦ ⟨x.1 (i.unop.toOrderHom 0), ?_⟩, ⟨u⟩⟩
    refine Eq.trans ?_ (hy (i.unop.toOrderHom 0))
    have hi : i.unop.toOrderHom = OrderHom.const _ (i.unop.toOrderHom 0) :=
      OrderHom.ext _ _ (funext fun q ↦ congrArg _ (Subsingleton.elim (α := Fin 1) q 0))
    exact congrArg (fun f ↦ (restrictStrings (C := C) (ColourMap.id _) OrderHom.id f).obj y) hi
  eq_of_iso := by
    rintro γ a x y hx hy ⟨e⟩
    have key : ∀ {z : C.stringDiagram.obj (γ, a, op ⦋0⦌)}, (constPoints C).strings.mem z →
        ∃ L : C.Obj γ.card (Fin (a.unop.len + 1)), z = constString L := fun {z} hz ↦ by
      obtain ⟨L, hL⟩ := hz (𝟙 _)
      refine ⟨L, Eq.trans ?_ hL⟩
      exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor (C.stringDiagram.map_id _)) z).symm
    obtain ⟨L, rfl⟩ := key hx
    obtain ⟨L', rfl⟩ := key hy
    exact congrArg constString (congrFun (fst_eq e.hom) 0)

variable (k) in
/-- The diagram of normal strings of the Morita 3-category. -/
def normalMorita : TensorMoritaDiagram.{w} :=
  (constPoints (moritaCondition k)).strings.diagram

/-- The diagram of normal strings is a diagram of strings. -/
theorem normalMorita.isStringDiagram : (normalMorita k).IsStringDiagram :=
  StringClass.isStringDiagram isNormalForm_constPoints moritaCondition.isStringDiagram

variable (k) in
/-- The points of the cells of finite tensor categories are constant. -/
theorem hasCells_constPoints [PerfectField k] :
    PointClass.HasCells (moritaCellData k) (constPoints (moritaCondition k)) where
  obj _ := ⟨_, rfl⟩
  bimodule _ := ⟨_, rfl⟩
  bimoduleComp _ _ := ⟨_, rfl⟩
  objProd _ := ⟨_, rfl⟩
  bimoduleProd _ := ⟨_, rfl⟩

variable (k) in
/-- The cells of finite tensor categories in the diagram of normal strings. -/
def normalMoritaCellData [PerfectField k] : TensorMoritaCellData k (normalMorita k) :=
  PointClass.cellData (hasCells_constPoints k) isNormalForm_constPoints

/-- The exchange of the two points takes the pair of a product of finite tensor categories to that
of the product with the factors exchanged. -/
theorem normalMorita.restrGamma_exchange_objProd [PerfectField k]
    {C C' Q : FiniteTensorCat.{w, w, w + 1} k} (e : FiniteTensorCat.ExternalProduct C C' Q) :
    ((normalMorita k).restrGamma exchangePoints 0 0).obj ((normalMoritaCellData k).objProd e) =
      (normalMoritaCellData k).objProd e.flip :=
  Subtype.ext (TensorMoritaCellData.restrGamma_exchange_objProd e)

end ComparisonTheorems.TCPresentation

end
