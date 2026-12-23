import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CornerEdge
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowDuality
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit

/-!
# The short edges of a corner, read on the two parts of the sides

The triangle on the top of a map out of the corner has as its first side the value of the left
part of the sides at the left short edge, and as its second side the value at the right short
edge, read in one direction.

## Main results

* `CobordismLow.Slices.edgeOf_cornerTop_zero_one`, `edgeOf_cornerTop_one_two`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (mapSpace)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part part_mono pairCorner cornerLeft cornerSides cornerLeft_le
  cornerSides_le cornerBoundary_le)

noncomputable section

namespace CobordismLow.Slices

/-- The vertices of the left short edge lie in the left part of the sides. -/
theorem pairFace_mem_cornerLeft :
    Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))
      (pairFace (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ cornerLeft := by
  have hne : ∀ x, (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)).toOrderHom x ≠ 3 := by decide
  have h3 : (3 : Fin 4) ∉
      (Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))
      (pairFace (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))).1 0 := fun h ↦ by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 h
    exact hne q hq
  exact ⟨⟨⟨pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)),
    fun ⟨_, ha, _⟩ ↦ h3 (ha (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩,
    fun ⟨_, ha, _⟩ ↦ h3 (ha (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩,
    fun ⟨_, ha, _⟩ ↦ h3 (ha (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩

variable {Z : Local.Diagram 2} (b : (mapSpace (part pairCorner).toDiagram Z) _⦋0⦌)

/-- **The first side of the top** is the value of the left part at the left short edge. -/
theorem edgeOf_cornerTop_zero_one :
    edgeOf (diagramCells Z) (cornerTop b) 0 1 =
      cellValue ((mapSpace.precomp (Local.Sub.homOfLE (part_mono
        (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) Z).app (op ⦋0⦌) b)
        (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
        pairFace_mem_cornerLeft :=
  (map_fst_cellValue b _ (h' := pairFace_mem_corner (by decide) (by decide)
    (Or.inr (by decide)))).trans ((cellValue_congr b
      (α' := SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)) (by decide) rfl
      (h' := pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))).trans rfl)

/-- **The second side of the top** is the value at the right short edge. -/
theorem edgeOf_cornerTop_one_two :
    edgeOf (diagramCells Z) (cornerTop b) 1 2 =
      ((((mapSpace.precomp (cornerEdge ≫ Local.Sub.homOfLE (part_mono
        (cornerSides_le.trans cornerBoundary_le))) Z).app (op ⦋0⦌) b).app
          (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app (op ⦋0⦌))
        (cellRead 1 1, mapSpace.idSimplex (op ⦋0⦌)) := by
  let d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)
  let g : Local.Index.mk 1 edgeIndex ⟶ d := ((inv edgeCorep).app d).app (op ⦋0⦌) (cellRead 1 1)
  have hg : edgeRead ≫ forgetLast.map g = (cellRead 1 1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (IsIso.inv_hom_id edgeCorep) d) (op ⦋0⦌)) (cellRead 1 1)
  refine (map_fst_cellValue b _ (h' := pairFace_mem_corner (by decide) (by decide)
    (Or.inr (by decide)))).trans ((cellValue_congr b
      (α' := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide) rfl
      (h' := pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))).trans ?_)
  refine congrArg (fun t ↦ (b.app d).app (op ⦋0⦌) (t, mapSpace.idSimplex (op ⦋0⦌)))
    (Subtype.ext ?_)
  show pairFace _ _ = Local.faceHom edgeVertices (Function.Embedding.refl (Fin 1)) ≫ g
  refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  · have h₁ : g.1 = 𝟙 _ := (Category.id_comp g.1).symm.trans
      ((congrArg Prod.fst hg).trans rfl)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) h₁.symm)
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine SegalGamma.hom_ext fun j ↦ ?_
    show j = Function.extend (fun i : Fin 1 ↦ i.succ) Fin.succ (fun _ ↦ (0 : Fin 2)) j
    induction j using Fin.cases with
    | zero => exact (Function.extend_apply' (f := fun i : Fin 1 ↦ i.succ) Fin.succ
        (fun _ ↦ (0 : Fin 2)) 0 fun ⟨i, h⟩ ↦ Fin.succ_ne_zero i h).symm
    | succ i => exact ((Fin.succ_injective 1).extend_apply _ _ i).symm
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
    have h₀ : g.2.unop 0 = 𝟙 _ := by
      have := congrArg (fun t : DimensionOne.Index.mk 1 1 ⟶ forgetLast.obj d ↦ t.2.unop 0) hg
      exact (Category.comp_id (g.2.unop 0)).symm.trans this
    match i, x with
    | (0 : Fin 2), x =>
      have hx : Local.vertexMap g 0 x = x :=
        congrArg (fun t : ⦋1⦌ ⟶ ⦋1⦌ ↦ t.toOrderHom x) h₀
      show _ = edgeVertices 0 (Local.vertexMap g 0 x)
      rw [hx]
      exact (by decide : ∀ t : Fin 2,
        (SimplexCategory.mkOfLe (n := 3) 2 3 (of_decide_eq_true rfl)).toOrderHom t =
          (![2, 3] : Fin 2 → Fin 4) t) x
    | (1 : Fin 2), x =>
      show _ = edgeVertices 1 (Local.vertexMap g 1 x)
      exact ((by decide : ∀ t : Fin 1, (![1] : Fin 1 → Fin 3) t = 1) _).symm

end CobordismLow.Slices
