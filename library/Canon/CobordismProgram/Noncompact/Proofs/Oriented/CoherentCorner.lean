import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CoherentPaths

/-!
# Boxes over triangles of coherent transformations

Let points at indices over those of boxes and triangles have one image at an index over that of
edges, the long edge of the triangle and the source of the box.  A coherent transformation has
values on both and two paths to the value on the common edge.  The value on the box preceded by
these paths is a 2-morphism out of the long edge of the value on the triangle, and its constant
families are, up to paths of triangles and of targets, the box of the cobar construction over its
triangle.

## Main definitions and results

* `CobordismProgram.Oriented.lowerArrow`, `upperArrow`, `longArrow`
* `CobordismProgram.Oriented.pathHoArrow_eq`
* `CobordismProgram.Oriented.edgeJoin`, `boxArrow`, `valuePath`
* `CobordismProgram.Oriented.exists_isComposite_lowerSide`
* `CobordismProgram.Oriented.map_δ_pathArrow`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open Canon.InjectiveReplacement (counit unit)

noncomputable section

namespace CobordismProgram.Oriented

/-- The index of boxes. -/
abbrev boxIndex : Local.Index 2 := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 1)

/-- The index of triangles. -/
abbrev topIndex : Local.Index 2 := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 2 0)

/-- The index of edges. -/
abbrev edgeIndex : Local.Index 2 := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)

/-- The lower side of a box. -/
def lowerArrow : boxIndex ⟶ edgeIndex :=
  Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
    ((𝟙 ⦋1⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌)))

/-- The upper side of a box. -/
def upperArrow : boxIndex ⟶ edgeIndex :=
  Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
    ((𝟙 ⦋1⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌)))

/-- The long edge of a triangle. -/
def longArrow : topIndex ⟶ edgeIndex :=
  Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
    ((SimplexCategory.δ (1 : Fin 3), 𝟙 ⦋0⦌) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌)))

/-- The path arrows of the definition of the Calabi–Yau objects are those of the paths. -/
theorem pathHoArrow_eq (S : SimplicialObject SSet.{0}) (γ : Δ[1] ⟶ S _⦋0⦌) :
    pathHoArrow S γ = (pathArrow γ).map (constMap S) := by
  have h₀ := constMap_app_zero_apply S (pathEnd γ 0)
  have h₁ := constMap_app_zero_apply S (pathEnd γ 1)
  refine Eq.trans ?_ (HoArrow.map_mk_pathPoint (constMap S) h₀ h₁ _ _ _ _ _ _ _).symm
  refine congrArg (fun c ↦ (⟨pathEnd γ 0, pathEnd γ 1, SSet.π₀.mk (SSet.yonedaEquiv c)⟩ :
    HoArrow S)) (mapSpace.pathPoint_ext ?_ ?_ ?_ _ _ _ _ _ _ _ _)
  · exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ (S.map k.op).app (op ⦋0⦌) (pathEnd γ 0))
      (Subsingleton.elim _ _)
  · rw [constMap_app_zero, Category.comp_id]
  · rw [constMap_app_zero, Category.comp_id]

/-- The arrow of a path is invertible. -/
theorem isIso_map_pathArrow {S : SimplicialObject SSet.{0}} (hS : IsSegalSpace S)
    (γ : Δ[1] ⟶ S _⦋0⦌) : ((pathArrow γ).map (constMap S)).IsIso := by
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hS) ((pathArrow γ).map (constMap S))
    (p := ⟨pathEnd γ 0⟩) (q := ⟨pathEnd γ 1⟩)
    (constMap_app_zero_apply _ _) (constMap_app_zero_apply _ _)
  have := isIso_of_arrow_pathArrow f _ hf
  exact hf ▸ (HoPoint.isIso_iff f).1 this

/-- Arrows with a common continuation into the source of a path of edges. -/
theorem exists_isComposite_square {S : SimplicialObject SSet.{0}} (hS : IsSegalSpace S)
    {a b : (S _⦋1⦌) _⦋0⦌} (γ : Δ[1] ⟶ S _⦋1⦌) (hγ₀ : intervalVertex 0 ≫ γ = SSet.const a)
    (hγ₁ : intervalVertex 1 ≫ γ = SSet.const b) {u v K J L l : HoArrow S}
    (hu : HoArrow.IsComposite u J K) (hv : HoArrow.IsComposite u (HoArrow.ofEdge a) v)
    (hJ : HoArrow.IsComposite J L
      ((pathArrow (γ ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).map (constMap S)))
    (hK : HoArrow.IsComposite K L l) :
    ∃ w, HoArrow.IsComposite v
      ((pathArrow (γ ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map (constMap S)) w ∧
      HoArrow.IsComposite l (HoArrow.ofEdge b) w := by
  have hend : ∀ (j i : Fin 2) {e : (S _⦋1⦌) _⦋0⦌}, intervalVertex i ≫ γ = SSet.const e →
      pathEnd (γ ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) i =
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) e := fun j i e h ↦ by
    rw [pathEnd, ← Category.assoc, h, SSet.const_comp, SSet.yonedaEquiv_const]
  have c := constMap_app_zero_apply S
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hS) (HoArrow.ofEdge a)
    (p := ⟨edgeSource S a⟩) (q := ⟨edgeTarget S a⟩) rfl rfl
  obtain ⟨fb, hfb⟩ := HoPoint.exists_arrow_eq (hZ := hS) (HoArrow.ofEdge b)
    (p := ⟨edgeSource S b⟩) (q := ⟨edgeTarget S b⟩) rfl rfl
  obtain ⟨fs, hfs⟩ := HoPoint.exists_arrow_eq (hZ := hS)
    ((pathArrow (γ ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).map (constMap S))
    (p := ⟨edgeSource S a⟩) (q := ⟨edgeSource S b⟩) ((c _).trans (hend 0 0 hγ₀))
    ((c _).trans (hend 0 1 hγ₁))
  obtain ⟨ft, hft⟩ := HoPoint.exists_arrow_eq (hZ := hS)
    ((pathArrow (γ ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map (constMap S))
    (p := ⟨edgeTarget S a⟩) (q := ⟨edgeTarget S b⟩) ((c _).trans (hend 1 0 hγ₀))
    ((c _).trans (hend 1 1 hγ₁))
  have sq := HoPoint.comp_eq_comp_of_edgePath γ hγ₀ hγ₁ _ _ rfl rfl f hf fb hfb fs hfs ft hft
  obtain ⟨fu, hfu⟩ := HoPoint.exists_arrow_eq (hZ := hS) u (p := ⟨u.src⟩)
    (q := ⟨edgeSource S a⟩) rfl hv.endpoints.1
  obtain ⟨fJ, hfJ⟩ := HoPoint.exists_arrow_eq (hZ := hS) J (p := ⟨edgeSource S a⟩) (q := ⟨J.tgt⟩)
    (hu.endpoints.1.symm.trans hv.endpoints.1) rfl
  obtain ⟨fK, hfK⟩ := HoPoint.exists_arrow_eq (hZ := hS) K (p := ⟨u.src⟩) (q := ⟨J.tgt⟩)
    hu.endpoints.2.1 hu.endpoints.2.2
  obtain ⟨fL, hfL⟩ := HoPoint.exists_arrow_eq (hZ := hS) L (p := ⟨J.tgt⟩)
    (q := ⟨edgeSource S b⟩) hJ.endpoints.1.symm
    (hJ.endpoints.2.2.symm.trans ((c _).trans (hend 0 1 hγ₁)))
  obtain ⟨fl, hfl⟩ := HoPoint.exists_arrow_eq (hZ := hS) l (p := ⟨u.src⟩)
    (q := ⟨edgeSource S b⟩) (hK.endpoints.2.1.trans hu.endpoints.2.1)
    (hK.endpoints.2.2.trans (hJ.endpoints.2.2.symm.trans ((c _).trans (hend 0 1 hγ₁))))
  obtain ⟨fv, hfv⟩ := HoPoint.exists_arrow_eq (hZ := hS) v (p := ⟨u.src⟩)
    (q := ⟨edgeTarget S a⟩) hv.endpoints.2.1 hv.endpoints.2.2
  rw [← hfu, ← hfJ, ← hfK, HoPoint.isComposite_arrow_iff] at hu
  rw [← hf, ← hfu, ← hfv, HoPoint.isComposite_arrow_iff] at hv
  rw [← hfK, ← hfL, ← hfl, HoPoint.isComposite_arrow_iff] at hK
  rw [← hfJ, ← hfL, ← hfs, HoPoint.isComposite_arrow_iff] at hJ
  refine ⟨HoPoint.arrow (fv ≫ ft), ?_, ?_⟩
  · rw [← hfv, ← hft]
    exact HoPoint.isComposite_arrow fv ft
  · rw [← hfl, ← hfb, HoPoint.isComposite_arrow_iff, ← hK, ← hv, ← hu]
    simp only [Category.assoc]
    rw [sq, ← hJ, Category.assoc]

variable {F Z : Local.Diagram 2} (φ : (coherentNat F Z) _⦋0⦌) {jb jt je : Local.Index 2}
  (Hb : jb ⟶ boxIndex) (Ht : jt ⟶ topIndex) (He : je ⟶ edgeIndex) {lb : jb ⟶ je} {lt : jt ⟶ je}

/-- The value of the maps into the cobar construction at a point. -/
abbrev modelPoint (j : Local.Index 2) (x : (F.obj j) _⦋0⦌) :
    ((Canon.InjectiveReplacement.obj Z).obj j) _⦋0⦌ :=
  (((Bridge.coherentNatIso F Z).hom.app (op ⦋0⦌) φ).app j).app (op ⦋0⦌)
    (x, mapSpace.idSimplex (op ⦋0⦌))

/-- The arrow of the path of the transformation on an arrow to an index of edges. -/
abbrev edgeJoin {j : Local.Index 2} (l : j ⟶ je) (x : (F.obj j) _⦋0⦌) :
    HoArrow (diagramCells Z _⦋1⦌) :=
  (pathArrow (pathMap ((evalEdge l x).app (op ⦋0⦌) φ) ≫ Z.map He)).map (constMap _)

/-- The value at an index of boxes, as a 2-morphism. -/
abbrev boxArrow (b : (F.obj jb) _⦋0⦌) : HoArrow (diagramCells Z _⦋1⦌) :=
  HoArrow.ofEdge (X := diagramCells Z _⦋1⦌)
    ((Z.map Hb).app (op ⦋0⦌) ((coherentNat.evalAt jb b).app (op ⦋0⦌) φ))

/-- The path to a value in the cobar construction, read at a further index. -/
abbrev valuePath {j j' : Local.Index 2} (H : j ⟶ j') (x : (F.obj j) _⦋0⦌) :
    Δ[1] ⟶ (Canon.InjectiveReplacement.obj Z).obj j' :=
  contractPath j (modelPoint φ j x) ≫ (Canon.InjectiveReplacement.obj Z).map H

/-- The ends of the path to a value read at a further index. -/
theorem vertex_valuePath {j j' : Local.Index 2} (H : j ⟶ j') (x : (F.obj j) _⦋0⦌) :
    intervalVertex 0 ≫ valuePath φ H x = SSet.const (((unit Z).app j').app (op ⦋0⦌)
        ((Z.map H).app (op ⦋0⦌) ((coherentNat.evalAt j x).app (op ⦋0⦌) φ))) ∧
      intervalVertex 1 ≫ valuePath φ H x = SSet.const
        (((Canon.InjectiveReplacement.obj Z).map H).app (op ⦋0⦌) (modelPoint φ j x)) := by
  refine ⟨?_, ?_⟩
  · rw [valuePath, ← Category.assoc, (vertex_contractPath j _).1, SSet.const_comp,
      counit_modelValue]
    exact congrArg SSet.const (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((unit Z).naturality H) (op ⦋0⦌)) _).symm
  · rw [valuePath, ← Category.assoc, (vertex_contractPath j _).2, SSet.const_comp]

/-- The constant families on the cells. -/
abbrev unitCells (Z : Local.Diagram 2) :
    diagramCells Z ⟶ diagramCells (Canon.InjectiveReplacement.obj Z) :=
  cellsMap 1 ((Functor.curry.map (unit Z)).app (1 : ℕ))

/-- The constant families on the arrow of a path of edges are the arrow of their path. -/
theorem map_unitCells_pathArrow (γ : Δ[1] ⟶ (diagramCells Z _⦋1⦌) _⦋0⦌) :
    ((pathArrow γ).map (constMap _)).map ((unitCells Z).app (op ⦋1⦌)) =
      (pathArrow (γ ≫ (unit Z).app edgeIndex)).map
        (constMap (diagramCells (Canon.InjectiveReplacement.obj Z) _⦋1⦌)) := by
  rw [HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map]
  rfl

/-- The constant families on the arrow of an edge of indices join the paths to the values. -/
theorem isComposite_edgeJoin (hZ : ∀ d, SSet.KanComplex (Z.obj d)) {j : Local.Index 2}
    {l : j ⟶ je} {j' : Local.Index 2} {H : j ⟶ j'} {c : j' ⟶ edgeIndex}
    (hl : H ≫ c = l ≫ He) (x : (F.obj j) _⦋0⦌) :
    HoArrow.IsComposite ((edgeJoin φ He l x).map ((unitCells Z).app (op ⦋1⦌)))
      ((pathArrow (valuePath φ He ((F.map l).app (op ⦋0⦌) x))).map (constMap _))
      ((pathArrow (valuePath φ H x ≫ (Canon.InjectiveReplacement.obj Z).map c)).map
        (constMap (diagramCells (Canon.InjectiveReplacement.obj Z) _⦋1⦌))) := by
  let W := Canon.InjectiveReplacement.obj Z
  have h := ((isComposite_contractPath hZ l φ x (modelPoint φ j x) rfl).map
    (constSpaceMap (W.map He))).map (constMap (diagramCells W _⦋1⦌))
  rw [pathArrow_map, pathArrow_map, pathArrow_map] at h
  have e₁ : (pathMap ((evalEdge l x).app (op ⦋0⦌) φ) ≫ (unit Z).app je) ≫ W.map He =
      (pathMap ((evalEdge l x).app (op ⦋0⦌) φ) ≫ Z.map He) ≫ (unit Z).app edgeIndex := by
    rw [Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((unit Z).naturality He).symm
  have e₂ : (W.map l).app (op ⦋0⦌) (modelPoint φ j x) =
      modelPoint φ je ((F.map l).app (op ⦋0⦌) x) := map_app_idSimplex _ l x
  have e₃ : (contractPath j (modelPoint φ j x) ≫ W.map l) ≫ W.map He =
      valuePath φ H x ≫ W.map c := by
    rw [valuePath, Category.assoc, Category.assoc, ← W.map_comp, ← W.map_comp, hl]
  rw [e₁, e₂, e₃] at h
  exact Eq.subst (motive := fun q ↦ HoArrow.IsComposite q _ _) (map_unitCells_pathArrow _).symm h

/-- **The box over the triangle in the cobar construction.**  The constant families on the value
on the box preceded by the joins lie over the path from the constant families on the value on the
triangle to the triangle of the cobar construction and the path of the targets of the boxes. -/
theorem exists_isComposite_lowerSide (hZ : ∀ d, SSet.KanComplex (Z.obj d))
    (hM : IsSegalSpace (diagramCells (Canon.InjectiveReplacement.obj Z) _⦋1⦌))
    (hlb : Hb ≫ lowerArrow = lb ≫ He) (hlt : Ht ≫ longArrow = lt ≫ He)
    {b : (F.obj jb) _⦋0⦌} {t : (F.obj jt) _⦋0⦌}
    (h : (F.map lb).app (op ⦋0⦌) b = (F.map lt).app (op ⦋0⦌) t)
    {u v : HoArrow (diagramCells Z _⦋1⦌)}
    (hu : HoArrow.IsComposite u (edgeJoin φ He lb b) (edgeJoin φ He lt t))
    (hv : HoArrow.IsComposite u (boxArrow φ Hb b) v) :
    ∃ w, HoArrow.IsComposite (v.map ((unitCells Z).app (op ⦋1⦌)))
        ((pathArrow (valuePath φ Hb b ≫
          (Canon.InjectiveReplacement.obj Z).map upperArrow)).map (constMap _)) w ∧
      HoArrow.IsComposite
        ((pathArrow (valuePath φ Ht t ≫
          (Canon.InjectiveReplacement.obj Z).map longArrow)).map (constMap _))
        (HoArrow.ofEdge (X := diagramCells (Canon.InjectiveReplacement.obj Z) _⦋1⦌)
          (((Canon.InjectiveReplacement.obj Z).map Hb).app (op ⦋0⦌) (modelPoint φ jb b))) w := by
  let η₁ := (unitCells Z).app (op ⦋1⦌)
  have hv' : HoArrow.IsComposite (u.map η₁)
      (HoArrow.ofEdge ((η₁.app (op ⦋1⦌)).app (op ⦋0⦌) _)) (v.map η₁) :=
    Eq.subst (motive := fun q ↦ HoArrow.IsComposite _ q _) (HoArrow.map_ofEdge η₁ _) (hv.map η₁)
  exact exists_isComposite_square hM (valuePath φ Hb b) (vertex_valuePath φ Hb b).1
    (vertex_valuePath φ Hb b).2 (hu.map η₁) hv' (isComposite_edgeJoin φ He hZ hlb b)
    (h ▸ isComposite_edgeJoin φ He hZ hlt t)

/-- The long edge of the arrow of a path of triangles. -/
theorem map_δ_pathArrow (γ : Δ[1] ⟶ (Canon.InjectiveReplacement.obj Z).obj topIndex) :
    ((pathArrow γ).map
        (constMap (diagramCells (Canon.InjectiveReplacement.obj Z) _⦋2⦌))).map
          ((diagramCells (Canon.InjectiveReplacement.obj Z)).δ 1) =
      (pathArrow (γ ≫ (Canon.InjectiveReplacement.obj Z).map longArrow)).map (constMap _) :=
  (HoArrow.map_map _ _ _).trans
    ((congrArg (fun g ↦ (pathArrow γ).map g)
      (constMap_naturality _).symm).trans ((HoArrow.map_map _ _ _).symm.trans
        (congrArg (fun q : HoArrow (constSimplicialSpace
            ((diagramCells (Canon.InjectiveReplacement.obj Z) _⦋1⦌) _⦋0⦌)) ↦
          q.map (constMap (diagramCells (Canon.InjectiveReplacement.obj Z) _⦋1⦌)))
          (pathArrow_map (((diagramCells (Canon.InjectiveReplacement.obj Z)).δ 1).app (op ⦋0⦌))
            γ))))

end CobordismProgram.Oriented
