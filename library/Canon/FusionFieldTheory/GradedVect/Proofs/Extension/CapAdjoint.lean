/-
The right side of a cap from an adjunction.
-/
import Canon.CobordismGeneral.Values.Proofs.CapGood.Cells
import Canon.CobordismGeneral.Values.Proofs.CapGood.Counit
import Canon.CobordismGeneral.Values.Proofs.CapGood.RightSide
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.CapElements
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CapCriterion
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RimLoops
import Canon.Lemmas.HigherCat.PathSpace

/-!
# The right side of a cap from an adjunction

Read over an edge of the first direction, the sides of the sheared cap are two edges. A universal
cap with the first of them as left short edge has a right adjoint of it as right short edge, up
to an invertible edge at the last end. Right adjoints are unique and invertible edges are paths,
so as soon as the second edge is joined to a right adjoint of the first one by a path fixing the
start, the right side of every such cap is joined to the value on the right side by such a path;
when the loops of edges with the ends of its other end are connected, the path can be taken
constant on the whole boundary.

* `FusionFieldTheory.Extension.lowerEdge`, `upperEdge`: the two edges of a theory.
* `FusionFieldTheory.Extension.exists_rightEdge_of_adjunction`: the right sides are joined.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HigherCat.Bridge HigherBord Canon.Bordism HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (part part_mono Sub.homOfLE pairCorner cornerLeft cornerLeft_le cornerSides
  cornerSides_le cornerBoundary cornerBoundary_le boundary)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Slices (forgetLast appendLast appendLastAdjunction slicedType)
open CobordismGeneral.Generation (cubeIndex cubeWith cubeWith_mono cubeCorner cubeCornerBoundary_le
  cubeUnit_cubeAll_val)
open CobordismGeneral.Values
open FusionFieldTheory.Converse (LoopsConnected π₀_mk_interval)
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Paths

variable {A B : SSet.{0}}

/-- Two paths over one point of the base of a fibration with a common end are joined to one path
over the point. -/
theorem exists_path_over_point (p : A ⟶ B) [Fibration p] {y : B _⦋0⦌} {u v w : A _⦋0⦌}
    (R : (Δ[1] : SSet.{0}) ⟶ A) (hR₀ : intervalVertex 0 ≫ R = SSet.const w)
    (hR₁ : intervalVertex 1 ≫ R = SSet.const v) (hR : R ≫ p = SSet.const y)
    (S : (Δ[1] : SSet.{0}) ⟶ A) (hS₀ : intervalVertex 0 ≫ S = SSet.const v)
    (hS₁ : intervalVertex 1 ≫ S = SSet.const u) (hS : S ≫ p = SSet.const y) :
    ∃ T : (Δ[1] : SSet.{0}) ⟶ A, intervalVertex 0 ≫ T = SSet.const u ∧
      intervalVertex 1 ≫ T = SSet.const w ∧ T ≫ p = SSet.const y := by
  let pt : (Δ[0] : SSet.{0}) ⟶ B := SSet.const y
  have : Fibration (pullback.snd p pt) := fibration_of_isPullback (IsPullback.of_hasPullback p pt)
  have := kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex (pullback p pt) := isFibrant_of_fibration (pullback.snd p pt)
  let lf : ∀ T : (Δ[1] : SSet.{0}) ⟶ A, T ≫ p = SSet.const y → (Δ[1] ⟶ pullback p pt) :=
    fun T hT ↦ pullback.lift T (SSet.stdSimplex.isTerminalObj₀.from _)
      (by
      rw [hT, SSet.comp_const])
  have hmid : intervalVertex 1 ≫ lf R hR = intervalVertex 0 ≫ lf S hS :=
    pullback.hom_ext (by simp only [Category.assoc, lf, pullback.lift_fst, hR₁, hS₀])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h : SSet.π₀.mk (SSet.yonedaEquiv (intervalVertex 1 ≫ lf S hS)) =
      SSet.π₀.mk (SSet.yonedaEquiv (intervalVertex 0 ≫ lf R hR)) :=
    (π₀_mk_interval (lf S hS)).symm.trans
      ((congrArg (fun φ ↦ SSet.π₀.mk (SSet.yonedaEquiv φ)) hmid.symm).trans
        (π₀_mk_interval (lf R hR)).symm)
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ h
  let T : (Δ[1] : SSet.{0}) ⟶ pullback p pt := SSet.yonedaEquiv.symm γ.edge
  refine ⟨T ≫ pullback.fst p pt, ?_, ?_, ?_⟩
  · rw [← Category.assoc, intervalVertex_zero_comp_edge, SSet.const_comp,
      ← SSet.yonedaEquiv_comp]
    simp only [Category.assoc, lf, pullback.lift_fst, hS₁, SSet.yonedaEquiv_const]
  · rw [← Category.assoc, intervalVertex_one_comp_edge, SSet.const_comp,
      ← SSet.yonedaEquiv_comp]
    simp only [Category.assoc, lf, pullback.lift_fst, hR₀, SSet.yonedaEquiv_const]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]

end Paths

/-- The adjunction isomorphism of mapping spaces is natural in the source. -/
theorem precomp_adjointIso_hom {I J : Type} [SmallCategory I] [SmallCategory J] {F : I ⥤ J}
    {G : (I ⥤ SSet.{0}) ⥤ J ⥤ SSet.{0}}
    (adj : (Functor.whiskeringLeft I J SSet.{0}).obj F ⊣ G) {W W' : J ⥤ SSet.{0}} (f : W ⟶ W')
    (A : I ⥤ SSet.{0}) :
    mapSpace.precomp f (G.obj A) ≫ (mapSpace.adjointIso adj W A).hom =
      (mapSpace.adjointIso adj W' A).hom ≫ mapSpace.precomp (Functor.whiskerLeft F f) A :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    adj.homEquiv_naturality_left_symm _ φ

/-- The first short edge of the top, among the sides. -/
def lowerElement : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌ :=
  ⟨_, cornerLeft_le CobordismLow.Slices.pairFace_mem_cornerLeft⟩

/-- The second short edge of the top, among the sides. -/
def upperElement : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌ :=
  ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1),
    by
      have h := mem_cornerSides_rightVertices (l := op ⦋0⦌)
        (𝟙 (Local.Index.mk 1 (cellIndex 1 0)))
      rw [faceMap_rightVertices] at h
      exact (congrArg (part cornerSides).Mem (Category.comp_id _)).mp h⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- A value on the sides of the cap at an edge of the top, read over an edge of the first
direction. -/
abbrev readSides (s : (mapSpace (part (cubeWith 1 pairCorner cornerSides)).toDiagram
      (Local.model C)) _⦋0⦌)
    (z : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌) :
    levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model C)) 1 :=
  (((readEdge 0 cornerSides (Local.model C)).app (op ⦋0⦌)
    ((mapSpace.precomp (cubeSide (cornerSides_le.trans cornerBoundary_le) 1)
      (Local.model C)).app (op ⦋0⦌) s)).app _).app (op ⦋0⦌) (z, mapSpace.idSimplex (op ⦋0⦌))

/-- The edge of a theory of sliced bordisms on the left short edge of the sheared cap. -/
abbrev lowerEdge
    (r : (mapSpace (forgetLast 2 ⋙ fieldBord (slicedType 2)) (Local.model C)) _⦋0⦌) :
    levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model C)) 1 :=
  readSides ((mapSpace.precomp (shearedSides 0) (Local.model C)).app (op ⦋0⦌) r) lowerElement

/-- The edge of a theory of sliced bordisms on the right short edge of the sheared cap. -/
abbrev upperEdge
    (r : (mapSpace (forgetLast 2 ⋙ fieldBord (slicedType 2)) (Local.model C)) _⦋0⦌) :
    levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model C)) 1 :=
  readSides ((mapSpace.precomp (shearedSides 0) (Local.model C)).app (op ⦋0⦌) r) upperElement

/-- The value on the sides at an edge of the top is the value of the map at its face. -/
theorem readSides_ofHom (f : (part (cubeWith 1 pairCorner cornerSides)).toDiagram ⟶ Local.model C)
    (z : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌) :
    readSides (mapSpace.ofHom f) z =
      ((Local.model C).map (eqToHom (sliceIndex (j := 0) _))).app (op ⦋0⦌)
        ((f.app _).app (op ⦋0⦌) (((cubeSide (cornerSides_le.trans cornerBoundary_le) 1).app _).app
          (op ⦋0⦌) (((cubeUnit 1 (part cornerSides).toDiagram).app _).app (op ⦋0⦌) z))) := by
  rw [readSides, mapSpace.precomp_ofHom]
  exact readEdge_ofHom_app _ _ z

/-- The square in the first two directions of a map out of the cube, read in one direction
more. -/
abbrev planeValue (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    mapSpace (forgetLast 2 ⋙ Local.corep (Local.Index.mk 1 (cubeIndex 2))) (Local.model C) ≅
      (diagramCells (appendLast 2 ⋙ Local.model C) _⦋1⦌) _⦋1⦌ :=
  (mapSpace.adjointIso ((appendLastAdjunction 2).whiskerLeft SSet.{0}) _ (Local.model C)).symm ≪≫
    unitValue (appendLast 2 ⋙ Local.model C)

/-- The unit cell is the cell of a square. -/
theorem squareFace_id_eq_eqToHom :
    ∃ e, squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) =
      eqToHom (e : Local.Index.mk 1 Local.unitIndex = Local.Index.mk 1 (cellIndex 1 1)) := by
  have h : Local.unitIndex = cellIndex 1 1 := funext fun i ↦ by fin_cases i <;> rfl
  refine ⟨congrArg (Local.Index.mk 1) h, ?_⟩
  refine Eq.trans ?_ ((vertexIndex_comp_eqToHom (r := 1) (𝟙 Local.unitIndex) h).symm.trans
    ((congrArg (· ≫ _) (Prod.ext rfl rfl :
      Local.vertexIndex 1 (𝟙 Local.unitIndex) = 𝟙 _)).trans (Category.id_comp _)))
  refine congrArg (Local.vertexIndex 1) (funext fun i ↦ ?_)
  rw [Pi.comp_apply, Functor.eqToHom_proj]
  fin_cases i <;> rfl

/-- **The right short edge times the cube is the second short edge of the top.** -/
theorem planeValue_cubeEdgeFace
    (s : (mapSpace (part (cubeWith 1 pairCorner cornerSides)).toDiagram (Local.model C)) _⦋0⦌) :
    (planeValue C).hom.app (op ⦋0⦌)
        ((mapSpace.precomp (cubeEdgeFace 1) (Local.model C)).app (op ⦋0⦌) s) =
      planeEdge (readSides s upperElement) := by
  obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective s
  rw [mapSpace.precomp_ofHom, readSides_ofHom]
  let a := (appendLastAdjunction 2).whiskerLeft SSet.{0}
  have hL : (planeValue C).hom.app (op ⦋0⦌) (mapSpace.ofHom (cubeEdgeFace 1 ≫ f)) =
      ((f.app _).app (op ⦋0⦌)) (((cubeEdgeFace 1).app _).app (op ⦋0⦌)
        (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) ≫
          (appendLastAdjunction 2).unit.app (Local.Index.mk 1 (cellIndex 1 1)))) := by
    have h : (mapSpace.adjointIso a _ (Local.model C)).inv.app (op ⦋0⦌)
        (mapSpace.ofHom (cubeEdgeFace 1 ≫ f)) =
          mapSpace.ofHom (a.homEquiv _ _ (cubeEdgeFace 1 ≫ f)) :=
      NatTrans.ext (funext fun _ ↦ rfl)
    simp only [planeValue, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app_apply]
    rw [h]
    rfl
  obtain ⟨e, he⟩ := exists_rightEdgePoint 1
  obtain ⟨e₁, he₁⟩ := squareFace_id_eq_eqToHom
  obtain ⟨e₂, he₂⟩ := CobordismGeneral.Values.appendLastAdjunction_unit_app
    (Local.Index.mk 1 (cellIndex 1 1))
  rw [hL]
  change _ = ((Local.model C).map (eqToHom planeEdgeIndex)).app (op ⦋0⦌)
    (((Local.model C).map _).app (op ⦋0⦌) _)
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, eqToHom_trans]
  refine Eq.trans ?_
    (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (eqToHom _)) (op ⦋0⦌)) _)
  refine congrArg ((f.app _).app (op ⦋0⦌)) (Subtype.ext ?_)
  change ((cubeEdge 1).app _).app (op ⦋0⦌) _ = (((cubeSide _ 1).app _).app (op ⦋0⦌) _).1 ≫ _
  rw [cubeUnit_cubeSide_val]
  refine Eq.trans ?_ (congrArg (· ≫ eqToHom _) he)
  rw [he₁, he₂, eqToHom_trans]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((cubeEdge 1).naturality (eqToHom ((sliceIndex (j := 0) _).trans planeEdgeIndex))) (op ⦋0⦌))
      (eqToHom e : Local.Index.mk 1 (cubeIndex 2) ⟶
        (forgetLast 2).obj ((lastTwo 1).obj (Local.Index.mk 1 (cellIndex 1 0)))))
  refine congrArg (((cubeEdge 1).app _).app (op ⦋0⦌)) ?_
  change _ = eqToHom e ≫ (forgetLast 2).map (eqToHom _)
  rw [eqToHom_map, eqToHom_trans]

/-- The boundary of the square is the restriction to the boundary of the cube. -/
theorem squareBoundary_planeValue :
    (planeValue C).hom ≫ squareBoundary (appendLast 2 ⋙ Local.model C) =
      sideRestriction C (part (boundary 1 (cubeIndex 2))).ι ≫
        (mapSpace.adjointIso ((appendLastAdjunction 2).whiskerLeft SSet.{0}) _
          (Local.model C)).inv := by
  rw [Iso.eq_comp_inv]
  simp only [planeValue, squareBoundary, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  refine (congrArg (_ ≫ ·) (precomp_adjointIso_hom ((appendLastAdjunction 2).whiskerLeft SSet.{0})
    (part (boundary 1 (cubeIndex 2))).ι (Local.model C))).trans ?_
  exact Iso.inv_hom_id_assoc _ _

/-- The values of a cap on the top are those of its sides. -/
theorem edgeOf_cornerTop_sidesCap
    (b : (mapSpace (part (cubeCorner 1)).toDiagram (Local.model C)) _⦋0⦌) :
    let s := (mapSpace.precomp (sidesCap 0) (Local.model C)).app (op ⦋0⦌) b
    let y := (readEdge 0 pairCorner (Local.model C)).app (op ⦋0⦌)
      ((mapSpace.precomp (cubeAll pairCorner 1) (Local.model C)).app (op ⦋0⦌) b)
    edgeOf _ (cornerTop y) 0 1 = readSides s lowerElement ∧
      edgeOf _ (cornerTop y) 1 2 = readSides s upperElement := by
  obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective b
  have key : ∀ (z : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌)
      (hz : Local.face (d := Local.Index.mk 1 (cellIndex 1 0)) z.1 ∈ pairCorner),
      (((readEdge 0 pairCorner (Local.model C)).app (op ⦋0⦌) (mapSpace.ofHom
        (cubeAll pairCorner 1 ≫ f))).app _).app (op ⦋0⦌)
          ((⟨z.1, hz⟩ : ((part pairCorner).toDiagram.obj _) _⦋0⦌),
            mapSpace.idSimplex (op ⦋0⦌)) =
        readSides (mapSpace.ofHom (sidesCap 0 ≫ f)) z := by
    intro z hz
    rw [readSides_ofHom]
    refine (readEdge_ofHom_app _ _ _).trans (congrArg _ ?_)
    refine congrArg ((f.app _).app (op ⦋0⦌)) (Subtype.ext ?_)
    exact (cubeUnit_cubeAll_val pairCorner 1 _ (op ⦋0⦌) _).trans
      (cubeUnit_cubeSide_val _ 1 _ (op ⦋0⦌) z).symm
  simp only [mapSpace.precomp_ofHom]
  exact ⟨(edgeOf_cornerTop_eq_cellValue _).1.trans (key lowerElement _),
    (edgeOf_cornerTop_eq_cellValue _).2.trans (key upperElement _)⟩

/-- The left short edge of the top is the cube over it in the left sides. -/
theorem cubeSide_lowerElement :
    ((cubeSide (cornerSides_le.trans cornerBoundary_le) 1).app _).app (op ⦋0⦌)
        (((cubeUnit 1 (part cornerSides).toDiagram).app _).app (op ⦋0⦌) lowerElement) =
      ((sidesLeft 0).app _).app (op ⦋0⦌) (leftEdgePoint 1) :=
  Subtype.ext ((cubeUnit_cubeSide_val _ 1 _ (op ⦋0⦌) lowerElement).trans
    (Eq.trans (b := (leftEdgePoint 1).1) (by rfl) rfl))

/-- Maps which agree on the left part have the same left short edge. -/
theorem readSides_lowerElement_congr
    {s s' : (mapSpace (part (cubeWith 1 pairCorner cornerSides)).toDiagram (Local.model C)) _⦋0⦌}
    (h : (mapSpace.precomp (sidesLeft 0) (Local.model C)).app (op ⦋0⦌) s =
      (mapSpace.precomp (sidesLeft 0) (Local.model C)).app (op ⦋0⦌) s') :
    readSides s lowerElement = readSides s' lowerElement := by
  obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective s
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective s'
  rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at h
  have h' := mapSpace.ofHom_injective h
  rw [readSides_ofHom, readSides_ofHom, cubeSide_lowerElement]
  exact congrArg _ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app h' _) (op ⦋0⦌)) (leftEdgePoint 1))

/-- **The right side of a cap from an adjunction.** If the edge of a theory of sliced bordisms on
the right short edge of the sheared cap is joined, fixing its start, to an edge right adjoint to
its edge on the left one, and the loops of edges with the ends of the last end of its square
are connected, then every universal cap with the values of the theory on the left sides has its
right side joined to that of the theory by an edge constant on the boundary. -/
theorem exists_rightEdge_of_adjunction (hC : IsSymmetricMonoidalComplete C)
    (r : (mapSpace (forgetLast 2 ⋙ fieldBord (slicedType 2)) (Local.model C)) _⦋0⦌)
    {x y : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model C)) 0}
    {d : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model C)) 1}
    (hs : startOf (lowerEdge r) = x) (hm : endOf (lowerEdge r) = y)
    (hm' : startOf d = y) (ht : endOf d = x)
    (S : (Δ[1] : SSet.{0}) ⟶
      (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model C) _⦋1⦌) _⦋0⦌)
    (hS₀ : intervalVertex 0 ≫ S = SSet.const (upperEdge r))
    (hS₁ : intervalVertex 1 ≫ S = SSet.const d)
    (hS : S ≫ vertexApp _ (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2) = SSet.const y)
    (adj : valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hC))
        (edgeColumns (isSymmetricMonoidalComplete_edge_model hC)) (lowerEdge r) hs hm ⊣
      valueArr _ _ d hm' ht)
    (hloops : LoopsConnected _ (fibrePoint
      (squareColumns (diagramCells (appendLast 2 ⋙ Local.model C)) (op ⦋0⦌))
      (((diagramCells (appendLast 2 ⋙ Local.model C) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (planeEdge (upperEdge r)))))
    (b : (mapSpace (part (cubeCorner 1)).toDiagram (Local.model C)) _⦋0⦌)
    (hb : SSet.π₀.mk b ∈ presentedCaps (B := (part (cubeCorner 1)).toDiagram) hC
      (cubeAll pairCorner 1))
    (hl : (mapSpace.precomp (sidesLeft 0 ≫ sidesCap 0) (Local.model C)).app (op ⦋0⦌) b =
      (mapSpace.precomp (sidesLeft 0 ≫ shearedSides 0) (Local.model C)).app (op ⦋0⦌) r) :
    ∃ γ : SSet.Edge ((mapSpace.precomp (rightCap 0) (Local.model C)).app (op ⦋0⦌) b)
        ((mapSpace.precomp (rightSliced 0) (Local.model C)).app (op ⦋0⦌) r),
      (sideRestriction C (part (boundary 1 (cubeIndex (0 + 2)))).ι).app (op ⦋1⦌) γ.edge =
        (mapSpace (forgetLast (0 + 2) ⋙ (part (boundary 1 (cubeIndex (0 + 2)))).toDiagram)
          (Local.model C)).σ 0 ((sideRestriction C (part (boundary 1 (cubeIndex (0 + 2)))).ι).app
            (op ⦋0⦌) ((mapSpace.precomp (rightCap 0) (Local.model C)).app (op ⦋0⦌) b)) := by
  let M := Local.model C
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF : Canon.IsInjectivelyFibrant M := Local.isInjectivelyFibrant_model hT
  have hZ : IsSymmetricMonoidalComplete (Functor.curry.obj M) :=
    Local.isSymmetricMonoidalComplete_curry_model hC
  let Z := fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ M
  have hZs : IsSymmetricMonoidalComplete (Functor.curry.obj Z) :=
    isSymmetricMonoidalComplete_edge_model hC
  have hFs : Canon.IsInjectivelyFibrant Z := isInjectivelyFibrant_lastTwo 1 hF
  have hFp : Canon.IsInjectivelyFibrant (appendLast 2 ⋙ M) :=
    hF.of_adjunction ((appendLastAdjunction 2).whiskerLeft SSet.{0})
  have hZp : IsSymmetricMonoidalComplete (Functor.curry.obj (appendLast 2 ⋙ M)) :=
    isSymmetricMonoidalComplete_curry_appendLast hZ
  let sb := (mapSpace.precomp (sidesCap 0) M).app (op ⦋0⦌) b
  let sr := (mapSpace.precomp (shearedSides 0) M).app (op ⦋0⦌) r
  have hsides : (mapSpace.precomp (sidesLeft 0) M).app (op ⦋0⦌) sb =
      (mapSpace.precomp (sidesLeft 0) M).app (op ⦋0⦌) sr :=
    (precomp_app_precomp_app _ _ M b).trans (hl.trans (precomp_app_precomp_app _ _ M r).symm)
  -- the top of the cap
  let yb := (readEdge 0 pairCorner M).app (op ⦋0⦌)
    ((mapSpace.precomp (cubeAll pairCorner 1) M).app (op ⦋0⦌) b)
  have hU : IsUnitCorner yb hZs := by
    refine (mk_mem_capClasses_iff_readEdge hC hZs _).1 ?_
    exact (congrArg (· ∈ capClasses hC) (SSet.mapπ₀_mk _ b)).mp hb
  obtain ⟨h01, h12⟩ := edgeOf_cornerTop_sidesCap b
  have hlow : edgeOf (diagramCells Z) (cornerTop yb) 0 1 = lowerEdge r :=
    h01.trans (readSides_lowerElement_congr hsides)
  let g := upperEdge r
  let gb := readSides sb upperElement
  have hsb : startOf gb = y := by
    refine ((congrArg startOf h12.symm).trans ?_).trans hm
    rw [← hlow]
    exact (IsPinned.levelMap_edge_vertex (cornerTop yb) (by decide : (1 : Fin 3) ≤ 2)).1.trans
      (IsPinned.levelMap_edge_vertex (cornerTop yb) (by decide : (0 : Fin 3) ≤ 1)).2.symm
  obtain ⟨eb, heb, ⟨adjb⟩⟩ := IsUnitSquare.exists_adjunction_valueArr hU rfl
    ((congrArg startOf hlow).trans hs) ((congrArg endOf hlow).trans hm)
    ((congrArg startOf h12).trans hsb) (congrArg endOf h12)
  obtain ⟨eb', ⟨ib⟩, ⟨jb⟩⟩ := id heb
  -- right adjoints are unique
  have hr := edgeRows hZs
  have hc := edgeColumns hZs
  have adjb' : valueArr hr hc (lowerEdge r) hs hm ⊣ valueArr hr hc gb hsb rfl ≫ eb := by
    revert adjb
    generalize edgeOf (diagramCells Z) (cornerTop yb) 0 1 = u at hlow ⊢
    subst hlow
    generalize edgeOf (diagramCells Z) (cornerTop yb) 1 2 = u at h12 ⊢
    subst h12
    exact fun adjb ↦ adjb
  let iR := Bicategory.conjugateIsoEquiv adj adjb' (Iso.refl _)
  have heb' : IsInvertible eb' := ⟨eb, ⟨jb.symm⟩, ⟨ib.symm⟩⟩
  have hcomp := isCompleteSegalSpace_cells_row hZs (1 : ℕ)
  have := fibration_squareColumns_objects hFs
  obtain ⟨v, hvs, hvt, R, hR₀, hR₁, hR, ⟨iv⟩⟩ := exists_edgePath_of_isInvertible hr hc hcomp
    (isCompleteSegalSpace_zeroColumn_diagramCells hZs) d hm' ht heb'
  have hiso : Nonempty (valueArr hr hc v hvs hvt ≅ valueArr hr hc gb hsb rfl) :=
    ⟨iv.symm ≪≫ Bicategory.whiskerRightIso iR eb' ≪≫ Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ ib.symm ≪≫ Bicategory.rightUnitor _⟩
  have harr : HoArrow.ofEdge (X := zeroColumn (diagramCells Z)) v = HoArrow.ofEdge gb :=
    (arrow_edgeClass_valueArr hr hc v hvs hvt).symm.trans
      ((congrArg HoPoint.arrow ((edgeClass_eq_iff hr hc hcomp).2 hiso)).trans
        (arrow_edgeClass_valueArr hr hc gb hsb rfl))
  have := fibration_arrowEndsMap_zeroColumn (fibration_squareColumns_objects hFs)
  obtain ⟨δ, hδ, -⟩ := CobordismGeneral.Algebras.ofEdge_eq_ofEdge_iff.1 harr
  -- the two paths fix the start
  let p := vertexApp (diagramCells Z) (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2)
  have : Fibration p :=
    fibration_vertexApp_fixIndex (Z := lastThree 0 ⋙ M) (show Canon.IsInjectivelyFibrant M from hF)
  let D : (Δ[1] : SSet.{0}) ⟶ (diagramCells Z _⦋1⦌) _⦋0⦌ := SSet.yonedaEquiv.symm δ.edge
  have hgp : p.app (op ⦋0⦌) g = y := by
    refine eq_of_const_eq (K := (diagramCells Z _⦋0⦌) _⦋0⦌) ?_
    rw [← SSet.const_comp, ← hS₀, Category.assoc]
    exact (congrArg (intervalVertex 0 ≫ ·) hS).trans (SSet.comp_const _ _)
  have hD : D ≫ p = SSet.const y := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine hδ.trans ?_
    rw [show edgeSource (zeroColumn (diagramCells Z)) v = y from
      (edgeSource_zeroColumn v).1.trans hvs]
    rfl
  obtain ⟨T₁, hT₁₀, hT₁₁, hT₁y⟩ := exists_path_over_point p S hS₀ hS₁ hS R hR₀ hR₁ hR
  obtain ⟨T₂, hT₂₀, hT₂₁, hT₂y⟩ := exists_path_over_point p T₁ hT₁₀ hT₁₁ hT₁y (SSet.const g)
    (SSet.comp_const _ _) (SSet.comp_const _ _)
    ((SSet.const_comp _ _).trans (congrArg SSet.const hgp))
  obtain ⟨T, hT₀, hT₁, hTy⟩ := exists_path_over_point p T₂ hT₂₀ hT₂₁ hT₂y D
    (intervalVertex_zero_comp_edge δ)
    (intervalVertex_one_comp_edge δ) hD
  -- the squares have one boundary
  let q := squareBoundary (appendLast 2 ⋙ M)
  let ρ := (sideRestriction C (part (boundary 1 (cubeIndex 2))).ι).app (op ⦋0⦌)
  let Φ := (mapSpace.adjointIso ((appendLastAdjunction 2).whiskerLeft SSet.{0})
    (part (boundary 1 (cubeIndex 2))).toDiagram M).inv.app (op ⦋0⦌)
  have hw : Functor.whiskerLeft (forgetLast 2) (part (boundary 1 (cubeIndex 2))).ι ≫
      cubeEdgeFace 1 = cubeEdgeEnds 1 ≫ sidesLeft 0 := (isPushout_cubeSides (n := 1)).w.symm
  have hρ : ∀ s, ρ ((mapSpace.precomp (cubeEdgeFace 1) M).app (op ⦋0⦌) s) =
      (mapSpace.precomp (cubeEdgeEnds 1) M).app (op ⦋0⦌)
        ((mapSpace.precomp (sidesLeft 0) M).app (op ⦋0⦌) s) := fun s ↦
    (precomp_app_precomp_app _ _ M s).trans
      ((congrArg (fun φ ↦ (mapSpace.precomp φ M).app (op ⦋0⦌) s) hw).trans
        (precomp_app_precomp_app _ _ M s).symm)
  have hq : ∀ s, q.app (op ⦋0⦌) (planeEdge (readSides s upperElement)) =
      Φ (ρ ((mapSpace.precomp (cubeEdgeFace 1) M).app (op ⦋0⦌) s)) := fun s ↦ by
    rw [← planeValue_cubeEdgeFace, ← NatTrans.comp_app_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app squareBoundary_planeValue _) _
  have hqq : q.app (op ⦋0⦌) (planeEdge gb) = q.app (op ⦋0⦌) (planeEdge g) := by
    rw [hq, hq, hρ, hρ, hsides]
  have hrow : ((diagramCells (appendLast 2 ⋙ M) _⦋1⦌).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (planeEdge gb) =
        ((diagramCells (appendLast 2 ⋙ M) _⦋1⦌).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (planeEdge g) := by
    have h := congrArg (fun c ↦ (boundaryRows _).app (op ⦋0⦌) c) hqq
    simp only [q, ← NatTrans.comp_app_apply, squareBoundary_rows] at h
    exact congrArg Prod.snd h
  rw [← hrow] at hloops
  obtain ⟨γ, hγ⟩ := exists_edge_squareBoundary hFp hZp (T ≫ M.map (eqToHom planeEdgeIndex))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hT₀).trans (SSet.const_comp _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hT₁).trans (SSet.const_comp _ _)))
    (planeEdge_path (Z := M) T hTy) hqq hloops
  -- back to maps out of the cube
  have hback : ∀ s, (planeValue C).inv.app (op ⦋0⦌) (planeEdge (readSides s upperElement)) =
      (mapSpace.precomp (cubeEdgeFace 1) M).app (op ⦋0⦌) s := fun s ↦ by
    rw [← planeValue_cubeEdgeFace, ← NatTrans.comp_app_apply, Iso.hom_inv_id]
    rfl
  refine ⟨SSet.Edge.mk ((planeValue C).inv.app (op ⦋1⦌) γ.edge) ?_ ?_, ?_⟩
  · exact ((γ.map (planeValue C).inv).src_eq).trans
      ((hback sb).trans (precomp_app_precomp_app _ _ M b))
  · exact ((γ.map (planeValue C).inv).tgt_eq).trans
      ((hback sr).trans (precomp_app_precomp_app _ _ M r))
  · have key : (planeValue C).inv ≫ sideRestriction C (part (boundary 1 (cubeIndex 2))).ι =
        q ≫ (mapSpace.adjointIso ((appendLastAdjunction 2).whiskerLeft SSet.{0})
          (part (boundary 1 (cubeIndex 2))).toDiagram M).hom := by
      rw [Iso.inv_comp_eq, ← Category.assoc, squareBoundary_planeValue, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
    rw [key, NatTrans.comp_app_apply, hγ]
    refine ((NatTrans.naturality_apply _ (SimplexCategory.σ 0).op _).trans ?_)
    refine congrArg ((mapSpace _ M).σ 0) ?_
    rw [← NatTrans.comp_app_apply, ← key, NatTrans.comp_app_apply]
    exact congrArg ρ ((hback sb).trans (precomp_app_precomp_app _ _ M b))

end FusionFieldTheory.Extension
