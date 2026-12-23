import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPoints
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CirclePairing
import Canon.CobordismProgram.Retract.Proofs.Double.Steps
import Canon.CobordismProgram.Retract.Proofs.Formal.Empty
import Canon.CobordismProgram.Retract.Proofs.Formal.Labels
import Canon.CobordismProgram.Retract.Proofs.Formal.WallInput
import Canon.CobordismProgram.Retract.Proofs.Minus.Defs

/-!
# The half-interval from the crossing

Cells of a diagram whose marked faces lie in a part give maps of the pointed shapes into the
diagram with the part collapsed.  Read so, the cells from the double of the half-interval to the
crossing show that the composite of the positive part and the double is an equivalence at the
crossing, and so the half-interval is seen as an equivalence when the crossing and its source are.

## Main definitions

* `CobordismProgram.Retract.arrowMap S x hx`: an arrow with source in a part, collapsed.
* `CobordismProgram.Retract.halfMap n`: the half-interval out of the arrow with collapsed source.

## Main results

* `CobordismProgram.Retract.isEquivFor_halfMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord CobordismLow
  CobordismLow.Local CobordismLow.Local.DiagonalCylinder

noncomputable section

namespace CobordismProgram.Retract

open CobordismLow.Slices (elementMap elementHomotopy corepMap_elementMap)

variable {n : ℕ} {F G : Diagram (n + 1)} (S : Sub F)

/-- A vertex in the part goes to the point of the collapsed diagram. -/
theorem elementMap_inl_of_mem {d : Index (n + 1)} {x : (F.obj d) _⦋0⦌} (hx : S.Mem x) :
    elementMap x ≫ pushout.inl S.ι (toPoint _) = toPoint _ ≫ pushout.inr _ _ := by
  have e : elementMap x = elementMap (F := S.toDiagram) ⟨x, hx⟩ ≫ S.ι :=
    (CobordismGeneral.Slices.elementMap_comp (F := S.toDiagram) ⟨x, hx⟩ S.ι).symm
  rw [e, Category.assoc, pushout.condition, ← Category.assoc]
  exact congrArg (· ≫ _) (point_hom_ext _ _)

/-- An arrow whose source lies in the part, out of the arrow with collapsed source. -/
def arrowMap (x : (F.obj (rowIndex n 1 ⦋1⦌)) _⦋0⦌)
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _ x)) : pointedArrow n ⟶ collapse S.ι :=
  collapseMap (elementMap (F := S.toDiagram) ⟨_, hx⟩) (elementMap x)
    ((corepMap_elementMap (rowEdge n 1 sourceEnd) x).trans
      (CobordismGeneral.Slices.elementMap_comp (F := S.toDiagram) ⟨_, hx⟩ S.ι).symm)

variable {S}

/-- An arrow on the arrow. -/
theorem inl_arrowMap {x : (F.obj (rowIndex n 1 ⦋1⦌)) _⦋0⦌}
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _ x)) :
    pushout.inl _ _ ≫ arrowMap S x hx = elementMap x ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

/-- An arrow on the point. -/
theorem inr_arrowMap {x : (F.obj (rowIndex n 1 ⦋1⦌)) _⦋0⦌}
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _ x)) :
    pushout.inr _ _ ≫ arrowMap S x hx = pushout.inr _ _ :=
  (pushout.inr_desc _ _ _).trans (Category.id_comp _)

/-- A map out of the arrow with collapsed source is an arrow when it is one on the arrow. -/
theorem eq_arrowMap {f : pointedArrow n ⟶ collapse S.ι} {x : (F.obj (rowIndex n 1 ⦋1⦌)) _⦋0⦌}
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _ x))
    (hl : pushout.inl _ _ ≫ f = elementMap x ≫ pushout.inl _ _)
    (hr : pushout.inr _ _ ≫ f = pushout.inr _ _) : f = arrowMap S x hx :=
  collapse_hom_ext (hl.trans (inl_arrowMap hx).symm) (hr.trans (inr_arrowMap hx).symm)

/-- Equal arrows give equal maps. -/
theorem arrowMap_congr {x y : (F.obj (rowIndex n 1 ⦋1⦌)) _⦋0⦌} (e : x = y)
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _ x))
    (hy : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _ y)) :
    arrowMap S x hx = arrowMap S y hy := by
  subst e
  rfl

/-- An arrow followed by a map of collapsed diagrams is the arrow of the image. -/
theorem arrowMap_collapseMap {T : Sub G} {φ : S.toDiagram ⟶ T.toDiagram} {ψ : F ⟶ G}
    (w : S.ι ≫ ψ = φ ≫ T.ι) {x : (F.obj (rowIndex n 1 ⦋1⦌)) _⦋0⦌}
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _ x))
    (hy : T.Mem ((G.map (rowEdge n 1 sourceEnd)).app _ ((ψ.app _).app _ x))) :
    arrowMap S x hx ≫ collapseMap φ ψ w = arrowMap T ((ψ.app _).app _ x) hy := by
  refine eq_arrowMap hy ?_ ?_
  · rw [← Category.assoc, inl_arrowMap hx, Category.assoc, inl_collapseMap,
      ← Category.assoc, CobordismGeneral.Slices.elementMap_comp]
  · rw [← Category.assoc, inr_arrowMap hx, inr_collapseMap]

/-- The homotopy of an edge restricts along a map of indices to that of its image. -/
theorem corepMap_elementHomotopy {d d' : Index (n + 1)} (f : d ⟶ d') (g : (F.obj d) _⦋1⦌) :
    Functor.whiskerRight (corepMap f) (tensorRight (Δ[1] : SSet.{0})) ≫ elementHomotopy g =
      elementHomotopy ((F.map f).app _ g) := by
  ext e l z
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp f z.1) l) _).trans ?_
  refine congrArg ((F.map z.1).app l) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.yonedaEquiv.eq_symm_apply.2
      (show SSet.yonedaEquiv (SSet.yonedaEquiv.symm g ≫ F.map f) = (F.map f).app _ g by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])) l) z.2)

/-- The homotopy of an edge of a part is one of the diagram. -/
theorem elementHomotopy_ι {d : Index (n + 1)} {g : (F.obj d) _⦋1⦌} (hg : S.Mem g) :
    elementHomotopy (F := S.toDiagram) ⟨g, hg⟩ ≫ S.ι = elementHomotopy g :=
  rfl

/-- An edge of arrows with sources in the part, out of the pointed cylinder. -/
def cylinderMap (g : (F.obj (rowIndex n 1 ⦋1⦌)) _⦋1⦌)
    (hg : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _ g)) :
    pointedCylinder n ⟶ collapse S.ι :=
  collapseMap (elementHomotopy (F := S.toDiagram) ⟨_, hg⟩) (elementHomotopy g)
    ((corepMap_elementHomotopy (rowEdge n 1 sourceEnd) g).trans (elementHomotopy_ι hg).symm)

/-- The start of the cylinder of an edge. -/
theorem cylinderStart_cylinderMap {g : (F.obj (rowIndex n 1 ⦋1⦌)) _⦋1⦌}
    (hg : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _ g))
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _
      ((F.obj _).map (SimplexCategory.δ (1 : Fin 2)).op g))) :
    cylinderStart n ≫ cylinderMap g hg = arrowMap S _ hx := by
  refine eq_arrowMap hx ?_ ?_
  · have h : start (row n 1 ⦋1⦌) ≫ elementHomotopy g =
        elementMap ((F.obj _).map (SimplexCategory.δ (1 : Fin 2)).op g) :=
      NatTrans.ext (funext (CobordismLow.Slices.ι_elementHomotopy
        (SSet.Edge.mk g rfl rfl)).1)
    rw [cylinderStart, cylinderMap, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
      ← Category.assoc, h]
  · rw [cylinderStart, cylinderMap, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
      Category.id_comp, Category.id_comp]

/-- The end of the cylinder of an edge. -/
theorem cylinderFinish_cylinderMap {g : (F.obj (rowIndex n 1 ⦋1⦌)) _⦋1⦌}
    (hg : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _ g))
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _
      ((F.obj _).map (SimplexCategory.δ (0 : Fin 2)).op g))) :
    cylinderFinish n ≫ cylinderMap g hg = arrowMap S _ hx := by
  refine eq_arrowMap hx ?_ ?_
  · have h : finish (row n 1 ⦋1⦌) ≫ elementHomotopy g =
        elementMap ((F.obj _).map (SimplexCategory.δ (0 : Fin 2)).op g) :=
      NatTrans.ext (funext (CobordismLow.Slices.ι_elementHomotopy
        (SSet.Edge.mk g rfl rfl)).2)
    rw [cylinderFinish, cylinderMap, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
      ← Category.assoc, h]
  · rw [cylinderFinish, cylinderMap, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
      Category.id_comp, Category.id_comp]

/-- A triangle whose first edge lies in the part, out of the pointed triangle. -/
def triangleMap (s : (F.obj (rowIndex n 1 ⦋2⦌)) _⦋0⦌)
    (hs : S.Mem ((F.map (rowEdge n 1 (SimplexCategory.δ (2 : Fin 3)))).app _ s)) :
    pointedTriangle n ⟶ collapse S.ι :=
  collapseMap (elementMap (F := S.toDiagram) ⟨_, hs⟩) (elementMap s)
    ((corepMap_elementMap (rowEdge n 1 (SimplexCategory.δ (2 : Fin 3))) s).trans
      (CobordismGeneral.Slices.elementMap_comp (F := S.toDiagram) ⟨_, hs⟩ S.ι).symm)

/-- The short edge of a triangle. -/
theorem triangleShort_triangleMap {s : (F.obj (rowIndex n 1 ⦋2⦌)) _⦋0⦌}
    (hs : S.Mem ((F.map (rowEdge n 1 (SimplexCategory.δ (2 : Fin 3)))).app _ s))
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _
      ((F.map (rowEdge n 1 (SimplexCategory.δ (0 : Fin 3)))).app _ s))) :
    triangleShort n ≫ triangleMap s hs = arrowMap S _ hx := by
  refine eq_arrowMap hx ?_ ?_
  · rw [triangleShort, triangleMap, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
      ← Category.assoc, rowMap, corepMap_elementMap]
  · rw [triangleShort, triangleMap, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
      Category.id_comp, Category.id_comp]

/-- The long edge of a triangle. -/
theorem triangleLong_triangleMap {s : (F.obj (rowIndex n 1 ⦋2⦌)) _⦋0⦌}
    (hs : S.Mem ((F.map (rowEdge n 1 (SimplexCategory.δ (2 : Fin 3)))).app _ s))
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _
      ((F.map (rowEdge n 1 (SimplexCategory.δ (1 : Fin 3)))).app _ s))) :
    triangleLong n ≫ triangleMap s hs = arrowMap S _ hx := by
  refine eq_arrowMap hx ?_ ?_
  · rw [triangleLong, triangleMap, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
      ← Category.assoc, rowMap, corepMap_elementMap]
  · rw [triangleLong, triangleMap, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
      Category.id_comp, Category.id_comp]

/-- A pair of labels with the first in the part, on the collapsed pair. -/
def pairLeg (t : (F.obj (rowIndex n 2 ⦋1⦌)) _⦋0⦌)
    (h₀ : S.Mem ((F.map (rowLabel n (SegalGamma.segalMorphism 2 0) ⦋1⦌)).app _ t)) :
    collapsedPair n ⦋1⦌ ⟶ collapse S.ι :=
  pushout.desc (elementMap t ≫ pushout.inl _ _) (pushout.inr _ _) (by
    rw [← Category.assoc, firstLabel, labelMap, corepMap_elementMap]
    exact elementMap_inl_of_mem S h₀)

/-- A pair of labels with the first and the sources in the part, out of the pointed pair. -/
def pairMap (t : (F.obj (rowIndex n 2 ⦋1⦌)) _⦋0⦌)
    (h₀ : S.Mem ((F.map (rowLabel n (SegalGamma.segalMorphism 2 0) ⦋1⦌)).app _ t))
    (hs : S.Mem ((F.map (rowEdge n 2 sourceEnd)).app _ t)) :
    pointedPair n ⟶ collapse S.ι :=
  pushout.desc (pairLeg t h₀) (pushout.inr _ _) (by
    refine collapse_hom_ext ?_ ?_
    · rw [pairSource, ← Category.assoc, inl_collapseMap, pairLeg, Category.assoc,
        pushout.inl_desc, ← Category.assoc, rowMap, corepMap_elementMap,
        elementMap_inl_of_mem S hs, ← Category.assoc]
      exact congrArg (· ≫ _) (point_hom_ext _ _)
    · rw [pairSource, ← Category.assoc, inr_collapseMap, pairLeg, pushout.inr_desc,
        ← Category.assoc, point_hom_ext (pushout.inr _ _ ≫ toPoint _) (𝟙 _), Category.id_comp])

/-- The second label of a pair. -/
theorem pairSecond_pairMap {t : (F.obj (rowIndex n 2 ⦋1⦌)) _⦋0⦌}
    (h₀ : S.Mem ((F.map (rowLabel n (SegalGamma.segalMorphism 2 0) ⦋1⦌)).app _ t))
    (hs : S.Mem ((F.map (rowEdge n 2 sourceEnd)).app _ t))
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _
      ((F.map (rowLabel n (SegalGamma.segalMorphism 2 1) ⦋1⦌)).app _ t))) :
    pairSecond n ≫ pairMap t h₀ hs = arrowMap S _ hx := by
  refine eq_arrowMap hx ?_ ?_
  · rw [pairSecond, pairMap, ← Category.assoc, inl_collapseMap, Category.assoc, pushout.inl_desc,
      secondIn, pairLeg, Category.assoc, pushout.inl_desc, ← Category.assoc, secondLabel,
      labelMap, corepMap_elementMap]
  · rw [pairSecond, pairMap, ← Category.assoc, inr_collapseMap, pushout.inr_desc]

/-- The union of a pair. -/
theorem pairUnion_pairMap {t : (F.obj (rowIndex n 2 ⦋1⦌)) _⦋0⦌}
    (h₀ : S.Mem ((F.map (rowLabel n (SegalGamma.segalMorphism 2 0) ⦋1⦌)).app _ t))
    (hs : S.Mem ((F.map (rowEdge n 2 sourceEnd)).app _ t))
    (hx : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _
      ((F.map (rowLabel n (SegalGamma.ofFun (m' := 1) ![1, 1]) ⦋1⦌)).app _ t))) :
    pairUnion n ≫ pairMap t h₀ hs = arrowMap S _ hx := by
  refine eq_arrowMap hx ?_ ?_
  · rw [pairUnion, pairMap, ← Category.assoc, inl_collapseMap, Category.assoc, pushout.inl_desc,
      unionIn, pairLeg, Category.assoc, pushout.inl_desc, ← Category.assoc,
      labelMap, corepMap_elementMap]
  · rw [pairUnion, pairMap, ← Category.assoc, inr_collapseMap, pushout.inr_desc]

/-- Membership passes along equal composites. -/
theorem mem_map_map {d d₁ d₂ d' : Index (n + 1)} {f : d ⟶ d₁} {g : d₁ ⟶ d'} {f' : d ⟶ d₂}
    {g' : d₂ ⟶ d'} (e : f ≫ g = f' ≫ g') {l : SimplexCategoryᵒᵖ} {x : (F.obj d).obj l}
    (hx : S.Mem ((F.map f').app l x)) : S.Mem ((F.map g).app l ((F.map f).app l x)) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (((F.map_comp f g).symm.trans (congrArg F.map e)).trans
      (F.map_comp f' g')) l) x
  exact (congrArg S.Mem h).mpr (S.mem_app g' hx)

/-- Edges compose. -/
theorem rowEdge_comp {r : ℕ} {a b c : SimplexCategory} (g : a ⟶ b) (g' : b ⟶ c) :
    rowEdge n r g' ≫ rowEdge n r g = rowEdge n r (g ≫ g') :=
  (vertexIndex_comp r _ _).trans (congrArg (vertexIndex r)
    (((consFunctor n).map_comp _ _).symm.trans
      (congrArg (consFunctor n).map
        ((Prod.sectL SimplexCategory (zeroIndex n)).map_comp g g').symm)))

/-- Edges commute with maps of labels. -/
theorem rowEdge_rowLabel {r r' : ℕ} {a b : SimplexCategory}
    (f : @Quiver.Hom SegalGamma _ r r') (g : a ⟶ b) :
    rowEdge n r g ≫ rowLabel n f a = rowLabel n f b ≫ rowEdge n r' g :=
  Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The source of an end of an edge with source in the part. -/
theorem mem_source_face {g : (F.obj (rowIndex n 1 ⦋1⦌)) _⦋1⦌}
    (hg : S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _ g)) (i : Fin 2) :
    S.Mem ((F.map (rowEdge n 1 sourceEnd)).app _
      ((F.obj (rowIndex n 1 ⦋1⦌)).map (SimplexCategory.δ i).op g)) := by
  rw [NatTrans.naturality_apply]
  exact S.mem_map _ hg

/-- A two-label bordism is on the negative side when both labels are. -/
theorem mem_minusSub_of_labels {a : SimplexCategory}
    {p : ((wallDiagram n).obj (rowIndex n 2 a)) _⦋0⦌}
    (h : ∀ γ : Fin 2, (minusSub n).Mem (((wallDiagram n).map
      (rowLabel n (SegalGamma.segalMorphism 2 γ) a)).app (op ⦋0⦌) p)) :
    (minusSub n).Mem p := by
  rw [mem_minusSub_iff]
  intro β z hz
  have h' := h β
  rw [mem_minusSub_iff, wallDiagram_map_rowLabel] at h'
  refine h' (0 : Fin 1) z (Set.mem_iUnion₂.2 ⟨β, ?_, hz⟩)
  fin_cases β <;> rfl

/-- The frames of the crossing and of the half-interval give one graph. -/
theorem graphInf_crossingFrame (n : ℕ) :
    (StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin (n + 1)))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
        (rowBox n (a := ⦋1⦌) (outerPair 0)) (ContinuousLinearMap.proj 0) (1 / 2) PUnit.unit
        (crossingFrame n)).graphInf =
      (StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin (n + 1)))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
        (rowBox n (a := ⦋1⦌) (outerPair 0)) (ContinuousLinearMap.proj 0) (1 / 2) PUnit.unit
        ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans
          (halfIntervalFrame n).repr.symm.toLinearEquiv)).graphInf := by
  rw [graphInf_graphBox_eq_cellGraph _ _ (fun i => ?_),
    graphInf_graphBox_eq_cellGraph _ _ (fun i => ?_)]
  · show (halfIntervalFrame n).repr.symm (EuclideanSpace.single (finRotate (n + 1) i) 1) = _
    rw [OrthonormalBasis.repr_symm_single, halfIntervalFrame, OrthonormalBasis.reindex_apply,
      Equiv.symm_apply_apply, EuclideanSpace.basisFun_apply]
  · refine PiLp.ext fun j => ?_
    show (Pi.single (finRotate (n + 1) i) 1 : Fin (n + 1) → ℝ) (finRotate (n + 1) j) =
      EuclideanSpace.single i (1 : ℝ) j
    simp [Pi.single_apply, PiLp.single_apply]

/-- The positive part of the crossing is the half-interval. -/
theorem plusPart_crossing (n : ℕ) :
    ((Functor.uncurry.map (PBordFrWallGamma.plusPart n (n + 1))).app
      (rowIndex n 1 ⦋1⦌)).app (op ⦋0⦌) (PBordFrWallGamma.crossing n) = halfInterval n := by
  have hI : (PBordFrWallGamma.crossing n).1.1.1 = (halfInterval n).1.1.1 := rfl
  have hc : ∀ β : Fin 1, (PBordFrWallGamma.crossing n).1.1.2 β =
      (StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin (n + 1)))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
        (rowBox n (a := ⦋1⦌) (outerPair 0)) (ContinuousLinearMap.proj 0) (1 / 2) PUnit.unit
        (crossingFrame n)).graphInf := fun _ => rfl
  have hh : ∀ β : Fin 1, (halfInterval n).1.1.2 β =
      (StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin (n + 1)))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
        (rowBox n (a := ⦋1⦌) (outerPair 0)) (ContinuousLinearMap.proj 0) (1 / 2) PUnit.unit
        ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans
          (halfIntervalFrame n).repr.symm.toLinearEquiv)).graphInf ∩
        GraphInf.halfSpace _ _ _ _ := fun _ => rfl
  refine (show _ = StableWallTuple.plus (PBordFrWallGamma.crossing n) from rfl).trans ?_
  refine Subtype.ext (Subtype.ext (Prod.ext hI (funext fun (β : Fin 1) => ?_)))
  exact (congrArg (· ∩ GraphInf.halfSpace _ _ _ _)
    ((hc β).trans (graphInf_crossingFrame n))).trans (hh β).symm

/-- The source of the half-interval is empty. -/
theorem mem_emptySub_halfInterval (n : ℕ) :
    (emptySub n).Mem (((bdryDiagram n).map (rowEdge n 1 sourceEnd)).app (op ⦋0⦌)
      (halfInterval n)) := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Functor.uncurry.map (PBordFrWallGamma.plusPart n (n + 1))).naturality
      (rowEdge n 1 sourceEnd)) (op ⦋0⦌)) (PBordFrWallGamma.crossing n)
  rw [← plusPart_crossing]
  exact (congrArg (emptySub n).Mem e).mp
    (((plusMinus n).app (rowIndex n 1 ⦋0⦌)).app (op ⦋0⦌) ⟨_, mem_minusSub_crossing_source n⟩).2

/-- The map out of the arrow with collapsed source given by the half-interval. -/
def halfMap (n : ℕ) : pointedArrow n ⟶ collapse (emptySub n).ι :=
  arrowMap (emptySub n) (halfInterval n) (mem_emptySub_halfInterval n)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- **From the crossing to the half-interval.** -/
theorem isEquivFor_halfMap (hC : IsTarget C) (hx : IsEquivFor C (crossingMap n))
    (hm : IsEquivFor C (minusPointMap n)) : IsEquivFor C (halfMap n) := by
  obtain ⟨g₁, s, t, g₂, e₁, e₁', m₁, ms, mt, et, mt', e₂, e₂', m₂⟩ := exists_doubleCells n
  have hsrc : ∀ {u : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌} {v : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌},
      sourceEnd ≫ u = v ≫ SimplexCategory.δ (2 : Fin 3) →
        (minusSub n).Mem (((wallDiagram n).map (rowEdge n 1 sourceEnd)).app (op ⦋0⦌)
          (((wallDiagram n).map (rowEdge n 1 u)).app (op ⦋0⦌) s)) := fun {u v} e =>
    mem_map_map (S := minusSub n) (f' := rowEdge n 1 (SimplexCategory.δ (2 : Fin 3)))
      (g' := rowEdge n 1 v) ((rowEdge_comp _ u).trans ((congrArg (rowEdge n 1) e).trans
        (rowEdge_comp v _).symm)) ms
  have mfirst : (minusSub n).Mem
      (((wallDiagram n).map (rowEdge n 2 sourceEnd)).app (op ⦋0⦌) t) := by
    refine mem_minusSub_of_labels fun γ => ?_
    fin_cases γ
    · exact mem_map_map (S := minusSub n)
        (f' := rowLabel n (SegalGamma.segalMorphism 2 0) ⦋1⦌) (g' := rowEdge n 1 sourceEnd)
        (rowEdge_rowLabel _ _) mt
    · refine (congrArg (minusSub n).Mem ?_).mpr mt'
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        ((((wallDiagram n).map_comp _ _).symm.trans (congrArg (wallDiagram n).map
          (rowEdge_rowLabel (SegalGamma.segalMorphism 2 1) sourceEnd))).trans
            ((wallDiagram n).map_comp _ _)) (op ⦋0⦌)) t
  have hj : IsEquivFor C (arrowMap (minusSub n) (PBordFrWallGamma.crossing n)
      (mem_minusSub_crossing_source n)) :=
    IsEquivFor.collapse_map hC (i := rowMap n 1 sourceEnd) (i' := (minusSub n).ι)
      (φ := minusPointMap n) (ψ := crossingMap n)
      ((corepMap_elementMap (rowEdge n 1 sourceEnd) _).trans
      (CobordismGeneral.Slices.elementMap_comp (F := (minusSub n).toDiagram)
        (⟨_, mem_minusSub_crossing_source n⟩ : ((minusSub n).toDiagram.obj _).obj (op ⦋0⦌))
        (minusSub n).ι).symm) hm hx
  -- The last cylinder, the strands, the triangle and the first cylinder.
  have h₂ : IsEquivFor C (cylinderFinish n ≫ cylinderMap g₂ m₂) :=
    (cylinderFinish_cylinderMap m₂ (mem_source_face m₂ 0)).trans
      (arrowMap_congr e₂' _ (mem_minusSub_crossing_source n)) ▸ hj
  have h₂' : IsEquivFor C (pairSecond n ≫ pairMap t mt mfirst) := by
    rw [pairSecond_pairMap mt mfirst mt',
      ← arrowMap_congr e₂ (mem_source_face m₂ 1) mt', ← cylinderStart_cylinderMap m₂]
    exact (isEquivFor_cylinder hC).2 h₂
  have h₁ : IsEquivFor C (triangleShort n ≫ triangleMap s ms) := by
    have hmem := hsrc (u := SimplexCategory.δ (0 : Fin 3)) (v := targetEnd) (by decide)
    rw [triangleShort_triangleMap ms hmem, ← arrowMap_congr et (et.symm ▸ hmem) hmem,
      ← pairUnion_pairMap mt mfirst]
    exact isEquivFor_pairUnion hC h₂'
  have h₁' : IsEquivFor C (cylinderFinish n ≫ cylinderMap g₁ m₁) := by
    have hmem := hsrc (u := SimplexCategory.δ (1 : Fin 3)) (v := sourceEnd) (by decide)
    rw [cylinderFinish_cylinderMap m₁ (mem_source_face m₁ 0), arrowMap_congr e₁' _ hmem,
      ← triangleLong_triangleMap ms]
    exact isEquivFor_triangleLong hC h₁
  have hjq : arrowMap (minusSub n) (PBordFrWallGamma.crossing n) (mem_minusSub_crossing_source n) ≫
      plusCollapse n = halfMap n :=
    (arrowMap_collapseMap (φ := plusMinus n) rfl _
      (plusPart_crossing n ▸ mem_emptySub_halfInterval n)).trans
      (arrowMap_congr (plusPart_crossing n) _ _)
  have hcup : IsEquivFor C (halfMap n ≫ doubleCollapse n) := by
    have h := (isEquivFor_cylinder hC).2 h₁'
    rw [cylinderStart_cylinderMap m₁ (mem_source_face m₁ 1),
      arrowMap_congr e₁ _ (e₁ ▸ mem_source_face m₁ 1)] at h
    refine (congrArg (IsEquivFor C) ?_).mpr h
    exact arrowMap_collapseMap (φ := doubleEmpty n) rfl _ (e₁ ▸ mem_source_face m₁ 1)
  exact hjq ▸ isEquivFor_of_retraction (.of_isLocal isLocal_doubleCollapse_plusCollapse hC) hj
    (by rwa [← Category.assoc, hjq])

end CobordismProgram.Retract
