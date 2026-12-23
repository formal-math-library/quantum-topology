import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.LevelPaths
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.RowPaths

/-!
# The isomorphisms of a homotopy

The value of a map at a cell is a point of every space of cells over its objects. A family of
edges from the values of one map to those of another, constant over the objects, gives a path
between these points. At a cell with no steps this is an isomorphism, natural in the first number,
and at a cell with one step these isomorphisms conjugate the two values.

## Main definitions

* `HigherFusion.ObjectsSpan.valueAt`: the value at a cell, as a cell over its objects.
* `HigherFusion.EdgeHomotopy.homotopyPath`: the path at a cell.
* `HigherFusion.EdgeHomotopy.rowMorphism`: the morphism at a cell with no steps.

## Main results

* `HigherFusion.EdgeHomotopy.map_rowMorphism`: naturality in the first number.
* `HigherFusion.EdgeHomotopy.homMk_pairsChart_comp`: conjugation at a step.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink FusionFieldTheory
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
  {μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X} {a b : ℕ} {o : Fin (a + 1) → X.Obj}

/-- The restriction of a value in the first number. -/
theorem const_unnestedMap_curry {a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (w : S.obj (op (biIndex a b))) :
    (SSet.const ((unnestedMap X a b).app (op ⦋0⦌)
        ((μ.app (op (biIndex a b))).app (op ⦋0⦌) w)) : (Δ[0] : SSet.{0}) ⟶ _) ≫
      (X.curry.map θ.op).app (op (arrowIndex b)) =
    SSet.const ((unnestedMap X a' b).app (op ⦋0⦌) ((μ.app (op (biIndex a' b))).app (op ⦋0⦌)
      (S.map (biHom (K := biIndex a b) θ (𝟙 ⦋b⦌)).op w))) := by
  rw [← cancel_mono (nestedMap X a' b), Category.assoc, nestedMap_fst, ← Category.assoc,
    SSet.const_comp, SSet.const_comp, SSet.const_comp]
  refine congrArg SSet.const ?_
  refine (congrArg (fun t => (((truncation 2 1).obj X).map _).app (op ⦋0⦌) t)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (unnestedMap_nestedMap X a b) (op ⦋0⦌))
      _)).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (μ.naturality _) (op ⦋0⦌)) w).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (unnestedMap_nestedMap X a' b) (op ⦋0⦌))
      _).symm

namespace ObjectsSpan

variable (N : ObjectsSpan X o)

/-- A map with the objects as its vertices lies over the objects. -/
theorem comp_vertices_eq {A : SSet.{0}} {e : A ⟶ (X.curry.obj (op ⦋a⦌)).obj (op (arrowIndex b))}
    {t : A ⟶ Δ[0]}
    (h : ∀ v, e ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app (op (arrowIndex b)) =
      t ≫ (X.objPoint (o v)).app (op (arrowIndex b))) :
    e ≫ N.vertices.app (op (arrowIndex b)) = t ≫ N.objects.app (op (arrowIndex b)) := by
  have := (N.proj_incl b).mono
  rw [← cancel_mono (vertexPower.lift (op ⦋a⦌) fun v => (N.proj v).app (op (arrowIndex b)))]
  refine vertexPower.hom_ext (a := op ⦋a⦌) fun v => ?_
  exact ((Category.assoc _ _ _).trans (congrArg (e ≫ ·)
    (NatTrans.congr_app (N.vertices_proj v) _))).trans ((h v).trans
      ((Category.assoc _ _ _).trans (congrArg (t ≫ ·)
        (NatTrans.congr_app (N.objects_proj v) _))).symm)

/-- A map over the objects has the objects as its vertices. -/
theorem comp_curry_eq {A : SSet.{0}} {e : A ⟶ (X.curry.obj (op ⦋a⦌)).obj (op (arrowIndex b))}
    {t : A ⟶ Δ[0]}
    (h : e ≫ N.vertices.app (op (arrowIndex b)) = t ≫ N.objects.app (op (arrowIndex b)))
    (v : Fin (a + 1)) :
    e ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app (op (arrowIndex b)) =
      t ≫ (X.objPoint (o v)).app (op (arrowIndex b)) :=
  ((Category.assoc _ _ _).trans (congrArg (e ≫ ·)
    (NatTrans.congr_app (N.vertices_proj v) _))).symm.trans
      ((congrArg (· ≫ (N.proj v).app _) h).trans ((Category.assoc _ _ _).trans
        (congrArg (t ≫ ·) (NatTrans.congr_app (N.objects_proj v) _))))

variable (μ) in
/-- The value at a cell has the objects as its vertices. -/
theorem const_unnestedMap_vertices (w : S.obj (op (biIndex a b))) (hw : IsOver μ o w) :
    (SSet.const ((unnestedMap X a b).app (op ⦋0⦌)
        ((μ.app (op (biIndex a b))).app (op ⦋0⦌) w)) : (Δ[0] : SSet.{0}) ⟶ _) ≫
      N.vertices.app (op (arrowIndex b)) = 𝟙 _ ≫ N.objects.app (op (arrowIndex b)) := by
  refine N.comp_vertices_eq fun v => ?_
  refine (const_unnestedMap_curry _ w).trans (Eq.trans ?_ (Category.id_comp _).symm)
  rw [← cancel_mono (nestedMap X 0 b), SSet.const_comp]
  refine Eq.trans ?_ (SSet.const_comp _ _).symm
  exact congrArg SSet.const ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (unnestedMap_nestedMap X 0 b) (op ⦋0⦌)) _).trans (hw v).symm)

variable (μ) in
/-- **The value at a cell, as a cell over its objects.** -/
def valueAt (w : S.obj (op (biIndex a b))) (hw : IsOver μ o w) :
    (N.space.obj (op (arrowIndex b))) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (N.const_unnestedMap_vertices μ w hw))

/-- Maps with equal values at a cell give one point. -/
theorem valueAt_congr {w : S.obj (op (biIndex a b))}
    (e : μ.app (op (biIndex a b)) = μ'.app (op (biIndex a b))) (hw : IsOver μ o w)
    (hw' : IsOver μ' o w) : N.valueAt μ w hw = N.valueAt μ' w hw' := by
  refine congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ ?_ rfl)
  rw [e]

/-- **The point of a value goes to the value in the fillers.** -/
theorem cellsAt_valueAt (ν : S ⋙ discrete ⟶ (truncation 2 1).obj X)
    (hν : μ ≫ rowsMap 0 _ = ν ≫ rowsMap 0 _) (w : S.obj (op (biIndex a b)))
    (hw : IsOver μ o w) (hw' : IsOver ν o w) :
    (cellsAt μ N w hw).app (op ⦋0⦌) (N.valueAt ν w hw') =
      ((fillerLift (rowsMap 0 _) μ ν hν).app (op (biIndex a b))).app (op ⦋0⦌) w :=
  fillersAt_point 0 μ w (ι := nestedMap X a b) (π := fun v : Fin (a + 1) => N.projCorner b v)
    N.projCorner_fst (projCorner_snd μ N w hw) ν hν _
    (ConcreteCategory.congr_hom (NatTrans.congr_app (unnestedMap_nestedMap X a b) (op ⦋0⦌)) _)
    (N.const_unnestedMap_vertices ν w hw')

/-- The value at a cell restricted in the second number. -/
theorem map_valueAt (w : S.obj (op (biIndex a b))) (hw : IsOver μ o w) {b' : ℕ}
    (φ : ⦋b'⦌ ⟶ ⦋b⦌) :
    (N.space.map ((consFunctor 1).map ((φ, 𝟙 _) :
        ((⦋b'⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋b⦌, zeroIndex 1))).op).app (op ⦋0⦌) (N.valueAt μ w hw) =
      N.valueAt μ (S.map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) φ).op w) (hw.map μ φ) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.lift_map (N.const_unnestedMap_vertices μ w hw) _ _ _
    (NatTrans.naturality _ _).symm (NatTrans.naturality _ _).symm).trans
      (hoPullback.lift_congr _ ?_ (Category.id_comp _))
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  have h : unnestedMap X a b ≫ (X.curry.obj (op ⦋a⦌)).map ((consFunctor 1).map ((φ, 𝟙 _) :
      ((⦋b'⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
        (⦋b⦌, zeroIndex 1))).op =
      ((truncation 2 1).obj X).map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) φ).op ≫
        unnestedMap X a b' := by
    rw [← cancel_mono (nestedMap X a b'), Category.assoc, nestedMap_snd, ← Category.assoc,
      unnestedMap_nestedMap, Category.id_comp, Category.assoc, unnestedMap_nestedMap,
      Category.comp_id]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans ?_
  exact congrArg ((unnestedMap X a b').app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (μ.naturality _) (op ⦋0⦌)) w).symm

end ObjectsSpan

variable {N : ObjectsSpan X o}

/-- The vertex of the object of a row is the value at the row. -/
theorem IsRow.objZero_eq {u : S.obj (op (biIndex a 0))} {A : N.space.Obj} (hA : IsRow μ N u A)
    (hu : IsOver μ o u) : N.space.objZero A = N.valueAt μ u hu :=
  (ObjectsSpan.isComponentInclusion_cellsAt μ N u hu).injective _
    (hA.2.trans (N.cellsAt_valueAt μ rfl u hu hu).symm)

/-- An object over the value at a row is that of the row. -/
theorem isRow_of_objZero_eq {u : S.obj (op (biIndex a 0))} {A : N.space.Obj} (hu : IsOver μ o u)
    (h : N.space.objZero A = N.valueAt μ u hu) : IsRow μ N u A :=
  ⟨hu, (congrArg _ h).trans (N.cellsAt_valueAt μ rfl u hu hu)⟩

/-- Maps with equal values over the objects and at a row have one object there. -/
theorem IsRow.of_app_eq {u : S.obj (op (biIndex a 0))} {A : N.space.Obj}
    (h₀ : μ.app (op (biIndex 0 0)) = μ'.app (op (biIndex 0 0)))
    (e : μ.app (op (biIndex a 0)) = μ'.app (op (biIndex a 0))) (hA : IsRow μ N u A) :
    IsRow μ' N u A :=
  isRow_of_objZero_eq (hA.1.of_app_eq h₀) ((hA.objZero_eq hA.1).trans (N.valueAt_congr e _ _))

section Pairs

variable (N) (μ) (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)
  (w : S.obj (op (biIndex a 1))) (hw : IsOver μ o w) {A T : N.space.Obj}
  (hA : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
  (hT : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)

include hA hT in
/-- The value at a cell with one step has the rows as its ends. -/
theorem const_valueAt_ends {ν : S ⋙ discrete ⟶ (truncation 2 1).obj X}
    (hν : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = ν.app k) (hw' : IsOver ν o w) :
    (SSet.const (N.valueAt ν w hw') : (Δ[0] : SSet.{0}) ⟶ _) ≫
      (lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 1)) =
    𝟙 _ ≫ (lift (N.space.objPoint A) (N.space.objPoint T)).app (op (zeroIndex 1)) := by
  have key : ∀ (r : Fin 2) (P : N.space.Obj),
      IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op w) P →
      (SSet.const (N.valueAt ν w hw') : (Δ[0] : SSet.{0}) ⟶ _) ≫
        (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op (zeroIndex 1)) =
      (N.space.objPoint P).app (op (zeroIndex 1)) := fun r P hP => by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    refine (N.map_valueAt w hw' (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).trans ?_
    exact ((hP.objZero_eq hP.1).trans (N.valueAt_congr (hν (op (biIndex a 0)) (.inr rfl)) _ _)).symm
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans (key 0 A hA)
  · exact (Category.assoc _ _ _).trans (key 1 T hT)

/-- The first object of the chart of a step is the value of the first map. -/
theorem pairsChart_self :
    (pairsChart μ μ' h N w hw A T hA hT).self = SSet.yonedaEquiv (hoPullback.lift
      (const_valueAt_ends μ N w hA hT (fun _ _ => rfl) hw)) := by
  refine (pairsChart μ μ' h N w hw A T hA hT).incl.injective _
    ((pairsChart μ μ' h N w hw A T hA hT).self_eq.trans ?_)
  exact (fillersAt_point 1 (arrowSelf μ) w
    (π := fun r : Fin 2 => rowsCorner μ (fun r => pairRow μ N w hw r) r)
    (rowsCorner_fst μ _ _ _ (pairRow_fst μ N w hw))
    (rowsCorner_snd μ w _ _ (pairRow_snd μ N w hw A T hA hT)) (arrowSelf μ) rfl _
    (N.cellsAt_valueAt μ rfl w hw hw) _).symm

/-- The second object of the chart of a step is the value of the second map. -/
theorem pairsChart_other :
    (pairsChart μ μ' h N w hw A T hA hT).other = SSet.yonedaEquiv (hoPullback.lift
      (const_valueAt_ends μ N w hA hT h (hw.of_app_eq (h (op (biIndex 0 1)) (.inl rfl))))) := by
  refine (pairsChart μ μ' h N w hw A T hA hT).incl.injective _
    ((pairsChart μ μ' h N w hw A T hA hT).other_eq.trans ?_)
  exact (fillersAt_point 1 (arrowSelf μ) w
    (π := fun r : Fin 2 => rowsCorner μ (fun r => pairRow μ N w hw r) r)
    (rowsCorner_fst μ _ _ _ (pairRow_fst μ N w hw))
    (rowsCorner_snd μ w _ _ (pairRow_snd μ N w hw A T hA hT)) (arrowLift μ μ' h)
    (arrowSelf_comp_rowsMap μ μ' h) _
    (N.cellsAt_valueAt μ' _ w hw _) _).symm

end Pairs

/-- A family of edges from the values of one map to those of another, constant over the objects. -/
structure EdgeHomotopy (μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X) where
  /-- The edges. -/
  edge : S ⟶ (truncation 2 1).obj X ⋙ (evaluation _ _).obj (op ⦋1⦌)
  /-- The edges start at the values of the first map. -/
  source : ∀ k w, (((truncation 2 1).obj X).obj k).δ 1 (edge.app k w) = (μ.app k).app _ w
  /-- The edges end at the values of the second map. -/
  target : ∀ k w, (((truncation 2 1).obj X).obj k).δ 0 (edge.app k w) = (μ'.app k).app _ w
  /-- Over the objects the edges are constant. -/
  objects : ∀ b w, edge.app (op (biIndex 0 b)) w =
    (((truncation 2 1).obj X).obj (op (biIndex 0 b))).σ 0 ((μ.app (op (biIndex 0 b))).app _ w)

namespace EdgeHomotopy

variable (H : EdgeHomotopy μ μ')

include H in
/-- The two maps agree on objects. -/
theorem app_objects {b : ℕ} (w : S.obj (op (biIndex 0 b))) :
    (μ'.app (op (biIndex 0 b))).app (op ⦋0⦌) w = (μ.app (op (biIndex 0 b))).app (op ⦋0⦌) w := by
  rw [← H.target (op (biIndex 0 b)) w, H.objects]
  exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _

include H in
/-- The second map has the same objects. -/
theorem isOver {a b : ℕ} {o : Fin (a + 1) → X.Obj} {w : S.obj (op (biIndex a b))}
    (hw : IsOver μ o w) : IsOver μ' o w := fun v => (hw v).trans (H.app_objects _).symm

/-- The edge at a cell, as an edge of a level curried twice. -/
def arrowEdge {a b : ℕ} (w : S.obj (op (biIndex a b))) :
    Δ[1] ⟶ (X.curry.obj (op ⦋a⦌)).obj (op (arrowIndex b)) :=
  SSet.yonedaEquiv.symm (H.edge.app (op (biIndex a b)) w) ≫ unnestedMap X a b

/-- The edge at a restriction in the first number. -/
theorem arrowEdge_fst {a a' b : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (w : S.obj (op (biIndex a b))) :
    H.arrowEdge w ≫ (X.curry.map θ.op).app (op (arrowIndex b)) =
      H.arrowEdge (S.map (biHom (K := biIndex a b) θ (𝟙 ⦋b⦌)).op w) := by
  rw [← cancel_mono (nestedMap X a' b), Category.assoc, nestedMap_fst, arrowEdge, arrowEdge,
    Category.assoc, Category.assoc, ← Category.assoc (unnestedMap X a b), unnestedMap_nestedMap,
    unnestedMap_nestedMap, Category.id_comp, Category.comp_id]
  exact (SSet.yonedaEquiv_symm_comp _ _).trans
    (congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (H.edge.naturality _) w).symm)

/-- The edge at a cell is constant at the objects. -/
theorem arrowEdge_vertex {a b : ℕ} {o : Fin (a + 1) → X.Obj} {w : S.obj (op (biIndex a b))}
    (hw : IsOver μ o w) (v : Fin (a + 1)) :
    H.arrowEdge w ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app (op (arrowIndex b)) =
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ (X.objPoint (o v)).app (op (arrowIndex b)) := by
  rw [H.arrowEdge_fst, ← cancel_mono (nestedMap X 0 b), arrowEdge, Category.assoc,
    unnestedMap_nestedMap, Category.comp_id]
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply, Category.assoc]
  refine (H.objects b _).trans ((congrArg _ (hw v).symm).trans ?_)
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·)
    (SSet.const_comp _ _)).trans (SSet.comp_const _ _))).symm
  exact congrArg (fun f => (((truncation 2 1).obj X).obj (op (biIndex 0 b))).map
    (Quiver.Hom.op f) _) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)

variable (N) (w : S.obj (op (biIndex a b))) (hw : IsOver μ o w)

include hw in
/-- The edge at a cell lies over the objects. -/
theorem arrowEdge_vertices : H.arrowEdge w ≫ N.vertices.app (op (arrowIndex b)) =
    SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ N.objects.app (op (arrowIndex b)) :=
  N.comp_vertices_eq (H.arrowEdge_vertex hw)

/-- **The path at a cell**, in the cells over its objects. -/
def homotopyPath : Δ[1] ⟶ N.space.obj (op (arrowIndex b)) :=
  hoPullback.lift (H.arrowEdge_vertices N w hw)

/-- An end of the path at a cell. -/
theorem vertex_homotopyPath (i : Fin 2) {ν : S ⋙ discrete ⟶ (truncation 2 1).obj X}
    (hν : intervalVertex i ≫ SSet.yonedaEquiv.symm (H.edge.app (op (biIndex a b)) w) =
      SSet.const ((ν.app (op (biIndex a b))).app (op ⦋0⦌) w))
    (hw' : IsOver ν o w) :
    intervalVertex i ≫ H.homotopyPath N w hw = SSet.const (N.valueAt ν w hw') := by
  refine (hoPullback.comp_lift _ _).trans ?_
  refine (hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
    (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)).symm
  rw [arrowEdge, ← Category.assoc, hν, SSet.const_comp]

/-- The start of the path is the first value. -/
theorem zero_homotopyPath :
    intervalVertex 0 ≫ H.homotopyPath N w hw = SSet.const (N.valueAt μ w hw) := by
  refine H.vertex_homotopyPath N w hw 0 ?_ hw
  rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, H.source]
  exact SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])

/-- The end of the path is the second value. -/
theorem one_homotopyPath :
    intervalVertex 1 ≫ H.homotopyPath N w hw = SSet.const (N.valueAt μ' w (H.isOver hw)) := by
  refine H.vertex_homotopyPath N w hw 1 ?_ (H.isOver hw)
  rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, H.target]
  exact SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])

/-- The path at a cell restricted in the second number. -/
theorem homotopyPath_map {b' : ℕ} (φ : ⦋b'⦌ ⟶ ⦋b⦌) :
    H.homotopyPath N w hw ≫ N.space.map ((consFunctor 1).map ((φ, 𝟙 _) :
        ((⦋b'⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋b⦌, zeroIndex 1))).op =
      H.homotopyPath N (S.map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) φ).op w) (hw.map μ φ) := by
  refine (hoPullback.lift_map (H.arrowEdge_vertices N w hw) _ _ _
    (NatTrans.naturality _ _).symm (NatTrans.naturality _ _).symm).trans
      (hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  have e : H.arrowEdge w ≫ (X.curry.obj (op ⦋a⦌)).map ((consFunctor 1).map ((φ, 𝟙 _) :
      ((⦋b'⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
        (⦋b⦌, zeroIndex 1))).op ≫ nestedMap X a b' =
      SSet.yonedaEquiv.symm (H.edge.app (op (biIndex a b)) w) ≫
        ((truncation 2 1).obj X).map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) φ).op := by
    rw [nestedMap_snd, arrowEdge, Category.assoc, ← Category.assoc (unnestedMap X a b),
      unnestedMap_nestedMap, Category.id_comp]
  rw [← cancel_mono (nestedMap X a b')]
  refine ((Category.assoc _ _ _).trans e).trans ?_
  rw [arrowEdge, Category.assoc, unnestedMap_nestedMap, Category.comp_id]
  exact (SSet.yonedaEquiv_symm_comp _ _).trans
    (congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (H.edge.naturality _) w).symm)

/-- The path at a cell restricted in the first number. -/
theorem homotopyPath_comap {a' : ℕ} {o' : Fin (a' + 1) → X.Obj} {N' : ObjectsSpan X o'}
    {θ : ⦋a'⦌ ⟶ ⦋a⦌} (F : ObjectsSpan.Map N N' θ)
    (hw' : IsOver μ o' (S.map (biHom (K := biIndex a b) θ (𝟙 ⦋b⦌)).op w)) :
    H.homotopyPath N w hw ≫ F.spaceMap.app (op (arrowIndex b)) =
      H.homotopyPath N' (S.map (biHom (K := biIndex a b) θ (𝟙 ⦋b⦌)).op w) hw' :=
  (hoPullback.lift_map (H.arrowEdge_vertices N w hw) _ _ _
    (NatTrans.congr_app F.vertices_base _) (NatTrans.congr_app F.objects_base _)).trans
      (hoPullback.lift_congr _ (H.arrowEdge_fst θ w) (Category.comp_id _))

variable {N} {u : S.obj (op (biIndex a 0))} {p q : N.space.Obj}

/-- **The morphism at a cell with no steps.** -/
def rowMorphism (hp : IsRow μ N u p) (hq : IsRow μ' N u q) : hoCat.mk p ⟶ hoCat.mk q :=
  hoCat.homOfPath (H.homotopyPath N u hp.1)
    ((H.zero_homotopyPath N u hp.1).trans (congrArg SSet.const (hp.objZero_eq hp.1).symm))
    ((H.one_homotopyPath N u hp.1).trans
      (congrArg SSet.const (hq.objZero_eq (H.isOver hp.1)).symm))

/-- The morphism at a cell with no steps is an isomorphism. -/
theorem isIso_rowMorphism (hK : ∀ k, SSet.KanComplex (N.space.obj k)) (hp : IsRow μ N u p)
    (hq : IsRow μ' N u q) : IsIso (H.rowMorphism hp hq) :=
  have : SSet.KanComplex (N.space.zeroSlice _⦋0⦌) := hK _
  RotationSphere.isIso_homOfPath_of_kan _ _ _

/-- **The morphisms at cells with no steps are natural in the first number.** -/
theorem map_rowMorphism {a' : ℕ} {o' : Fin (a' + 1) → X.Obj} {N' : ObjectsSpan X o'}
    {θ : ⦋a'⦌ ⟶ ⦋a⦌} (F : ObjectsSpan.Map N N' θ) (hp : IsRow μ N u p) (hq : IsRow μ' N u q)
    (hu' : IsOver μ o' (S.map (biHom (K := biIndex a 0) θ (𝟙 ⦋0⦌)).op u)) :
    (hoCat.map F.spaceMap).map (H.rowMorphism hp hq) =
      H.rowMorphism (hp.comap F hu') (hq.comap F (H.isOver hu')) := by
  obtain ⟨g₀, g₁, h⟩ :=
    RotationSphere.exists_map_homOfPath_eq F.spaceMap (H.homotopyPath N u hp.1) _ _
  refine h.trans ?_
  have key : ∀ {p q : N'.space.Obj} (A C : Δ[1] ⟶ N'.space.zeroSlice _⦋0⦌)
      (_ : A = C) a₀ a₁ c₀ c₁,
      hoCat.homOfPath (x := p) (y := q) A a₀ a₁ = hoCat.homOfPath C c₀ c₁ := by
    rintro p q A _ rfl _ _ _ _
    rfl
  exact key _ _ (H.homotopyPath_comap N u hp.1 F hu') _ _ _ _

/-- **Conjugation at a step.** For a first map with the same rows, the values at a step are
conjugate by the morphisms of its rows. -/
theorem homMk_pairsChart_comp (μ₀ : S ⋙ discrete ⟶ (truncation 2 1).obj X)
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ₀.app k = μ.app k)
    (v : S.obj (op (biIndex a 1))) (hv : IsOver μ₀ o v) {A T A' T' : N.space.Obj}
    (hA : IsRow μ₀ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op v) A)
    (hT : IsRow μ₀ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op v) T)
    (hA' : IsRow μ' N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op v) A')
    (hT' : IsRow μ' N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op v) T') :
    hoCat.homMk (pairsChart μ₀ μ h N v hv A T hA hT).other ≫
        H.rowMorphism (hT.of_app_eq (h (op (biIndex 0 0)) (.inl rfl))
          (h (op (biIndex a 0)) (.inr rfl))) hT' =
      H.rowMorphism (hA.of_app_eq (h (op (biIndex 0 0)) (.inl rfl))
          (h (op (biIndex a 0)) (.inr rfl))) hA' ≫
        hoCat.homMk (pairsChart μ' μ' (fun _ _ => rfl) N v
          (H.isOver (hv.of_app_eq (h (op (biIndex 0 1)) (.inl rfl)))) A' T' hA' hT').self := by
  have hv₁ := hv.of_app_eq (h (op (biIndex 0 1)) (.inl rfl))
  rw [pairsChart_other, pairsChart_self]
  have hA₁ := hA.of_app_eq (h (op (biIndex 0 0)) (.inl rfl)) (h (op (biIndex a 0)) (.inr rfl))
  have hT₁ := hT.of_app_eq (h (op (biIndex 0 0)) (.inl rfl)) (h (op (biIndex a 0)) (.inr rfl))
  refine homOfEdge_comp_homOfPath_eq (V := N.space) (H.homotopyPath N v hv₁)
    (H.zero_homotopyPath N v hv₁) (H.one_homotopyPath N v hv₁) _ _
    (H.homotopyPath_map N v hv₁ _) (H.homotopyPath_map N v hv₁ _) _ _ _ _ ?_ ?_ ?_ ?_
  · exact (N.map_valueAt v hv₁ _).trans (hA₁.objZero_eq _).symm
  · exact (N.map_valueAt v hv₁ _).trans (hT₁.objZero_eq _).symm
  · exact (N.map_valueAt v (H.isOver hv₁) _).trans (hA'.objZero_eq _).symm
  · exact (N.map_valueAt v (H.isOver hv₁) _).trans (hT'.objZero_eq _).symm

end EdgeHomotopy

end HigherFusion
