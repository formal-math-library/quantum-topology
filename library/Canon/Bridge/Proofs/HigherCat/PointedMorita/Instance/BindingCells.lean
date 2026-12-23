import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.Squares
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathSquare
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CellsDiagram
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.EdgeHom

/-!
# Points at pairs of short indices as chains and squares of cells

The index of the cells of degree one in two directions at `(a, b)` is `([a], [b], [0])`. So points
of composite algebras there are chains for `b = 0`, squares for `b = 1`, and their paths are
arrows of the ground diagram, compatibly with restrictions and maps of finite pointed sets.

## Main definitions and results

* `HigherCat.Bridge.toCells`, with `HigherCat.Bridge.toCells_map`
* `HigherCat.Bridge.chainObj`, `HigherCat.Bridge.groundObj`, `HigherCat.Bridge.groundPath`,
  `HigherCat.Bridge.squareHom`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open Canon (bindingShape bindingMap)

/-- The index of a cell of degree one in two directions is the index of a pair of short
simplices. -/
def cellShapeHom (a b : ℕ) : (cellIndexFunctor 1 3).obj (⦋a⦌, ⦋b⦌) ⟶ bindingShape a b := fun i =>
  match i with
  | 0 => 𝟙 ⦋a⦌
  | 1 => 𝟙 ⦋b⦌
  | 2 => 𝟙 ⦋0⦌

/-- The identifications of indices commute with maps of pairs. -/
theorem cellShapeHom_naturality {a a' b b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (η : ⦋b'⦌ ⟶ ⦋b⦌) :
    (cellIndexFunctor 1 3).map (Prod.mkHom θ η : (⦋a'⦌, ⦋b'⦌) ⟶ (⦋a⦌, ⦋b⦌)) ≫ cellShapeHom a b =
      cellShapeHom a' b' ≫ bindingMap θ η := by
  funext i
  match i with
  | 0 => exact (Category.comp_id θ).trans (Category.id_comp θ).symm
  | 1 => exact (Category.comp_id η).trans (Category.id_comp η).symm
  | 2 => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})

/-- The points at `([a], [b], [0])` as cells of degree one. -/
noncomputable def toCells (q : SegalGamma) (a b : ℕ) :
    (S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a b)) ⟶
      (((moritaCells S 2 1).obj q).obj (op ⦋a⦌)).obj (op ⦋b⦌) :=
  (S.moritaGamma 2).map (Prod.mkHom (𝟙 _) (cellShapeHom a b).op)

variable {q q' : SegalGamma} {a a' b b' : ℕ}

/-- The identification is natural in finite pointed sets and in both indices. -/
theorem toCells_map (f : q ⟶ q') (θ : ⦋a'⦌ ⟶ ⦋a⦌) (η : ⦋b'⦌ ⟶ ⦋b⦌) :
    toCells S q a b ≫ (((moritaCells S 2 1).map f).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
        (((moritaCells S 2 1).obj q').map θ.op).app (op ⦋b⦌) ≫
        (((moritaCells S 2 1).obj q').obj (op ⦋a'⦌)).map η.op =
      (S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map f) (bindingMap θ η).op) ≫
        toCells S q' a' b' := by
  change (S.moritaGamma 2).map (Prod.mkHom (𝟙 _) (cellShapeHom a b).op) ≫
      (S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map f) (𝟙 _)) ≫
      (S.moritaGamma 2).map (Prod.mkHom (𝟙 _) ((cellIndexFunctor 1 3).map
        (Prod.mkHom θ (𝟙 ⦋b⦌) : (⦋a'⦌, ⦋b⦌) ⟶ (⦋a⦌, ⦋b⦌))).op) ≫
      (S.moritaGamma 2).map (Prod.mkHom (𝟙 _) ((cellIndexFunctor 1 3).map
        (Prod.mkHom (𝟙 ⦋a'⦌) η : (⦋a'⦌, ⦋b'⦌) ⟶ (⦋a'⦌, ⦋b⦌))).op) =
    (S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map f) (bindingMap θ η).op) ≫
      (S.moritaGamma 2).map (Prod.mkHom (𝟙 _) (cellShapeHom a' b').op)
  simp only [← Functor.map_comp]
  refine congrArg (S.moritaGamma 2).map (Prod.ext (by simp) ?_)
  simp only [prod_comp, Category.id_comp, ← op_comp]
  refine congrArg Quiver.Hom.op ?_
  rw [← Functor.map_comp, ← cellShapeHom_naturality θ η]
  congr 2
  simp

/-- The identification on points, in one map. -/
theorem toCells_map_apply (f : q ⟶ q') (θ : ⦋a'⦌ ⟶ ⦋a⦌) (η : ⦋b'⦌ ⟶ ⦋b⦌)
    (w : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a b))) _⦋0⦌) :
    ((((moritaCells S 2 1).obj q').obj (op ⦋a'⦌)).map η.op).app (op ⦋0⦌)
        (((((moritaCells S 2 1).obj q').map θ.op).app (op ⦋b⦌)).app (op ⦋0⦌)
          (((((moritaCells S 2 1).map f).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌)
            ((toCells S q a b).app (op ⦋0⦌) w))) =
      (toCells S q' a' b').app (op ⦋0⦌)
        (((S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map f) (bindingMap θ η).op)).app _ w) :=
  congrArg (fun k => k.app (op ⦋0⦌) w) (toCells_map S f θ η)

variable (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))

/-- Restriction of a point in the second index, as a cell. -/
theorem toCells_restrictPoint_second (η : ⦋b'⦌ ⟶ ⦋b⦌)
    (w : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a b))) _⦋0⦌) :
    ((((moritaCells S 2 1).obj q).obj (op ⦋a⦌)).map η.op).app (op ⦋0⦌)
        ((toCells S q a b).app (op ⦋0⦌) w) =
      (toCells S q a b').app (op ⦋0⦌) (S.restrictPoint (bindingMap (𝟙 _) η) w) := by
  simpa using toCells_map_apply S (𝟙 q) (𝟙 ⦋a⦌) η w

include hgood in
/-- The Segal diagram of the cells of degree one in two directions. -/
theorem isSegalDiagram_bindingCells :
    GammaFibred.IsSegalDiagram (moritaCells S 2 1) :=
  isSegalDiagram_moritaCells S one_le_two hgood one_pos (by omega)

open GammaFibred (hoFunctor isSegalDiagram_ground)

/-- The chain of a point. -/
noncomputable def chainObj (q : SegalGamma) (a : ℕ)
    (s : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌) :
    (hoFunctor (isSegalDiagram_bindingCells S hgood)).obj (q, op ⦋a⦌) :=
  ⟨(toCells S q a 0).app (op ⦋0⦌) s⟩

/-- The chain of a point in the ground diagram. -/
noncomputable def groundObj (q : SegalGamma) (a : ℕ)
    (s : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌) :
    (hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).obj (q, op ⦋a⦌) :=
  ⟨(toCells S q a 0).app (op ⦋0⦌) s⟩

/-- A path of points is an arrow of the ground diagram. -/
theorem exists_groundPath {s t : ((S.moritaGamma 2).obj
      (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌}
    (γ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋1⦌)
    (h₁ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))).δ 1 γ = s)
    (h₀ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))).δ 0 γ = t) :
    ∃ f : groundObj S hgood q a s ⟶ groundObj S hgood q a t,
      HoPoint.arrow f = pathArrow (SSet.yonedaEquiv.symm γ ≫ toCells S q a 0) :=
  HoPoint.exists_arrow_eq (pathArrow (SSet.yonedaEquiv.symm γ ≫ toCells S q a 0))
    (p := groundObj S hgood q a s) (q := groundObj S hgood q a t)
    (by
      subst h₁
      refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ toCells S q a 0)
          (intervalVertex_zero_comp_edge (SSet.Edge.mk' γ))))).trans ?_
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)
    (by
      subst h₀
      refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ toCells S q a 0) (intervalVertex_one_comp_edge (SSet.Edge.mk' γ))))).trans ?_
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)

/-- The arrow of the ground diagram of a path of points. -/
noncomputable def groundPath {s t : ((S.moritaGamma 2).obj
      (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌}
    (γ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋1⦌)
    (h₁ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))).δ 1 γ = s)
    (h₀ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))).δ 0 γ = t) :
    groundObj S hgood q a s ⟶ groundObj S hgood q a t :=
  (exists_groundPath S hgood γ h₁ h₀).choose

/-- The arrow of a path is the arrow of its cells. -/
theorem arrow_groundPath {s t : ((S.moritaGamma 2).obj
      (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌}
    (γ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋1⦌)
    (h₁ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))).δ 1 γ = s)
    (h₀ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))).δ 0 γ = t) :
    HoPoint.arrow (groundPath S hgood γ h₁ h₀) =
      pathArrow (SSet.yonedaEquiv.symm γ ≫ toCells S q a 0) :=
  (exists_groundPath S hgood γ h₁ h₀).choose_spec

/-- The square of a point, between the chains of its two restrictions. -/
noncomputable def squareHom
    (w : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 1))) _⦋0⦌)
    {s t : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌}
    (h₁ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 1)) w = s)
    (h₀ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 0)) w = t) :
    chainObj S hgood q a s ⟶ chainObj S hgood q a t :=
  HoPoint.edgeHom ((toCells S q a 1).app (op ⦋0⦌) w)
    ((congrArg (fun d : ⦋0⦌ ⟶ ⦋1⦌ => ((((moritaCells S 2 1).obj q).obj (op ⦋a⦌)).map d.op).app
        (op ⦋0⦌) ((toCells S q a 1).app (op ⦋0⦌) w)) (by decide :
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1)).trans
      ((toCells_restrictPoint_second S _ w).trans (congrArg _ h₁)))
    ((congrArg (fun d : ⦋0⦌ ⟶ ⦋1⦌ => ((((moritaCells S 2 1).obj q).obj (op ⦋a⦌)).map d.op).app
        (op ⦋0⦌) ((toCells S q a 1).app (op ⦋0⦌) w)) (by decide :
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0)).trans
      ((toCells_restrictPoint_second S _ w).trans (congrArg _ h₀)))

end HigherCat.Bridge
