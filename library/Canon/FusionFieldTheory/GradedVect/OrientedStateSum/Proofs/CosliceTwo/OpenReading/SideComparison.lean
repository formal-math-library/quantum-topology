/-
Sides of values compared with families of rows pinned by constant paths.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideChains
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PointedHomotopy
import Canon.Lemmas.HigherCat.CospanInvariance

/-!
# Sides and rows

When values on a diagram are joined, by paths constant at a point, to values read through a
second diagram, and the rectangles of a family there are joined to rows within units at the
vertices, the sides of all these have the mark of the point.  After a map of diagrams the side of
rows which see neither the first entry at a vertex nor a change of vertex has constant paths, so
it is the family of the edges of the rows pinned by constant paths, and it only depends on those
edges up to homotopies constant at the point.

## Main results

* `FusionFieldTheory.CosliceTwo.hasVertices_of_units`: values within units at the vertices.
* `FusionFieldTheory.CosliceTwo.exists_constant_pins`: **its image, pinned by constant paths.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd toUnit toUnit_unique)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace HigherCat

/-- The two ends of a homotopy on a cylinder have one class. -/
theorem mk_incl_comp_eq {W Y : SSet.{0}} (K : Δ[1] ⊗ W ⟶ Y) :
    HomotopyClass.mk (pathSpace.incl W 0 ≫ K) = HomotopyClass.mk (pathSpace.incl W 1 ≫ K) := by
  refine HomotopyClass.mk_eq_of_homotopy
    { h := (β_ _ _).hom ≫ K, h₀ := ?_, h₁ := ?_, rel := ?_ }
  · rw [← Category.assoc]
    congr 1
  · rw [← Category.assoc]
    congr 1
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end HigherCat

namespace FusionFieldTheory.CosliceTwo

variable {Y E G R : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {W : SSet.{0}}

/-- The mark of a point of a diagram. -/
abbrev markOfMap (x : 𝟙_ _ ⟶ Y) : levelPoint (stepSpace Y) 0 :=
  (x.app (op (pairIndex ⦋0⦌ ⦋0⦌))).app (op ⦋0⦌) PUnit.unit

/-- Rows which are one point at all vertices of the second entry. -/
def RectangleMaps.HasPointRows (S : RectangleMaps R W ⦋1⦌) (r : 𝟙_ _ ⟶ R) : Prop :=
  ∀ {a : SimplexCategory} (f : a ⟶ ⦋1⦌) (i : ⦋0⦌ ⟶ ⦋1⦌) (h : IsBelow f i),
    S.map f i h = toUnit W ≫ r.app (op (pairIndex a ⦋0⦌))

/-- A map from the point, followed from a space, is constant at its value. -/
theorem toUnit_comp_point (x : 𝟙_ _ ⟶ Y) (p : (Fin 2 → SimplexCategory)ᵒᵖ) :
    toUnit W ≫ x.app p = SSet.const ((x.app p).app (op ⦋0⦌) PUnit.unit) :=
  SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    NatTrans.naturality_apply (x.app p) (SimplexCategory.const l.unop ⦋0⦌ 0).op PUnit.unit

/-- At a length it is constant at the degenerate value. -/
theorem toUnit_comp_app (x : 𝟙_ _ ⟶ Y) (a : SimplexCategory) :
    toUnit W ≫ x.app (op (pairIndex a ⦋0⦌)) =
      SSet.const (degeneratePoint (Y := stepSpace Y) (op a) (markOfMap x)) :=
  (toUnit_comp_point x _).trans (congrArg SSet.const (ConcreteCategory.congr_hom (NatTrans.congr_app
    (x.naturality (pairHom (SimplexCategory.const a ⦋0⦌ 0) (𝟙 ⦋0⦌)).op) (op ⦋0⦌)) PUnit.unit))

variable {S : RectangleMaps R W ⦋1⦌} {r : 𝟙_ _ ⟶ R} (hS : S.HasPointRows r)

section Rows

include hS

/-- Rows at a point have the vertices of the point after a map. -/
theorem RectangleMaps.HasPointRows.map_eq_const (φ : R ⟶ Y) {a : SimplexCategory} (f : a ⟶ ⦋1⦌)
    (i : ⦋0⦌ ⟶ ⦋1⦌) (h : IsBelow f i) :
    (S.postcomp φ).map f i h =
      SSet.const (degeneratePoint (Y := stepSpace Y) (op a) (markOfMap (r ≫ φ))) :=
  (congrArg (· ≫ φ.app _) (hS f i h)).trans
    ((Category.assoc _ _ _).trans (toUnit_comp_app (r ≫ φ) a))

/-- Rows at a point have one vertex after a map. -/
theorem RectangleMaps.HasPointRows.hasVertices (φ : R ⟶ Y) :
    (S.postcomp φ).HasVertices fun _ ↦ markOfMap (r ≫ φ) := fun i ↦ by
  refine (hS.map_eq_const φ i i (isBelow_self i)).trans (congrArg SSet.const ?_)
  have e : (pairHom (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)).op = 𝟙 (op (pairIndex ⦋0⦌ ⦋0⦌)) :=
    congrArg Quiver.Hom.op ((congrArg (pairHom · _)
      (SimplexCategory.isTerminalZero.hom_ext _ _)).trans (Codiagonal.pairHom_id _ _))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg (fun t ↦ Y.map t) e).trans
    (Y.map_id _)) (op ⦋0⦌)) _

end Rows

variable {H : HigherCat.decalage (firstLine.op ⋙ Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
  firstLine.op ⋙ Y} (hH : IsHead H)

section Vertices

variable {T : RectangleMaps E W ⦋1⦌} {x : 𝟙_ _ ⟶ E}
  (hT : ∀ i, T.map i i (isBelow_self i) = toUnit W ≫ x.app _)

include hT in
/-- Values at a point after a map have its mark as their vertices. -/
theorem hasVertices_of_point (φ : E ⟶ Y) :
    (T.postcomp φ).HasVertices fun _ ↦ markOfMap (x ≫ φ) := fun v ↦
  (congrArg (· ≫ φ.app _) (hT v)).trans ((Category.assoc _ _ _).trans (toUnit_comp_point (x ≫ φ) _))

include hT in
/-- Paths which are constant at the point have its mark as their vertices. -/
theorem hasVertices_pathValues_of_point {w : E ⟶ Y} {q : E ⟶ Canon.pathDiagram Y}
    (hq : x ≫ q = (x ≫ w) ≫ constPaths Y) :
    (pathValues T q).HasVertices fun _ ↦ markOfMap (x ≫ w) :=
  hasVertices_pathValues T q fun v ↦
    (congrArg (· ≫ q.app _) (hT v)).trans ((Category.assoc _ _ _).trans
      ((congrArg (toUnit W ≫ ·) (NatTrans.congr_app hq _)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (constPaths Y).app _) (toUnit_comp_point (x ≫ w) _)))))

/-- Values within units at the vertices have one mark after a map which is constant on the
units. -/
theorem hasVertices_of_units {U : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {K : SSet.{0}}
    {L : RectangleMaps G K ⦋1⦌} {i : U ⟶ G}
    (hL : ∀ v, ∃ l, L.map v v (isBelow_self v) = l ≫ i.app _) {g : G ⟶ Y} {y : 𝟙_ _ ⟶ Y}
    (hg : i ≫ g = toUnit U ≫ y) :
    (L.postcomp g).HasVertices fun _ ↦ markOfMap y := fun v ↦ by
  obtain ⟨l, hl⟩ := hL v
  refine (congrArg (· ≫ g.app _) hl).trans ((Category.assoc _ _ _).trans
    ((congrArg (l ≫ ·) (NatTrans.congr_app hg _)).trans ?_))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (toUnit_unique (l ≫ toUnit _) (toUnit _))).trans (toUnit_comp_point y _))

end Vertices

/-- The edge of the rows of a family. -/
abbrev rowsEdge (T : RectangleMaps R W ⦋1⦌) :
    W ⟶ R.obj (op (pairIndex ⦋0⦌ ⦋1⦌)) :=
  T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.mkOfLe 0 1 (by decide))
    (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl))

include hS in
/-- The vertices of the edge of rows are the point. -/
theorem rowsEdge_vertex (φ : R ⟶ Y) (v : Fin 2) :
    rowsEdge (S.postcomp φ) ≫
        ((stepSpace Y).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
      SSet.const (degeneratePoint (Y := stepSpace Y) (op ⦋0⦌) (markOfMap (r ≫ φ))) :=
  ((S.postcomp φ).map_map _ _ _ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).trans
    (hS.map_eq_const φ _ _ _)

section Pins

variable {X : SimplicialObject (SimplicialObject SSet.{0})} {K : SSet.{0}}

/-- A family of edges with constant vertices, pinned by constant paths. -/
def constantPins (y : K ⟶ (X _⦋1⦌).obj (op ⦋0⦌)) (μ : levelPoint X 0)
    (hy : ∀ v : Fin 2, y ≫ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
      SSet.const (degeneratePoint (op ⦋0⦌) μ)) :
    VertexPathFamily (Y := X) (N := op ⦋1⦌) (a := op ⦋0⦌) y where
  mark _ := μ
  path _ := SSet.const (degeneratePoint (op ⦋0⦌) μ)
  path_start v := (SSet.comp_const _ _).trans (hy v).symm
  path_end _ := SSet.comp_const _ _

/-- Constant pins restrict along maps of parameters. -/
theorem comp_pinFamily_constantPins {K' : SSet.{0}} (e : K' ⟶ K)
    {y : K ⟶ (X _⦋1⦌).obj (op ⦋0⦌)} {y' : K' ⟶ (X _⦋1⦌).obj (op ⦋0⦌)} {μ : levelPoint X 0}
    (hy : ∀ v : Fin 2, y ≫ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
      SSet.const (degeneratePoint (op ⦋0⦌) μ))
    (hy' : ∀ v : Fin 2, y' ≫ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
      SSet.const (degeneratePoint (op ⦋0⦌) μ))
    (he : e ≫ y = y') :
    e ≫ pinFamily (constantPins y μ hy) = pinFamily (constantPins y' μ hy') :=
  comp_pinFamily _ e _ he rfl fun _ ↦ SSet.comp_const _ _

/-- Edges homotopic with the vertices held fixed are homotopic as pinned edges. -/
theorem mk_constantPins_eq {y y' : K ⟶ (X _⦋1⦌).obj (op ⦋0⦌)} {μ : levelPoint X 0}
    (hy : ∀ v : Fin 2, y ≫ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
      SSet.const (degeneratePoint (op ⦋0⦌) μ))
    (hy' : ∀ v : Fin 2, y' ≫ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
      SSet.const (degeneratePoint (op ⦋0⦌) μ))
    (M : Δ[1] ⊗ K ⟶ (X _⦋1⦌).obj (op ⦋0⦌)) (m₀ : pathSpace.incl K 0 ≫ M = y)
    (m₁ : pathSpace.incl K 1 ≫ M = y')
    (hM : ∀ v : Fin 2, M ≫ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
      SSet.const (degeneratePoint (op ⦋0⦌) μ)) :
    HomotopyClass.mk (pinFamily (constantPins y μ hy)) =
      HomotopyClass.mk (pinFamily (constantPins y' μ hy')) :=
  (congrArg HomotopyClass.mk (comp_pinFamily_constantPins _ hM hy m₀).symm).trans
    ((mk_incl_comp_eq _).trans
      (congrArg HomotopyClass.mk (comp_pinFamily_constantPins _ hM hy' m₁)))

end Pins

variable {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {X : SimplicialObject (SimplicialObject SSet.{0})}

include hS hH in
/-- **The image of the side of rows**, pinned by constant paths: when the head is constant on the
degenerate cells and the values after a map of diagrams are joined to given ones by paths constant
at the point, it is homotopic to the edges of the given ones with constant paths. -/
theorem exists_constant_pins
    (hc : ∀ a : SimplexCategoryᵒᵖ, (firstLine.op ⋙ Y).map
        (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ H.app a =
      fst _ _ ≫ (firstLine.op ⋙ Y).map (SimplexCategory.const a.unop ⦋0⦌ 0).op)
    {φ : R ⟶ Y} {μ : levelPoint (stepSpace Y) 0} (hμ : markOfMap (r ≫ φ) = μ)
    (hφ : (S.postcomp φ).HasVertices fun _ ↦ μ) (ψ : Y ⟶ C) (τ : stepSpace C ⟶ X) {κ : R ⟶ C}
    {q : R ⟶ Canon.pathDiagram C} (q₀ : q ≫ Canon.pathDiagram.eval C 0 = φ ≫ ψ)
    (q₁ : q ≫ Canon.pathDiagram.eval C 1 = κ) (hq : r ≫ q = (r ≫ κ) ≫ constPaths C) :
    ∃ hy : ∀ v : Fin 2, (rowsEdge (S.postcomp κ) ≫ (τ.app (op ⦋1⦌)).app (op ⦋0⦌)) ≫
          (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
        SSet.const (degeneratePoint (op ⦋0⦌) (mapPoint τ (markOfMap (r ≫ κ)))),
      HomotopyClass.mk (pinnedSide hH hφ ≫
          ((Bridge.pinnedMap (stepSpaceMap ψ ≫ τ)).app (op ⦋1⦌)).app (op ⦋0⦌)) =
        HomotopyClass.mk (pinFamily (constantPins
          (rowsEdge (S.postcomp κ) ≫ (τ.app (op ⦋1⦌)).app (op ⦋0⦌))
          (mapPoint τ (markOfMap (r ≫ κ))) hy)) := by
  subst hμ
  have hτ : ∀ {K : SSet.{0}} (y : K ⟶ C.obj (op (pairIndex ⦋0⦌ ⦋1⦌)))
      (m : levelPoint (stepSpace C) 0) (v : Fin 2),
      y ≫ ((stepSpace C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
        SSet.const (degeneratePoint (op ⦋0⦌) m) →
      (y ≫ (τ.app (op ⦋1⦌)).app (op ⦋0⦌)) ≫
          (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
        SSet.const (degeneratePoint (op ⦋0⦌) (mapPoint τ m)) := fun y m v h ↦ by
    refine (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (NatTrans.congr_app
      (τ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op) (op ⦋0⦌)).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
          ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((τ.app (op ⦋0⦌)).naturality (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) (op ⦋0⦌)) m
  have hκ : r ≫ φ ≫ ψ = r ≫ κ := by
    rw [← q₀, ← Category.assoc r, hq, Category.assoc, constPaths_eval, Category.comp_id]
  have hm : mapPoint (stepSpaceMap ψ ≫ τ) (markOfMap (r ≫ φ)) =
      mapPoint τ (markOfMap (r ≫ κ)) :=
    congrArg (mapPoint τ) (congrArg (markOfMap (Y := C)) ((Category.assoc r φ ψ).trans hκ))
  have h₁ : ∀ v : Fin 2, (rowsEdge (S.postcomp (φ ≫ ψ)) ≫ (τ.app (op ⦋1⦌)).app (op ⦋0⦌)) ≫
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
        SSet.const (degeneratePoint (op ⦋0⦌) (mapPoint τ (markOfMap (r ≫ κ)))) := fun v ↦
    hτ _ _ v ((rowsEdge_vertex hS (φ ≫ ψ) v).trans (congrArg (fun t ↦
      SSet.const (degeneratePoint (Y := stepSpace C) (op ⦋0⦌) (markOfMap t))) hκ))
  have h₂ : pinnedSide hH hφ ≫
      ((Bridge.pinnedMap (stepSpaceMap ψ ≫ τ)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      pinFamily (constantPins _ _ h₁) := by
    rw [pinnedSide_eq_pinFamily hH hφ hc (fun i h ↦ hS.map_eq_const φ _ i _)
      (constantPins (rowsEdge (S.postcomp φ)) (markOfMap (r ≫ φ)) (rowsEdge_vertex hS φ))
      rfl (fun _ ↦ rfl) fun _ ↦ rfl]
    refine pinFamily_pinnedMap _ _ _ ?_ (fun _ ↦ hm) fun v ↦ ?_
    · simp only [stepSpaceMap, RectangleMaps.postcomp, rowsEdge, NatTrans.comp_app]
      rfl
    · refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (((stepSpaceMap ψ ≫ τ).app (op ⦋0⦌)).naturality
          (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) (op ⦋0⦌)) (markOfMap (r ≫ φ))).trans
            (congrArg (degeneratePoint (op ⦋0⦌)) hm)
  refine ⟨fun v ↦ hτ _ _ v (rowsEdge_vertex hS κ v), ?_⟩
  rw [h₂]
  let M := rowsEdge (pathValues S q)
  have hMv : ∀ v : Fin 2,
      M ≫ ((stepSpace C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
      SSet.const (degeneratePoint (Y := stepSpace C) (op ⦋0⦌) (markOfMap (r ≫ κ))) := fun v ↦ by
    refine ((pathValues S q).map_map _ _ _ (𝟙 _)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).trans ((congrArg MonoidalClosed.uncurry ?_).trans
        ((MonoidalClosed.uncurry_curry _).trans
          ((CartesianMonoidalCategory.whiskerLeft_snd _ _).trans (SSet.comp_const _ _))))
    refine (congrArg (· ≫ q.app _) (hS _ _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (toUnit W ≫ ·) (NatTrans.congr_app hq _)).trans
        ((Category.assoc _ _ _).symm.trans ?_)))
    exact ((congrArg (· ≫ _) (toUnit_comp_app (r ≫ κ) ⦋0⦌)).trans
      (MonoidalClosed.curry_natural_left _ _).symm)
  refine mk_constantPins_eq h₁ _ (M ≫ (τ.app (op ⦋1⦌)).app (op ⦋0⦌)) ?_ ?_ fun v ↦
    hτ _ _ v (hMv v)
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (pathValues_end S q 0 q₀ _ _ _))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (pathValues_end S q 1 q₁ _ _ _))

end FusionFieldTheory.CosliceTwo
