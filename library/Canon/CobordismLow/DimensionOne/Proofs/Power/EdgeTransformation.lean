import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomotopyInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleClass
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.TriangleClass

/-!
# The transformation of a family of edges

Let `Y` be a simplicial space and let `h` give for every simplex `θ` of the interval a map of the
levels of `Y` to those of a Segal space `X`, compatibly with faces and degeneracies: a map
`Y × Δ[1] ⟶ X`.  Its two ends induce functors of homotopy categories and the edges of `h` form a
natural transformation between them.

## Main definitions and results

* `CobordismLow.DimensionOne.edgeHom`: the class of an edge between given names of its ends.
* `CobordismLow.DimensionOne.endsTransformation`: the transformation.
* `CobordismLow.DimensionOne.endsTransformation_natural`: its compatibility with maps.
* `CobordismLow.DimensionOne.isInvertibleEdge_of_isIso_edgeHom`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace CobordismLow.DimensionOne

open Canon Canon.SimplicialSpace Canon.SimplicialSpace.HomotopyCategory

variable {X X' Y Y' : SimplicialSpace.{0}} {hX : X.IsSegalSpace}

/-- The class of an edge, from a name of its source to a name of its target. -/
noncomputable def edgeHom (σ : (X _⦋1⦌) _⦋0⦌) {u v : (X _⦋0⦌) _⦋0⦌}
    (hu : u = (X.vertexMap ⦋1⦌ 0).app _ σ) (hv : v = (X.vertexMap ⦋1⦌ 1).app _ σ) :
    (⟨u⟩ : HomotopyCategory X hX) ⟶ ⟨v⟩ :=
  SSet.π₀.mk (vertexFibre.ofSimplex (b := ⦋1⦌) σ (Fin.forall_fin_two.2 ⟨hu, hv⟩))

/-- An edge whose class is an isomorphism is invertible. -/
theorem isInvertibleEdge_of_isIso_edgeHom (σ : (X _⦋1⦌) _⦋0⦌) {u v : (X _⦋0⦌) _⦋0⦌}
    (hu : u = (X.vertexMap ⦋1⦌ 0).app _ σ) (hv : v = (X.vertexMap ⦋1⦌ 1).app _ σ)
    (h : IsIso (edgeHom (hX := hX) σ hu hv)) : X.IsInvertibleEdge σ := by
  subst hu hv
  exact (isInvertibleEdge_iff_isIso hX σ).2 h

/-- The short sides of a triangle compose to the long one. -/
theorem edgeHom_comp (T : (X _⦋2⦌) _⦋0⦌) {σ₂ σ₀ σ₁ : (X _⦋1⦌) _⦋0⦌}
    (h₂ : (X.map (SimplexCategory.δ (2 : Fin 3)).op).app _ T = σ₂)
    (h₀ : (X.map (SimplexCategory.δ (0 : Fin 3)).op).app _ T = σ₀)
    (h₁ : (X.map (SimplexCategory.δ (1 : Fin 3)).op).app _ T = σ₁)
    {u v w : (X _⦋0⦌) _⦋0⦌}
    (hu : u = (X.vertexMap ⦋1⦌ 0).app _ σ₂) (hv : v = (X.vertexMap ⦋1⦌ 1).app _ σ₂)
    (hv' : v = (X.vertexMap ⦋1⦌ 0).app _ σ₀) (hw : w = (X.vertexMap ⦋1⦌ 1).app _ σ₀)
    (hu' : u = (X.vertexMap ⦋1⦌ 0).app _ σ₁) (hw' : w = (X.vertexMap ⦋1⦌ 1).app _ σ₁) :
    edgeHom (hX := hX) σ₂ hu hv ≫ edgeHom σ₀ hv' hw = edgeHom σ₁ hu' hw' := by
  subst h₂ h₀ h₁
  have ht : ∀ i, ![u, v, w] i =
      (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app (op ⦋0⦌) T := fun i => by
    fin_cases i
    · exact hu.trans (vertexFibre.const_map_apply _ _ _ _)
    · exact hv.trans (vertexFibre.const_map_apply _ _ _ _)
    · exact hw.trans (vertexFibre.const_map_apply _ _ _ _)
  have h := HomClass.comp_triangle hX (x := u) (y := v) (z := w)
    (SSet.π₀.mk (vertexFibre.ofSimplex (b := ⦋2⦌) T ht)) (𝟙 ⦋2⦌) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg₂ (HomClass.comp hX)
      (congrArg SSet.π₀.mk (vertexFibre.reindex_ofSimplex _ _ T ht _)).symm
      (congrArg SSet.π₀.mk (vertexFibre.reindex_ofSimplex _ _ T ht _)).symm
  · exact congrArg SSet.π₀.mk (vertexFibre.reindex_ofSimplex _ _ T ht _)

/-- Maps carry the class of an edge to that of its image. -/
theorem map_edgeHom {hX' : X'.IsSegalSpace} (F : X ⟶ X') (σ : (X _⦋1⦌) _⦋0⦌)
    {u v : (X _⦋0⦌) _⦋0⦌} (hu : u = (X.vertexMap ⦋1⦌ 0).app _ σ)
    (hv : v = (X.vertexMap ⦋1⦌ 1).app _ σ) :
    (HomotopyCategory.map (hX := hX) (hY := hX') F).map (edgeHom σ hu hv) =
      edgeHom ((F.app (op ⦋1⦌)).app _ σ)
        (u := (F.app (op ⦋0⦌)).app _ u) (v := (F.app (op ⦋0⦌)).app _ v)
        ((congrArg ((F.app (op ⦋0⦌)).app _) hu).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) _) σ))
        ((congrArg ((F.app (op ⦋0⦌)).app _) hv).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) _) σ)) := by
  refine congrArg SSet.π₀.mk (VertexFibreSimplex.ext rfl (funext fun i => ?_))
  fin_cases i <;>
    exact (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) (SSet.const_comp _ _))

/-- A morphism is the class of its simplex conjugated by the classes of its paths. -/
theorem comp_pathHom_eq_pathHom_comp_edgeHom {u v : (X _⦋0⦌) _⦋0⦌}
    (s : (X.vertexFibre (a := ⦋1⦌) ![u, v]) _⦋0⦌) :
    (show (⟨u⟩ : HomotopyCategory X hX) ⟶ ⟨v⟩ from SSet.π₀.mk s) ≫
        pathHom ((VertexFibreSimplex.edge s 1).ofEq (y₀ := v)
          (y₁ := (X.vertexMap ⦋1⦌ 1).app _ s.simplex) rfl rfl) =
      pathHom ((VertexFibreSimplex.edge s 0).ofEq (y₀ := u)
          (y₁ := (X.vertexMap ⦋1⦌ 0).app _ s.simplex) rfl rfl) ≫
        edgeHom s.simplex rfl rfl := by
  have := hX.isKan
  let T : ∀ i, SSet.Edge (![(X.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) s.simplex,
      (X.vertexMap ⦋1⦌ 1).app _ s.simplex] i) ((X.vertexMap ⦋1⦌ i).app _ s.simplex) := fun i ↦
    (SSet.Edge.id _).ofEq rfl (by fin_cases i <;> rfl)
  have hs := (pathPoint_edge_eq_self s).symm
  refine (congrArg (fun w : (X.vertexFibre (a := ⦋1⦌) ![u, v]) _⦋0⦌ ↦
    (show (⟨u⟩ : HomotopyCategory X hX) ⟶ ⟨v⟩ from SSet.π₀.mk w) ≫ _) hs).trans ?_
  refine (pathPoint_comp rfl rfl _ _ (fun i ↦ VertexFibreSimplex.edge s i) rfl rfl T rfl rfl).trans
    (congrArg (_ ≫ ·) ?_)
  refine (congrArg SSet.π₀.mk ?_).symm
  exact ofSimplex_eq_pathPoint _ _

/-- A path of edges carries the class of one end to that of the other. -/
theorem edgeHom_comp_pathHom {τ σ : (X _⦋1⦌) _⦋0⦌} (r : SSet.Edge τ σ)
    {u v w₀ w₁ : (X _⦋0⦌) _⦋0⦌}
    (hu : u = (X.vertexMap ⦋1⦌ 0).app _ τ) (hv : v = (X.vertexMap ⦋1⦌ 1).app _ τ)
    (hw₀ : w₀ = (X.vertexMap ⦋1⦌ 0).app _ σ) (hw₁ : w₁ = (X.vertexMap ⦋1⦌ 1).app _ σ)
    (p : SSet.Edge u w₀) (q : SSet.Edge v w₁)
    (hp : p.edge = (r.map (X.vertexMap ⦋1⦌ 0)).edge)
    (hq : q.edge = (r.map (X.vertexMap ⦋1⦌ 1)).edge) :
    edgeHom (hX := hX) τ hu hv ≫ pathHom q = pathHom p ≫ edgeHom σ hw₀ hw₁ := by
  have := hX.isKan
  subst hu hv hw₀ hw₁
  obtain rfl : p = r.map (X.vertexMap ⦋1⦌ 0) := SSet.Edge.ext hp
  obtain rfl : q = r.map (X.vertexMap ⦋1⦌ 1) := SSet.Edge.ext hq
  exact ofSimplex_comp_ofPaths (X := X) (hX := hX) (PathGroupoid.cls r)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) _ _
    ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm

section Ends

variable (h : ∀ a : SimplexCategory, (a ⟶ ⦋1⦌) → (Y.obj (op a) ⟶ X.obj (op a)))
  (hh : ∀ {a b : SimplexCategory} (g : a ⟶ b) (θ : b ⟶ ⦋1⦌),
    Y.map g.op ≫ h a (g ≫ θ) = h b θ ≫ X.map g.op)

/-- An end of a family. -/
def familyEnd (i : Fin 2) : Y ⟶ X where
  app a := h a.unop (SimplexCategory.const a.unop ⦋1⦌ i)
  naturality b _ g := hh g.unop (SimplexCategory.const b.unop ⦋1⦌ i)

include hh in
/-- The compatibility of a family, read at a simplex. -/
theorem family_map_apply {a b : SimplexCategory} (g : a ⟶ b) {θ : b ⟶ ⦋1⦌} {θ' : a ⟶ ⦋1⦌}
    (hθ : g ≫ θ = θ') {y : (Y.obj (op b)) _⦋0⦌} {y' : (Y.obj (op a)) _⦋0⦌}
    (hy : (Y.map g.op).app _ y = y') :
    (X.map g.op).app _ ((h b θ).app _ y) = (h a θ').app (op ⦋0⦌) y' := by
  subst hθ hy
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hh g θ) (op ⦋0⦌)) y).symm

/-- The edge of a family at an object. -/
def familyEdge (y : (Y _⦋0⦌) _⦋0⦌) : (X _⦋1⦌) _⦋0⦌ :=
  (h ⦋1⦌ (𝟙 _)).app _ ((Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ y)

include hh in
/-- The ends of the edge of a family are the values of the ends of the family. -/
theorem familyEnd_app_eq (i : Fin 2) (y : (Y _⦋0⦌) _⦋0⦌) :
    ((familyEnd h hh i).app (op ⦋0⦌)).app _ y =
      (X.vertexMap ⦋1⦌ i).app _ (familyEdge h y) :=
  (family_map_apply h hh (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (Category.comp_id _)
    (vertexMap_degenerate ⦋1⦌ y i)).symm

variable {hY : Y.IsSegalSpace}

/-- The component at an object of the transformation of a family. -/
noncomputable def endsApp (y : HomotopyCategory Y hY) :
    (HomotopyCategory.map (hY := hX) (familyEnd h hh 0)).obj y ⟶
      (HomotopyCategory.map (hY := hX) (familyEnd h hh 1)).obj y :=
  edgeHom (familyEdge h y.pt) (familyEnd_app_eq h hh 0 y.pt) (familyEnd_app_eq h hh 1 y.pt)

/-- The components commute with the classes of paths. -/
theorem endsApp_comp_map_pathHom {x y : (Y _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y) :
    endsApp (hX := hX) (hY := hY) h hh ⟨x⟩ ≫
        (HomotopyCategory.map (familyEnd h hh 1)).map (pathHom e) =
      (HomotopyCategory.map (familyEnd h hh 0)).map (pathHom e) ≫
        endsApp h hh ⟨y⟩ := by
  have := hY.isKan
  have := hX.isKan
  rw [map_pathHom, map_pathHom]
  let r : SSet.Edge (familyEdge h x) (familyEdge h y) :=
    e.map (Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫ h ⦋1⦌ (𝟙 _))
  have key : ∀ i : Fin 2, (e.map ((familyEnd h hh i).app (op ⦋0⦌))).edge =
      (r.map (X.vertexMap ⦋1⦌ i)).edge := fun i => by
    have : (familyEnd h hh i).app (op ⦋0⦌) =
        Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫ h ⦋1⦌ (𝟙 _) ≫ X.vertexMap ⦋1⦌ i := by
      rw [show X.vertexMap ⦋1⦌ i = X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op from rfl, ← hh,
        ← Category.assoc, ← Y.map_comp, ← op_comp,
        Subsingleton.elim (_ ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id, Y.map_id,
        Category.id_comp, Category.comp_id]
      rfl
    rw [this]
    rfl
  exact edgeHom_comp_pathHom r _ _ _ _ _ _ (key 0) (key 1)

/-- The components commute with the classes of edges. -/
theorem endsApp_comp_map_edgeHom (σ : (Y _⦋1⦌) _⦋0⦌) :
    endsApp (hX := hX) h hh ⟨(Y.vertexMap ⦋1⦌ 0).app _ σ⟩ ≫
        (HomotopyCategory.map (familyEnd h hh 1)).map (edgeHom (hX := hY) σ rfl rfl) =
      (HomotopyCategory.map (familyEnd h hh 0)).map (edgeHom σ rfl rfl) ≫
        endsApp h hh ⟨(Y.vertexMap ⦋1⦌ 1).app _ σ⟩ := by
  rw [map_edgeHom, map_edgeHom]
  have hs : ∀ (g : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) (j : Fin 2),
      (g ≫ SimplexCategory.σ j = 𝟙 _ →
        (Y.map g.op).app (op ⦋0⦌) ((Y.map (SimplexCategory.σ j).op).app _ σ) = σ) ∧
      ∀ k : Fin 2, g ≫ SimplexCategory.σ j =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ k →
        (Y.map g.op).app (op ⦋0⦌) ((Y.map (SimplexCategory.σ j).op).app _ σ) =
          (Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ ((Y.vertexMap ⦋1⦌ k).app _ σ) :=
    fun g j => by
      rw [← NatTrans.comp_app_apply, ← Y.map_comp, ← op_comp]
      refine ⟨fun e => by rw [e, op_id, Y.map_id]; rfl, fun k e => ?_⟩
      rw [e, op_comp, Y.map_comp]
      rfl
  let diag := (h ⦋1⦌ (𝟙 _)).app (op ⦋0⦌) σ
  have hd₀ : ((familyEnd h hh 0).app (op ⦋0⦌)).app _ ((Y.vertexMap ⦋1⦌ 0).app _ σ) =
      (X.vertexMap ⦋1⦌ 0).app _ diag :=
    (family_map_apply h hh (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Category.comp_id _) rfl).symm
  have hd₁ : ((familyEnd h hh 1).app (op ⦋0⦌)).app _ ((Y.vertexMap ⦋1⦌ 1).app _ σ) =
      (X.vertexMap ⦋1⦌ 1).app _ diag :=
    (family_map_apply h hh (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (Category.comp_id _) rfl).symm
  refine (edgeHom_comp
    ((h ⦋2⦌ (SimplexCategory.σ 1 ≫ 𝟙 _)).app _ ((Y.map (SimplexCategory.σ 0).op).app _ σ))
    ?_ ?_ ?_ _ _ _ _ hd₀ hd₁).trans
    (edgeHom_comp
      ((h ⦋2⦌ (SimplexCategory.σ 0 ≫ 𝟙 _)).app _ ((Y.map (SimplexCategory.σ 1).op).app _ σ))
      ?_ ?_ ?_ _ _ _ _ hd₀ hd₁).symm
  · exact family_map_apply h hh _ (by decide) ((hs _ 0).2 0 (by decide))
  · exact family_map_apply h hh _ (by decide) ((hs _ 0).1 (by decide))
  · exact family_map_apply h hh _ (by decide) ((hs _ 0).1 (by decide))
  · exact family_map_apply h hh _ (by decide) ((hs _ 1).1 (by decide))
  · exact family_map_apply h hh _ (by decide) ((hs _ 1).2 1 (by decide))
  · exact family_map_apply h hh _ (by decide) ((hs _ 1).1 (by decide))

/-- The edges of a family form a natural transformation between the functors of its ends. -/
noncomputable def endsTransformation :
    HomotopyCategory.map (hX := hY) (hY := hX) (familyEnd h hh 0) ⟶
      HomotopyCategory.map (familyEnd h hh 1) where
  app := endsApp h hh
  naturality {x y} g := by
    obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective g
    let U := HomotopyCategory.map (hX := hY) (hY := hX) (familyEnd h hh 0)
    let V := HomotopyCategory.map (hX := hY) (hY := hX) (familyEnd h hh 1)
    let q := pathHom (hX := hY) ((VertexFibreSimplex.edge s 1).ofEq (y₀ := y.pt)
      (y₁ := (Y.vertexMap ⦋1⦌ 1).app _ s.simplex) rfl rfl)
    let p := pathHom (hX := hY) ((VertexFibreSimplex.edge s 0).ofEq (y₀ := x.pt)
      (y₁ := (Y.vertexMap ⦋1⦌ 0).app _ s.simplex) rfl rfl)
    have key : (show x ⟶ y from SSet.π₀.mk s) ≫ q = p ≫ edgeHom s.simplex rfl rfl :=
      comp_pathHom_eq_pathHom_comp_edgeHom s
    have : IsIso q := isIso_pathHom _
    change U.map (SSet.π₀.mk s) ≫ endsApp h hh y = endsApp h hh x ≫ V.map (SSet.π₀.mk s)
    rw [← cancel_mono (V.map q), Category.assoc, Category.assoc, ← V.map_comp]
    refine ((congrArg (_ ≫ ·) (endsApp_comp_map_pathHom h hh _)).trans ?_).trans
      (congrArg (fun t => endsApp h hh x ≫ V.map t) key.symm)
    rw [V.map_comp, ← Category.assoc (endsApp h hh x)]
    refine Eq.trans ?_ (congrArg (· ≫ _) (endsApp_comp_map_pathHom h hh _).symm)
    rw [Category.assoc, endsApp_comp_map_edgeHom, ← Category.assoc, ← Category.assoc,
      ← U.map_comp, ← U.map_comp]
    exact congrArg (fun t => U.map t ≫ _) key

/-- The transformation of a family is carried along maps compatible with the families. -/
theorem endsTransformation_natural {hX' : X'.IsSegalSpace} {hY' : Y'.IsSegalSpace}
    {h' : ∀ a : SimplexCategory, (a ⟶ ⦋1⦌) → (Y'.obj (op a) ⟶ X'.obj (op a))}
    (hh' : ∀ {a b : SimplexCategory} (g : a ⟶ b) (θ : b ⟶ ⦋1⦌),
      Y'.map g.op ≫ h' a (g ≫ θ) = h' b θ ≫ X'.map g.op)
    (F : X ⟶ X') (G : Y ⟶ Y')
    (hFG : ∀ a θ, G.app (op a) ≫ h' a θ = h a θ ≫ F.app (op a)) (y : HomotopyCategory Y hY) :
    ∃ p q, (HomotopyCategory.map (hY := hX') F).map
        ((endsTransformation (hX := hX) h hh).app y) =
      eqToHom p ≫ (endsTransformation (hX := hX') h' hh').app
        ((HomotopyCategory.map (hY := hY') G).obj y) ≫ eqToHom q := by
  have hend : ∀ i, ((familyEnd h' hh' i).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((G.app (op ⦋0⦌)).app _ y.pt) =
        (F.app (op ⦋0⦌)).app _ (((familyEnd h hh i).app (op ⦋0⦌)).app _ y.pt) := fun i =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (hFG ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) _) y.pt
  refine ⟨congrArg HomotopyCategory.mk (hend 0).symm, congrArg HomotopyCategory.mk (hend 1), ?_⟩
  have he : (F.app (op ⦋1⦌)).app _ (familyEdge h y.pt) =
      familyEdge h' ((G.app (op ⦋0⦌)).app _ y.pt) := by
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (hFG ⦋1⦌ (𝟙 _)) (op ⦋0⦌))
      ((Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ y.pt))).symm.trans ?_
    exact congrArg ((h' ⦋1⦌ (𝟙 _)).app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (G.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) _) y.pt)
  refine (map_edgeHom F _ (familyEnd_app_eq h hh 0 y.pt) (familyEnd_app_eq h hh 1 y.pt)).trans ?_
  have key : ∀ {σ σ' : (X' _⦋1⦌) _⦋0⦌} {u v u' v' : (X' _⦋0⦌) _⦋0⦌}
      (hu : u = (X'.vertexMap ⦋1⦌ 0).app _ σ) (hv : v = (X'.vertexMap ⦋1⦌ 1).app _ σ)
      (hu' : u' = (X'.vertexMap ⦋1⦌ 0).app _ σ') (hv' : v' = (X'.vertexMap ⦋1⦌ 1).app _ σ')
      (_ : σ = σ') (p : (⟨u⟩ : HomotopyCategory X' hX') = ⟨u'⟩)
      (q : (⟨v'⟩ : HomotopyCategory X' hX') = ⟨v⟩),
      edgeHom σ hu hv = eqToHom p ≫ edgeHom σ' hu' hv' ≫ eqToHom q := by
    intro σ σ' u v u' v' hu hv hu' hv' e p q
    cases p
    cases q
    subst e
    simp
  exact key _ _ (familyEnd_app_eq h' hh' 0 _) (familyEnd_app_eq h' hh' 1 _) he _ _

end Ends

end CobordismLow.DimensionOne
