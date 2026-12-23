import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins

/-!
# Pinned lifts of two slabs over three edges

Two slabs over three edges, the first edge of the bottom and the top idle, lift strictly to the
pinned space over one lift of the three edges, the pins of the idle edges carried along the
columns.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_top_square`: a square with idle top, pinned.
* `CobordismLow.DimensionTwo.DualPart.exists_pinned_slabs`: the two slabs, pinned.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

variable (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
  ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))

/-- The vertices of the two rows of a grid are the ends of its columns. -/
theorem levelMap_vertex_row {W : SimplicialObject (SimplicialObject SSet.{0})} {a : ℕ}
    (k : ((W _⦋a⦌) _⦋1⦌) _⦋0⦌) (i : Fin (a + 1)) (j : Fin 2) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)
        (((W _⦋a⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) k) =
      ((W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
        ((vertexApp W (op ⦋a⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k) :=
  congrArg (fun t => t.app (op ⦋0⦌) k)
    ((W.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op).naturality
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)

/-- The two ends of a pinned column have one mark. -/
theorem markOf_column (c : ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌) (i j : Fin 2) :
    markOf (pinnedMark Y)
        (((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) c) =
      markOf (pinnedMark Y)
        (((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) c) := by
  have h : ∀ i : Fin 2, (pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫
      (pinnedMark Y).app (op ⦋0⦌) = (pinnedMark Y).app (op ⦋1⦌) := fun i =>
    ((pinnedMark Y).naturality _).trans (Category.comp_id _)
  exact (congrArg (fun t => t.app (op ⦋0⦌) c) (h i)).trans
    (congrArg (fun t => t.app (op ⦋0⦌) c) (h j)).symm

/-- The columns of a face of a slab are its columns at the vertices of the face. -/
theorem vertexApp_face {W : SimplicialObject (SimplicialObject SSet.{0})}
    (U : ((W _⦋2⦌) _⦋1⦌) _⦋0⦌) {θ : ⦋1⦌ ⟶ ⦋2⦌} {r : Fin 2} {q : Fin 3}
    (e : SimplexCategory.const ⦋0⦌ ⦋1⦌ r ≫ θ = SimplexCategory.const ⦋0⦌ ⦋2⦌ q) :
    (vertexApp W (op ⦋1⦌) (op ⦋1⦌) r).app (op ⦋0⦌)
        (((W.map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌) U) =
      (vertexApp W (op ⦋2⦌) (op ⦋1⦌) q).app (op ⦋0⦌) U := by
  refine congrArg (fun t => t.app (op ⦋0⦌) U) (?_ : (W.map θ.op).app (op ⦋1⦌) ≫
    vertexApp W (op ⦋1⦌) (op ⦋1⦌) r = vertexApp W (op ⦋2⦌) (op ⦋1⦌) q)
  dsimp only [vertexApp]
  rw [← NatTrans.comp_app, ← W.map_comp, ← op_comp]
  exact congrArg (fun t => (W.map (Quiver.Hom.op t)).app (op ⦋1⦌)) e

include hY in
/-- A square with idle top has a pinned lift whose top is an identity. -/
theorem exists_top_square {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {x : levelPoint Y 0}
    (hU : SSet.π₀.mk (((Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)) :
    ∃ (b : MarkedBicat (isMarked_pinned hrows hcols)) (K : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (ψ : (isPinned_pinned hrows hcols).Cell
        (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K) (idArr b).edge),
      IsIso ψ ∧ (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K = U := by
  obtain ⟨b, t, ψ, hψ, ht, -, -⟩ := exists_unit_edge hrows hcols hU
  have col : ∀ i : Fin 2, ∃ c : ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌,
      (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c =
        (vertexApp Y (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) U ∧
      ((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) c =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t := fun i =>
    exists_pinned_column (Y := Y) _ (hY 1) _ _ ((levelMap_mapPoint (pinnedι Y) _ t).symm.trans
      ((congrArg (levelMap _) ht).trans (levelMap_vertex_row U i 1)))
  choose c hc hct using col
  obtain ⟨K, hK, hKv⟩ := exists_pinned_grid U c hc
  have e : ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K = t :=
    pinned_point_ext ((congrArg (fun w => w.app (op ⦋0⦌) K) (((pinnedι Y).app (op ⦋1⦌)).naturality
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).trans ((congrArg
        (fun w => ((Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) w) hK).trans
          ht.symm)) fun u => (levelMap_vertex_row K u 1).trans
        ((congrArg (((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌))
          (hKv u)).trans (hct u))
  exact ⟨b, K, eqToHom (congrArg HoPoint.mk e) ≫ ψ, inferInstance, hK⟩

/-- The image of an end of a pinned column over a column of a grid is a vertex of its rows. -/
theorem mapPoint_end_of_column {a : ℕ} {U : ((Y _⦋a⦌) _⦋1⦌) _⦋0⦌} {i : Fin (a + 1)}
    {c : ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hc : (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c =
      (vertexApp Y (op ⦋a⦌) (op ⦋1⦌) i).app (op ⦋0⦌) U) (j : Fin 2) :
    mapPoint (pinnedι Y)
        (((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) c) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)
        (((Y _⦋a⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) U) :=
  ((congrArg (fun t => t.app (op ⦋0⦌) c) (((pinnedι Y).app (op ⦋0⦌)).naturality
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)).trans
      (congrArg (fun v => ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) v)
        hc)).trans (levelMap_vertex_row U i j).symm

/-- The ends of a pinned edge over an edge of a triangle lie over its vertices. -/
theorem mapPoint_ends_of_edge {T : levelPoint Y 2} {e : levelPoint (pinned Y) 1} {i i' : Fin 3}
    (hii' : i ≤ i') (he : mapPoint (pinnedι Y) e = edgeOf Y T i i') :
    mapPoint (pinnedι Y) (startOf e) = levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) T ∧
      mapPoint (pinnedι Y) (endOf e) = levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i') T :=
  ⟨(levelMap_mapPoint (pinnedι Y) _ e).symm.trans ((congrArg (levelMap _) he).trans
      (IsPinned.levelMap_edge_vertex T hii').1),
    (levelMap_mapPoint (pinnedι Y) _ e).symm.trans ((congrArg (levelMap _) he).trans
      (IsPinned.levelMap_edge_vertex T hii').2)⟩

/-- A pinned edge of a triangle is determined by its image and by its two vertices. -/
theorem pinned_edgeOf_ext {P : levelPoint (pinned Y) 2} {t : levelPoint (pinned Y) 1}
    {i i' : Fin 3} (hii' : i ≤ i')
    (h : edgeOf Y (mapPoint (pinnedι Y) P) i i' = mapPoint (pinnedι Y) t)
    (h₀ : levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) P = startOf t)
    (h₁ : levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i') P = endOf t) :
    edgeOf (pinned Y) P i i' = t := by
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by decide
  obtain ⟨q₀, q₁⟩ := IsPinned.levelMap_edge_vertex P hii'
  refine pinned_point_ext ((IsPinned.mapPoint_edgeOf (pinnedι Y) _ i i').trans h) fun u => ?_
  fin_cases u
  · exact (congrArg (levelMap · _) e₀).trans
      (q₀.trans (h₀.trans (congrArg (levelMap · t) e₀.symm)))
  · exact (congrArg (levelMap · _) e₁).trans
      (q₁.trans (h₁.trans (congrArg (levelMap · t) e₁.symm)))

/-- The vertices of a triangle of a simplex are its vertices. -/
theorem levelMap_vertex_triangleOf {W : SimplicialObject (SimplicialObject SSet.{0})} {n : ℕ}
    (L : levelPoint W n) {i₀ i₁ i₂ : Fin (n + 1)} (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (u : Fin 3) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ u) (triangleOf W L i₀ i₁ i₂) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ (![i₀, i₁, i₂] u)) L := by
  refine IsPinned.levelMap_levelMap ?_ L
  ext q
  fin_cases q
  fin_cases u <;>
    simp [SimplexCategory.mkOfLeComp, sup_of_le_right h₀₁, sup_of_le_right h₁₂]

include hY in
/-- A pin over a vertex of a row of a grid is carried along the column there. -/
theorem exists_column_pin {a : ℕ} (U : ((Y _⦋a⦌) _⦋1⦌) _⦋0⦌) (i : Fin (a + 1)) (j : Fin 2)
    {x : levelPoint (pinned Y) 0}
    (hx : mapPoint (pinnedι Y) x = levelMap (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)
      (((Y _⦋a⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) U)) :
    ∃ c, (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c =
        (vertexApp Y (op ⦋a⦌) (op ⦋1⦌) i).app (op ⦋0⦌) U ∧
      ((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) c = x ∧
      ∀ j', mapPoint (pinnedι Y)
          (((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j').op).app (op ⦋0⦌) c) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋a⦌ i)
          (((Y _⦋a⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j').op).app (op ⦋0⦌) U) := by
  obtain ⟨c, hc, hcx⟩ := exists_pinned_column (Y := Y) _ (hY j) _ x
    (hx.trans (levelMap_vertex_row U i j))
  exact ⟨c, hc, hcx, mapPoint_end_of_column hc⟩

/-- A column of a pinned square over a face of a slab lies over the column of the slab there. -/
theorem mapPoint_column_of_face {V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    {K : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {θ : ⦋1⦌ ⟶ ⦋2⦌}
    (hK : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K =
      ((Y.map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌) V) {r : Fin 2} {q : Fin 3}
    (e : SimplexCategory.const ⦋0⦌ ⦋1⦌ r ≫ θ = SimplexCategory.const ⦋0⦌ ⦋2⦌ q) :
    (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) r).app (op ⦋0⦌) K) =
      (vertexApp Y (op ⦋2⦌) (op ⦋1⦌) q).app (op ⦋0⦌) V := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, pinnedι_vertexApp,
    NatTrans.comp_app, ConcreteCategory.comp_apply, hK]
  exact vertexApp_face V e

/-- The rows of a pinned grid lie over the rows of its image. -/
theorem mapPoint_row {a : ℕ} (k : ((pinned Y _⦋a⦌) _⦋1⦌) _⦋0⦌) (j : Fin 2) :
    mapPoint (pinnedι Y)
        (((pinned Y _⦋a⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) k) =
      ((Y _⦋a⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
        ((((pinnedι Y).app (op ⦋a⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k) :=
  congrArg (fun t => t.app (op ⦋0⦌) k) (((pinnedι Y).app (op ⦋a⦌)).naturality
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)

/-- A row of a pinned slab over a triangle of a simplex, with the pins of the simplex at the ends
of its columns, is the pinned triangle. -/
theorem row_eq_triangleOf {k : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌} {L : levelPoint (pinned Y) 3}
    {i₀ i₁ i₂ : Fin 4} (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) {j : Fin 2}
    (h : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
        ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k) =
      triangleOf Y (mapPoint (pinnedι Y) L) i₀ i₁ i₂)
    (hv : ∀ u, ((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
        ((vertexApp (pinned Y) (op ⦋2⦌) (op ⦋1⦌) u).app (op ⦋0⦌) k) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![i₀, i₁, i₂] u)) L) :
    ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) k =
      triangleOf (pinned Y) L i₀ i₁ i₂ :=
  pinned_point_ext
    ((mapPoint_row k j).trans (h.trans (IsPinned.mapPoint_triangleOf (pinnedι Y) L i₀ i₁ i₂).symm))
    fun u => (levelMap_vertex_row k u j).trans
      ((hv u).trans (levelMap_vertex_triangleOf L h₀₁ h₁₂ u).symm)

include hY in
/-- Two slabs over three edges lift strictly over one lift of the three edges, starting from a
pinned edge over the first edge of the bottom and a pinned square over a face of the upper slab,
whose pins give the marks. -/
theorem exists_pinned_lifts {z : levelPoint Y 3} {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hU : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      triangleOf Y z 0 1 3)
    (hV : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
      triangleOf Y z 0 2 3)
    {t : levelPoint (pinned Y) 1}
    (ht : mapPoint (pinnedι Y) t = edgeOf Y
      (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U) 1 2)
    {K : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hK : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K =
      ((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V) :
    ∃ (L : levelPoint (pinned Y) 3) (k l : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌),
      mapPoint (pinnedι Y) L = z ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l = V ∧
        ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) k =
          triangleOf (pinned Y) L 0 1 3 ∧
        ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) l =
          triangleOf (pinned Y) L 0 2 3 ∧
        edgeOf (pinned Y)
          (((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) k) 1 2 = t ∧
        (((pinned Y).δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) l = K ∧
        markAt (pinnedMark Y) L 0 = markOf (pinnedMark Y) (startOf
          (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K)) ∧
        markAt (pinnedMark Y) L 1 = markOf (pinnedMark Y) (startOf t) ∧
        markAt (pinnedMark Y) L 2 = markOf (pinnedMark Y) (endOf
          (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K)) ∧
        markAt (pinnedMark Y) L 3 = markOf (pinnedMark Y) (endOf t) := by
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by decide
  let pin := fun (c : ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌) (j : Fin 2) =>
    ((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) c
  let d := fun (r : Fin 2) => (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) r).app (op ⦋0⦌) K
  -- the pins of the ends of the idle edges carried along the columns
  obtain ⟨ht₁, ht₂⟩ := mapPoint_ends_of_edge (by decide : (1 : Fin 3) ≤ 2) ht
  obtain ⟨c₁, hc₁, hc₁x, hc₁e⟩ := exists_column_pin hY U 1 0 ht₁
  obtain ⟨c₃, hc₃, hc₃x, hc₃e⟩ := exists_column_pin hY U 2 0 ht₂
  have hd₀ := mapPoint_column_of_face hK (r := 0) (q := 0) (by decide)
  have hd₂ := mapPoint_column_of_face hK (r := 1) (q := 1) (by decide)
  have mid : ∀ (i : Fin 3),
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
          (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 1, 3] i)) z ∧
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
          (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 2, 3] i)) z := fun i =>
    ⟨(congrArg (levelMap _) hU).trans (IsPinned.levelMap_levelMap (by fin_cases i <;> decide) z),
      (congrArg (levelMap _) hV).trans (IsPinned.levelMap_levelMap (by fin_cases i <;> decide) z)⟩
  obtain ⟨c₀, hc₀, hc₀x, -⟩ := exists_column_pin hY U 0 1 (x := pin (d 0) 0)
    ((mapPoint_end_of_column hd₀ 0).trans ((mid 0).2.trans (mid 0).1.symm))
  obtain ⟨d₃, hd₃, hd₃x, -⟩ := exists_column_pin hY V 2 0 (x := pin c₃ 1)
    ((hc₃e 1).trans ((mid 2).1.trans (mid 2).2.symm))
  -- the middle simplex and the two grids
  obtain ⟨L, hLz, hL⟩ := exists_pinned_point z ![pin (d 0) 0, pin c₁ 1, pin (d 1) 0, pin c₃ 1]
    fun i => by
      fin_cases i
      exacts [(mapPoint_end_of_column hd₀ 0).trans (mid 0).2, (hc₁e 1).trans (mid 1).1,
        (mapPoint_end_of_column hd₂ 0).trans (mid 1).2, (hc₃e 1).trans (mid 2).1]
  obtain ⟨k, hk, hkv⟩ := exists_pinned_grid U ![c₀, c₁, c₃] fun i => by
    fin_cases i
    exacts [hc₀, hc₁, hc₃]
  obtain ⟨l, hl, hlv⟩ := exists_pinned_grid V ![d 0, d 1, d₃] fun i => by
    fin_cases i
    exacts [hd₀, hd₂, hd₃]
  have hv := fun (u : Fin 3) (j : Fin 2) => congrArg (pin · j) (hkv u)
  have hw := fun (u : Fin 3) (j : Fin 2) => congrArg (pin · j) (hlv u)
  refine ⟨L, k, l, hLz, hk, hl,
    row_eq_triangleOf (by decide) (by decide) (by rw [hk, hLz]; exact hU)
      (fun u => (hv u 1).trans (Eq.trans ?_ (hL _).symm)),
    row_eq_triangleOf (by decide) (by decide) (by rw [hl, hLz]; exact hV)
      (fun u => (hw u 0).trans (Eq.trans ?_ (hL _).symm)),
    pinned_edgeOf_ext (by decide) ((congrArg (fun w => edgeOf Y w 1 2)
        ((mapPoint_row k 0).trans (congrArg _ hk))).trans ht.symm)
      ((levelMap_vertex_row k 1 0).trans ((hv 1 0).trans hc₁x))
      ((levelMap_vertex_row k 2 0).trans ((hv 2 0).trans hc₃x)),
    pinned_grid_ext ((congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) l)
      ((pinnedι Y).naturality (SimplexCategory.δ (2 : Fin 3)).op)).trans
        ((congrArg (((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)) hl).trans hK.symm)) fun r => ?_,
    ?_, ?_, ?_, ?_⟩
  · fin_cases u
    exacts [hc₀x, rfl, rfl]
  · fin_cases u
    exacts [rfl, rfl, hd₃x]
  · fin_cases r
    exacts [(vertexApp_face l (q := 0) (by decide)).trans (hlv 0),
      (vertexApp_face l (q := 1) (by decide)).trans (hlv 1)]
  · exact (congrArg (markOf _) (hL 0)).trans ((markOf_column (d 0) 0 1).trans
      (congrArg (markOf _) ((levelMap_vertex_row K 0 1).symm.trans (congrArg (levelMap · _) e₀))))
  · exact (congrArg (markOf _) (hL 1)).trans ((markOf_column c₁ 1 0).trans
      (congrArg (markOf _) hc₁x))
  · exact (congrArg (markOf _) (hL 2)).trans ((markOf_column (d 1) 0 1).trans
      (congrArg (markOf _) ((levelMap_vertex_row K 1 1).symm.trans (congrArg (levelMap · _) e₁))))
  · exact (congrArg (markOf _) (hL 3)).trans ((markOf_column c₃ 1 0).trans
      (congrArg (markOf _) hc₃x))

include hY in
/-- Two slabs over three edges, the first edge of the bottom and the top idle, have strict lifts
to the pinned space over one lift of the three edges, with marks two by two. -/
theorem exists_pinned_slabs {z : levelPoint Y 3} {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hU : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      triangleOf Y z 0 1 3)
    (hV : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
      triangleOf Y z 0 2 3)
    {x₁ : levelPoint Y 0}
    (hbottom : SSet.π₀.mk (edgeOf Y
        (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U) 1 2) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    {b : MarkedBicat (isMarked_pinned hrows hcols)} {K : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (ψ : (isPinned_pinned hrows hcols).Cell
      (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K) (idArr b).edge)
    (hK : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K =
      ((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V) :
    ∃ (a : MarkedBicat (isMarked_pinned hrows hcols)) (L : levelPoint (pinned Y) 3)
      (P Q : levelPoint (pinned Y) 2) (k l : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌)
      (W₁ : (isPinned_pinned hrows hcols).Cell (triangleOf (pinned Y) P 0 1 2)
        (triangleOf (pinned Y) L 0 1 3))
      (W₂ : (isPinned_pinned hrows hcols).Cell (triangleOf (pinned Y) L 0 2 3)
        (triangleOf (pinned Y) Q 0 1 2))
      (φ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) P 1 2) (idArr a).edge)
      (_ : edgeOf (pinned Y) Q 0 1 =
        ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K)
      (_ : edgeOf (pinned Y) L 0 2 =
        ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) K),
      mapPoint (pinnedι Y) L = z ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l = V ∧
        HoPoint.arrow W₁ = HoArrow.ofEdge k ∧ HoPoint.arrow W₂ = HoArrow.ofEdge l ∧
        IsIso φ ∧ ((pinned Y).δ (2 : Fin 3) |>.app (op ⦋1⦌)).app (op ⦋0⦌) l = K ∧
        (markAt (pinnedMark Y) L 0 = b.mark ∧ markAt (pinnedMark Y) L 1 = a.mark ∧
          markAt (pinnedMark Y) L 2 = b.mark ∧ markAt (pinnedMark Y) L 3 = a.mark) := by
  obtain ⟨a, t, φ, hφ, ht, hta, hta'⟩ := exists_unit_edge hrows hcols hbottom
  obtain ⟨L, k, l, hLz, hk, hl, hk₁, hl₀, eP, hlK, m₀, m₁, m₂, m₃⟩ :=
    exists_pinned_lifts hY hU hV ht hK
  obtain ⟨hs, hs'⟩ := markOf_eq_of_cell (h := isMarked_pinned hrows hcols)
    (f := ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K)
    (g := (idArr b).edge) ψ
  let P := ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) k
  let Q := ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) l
  let h := isMarked_pinned hrows hcols
  obtain ⟨W₁, hW₁⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 2) (HoArrow.ofEdge k)
    (p := ⟨triangleOf (pinned Y) P 0 1 2⟩) (q := ⟨triangleOf (pinned Y) L 0 1 3⟩)
    (triangleOf_self _).symm hk₁
  obtain ⟨W₂, hW₂⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 2) (HoArrow.ofEdge l)
    (p := ⟨triangleOf (pinned Y) L 0 2 3⟩) (q := ⟨triangleOf (pinned Y) Q 0 1 2⟩)
    hl₀ (triangleOf_self _).symm
  have eL : edgeOf (pinned Y) L 0 2 =
      ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) K := by
    rw [← IsPinned.levelMap_δ_two L 0 2 3, ← hl₀, ← hlK]
    exact (edgeSource_map ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op) l).symm
  have eQ : edgeOf (pinned Y) Q 0 1 =
      ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K := by
    rw [← IsPinned.levelMap_δ_two Q 0 1 2, triangleOf_self, ← hlK]
    exact (edgeTarget_map ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op) l).symm
  exact ⟨a, L, P, Q, k, l, W₁, W₂, eqToHom (congrArg HoPoint.mk eP) ≫ φ, eQ, eL, hLz, hk, hl,
    hW₁, hW₂, inferInstance, hlK, m₀.trans (hs.trans (idArr b).start_eq), m₁.trans hta,
    m₂.trans (hs'.trans (idArr b).end_eq), m₃.trans hta'⟩

end CobordismLow.DimensionTwo.DualPart
