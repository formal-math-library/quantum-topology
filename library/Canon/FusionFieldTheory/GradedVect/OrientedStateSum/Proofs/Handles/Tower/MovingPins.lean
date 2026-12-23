/-
Several pins of one simplex, and the edges between two pins of a vertex.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.RepinnedParts
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins

/-!
# Several pins of one simplex

A simplex with pins indexed by a preorder is a family over the pairs of a vertex and an index.
Its edges between two pins of one vertex are degenerate, so they are invertible, and a cell
between two such edges along an edge of vertices is invertible.  So a cut surface at one set of
pins is one at another set with the same outer pins, the middle circles read through these edges.

## Main definitions and results

* `HigherCat.Bridge.VertexPaths.pair`: two pins of one vertex; `pinArr`: a pinned edge.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.pinsFamily`: **the family of several pins.**
* `HigherCat.Bridge.nonempty_pinArr_pair_iso`: **pins along an edge of vertices.**
* `FusionFieldTheory.CosliceTwo.SimplexFamily.exists_parts_of_pins`: **cut surfaces.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

noncomputable section

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {N a : SimplexCategoryᵒᵖ}

/-- A vertex of an image along an operator of the first direction. -/
theorem vertexOf_map {M : SimplexCategoryᵒᵖ} (θ : N ⟶ M) (y : ((Y.obj N).obj a) _⦋0⦌)
    (v : Fin (M.unop.len + 1)) :
    vertexOf (((Y.map θ).app a).app (op ⦋0⦌) y) v = vertexOf y (θ.unop.toOrderHom v) :=
  (ConcreteCategory.congr_hom (congrArg (fun t : Y.obj N ⟶ Y.obj (op ⦋0⦌) =>
    (t.app a).app (op ⦋0⦌))
    (Y.map_comp θ (SimplexCategory.const ⦋0⦌ M.unop v).op)) y).symm.trans
    (congrArg (fun s : ⦋0⦌ ⟶ N.unop => ((Y.map s.op).app a).app (op ⦋0⦌) y)
      (SimplexCategory.const_comp ⦋0⦌ θ.unop v))

/-- The pins of a vertex. -/
def VertexPaths.vertex {y : ((Y.obj N).obj a) _⦋0⦌} (P : VertexPaths y)
    (v : Fin (N.unop.len + 1)) : VertexPaths (N := op ⦋0⦌) (vertexOf y v) where
  mark _ := P.mark v
  path _ := P.path v
  path_start _ := (P.path_start v).trans (congrArg SSet.const
    (vertexOf_map (SimplexCategory.const ⦋0⦌ N.unop v).op y _).symm)
  path_end _ := P.path_end v

/-- Two pins of one vertex are the pins of the degenerate edge on it. -/
def VertexPaths.pair {z : ((Y _⦋0⦌).obj a) _⦋0⦌} (Q Q' : VertexPaths (N := op ⦋0⦌) z) :
    VertexPaths (N := op ⦋1⦌)
      (((Y.map (SimplexCategory.σ (0 : Fin 1)).op).app a).app (op ⦋0⦌) z) where
  mark := ![Q.mark (0 : Fin 1), Q'.mark (0 : Fin 1)]
  path := ![Q.path (0 : Fin 1), Q'.path (0 : Fin 1)]
  path_start := Fin.forall_fin_two.2
    ⟨(Q.path_start (0 : Fin 1)).trans (congrArg SSet.const (Eq.symm
      ((vertexOf_map (SimplexCategory.σ (0 : Fin 1)).op z (0 : Fin 2)).trans (congrArg (vertexOf z)
        (Subsingleton.elim (α := Fin 1) _ _))))),
    (Q'.path_start (0 : Fin 1)).trans (congrArg SSet.const (Eq.symm
      ((vertexOf_map (SimplexCategory.σ (0 : Fin 1)).op z (1 : Fin 2)).trans (congrArg (vertexOf z)
        (Subsingleton.elim (α := Fin 1) _ _)))))⟩
  path_end := Fin.forall_fin_two.2 ⟨Q.path_end (0 : Fin 1), Q'.path_end (0 : Fin 1)⟩

/-- The mark at a vertex of a pinned point. -/
theorem markAt_pinPoint {n : ℕ} {y : levelPoint Y n}
    (P : VertexPaths (N := op ⦋n⦌) (a := op ⦋0⦌) y) (v : Fin (n + 1)) :
    markAt (pinnedMark Y) (pinPoint (N := op ⦋n⦌) (a := op ⦋0⦌) P) v = P.mark v :=
  (congrArg (markOf (pinnedMark Y)) (levelMap_pinPoint (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op P
    (P.vertex v) rfl (fun _ => rfl) fun _ => rfl)).trans (markOf_pinPoint (P.vertex v))

variable {h : IsMarked (pinnedMark Y)} {b c : MarkedBicat h}

/-- A pinned edge as a 1-morphism between its marks. -/
def pinArr {y : levelPoint Y 1} (P : VertexPaths (N := op ⦋1⦌) (a := op ⦋0⦌) y)
    (hb : P.mark (0 : Fin 2) = b.mark) (hc : P.mark (1 : Fin 2) = c.mark) : b ⟶ c where
  edge := pinPoint (N := op ⦋1⦌) (a := op ⦋0⦌) P
  start_eq := (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark Y) (levelMap θ _))
    (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
      ((markAt_pinPoint P 0).trans hb)
  end_eq := (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark Y) (levelMap θ _))
    (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
      ((markAt_pinPoint P 1).trans hc)

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ m, IsSegalSpace (Y ⋙ (evaluation _ _).obj m))

include hrows hcols in
/-- **The edge between two pins of one vertex is invertible.** -/
theorem isInvertible_pinArr_pair {z : levelPoint Y 0}
    (Q Q' : VertexPaths (N := op ⦋0⦌) (a := op ⦋0⦌) z) (hb : Q.mark (0 : Fin 1) = b.mark)
    (hc : Q'.mark (0 : Fin 1) = c.mark) :
    CobordismLow.DimensionTwo.DualPart.IsInvertible (pinArr (Q.pair Q') hb hc) :=
  isInvertible_of_π₀_eq_degenerate hrows hcols _ z
    (congrArg SSet.π₀.mk (pinnedι_pinPoint (Q.pair Q')))

include hrows hcols in
/-- **Pins along an edge of vertices**: the edges between two pins at its two ends are
isomorphic. -/
theorem nonempty_pinArr_pair_iso {z : ((Y _⦋0⦌).obj (op ⦋1⦌)) _⦋0⦌}
    (Q Q' : VertexPaths (N := op ⦋0⦌) (a := op ⦋1⦌) z) (hb : Q.mark (0 : Fin 1) = b.mark)
    (hc : Q'.mark (0 : Fin 1) = c.mark) :
    Nonempty (pinArr ((Q.endPins 0).pair (Q'.endPins 0)) hb hc ≅
      pinArr ((Q.endPins 1).pair (Q'.endPins 1)) hb hc) := by
  have hend : ∀ i, ((pinned Y _⦋1⦌).map (endMap i)).app (op ⦋0⦌) (pinPoint (Q.pair Q')) =
      (pinArr ((Q.endPins i).pair (Q'.endPins i)) hb hc).edge := fun i =>
    rowMap_pinPoint (endMap i) (Q.pair Q') ((Q.endPins i).pair (Q'.endPins i))
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((Y.map (SimplexCategory.σ (0 : Fin 1)).op).naturality (endMap i)) (op ⦋0⦌)) z).symm
      rfl (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hs : edgeSource (pinned Y _⦋1⦌) (pinPoint (Q.pair Q')) =
      (pinArr ((Q.endPins 0).pair (Q'.endPins 0)) hb hc).edge := by
    refine Eq.trans ?_ (hend 0)
    exact congrArg (fun s : ⦋0⦌ ⟶ ⦋1⦌ =>
      ((pinned Y _⦋1⦌).map s.op).app (op ⦋0⦌) (pinPoint (Q.pair Q'))) (by decide)
  have ht : edgeTarget (pinned Y _⦋1⦌) (pinPoint (Q.pair Q')) =
      (pinArr ((Q.endPins 1).pair (Q'.endPins 1)) hb hc).edge := by
    refine Eq.trans ?_ (hend 1)
    exact congrArg (fun s : ⦋0⦌ ⟶ ⦋1⦌ =>
      ((pinned Y _⦋1⦌).map s.op).app (op ⦋0⦌) (pinPoint (Q.pair Q'))) (by decide)
  let e : h.isPinned.Cell _ _ := HoPoint.edgeHom
    (p := (pinArr ((Q.endPins 0).pair (Q'.endPins 0)) hb hc).point)
    (q := (pinArr ((Q.endPins 1).pair (Q'.endPins 1)) hb hc).point) _ hs ht
  have he : IsIso e := by
    refine isIso_of_isIso_image hrows hcols e ?_
    refine (congrArg (fun t => HoArrow.IsIso (HoArrow.map _ t))
      (HoPoint.arrow_edgeHom _ _ _)).mpr ?_
    rw [HoArrow.map_ofEdge]
    refine (HoArrow.isIso_ofEdge_iff _).2 ?_
    refine (congrArg (HigherCat.IsInvertible (Y _⦋1⦌)) (pinnedι_pinPoint (Q.pair Q'))).mpr ?_
    refine IsInvertible.map (Y.map (SimplexCategory.σ (0 : Fin 1)).op) ?_
    refine (isInvertible_congr_of_π₀_mk_eq (hrows _).1 (?_ : SSet.π₀.mk z = SSet.π₀.mk
      (degeneratePoint (op ⦋1⦌) (Q.mark (0 : Fin 1))))).2 ?_
    · refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv (Q.path (0 : Fin 1))) ?_ ?_)
      · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]
        refine (congrArg SSet.yonedaEquiv (Q.path_start (0 : Fin 1))).trans
          ((SSet.yonedaEquiv_const _).trans ?_)
        change ((Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app _).app _ z = z
        rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
        rfl
      · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]
        exact (congrArg SSet.yonedaEquiv (Q.path_end (0 : Fin 1))).trans
          (SSet.yonedaEquiv_const _)
    · refine (congrArg (HigherCat.IsInvertible (Y _⦋0⦌)) (?_ : _ =
        ((Y _⦋0⦌).σ 0).app (op ⦋0⦌) (Q.mark (0 : Fin 1)))).mpr (isInvertible_degenerate _ _)
      exact congrArg (fun s : ⦋1⦌ ⟶ ⦋0⦌ =>
        ((Y _⦋0⦌).map s.op).app (op ⦋0⦌) (Q.mark (0 : Fin 1))) (by decide)
  exact ⟨isoOfCell (asIso e)⟩

end HigherCat.Bridge

namespace FusionFieldTheory.CosliceTwo.SimplexFamily

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {n : ℕ} {ι : Type} [Preorder ι]
  {y : levelPoint Y n} (P : ι → VertexPaths (N := op ⦋n⦌) (a := op ⦋0⦌) y)

/-- The pins of a chain of vertices and indices. -/
def chainPins {M : ℕ} (e : Fin (M + 1) →o Fin (n + 1) × ι) :
    VertexPaths (N := op ⦋M⦌) (a := op ⦋0⦌)
      (levelMap (SimplexCategory.mkHom (OrderHom.fst.comp e)) y) where
  mark v := (P (e v).2).mark (e v).1
  path v := (P (e v).2).path (e v).1
  path_start v := ((P (e v).2).path_start (e v).1).trans (congrArg SSet.const
    (vertexOf_map (SimplexCategory.mkHom (OrderHom.fst.comp e)).op y v).symm)
  path_end v := (P (e v).2).path_end (e v).1

/-- The operators act on the chains. -/
theorem levelMap_pinPoint_chainPins {K M : ℕ} (θ : ⦋M⦌ ⟶ ⦋K⦌)
    (e : Fin (K + 1) →o Fin (n + 1) × ι) :
    levelMap θ (HigherCat.Bridge.pinPoint (chainPins P e)) =
      HigherCat.Bridge.pinPoint (chainPins P (e.comp θ.toOrderHom)) :=
  levelMap_pinPoint θ.op (chainPins P e) (chainPins P (e.comp θ.toOrderHom))
    (IsPinned.levelMap_levelMap (SimplexCategory.Hom.ext _ _ rfl) y) (fun _ => rfl) fun _ => rfl

/-- **The family of a simplex with several pins.** -/
def pinsFamily : SimplexFamily (pinned Y) (Fin (n + 1) × ι) where
  simplex _ e := HigherCat.Bridge.pinPoint (chainPins P e)
  levelMap_simplex := levelMap_pinPoint_chainPins P

/-- The simplices of one of the pins, mixed along a map to the indices. -/
theorem simplex_ofPoint_pinPoint (Q : VertexPaths (N := op ⦋n⦌) (a := op ⦋0⦌) y)
    (e : Fin (n + 1) →o Fin (n + 1) × ι) (he : ∀ i, (e i).1 = i)
    (hm : ∀ i, Q.mark i = (P (e i).2).mark i) (hp : ∀ i, Q.path i = (P (e i).2).path i)
    (M : ℕ) (l : Fin (M + 1) →o Fin (n + 1)) :
    (ofPoint (HigherCat.Bridge.pinPoint Q)).simplex M l = (pinsFamily P).simplex M (e.comp l) := by
  have hl : OrderHom.fst.comp (e.comp l) = l := OrderHom.ext _ _ (funext fun v => he (l v))
  refine levelMap_pinPoint (SimplexCategory.mkHom l).op Q (chainPins P (e.comp l))
    (congrArg (fun t => levelMap (SimplexCategory.mkHom t) y) hl).symm (fun v => ?_) fun v => ?_
  · exact (hm (l v)).trans (congrArg (P (e (l v)).2).mark (he (l v)).symm)
  · exact (hp (l v)).trans (congrArg (P (e (l v)).2).path (he (l v)).symm)

/-- An edge between two indices at one vertex is the edge between the two pins. -/
theorem edge_pinsFamily_pair (v : Fin (n + 1)) {j k : ι} (hjk : (v, j) ≤ (v, k)) :
    (pinsFamily P).edge hjk =
      HigherCat.Bridge.pinPoint (N := op ⦋1⦌) (a := op ⦋0⦌)
        (((P j).vertex v).pair ((P k).vertex v)) := by
  refine pinPoint_congr ?_ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  exact (congrArg (fun θ : ⦋1⦌ ⟶ ⦋n⦌ => levelMap θ y)
    (show SimplexCategory.mkHom (OrderHom.fst.comp (twoChain hjk)) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ v from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))))).trans
      (IsPinned.levelMap_levelMap (φ := SimplexCategory.σ (0 : Fin 1))
        (θ := SimplexCategory.const ⦋0⦌ ⦋n⦌ v) rfl y).symm

omit ι in
/-- Two sets of pins with the same pins at two vertices have one edge there. -/
theorem edge_ofPoint_pinPoint_congr (Q Q' : VertexPaths (N := op ⦋n⦌) (a := op ⦋0⦌) y)
    {i j : Fin (n + 1)} (hij : i ≤ j) (hm : Q.mark i = Q'.mark i ∧ Q.mark j = Q'.mark j)
    (hp : Q.path i = Q'.path i ∧ Q.path j = Q'.path j) :
    (ofPoint (HigherCat.Bridge.pinPoint Q)).edge hij =
      (ofPoint (HigherCat.Bridge.pinPoint Q')).edge hij := by
  let q := fun R : VertexPaths (N := op ⦋n⦌) (a := op ⦋0⦌) y =>
    chainPins (ι := Fin 1) (fun _ => R)
      ((OrderHom.id.prod (OrderHom.const _ 0)).comp (twoChain hij))
  have e : ∀ R, (ofPoint (HigherCat.Bridge.pinPoint R)).edge hij =
      HigherCat.Bridge.pinPoint (q R) := fun R =>
    simplex_ofPoint_pinPoint (ι := Fin 1) (fun _ => R) R (OrderHom.id.prod (OrderHom.const _ 0))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 1 _
  exact (e Q).trans (Eq.trans (pinPoint_congr (P := q Q) (P' := q Q') rfl
    (funext (Fin.forall_fin_two.2 hm)) (funext (Fin.forall_fin_two.2 hp))) (e Q').symm)

section Reindex

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {P Q : Type} [Preorder P] [Preorder Q]
  (G : SimplexFamily W P) {G' : SimplexFamily W Q} {r : Q →o P}
  (hG : ∀ N (l : Fin (N + 1) →o Q), G'.simplex N l = G.simplex N (r.comp l))

/-- An identification of an edge of a subfamily as one of the edge of the family. -/
abbrev upIso {p q : Q} (hpq : p ≤ q) {x : HoPoint (h.isPinned.segal 1)}
    (φ : (⟨G'.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ x) :
    (⟨G.edge (r.monotone hpq)⟩ : HoPoint (h.isPinned.segal 1)) ≅ x :=
  eqToIso (congrArg HoPoint.mk (edge_reindex G hG hpq)).symm ≪≫ φ

/-- The composite of four elements of a subfamily and an edge after it, in the family. -/
theorem cutEndIso_reindex {a b c d o : MarkedBicat h} (c₃ : d ⟶ o) {p q u s : Q} {t : a ⟶ d}
    {f : a ⟶ b} {g : b ⟶ c} {k : c ⟶ d} (hpq : p ≤ q) (hqu : q ≤ u) (hus : u ≤ s)
    (θ : (⟨G'.edge (hpq.trans (hqu.trans hus))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α : (⟨G'.edge hpq⟩ : HoPoint _) ≅ f.point) (β : (⟨G'.edge hqu⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨G'.edge hus⟩ : HoPoint _) ≅ k.point) :
    (G'.cutEndIso c₃ hpq hqu hus θ α β γ).hom =
      (G.cutEndIso c₃ (r.monotone hpq) (r.monotone hqu) (r.monotone hus)
        (upIso (h := h) G hG (hpq.trans (hqu.trans hus)) θ) (upIso (h := h) G hG hpq α)
        (upIso (h := h) G hG hqu β)
        (upIso (h := h) G hG hus γ)).hom := by
  have pull : ∀ {i j : Q} (hij : i ≤ j) {x : HoPoint (h.isPinned.segal 1)}
      (φ : (⟨G'.edge hij⟩ : HoPoint (h.isPinned.segal 1)) ≅ x),
      reindexIso (h := h) G hG hij (upIso (h := h) G hG hij φ) = φ := by
    intros
    exact Iso.ext (by simp [reindexIso, upIso])
  conv_lhs => rw [← pull (hpq.trans (hqu.trans hus)) θ, ← pull hpq α, ← pull hqu β, ← pull hus γ]
  exact congrArg (fun T => T ▷ c₃ ≫ _ ≫ _) (cutIso_reindex (h := h) G hG hpq hqu hus _ _ _ _)

end Reindex

section Parts

variable {h : IsMarked (pinnedMark Y)} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ m, IsSegalSpace (Y ⋙ (evaluation _ _).obj m))

omit y P ι in
/-- **A pinned edge with another pin at its first vertex.** -/
theorem nonempty_pinArr_comp_iso {y : levelPoint Y 1}
    (P P' : VertexPaths (N := op ⦋1⦌) (a := op ⦋0⦌) y) {a a' o : MarkedBicat h}
    (hm : P.mark (1 : Fin 2) = P'.mark (1 : Fin 2)) (hp : P.path (1 : Fin 2) = P'.path (1 : Fin 2))
    (ha : P.mark (0 : Fin 2) = a.mark) (ha' : P'.mark (0 : Fin 2) = a'.mark)
    (ho : P.mark (1 : Fin 2) = o.mark) (ho' : P'.mark (1 : Fin 2) = o.mark) :
    Nonempty (pinArr P ha ho ≅
      pinArr ((P.vertex (0 : Fin 2)).pair (P'.vertex (0 : Fin 2))) ha ha' ≫ pinArr P' ha' ho') := by
  let G := pinsFamily (n := 1) ![P, P']
  have h₀₁ : ((0 : Fin 2), (0 : Fin 2)) ≤ (0, 1) := ⟨le_rfl, by decide⟩
  have h₁₂ : ((0 : Fin 2), (1 : Fin 2)) ≤ (1, 1) := ⟨by decide, le_rfl⟩
  have hy : ∀ {c : Fin 2 →o Fin 2 × Fin 2}, (∀ v, (c v).1 = v) →
      levelMap (SimplexCategory.mkHom (OrderHom.fst.comp c)) y = y := fun {c} hc => by
    have e : SimplexCategory.mkHom (OrderHom.fst.comp c) = 𝟙 ⦋1⦌ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hc))
    rw [e]
    change ((Y.map (𝟙 (⦋1⦌ : SimplexCategory)).op).app _).app _ y = y
    rw [op_id, Y.map_id]
    rfl
  have e₀₁ : G.edge h₀₁ = (pinArr ((P.vertex (0 : Fin 2)).pair (P'.vertex (0 : Fin 2))) ha
      ha').edge := edge_pinsFamily_pair _ _ h₀₁
  have e₁₂ : G.edge h₁₂ = (pinArr P' ha' ho').edge :=
    pinPoint_congr (hy (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have e₀₂ : G.edge (h₀₁.trans h₁₂) = (pinArr P ha ho).edge :=
    pinPoint_congr (hy (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (funext (Fin.forall_fin_two.2 ⟨rfl, hm.symm⟩)) (funext (Fin.forall_fin_two.2 ⟨rfl, hp.symm⟩))
  exact ⟨isoOfCell (g := compArr _ _) ((eqToIso (congrArg HoPoint.mk e₀₂)).symm ≪≫
    G.chainIso h₀₁ h₁₂ (eqToIso (congrArg HoPoint.mk e₀₁)) (eqToIso (congrArg HoPoint.mk e₁₂)))⟩

variable {y : levelPoint Y 3} (P : Fin 2 → VertexPaths (N := op ⦋3⦌) (a := op ⦋0⦌) y)

include hrows hcols in
/-- **A cut surface at other pins of the middle vertices.** -/
theorem exists_parts_of_pins
    (hm : (P 0).mark (0 : Fin 4) = (P 1).mark (0 : Fin 4) ∧
      (P 0).mark (3 : Fin 4) = (P 1).mark (3 : Fin 4))
    (hp : (P 0).path (0 : Fin 4) = (P 1).path (0 : Fin 4) ∧
      (P 0).path (3 : Fin 4) = (P 1).path (3 : Fin 4))
    {a b b' c c' d o : MarkedBicat h} {t : a ⟶ d} {f : a ⟶ b} {g : b ⟶ c} {k : c ⟶ d}
    {f' : a ⟶ b'} {g' : b' ⟶ c'} {k' : c' ⟶ d} (h₀₁ : (0 : Fin 4) ≤ 1) (h₁₂ : (1 : Fin 4) ≤ 2)
    (h₂₃ : (2 : Fin 4) ≤ 3)
    (θ : (⟨(ofPoint (N := 3) (HigherCat.Bridge.pinPoint (P 0))).edge (h₀₁.trans (h₁₂.trans h₂₃))⟩ :
      HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α : (⟨(ofPoint (N := 3) (HigherCat.Bridge.pinPoint (P 0))).edge h₀₁⟩ : HoPoint _) ≅ f.point)
    (β : (⟨(ofPoint (N := 3) (HigherCat.Bridge.pinPoint (P 0))).edge h₁₂⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨(ofPoint (N := 3) (HigherCat.Bridge.pinPoint (P 0))).edge h₂₃⟩ : HoPoint _) ≅ k.point)
    (α' : (⟨(ofPoint (N := 3) (HigherCat.Bridge.pinPoint (P 1))).edge h₀₁⟩ : HoPoint _) ≅ f'.point)
    (β' : (⟨(ofPoint (N := 3) (HigherCat.Bridge.pinPoint (P 1))).edge h₁₂⟩ : HoPoint _) ≅ g'.point)
    (γ' : (⟨(ofPoint (N := 3) (HigherCat.Bridge.pinPoint (P 1))).edge h₂₃⟩ : HoPoint _) ≅ k'.point)
    (hb : (P 0).mark (1 : Fin 4) = b.mark) (hb' : (P 1).mark (1 : Fin 4) = b'.mark)
    (hc : (P 0).mark (2 : Fin 4) = c.mark) (hc' : (P 1).mark (2 : Fin 4) = c'.mark)
    (c₃ : d ⟶ o) {x : a ⟶ o} {y₁ : b ⟶ o} {y₂ : c ⟶ o} {y₁' : b' ⟶ o} {y₂' : c' ⟶ o}
    (e₁ : y₁ ≅ pinArr (((P 0).vertex (1 : Fin 4)).pair ((P 1).vertex (1 : Fin 4))) hb hb' ≫ y₁')
    (e₂ : y₂ ≅ pinArr (((P 0).vertex (2 : Fin 4)).pair ((P 1).vertex (2 : Fin 4))) hc hc' ≫ y₂')
    (v : x ⟶ t ≫ c₃) (gp : x ⟶ f ≫ y₁) (γc : y₁ ⟶ g ≫ y₂) (g₃ : y₂ ⟶ k ≫ c₃)
    (hv : v ≫ (SimplexFamily.cutEndIso (h := h) (t := t) (f := f) (g := g) (k := k)
        (ofPoint (N := 3) (HigherCat.Bridge.pinPoint (P 0))) c₃ h₀₁ h₁₂ h₂₃ θ α β γ).hom =
      gp ≫ f ◁ (γc ≫ g ◁ g₃)) :
    ∃ (gp' : x ⟶ f' ≫ y₁') (γc' : y₁' ⟶ g' ≫ y₂') (g₃' : y₂' ⟶ k' ≫ c₃),
      v ≫ ((ofPoint (N := 3) (HigherCat.Bridge.pinPoint (P 1))).cutEndIso c₃ h₀₁ h₁₂ h₂₃
        (eqToIso (congrArg HoPoint.mk (edge_ofPoint_pinPoint_congr (P 1) (P 0)
          (h₀₁.trans (h₁₂.trans h₂₃)) ⟨hm.1.symm, hm.2.symm⟩ ⟨hp.1.symm, hp.2.symm⟩)) ≪≫ θ)
        α' β' γ').hom = gp' ≫ f' ◁ (γc' ≫ g' ◁ g₃') := by
  let e : Fin 4 →o Fin 4 × Fin 2 := ⟨fun i => (i, if i = 3 then 1 else 0), by decide⟩
  let e' : Fin 4 →o Fin 4 × Fin 2 := ⟨fun i => (i, if i = 0 then 0 else 1), by decide⟩
  have hG : ∀ M l, (ofPoint (N := 3) (HigherCat.Bridge.pinPoint (P 0))).simplex M l =
      (pinsFamily P).simplex M (e.comp l) :=
    simplex_ofPoint_pinPoint P _ e (fun _ => rfl)
      (fun i => by fin_cases i <;> first | rfl | exact hm.2)
      (fun i => by fin_cases i <;> first | rfl | exact hp.2)
  have hG' : ∀ M l,
      (ofPoint (N := 3) (HigherCat.Bridge.pinPoint (P 1))).simplex M l =
        (pinsFamily P).simplex M (e'.comp l) :=
    simplex_ofPoint_pinPoint P _ e' (fun _ => rfl)
      (fun i => by fin_cases i <;> first | rfl | exact hm.1.symm)
      (fun i => by fin_cases i <;> first | rfl | exact hp.1.symm)
  have hq : ∀ v : Fin 4, (v, (0 : Fin 2)) ≤ (v, 1) := fun v => ⟨le_rfl, Fin.zero_le _⟩
  let εp : ∀ v : Fin 4, ∀ {b b' : MarkedBicat h} (hb : (P 0).mark v = b.mark)
      (hb' : (P 1).mark v = b'.mark),
      (⟨(pinsFamily P).edge (hq v)⟩ : HoPoint (h.isPinned.segal 1)) ≅
        (pinArr (((P 0).vertex v).pair ((P 1).vertex v)) hb hb').point :=
    fun v _ _ _ _ => eqToIso (congrArg HoPoint.mk (edge_pinsFamily_pair P v (hq v)))
  rw [cutEndIso_reindex (h := h) _ hG] at hv
  obtain ⟨gp', γc', g₃', hv'⟩ := (pinsFamily P).exists_repinnedParts
    (p := ((0 : Fin 4), (0 : Fin 2))) (q := (1, 0)) (q' := (1, 1)) (r := (2, 0)) (r' := (2, 1))
    (s := (3, 1)) (e.monotone h₀₁) (hq 1) (e.monotone h₁₂) (e'.monotone h₁₂) (hq 2)
    (e'.monotone h₂₃) (upIso (h := h) _ hG (h₀₁.trans (h₁₂.trans h₂₃)) θ) (upIso (h := h) _ hG h₀₁ α)
    (upIso (h := h) _ hG h₁₂ β)
    (upIso (h := h) _ hG h₂₃ γ) (upIso (h := h) _ hG' h₀₁ α') (upIso (h := h) _ hG' h₁₂ β')
    (upIso (h := h) _ hG' h₂₃ γ') (εp 1 hb hb') (εp 2 hc hc')
    (isInvertible_pinArr_pair hrows hcols _ _ _ _) (isInvertible_pinArr_pair hrows hcols _ _ _ _)
    c₃ e₁ e₂ v gp γc g₃ hv
  refine ⟨gp', γc', g₃', Eq.trans ?_ hv'⟩
  rw [cutEndIso_reindex (h := h) _ hG']
  refine congrArg (fun i => v ≫
    ((pinsFamily P).cutEndIso c₃ _ _ _ i (upIso (h := h) _ hG' h₀₁ α') (upIso (h := h) _ hG' h₁₂ β')
      (upIso (h := h) _ hG' h₂₃ γ')).hom)
    (Iso.ext ?_)
  simp [upIso]

end Parts

end FusionFieldTheory.CosliceTwo.SimplexFamily
