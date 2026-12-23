import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Pinned
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cover

/-!
# Bisimplicial spaces with marked objects

A bisimplicial space is marked when both directions satisfy the Segal condition and its row of
objects is levelwise equivalent to a constant discrete space, the space of marks.  It is then
pinned; two points of level `(0, 0)` are joined by a cell exactly when their marks agree, strings
of edges with agreeing marks are spines of simplices up to paths, and cells between 4-simplices
correspond to the pairs of cells between their two halves.

## Main definitions and results

* `HigherCat.Bridge.IsMarked`, `HigherCat.Bridge.isMarked_pinned`
* `HigherCat.Bridge.IsMarked.isPinned`
* `HigherCat.Bridge.IsMarked.exists_two`, `exists_four`, `exists_cell_four`, `π₀_eq_two`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}

/-- A bisimplicial Segal space with a levelwise equivalence from its row of objects to a
constant discrete space. -/
structure IsMarked (σ : W _⦋0⦌ ⟶ discreteSpace S) : Prop where
  row : ∀ a, IsSegalSpace (W.obj a)
  column : ∀ b, IsSegalSpace (W ⋙ (evaluation _ _).obj b)
  mark : ∀ b, IsWeakEquivalence (σ.app b)

/-- The pinned space of a Segal space in both directions is marked. -/
theorem isMarked_pinned {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) : IsMarked (pinnedMark Y) :=
  ⟨isSegalSpace_pinned_row hrows, isSegalSpace_pinned_column hrows hcols,
    isWeakEquivalence_pinnedMark hrows⟩

/-- The mark of a point of level `(0, 0)`. -/
abbrev markOf (σ : W _⦋0⦌ ⟶ discreteSpace S) (x : levelPoint W 0) : S :=
  (σ.app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- The first end of an edge. -/
abbrev startOf (f : levelPoint W 1) : levelPoint W 0 :=
  levelMap (SimplexCategory.δ (1 : Fin 2)) f

/-- The second end of an edge. -/
abbrev endOf (f : levelPoint W 1) : levelPoint W 0 :=
  levelMap (SimplexCategory.δ (0 : Fin 2)) f

namespace IsMarked

variable {σ : W _⦋0⦌ ⟶ discreteSpace S} (h : IsMarked σ)

include h in
/-- A marked space is pinned. -/
theorem isPinned : IsPinned W where
  segal a := h.row _
  thin x y := ⟨fun c c' => by
    have e : (⟨x, y, c⟩ : HoArrow (W _⦋0⦌)) = ⟨x, y, c'⟩ :=
      arrow_ext_of_discrete σ (h.row _) h.mark rfl rfl
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2⟩
  bijective_two s t := by
    have hb := bijective_mapπ₀_of_discrete σ h.mark h.row h.column 1 1 s t
    rwa [show SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 by
        decide,
      show SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 by
        decide] at hb
  bijective_three s t := by
    have hb := bijective_mapπ₀_of_discrete σ h.mark h.row h.column 1 2 s t
    rwa [show SimplexCategory.subinterval (n := 1 + 2) 0 1 (by omega) =
        SimplexCategory.mkOfLe (n := 3) 0 1 (by decide) by decide,
      show SimplexCategory.subinterval (n := 1 + 2) 1 2 le_rfl = SimplexCategory.δ 0 by
        decide] at hb

include h in
/-- Points with the same mark are in one path component. -/
theorem π₀_eq_of_mark_eq {x y : levelPoint W 0} (e : markOf σ x = markOf σ y) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  refine (h.mark (op ⦋0⦌)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk e

include h in
/-- Points with the same mark are joined by an invertible cell. -/
theorem nonempty_iso_of_mark_eq {x y : levelPoint W 0} (e : markOf σ x = markOf σ y) :
    Nonempty ((⟨x⟩ : HoPoint (h.isPinned.segal 0)) ≅ ⟨y⟩) :=
  HoPoint.nonempty_iso_of_π₀_eq (p := ⟨x⟩) (q := ⟨y⟩) (h.π₀_eq_of_mark_eq e)

/-- Images of points in one path component are in one path component. -/
theorem π₀_levelMap_eq {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a}
    (e : SSet.π₀.mk x = SSet.π₀.mk y) :
    SSet.π₀.mk (levelMap θ x) = SSet.π₀.mk (levelMap θ y) :=
  π₀_mk_app_eq ((W.map θ.op).app (op ⦋0⦌)) e

/-- Points in one path component have the same mark. -/
theorem mark_eq_of_π₀_eq (σ : W _⦋0⦌ ⟶ discreteSpace S) {x y : levelPoint W 0}
    (e : SSet.π₀.mk x = SSet.π₀.mk y) : markOf σ x = markOf σ y := by
  obtain ⟨f⟩ : Nonempty (SSet.Edge (X := (discreteSpace S).obj (op ⦋0⦌)) (markOf σ x)
      (markOf σ y)) :=
    have : SSet.KanComplex ((discreteSpace S).obj (op ⦋0⦌)) := discrete_kanComplex S
    nonempty_edge_of_π₀_mk_eq _ (π₀_mk_app_eq (σ.app (op ⦋0⦌)) e)
  exact f.src_eq.symm.trans f.tgt_eq

include h in
/-- Two edges with agreeing middle marks are, up to paths, the short sides of a triangle. -/
theorem exists_two (f g : levelPoint W 1) (e : markOf σ (endOf f) = markOf σ (startOf g)) :
    ∃ s : levelPoint W 2, SSet.π₀.mk (edgeOf W s 0 1) = SSet.π₀.mk f ∧
      SSet.π₀.mk (edgeOf W s 1 2) = SSet.π₀.mk g := by
  have e' : SSet.π₀.mk
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)) f) =
      SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) g) := by
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ (0 : Fin 2) by decide,
      show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) by decide]
    exact h.π₀_eq_of_mark_eq e
  obtain ⟨s, hs₁, hs₂⟩ := exists_point_of_cover (fun b => (h.row _).kanComplex_obj b)
    (fun b => (h.row _).kanComplex_obj b) (fun b => (h.row _).kanComplex_obj b)
    (fun b => (h.column b).2 1 1) f g e'
  refine ⟨s, Eq.trans ?_ hs₁, Eq.trans ?_ hs₂⟩ <;>
  · refine congrArg SSet.π₀.mk (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ s) ?_)
    decide

include h in
/-- Four edges with agreeing marks are, up to paths, the spine of a 4-simplex. -/
theorem exists_four (e₀ e₁ e₂ e₃ : levelPoint W 1)
    (m₁ : markOf σ (endOf e₀) = markOf σ (startOf e₁))
    (m₂ : markOf σ (endOf e₁) = markOf σ (startOf e₂))
    (m₃ : markOf σ (endOf e₂) = markOf σ (startOf e₃)) :
    ∃ ω : levelPoint W 4, SSet.π₀.mk (edgeOf W ω 0 1) = SSet.π₀.mk e₀ ∧
      SSet.π₀.mk (edgeOf W ω 1 2) = SSet.π₀.mk e₁ ∧
      SSet.π₀.mk (edgeOf W ω 2 3) = SSet.π₀.mk e₂ ∧
      SSet.π₀.mk (edgeOf W ω 3 4) = SSet.π₀.mk e₃ := by
  obtain ⟨s, hs₀, hs₁⟩ := h.exists_two e₀ e₁ m₁
  obtain ⟨t, ht₂, ht₃⟩ := h.exists_two e₂ e₃ m₃
  have e : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2)) s) =
      SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)) t) := by
    rw [show SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.mkOfLe (n := 2) 1 (1 ⊔ 2) le_sup_left by
          decide,
      show SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 1) le_sup_left by
          decide,
      ← IsPinned.levelMap_levelMap rfl s, ← IsPinned.levelMap_levelMap rfl t]
    exact (π₀_levelMap_eq _ hs₁).trans
      ((h.π₀_eq_of_mark_eq m₂).trans (π₀_levelMap_eq _ ht₂).symm)
  obtain ⟨ω, hω₁, hω₂⟩ := exists_point_of_cover (fun b => (h.row _).kanComplex_obj b)
    (fun b => (h.row _).kanComplex_obj b) (fun b => (h.row _).kanComplex_obj b)
    (fun b => (h.column b).2 2 2) s t e
  have key : ∀ (i j : Fin 3) (i' j' : Fin 5) (θ : ⦋2⦌ ⟶ ⦋4⦌) {z : levelPoint W 2}
      {f : levelPoint W 1}, SSet.π₀.mk (levelMap θ ω) = SSet.π₀.mk z →
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left ≫ θ =
        SimplexCategory.mkOfLe i' (i' ⊔ j') le_sup_left →
      SSet.π₀.mk (edgeOf W z i j) = SSet.π₀.mk f →
      SSet.π₀.mk (edgeOf W ω i' j') = SSet.π₀.mk f := by
    intro i j i' j' θ z f hz hθ hf
    refine Eq.trans ?_ ((π₀_levelMap_eq _ hz).trans hf)
    exact congrArg SSet.π₀.mk (IsPinned.levelMap_levelMap hθ ω).symm
  exact ⟨ω, key 0 1 0 1 _ hω₁ (by decide) hs₀, key 1 2 1 2 _ hω₁ (by decide) hs₁,
    key 0 1 2 3 _ hω₂ (by decide) ht₂, key 1 2 3 4 _ hω₂ (by decide) ht₃⟩

include h in
/-- Points joined by a cell are in one path component. -/
theorem π₀_eq_of_cell {x y : levelPoint W 0} (c : h.isPinned.Cell x y) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  refine h.π₀_eq_of_mark_eq ?_
  obtain ⟨e, he⟩ := HoArrow.exists_eq_ofEdge (X := discreteSpace S) (hasConstantPaths_discrete S)
    ((HoPoint.arrow c).map σ)
  exact (congrArg HoArrow.src he).trans (congrArg HoArrow.tgt he).symm

include h in
/-- A triangle is determined up to paths by its short sides up to paths. -/
theorem π₀_eq_two {s t : levelPoint W 2}
    (e₂ : SSet.π₀.mk (edgeOf W s 0 1) = SSet.π₀.mk (edgeOf W t 0 1))
    (e₀ : SSet.π₀.mk (edgeOf W s 1 2) = SSet.π₀.mk (edgeOf W t 1 2)) :
    SSet.π₀.mk s = SSet.π₀.mk t := by
  have := (h.column (op ⦋0⦌)).1 1
  have := (h.column (op ⦋0⦌)).1 0
  have : SSet.KanComplex ((W _⦋0⦌).obj (op ⦋0⦌)) := (h.row _).1 0
  refine π₀_eq_of_discrete (σ.app (op ⦋0⦌)) (h.mark _) ((h.column (op ⦋0⦌)).2 1 1) ?_ ?_
  · refine Eq.trans ?_ (e₂.trans ?_) <;>
    · refine congrArg SSet.π₀.mk (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ _) ?_)
      decide
  · refine Eq.trans ?_ (e₀.trans ?_) <;>
    · refine congrArg SSet.π₀.mk (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ _) ?_)
      decide

/-- The operators of the halves of a 4-simplex. -/
theorem triangleOf_four (ω : levelPoint W 4) :
    levelMap (SimplexCategory.subinterval (n := 4) 0 2 (by omega)) ω = triangleOf W ω 0 1 2 ∧
      levelMap (SimplexCategory.subinterval (n := 4) 2 2 le_rfl) ω = triangleOf W ω 2 3 4 :=
  ⟨congrArg (fun θ : ⦋2⦌ ⟶ ⦋4⦌ => levelMap θ ω) (by decide),
    congrArg (fun θ : ⦋2⦌ ⟶ ⦋4⦌ => levelMap θ ω) (by decide)⟩

include h in
/-- Invertible cells between the halves of two 4-simplices come from one invertible cell. -/
theorem exists_cell_four {ω ω' : levelPoint W 4}
    (α : h.isPinned.Cell (triangleOf W ω 0 1 2) (triangleOf W ω' 0 1 2))
    (β : h.isPinned.Cell (triangleOf W ω 2 3 4) (triangleOf W ω' 2 3 4)) [IsIso α] [IsIso β] :
    ∃ Θ : h.isPinned.Cell ω ω', IsIso Θ ∧
      h.isPinned.face _ (triangleOf_four ω).1 (triangleOf_four ω').1 Θ = α ∧
      h.isPinned.face _ (triangleOf_four ω).2 (triangleOf_four ω').2 Θ = β := by
  have hW := h.isPinned
  have key : ∀ (x y : levelPoint W 4)
      (f : hW.Cell (triangleOf W x 0 1 2) (triangleOf W y 0 1 2))
      (g : hW.Cell (triangleOf W x 2 3 4) (triangleOf W y 2 3 4)),
      ∃! w : hW.Cell x y, hW.face _ (triangleOf_four x).1 (triangleOf_four y).1 w = f ∧
        hW.face _ (triangleOf_four x).2 (triangleOf_four y).2 w = g := by
    intro x y f g
    obtain ⟨x₁, x₂⟩ := triangleOf_four (W := W) x
    obtain ⟨y₁, y₂⟩ := triangleOf_four (W := W) y
    revert f g
    generalize triangleOf W x 0 1 2 = p₁, triangleOf W x 2 3 4 = p₂,
      triangleOf W y 0 1 2 = q₁, triangleOf W y 2 3 4 = q₂ at x₁ x₂ y₁ y₂ ⊢
    subst x₁ x₂ y₁ y₂
    intro f g
    obtain ⟨w, hw, huniq⟩ :=
      (bijective_mapπ₀_of_discrete σ h.mark h.row h.column 2 2 x y).existsUnique (f, g)
    exact ⟨w, ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩,
      fun w' hw' => huniq w' (Prod.ext hw'.1 hw'.2)⟩
  obtain ⟨Θ, hΘ, -⟩ := key ω ω' α β
  obtain ⟨Θ', hΘ', -⟩ := key ω' ω (inv α) (inv β)
  have e₁ : Θ ≫ Θ' = 𝟙 _ := (key ω ω (𝟙 _) (𝟙 _)).unique
    ⟨by rw [hW.face_comp _ _ (triangleOf_four ω').1, hΘ.1, hΘ'.1, IsIso.hom_inv_id],
      by rw [hW.face_comp _ _ (triangleOf_four ω').2, hΘ.2, hΘ'.2, IsIso.hom_inv_id]⟩
    ⟨hW.face_id _ _, hW.face_id _ _⟩
  have e₂ : Θ' ≫ Θ = 𝟙 _ := (key ω' ω' (𝟙 _) (𝟙 _)).unique
    ⟨by rw [hW.face_comp _ _ (triangleOf_four ω).1, hΘ.1, hΘ'.1, IsIso.inv_hom_id],
      by rw [hW.face_comp _ _ (triangleOf_four ω).2, hΘ.2, hΘ'.2, IsIso.inv_hom_id]⟩
    ⟨hW.face_id _ _, hW.face_id _ _⟩
  exact ⟨Θ, ⟨Θ', e₁, e₂⟩, hΘ⟩

end IsMarked

/-- The pinned space of a Segal space in both directions is pinned. -/
theorem isPinned_pinned {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) : IsPinned (pinned Y) :=
  (isMarked_pinned hrows hcols).isPinned

end HigherCat.Bridge
