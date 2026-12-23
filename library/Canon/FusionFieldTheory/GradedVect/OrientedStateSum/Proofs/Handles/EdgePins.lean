/-
Pins of edges over a vertex from pins of their ends.
-/
import Canon.CobordismLurie.HomotopyBicategory.Proofs.CellsHypotheses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinnedMoves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowPins
import Canon.FusionFieldTheory.Proofs.Boundary.EdgeLoops
import Canon.FusionFieldTheory.Proofs.Boundary.LiftLoops
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting

/-!
# Pins of edges

In a Segal space whose edges are degenerate up to homotopy, a homotopy from the target of an edge
to its source which stands still on degenerate edges gives at every edge a path inverse to it.
When the space is complete, pins of the two ends of an edge which differ by the edge are, up to
homotopy, the ends of one pin of the edge.

## Main results

* `HigherCat.HoPoint.edgeHom_comp_pathCell_head`: **heads invert edges.**
* `HigherCat.exists_edgePin`: **pins of an edge.**
* `HigherCat.Bridge.exists_cellPin`: pins of an edge over a vertex in the cells of a complete
  space.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst)
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace HigherCat

variable {Z : SimplicialObject SSet.{0}}

/-- A point of a space moved along a path and through a homotopy. -/
theorem lift_comp_whiskerRight {A B : SSet.{0}} (P : Δ[1] ⟶ A) (H : A ⊗ Δ[1] ⟶ B)
    (t : Δ[1] ⟶ (Δ[1] : SSet.{0})) (s : Δ[1] ⟶ (Δ[1] : SSet.{0})) :
    lift t s ≫ P ▷ Δ[1] ≫ H = lift (t ≫ P) s ≫ H := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ H) ?_)
  exact CartesianMonoidalCategory.lift_whiskerRight _ _ _

/-- The ends of a degenerate edge. -/
theorem vertex_comp_degenerate (i : Fin 2) :
    Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫
      Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op = 𝟙 _ := by
  rw [← Z.map_comp, ← op_comp,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from
      SimplexCategory.isTerminalZero.hom_ext _ _]
  exact Z.map_id _

/-- A degenerate edge is the identity of its vertex. -/
theorem HoPoint.edgeHom_degenerate {hZ : IsSegalSpace Z} {x : (Z _⦋0⦌) _⦋0⦌} {p q : HoPoint hZ}
    (hp : edgeSource Z ((Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) x) = p.point)
    (hq : edgeTarget Z ((Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) x) = q.point) :
    ∃ e : p = q,
      HoPoint.edgeHom ((Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) x) hp hq =
        eqToHom e :=
  FusionFieldTheory.Extension.edgeHom_idle (x := x)
    (congrArg (fun t : ⦋1⦌ ⟶ ⦋0⦌ => (Z.map t.op).app (op ⦋0⦌) x) (Subsingleton.elim _ _)) hp hq

/-- **Heads invert edges.** A homotopy from the target of an edge to its source which stands
still on degenerate edges gives, at an edge joined to a degenerate one, a path inverse to it. -/
theorem HoPoint.edgeHom_comp_pathCell_head {hZ : IsSegalSpace Z} (H : Z _⦋1⦌ ⊗ Δ[1] ⟶ Z _⦋0⦌)
    (h₀ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H =
      Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (h₁ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H =
      Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (hdeg : Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ▷ Δ[1] ≫ H = fst _ _)
    {e : (Z _⦋1⦌) _⦋0⦌} {x : (Z _⦋0⦌) _⦋0⦌} (P : Δ[1] ⟶ Z _⦋1⦌)
    (P₀ : intervalVertex 0 ≫ P = SSet.const e)
    (P₁ : intervalVertex 1 ≫ P =
      SSet.const ((Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) x))
    {p q : HoPoint hZ} (hp : edgeSource Z e = p.point) (hq : edgeTarget Z e = q.point)
    (l₀ : pathEnd (lift (SSet.const e) (𝟙 Δ[1]) ≫ H) 0 = q.point)
    (l₁ : pathEnd (lift (SSet.const e) (𝟙 Δ[1]) ≫ H) 1 = p.point) :
    HoPoint.edgeHom e hp hq ≫ HoPoint.pathCell (lift (SSet.const e) (𝟙 Δ[1]) ≫ H) l₀ l₁ =
      𝟙 p := by
  let d : Fin 2 → (Z _⦋1⦌ ⟶ Z _⦋0⦌) := fun i => Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
  let k := (Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) x
  have hk : ∀ i, (d i).app (op ⦋0⦌) k = x := fun i =>
    congrArg (fun t => t.app (op ⦋0⦌) x) (vertex_comp_degenerate (Z := Z) i)
  have he : ∀ (i j : Fin 2) {w : (Z _⦋1⦌) _⦋0⦌}, intervalVertex j ≫ P = SSet.const w →
      pathEnd (P ≫ d i) j = (d i).app (op ⦋0⦌) w := fun i j w h =>
    pathEnd_eq_of_comp_eq ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ d i) h).trans (SSet.const_comp _ _)))
  let r : HoPoint hZ := ⟨x⟩
  have a₀ : pathEnd (P ≫ d 0) 0 = p.point := (he 0 0 P₀).trans hp
  have a₁ : pathEnd (P ≫ d 0) 1 = r.point := (he 0 1 P₁).trans (hk 0)
  have b₀ : pathEnd (P ≫ d 1) 0 = q.point := (he 1 0 P₀).trans hq
  have b₁ : pathEnd (P ≫ d 1) 1 = r.point := (he 1 1 P₁).trans (hk 1)
  -- the edge slides along the path to a degenerate one
  have hE : HoPoint.edgeHom e hp hq ≫ HoPoint.pathCell (P ≫ d 1) b₀ b₁ =
      HoPoint.pathCell (P ≫ d 0) a₀ a₁ := by
    obtain ⟨_, hid⟩ := HoPoint.edgeHom_degenerate (hZ := hZ) (x := x) (p := r) (q := r)
      (hk 0) (hk 1)
    rw [HoPoint.edgeHom_comp_pathCell P P₀ P₁ rfl rfl hp hq (hk 0) (hk 1) a₀ a₁ b₀ b₁, hid]
    exact Category.comp_id _
  -- so does the path of the homotopy
  have hr : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ P ▷ Δ[1] ≫ H =
      SSet.const x := by
    rw [lift_comp_whiskerRight]
    have hP : SSet.const (X := Δ[1]) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ P =
        SSet.const x ≫ Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op := by
      rw [SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const (eq_of_const_eq (Eq.trans ?_ P₁))
      exact (SSet.const_comp _ _).symm
    rw [hP, ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc, hdeg]
    exact CartesianMonoidalCategory.lift_fst _ _
  have hsq := HoPoint.pathCell_comp_pathCell_of_square (hZ := hZ) (P ▷ Δ[1] ≫ H)
    (b := P ≫ d 1) (r := SSet.const x) (l := lift (SSet.const e) (𝟙 Δ[1]) ≫ H) (t := P ≫ d 0)
    ?_ hr ?_ ?_ (p := q) (q := r) (p' := p) (q' := r) b₀ b₁
    (pathEnd_eq_of_comp_eq (SSet.comp_const _ _)) (pathEnd_eq_of_comp_eq (SSet.comp_const _ _))
    l₀ l₁ a₀ a₁
  · rw [HoPoint.pathCell_eq_eqToHom rfl rfl, eqToHom_refl, Category.comp_id] at hsq
    rw [hsq] at hE
    have : IsIso (HoPoint.pathCell (P ≫ d 0) a₀ a₁) := (HoPoint.isPath_pathCell _ _ _).isIso
    rw [← cancel_mono (HoPoint.pathCell (P ≫ d 0) a₀ a₁), Category.assoc, hE, Category.id_comp]
  · rw [lift_comp_whiskerRight, Category.id_comp]
    refine Eq.trans ?_ (congrArg (P ≫ ·) h₀)
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
  · rw [lift_comp_whiskerRight]
    refine congrArg (fun t => lift t (𝟙 Δ[1]) ≫ H) ?_
    refine (SSet.const_comp _ _).trans (congrArg SSet.const (eq_of_const_eq (Eq.trans ?_ P₀)))
    exact (SSet.const_comp _ _).symm
  · rw [lift_comp_whiskerRight, Category.id_comp]
    refine Eq.trans ?_ (congrArg (P ≫ ·) h₁)
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]

/-- **Pins of an edge.** Pins of the ends of an edge which differ by it are the ends of a pin of
the edge, up to homotopy. -/
theorem exists_edgePin (hZ : IsCompleteSegalSpace Z)
    (hs : IsWeakEquivalence (Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op))
    {e : (Z _⦋1⦌) _⦋0⦌} {y : (Z _⦋0⦌) _⦋0⦌} (π : Fin 2 → (Δ[1] ⟶ Z _⦋0⦌))
    (π₀ : ∀ i, intervalVertex 0 ≫ π i =
      SSet.const ((Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) e))
    (π₁ : ∀ i, intervalVertex 1 ≫ π i = SSet.const y)
    {p q r : HoPoint hZ.1} (hp : edgeSource Z e = p.point) (hq : edgeTarget Z e = q.point)
    (a₀ : pathEnd (π 0) 0 = p.point) (a₁ : pathEnd (π 0) 1 = r.point)
    (b₀ : pathEnd (π 1) 0 = q.point) (b₁ : pathEnd (π 1) 1 = r.point)
    (h : HoPoint.edgeHom e hp hq ≫ HoPoint.pathCell (π 1) b₀ b₁ =
      HoPoint.pathCell (π 0) a₀ a₁) :
    ∃ Q : Δ[1] ⟶ Z _⦋1⦌, intervalVertex 0 ≫ Q = SSet.const e ∧
      intervalVertex 1 ≫ Q =
        SSet.const ((Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) y) ∧
      ∀ i : Fin 2, pathArrow (Q ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) =
        pathArrow (π i) := by
  have := hZ.1.1 0
  have := hZ.1.1 1
  let s := Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  let d : Fin 2 → (Z _⦋1⦌ ⟶ Z _⦋0⦌) := fun i => Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
  have hd : ∀ i, IsWeakEquivalence (d i) := fun i => hs.of_comp_left
    ((vertex_comp_degenerate i).symm ▸ isWeakEquivalence_id _)
  have hsy : ∀ i, (d i).app (op ⦋0⦌) (s.app (op ⦋0⦌) y) = y := fun i =>
    congrArg (fun t => t.app (op ⦋0⦌) y) (vertex_comp_degenerate i)
  obtain ⟨Q, Q₀, Q₁, hQ⟩ := FusionFieldTheory.exists_path_map_eq (i := 𝟙 (Z _⦋0⦌)) (hd 0)
    (IsComponentInclusion.of_isIso _) (x := e) (y := s.app (op ⦋0⦌) y) (π 0) (π₀ 0)
    ((π₁ 0).trans (congrArg SSet.const (hsy 0).symm))
  rw [Category.comp_id] at hQ
  have he : ∀ (i j : Fin 2) {w : (Z _⦋1⦌) _⦋0⦌}, intervalVertex j ≫ Q = SSet.const w →
      intervalVertex j ≫ Q ≫ d i = SSet.const ((d i).app (op ⦋0⦌) w) := fun i j w h =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d i) h).trans (SSet.const_comp _ _))
  refine ⟨Q, Q₀, Q₁, Fin.forall_fin_two.2 ⟨hQ, ?_⟩⟩
  have hr : y = r.point := (pathEnd_eq_of_comp_eq (π₁ 0)).symm.trans a₁
  have c₀ : pathEnd (Q ≫ d 0) 0 = p.point := (pathEnd_eq_of_comp_eq (he 0 0 Q₀)).trans hp
  have c₁ : pathEnd (Q ≫ d 0) 1 = r.point :=
    ((pathEnd_eq_of_comp_eq (he 0 1 Q₁)).trans (hsy 0)).trans hr
  have e₀ : pathEnd (Q ≫ d 1) 0 = q.point := (pathEnd_eq_of_comp_eq (he 1 0 Q₀)).trans hq
  have e₁ : pathEnd (Q ≫ d 1) 1 = r.point :=
    ((pathEnd_eq_of_comp_eq (he 1 1 Q₁)).trans (hsy 1)).trans hr
  obtain ⟨_, hid⟩ := HoPoint.edgeHom_degenerate (hZ := hZ.1) (x := y) (p := r) (q := r)
    ((hsy 0).trans hr) ((hsy 1).trans hr)
  have hE := HoPoint.edgeHom_comp_pathCell (hZ := hZ.1) Q Q₀ Q₁ rfl rfl hp hq
    ((hsy 0).trans hr) ((hsy 1).trans hr) c₀ c₁ e₀ e₁
  rw [hid, eqToHom_refl, Category.comp_id] at hE
  have h0 : HoPoint.pathCell (hZ := hZ.1) (Q ≫ d 0) c₀ c₁ = HoPoint.pathCell (π 0) a₀ a₁ :=
    HoPoint.arrow_injective (by rw [HoPoint.arrow_pathCell, HoPoint.arrow_pathCell, hQ])
  have : IsIso (HoPoint.pathCell (hZ := hZ.1) (π 0) a₀ a₁) :=
    (HoPoint.isPath_pathCell _ _ _).isIso
  have : IsIso (HoPoint.pathCell (hZ := hZ.1) (π 1) b₀ b₁) :=
    (HoPoint.isPath_pathCell _ _ _).isIso
  have : IsIso (HoPoint.edgeHom (hZ := hZ.1) e hp hq) :=
    IsIso.of_isIso_fac_right h
  rw [h0, ← h, cancel_epi] at hE
  refine pathArrow_eq_of_map_constMap hZ ((he 1 0 Q₀).trans (π₀ 1).symm)
    ((he 1 1 Q₁).trans ((congrArg SSet.const (hsy 1)).trans (π₁ 1).symm)) ?_
  rw [← HoPoint.arrow_pathCell (hZ := hZ.1) _ e₀ e₁, ← HoPoint.arrow_pathCell _ b₀ b₁, hE]

namespace Bridge

/-- **Pins of an edge over a vertex.** In the cells of a complete space pins of the ends of an
edge over a vertex which differ by the edge come from a pin of the edge. -/
theorem exists_cellPin {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {e : (((X.cells 1) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {y : levelPoint (X.cells 1) 0} (π : Fin 2 → (Δ[1] ⟶ ((X.cells 1) _⦋0⦌) _⦋0⦌))
    (π₀ : ∀ i, intervalVertex 0 ≫ π i = SSet.const
      ((((X.cells 1) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) e))
    (π₁ : ∀ i, intervalVertex 1 ≫ π i = SSet.const y)
    {p q r : HoPoint (CobordismLurie.HomotopyBicategory.isCompleteSegalSpace_cellsOne_row hX
      (op ⦋0⦌)).1}
    (hp : edgeSource ((X.cells 1) _⦋0⦌) e = p.point)
    (hq : edgeTarget ((X.cells 1) _⦋0⦌) e = q.point)
    (a₀ : pathEnd (π 0) 0 = p.point) (a₁ : pathEnd (π 0) 1 = r.point)
    (b₀ : pathEnd (π 1) 0 = q.point) (b₁ : pathEnd (π 1) 1 = r.point)
    (h : HoPoint.edgeHom e hp hq ≫ HoPoint.pathCell (π 1) b₀ b₁ =
      HoPoint.pathCell (π 0) a₀ a₁) :
    ∃ Q : Δ[1] ⟶ ((X.cells 1) _⦋0⦌) _⦋1⦌, intervalVertex 0 ≫ Q = SSet.const e ∧
      intervalVertex 1 ≫ Q = SSet.const (degeneratePoint (op ⦋1⦌) y) ∧
      ∀ i : Fin 2,
        pathArrow (Q ≫ ((X.cells 1) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) =
          pathArrow (π i) :=
  exists_edgePin (CobordismLurie.HomotopyBicategory.isCompleteSegalSpace_cellsOne_row hX
    (op ⦋0⦌)) (isWeakEquivalence_cells_vertex hX ⦋1⦌) π π₀ π₁ hp hq a₀ a₁ b₀ b₁ h

end Bridge

end HigherCat
