import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Forced
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PathPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RightAdjoints
import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarForcing
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Unit corners at any pins

A square over a triangle is a cap at given pins when composing with it gives each cell into a
composite with the first short edge exactly once.  Levelwise weak equivalences respect this, and
the pins of one square are joined through the space of paths, so it holds at all pins as soon as it
holds at one.  A corner with a universal cap thus carries a unit at every choice of pins and of
invertible cells to named edges.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.capMap`, `IsCap`
* `CobordismLow.DimensionTwo.DualPart.IsUnitSquare.exists_adjunction`,
  `IsUnitCorner.exists_adjunction`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

section Cap

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {L : levelPoint W 2} {P : levelPoint W 1}
  (w : h.isPinned.Cell (edgeOf W P 0 1) (edgeOf W L 0 2)) {f f' : MarkedArr h a b}

/-- Composing with a cell onto the long side of a triangle. -/
def capMap (α : h.isPinned.Cell (edgeOf W L 0 1) f.edge) (g : MarkedArr h b c)
    (β : h.isPinned.Cell (edgeOf W L 1 2) g.edge) :
    h.isPinned.Cell (edgeOf W P 0 1) (compArr f g).edge :=
  w ≫ bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) α β

/-- A cell onto the long side of a triangle is a cap when composing with it is bijective for all
second edges to a given mark. -/
def IsCap (α : h.isPinned.Cell (edgeOf W L 0 1) f.edge) (c : MarkedBicat h) : Prop :=
  ∀ g : MarkedArr h b c, Function.Bijective (capMap w α g)

variable {w}

/-- Horizontal composites of invertible cells are invertible. -/
theorem isIso_horCell {g g' : MarkedArr h b c} (φ : f.point ⟶ f'.point) (ψ : g.point ⟶ g'.point)
    [IsIso φ] [IsIso ψ] : IsIso (horCell φ ψ) :=
  ⟨horCell (inv φ) (inv ψ), by rw [horCell_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, horCell_id],
    by rw [horCell_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, horCell_id]⟩

/-- Composing with a cap after invertible cells. -/
theorem capMap_horCell (α : h.isPinned.Cell (edgeOf W L 0 1) f.edge) {g g' : MarkedArr h b c}
    (β : h.isPinned.Cell (edgeOf W L 1 2) g.edge) (φ : f.point ⟶ f'.point)
    (ψ : g.point ⟶ g'.point) :
    capMap w α g β ≫ horCell φ ψ = capMap w (α ≫ φ) g' (β ≫ ψ) := by
  rw [capMap, capMap, Category.assoc, bracket_horCell]

/-- Composing with a cap is bijective at isomorphic edges when it is at given ones. -/
theorem bijective_capMap_of_iso (α : h.isPinned.Cell (edgeOf W L 0 1) f.edge) [IsIso α]
    (α' : h.isPinned.Cell (edgeOf W L 0 1) f'.edge) [IsIso α'] {g g' : MarkedArr h b c}
    (e : g.point ≅ g'.point) (H : Function.Bijective (capMap w α g)) :
    Function.Bijective (capMap w α' g') := by
  have := isIso_horCell (inv α ≫ α' : f.point ⟶ f'.point) e.hom
  have key : capMap w α' g' = (fun x => x ≫ horCell (inv α ≫ α' : f.point ⟶ f'.point) e.hom) ∘
      capMap w α g ∘ (fun β => β ≫ e.inv) := by
    funext β
    simp only [Function.comp_apply, capMap_horCell, IsIso.hom_inv_id_assoc, Category.assoc,
      e.inv_hom_id, Category.comp_id]
  rw [key]
  exact (asIso (horCell (inv α ≫ α' : f.point ⟶ f'.point) e.hom)).homToEquiv.bijective.comp
    (H.comp e.symm.homToEquiv.bijective)

/-- Whether a cell is a cap does not depend on the first edge and its cell. -/
theorem IsCap.of_iso {α : h.isPinned.Cell (edgeOf W L 0 1) f.edge} (hα : IsIso α)
    (H : IsCap w α c) {α' : h.isPinned.Cell (edgeOf W L 0 1) f'.edge} (hα' : IsIso α') :
    IsCap w α' c :=
  fun g => bijective_capMap_of_iso α α' (Iso.refl _) (H g)

/-- A cell which is the unit of an adjunction, read on the two edges, is a cap. -/
theorem isCap_of_unit {g : b ⟶ a} {f : a ⟶ b}
    {α : h.isPinned.Cell (edgeOf W L 0 1) f.edge}
    (β : h.isPinned.Cell (edgeOf W L 1 2) g.edge) [IsIso β]
    (φ : h.isPinned.Cell (edgeOf W P 0 1) (idArr a).edge) [IsIso φ]
    (adj : Bicategory.Adjunction f g) (hη : capMap w α g β = φ ≫ adj.unit) : IsCap w α a := by
  intro g'
  let e : (g.point ⟶ g'.point) ≃ h.isPinned.Cell (edgeOf W L 1 2) g'.edge :=
    (asIso β).symm.homFromEquiv
  have key : capMap w α g' = (fun x => φ ≫ x) ∘
      (fun ψ : g ⟶ g' => adj.unit ≫ f ◁ ψ) ∘ e.symm := by
    funext x
    obtain ⟨ψ, rfl⟩ := e.surjective x
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    show capMap w α g' (β ≫ ψ) = φ ≫ (adj.unit ≫ horCell (𝟙 f.point) ψ)
    rw [← Category.assoc φ, ← hη, capMap_horCell, Category.comp_id]
  rw [key]
  exact (asIso φ).symm.homFromEquiv.bijective.comp
    ((adj.unit_comp_whiskerLeft_bijective g').comp e.symm.bijective)

/-- A cap onto composable edges from an identity is the unit of an adjunction when the first edge
has a right adjoint. -/
theorem IsCap.exists_adjunction {f : a ⟶ b} {g g₀ : b ⟶ a}
    {α : h.isPinned.Cell (edgeOf W L 0 1) f.edge} (H : IsCap w α a)
    (β : h.isPinned.Cell (edgeOf W L 1 2) g.edge) [IsIso β]
    (φ : h.isPinned.Cell (edgeOf W P 0 1) (idArr a).edge) [IsIso φ]
    (adj : Bicategory.Adjunction f g₀) :
    ∃ adj' : Bicategory.Adjunction f g, capMap w α g β = φ ≫ adj'.unit := by
  let η : 𝟙 a ⟶ f ≫ g := (inv φ ≫ capMap w α g β :)
  obtain ⟨χ, hχ : adj.unit ≫ f ◁ χ = η⟩ := (adj.unit_comp_whiskerLeft_bijective g).2 η
  obtain ⟨x, hx⟩ := (H g₀).2 (φ ≫ adj.unit)
  let χ' : g ⟶ g₀ := (inv β ≫ x :)
  have hη : ∀ {g' : b ⟶ a} (ψ : g ⟶ g'), φ ≫ η ≫ f ◁ ψ = capMap w α g' (β ≫ ψ) := fun {g'} ψ => by
    show φ ≫ (inv φ ≫ capMap w α g β) ≫ horCell (𝟙 f.point) ψ = _
    rw [Category.assoc, IsIso.hom_inv_id_assoc, capMap_horCell, Category.comp_id]
  have hχ' : η ≫ f ◁ χ' = adj.unit := by
    refine (cancel_epi φ).1 ((hη χ').trans ((congrArg (capMap w α g₀) ?_).trans hx))
    exact IsIso.hom_inv_id_assoc β x
  let i : g₀ ≅ g :=
    { hom := χ
      inv := χ'
      hom_inv_id := (adj.unit_comp_whiskerLeft_bijective g₀).1 (by
        simp only [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_id, Category.comp_id]
        rw [← Category.assoc, hχ, hχ'])
      inv_hom_id := by
        have e : capMap w α g (β ≫ (χ' ≫ χ)) = capMap w α g (β ≫ 𝟙 g.point) := by
          refine (hη (χ' ≫ χ)).symm.trans (Eq.trans ?_ (hη (𝟙 g)))
          refine congrArg (φ ≫ ·) ?_
          rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_id]
          exact ((Category.assoc η _ _).symm.trans ((congrArg (· ≫ f ◁ χ) hχ').trans hχ)).trans
            (Category.comp_id η).symm
        exact (cancel_epi β).1 ((H g).1 e) }
  refine ⟨Canon.BicatAdjunction.ofIsoRight adj i, ?_⟩
  show capMap w α g β = φ ≫ (adj.unit ≫ f ◁ χ)
  exact (IsIso.hom_inv_id_assoc φ (capMap w α g β)).symm.trans (congrArg (φ ≫ ·) hχ.symm)

end Cap

section Transfer

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{0})} {ψ : Y' ⟶ Y}
  (hrows : ∀ a, IsSegalSpace (Y.obj a)) (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hrows' : ∀ a, IsSegalSpace (Y'.obj a))
  (hcols' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
  (hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b))
  {a b c : MarkedBicat (isMarked_pinned hrows' hcols')}

/-- The marks of an edge of a pinned simplex. -/
theorem marksOf_edgeOf {N : ℕ} (ω : levelPoint (pinned Y') N) {i j : Fin (N + 1)} (hij : i ≤ j) :
    marksOf (edgeOf (pinned Y') ω i j) =
      ![markAt (pinnedMark Y') ω i, markAt (pinnedMark Y') ω j] := by
  funext v
  refine (marksOf_levelMap _ ω v).trans ?_
  fin_cases v
  · exact (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω 0).symm
  · exact (congrArg (marksOf ω) (sup_of_le_right hij)).trans
      (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ j) ω 0).symm

include hψ in
/-- Reading cells into an edge between marks through a levelwise weak equivalence is bijective. -/
theorem bijective_toArr {N : ℕ} {ω : levelPoint (pinned Y') N} {i j : Fin (N + 1)} (hij : i ≤ j)
    (f : MarkedArr (isMarked_pinned hrows' hcols') a b)
    (hi : markAt (pinnedMark Y') ω i = a.mark) (hj : markAt (pinnedMark Y') ω j = b.mark) :
    Function.Bijective fun α : (isMarked_pinned hrows' hcols').isPinned.Cell
        (edgeOf (pinned Y') ω i j) f.edge =>
      (pinnedMarkMap ψ hrows' hcols' hrows hcols).toArr α := by
  have hm : marksOf (edgeOf (pinned Y') ω i j) = marksOf f.edge := by
    rw [marksOf_edgeOf ω hij, marksOf_edge hrows' hcols', hi, hj]
  exact ⟨fun α α' e => pinnedCell_ext hrows hrows' hψ (isPinned_pinned hrows' hcols')
      (isPinned_pinned hrows hcols) _ _ e,
    fun β => exists_pinnedCell_lift hrows hrows' hψ (isPinned_pinned hrows' hcols')
      (isPinned_pinned hrows hcols) _ _ hm β⟩

include hψ in
/-- Composing with a cap is bijective exactly when it is after a levelwise weak equivalence. -/
theorem bijective_capMap_iff {L : levelPoint (pinned Y') 2} {P : levelPoint (pinned Y') 1}
    (w : (isMarked_pinned hrows' hcols').isPinned.Cell (edgeOf (pinned Y') P 0 1)
      (edgeOf (pinned Y') L 0 2))
    {f : MarkedArr (isMarked_pinned hrows' hcols') a b}
    (α : (isMarked_pinned hrows' hcols').isPinned.Cell (edgeOf (pinned Y') L 0 1) f.edge)
    (g : MarkedArr (isMarked_pinned hrows' hcols') b c)
    (hL : markAt (pinnedMark Y') L 2 = c.mark)
    (hP₀ : markAt (pinnedMark Y') P 0 = a.mark) (hP₁ : markAt (pinnedMark Y') P 1 = c.mark) :
    Function.Bijective (capMap w α g) ↔ Function.Bijective
      (capMap ((isMarked_pinned hrows' hcols').isPinned.mapCell
          (isMarked_pinned hrows hcols).isPinned (pinnedMap ψ)
          (IsPinned.mapPoint_edgeOf (pinnedMap ψ) P 0 1)
          (IsPinned.mapPoint_edgeOf (pinnedMap ψ) L 0 2) w)
        ((pinnedMarkMap ψ hrows' hcols' hrows hcols).toArr α)
        ((pinnedMarkMap ψ hrows' hcols' hrows hcols).arr g)) := by
  let F := pinnedMarkMap ψ hrows' hcols' hrows hcols
  have hb : markAt (pinnedMark Y') L 1 = b.mark := (markAt_eq_of_cell (by decide) α).2
  have h₁ := bijective_toArr hrows hcols hrows' hcols' hψ (ω := L)
    (by decide : (1 : Fin 3) ≤ 2) g hb hL
  have h₂ := bijective_toArr hrows hcols hrows' hcols' hψ (ω := P)
    (by decide : (0 : Fin 2) ≤ 1) (compArr f g) hP₀ hP₁
  have h₃ := ((asIso (F.compCell f g)).homToEquiv
    (Z := ⟨edgeOf (pinned Y) (mapPoint F.space P) 0 1⟩)).bijective
  refine (Iff.trans ?_ (Function.Bijective.of_comp_iff _ h₁))
  refine ((h₃.comp h₂).of_comp_iff' _).symm.trans (iff_of_eq (congrArg Function.Bijective ?_))
  funext β
  show F.toArr (w ≫ bracket (by decide) (by decide) α β) ≫ F.compCell f g =
    _ ≫ bracket (by decide) (by decide) (F.toArr α) (F.toArr β)
  refine (congrArg (· ≫ F.compCell f g) ((isMarked_pinned hrows' hcols').isPinned.mapCell_comp
    (isMarked_pinned hrows hcols).isPinned (pinnedMap ψ)
    (hy := IsPinned.mapPoint_edgeOf (pinnedMap ψ) L 0 2) w _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (F.toArr_bracket _ _ α β))

include hψ in
/-- Edges between images of marks are images of edges. -/
theorem exists_arr_iso {b c : MarkedBicat (isMarked_pinned hrows' hcols')}
    (g : MarkedArr (isMarked_pinned hrows hcols)
      ((pinnedMarkMap ψ hrows' hcols' hrows hcols).obj b)
      ((pinnedMarkMap ψ hrows' hcols' hrows hcols).obj c)) :
    ∃ g' : MarkedArr (isMarked_pinned hrows' hcols') b c,
      Nonempty (((pinnedMarkMap ψ hrows' hcols' hrows hcols).arr g').point ≅ g.point) := by
  obtain ⟨ω, hω, e⟩ := exists_pinnedPoint_lift hrows hrows' hψ g.edge ![b.mark, c.mark] fun v => by
    rw [marksOf_edge hrows hcols]
    fin_cases v <;> rfl
  exact ⟨⟨ω, (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) ω 0).trans (congrFun hω 0),
    (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) ω 0).trans (congrFun hω 1)⟩,
    HoPoint.nonempty_iso_of_π₀_eq e⟩

end Transfer

section Paths

variable (Y : SimplicialObject (SimplicialObject SSet.{0}))

/-- The constant paths. -/
def pathCellsConst : Y ⟶ pathCells Y where
  app a :=
    { app := fun b => pathSpace.const ((Y.obj a).obj b)
      naturality := fun _ _ φ => (pathSpace.const_map ((Y.obj a).map φ)).symm }
  naturality _ _ φ :=
    NatTrans.ext (funext fun b => (pathSpace.const_map ((Y.map φ).app b)).symm)

/-- The ends of constant paths. -/
theorem pathCellsConst_ev (i : Fin 2) : pathCellsConst Y ≫ pathCellsEv Y i = 𝟙 Y :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => pathSpace.const_ev _ i))

variable {Y} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))

include hrows hY in
/-- Two pins of a point are the ends of one. -/
theorem exists_path_vertex (x : levelPoint Y 0) (p : Fin 2 → levelPoint (pinned Y) 0)
    (hp : ∀ i, mapPoint (pinnedι Y) (p i) = x) :
    ∃ p' : levelPoint (pinned (pathCells Y)) 0,
      mapPoint (pinnedι (pathCells Y)) p' = mapPoint (pathCellsConst Y) x ∧
        ∀ i, mapPoint (pinnedMap (pathCellsEv Y i)) p' = p i := by
  let up := SimplexCategory.const ⦋1⦌ ⦋0⦌ (0 : Fin 1)
  have hdown : ∀ {W : SimplicialObject (SimplicialObject SSet.{0})} (q : levelPoint W 0),
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) (rowAt up q) = q := fun {W} q => by
    show ((W _⦋0⦌).map up.op ≫ (W _⦋0⦌).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op).app (op ⦋0⦌) q = q
    rw [← Functor.map_comp, ← op_comp, Subsingleton.elim (_ ≫ up) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨c, hc, hc'⟩ := exists_path_column hrows 0 (hY 0) (rowAt up x) (fun i => rowAt up (p i))
    fun i => (rowAt_imageAt _ up (p i)).symm.trans (congrArg (rowAt up) (hp i))
  refine ⟨rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) c, ?_, fun i => ?_⟩
  · refine (rowAt_imageAt (pinnedι (pathCells Y)) _ c).symm.trans ((congrArg (rowAt _) hc).trans ?_)
    exact (rowAt_imageAt (pathCellsConst Y) _ (rowAt up x)).trans
      (congrArg (mapPoint (pathCellsConst Y)) (hdown x))
  · exact (rowAt_imageAt (pinnedMap (pathCellsEv Y i)) _ c).symm.trans
      ((congrArg (rowAt _) (hc' i)).trans (hdown (p i)))

/-- The source and the target of the square of a cell. -/
theorem rowAt_of_arrow {L : levelPoint (pinned Y) 2} {P : levelPoint (pinned Y) 1}
    {k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1)
      (edgeOf (pinned Y) L 0 2)) (hw : HoPoint.arrow w = HoArrow.ofEdge k) :
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) k = P ∧
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) k = edgeOf (pinned Y) L 0 2 :=
  ⟨(congrArg HoArrow.src hw).symm.trans (edgeOf_self P), (congrArg HoArrow.tgt hw).symm⟩

/-- Images of pinned grids lie over the images. -/
theorem imageAt_pinnedι_pinnedMap {Y Y' : SimplicialObject (SimplicialObject SSet.{0})} (ψ : Y ⟶ Y')
    {a b : ℕ} (x : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋0⦌) :
    imageAt (pinnedι Y') (imageAt (pinnedMap ψ) x) = imageAt ψ (imageAt (pinnedι Y) x) :=
  congrArg (fun t : pinned Y ⟶ Y' => imageAt t x) (pinnedMap_comp_pinnedι ψ)

include hrows hY in
/-- Pinned grids over one square are the ends of one in paths, over its constant path. -/
theorem exists_path_grid {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (k : Fin 2 → ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌) (hk : ∀ i, imageAt (pinnedι Y) (k i) = U) :
    ∃ k' : ((pinned (pathCells Y) _⦋1⦌) _⦋1⦌) _⦋0⦌,
      imageAt (pinnedι (pathCells Y)) k' = imageAt (pathCellsConst Y) U ∧
        ∀ i, imageAt (pinnedMap (pathCellsEv Y i)) k' = k i := by
  choose c hc hc' using fun v : Fin 2 => exists_path_column hrows 0 (hY 0) (columnAt v U)
    (fun i => columnAt v (k i))
    fun i => (columnAt_imageAt _ v (k i)).symm.trans (congrArg (columnAt v) (hk i))
  obtain ⟨k', hk', hv⟩ := exists_pinned_grid (Y := pathCells Y) (imageAt (pathCellsConst Y) U) c
    fun v => (hc v).trans (columnAt_imageAt (pathCellsConst Y) v U).symm
  refine ⟨k', hk', fun i => pinned_grid_ext ?_ fun v => ?_⟩
  · refine (imageAt_pinnedι_pinnedMap (pathCellsEv Y i) k').trans ?_
    refine (congrArg (imageAt (pathCellsEv Y i)) hk').trans (Eq.trans ?_ (hk i).symm)
    rw [← imageAt_comp, pathCellsConst_ev]
    rfl
  · exact (columnAt_imageAt _ v k').trans ((congrArg (imageAt _) (hv v)).trans (hc' v i))

include hY in
/-- Two strict lifts of a square are the ends of one in paths. -/
theorem exists_path_square {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (L : Fin 2 → levelPoint (pinned Y) 2) (P : Fin 2 → levelPoint (pinned Y) 1)
    (k : Fin 2 → ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (w : ∀ i, (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) (P i) 0 1)
      (edgeOf (pinned Y) (L i) 0 2))
    (hL : ∀ i, mapPoint (pinnedι Y) (L i) = z) (hk : ∀ i, imageAt (pinnedι Y) (k i) = U)
    (hw : ∀ i, HoPoint.arrow (w i) = HoArrow.ofEdge (k i)) :
    ∃ (L' : levelPoint (pinned (pathCells Y)) 2) (P' : levelPoint (pinned (pathCells Y)) 1)
      (k' : ((pinned (pathCells Y) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (w' : (isMarked_pinned (isSegalSpace_pathCells_row hrows)
        (isSegalSpace_pathCells_column hcols)).isPinned.Cell
          (edgeOf (pinned (pathCells Y)) P' 0 1) (edgeOf (pinned (pathCells Y)) L' 0 2)),
      HoPoint.arrow w' = HoArrow.ofEdge k' ∧
      markAt (pinnedMark (pathCells Y)) P' 0 = markAt (pinnedMark (pathCells Y)) L' 0 ∧
      markAt (pinnedMark (pathCells Y)) P' 1 = markAt (pinnedMark (pathCells Y)) L' 2 ∧
      ∀ i, mapPoint (pinnedMap (pathCellsEv Y i)) L' = L i ∧
        mapPoint (pinnedMap (pathCellsEv Y i)) P' = P i ∧
        imageAt (pinnedMap (pathCellsEv Y i)) k' = k i := by
  have rows := fun i => rowAt_of_arrow hrows hcols (w i) (hw i)
  obtain ⟨k', hk', image⟩ := exists_path_grid hrows hY k hk
  obtain ⟨y₁, hy₁, hy₁'⟩ := exists_path_vertex hrows hY
    (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) z)
    (fun i => levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) (L i))
    fun i => (levelMap_mapPoint _ _ (L i)).symm.trans (congrArg (levelMap _) (hL i))
  let row := fun j : Fin 2 => rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) k'
  let pin := fun v : Fin 2 => levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (row 1)
  have himg : mapPoint (pinnedι (pathCells Y)) (row 1) =
      mapPoint (pathCellsConst Y) (edgeOf Y z 0 2) := by
    refine (rowAt_imageAt (pinnedι _) _ k').symm.trans ((congrArg (rowAt _) hk').trans
      ((rowAt_imageAt (pathCellsConst Y) _ U).trans (congrArg (mapPoint (pathCellsConst Y)) ?_)))
    rw [← hk 0, rowAt_imageAt, (rows 0).2]
    exact (IsPinned.mapPoint_edgeOf (pinnedι Y) (L 0) 0 2).trans
      (congrArg (edgeOf Y · 0 2) (hL 0))
  obtain ⟨L', hL', hLv⟩ := exists_pinned_point (Y := pathCells Y)
    (mapPoint (pathCellsConst Y) z) ![pin 0, y₁, pin 1] fun v => by
      have e : ∀ u : Fin 2, mapPoint (pinnedι (pathCells Y)) (pin u) =
          levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ u)
            (mapPoint (pathCellsConst Y) (edgeOf Y z 0 2)) :=
        fun u => (levelMap_mapPoint _ _ _).symm.trans (congrArg (levelMap _) himg)
      fin_cases v
      · exact (e 0).trans ((congrArg (levelMap _) (IsPinned.mapPoint_edgeOf _ z 0 2)).trans
          (IsPinned.levelMap_levelMap (by decide) _))
      · exact hy₁.trans (levelMap_mapPoint _ _ z).symm
      · exact (e 1).trans ((congrArg (levelMap _) (IsPinned.mapPoint_edgeOf _ z 0 2)).trans
          (IsPinned.levelMap_levelMap (by decide) _))
  have top : row 1 = edgeOf (pinned (pathCells Y)) L' 0 2 := by
    refine pinned_point_ext (himg.trans ((IsPinned.mapPoint_edgeOf _ z 0 2).trans
      ((congrArg (edgeOf _ · 0 2) hL'.symm).trans
        (IsPinned.mapPoint_edgeOf (pinnedι _) L' 0 2).symm))) fun v => ?_
    fin_cases v
    exacts [((IsPinned.levelMap_levelMap (by decide) L').trans (hLv 0)).symm,
      ((IsPinned.levelMap_levelMap (by decide) L').trans (hLv 2)).symm]
  let h' := isMarked_pinned (isSegalSpace_pathCells_row hrows)
    (isSegalSpace_pathCells_column hcols)
  obtain ⟨w', hw'⟩ := HoPoint.exists_arrow_eq (hZ := h'.isPinned.segal 1) (HoArrow.ofEdge k')
    (p := ⟨edgeOf _ (row 0) 0 1⟩) (q := ⟨edgeOf _ L' 0 2⟩) (edgeOf_self (row 0)).symm top
  have mark : ∀ v : Fin 2,
      markAt (pinnedMark (pathCells Y)) (row 0) v = markOf (pinnedMark (pathCells Y)) (pin v) :=
    fun v => (congrArg (markOf _) (levelMap_vertex_row k' v 0)).trans ((markOf_column _ 0 1).trans
      (congrArg (markOf _) (levelMap_vertex_row k' v 1).symm))
  refine ⟨L', row 0, k', w', hw', (mark 0).trans (congrArg (markOf _) (hLv 0).symm),
    (mark 1).trans (congrArg (markOf _) (hLv 2).symm), fun i => ⟨?_, ?_, image i⟩⟩
  · refine pinned_point_ext ?_ fun v => ?_
    · refine (imageAt_pinnedι_pinnedMap (pathCellsEv Y i) (b := 0) L').trans ?_
      refine (congrArg (mapPoint (pathCellsEv Y i)) hL').trans (Eq.trans ?_ (hL i).symm)
      show imageAt (pathCellsConst Y ≫ pathCellsEv Y i) z = z
      rw [pathCellsConst_ev]
      rfl
    · refine (levelMap_mapPoint _ _ L').trans ((congrArg (mapPoint _) (hLv v)).trans ?_)
      have e : ∀ u : Fin 2, mapPoint (pinnedMap (pathCellsEv Y i)) (pin u) =
          levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ u) (edgeOf (pinned Y) (L i) 0 2) :=
        fun u => (levelMap_mapPoint _ _ _).symm.trans (congrArg (levelMap _)
          ((rowAt_imageAt _ _ k').symm.trans ((congrArg (rowAt _) (image i)).trans (rows i).2)))
      fin_cases v
      exacts [(e 0).trans (IsPinned.levelMap_levelMap (by decide) _), hy₁' i,
        (e 1).trans (IsPinned.levelMap_levelMap (by decide) _)]
  · exact (rowAt_imageAt _ _ k').symm.trans ((congrArg (rowAt _) (image i)).trans (rows i).1)

include hY in
/-- **A unit square is a unit at every pins**, when the first edge of its triangle is adjointable,
the columns are strict and the rows at edges and triangles are complete. -/
theorem IsUnitSquare.exists_adjunction {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsUnitSquare hrows hcols U z) (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) (hadj : IsAdjointable Y (edgeOf Y z 0 1))
    {L : levelPoint (pinned Y) 2} {P : levelPoint (pinned Y) 1}
    {k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌} (hL : mapPoint (pinnedι Y) L = z)
    (hk : imageAt (pinnedι Y) k = U)
    {w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1)
      (edgeOf (pinned Y) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {g : b ⟶ a}
    (α : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) f.edge) [IsIso α]
    (β : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) g.edge) [IsIso β]
    (φ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1) (idArr a).edge)
    [IsIso φ] : ∃ adj : Bicategory.Adjunction f g, capMap w α g β = φ ≫ adj.unit := by
  obtain ⟨L₀, P₀, k₀, w₀, a₀, b₀, f₀, g₀, α₀, β₀, φ₀, adj₀, hL₀, hk₀, hw₀, hα₀, hβ₀, hφ₀, hη⟩ :=
    hU
  let hr' := isSegalSpace_pathCells_row hrows
  let hc' := isSegalSpace_pathCells_column hcols
  let h' := isMarked_pinned hr' hc'
  let F := fun i => pinnedMarkMap (pathCellsEv Y i) hr' hc' hrows hcols
  let ws : ∀ i : Fin 2, (isMarked_pinned hrows hcols).isPinned.Cell
      (edgeOf (pinned Y) (![P₀, P] i) 0 1) (edgeOf (pinned Y) (![L₀, L] i) 0 2) :=
    Fin.cases w₀ fun i => Fin.cases w finZeroElim i
  obtain ⟨L', P', k', w', hw', hm₀, hm₂, him⟩ :=
    exists_path_square hrows hcols hY (U := U) (z := z) ![L₀, L] ![P₀, P] ![k₀, k] ws
      (Fin.forall_fin_two.2 ⟨hL₀, hL⟩)
      (Fin.forall_fin_two.2 ⟨hk₀, hk⟩) (Fin.forall_fin_two.2 ⟨hw₀, hw⟩)
  obtain ⟨eL₀, eP₀, ek₀⟩ := him 0
  obtain ⟨eL, eP, ek⟩ := him 1
  subst eL₀ eP₀ ek₀ eL eP ek
  have image : ∀ i (x : (isMarked_pinned hrows hcols).isPinned.Cell
      (edgeOf (pinned Y) (mapPoint (pinnedMap (pathCellsEv Y i)) P') 0 1)
      (edgeOf (pinned Y) (mapPoint (pinnedMap (pathCellsEv Y i)) L') 0 2)),
      HoPoint.arrow x = HoArrow.ofEdge (imageAt (pinnedMap (pathCellsEv Y i)) k') →
      h'.isPinned.mapCell (isMarked_pinned hrows hcols).isPinned (pinnedMap (pathCellsEv Y i))
        (IsPinned.mapPoint_edgeOf _ P' 0 1) (IsPinned.mapPoint_edgeOf _ L' 0 2) w' = x := by
    intro i x hx
    refine HoPoint.arrow_injective ?_
    rw [h'.isPinned.arrow_mapCell, hw', HoArrow.map_ofEdge]
    exact hx.symm
  obtain ⟨ea₀, eb₀⟩ := markAt_eq_of_cell (by decide : (0 : Fin 3) ≤ 1) α₀
  obtain ⟨-, ec₀⟩ := markAt_eq_of_cell (by decide : (1 : Fin 3) ≤ 2) β₀
  obtain ⟨ea, eb⟩ := markAt_eq_of_cell (by decide : (0 : Fin 3) ≤ 1) α
  obtain ⟨-, ec⟩ := markAt_eq_of_cell (by decide : (1 : Fin 3) ≤ 2) β
  let a' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 0⟩
  let b' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 1⟩
  let c' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 2⟩
  have obj : ∀ i (v : Fin 3) (d : MarkedBicat (isMarked_pinned hrows hcols)),
      markAt (pinnedMark Y) (mapPoint (F i).space L') v = d.mark →
      d = (F i).obj ⟨markAt (pinnedMark (pathCells Y)) L' v⟩ := by
    rintro i v ⟨d⟩ e
    exact congrArg MarkedBicat.mk (e.symm.trans ((F i).markAt_mapPoint
      (a := ⟨markAt (pinnedMark (pathCells Y)) L' v⟩) rfl))
  obtain rfl := obj 0 0 a₀ ea₀
  obtain rfl := obj 0 1 b₀ eb₀
  obtain rfl := obj 1 0 a ea
  obtain rfl := obj 1 1 b eb
  let f' : MarkedArr h' a' b' := ⟨edgeOf (pinned (pathCells Y)) L' 0 1,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L' (by decide)).1,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L' (by decide)).2⟩
  let α' : h'.isPinned.Cell (edgeOf (pinned (pathCells Y)) L' 0 1) f'.edge := 𝟙 _
  have hF := fun i a b => isWeakEquivalence_pathCellsEv (Y := Y) i a b
  have : IsIso α' := IsIso.id _
  have hi₀ : IsIso ((F 0).toArr α') := (F 0).isIso_toArr α'
  have hi₁ : IsIso ((F 1).toArr α') := (F 1).isIso_toArr α'
  -- a cap at the old pins, hence in paths, hence at the new pins
  have old : IsCap w₀ ((F 0).toArr α') ((F 0).obj c') :=
    (congrArg (IsCap w₀ ((F 0).toArr α')) (obj 0 2 _ ec₀)).mp
      ((isCap_of_unit β₀ φ₀ adj₀ hη).of_iso hα₀ hi₀)
  have mid : IsCap w' α' c' := fun g' => by
    refine (bijective_capMap_iff hrows hcols hr' hc' (hF 0) w' α' g' rfl hm₀ hm₂).2 ?_
    rw [image 0 w₀ hw₀]
    exact old _
  have new : IsCap w α ((F 1).obj a') := (congrArg (IsCap w α) (obj 1 2 _ ec)).mpr <| by
    refine IsCap.of_iso hi₁ (fun g'' => ?_) ‹IsIso α›
    obtain ⟨g', ⟨e⟩⟩ := exists_arr_iso hrows hcols hr' hc' (hF 1) g''
    refine bijective_capMap_of_iso ((F 1).toArr α') ((F 1).toArr α') e ?_
    rw [← image 1 w hw]
    exact (bijective_capMap_iff hrows hcols hr' hc' (hF 1) w' α' g' rfl hm₀ hm₂).1 (mid g')
  obtain ⟨g₁, ⟨adj⟩⟩ := exists_rightAdjoint hrows hcols hc₂ f
    (hadj.congr ((congrArg SSet.π₀.mk ((congrArg (edgeOf Y · 0 1) hL.symm).trans
      (IsPinned.mapPoint_edgeOf (pinnedι Y) _ 0 1).symm)).trans
        (π₀_mapPoint_eq_of_iso hrows hcols hc₁ (asIso α))))
  exact new.exists_adjunction β φ adj

end Paths

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {y : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}

/-- **A universal cap is a unit at every pins.** -/
theorem IsUnitCorner.exists_adjunction (hy : IsUnitCorner y hZ)
    (hF : Canon.IsInjectivelyFibrant Z)
    (hadj : IsAdjointable (diagramCells Z) (edgeOf (diagramCells Z) (cornerTop y) 0 1))
    {L : levelPoint (pinned (diagramCells Z)) 2} {P : levelPoint (pinned (diagramCells Z)) 1}
    {k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hL : mapPoint (pinnedι (diagramCells Z)) L = cornerTop y)
    (hk : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = cornerBox y)
    {w : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {a b : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))} {f : a ⟶ b} {g : b ⟶ a}
    (i₀₁ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) L 0 1) f.edge) [IsIso i₀₁]
    (i₁₂ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) L 1 2) g.edge) [IsIso i₁₂]
    (φ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) P 0 1) (idArr a).edge) [IsIso φ] :
    ∃ adj : Bicategory.Adjunction f g,
      w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) i₀₁ i₁₂ =
        φ ≫ adj.unit :=
  IsUnitSquare.exists_adjunction (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
    (fun _ => rlp_map_column hF hZ _ (Function.injective_of_subsingleton (α := Fin 1) _))
    hy (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌))
    (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋2⦌))
    hadj hL hk hw i₀₁ i₁₂ φ

end CobordismLow.DimensionTwo.DualPart
