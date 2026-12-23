/-
A cancelling pair whose corner is a unit: the two critical boxes are unit and counit of one
adjunction.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Forced
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPins

/-!
# A pair over a unit corner

In a map out of the configuration of a cancelling pair with invertible regular boxes and long box,
let the square of the corner carry the unit of an adjunction. A unit at one choice of pins is one
at all of them, and a triangle identity determines the counit of a given unit. So the upper left
box is the counit of an adjunction whose unit is the square of the corner, both read at one pinned
simplex, whatever the pins of the two squares.

## Main results

* `FusionFieldTheory.Extension.counit_eq_of_rightZigzag`
* `FusionFieldTheory.Extension.exists_adjunction_of_slabs_of_unitSquare`
* `FusionFieldTheory.Extension.exists_unit_counit_of_unitCorner`: **the two boxes of a pair**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

/-- The right triangle identity determines the counit from the unit. -/
theorem counit_eq_of_rightZigzag {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) {ε : g ≫ f ⟶ 𝟙 b}
    (h : Bicategory.rightZigzag adj.unit ε =
      (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv) :
    adj.counit = ε := by
  refine adj.homEquiv₂.injective ?_
  have e : ∀ γ : g ≫ f ⟶ 𝟙 b, adj.homEquiv₂ γ =
      (Bicategory.rightUnitor g).inv ≫ Bicategory.rightZigzag adj.unit γ := fun γ ↦ by
    simp [Bicategory.Adjunction.homEquiv₂_apply, Bicategory.rightZigzag, bicategoricalComp]
  rw [e, e, h, adj.right_triangle]

section Slabs

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- A face of a cell given by an equality is given by one. -/
theorem face_eqToHom {W : SimplicialObject (SimplicialObject SSet.{0})} (hW : IsPinned W)
    {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (e : x = y) (hx : levelMap θ x = x') (hy : levelMap θ y = y') :
    hW.face θ hx hy (eqToHom (congrArg HoPoint.mk e)) =
      eqToHom (congrArg HoPoint.mk (hx.symm.trans ((congrArg (levelMap θ) e).trans hy))) := by
  subst e hx hy
  exact hW.face_id _ _

/-- **The long pasting is the triangle identity.** Two pastings over three composable edges,
read as a unit and a counit, carry the long sides of the outer triangles to each other by the
zigzag of the two. -/
theorem bracket_comp_rightZigzag {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}
    {L : levelPoint W 3} {P Q : levelPoint W 2}
    (A : h.isPinned.Cell (edgeOf W P 0 1) (edgeOf W L 0 1))
    (η₀ : h.isPinned.Cell (edgeOf W P 1 2) (edgeOf W L 1 3))
    (ε₀ : h.isPinned.Cell (edgeOf W L 0 2) (edgeOf W Q 0 1))
    (B : h.isPinned.Cell (edgeOf W L 2 3) (edgeOf W Q 1 2)) [IsIso B]
    (φ : h.isPinned.Cell (edgeOf W P 1 2) (idArr a).edge)
    (ψ : h.isPinned.Cell (edgeOf W Q 0 1) (idArr b).edge)
    {f : a ⟶ b} {g : b ⟶ a} (i₀₁ : h.isPinned.Cell (edgeOf W L 0 1) g.edge)
    (i₁₂ : h.isPinned.Cell (edgeOf W L 1 2) f.edge)
    (i₂₃ : h.isPinned.Cell (edgeOf W L 2 3) g.edge) {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (hη : φ ≫ η = η₀ ≫
      bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide) i₁₂ i₂₃)
    (hε : bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ i₁₂ ≫
      ε = ε₀ ≫ ψ) :
    bracket (i := 0) (j := 1) (k := 2) (f := g) (g := idArr a) (by decide) (by decide)
        (A ≫ i₀₁) φ ≫ Bicategory.rightZigzag η ε =
      (paste h.isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 3) (by decide)
          (by decide) (by decide) (by decide) A η₀ ≫
        paste h.isPinned (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2) (by decide)
          (by decide) (by decide) (by decide) ε₀ B) ≫
      bracket (i := 0) (j := 1) (k := 2) (f := idArr b) (g := g) (by decide) (by decide)
        ψ (inv B ≫ i₂₃) := by
  let c₁₂ : h.isPinned.Cell (edgeOf W L 0 2) (compArr g f).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ i₁₂
  let c₂₃ : h.isPinned.Cell (edgeOf W L 1 3) (compArr f g).edge :=
    bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide) i₁₂ i₂₃
  have ha : bracket (i := 0) (j := 2) (k := 3) (f := compArr g f) (g := g) (by decide) (by decide)
      c₁₂ i₂₃ ≫ (assocIso g f g).hom =
      bracket (i := 0) (j := 1) (k := 3) (f := g) (g := compArr f g) (by decide) (by decide)
        i₀₁ c₂₃ := bracket_bracket_associator _ _ _ _ _ _
  have hz : Bicategory.rightZigzag η ε = horCell (𝟙 g.point) η ≫ (assocIso g f g).inv ≫
      horCell ε (𝟙 g.point) :=
    show Bicategory.rightZigzag η ε =
        g ◁ η ≫ (α_ g f g).inv ≫ Bicategory.whiskerRight ε g by
      simp [Bicategory.rightZigzag, bicategoricalComp]
  rw [hz, ← Category.assoc, bracket_horCell, Category.comp_id, hη,
    ← paste_bracket (h := h) (hij' := by decide) (hjk' := by decide), ← ha]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [bracket_horCell, paste_bracket, IsIso.hom_inv_id_assoc, Category.comp_id]
  exact congrArg (bracket _ _ · _) hε

/-- The bracket on the triangle on three vertices of a simplex is the bracket on the simplex. -/
theorem bracket_triangleOf {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
    {f : MarkedArr h a b} {g : MarkedArr h b c} {N : ℕ} (ω : levelPoint W N)
    {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (e₀₁ : edgeOf W (triangleOf W ω i j k) 0 1 = edgeOf W ω i j)
    (e₁₂ : edgeOf W (triangleOf W ω i j k) 1 2 = edgeOf W ω j k)
    (e₀₂ : edgeOf W (triangleOf W ω i j k) 0 2 = edgeOf W ω i k)
    (α : h.isPinned.Cell (edgeOf W ω i j) f.edge) (β : h.isPinned.Cell (edgeOf W ω j k) g.edge) :
    bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk e₀₁) ≫ α) (eqToHom (congrArg HoPoint.mk e₁₂) ≫ β) =
      eqToHom (congrArg HoPoint.mk e₀₂) ≫ bracket hij hjk α β := by
  refine (paste_bracket (hij := by decide) (hjk := by decide) (hij' := hij) (hjk' := hjk)
    _ _ α β).symm.trans (congrArg (· ≫ _) ?_)
  refine (paste_eq_face h.isPinned
    (eqToHom (congrArg HoPoint.mk (triangleOf_self (triangleOf W ω i j k)))) ?_ ?_).trans ?_
  all_goals exact face_eqToHom h.isPinned _ (triangleOf_self _) _ _

/-- Rows of rows are rows. -/
theorem rowAt_rowAt {W : SimplicialObject (SimplicialObject SSet.{0})} {a b b' b'' n : ℕ}
    (β : ⦋b'⦌ ⟶ ⦋b⦌) (β' : ⦋b''⦌ ⟶ ⦋b'⦌) (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    rowAt β' (rowAt β z) = rowAt (β' ≫ β) z :=
  (congrArg (fun t => t.app (op ⦋n⦌) z) ((W _⦋a⦌).map_comp β.op β'.op)).symm

variable (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
  ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
  (hY₂ : ∀ j : Fin 3, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((Y _⦋0⦌).map (SimplexCategory.δ j).op))

include hY₂ in
/-- **Two slabs over two pinned boxes.** Two slabs over three edges lift strictly to the pinned
space over one lift of the three edges, with given lifts of the last side of the lower and of the
first side of the upper slab. The outer columns are parts of pinned columns through both levels, so
the long sides of the lifts are parts of one pinned grid over a given one. -/
theorem exists_pinned_slabs_of_squares {z : levelPoint Y 3} {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hU : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      triangleOf Y z 0 1 3)
    (hV : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
      triangleOf Y z 0 2 3)
    {K Ku : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hK : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K =
      ((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V)
    (hKu : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) Ku =
      ((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
    {T : ((Y _⦋1⦌) _⦋2⦌) _⦋0⦌}
    (hT₂ : rowAt (SimplexCategory.δ (2 : Fin 3)) T = faceAt (SimplexCategory.δ (1 : Fin 3)) U)
    (hT₀ : rowAt (SimplexCategory.δ (0 : Fin 3)) T = faceAt (SimplexCategory.δ (1 : Fin 3)) V) :
    ∃ (L : levelPoint (pinned Y) 3) (k l : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌)
      (Θ : ((pinned Y _⦋1⦌) _⦋2⦌) _⦋0⦌),
      mapPoint (pinnedι Y) L = z ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l = V ∧
        ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) k =
          triangleOf (pinned Y) L 0 1 3 ∧
        ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) l =
          triangleOf (pinned Y) L 0 2 3 ∧
        (((pinned Y).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) k = Ku ∧
        (((pinned Y).δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) l = K ∧
        markAt (pinnedMark Y) L 0 = markOf (pinnedMark Y) (startOf
          (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K)) ∧
        markAt (pinnedMark Y) L 1 = markOf (pinnedMark Y) (startOf
          (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) Ku)) ∧
        markAt (pinnedMark Y) L 2 = markOf (pinnedMark Y) (endOf
          (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K)) ∧
        markAt (pinnedMark Y) L 3 = markOf (pinnedMark Y) (endOf
          (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) Ku)) ∧
        imageAt (pinnedι Y) Θ = T ∧
        rowAt (SimplexCategory.δ (2 : Fin 3)) Θ = faceAt (SimplexCategory.δ (1 : Fin 3)) k ∧
        rowAt (SimplexCategory.δ (0 : Fin 3)) Θ = faceAt (SimplexCategory.δ (1 : Fin 3)) l := by
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by decide
  let pin := fun (c : ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌) (j : Fin 2) =>
    ((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) c
  let d := fun (r : Fin 2) => (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) r).app (op ⦋0⦌) K
  let c := fun (r : Fin 2) => (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) r).app (op ⦋0⦌) Ku
  have hd₀ := mapPoint_column_of_face hK (r := 0) (q := 0) (by decide)
  have hd₂ := mapPoint_column_of_face hK (r := 1) (q := 1) (by decide)
  have hc₁ := mapPoint_column_of_face hKu (r := 0) (q := 1) (by decide)
  have hc₃ := mapPoint_column_of_face hKu (r := 1) (q := 2) (by decide)
  have mid : ∀ (i : Fin 3),
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
          (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 1, 3] i)) z ∧
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
          (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 2, 3] i)) z := fun i =>
    ⟨(congrArg (levelMap _) hU).trans (IsPinned.levelMap_levelMap (by fin_cases i <;> decide) z),
      (congrArg (levelMap _) hV).trans (IsPinned.levelMap_levelMap (by fin_cases i <;> decide) z)⟩
  have hv : ∀ {θ : ⦋1⦌ ⟶ ⦋2⦌} {W : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌},
      rowAt θ T = faceAt (SimplexCategory.δ (1 : Fin 3)) W → ∀ (v : Fin 2),
      rowAt θ (columnAt v T) = columnAt ((SimplexCategory.δ (1 : Fin 3)).toOrderHom v) W :=
    fun h v => (columnAt_rowAt _ v T).symm.trans
      ((congrArg (columnAt v) h).trans (columnAt_faceAt _ v _))
  obtain ⟨D₀, hD₀, hD₀d⟩ := exists_pinned_column (Y := Y) (SimplexCategory.δ (0 : Fin 3))
    (hY₂ 0) (columnAt 0 T) (d 0) (hd₀.trans (hv hT₀ 0).symm)
  obtain ⟨D₃, hD₃, hD₃c⟩ := exists_pinned_column (Y := Y) (SimplexCategory.δ (2 : Fin 3))
    (hY₂ 2) (columnAt 1 T) (c 1) (hc₃.trans (hv hT₂ 1).symm)
  let c₀ := rowAt (SimplexCategory.δ (2 : Fin 3)) D₀
  let d₃ := rowAt (SimplexCategory.δ (0 : Fin 3)) D₃
  have hc₀ : imageAt (pinnedι Y) c₀ = columnAt (0 : Fin 3) U :=
    (rowAt_imageAt _ _ _).symm.trans
      ((congrArg (rowAt (SimplexCategory.δ (2 : Fin 3))) hD₀).trans (hv hT₂ 0))
  have hd₃ : imageAt (pinnedι Y) d₃ = columnAt (2 : Fin 3) V :=
    (rowAt_imageAt _ _ _).symm.trans
      ((congrArg (rowAt (SimplexCategory.δ (0 : Fin 3))) hD₃).trans (hv hT₀ 1))
  have hc₀x : pin c₀ 1 = pin (d 0) 0 := by
    refine ((rowAt_rowAt _ _ D₀).trans ?_).trans
      (congrArg (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))) hD₀d)
    exact (congrArg (rowAt · D₀) (by decide)).trans (rowAt_rowAt _ _ D₀).symm
  have hd₃x : pin d₃ 0 = pin (c 1) 1 := by
    refine ((rowAt_rowAt _ _ D₃).trans ?_).trans
      (congrArg (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))) hD₃c)
    exact (congrArg (rowAt · D₃) (by decide)).trans (rowAt_rowAt _ _ D₃).symm
  obtain ⟨L, hLz, hL⟩ := exists_pinned_point z ![pin (d 0) 0, pin (c 0) 1, pin (d 1) 0, pin (c 1) 1]
    fun i => by
      fin_cases i
      exacts [(mapPoint_end_of_column hd₀ 0).trans (mid 0).2,
        (mapPoint_end_of_column hc₁ 1).trans (mid 1).1,
        (mapPoint_end_of_column hd₂ 0).trans (mid 1).2,
        (mapPoint_end_of_column hc₃ 1).trans (mid 2).1]
  obtain ⟨k, hk, hkv⟩ := exists_pinned_grid U ![c₀, c 0, c 1] fun i => by
    fin_cases i
    exacts [hc₀, hc₁, hc₃]
  obtain ⟨l, hl, hlv⟩ := exists_pinned_grid V ![d 0, d 1, d₃] fun i => by
    fin_cases i
    exacts [hd₀, hd₂, hd₃]
  have hv := fun (u : Fin 3) (j : Fin 2) => congrArg (pin · j) (hkv u)
  have hw := fun (u : Fin 3) (j : Fin 2) => congrArg (pin · j) (hlv u)
  obtain ⟨Θ, hΘ, hΘv⟩ := exists_pinned_grid T ![D₀, D₃] fun i => by
    fin_cases i
    exacts [hD₀, hD₃]
  have long : ∀ {θ : ⦋1⦌ ⟶ ⦋2⦌} {m : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌},
      rowAt θ T = faceAt (SimplexCategory.δ (1 : Fin 3)) (imageAt (pinnedι Y) m) →
      (∀ v, rowAt θ (![D₀, D₃] v) =
        columnAt ((SimplexCategory.δ (1 : Fin 3)).toOrderHom v) m) →
      rowAt θ Θ = faceAt (SimplexCategory.δ (1 : Fin 3)) m := fun h hc =>
    pinned_grid_ext (((rowAt_imageAt _ _ _).symm.trans
      ((congrArg (rowAt _) hΘ).trans h)).trans (faceAt_imageAt _ _ _)) fun v =>
      ((columnAt_rowAt _ v Θ).trans ((congrArg (rowAt _) (hΘv v)).trans (hc v))).trans
        (columnAt_faceAt _ v _).symm
  refine ⟨L, k, l, Θ, hLz, hk, hl,
    row_eq_triangleOf (by decide) (by decide) (by rw [hk, hLz]; exact hU)
      (fun u => (hv u 1).trans (Eq.trans ?_ (hL _).symm)),
    row_eq_triangleOf (by decide) (by decide) (by rw [hl, hLz]; exact hV)
      (fun u => (hw u 0).trans (Eq.trans ?_ (hL _).symm)),
    pinned_grid_ext ((congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) k)
      ((pinnedι Y).naturality (SimplexCategory.δ (0 : Fin 3)).op)).trans
        ((congrArg (((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)) hk).trans hKu.symm)) fun r => ?_,
    pinned_grid_ext ((congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) l)
      ((pinnedι Y).naturality (SimplexCategory.δ (2 : Fin 3)).op)).trans
        ((congrArg (((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)) hl).trans hK.symm)) fun r => ?_,
    ?_, ?_, ?_, ?_, hΘ, long ?_ fun r => ?_, long ?_ fun r => ?_⟩
  · fin_cases u
    exacts [hc₀x, rfl, rfl]
  · fin_cases u
    exacts [rfl, rfl, hd₃x]
  · fin_cases r
    exacts [(vertexApp_face k (q := 1) (by decide)).trans (hkv 1),
      (vertexApp_face k (q := 2) (by decide)).trans (hkv 2)]
  · fin_cases r
    exacts [(vertexApp_face l (q := 0) (by decide)).trans (hlv 0),
      (vertexApp_face l (q := 1) (by decide)).trans (hlv 1)]
  · exact (congrArg (markOf _) (hL 0)).trans ((markOf_column (d 0) 0 1).trans
      (congrArg (markOf _) ((levelMap_vertex_row K 0 1).symm.trans (congrArg (levelMap · _) e₀))))
  · exact (congrArg (markOf _) (hL 1)).trans ((markOf_column (c 0) 1 0).trans
      (congrArg (markOf _) ((levelMap_vertex_row Ku 0 0).symm.trans (congrArg (levelMap · _) e₀))))
  · exact (congrArg (markOf _) (hL 2)).trans ((markOf_column (d 1) 0 1).trans
      (congrArg (markOf _) ((levelMap_vertex_row K 1 1).symm.trans (congrArg (levelMap · _) e₁))))
  · exact (congrArg (markOf _) (hL 3)).trans ((markOf_column (c 1) 1 0).trans
      (congrArg (markOf _) ((levelMap_vertex_row Ku 1 0).symm.trans (congrArg (levelMap · _) e₁))))
  · exact hT₂.trans (congrArg _ hk.symm)
  · fin_cases r
    exacts [(hkv 0).symm, hD₃c.trans (hkv 2).symm]
  · exact hT₀.trans (congrArg _ hl.symm)
  · fin_cases r
    exacts [hD₀d.trans (hlv 0).symm, (hlv 2).symm]

set_option maxHeartbeats 400000 in
include hY hY₂ in
/-- **Slabs over a unit square.** When the outer boxes and the composite long box are invertible
and the last side of the lower slab carries a unit, pinned boxes over that side and over the first
side of the upper slab, with identities at bottom and top, are the unit and the counit of one
adjunction between sides of one pinned simplex over the three edges. Its triangle identity is the
long side of a pinned grid whose parts are the long sides of two pinned slabs carrying the boxes. -/
theorem exists_adjunction_of_slabs_of_unitSquare (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 3}
    {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hU : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      triangleOf Y z 0 1 3)
    (hV : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
      triangleOf Y z 0 2 3)
    (hA : ((HoArrow.ofEdge U).map (Y.δ 2)).IsIso) (hB : ((HoArrow.ofEdge V).map (Y.δ 0)).IsIso)
    {T : ((Y _⦋1⦌) _⦋2⦌) _⦋0⦌}
    (hT₂ : rowAt (SimplexCategory.δ (2 : Fin 3)) T = faceAt (SimplexCategory.δ (1 : Fin 3)) U)
    (hT₀ : rowAt (SimplexCategory.δ (0 : Fin 3)) T = faceAt (SimplexCategory.δ (1 : Fin 3)) V)
    (hri : (HoArrow.ofEdge (rowAt (SimplexCategory.δ (1 : Fin 3)) T)).IsIso)
    (hadj : IsAdjointable Y (edgeOf Y z 1 2))
    (hunit : IsUnitSquare hrows hcols (((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (triangleOf Y z 1 2 3))
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {K Ku : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (ψ : (⟨((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K⟩ :
      HoPoint ((isPinned_pinned hrows hcols).segal 1)) ≅ (idArr b).point)
    (φ : (⟨((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) Ku⟩ :
      HoPoint ((isPinned_pinned hrows hcols).segal 1)) ≅ (idArr a).point)
    (hK : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K =
      ((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V)
    (hKu : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) Ku =
      ((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U) :
    ∃ (L : levelPoint (pinned Y) 3) (f : a ⟶ b) (g : b ⟶ a) (adj : Bicategory.Adjunction f g)
      (i₀₁ : (⟨edgeOf (pinned Y) L 0 1⟩ : HoPoint ((isPinned_pinned hrows hcols).segal 1)) ≅
        g.point)
      (i₁₂ : (⟨edgeOf (pinned Y) L 1 2⟩ : HoPoint ((isPinned_pinned hrows hcols).segal 1)) ≅
        f.point)
      (i₂₃ : (⟨edgeOf (pinned Y) L 2 3⟩ : HoPoint ((isPinned_pinned hrows hcols).segal 1)) ≅
        g.point),
      mapPoint (pinnedι Y) L = z ∧
      (∃ e : edgeOf (pinned Y) L 0 2 =
          ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) K,
        bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide)
            i₀₁.hom i₁₂.hom ≫ adj.counit =
          eqToHom (congrArg HoPoint.mk e) ≫
            HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K rfl rfl ≫ ψ.hom) ∧
      (∃ e : ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) Ku =
          edgeOf (pinned Y) L 1 3,
        HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) Ku rfl rfl ≫ eqToHom (congrArg HoPoint.mk e) ≫
            bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide)
              i₁₂.hom i₂₃.hom = φ.hom ≫ adj.unit) ∧
      ∃ (P Q : levelPoint (pinned Y) 2)
        (A : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) P 0 1) (edgeOf (pinned Y) L 0 1))
        (B : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 2 3) (edgeOf (pinned Y) Q 1 2))
        (_ : IsIso A) (_ : IsIso B)
        (R : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) P 0 2) (edgeOf (pinned Y) Q 0 2))
        (eP : edgeOf (pinned Y) P 1 2 =
          ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) Ku)
        (eQ : edgeOf (pinned Y) Q 0 1 =
          ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K),
        mapPoint (pinnedι Y) P =
            ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U ∧
          mapPoint (pinnedι Y) Q =
            ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) V ∧
          pinnedImage A = (HoArrow.ofEdge U).map (Y.δ 2) ∧
          pinnedImage B = (HoArrow.ofEdge V).map (Y.δ 0) ∧
          pinnedImage R = HoArrow.ofEdge (rowAt (SimplexCategory.δ (1 : Fin 3)) T) ∧
          bracket (i := 0) (j := 1) (k := 2) (f := g) (g := idArr a) (by decide) (by decide)
              (A ≫ i₀₁.hom) (eqToHom (congrArg HoPoint.mk eP) ≫ φ.hom) ≫
            (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv =
          R ≫ bracket (i := 0) (j := 1) (k := 2) (f := idArr b) (g := g) (by decide) (by decide)
            (eqToHom (congrArg HoPoint.mk eQ) ≫ ψ.hom) (inv B ≫ i₂₃.hom) ∧
          ∃ (k l : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌) (Θ : ((pinned Y _⦋1⦌) _⦋2⦌) _⦋0⦌),
            imageAt (pinnedι Y) k = U ∧
            imageAt (pinnedι Y) l = V ∧
            imageAt (pinnedι Y) Θ = T ∧
            rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) k = P ∧
            rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) k =
              triangleOf (pinned Y) L 0 1 3 ∧
            rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) l =
              triangleOf (pinned Y) L 0 2 3 ∧
            rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) l = Q ∧
            faceAt (SimplexCategory.δ (0 : Fin 3)) k = Ku ∧
            faceAt (SimplexCategory.δ (2 : Fin 3)) l = K ∧
            rowAt (SimplexCategory.δ (2 : Fin 3)) Θ = faceAt (SimplexCategory.δ (1 : Fin 3)) k ∧
            rowAt (SimplexCategory.δ (0 : Fin 3)) Θ = faceAt (SimplexCategory.δ (1 : Fin 3)) l ∧
            HoPoint.arrow A = HoArrow.ofEdge (faceAt (SimplexCategory.δ (2 : Fin 3)) k) ∧
            HoPoint.arrow B = HoArrow.ofEdge (faceAt (SimplexCategory.δ (0 : Fin 3)) l) ∧
            HoPoint.arrow R = HoArrow.ofEdge (rowAt (SimplexCategory.δ (1 : Fin 3)) Θ) := by
  obtain ⟨L, k, l, Θ, rfl, rfl, hl, hk₁, hl₀, hkK, hlK, m₀, m₁, m₂, m₃, hΘ, hΘ₂, hΘ₀⟩ :=
    exists_pinned_slabs_of_squares hY₂ hU hV hK hKu hT₂ hT₀
  subst hl
  let hW := (isMarked_pinned hrows hcols).isPinned
  obtain ⟨hs, hs'⟩ := markOf_eq_of_cell (h := isMarked_pinned hrows hcols)
    (f := ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K)
    (g := (idArr b).edge) ψ.hom
  obtain ⟨ht, ht'⟩ := markOf_eq_of_cell (h := isMarked_pinned hrows hcols)
    (f := ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) Ku)
    (g := (idArr a).edge) φ.hom
  have hL : markAt (pinnedMark Y) L 0 = b.mark ∧ markAt (pinnedMark Y) L 1 = a.mark ∧
      markAt (pinnedMark Y) L 2 = b.mark ∧ markAt (pinnedMark Y) L 3 = a.mark :=
    ⟨m₀.trans (hs.trans (idArr b).start_eq), m₁.trans (ht.trans (idArr a).start_eq),
      m₂.trans (hs'.trans (idArr b).end_eq), m₃.trans (ht'.trans (idArr a).end_eq)⟩
  let P := ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) k
  let Q := ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) l
  obtain ⟨W₁, hW₁⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 2) (HoArrow.ofEdge k)
    (p := ⟨triangleOf (pinned Y) P 0 1 2⟩) (q := ⟨triangleOf (pinned Y) L 0 1 3⟩)
    (triangleOf_self _).symm hk₁
  obtain ⟨W₂, hW₂⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 2) (HoArrow.ofEdge l)
    (p := ⟨triangleOf (pinned Y) L 0 2 3⟩) (q := ⟨triangleOf (pinned Y) Q 0 1 2⟩)
    hl₀ (triangleOf_self _).symm
  have eP : edgeOf (pinned Y) P 1 2 =
      ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) Ku := by
    rw [← IsPinned.levelMap_δ_zero P (by decide : (0 : Fin 3) ≤ 1) (by decide), triangleOf_self,
      ← hkK]
    exact (edgeSource_map ((pinned Y).map (SimplexCategory.δ (0 : Fin 3)).op) k).symm
  have eQ : edgeOf (pinned Y) Q 0 1 =
      ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K := by
    rw [← IsPinned.levelMap_δ_two Q 0 1 2, triangleOf_self, ← hlK]
    exact (edgeTarget_map ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op) l).symm
  have e₀₂ : edgeOf (pinned Y) L 0 2 =
      ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) K := by
    rw [← IsPinned.levelMap_δ_two L 0 2 3, ← hl₀, ← hlK]
    exact (edgeSource_map ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op) l).symm
  have e₁₃ : ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) Ku =
      edgeOf (pinned Y) L 1 3 := by
    rw [← IsPinned.levelMap_δ_zero L (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 3),
      ← hk₁, ← hkK]
    exact edgeTarget_map ((pinned Y).map (SimplexCategory.δ (0 : Fin 3)).op) k
  let ψ' : hW.Cell (edgeOf (pinned Y) Q 0 1) (idArr b).edge :=
    eqToHom (congrArg HoPoint.mk eQ) ≫ ψ.hom
  let φ' : hW.Cell (edgeOf (pinned Y) P 1 2) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk eP) ≫ φ.hom
  have : IsIso ψ' := IsIso.comp_isIso' inferInstance (Iso.isIso_hom ψ)
  have : IsIso φ' := IsIso.comp_isIso' inferInstance (Iso.isIso_hom φ)
  let A := hW.face _ (IsPinned.levelMap_δ_two P 0 1 2) (IsPinned.levelMap_δ_two L 0 1 3) W₁
  let η₀ := hW.face _ (IsPinned.levelMap_δ_zero P (by decide) (by decide))
    (IsPinned.levelMap_δ_zero L (by decide) (by decide)) W₁
  let ε₀ := hW.face _ (IsPinned.levelMap_δ_two L 0 2 3) (IsPinned.levelMap_δ_two Q 0 1 2) W₂
  let B := hW.face _ (IsPinned.levelMap_δ_zero L (by decide) (by decide))
    (IsPinned.levelMap_δ_zero Q (by decide) (by decide)) W₂
  have : IsIso A := isIso_of_isIso_image hrows hcols A (by
    rw [pinnedImage_face hrows hcols, pinnedImage, hW₁, HoArrow.map_ofEdge]; exact hA)
  have : IsIso B := isIso_of_isIso_image hrows hcols B (by
    rw [pinnedImage_face hrows hcols, pinnedImage, hW₂, HoArrow.map_ofEdge]; exact hB)
  have hr : HoArrow.IsComposite ((HoArrow.ofEdge (imageAt (pinnedι Y) k)).map (Y.δ 1))
      ((HoArrow.ofEdge (imageAt (pinnedι Y) l)).map (Y.δ 1))
      (HoArrow.ofEdge (rowAt (SimplexCategory.δ (1 : Fin 3)) T)) := by
    rw [HoArrow.map_ofEdge, HoArrow.map_ofEdge]
    have := HoArrow.isComposite_of_triangle (X := Y _⦋1⦌) T
    exact (congrArg₂ (HoArrow.IsComposite · · _) (congrArg HoArrow.ofEdge hT₂)
      (congrArg HoArrow.ofEdge hT₀)).mp this
  have := isIso_paste_of_slabs hrows hcols hW₁ hW₂ hr hri
  obtain ⟨f, g, η, ε, i₀₁, i₁₂, i₂₃, hh, hi, hj, hzig, hη, hε⟩ :=
    exists_rightZigzag_of_paste hL A η₀ ε₀ B φ' ψ'
  have := hh
  have := hi
  have := hj
  -- the unit at the pins of the last triangle of the middle simplex
  have s₀₁ : edgeOf (pinned Y) (triangleOf (pinned Y) L 1 2 3) 0 1 = edgeOf (pinned Y) L 1 2 :=
    IsPinned.levelMap_levelMap (by decide) L
  have s₁₂ : edgeOf (pinned Y) (triangleOf (pinned Y) L 1 2 3) 1 2 = edgeOf (pinned Y) L 2 3 :=
    IsPinned.levelMap_levelMap (by decide) L
  have s₀₂ : edgeOf (pinned Y) (triangleOf (pinned Y) L 1 2 3) 0 2 = edgeOf (pinned Y) L 1 3 :=
    IsPinned.levelMap_levelMap (by decide) L
  have hη₀ : HoPoint.arrow η₀ = HoArrow.ofEdge Ku :=
    (IsPinned.arrow_face _ _ _ _ _).trans
      ((congrArg (HoArrow.map _) hW₁).trans ((HoArrow.map_ofEdge _ k).trans
        (congrArg HoArrow.ofEdge hkK)))
  obtain ⟨w, hw⟩ : ∃ w : hW.Cell (edgeOf (pinned Y) (edgeOf (pinned Y) P 1 2) 0 1)
      (edgeOf (pinned Y) (triangleOf (pinned Y) L 1 2 3) 0 2),
      w = eqToHom (congrArg HoPoint.mk (edgeOf_self _)) ≫ η₀ ≫
        eqToHom (congrArg HoPoint.mk s₀₂.symm) := ⟨_, rfl⟩
  let β₀ : hW.Cell (edgeOf (pinned Y) (triangleOf (pinned Y) L 1 2 3) 0 1) f.edge :=
    eqToHom (congrArg HoPoint.mk s₀₁) ≫ i₁₂
  let β₁ : hW.Cell (edgeOf (pinned Y) (triangleOf (pinned Y) L 1 2 3) 1 2) g.edge :=
    eqToHom (congrArg HoPoint.mk s₁₂) ≫ i₂₃
  let φ₀ : hW.Cell (edgeOf (pinned Y) (edgeOf (pinned Y) P 1 2) 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk (edgeOf_self _)) ≫ φ'
  have : IsIso β₀ := IsIso.comp_isIso' inferInstance hi
  have : IsIso β₁ := IsIso.comp_isIso' inferInstance hj
  have : IsIso φ₀ := IsIso.comp_isIso' inferInstance ‹IsIso φ'›
  have hwk : HoPoint.arrow w = HoArrow.ofEdge Ku := by
    rw [hw, HoPoint.arrow_eqToHom_comp_comp_eqToHom, hη₀]
  obtain ⟨adj, hadj'⟩ := hunit.exists_adjunction hrows hcols hY hc₁ hc₂
    (hadj.congr (congrArg SSet.π₀.mk
      (IsPinned.levelMap_levelMap (by decide) (mapPoint (pinnedι Y) L)).symm))
    (L := triangleOf (pinned Y) L 1 2 3) (P := edgeOf (pinned Y) P 1 2) (k := Ku)
    (IsPinned.mapPoint_triangleOf (pinnedι Y) L 1 2 3) hKu
    hwk β₀ β₁ φ₀
  have hbr : eqToHom (congrArg HoPoint.mk s₀₂.symm) ≫
      bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) β₀ β₁ =
      bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide) i₁₂ i₂₃ := by
    rw [bracket_triangleOf L (by decide) (by decide) s₀₁ s₁₂
      s₀₂, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hunit' : adj.unit = η := by
    refine (cancel_epi φ₀).1 (hadj'.symm.trans ?_)
    show w ≫ bracket _ _ β₀ β₁ = (_ ≫ φ') ≫ η
    rw [hw, Category.assoc, Category.assoc, hbr, hη]
    simp only [φ', Category.assoc]
  have hcounit : adj.counit = ε := counit_eq_of_rightZigzag adj (hunit' ▸ hzig)
  let R : hW.Cell (edgeOf (pinned Y) P 0 2) (edgeOf (pinned Y) Q 0 2) :=
    paste hW (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 3) (by decide)
        (by decide) (by decide) (by decide) A η₀ ≫
      paste hW (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2) (by decide)
        (by decide) (by decide) (by decide) ε₀ B
  have hzig' := bracket_comp_rightZigzag A η₀ ε₀ B φ' ψ' i₀₁ i₁₂ i₂₃ hη.symm hε
  rw [hzig] at hzig'
  have hR : pinnedImage R = HoArrow.ofEdge (rowAt (SimplexCategory.δ (1 : Fin 3)) T) := by
    dsimp only [R, A, η₀, ε₀, B, hW]
    rw [paste_eq_face _ W₁ rfl rfl, paste_eq_face _ W₂ rfl rfl]
    exact pinnedImage_comp_eq (hrows _) _ _ (by
      rw [pinnedImage_face hrows hcols, pinnedImage, hW₁, HoArrow.map_ofEdge]; rfl) (by
      rw [pinnedImage_face hrows hcols, pinnedImage, hW₂, HoArrow.map_ofEdge]; rfl) hr
  refine ⟨L, f, g, adj, asIso i₀₁, asIso i₁₂, asIso i₂₃, rfl, ⟨e₀₂, ?_⟩, ⟨e₁₃, ?_⟩,
    P, Q, A, B, ‹IsIso A›, ‹IsIso B›, R, eP, eQ, ?hP, ?hQ, ?hA, ?hB, hR, hzig',
    k, l, Θ, rfl, rfl, hΘ, rfl, hk₁, hl₀, rfl, hkK, hlK, hΘ₂, hΘ₀, ?hAk, ?hBl, ?hRΘ⟩
  case hP => exact (edgeSource_map ((pinnedι Y).app (op ⦋2⦌)) k).symm
  case hQ => exact (edgeTarget_map ((pinnedι Y).app (op ⦋2⦌)) l).symm
  case hA =>
    rw [pinnedImage_face hrows hcols, pinnedImage, hW₁, HoArrow.map_ofEdge]
    rfl
  case hB =>
    rw [pinnedImage_face hrows hcols, pinnedImage, hW₂, HoArrow.map_ofEdge]
    rfl
  case hAk =>
    exact (IsPinned.arrow_face _ _ _ _ _).trans
      ((congrArg (HoArrow.map _) hW₁).trans (HoArrow.map_ofEdge _ k))
  case hBl =>
    exact (IsPinned.arrow_face _ _ _ _ _).trans
      ((congrArg (HoArrow.map _) hW₂).trans (HoArrow.map_ofEdge _ l))
  case hRΘ =>
    dsimp only [R, A, η₀, ε₀, B]
    rw [paste_eq_face _ W₁ rfl rfl, paste_eq_face _ W₂ rfl rfl]
    refine (HoPoint.isComposite_arrow _ _).unique (hW.segal 1) ?_
    rw [IsPinned.arrow_face, IsPinned.arrow_face, hW₁, hW₂, HoArrow.map_ofEdge,
      HoArrow.map_ofEdge]
    have := HoArrow.isComposite_of_triangle (X := pinned Y _⦋1⦌) Θ
    exact (congrArg₂ (HoArrow.IsComposite · · _) (congrArg HoArrow.ofEdge hΘ₂)
      (congrArg HoArrow.ofEdge hΘ₀)).mp this
  · rw [hcounit, asIso_hom, asIso_hom, hε, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ ψ.hom) (HoPoint.arrow_injective ?_)
    rw [HoPoint.arrow_comp_eqToHom, HoPoint.arrow_eqToHom_comp, HoPoint.arrow_edgeHom,
      IsPinned.arrow_face, hW₂, HoArrow.map_ofEdge]
    exact congrArg HoArrow.ofEdge hlK
  · have hk' : HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) Ku rfl rfl =
        eqToHom (congrArg HoPoint.mk eP.symm) ≫ η₀ ≫
          eqToHom (congrArg HoPoint.mk e₁₃.symm) :=
      HoPoint.arrow_injective (by
        rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, HoPoint.arrow_edgeHom, hη₀])
    rw [hk', hunit', asIso_hom, asIso_hom, Category.assoc, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    refine (congrArg (eqToHom (congrArg HoPoint.mk eP.symm) ≫ ·) hη).trans ?_
    show _ ≫ (eqToHom (congrArg HoPoint.mk eP) ≫ φ.hom) ≫ η = φ.hom ≫ η
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Slabs

section Vertex

variable {Z : Local.Diagram 2}
  (y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌)
  (hF : Canon.IsInjectivelyFibrant Z) (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

include hF in
/-- **The two boxes of a pair over a unit corner.** With invertible regular boxes and long box
and a unit corner, a pinned square over that of the corner with an identity on its bottom and
one over the upper left box with an identity on its top are the unit and the counit of one
adjunction, whatever their pins, and the long box is its triangle identity. -/
theorem exists_unit_counit_of_unitCorner
    (hleft : (boxArrow y 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hright : (boxArrow y 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hlong : (boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hadj : IsAdjointable (diagramCells Z) (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 2
      (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    (hunit : IsUnitCorner (oldCorner (oldPart y)) hZ)
    {a b : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))}
    {K Ku : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (ψ : (⟨((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
        (op ⦋0⦌) K⟩ : HoPoint ((isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
          (isSegalSpace_cells_column hZ (1 : ℕ))).segal 1)) ≅ (idArr b).point)
    (φ : (⟨((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app
        (op ⦋0⦌) Ku⟩ : HoPoint ((isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
          (isSegalSpace_cells_column hZ (1 : ℕ))).segal 1)) ≅ (idArr a).point)
    (hK : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K =
      cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide)))
    (hKu : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) Ku =
      cornerBox (oldCorner (oldPart y))) :
    ∃ (L : levelPoint (pinned (diagramCells Z)) 3) (f : a ⟶ b) (g : b ⟶ a)
      (adj : Bicategory.Adjunction f g)
      (i₀₁ : (⟨edgeOf (pinned (diagramCells Z)) L 0 1⟩ :
        HoPoint ((isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
          (isSegalSpace_cells_column hZ (1 : ℕ))).segal 1)) ≅ g.point)
      (i₁₂ : (⟨edgeOf (pinned (diagramCells Z)) L 1 2⟩ :
        HoPoint ((isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
          (isSegalSpace_cells_column hZ (1 : ℕ))).segal 1)) ≅ f.point)
      (i₂₃ : (⟨edgeOf (pinned (diagramCells Z)) L 2 3⟩ :
        HoPoint ((isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
          (isSegalSpace_cells_column hZ (1 : ℕ))).segal 1)) ≅ g.point),
      mapPoint (pinnedι (diagramCells Z)) L = oldMiddle (oldPart y) ∧
      (∃ e : edgeOf (pinned (diagramCells Z)) L 0 2 =
          ((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) K,
        bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide)
            i₀₁.hom i₁₂.hom ≫ adj.counit =
          eqToHom (congrArg HoPoint.mk e) ≫
            HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K rfl rfl ≫ ψ.hom) ∧
      (∃ e : ((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
            Ku = edgeOf (pinned (diagramCells Z)) L 1 3,
        HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) Ku rfl rfl ≫ eqToHom (congrArg HoPoint.mk e) ≫
            bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide)
              i₁₂.hom i₂₃.hom = φ.hom ≫ adj.unit) ∧
      ∃ (P Q : levelPoint (pinned (diagramCells Z)) 2)
        (A : (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
          (isSegalSpace_cells_column hZ (1 : ℕ))).Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
            (edgeOf (pinned (diagramCells Z)) L 0 1))
        (B : (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
          (isSegalSpace_cells_column hZ (1 : ℕ))).Cell (edgeOf (pinned (diagramCells Z)) L 2 3)
            (edgeOf (pinned (diagramCells Z)) Q 1 2))
        (_ : IsIso A) (_ : IsIso B)
        (R : (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
          (isSegalSpace_cells_column hZ (1 : ℕ))).Cell (edgeOf (pinned (diagramCells Z)) P 0 2)
            (edgeOf (pinned (diagramCells Z)) Q 0 2))
        (eP : edgeOf (pinned (diagramCells Z)) P 1 2 =
          ((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) Ku)
        (eQ : edgeOf (pinned (diagramCells Z)) Q 0 1 =
          ((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K),
        mapPoint (pinnedι (diagramCells Z)) P =
            ((diagramCells Z _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)
              (oldLowerSlab (oldPart y)) ∧
          mapPoint (pinnedι (diagramCells Z)) Q =
            ((diagramCells Z _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
              (upperSlab y) ∧
          pinnedImage A = (HoArrow.ofEdge (oldLowerSlab (oldPart y))).map ((diagramCells Z).δ 2) ∧
          pinnedImage B = (HoArrow.ofEdge (upperSlab y)).map ((diagramCells Z).δ 0) ∧
          pinnedImage R = boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
            (pairFace_mem (by decide) (by decide)) ∧
          bracket (i := 0) (j := 1) (k := 2) (f := g) (g := idArr a) (by decide) (by decide)
              (A ≫ i₀₁.hom) (eqToHom (congrArg HoPoint.mk eP) ≫ φ.hom) ≫
            (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv =
          R ≫ bracket (i := 0) (j := 1) (k := 2) (f := idArr b) (g := g) (by decide) (by decide)
            (eqToHom (congrArg HoPoint.mk eQ) ≫ ψ.hom) (inv B ≫ i₂₃.hom) ∧
          ∃ (k l : ((pinned (diagramCells Z) _⦋2⦌) _⦋1⦌) _⦋0⦌)
            (Θ : ((pinned (diagramCells Z) _⦋1⦌) _⦋2⦌) _⦋0⦌),
            imageAt (pinnedι (diagramCells Z)) k = oldLowerSlab (oldPart y) ∧
            imageAt (pinnedι (diagramCells Z)) l = upperSlab y ∧
            imageAt (pinnedι (diagramCells Z)) Θ =
              cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (𝟙 ⦋2⦌)
              (pairFace_mem (by decide) (by decide)) ∧
            rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) k = P ∧
            rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) k =
              triangleOf (pinned (diagramCells Z)) L 0 1 3 ∧
            rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) l =
              triangleOf (pinned (diagramCells Z)) L 0 2 3 ∧
            rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) l = Q ∧
            faceAt (SimplexCategory.δ (0 : Fin 3)) k = Ku ∧
            faceAt (SimplexCategory.δ (2 : Fin 3)) l = K ∧
            rowAt (SimplexCategory.δ (2 : Fin 3)) Θ = faceAt (SimplexCategory.δ (1 : Fin 3)) k ∧
            rowAt (SimplexCategory.δ (0 : Fin 3)) Θ = faceAt (SimplexCategory.δ (1 : Fin 3)) l ∧
            HoPoint.arrow A = HoArrow.ofEdge (faceAt (SimplexCategory.δ (2 : Fin 3)) k) ∧
            HoPoint.arrow B = HoArrow.ofEdge (faceAt (SimplexCategory.δ (0 : Fin 3)) l) ∧
            HoPoint.arrow R = HoArrow.ofEdge (rowAt (SimplexCategory.δ (1 : Fin 3)) Θ) := by
  let hrows := isSegalSpace_cells_row hZ (1 : ℕ)
  let hcols := isSegalSpace_cells_column hZ (1 : ℕ)
  -- the two slabs
  have hU := edgeTarget_oldLowerSlab (oldPart y)
  have hV : ((diagramCells Z _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)
      (upperSlab y) = triangleOf (diagramCells Z) (oldMiddle (oldPart y)) 0 2 3 :=
    ((map_snd_cellValue y (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))
    (h' := pairFace_mem (by decide) (by decide))).trans (cellValue_congr y
      (h' := pairFace_mem (by decide) (by decide)) rfl (by decide))).trans
        (triangleOf_cellValue y (i₀ := 0) (i₁ := 2) (i₂ := 3) (by decide) (by decide)
          (hm' := pairFace_mem (by decide) (by decide))).symm
  have hA : ((HoArrow.ofEdge (oldLowerSlab (oldPart y))).map ((diagramCells Z).δ 2)).IsIso :=
    Eq.mpr (congrArg HoArrow.IsIso (map_ofEdge_cellValue y (SimplexCategory.δ (2 : Fin 3))
      (i := 0) (j := 1) (hij := by decide) (hm' := pairFace_mem (by decide) (by decide))
      (by decide))) hleft
  have hB : ((HoArrow.ofEdge (upperSlab y)).map ((diagramCells Z).δ 0)).IsIso :=
    Eq.mpr (congrArg HoArrow.IsIso (map_ofEdge_cellValue y (SimplexCategory.δ (0 : Fin 3))
      (i := 2) (j := 3) (hij := by decide) (hm' := pairFace_mem (by decide) (by decide))
      (by decide))) hright
  let G := cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (𝟙 ⦋2⦌)
    (pairFace_mem (by decide) (by decide))
  have hlong' : (HoArrow.ofEdge (rowAt (SimplexCategory.δ (1 : Fin 3)) G)).IsIso :=
    Eq.mpr (congrArg (fun t => (HoArrow.ofEdge t).IsIso) ((map_snd_cellValue y _
      (h' := pairFace_mem (by decide) (by decide))).trans (cellValue_congr y rfl
        (Category.comp_id _)))) hlong
  have side : ∀ {α : ⦋2⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {hm} {hm'},
      SimplexCategory.δ (1 : Fin 3) ≫ α = SimplexCategory.mkOfLe (n := 3) 0 3 (by decide) →
      rowAt β G = faceAt (SimplexCategory.δ (1 : Fin 3)) (cellValue y α β hm) :=
    fun {α β hm hm'} e =>
    ((map_snd_cellValue y β (h' := (Category.comp_id β).symm ▸ hm')).trans
      (cellValue_congr y rfl (Category.comp_id β) (h' := hm'))).trans
        ((map_fst_cellValue y _ (h := hm) (h' := e.symm ▸ hm')).trans
          (cellValue_congr y e rfl)).symm
  obtain ⟨L, f, g, adj, i₀₁, i₁₂, i₂₃, hL, he, he', P, Q, A, B, hA', hB', R, eP, eQ, hP, hQ,
      hAi, hBi, hR, rest⟩ := exists_adjunction_of_slabs_of_unitSquare hrows hcols
    (fun _ => rlp_map_column hF hZ _ (Function.injective_of_subsingleton (α := Fin 1) _))
    (fun j => rlp_map_column hF hZ _ Fin.succAbove_right_injective)
    (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌))
    (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋2⦌)) hU hV hA hB
    (side (hm' := pairFace_mem (by decide) (by decide)) (by decide))
    (side (hm' := pairFace_mem (by decide) (by decide)) (by decide)) hlong'
    (hadj.congr (congrArg SSet.π₀.mk ((map_fst_cellValue y _
      (h' := pairFace_mem (by decide) (by decide))).trans
        (cellValue_congr y (by decide) rfl)).symm))
    (by rw [oldLowerSlab_right, triangleOf_oldMiddle]; exact hunit) ψ φ
    (hK.trans ((map_fst_cellValue y (SimplexCategory.δ (2 : Fin 3))
      (h' := pairFace_mem (by decide) (by decide))).trans (cellValue_congr y
        (h' := pairFace_mem (by decide) (by decide)) (by decide) rfl)).symm)
    (hKu.trans (oldLowerSlab_right _).symm)
  exact ⟨L, f, g, adj, i₀₁, i₁₂, i₂₃, hL, he, he', P, Q, A, B, hA', hB', R, eP, eQ, hP, hQ,
    hAi, hBi, hR.trans (congrArg HoArrow.ofEdge ((map_snd_cellValue y _
      (h' := pairFace_mem (by decide) (by decide))).trans (cellValue_congr y rfl
        (Category.comp_id _)))), rest⟩

end Vertex

end FusionFieldTheory.Extension
