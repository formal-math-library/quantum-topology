/-
Induction over invertible 1-morphisms of the cells of a complete space.
-/
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ArrowClass
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.Proofs.Adjoints.PinnedInclusion
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetTransfer
import Canon.FusionFieldTheory.Proofs.RotationSphere.PinnedConnection
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Induction over invertible 1-morphisms

An invertible 1-morphism of the cells of a complete space is a composite of edges over idle ones
with one constant pin, up to isomorphism, and such an edge is the end of an edge of the cells of
the levelwise paths whose start is idle. So a property of 1-morphisms holds of all invertible ones
when it passes to isomorphic ones, identities, composites and inverses and, at edges of the cells
of paths, from the start to the end.

## Main definitions

* `FusionFieldTheory.RotationSphere.pathEnd`: an end of the paths.

## Main results

* `FusionFieldTheory.RotationSphere.invertible_induction`: **the induction.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart
  CobordismGeneral.Algebras FusionFieldTheory.Dualizable
open SSet.modelCategoryQuillen
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.RotationSphere

section Idle

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {a b c : MarkedBicat (isMarked_pinned hrows hcols)}

/-- The marks of the vertices of a 1-morphism. -/
theorem markOf_vertex (f : a ⟶ b) (v : Fin 2) :
    markOf (pinnedMark Y) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) f.edge) =
      ![a.mark, b.mark] v := by
  fin_cases v
  · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark Y) (levelMap θ f.edge))
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2))).trans
        f.start_eq
  · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark Y) (levelMap θ f.edge))
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2))).trans
        f.end_eq

/-- A pinned edge between two vertices over an idle edge, as a 1-morphism. -/
theorem exists_idleArr (x : levelPoint Y 0) (P Q : levelPoint (pinned Y) 0)
    (hP : mapPoint (pinnedι Y) P = x) (hQ : mapPoint (pinnedι Y) Q = x)
    (hPa : markOf (pinnedMark Y) P = a.mark) (hQb : markOf (pinnedMark Y) Q = b.mark) :
    ∃ f : a ⟶ b, mapPoint (pinnedι Y) f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x ∧
      ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) f.edge = ![P, Q] v := by
  obtain ⟨s, hs, hv⟩ := exists_pinned_point (levelMap (SimplexCategory.σ (0 : Fin 1)) x) ![P, Q]
    fun v => by
      refine Eq.trans ?_ (levelMap_const_levelMap_σ x v).symm
      fin_cases v
      exacts [hP, hQ]
  exact ⟨⟨s, (congrArg (markOf _) ((congrArg (fun θ => levelMap θ s) (by decide)).trans
      (hv 0))).trans hPa, (congrArg (markOf _) ((congrArg (fun θ => levelMap θ s)
      (by decide)).trans (hv 1))).trans hQb⟩, hs, hv⟩

/-- Edges over one idle edge compose by their outer vertices. -/
theorem nonempty_iso_comp_of_idle (x : levelPoint Y 0) (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c)
    (hf : mapPoint (pinnedι Y) f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x)
    (hg : mapPoint (pinnedι Y) g.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x)
    (hk : mapPoint (pinnedι Y) k.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x)
    {u : Fin 3 → levelPoint (pinned Y) 0}
    (hfu : ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) f.edge = u (![0, 1] v))
    (hgu : ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g.edge = u (![1, 2] v))
    (hku : ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) k.edge = u (![0, 2] v)) :
    Nonempty (k ≅ f ≫ g) := by
  have hvx : ∀ {p q : MarkedBicat (isMarked_pinned hrows hcols)} (e : p ⟶ q) (v : Fin 2),
      mapPoint (pinnedι Y) e.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x →
      mapPoint (pinnedι Y) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) e.edge) = x :=
    fun e v he => (levelMap_mapPoint _ _ _).symm.trans
      ((congrArg (levelMap _) he).trans (levelMap_const_levelMap_σ x v))
  obtain ⟨T, hT, hTv⟩ := exists_pinned_point (levelMap (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) x) u
    fun i => by
      refine Eq.trans ?_ ((IsPinned.levelMap_levelMap
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) x).trans (levelMap_const_self x)).symm
      fin_cases i
      exacts [(congrArg _ (hfu 0)).symm.trans (hvx f 0 hf),
        (congrArg _ (hfu 1)).symm.trans (hvx f 1 hf), (congrArg _ (hgu 1)).symm.trans (hvx g 1 hg)]
  have e01 : edgeOf (pinned Y) T 0 1 = f.edge :=
    edgeOf_eq_of_degenerate hT (by decide) hf fun v => (hTv _).trans (hfu v).symm
  have e12 : edgeOf (pinned Y) T 1 2 = g.edge :=
    edgeOf_eq_of_degenerate hT (by decide) hg fun v => (hTv _).trans (hgu v).symm
  have e02 : edgeOf (pinned Y) T 0 2 = k.edge :=
    edgeOf_eq_of_degenerate hT (by decide) hk fun v => (hTv _).trans (hku v).symm
  let α : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) T 0 1) f.edge :=
    eqToHom (congrArg HoPoint.mk e01)
  let β : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) T 1 2) g.edge :=
    eqToHom (congrArg HoPoint.mk e12)
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2)) α β
  exact ⟨isoOfCell (eqToIso (congrArg HoPoint.mk e02).symm ≪≫
    asIso (bracket (i := 0) (j := 1) (k := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      α β))⟩

/-- **An invertible 1-morphism lies over an edge in the component of an idle one** when the rows
and the column of edges are complete. -/
theorem exists_π₀_eq_σ_of_isInvertible (hc : ∀ m, IsCompleteSegalSpace (Y.obj m))
    (hcol : IsCompleteSegalSpace (Y ⋙ (evaluation _ _).obj (op ⦋0⦌)))
    {f : a ⟶ b} (hf : IsInvertible f) :
    ∃ x : levelPoint Y 0, SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x) := by
  let h := isMarked_pinned hrows hcols
  obtain ⟨g, ⟨u⟩, ⟨v⟩⟩ := hf
  have hcls : IsIso (pinnedClass f) := ⟨pinnedClass g,
    by rw [← pinnedClass_comp hc, ← pinnedClass_congr hc u, pinnedClass_id],
    by rw [← pinnedClass_comp hc, pinnedClass_congr hc v, pinnedClass_id]⟩
  let m₀ := markPath h (pinPoint a.mark) (edgeSource (pinnedColumn Y) f.edge)
    ((markOf_pinPoint _).trans (markOf_edgeSource_eq f).1.symm)
  let m₁ := markPath h (edgeTarget (pinnedColumn Y) f.edge) (pinPoint b.mark)
    ((markOf_edgeSource_eq f).2.trans (markOf_pinPoint _).symm)
  let e := HoPoint.edgeHom (Z := pinnedColumn Y)
    (p := columnPoint h (edgeSource (pinnedColumn Y) f.edge))
    (q := columnPoint h (edgeTarget (pinnedColumn Y) f.edge)) f.edge rfl rfl
  have : IsIso m₀ := (isPath_markPath h _ _ _).isIso
  have : IsIso m₁ := (isPath_markPath h _ _ _).isIso
  have : IsIso (m₀ ≫ e ≫ m₁) := hcls
  have := IsIso.of_isIso_comp_left m₀ (e ≫ m₁)
  have he : IsIso e := IsIso.of_isIso_comp_right e m₁
  let ι₀ : pinnedColumn Y ⟶ Y ⋙ (evaluation _ _).obj (op ⦋0⦌) :=
    Functor.whiskerRight (pinnedι Y) _
  have hi := (HoPoint.isIso_iff ((HoPoint.map (hZ := h.column (op ⦋0⦌))
    (hZ' := hcol.1) ι₀).map e)).1 inferInstance
  rw [HoPoint.arrow_map, HoPoint.arrow_edgeHom, HoArrow.map_ofEdge, HoArrow.isIso_ofEdge_iff] at hi
  have hmem : mapPoint (pinnedι Y) f.edge ∈
      (invSpace (Y ⋙ (evaluation _ _).obj (op ⦋0⦌))).obj (op ⦋0⦌) := fun i => by
    rwa [show SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id_apply]
  obtain ⟨q, hq⟩ := hcol.2.bijective_mapπ₀.2 (SSet.π₀.mk ⟨_, hmem⟩)
  obtain ⟨x, rfl⟩ := q.mk_surjective
  rw [SSet.mapπ₀_mk] at hq
  refine ⟨x, ((SSet.mapπ₀_mk (invSpace _).ι _).symm.trans
    ((congrArg (SSet.mapπ₀ (invSpace _).ι) hq.symm).trans (SSet.mapπ₀_mk _ _))).trans ?_⟩
  rfl

end Idle

section Cells

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)

include hX in
/-- The levelwise paths of a complete space are one. -/
theorem isCompleteNFoldSegal_pathUple : IsCompleteNFoldSegal (pathUple X) :=
  have hK : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.2.1 K.unop
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence (pathUple.ev X 0)
    (fun _ => isWeakEquivalence_pathSpace_ev _ 0) (fun K =>
      have := hK K
      kanComplex_pathSpace _) hK).2 hX

include hX in
/-- The rows of the cells of degree one of a complete space are complete. -/
theorem isCompleteSegalSpace_cells_one_row (a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((X.cells 1).obj a) :=
  CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 ⟨1, by omega⟩) a

include hX in
/-- The column of edges of degree one of a complete space is complete. -/
theorem isCompleteSegalSpace_cells_one_column :
    IsCompleteSegalSpace (X.cells 1 ⋙ (evaluation _ _).obj (op ⦋0⦌)) := by
  have h : IsCompleteSegalSpace
      ((Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 1 (n + 2)).op ⋙ X) := by
    rw [sectL_comp_cellIndexFunctor one_pos (by omega) ⦋0⦌]
    have := hX.2.2 ⟨0, by omega⟩ ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))
    rwa [show zeroAfter (⟨0, by omega⟩ : Fin (n + 2)) ((cellIndexFunctor 1 (n + 2)).obj
        (⦋0⦌, ⦋0⦌)) = (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) from funext fun i => by
      simp only [zeroAfter, cellIndexFunctor, Functor.pi'_obj, Fin.lt_def]
      split_ifs <;> first | rfl | omega] at this
  exact h

/-- The map of marked spaces of an end of the paths. -/
def pathEnd (i : Fin 2) :
    MarkMap (isMarked_cells (isCompleteNFoldSegal_pathUple hX)) (isMarked_cells hX) :=
  pinnedMarkMap (cellsMap 1 (pathUple.ev X i))
    (fun a => (isCompleteNFoldSegal_pathUple hX).1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => (isCompleteNFoldSegal_pathUple hX).1.1.isSegalSpace_cells_column one_pos
      (by omega) b)
    (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)

/-- An end of a constant path is the point. -/
theorem mapPoint_pathEnd_const (i : Fin 2) (x : levelPoint (X.cells 1) 0) :
    mapPoint (cellsMap 1 (pathUple.ev X i)) (mapPoint (cellsMap 1 (pathUple.const X)) x) = x :=
  congrArg (fun k => k.app (op ⦋0⦌) x) (pathSpace.const_ev _ i)

include hX in
/-- The rows of pinned cells are complete. -/
theorem isCompleteSegalSpace_pinned_cells :
    IsCompleteSegalSpace ((pinned (X.cells 1)) _⦋1⦌) :=
  isCompleteSegalSpace_pinned_row (isCompleteSegalSpace_cells_one_row hX) _

end Cells

section Induction

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {motive : ∀ {a b : MarkedBicat (isMarked_cells hX)}, (a ⟶ b) → Prop}
  (of_iso : ∀ {a b : MarkedBicat (isMarked_cells hX)} {i j : a ⟶ b}, motive i → (i ≅ j) → motive j)
  (id : ∀ a : MarkedBicat (isMarked_cells hX), motive (𝟙 a))
  (comp : ∀ {a b c : MarkedBicat (isMarked_cells hX)} {i : a ⟶ b} {j : b ⟶ c},
    motive i → motive j → motive (i ≫ j))
  (inverse : ∀ {a b : MarkedBicat (isMarked_cells hX)} {i : a ⟶ b} {j : b ⟶ a},
    motive i → (i ≫ j ≅ 𝟙 a) → (j ≫ i ≅ 𝟙 b) → motive j)
  (paths : ∀ {a b : MarkedBicat (isMarked_cells (isCompleteNFoldSegal_pathUple hX))} (e : a ⟶ b),
    motive ((pathEnd hX 0).mapHom e) → motive ((pathEnd hX 1).mapHom e))

/-- A property of 1-morphisms only depends on the edge. -/
theorem induction_of_edge_eq {a b a' b' : MarkedBicat (isMarked_cells hX)} {f : a ⟶ b} {g : a' ⟶ b'}
    (hfg : f.edge = g.edge) (hf : motive f) : motive g := by
  have hr := fun a => hX.1.1.isSegalSpace_cells_row (j := 1) (by omega) a
  have hc := fun b => hX.1.1.isSegalSpace_cells_column (j := 1) one_pos (by omega) b
  have hv : ∀ v, ![a.mark, b.mark] v = ![a'.mark, b'.mark] v := fun v =>
    (markOf_vertex (hrows := hr) (hcols := hc) (a := a) (b := b) f v).symm.trans
      ((congrArg (fun t => markOf (pinnedMark _) (levelMap _ t)) hfg).trans
        (markOf_vertex (hrows := hr) (hcols := hc) (a := a') (b := b') g v))
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : a = a' := hv 0
  obtain rfl : b = b' := hv 1
  obtain rfl : f = g := MarkedArr.ext' hfg
  exact hf

include of_iso id in
/-- The property holds of degenerate pinned edges, whatever their marks are called. -/
theorem induction_of_degenerate {a b : MarkedBicat (isMarked_cells hX)} (f : a ⟶ b)
    (p : levelPoint (pinned (X.cells 1)) 0)
    (hf : f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) p) : motive f := by
  have hv : ∀ v, markOf (pinnedMark _) p = ![a.mark, b.mark] v := fun v =>
    (congrArg (markOf _) (((congrArg (levelMap _) hf).trans
      (levelMap_const_levelMap_σ p v)).symm)).trans
        (markOf_vertex (hrows := fun a => hX.1.1.isSegalSpace_cells_row (j := 1) (by omega) a)
          (hcols := fun b => hX.1.1.isSegalSpace_cells_column (j := 1) one_pos (by omega) b)
          (a := a) (b := b) f v)
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain rfl : a = b := (hv 0).symm.trans (hv 1)
  obtain ⟨e⟩ := nonempty_iso_id_of_eq_degenerate
    (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) f p hf
  exact of_iso (id _) e.symm

include of_iso id paths in
/-- The property holds of an edge over an idle one with a constant pin at the start. -/
theorem induction_of_pinPoint {a b : MarkedBicat (isMarked_cells hX)} (f : a ⟶ b)
    (x : levelPoint (X.cells 1) 0)
    (hf : mapPoint (pinnedι _) f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x)
    (h₀ : levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) f.edge = pinPoint x) :
    motive f := by
  have hr := fun a => hX.1.1.isSegalSpace_cells_row (j := 1) (by omega) a
  have hc := fun b => hX.1.1.isSegalSpace_cells_column (j := 1) one_pos (by omega) b
  let P := levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) f.edge
  have hP : mapPoint (pinnedι (X.cells 1)) P = x :=
    (levelMap_mapPoint _ _ _).symm.trans
      ((congrArg (levelMap _) hf).trans (levelMap_const_levelMap_σ x 1))
  obtain ⟨Q, hQ, hQ₀, hQ₁⟩ := exists_connectionPin X P
  rw [hP] at hQ hQ₀
  let y := mapPoint (cellsMap 1 (pathUple.const X)) x
  have hy := fun k => mapPoint_pathEnd_const (X := X) k x
  obtain ⟨e, he, hev⟩ := exists_idleArr
    (hrows := fun a => (isCompleteNFoldSegal_pathUple hX).1.1.isSegalSpace_cells_row (by omega) a)
    (hcols := fun b => (isCompleteNFoldSegal_pathUple hX).1.1.isSegalSpace_cells_column one_pos
      (by omega) b)
    (a := ⟨y⟩) (b := ⟨markOf (pinnedMark _) Q⟩) y (pinPoint y) Q
    (mapPoint_pinnedι_pinPoint y) hQ (markOf_pinPoint y) rfl
  have hι : ∀ k : Fin 2, mapPoint (pinnedι (X.cells 1)) ((pathEnd hX k).mapHom e).edge =
      levelMap (SimplexCategory.σ (0 : Fin 1)) x := fun k =>
    (congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e.edge)
      (pinnedMap_comp_pinnedι (cellsMap 1 (pathUple.ev X k)))).trans
        ((congrArg (mapPoint (cellsMap 1 (pathUple.ev X k))) he).trans
          ((levelMap_mapPoint _ _ y).symm.trans (congrArg (levelMap _) (hy k))))
  have hv : ∀ (k : Fin 2) (v : Fin 2), levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
      ((pathEnd hX k).mapHom e).edge =
        mapPoint (pinnedMap (cellsMap 1 (pathUple.ev X k))) (![pinPoint y, Q] v) := fun k v =>
    (levelMap_mapPoint _ _ _).trans (congrArg _ (hev v))
  have hpin : ∀ k, mapPoint (pinnedMap (cellsMap 1 (pathUple.ev X k))) (pinPoint y) =
      pinPoint x := fun k =>
    (mapPoint_pinnedMap_pinPoint _ _).trans (congrArg pinPoint (hy k))
  refine induction_of_edge_eq hX (motive := motive) ?_
    (paths e (induction_of_degenerate hX of_iso id ((pathEnd hX 0).mapHom e) (pinPoint x) ?_))
  · refine pinned_point_ext ((hι 1).trans hf.symm) fun v => (hv 1 v).trans ?_
    fin_cases v
    exacts [(hpin 1).trans h₀.symm, hQ₁]
  · refine pinned_point_ext ((hι 0).trans (((congrArg (levelMap _)
      (mapPoint_pinnedι_pinPoint x).symm)).trans (levelMap_mapPoint _ _ _))) fun v =>
        (hv 0 v).trans ?_
    refine Eq.trans ?_ (levelMap_const_levelMap_σ (pinPoint x) v).symm
    fin_cases v
    exacts [hpin 0, hQ₀]

include of_iso id comp inverse paths in
/-- **The induction.** The property holds of all invertible 1-morphisms. -/
theorem invertible_induction {a b : MarkedBicat (isMarked_cells hX)} {i : a ⟶ b}
    (hi : IsInvertible i) : motive i := by
  let Y := X.cells 1
  have hr := fun a => hX.1.1.isSegalSpace_cells_row (j := 1) (by omega) a
  have hc := fun b => hX.1.1.isSegalSpace_cells_column (j := 1) one_pos (by omega) b
  obtain ⟨x, hx⟩ := exists_π₀_eq_σ_of_isInvertible (hrows := hr) (hcols := hc)
    (isCompleteSegalSpace_cells_one_row hX) (isCompleteSegalSpace_cells_one_column hX) hi
  have := (hr (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  have : HomotopicalAlgebra.Fibration (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) :=
    fibration_pinnedι_app hr _ _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hx
  obtain ⟨γ', hγ'₁, hγ'⟩ := Canon.exists_lift_edge (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌))
    i.edge 1 γ.edge γ.src_eq
  let t : levelPoint (pinned Y) 1 := ((pinned Y _⦋1⦌) _⦋0⦌).δ 0 γ'
  have hti : SSet.π₀.mk t = SSet.π₀.mk i.edge :=
    (SSet.π₀.sound (SSet.Edge.mk γ' hγ'₁ rfl)).symm
  have ht : mapPoint (pinnedι Y) t = levelMap (SimplexCategory.σ (0 : Fin 1)) x :=
    (SSet.δ_naturality_apply _ 0 γ').trans (hγ' ▸ γ.tgt_eq)
  obtain ⟨e⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := (isMarked_cells hX).isPinned.segal 1)
    (p := ⟨t⟩) (q := i.point) hti
  let i' : a ⟶ b := ⟨t, (markOf_eq_of_cell (h := isMarked_cells hX) e.hom).1.trans i.start_eq,
    (markOf_eq_of_cell (h := isMarked_cells hX) e.hom).2.trans i.end_eq⟩
  refine of_iso ?_ (isoOfCell (f := i') (g := i) e)
  let P := fun v : Fin 2 => levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) t
  have hP : ∀ v, mapPoint (pinnedι Y) (P v) = x := fun v =>
    (levelMap_mapPoint _ _ _).symm.trans
      ((congrArg (levelMap _) ht).trans (levelMap_const_levelMap_σ x v))
  let X₀ : MarkedBicat (isMarked_cells hX) := ⟨x⟩
  have hx₀ := mapPoint_pinnedι_pinPoint (Y := Y) x
  have hm₀ : markOf (pinnedMark Y) (pinPoint x) = X₀.mark := markOf_pinPoint x
  have hmi := markOf_vertex (hrows := hr) (hcols := hc) i'
  obtain ⟨l, hl, hlv⟩ := exists_idleArr (hrows := hr) (hcols := hc) x _ _ (hP 0) hx₀ (hmi 0) hm₀
  obtain ⟨g, hg, hgv⟩ := exists_idleArr (hrows := hr) (hcols := hc) x _ _ hx₀ (hP 0) hm₀ (hmi 0)
  obtain ⟨r, hr', hrv⟩ := exists_idleArr (hrows := hr) (hcols := hc) x _ _ hx₀ (hP 1) hm₀ (hmi 1)
  obtain ⟨da, hda, hdav⟩ := exists_idleArr (hrows := hr) (hcols := hc) x _ _ (hP 0) (hP 0) (hmi 0)
    (hmi 0)
  obtain ⟨dx, hdx, hdxv⟩ := exists_idleArr (hrows := hr) (hcols := hc) x _ _ hx₀ hx₀ hm₀ hm₀
  have hdeg : ∀ {p : MarkedBicat (isMarked_cells hX)} (k : p ⟶ p) (w : levelPoint (pinned Y) 0),
      mapPoint (pinnedι Y) k.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x →
      mapPoint (pinnedι Y) w = x →
      (∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) k.edge = w) → Nonempty (k ≅ 𝟙 p) :=
    fun k w hk hw hkv => nonempty_iso_id_of_eq_degenerate hr hc k w (pinned_point_ext
      (hk.trans ((congrArg (levelMap _) hw.symm).trans (levelMap_mapPoint _ _ _))) fun v =>
        (hkv v).trans (levelMap_const_levelMap_σ w v).symm)
  obtain ⟨ea⟩ := hdeg da (P 0) hda (hP 0) fun v => (hdav v).trans (by fin_cases v <;> rfl)
  obtain ⟨ex⟩ := hdeg dx (pinPoint x) hdx hx₀ fun v => (hdxv v).trans (by fin_cases v <;> rfl)
  obtain ⟨c₁⟩ := nonempty_iso_comp_of_idle (hrows := hr) (hcols := hc) x
    g l dx hg hl hdx (u := ![pinPoint x, P 0, pinPoint x])
    (fun v => (hgv v).trans (by fin_cases v <;> rfl))
    (fun v => (hlv v).trans (by fin_cases v <;> rfl))
    (fun v => (hdxv v).trans (by fin_cases v <;> rfl))
  obtain ⟨c₂⟩ := nonempty_iso_comp_of_idle (hrows := hr) (hcols := hc) x
    l g da hl hg hda (u := ![P 0, pinPoint x, P 0])
    (fun v => (hlv v).trans (by fin_cases v <;> rfl))
    (fun v => (hgv v).trans (by fin_cases v <;> rfl))
    (fun v => (hdav v).trans (by fin_cases v <;> rfl))
  obtain ⟨c₃⟩ := nonempty_iso_comp_of_idle (hrows := hr) (hcols := hc) x
    l r i' hl hr' ht (u := ![P 0, pinPoint x, P 1])
    (fun v => (hlv v).trans (by fin_cases v <;> rfl))
    (fun v => (hrv v).trans (by fin_cases v <;> rfl))
    (fun v => by fin_cases v <;> rfl)
  have hl' : motive l :=
    inverse (induction_of_pinPoint hX of_iso id paths g x hg (hgv 0)) (c₁.symm ≪≫ ex)
        (c₂.symm ≪≫ ea)
  exact of_iso (comp hl' (induction_of_pinPoint hX of_iso id paths r x hr' (hrv 0))) c₃.symm

end Induction

end FusionFieldTheory.RotationSphere
