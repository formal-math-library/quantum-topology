import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CurveMap
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowDuality
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex

/-!
# Theories of regular bordisms over one level read their slices

Over one level of the last time the slices are natural in the index, so a map out of the bordisms
without critical points is joined there, naturally, to a theory of coloured curves at the slices.

## Main results

* `CobordismLow.Slices.map_curveSlice`: slices are natural over one level of the last time.
* `CobordismLow.Slices.exists_curveEdges`: the theory of curves and the joining edges.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Canon.Bordism
open CobordismLow.DimensionTwo

noncomputable section

namespace CobordismLow.Slices

/-- Maps out of an index with one level of the last time are known on the other levels. -/
theorem hom_ext_forgetLast {d d' : Local.Index 2} (hd : (d.2.unop 1).len = 0) {u v : d ⟶ d'}
    (h : forgetLast.map u = forgetLast.map v) : u = v := by
  refine Prod.ext (congrArg Prod.fst h :) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  match i with
  | 0 => exact congrFun (congrArg (fun f : forgetLast.obj d ⟶ forgetLast.obj d' ↦ f.2.unop) h) 0
  | 1 =>
    have : Subsingleton (d'.2.unop 1 ⟶ d.2.unop 1) := by
      rw [show d.2.unop 1 = ⦋0⦌ from SimplexCategory.ext hd]
      exact ⟨fun _ _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _⟩
    exact Subsingleton.elim _ _

/-- Slices commute with the maps of indices with one level of the last time. -/
theorem map_ofRegular {d d' : Local.Index 2} (u : d ⟶ d') (hd : (d.2.unop 1).len = 0) :
    (regularSub (framingStructure 2)).toDiagram.map u ≫ ofRegular d' =
      ofRegular d ≫ (Opens.fieldBord (colouredFrameType Directions)).map (forgetLast.map u) := by
  have hl : ∀ {e : ℕ}, e = 0 → ∀ i : Fin (e + 1), i = 0 := by rintro e rfl i; omega
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let σ : StructuredFamily (framingStructure 2) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop := x.1
  refine Eq.trans ?_ (Opens.fieldBord_map_apply (forgetLast.map u) (slice σ x.2)).symm
  refine Eq.trans ?_ (slice_reindex_of_middle σ x.2 (Bridge.toCanonGamma.map u.1).toFun
    (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 L.unop) fun s ↦ ?_).symm
  · have key : ∀ (τ : StructuredFamily (framingStructure 2) (Bridge.toCanonGamma.obj d'.1).card
        (fun i ↦ (d'.2.unop i).len) L.unop) (h : IsRegular τ.family) (τ' : _) (h' : _),
        τ = τ' → slice τ h = slice τ' h' := by
      rintro τ h _ h' rfl
      rfl
    exact key _ _ _ _ (Opens.gammaSpace_map_apply u x.1)
  · exact congrArg₂ (fun i j ↦
      ((σ.family.intervals 1).lo i (Canon.TopologicalSimplex.map (𝟙 _) s) +
      (σ.family.intervals 1).hi j (Canon.TopologicalSimplex.map (𝟙 _) s)) / 2)
      ((hl hd _).trans (hl hd _).symm) ((hl hd _).trans (hl hd _).symm)

/-- The slices of the bordisms without critical points are natural there. -/
theorem map_curveSlice {d d' : Local.Index 2} (u : d ⟶ d') (hd : (d.2.unop 1).len = 0) :
    Generation.noCriticalSub.toDiagram.map u ≫ curveSlice d' =
      curveSlice d ≫ (Opens.fieldBord (colouredFrameType Directions)).map (forgetLast.map u) := by
  rw [curveSlice, curveSlice, NatTrans.naturality_assoc, NatTrans.naturality_assoc,
    map_ofRegular u hd]
  simp only [Category.assoc]

/-- The index of cells with the zero appended again. -/
def cellAppend (m a : ℕ) :
    Local.Index.mk m (DualPart.cellIndex a 0) ⟶ appendLast.obj (DimensionOne.Index.mk m a) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ match i with
    | 0 => 𝟙 ⦋a⦌
    | 1 => 𝟙 ⦋0⦌)

variable {Z : Local.Diagram 2}

/-- **Maps out of bordisms without critical points read slices:** over one level of the last time
their values are joined, naturally in the index, to the values of a theory of coloured curves. -/
theorem exists_curveEdges (hF : Canon.IsInjectivelyFibrant Z)
    (θ : Generation.noCriticalSub.toDiagram ⟶ Z) :
    ∃ (X : colouredFields Directions ⟶ Z)
      (e : ∀ {m a : ℕ},
        (Generation.noCriticalSub.toDiagram.obj
            (Local.Index.mk m (DualPart.cellIndex a 0))) _⦋0⦌ →
          (Z.obj (Local.Index.mk m (DualPart.cellIndex a 0))) _⦋1⦌),
      (∀ {m a : ℕ}
          (z : (Generation.noCriticalSub.toDiagram.obj
            (Local.Index.mk m (DualPart.cellIndex a 0))) _⦋0⦌),
        (Z.obj _).δ 1 (e z) = (θ.app _).app (op ⦋0⦌) z ∧
          (Z.obj _).δ 0 (e z) =
            (X.app _).app (op ⦋0⦌) ((curveSlice _).app (op ⦋0⦌) z)) ∧
      ∀ {m a m' a' : ℕ} (u : Local.Index.mk m (DualPart.cellIndex a 0) ⟶
            Local.Index.mk m' (DualPart.cellIndex a' 0))
          (z : (Generation.noCriticalSub.toDiagram.obj
            (Local.Index.mk m (DualPart.cellIndex a 0))) _⦋0⦌),
        (Z.map u).app (op ⦋1⦌) (e z) =
          e ((Generation.noCriticalSub.toDiagram.map u).app (op ⦋0⦌) z) := by
  let R := appendLast ⋙ Generation.noCriticalSub.toDiagram
  let F := Opens.fieldBord (colouredFrameType Directions)
  let s : R ⟶ F :=
    { app := fun x ↦ curveSlice (appendLast.obj x) ≫ F.map (forgetAppendIso.hom.app x)
      naturality := fun x y v ↦ by
        rw [Functor.comp_map, ← Category.assoc, map_curveSlice (appendLast.map v) rfl,
          Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
        exact congrArg (fun f ↦ curveSlice _ ≫ F.map f) (forgetAppendIso.hom.naturality v) }
  let b : forgetLast ⋙ R ⟶ Generation.noCriticalSub.toDiagram :=
    Functor.whiskerRight appendLastAdjunction.counit Generation.noCriticalSub.toDiagram
  obtain ⟨c, hc⟩ := (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
    (f := Functor.whiskerLeft forgetLast s) (fun d ↦ (isWeakEquivalence_curveSlice _).comp
      (Canon.IsWeakEquivalence.of_isIso _)) hF).bijective_mapπ₀.2
    (.mk (Canon.mapSpace.ofHom (b ≫ θ)))
  obtain ⟨c, rfl⟩ := c.mk_surjective
  obtain ⟨X, rfl⟩ := Canon.mapSpace.ofHom_surjective c
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at hc
  obtain ⟨H, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hF hc.symm
  refine ⟨X, fun {m a} z ↦ curvePath H ((Generation.noCriticalSub.toDiagram.map
    (cellAppend m a)).app (op ⦋0⦌) z), fun {m a} z ↦ ⟨?_, ?_⟩, fun {m a m' a'} u z ↦ ?_⟩
  · refine (δ_one_curvePath h₀ _).trans (congrArg
      ((θ.app (Local.Index.mk m (DualPart.cellIndex a 0))).app (op ⦋0⦌)) (?_ :
      (Generation.noCriticalSub.toDiagram.map (appendLastAdjunction.counit.app
        (Local.Index.mk m (DualPart.cellIndex a 0)))).app (op ⦋0⦌)
        ((Generation.noCriticalSub.toDiagram.map (appendLast.map (cellRead m a))).app (op ⦋0⦌)
          ((Generation.noCriticalSub.toDiagram.map (cellAppend m a)).app (op ⦋0⦌) z)) = z))
    have e : cellAppend m a ≫ appendLast.map (cellRead m a) ≫
        appendLastAdjunction.counit.app _ = 𝟙 (Local.Index.mk m (DualPart.cellIndex a 0)) :=
      hom_ext_forgetLast rfl (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦
        match i with | 0 => rfl)))
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      ← Functor.map_comp, e, CategoryTheory.Functor.map_id]
    rfl
  · refine ((δ_zero_curvePath h₁ _).trans (curveCell_comp s X _)).trans
      (congrArg ((X.app (Local.Index.mk m (DualPart.cellIndex a 0))).app (op ⦋0⦌)) (?_ :
      (F.map (cellRead m a)).app (op ⦋0⦌)
        ((F.map (forgetAppendIso.hom.app (DimensionOne.Index.mk m a))).app (op ⦋0⦌)
          ((curveSlice (appendLast.obj (DimensionOne.Index.mk m a))).app (op ⦋0⦌)
            ((Generation.noCriticalSub.toDiagram.map (cellAppend m a)).app (op ⦋0⦌) z))) =
        (curveSlice (Local.Index.mk m (DualPart.cellIndex a 0))).app (op ⦋0⦌) z))
    have e : forgetLast.map (cellAppend m a) ≫ forgetAppendIso.hom.app _ ≫ cellRead m a =
        𝟙 _ := Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ match i with | 0 => rfl))
    rw [← NatTrans.comp_app_apply (Generation.noCriticalSub.toDiagram.map (cellAppend m a)),
      map_curveSlice (cellAppend m a) rfl, NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply, ← Functor.map_comp, ← Functor.map_comp, e,
      CategoryTheory.Functor.map_id]
    rfl
  · obtain ⟨g, f⟩ := u
    have hu : ((g, f) : Local.Index.mk m (DualPart.cellIndex a 0) ⟶
        Local.Index.mk m' (DualPart.cellIndex a' 0)) = cellArrow g (f.unop 0) :=
      hom_ext_forgetLast rfl (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦
        match i with | 0 => rfl)))
    rw [hu]
    refine (map_curvePath H g (f.unop 0) _).trans ?_
    refine congrArg (curvePath H) ?_
    have e : cellAppend m a ≫ appendLast.map (curveArrow g (f.unop 0)) =
        cellArrow g (f.unop 0) ≫ cellAppend m' a' :=
      hom_ext_forgetLast rfl (Prod.ext ((Category.id_comp g).trans (Category.comp_id g).symm)
        (Quiver.Hom.unop_inj (funext fun i ↦
          match i with | 0 => (Category.comp_id (f.unop 0)).trans (Category.id_comp _).symm)))
    show (Generation.noCriticalSub.toDiagram.map (appendLast.map
        (curveArrow g (f.unop 0)))).app (op ⦋0⦌)
      ((Generation.noCriticalSub.toDiagram.map (cellAppend m a)).app (op ⦋0⦌) z) = _
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, e, Functor.map_comp,
      NatTrans.comp_app_apply]

end CobordismLow.Slices
