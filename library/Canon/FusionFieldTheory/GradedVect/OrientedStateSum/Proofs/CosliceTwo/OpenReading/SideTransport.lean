/-
The pinned sides of natural values at the rectangles of an interval.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.FibrantHomotopy
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesMap

/-!
# Pinned sides of natural values

Values at the rectangles of an interval, over any space of parameters and natural in the
rectangle, with one value at each vertex give a family of points of the pinned space of steps of
a diagram with a head: the value of the whole interval, marked by the values of the vertices and
joined to them by the head.  It commutes with maps of parameters and with maps of diagrams which
keep the heads, and paths of values which are constant at the vertices give a homotopy of sides.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.RectangleMaps`: values over a space of parameters.
* `FusionFieldTheory.CosliceTwo.pinnedSide`: **the side**; `comp_pinnedSide`, `pinnedSide_map`.
* `FusionFieldTheory.CosliceTwo.pinnedSide_marks`: its marks.
* `FusionFieldTheory.CosliceTwo.exists_sideHomotopy`: **sides of homotopic values are homotopic.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

universe u

noncomputable section

namespace HigherCat.Bridge

/-- The restriction of a family of pinned points along a map of parameters is the family of the
restricted points and paths. -/
theorem comp_pinFamily {Y : SimplicialObject (SimplicialObject SSet.{u})} {N a : SimplexCategoryᵒᵖ}
    {K K' : SSet.{u}} {y : K ⟶ (Y.obj N).obj a} (P : VertexPathFamily y) (f : K' ⟶ K)
    {y' : K' ⟶ (Y.obj N).obj a} (P' : VertexPathFamily y') (hy : f ≫ y = y')
    (hm : P.mark = P'.mark) (hp : ∀ v, Δ[1] ◁ f ≫ P.path v = P'.path v) :
    f ≫ pinFamily P = pinFamily P' := by
  unfold pinFamily
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    rw [hoPullback.mk_fst, hoPullback.mk_fst]
    exact hy
  · refine (Category.assoc _ _ _).trans ?_
    rw [hoPullback.mk_snd, hoPullback.mk_snd]
    refine vertexPower.hom_ext fun v => ?_
    change f ≫ (SSet.const (P.mark v) : K ⟶ discrete.obj (levelPoint Y 0)) = _
    rw [SSet.comp_const, hm]
    rfl
  · refine (Category.assoc _ _ _).trans ?_
    rw [hoPullback.mk_path, hoPullback.mk_path]
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans
      (congrArg MonoidalClosed.curry ?_)
    refine vertexPower.hom_ext fun v => ?_
    exact hp v

/-- The image of a family of pinned points has the images of the marks and the paths. -/
theorem pinFamily_pinnedMap {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}
    {N a : SimplexCategoryᵒᵖ} {K : SSet.{u}} {y : K ⟶ (Y.obj N).obj a} (φ : Y ⟶ Y')
    (P : VertexPathFamily y) {y' : K ⟶ (Y'.obj N).obj a} (P' : VertexPathFamily y')
    (hy : y ≫ (φ.app N).app a = y') (hm : ∀ v, mapPoint φ (P.mark v) = P'.mark v)
    (hp : ∀ v, P.path v ≫ (φ.app (op ⦋0⦌)).app a = P'.path v) :
    pinFamily P ≫ ((Bridge.pinnedMap φ).app N).app a = pinFamily P' := by
  unfold pinFamily
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _
    (congrArg (fun t => (t.app N).app a) (vertexLeg_naturality φ))
    (congrArg (fun t => (t.app N).app a) (markLeg_naturality φ))).trans
      (hoPullback.hom_ext ?_ ?_ ?_) <;>
    simp only [hoPullback.mk_fst, hoPullback.mk_snd, hoPullback.mk_path]
  · exact hy
  · refine vertexPower.hom_ext fun v => ?_
    exact congrArg (fun x => (SSet.const x : K ⟶ discrete.obj (levelPoint Y' 0))) (hm v)
  · refine (MonoidalClosed.curry_natural_right _ _).symm.trans
      (congrArg MonoidalClosed.curry ?_)
    exact vertexPower.hom_ext fun v => hp v

end HigherCat.Bridge

namespace FusionFieldTheory.CosliceTwo

variable (Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) (W : SSet.{0}) (n : SimplexCategory)

/-- Values at the rectangles of a triangle over a space of parameters. -/
structure RectangleMaps where
  /-- The values at a rectangle. -/
  map : ∀ {a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n), IsBelow f g →
    (W ⟶ Y.obj (op (pairIndex a b)))
  map_map : ∀ {a b a' b' : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g)
    (s : a' ⟶ a) (t : b' ⟶ b),
    map f g h ≫ Y.map (pairHom s t).op = map (s ≫ f) (t ≫ g) (h.precomp s t)

variable {Y W n} {a b : SimplexCategory}

namespace RectangleMaps

variable (R : RectangleMaps Y W n)

/-- Values do not depend on how the rectangle is written. -/
theorem map_congr {f f' : a ⟶ n} {g g' : b ⟶ n} (hf : f = f') (hg : g = g')
    (h : IsBelow f g) (h' : IsBelow f' g') : R.map f g h = R.map f' g' h' := by
  subst hf hg
  rfl

/-- The values along a map of parameters. -/
def precomp {W' : SSet.{0}} (e : W' ⟶ W) : RectangleMaps Y W' n where
  map f g h := e ≫ R.map f g h
  map_map f g h s t := (Category.assoc _ _ _).trans (congrArg (e ≫ ·) (R.map_map f g h s t))

/-- The values after a map of diagrams. -/
def postcomp {Y' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (ψ : Y ⟶ Y') :
    RectangleMaps Y' W n where
  map f g h := R.map f g h ≫ ψ.app _
  map_map f g h s t := (Category.assoc _ _ _).trans ((congrArg (R.map f g h ≫ ·)
    (ψ.naturality _).symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ψ.app _) (R.map_map f g h s t))))

/-- The values at the vertices are the given ones. -/
def HasVertices (μ : (⦋0⦌ ⟶ n) → levelPoint (stepSpace Y) 0) : Prop :=
  ∀ i, R.map i i (isBelow_self i) = SSet.const (μ i)

/-- Values keep their vertices along a map of parameters. -/
theorem HasVertices.precomp {μ : (⦋0⦌ ⟶ n) → levelPoint (stepSpace Y) 0} (hR : R.HasVertices μ)
    {W' : SSet.{0}} (e : W' ⟶ W) : (R.precomp e).HasVertices μ := fun i ↦
  (congrArg (e ≫ ·) (hR i)).trans (SSet.comp_const _ _)

/-- The vertices of the values after a map of diagrams. -/
theorem HasVertices.postcomp {μ : (⦋0⦌ ⟶ n) → levelPoint (stepSpace Y) 0} (hR : R.HasVertices μ)
    {Y' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (ψ : Y ⟶ Y') :
    (R.postcomp ψ).HasVertices fun i ↦ (ψ.app _).app (op ⦋0⦌) (μ i) := fun i ↦
  (congrArg (· ≫ _) (hR i)).trans (SSet.const_comp _ _)

end RectangleMaps

/-- A head of a diagram: it runs from forgetting a first vertex to the degenerate cell on it. -/
structure IsHead
    (H : HigherCat.decalage (firstLine.op ⋙ Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      firstLine.op ⋙ Y) : Prop where
  /-- The start. -/
  start : ∀ a, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H.app a =
    (HigherCat.decalage.forget (firstLine.op ⋙ Y)).app a
  /-- The end. -/
  finish : ∀ a, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H.app a =
    (HigherCat.decalage.vertex (firstLine.op ⋙ Y)).app a ≫
      (firstLine.op ⋙ Y).map (SimplexCategory.const a.unop ⦋0⦌ 0).op

variable {H : HigherCat.decalage (firstLine.op ⋙ Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
  firstLine.op ⋙ Y} (hH : IsHead H) (R : RectangleMaps Y W n)

variable (H) in
/-- The paths from the values at a vertex to its degenerate value. -/
def vertexPaths (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    Δ[1] ⊗ W ⟶ ((stepSpace Y) _⦋0⦌).obj (op a) :=
  lift (snd Δ[1] W ≫ R.map (consVertex i f h) i (isBelow_consVertex i f h)) (fst Δ[1] W) ≫
    H.app (op a)

include hH in
/-- The paths start at the values. -/
theorem incl_zero_vertexPaths (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    pathSpace.incl W 0 ≫ vertexPaths H R f i h = R.map f i h := by
  let r := R.map (consVertex i f h) i (isBelow_consVertex i f h)
  refine (Category.assoc _ _ _).symm.trans ?_
  have e : pathSpace.incl W 0 ≫ lift (snd Δ[1] W ≫ r) (fst Δ[1] W) =
      r ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [pathSpace.incl, SSet.comp_const]
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (r ≫ ·) (hH.start (op a))).trans ?_))
  refine (R.map_map _ i (isBelow_consVertex i f h) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).trans
    (R.map_congr ?_ (Category.id_comp _) _ _)
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

variable {μ : (⦋0⦌ ⟶ n) → levelPoint (stepSpace Y) 0} {R} (hR : R.HasVertices μ)

include hH hR in
/-- The paths end at the degenerate values of the vertices. -/
theorem incl_one_vertexPaths (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    pathSpace.incl W 1 ≫ vertexPaths H R f i h = SSet.const (degeneratePoint (op a) (μ i)) := by
  let r := R.map (consVertex i f h) i (isBelow_consVertex i f h)
  refine (Category.assoc _ _ _).symm.trans ?_
  have e : pathSpace.incl W 1 ≫ lift (snd Δ[1] W ≫ r) (fst Δ[1] W) =
      r ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [pathSpace.incl, SSet.comp_const]
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (r ≫ ·) (hH.finish (op a))).trans ((Category.assoc _ _ _).symm.trans ?_)))
  refine (congrArg (· ≫ _) (?_ : _ = SSet.const (μ i))).trans (SSet.const_comp _ _)
  refine (R.map_map _ i (isBelow_consVertex i f h)
    (SimplexCategory.const ⦋0⦌ (shiftUp.obj a) 0) (𝟙 ⦋0⦌)).trans
      ((R.map_congr ?_ (Category.id_comp _) _ (isBelow_self i)).trans (hR i))
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
    congrArg i.toOrderHom (Subsingleton.elim (α := Fin 1) 0 x)))

omit hR in
/-- When the head is constant on the cells which are degenerate on the first vertex, so are the
paths of values which are degenerate there. -/
theorem vertexPaths_eq_const
    (hc : ∀ a : SimplexCategoryᵒᵖ, (firstLine.op ⋙ Y).map
        (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ H.app a =
      fst _ _ ≫ (firstLine.op ⋙ Y).map (SimplexCategory.const a.unop ⦋0⦌ 0).op)
    (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) {x : levelPoint (stepSpace Y) 0}
    (hd : R.map (consVertex i f h) i (isBelow_consVertex i f h) =
      SSet.const (degeneratePoint (op (shiftUp.obj a)) x)) :
    vertexPaths H R f i h = SSet.const (degeneratePoint (op a) x) := by
  unfold vertexPaths
  rw [hd]
  have e : lift (snd Δ[1] W ≫ SSet.const (degeneratePoint (op (shiftUp.obj a)) x)) (fst Δ[1] W) =
      lift (SSet.const x) (fst Δ[1] W) ≫ (firstLine.op ⋙ Y).map
        (SimplexCategory.const (shiftUp.obj a) ⦋0⦌ 0).op ▷ Δ[1] := by
    exact (congrArg (lift · (fst Δ[1] W)) ((SSet.comp_const _ _).trans
      (SSet.const_comp x _).symm)).trans
        (CartesianMonoidalCategory.lift_whiskerRight _ _ _).symm
  refine (congrArg (· ≫ H.app (op a)) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (hc (op a))).trans ((Category.assoc _ _ _).symm.trans ?_)))
  exact (congrArg (· ≫ _) (CartesianMonoidalCategory.lift_fst _ _)).trans (SSet.const_comp _ _)

section Side

variable {R : RectangleMaps Y W ⦋1⦌} {μ : (⦋0⦌ ⟶ ⦋1⦌) → levelPoint (stepSpace Y) 0}
  (hR : R.HasVertices μ)

/-- The marks and the paths of a side. -/
def sideVertices : VertexPathFamily (Y := stepSpace Y) (N := op ⦋1⦌) (a := op ⦋0⦌)
    (R.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.mkOfLe 0 1 (by decide))
      (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl))) where
  mark v := μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.mkOfLe 0 1 (by decide))
  path v := vertexPaths H R (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.mkOfLe 0 1 (by decide))
    (SquareValues.isBelow_vertex (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl)) v)
  path_start v := (incl_zero_vertexPaths hH R _ _ _).trans
    ((R.map_congr (Category.id_comp _).symm rfl _ _).trans
      (R.map_map _ _ _ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).symm)
  path_end _ := incl_one_vertexPaths hH hR _ _ _

/-- **The pinned side of natural values.** -/
def pinnedSide : W ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  pinFamily (sideVertices hH hR)

/-- Restrictions along maps of parameters. -/
theorem comp_pinnedSide {W' : SSet.{0}} (e : W' ⟶ W) :
    e ≫ pinnedSide hH hR = pinnedSide hH (hR.precomp R e) := by
  refine comp_pinFamily _ e _ rfl rfl fun v ↦ ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [RectangleMaps.precomp]

/-- Equal values give equal sides. -/
theorem pinnedSide_congr {R' : RectangleMaps Y W ⦋1⦌} (hR' : R'.HasVertices μ)
    (e : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
      R.map f g h = R'.map f g h) : pinnedSide hH hR = pinnedSide hH hR' :=
  pinFamily_congr (e _ _ _) rfl (funext fun _ ↦
    congrArg (fun r ↦ lift (snd Δ[1] W ≫ r) (fst Δ[1] W) ≫ H.app _) (e _ _ _))

/-- **Sides under maps of diagrams** which carry one head to the other. -/
theorem pinnedSide_map {Y' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (ψ : Y ⟶ Y')
    {H' : HigherCat.decalage (firstLine.op ⋙ Y') ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      firstLine.op ⋙ Y'} (hH' : IsHead H')
    (hψ : ∀ a : SimplexCategoryᵒᵖ,
      ((ψ.app (op (firstLine.obj (shiftUp.obj a.unop)))) ▷ Δ[1]) ≫ H'.app a =
        H.app a ≫ ψ.app (op (firstLine.obj a.unop))) :
    pinnedSide hH hR ≫ ((Bridge.pinnedMap (stepSpaceMap ψ)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      pinnedSide hH' (hR.postcomp R ψ) := by
  refine pinFamily_pinnedMap _ _ _ rfl (fun _ ↦ rfl) fun v ↦ ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hψ (op ⦋0⦌)).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_fst _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (CartesianMonoidalCategory.lift_fst _ _)).trans ?_)))
    exact (Category.assoc _ _ _).trans (CartesianMonoidalCategory.lift_fst _ _).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_snd _ _)).trans
        ((CartesianMonoidalCategory.lift_snd _ _).trans
          (CartesianMonoidalCategory.lift_snd _ _).symm))

/-- The marks of a side. -/
theorem pinnedSide_marks :
    pinnedSide hH hR ≫ (((marksLeg (stepSpace Y)).app (op ⦋1⦌)).app (op ⦋0⦌)) =
      vertexPower.lift (op ⦋1⦌) fun v ↦ (SSet.const
        (μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.mkOfLe 0 1 (by decide))) :
          W ⟶ discrete.obj (levelPoint (stepSpace Y) 0)) := by
  unfold pinnedSide pinFamily
  exact hoPullback.mk_snd ..

/-- A side whose values are degenerate on the first vertices has constant paths. -/
theorem pinnedSide_eq_pinFamily
    (hc : ∀ a : SimplexCategoryᵒᵖ, (firstLine.op ⋙ Y).map
        (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ H.app a =
      fst _ _ ≫ (firstLine.op ⋙ Y).map (SimplexCategory.const a.unop ⦋0⦌ 0).op)
    (hd : ∀ i (h : IsBelow (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) i),
      R.map (consVertex i (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) h) i (isBelow_consVertex i _ h) =
        SSet.const (degeneratePoint (op (shiftUp.obj ⦋0⦌)) (μ i)))
    {y : W ⟶ ((stepSpace Y).obj (op ⦋1⦌)).obj (op ⦋0⦌)}
    (P : VertexPathFamily (Y := stepSpace Y) (N := op ⦋1⦌) (a := op ⦋0⦌) y)
    (hy : R.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.mkOfLe 0 1 (by decide))
      (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl)) = y)
    (hm : ∀ v, P.mark v =
      μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.mkOfLe 0 1 (by decide)))
    (hp : ∀ v, P.path v = SSet.const (degeneratePoint (op ⦋0⦌) (P.mark v))) :
    pinnedSide hH hR = pinFamily P :=
  pinFamily_congr hy (funext fun v ↦ (hm v).symm) (funext fun v ↦
    (vertexPaths_eq_const hc _ _ _ (hd _ _)).trans
      ((congrArg (fun x ↦ SSet.const (degeneratePoint (op ⦋0⦌) x)) (hm v).symm).trans (hp v).symm))

end Side

section Homotopy

variable {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (R₀ : RectangleMaps F W n)
  (q : F ⟶ Canon.pathDiagram Y)

/-- The values of paths, over the interval times the parameters. -/
def pathValues : RectangleMaps Y (Δ[1] ⊗ W) n where
  map f g h := MonoidalClosed.uncurry ((R₀.postcomp q).map f g h)
  map_map f g h s t := (MonoidalClosed.uncurry_natural_right _ _).symm.trans
    (congrArg MonoidalClosed.uncurry ((R₀.postcomp q).map_map f g h s t))

/-- The ends of the values of paths. -/
theorem pathValues_end (e : Fin 2) {Φ : F ⟶ Y} (hΦ : q ≫ Canon.pathDiagram.eval Y e = Φ)
    (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    ((pathValues R₀ q).precomp (pathSpace.incl W e)).map f g h = (R₀.postcomp Φ).map f g h := by
  subst hΦ
  exact (pathSpace.comp_ev _ e).symm.trans (Category.assoc _ _ _)

/-- Paths constant at the vertices have constant vertices. -/
theorem hasVertices_pathValues
    (hq : ∀ i, R₀.map i i (isBelow_self i) ≫ q.app _ = SSet.const (μ i) ≫ (constPaths Y).app _) :
    (pathValues R₀ q).HasVertices μ := by
  intro i
  refine (congrArg MonoidalClosed.uncurry ((hq i).trans
    (MonoidalClosed.curry_natural_left _ _).symm)).trans
      ((MonoidalClosed.uncurry_curry _).trans ?_)
  exact (CartesianMonoidalCategory.whiskerLeft_snd _ _).trans (SSet.comp_const _ _)

end Homotopy

/-- **Sides of homotopic values are homotopic**, when the paths are constant at the vertices. -/
theorem exists_sideHomotopy {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (R₀ : RectangleMaps F W ⦋1⦌) {μ : (⦋0⦌ ⟶ ⦋1⦌) → levelPoint (stepSpace Y) 0}
    {Φ Φ' : F ⟶ Y} (hΦ : (R₀.postcomp Φ).HasVertices μ) (hΦ' : (R₀.postcomp Φ').HasVertices μ)
    (q : F ⟶ Canon.pathDiagram Y) (h₀ : q ≫ Canon.pathDiagram.eval Y 0 = Φ)
    (h₁ : q ≫ Canon.pathDiagram.eval Y 1 = Φ')
    (hq : ∀ i, R₀.map i i (isBelow_self i) ≫ q.app _ = SSet.const (μ i) ≫ (constPaths Y).app _) :
    ∃ K : Δ[1] ⊗ W ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌),
      pathSpace.incl W 0 ≫ K = pinnedSide hH hΦ ∧ pathSpace.incl W 1 ≫ K = pinnedSide hH hΦ' :=
  ⟨pinnedSide hH (hasVertices_pathValues R₀ q hq),
    (comp_pinnedSide hH _ _).trans (pinnedSide_congr hH _ _
      fun f g h ↦ pathValues_end R₀ q 0 h₀ f g h),
    (comp_pinnedSide hH _ _).trans (pinnedSide_congr hH _ _
      fun f g h ↦ pathValues_end R₀ q 1 h₁ f g h)⟩

end FusionFieldTheory.CosliceTwo
