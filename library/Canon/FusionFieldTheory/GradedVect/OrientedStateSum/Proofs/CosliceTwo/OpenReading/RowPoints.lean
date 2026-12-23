/-
Points of the pinned space of steps given by a family of points at the rectangles of a triangle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.EndValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedPoints

/-!
# Points over the rectangles of a triangle

Values of the chains on a diagram, constant at the last vertex, together with a head of the line
without steps in the second entry turn a family of points at the rectangles of a triangle into
points of the pinned space of steps: the point is the value, the mark of a vertex is the value on
the diagonal and its path is the head.  They commute with both operators and with restrictions of
families, and at the last vertex of the interval they do not depend on the family.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.stepSpace`: the bisimplicial space of a diagram over pairs.
* `FusionFieldTheory.CosliceTwo.SquareValues`, `FusionFieldTheory.CosliceTwo.RectangleData`.
* `FusionFieldTheory.CosliceTwo.SquareValues.rowPoint`: **the point.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The pairs with a given second entry. -/
def rowLine (s : SimplexCategory) : SimplexCategory ⥤ (Fin 2 → SimplexCategory) where
  obj a := pairIndex a s
  map u := pairHom u (𝟙 s)
  map_id a := Codiagonal.pairHom_id a s
  map_comp u v := ((Codiagonal.pairHom_comp u (𝟙 _) v (𝟙 _)).trans
    (congrArg (pairHom (u ≫ v)) (Category.id_comp _))).symm

/-- The change of the second entry. -/
def rowShift {s s' : SimplexCategory} (t : s' ⟶ s) : rowLine s' ⟶ rowLine s where
  app a := pairHom (𝟙 a) t
  naturality a b u := by
    refine (Codiagonal.pairHom_comp u (𝟙 _) (𝟙 b) t).trans (Eq.trans ?_
      (Codiagonal.pairHom_comp (𝟙 a) t u (𝟙 _)).symm)
    simp only [Category.id_comp, Category.comp_id]

/-- A diagram over pairs as a bisimplicial space, the second entry first. -/
def stepSpace (Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    SimplicialObject (SimplicialObject SSet.{0}) where
  obj s := (rowLine s.unop).op ⋙ Y
  map t := Functor.whiskerRight (NatTrans.op (rowShift t.unop)) Y
  map_id s := by
    refine NatTrans.ext (funext fun a ↦ ?_)
    refine (congrArg (fun u ↦ Y.map u) (congrArg Quiver.Hom.op ?_)).trans (Y.map_id _)
    exact Codiagonal.pairHom_id a.unop s.unop
  map_comp t t' := by
    refine NatTrans.ext (funext fun a ↦ Eq.trans ?_ (Y.map_comp _ _))
    refine congrArg (fun u ↦ Y.map u) (congrArg Quiver.Hom.op ?_)
    exact ((Codiagonal.pairHom_comp (𝟙 a.unop) t'.unop (𝟙 a.unop) t.unop).trans
      (congrArg (pairHom · _) (Category.id_comp _))).symm

variable (F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})

/-- **Values of the chains with one value at the last vertex, and a head of the line without
second steps.** -/
structure SquareValues where
  /-- The values. -/
  value : chainsTimes F ⟶ Y
  /-- The value at the last vertex. -/
  base : (Y.obj (op (zeroIndex 2))) _⦋0⦌
  value_last : atChain 1 F ≫ value = CartesianMonoidalCategory.toUnit _ ≫ pointMapOf Y base
  /-- The homotopy from forgetting a first vertex to the degenerate cell on it. -/
  head : HigherCat.decalage (firstLine.op ⋙ Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ firstLine.op ⋙ Y
  head_start : ∀ a, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ head.app a =
    (HigherCat.decalage.forget (firstLine.op ⋙ Y)).app a
  head_end : ∀ a, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ head.app a =
    (HigherCat.decalage.vertex (firstLine.op ⋙ Y)).app a ≫
      (firstLine.op ⋙ Y).map (SimplexCategory.const a.unop ⦋0⦌ 0).op

/-- A family of points of a diagram at the rectangles of a triangle. -/
structure RectangleData (n : SimplexCategory) where
  /-- The point at a rectangle. -/
  point : ∀ {a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n), IsBelow f g →
    (F.obj (op (pairIndex a b))) _⦋0⦌
  map_point : ∀ {a b a' b' : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g)
    (s : a' ⟶ a) (t : b' ⟶ b),
    (F.map (pairHom s t).op).app (op ⦋0⦌) (point f g h) = point (s ≫ f) (t ≫ g) (h.precomp s t)

variable {F Y} {n a b : SimplexCategory}

namespace RectangleData

variable (D : RectangleData F n)

/-- The points of a family do not depend on how the rectangle is written. -/
theorem point_congr {f f' : a ⟶ n} {g g' : b ⟶ n} (hf : f = f') (hg : g = g')
    (h : IsBelow f g) (h' : IsBelow f' g') : D.point f g h = D.point f' g' h' := by
  subst hf hg
  rfl

/-- The restriction of a family along a map of simplices. -/
def comap {n' : SimplexCategory} (φ : n ⟶ n') (D : RectangleData F n') : RectangleData F n where
  point f g h := D.point (f ≫ φ) (g ≫ φ) (h.postcomp φ)
  map_point f g h s t := by
    rw [D.map_point]
    exact D.point_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm _ _

end RectangleData

/-- A vertex put in front of a map. -/
def consVertex (i : ⦋0⦌ ⟶ n) (f : a ⟶ n) (h : IsBelow f i) : shiftUp.obj a ⟶ n :=
  SimplexCategory.Hom.mk
    ⟨(Fin.cases (i.toOrderHom 0) fun x ↦ f.toOrderHom x : Fin (a.len + 2) → Fin (n.len + 1)),
      fun x y hxy ↦ by
        induction x using Fin.cases with
        | zero =>
          induction y using Fin.cases with
          | zero => exact le_rfl
          | succ y => exact h 0 y
        | succ x =>
          induction y using Fin.cases with
          | zero => exact absurd hxy (by simp)
          | succ y => exact f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hxy)⟩

/-- The rectangle of a vertex in front of a map is below at the vertex. -/
theorem isBelow_consVertex (i : ⦋0⦌ ⟶ n) (f : a ⟶ n) (h : IsBelow f i) :
    IsBelow (consVertex i f h) i := fun x y ↦ by
  obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  induction y using Fin.cases with
  | zero => exact le_rfl
  | succ y => exact h 0 y

/-- A vertex of a map is below itself. -/
theorem isBelow_self (i : ⦋0⦌ ⟶ n) : IsBelow i i := fun x y ↦
  le_of_eq (congrArg (fun z ↦ (i.toOrderHom z).val) (Subsingleton.elim (α := Fin 1) x y))

namespace SquareValues

variable (V : SquareValues F Y) (D : RectangleData F n)

/-- The value at a chain and a point. -/
def valueAt {q : (Fin 2 → SimplexCategory)ᵒᵖ} (c : q.unop 1 ⟶ ⦋1⦌) (x : (F.obj q) _⦋0⦌) :
    (Y.obj q) _⦋0⦌ :=
  (V.value.app q).app (op ⦋0⦌) (show ((chainsTimes F).obj q) _⦋0⦌ from (c, x))

/-- The values are natural. -/
theorem map_valueAt {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') (c : q.unop 1 ⟶ ⦋1⦌)
    (x : (F.obj q) _⦋0⦌) :
    (Y.map u).app (op ⦋0⦌) (V.valueAt c x) =
      V.valueAt (u.unop 1 ≫ c) ((F.map u).app (op ⦋0⦌) x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (V.value.naturality u) (op ⦋0⦌))
    ((c, x) : (q.unop 1 ⟶ ⦋1⦌) × ((F.obj q) _⦋0⦌))).symm

/-- The value at the last vertex. -/
theorem valueAt_last {q : (Fin 2 → SimplexCategory)ᵒᵖ} (x : (F.obj q) _⦋0⦌) :
    V.valueAt (SimplexCategory.const (q.unop 1) ⦋1⦌ 1) x =
      (Y.map (toZero q.unop).op).app (op ⦋0⦌) V.base :=
by
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app V.value_last q) (op ⦋0⦌)) x).trans ?_)
  · rfl
  · refine congrArg ((Y.map (toZero q.unop).op).app (op ⦋0⦌)) ?_
    refine (congrArg (fun t ↦ (Y.obj (op (zeroIndex 2))).map t V.base) (?_ : _ = 𝟙 (op ⦋0⦌))).trans
      (ConcreteCategory.congr_hom ((Y.obj (op (zeroIndex 2))).map_id (op ⦋0⦌)) V.base)
    exact Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The point of a rectangle along a chain. -/
abbrev rectValue (c : b ⟶ ⦋1⦌) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    (Y.obj (op (pairIndex a b))) _⦋0⦌ :=
  V.valueAt (q := op (pairIndex a b)) c (D.point f g h)

/-- The values at rectangles are natural. -/
theorem map_rectValue {a' b' : SimplexCategory} (c : b ⟶ ⦋1⦌) (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) (s : a' ⟶ a) (t : b' ⟶ b) :
    (Y.map (pairHom s t).op).app (op ⦋0⦌) (V.rectValue D c f g h) =
      V.rectValue D (t ≫ c) (s ≫ f) (t ≫ g) (h.precomp s t) :=
  (V.map_valueAt (q := op (pairIndex a b)) (pairHom s t).op c _).trans
    (congrArg (V.valueAt (q := op (pairIndex a' b')) (t ≫ c)) (D.map_point f g h s t))

/-- The values at rectangles do not depend on how they are written. -/
theorem rectValue_congr {c c' : b ⟶ ⦋1⦌} {f f' : a ⟶ n} {g g' : b ⟶ n} (hc : c = c')
    (hf : f = f') (hg : g = g') (h : IsBelow f g) (h' : IsBelow f' g') :
    V.rectValue D c f g h = V.rectValue D c' f' g' h' := by
  subst hc hf hg
  rfl

/-- The mark of a circle at an end of the interval. -/
abbrev vertexMark (k : ⦋0⦌ ⟶ ⦋1⦌) (i : ⦋0⦌ ⟶ n) : levelPoint (stepSpace Y) 0 :=
  V.rectValue D k i i (isBelow_self i)

/-- The cell at the rectangle of a vertex in front of a map. -/
abbrev headPoint (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    ((HigherCat.decalage (firstLine.op ⋙ Y)).obj (op a)) _⦋0⦌ :=
  V.rectValue D k (consVertex i f h) i (isBelow_consVertex i f h)

/-- The path from a vertex to the degenerate mark. -/
def headPath (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op a) :=
  lift (SSet.const (V.headPoint D k f i h)) (𝟙 Δ[1]) ≫ V.head.app (op a)

/-- An end of a path given by a point. -/
theorem intervalVertex_lift {X : SSet.{0}} (x : X _⦋0⦌) (e : Fin 2) :
    intervalVertex e ≫ lift (SSet.const x) (𝟙 Δ[1]) =
      SSet.const x ≫ lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.comp_const]; rfl

/-- The path starts at the vertex. -/
theorem headPath_start (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    intervalVertex 0 ≫ V.headPath D k f i h = SSet.const (V.rectValue D k f i h) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (intervalVertex_lift _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (SSet.const _ ≫ ·) (V.head_start (op a))).trans ?_)))
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  refine (V.map_rectValue D k _ i (isBelow_consVertex i f h) (SimplexCategory.δ 0)
    (𝟙 ⦋0⦌)).trans (V.rectValue_congr D (Category.id_comp _) ?_ (Category.id_comp _) _ _)
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- The path ends at the degenerate mark. -/
theorem headPath_end (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    intervalVertex 1 ≫ V.headPath D k f i h =
      SSet.const (degeneratePoint (op a) (V.vertexMark D k i)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (intervalVertex_lift _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (SSet.const _ ≫ ·) (V.head_end (op a))).trans ?_)))
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  refine congrArg (((stepSpace Y) _⦋0⦌).map (SimplexCategory.const a ⦋0⦌ 0).op |>.app (op ⦋0⦌)) ?_
  refine (V.map_rectValue D k _ i (isBelow_consVertex i f h)
    (SimplexCategory.const ⦋0⦌ (shiftUp.obj a) 0) (𝟙 ⦋0⦌)).trans
      (V.rectValue_congr D (Category.id_comp _) ?_ (Category.id_comp _) _ _)
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
    congrArg i.toOrderHom (Subsingleton.elim (α := Fin 1) 0 x)))

/-- The paths are natural along the maps of the first entry. -/
theorem headPath_map {a' : SimplexCategory} (s : a' ⟶ a) (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n)
    (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    V.headPath D k f i h ≫ ((stepSpace Y) _⦋0⦌).map s.op =
      V.headPath D k (s ≫ f) i ((Category.id_comp i) ▸ h.precomp s (𝟙 ⦋0⦌)) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (V.head.naturality s.op).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_fst _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (CartesianMonoidalCategory.lift_fst _ _)).trans ?_)))
    refine (SSet.const_comp _ _).trans (Eq.trans (congrArg SSet.const ?_)
      (CartesianMonoidalCategory.lift_fst _ _).symm)
    refine (V.map_rectValue D k _ i (isBelow_consVertex i f h) (shiftUp.map s) (𝟙 ⦋0⦌)).trans
      (V.rectValue_congr D (Category.id_comp _) ?_ (Category.id_comp _) _ _)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
    induction x using Fin.cases <;> rfl
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_snd _ _)).trans
        ((CartesianMonoidalCategory.lift_snd _ _).trans
          (CartesianMonoidalCategory.lift_snd _ _).symm))

/-- The paths do not depend on how their rectangle is written. -/
theorem headPath_congr {k k' : ⦋0⦌ ⟶ ⦋1⦌} {f f' : a ⟶ n} {i i' : ⦋0⦌ ⟶ n} (hk : k = k')
    (hf : f = f') (hi : i = i') (h : IsBelow f i) (h' : IsBelow f' i') :
    V.headPath D k f i h = V.headPath D k' f' i' h' := by
  subst hk hf hi
  rfl

/-- The vertices of a rectangle are below. -/
theorem isBelow_vertex {f : a ⟶ n} {g : b ⟶ n} (h : IsBelow f g) (v : Fin (b.len + 1)) :
    IsBelow f (SimplexCategory.const ⦋0⦌ b v ≫ g) := fun _ y ↦ h v y

/-- The marks and paths of a rectangle. -/
def vertexPaths (c : b ⟶ ⦋1⦌) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    VertexPaths (Y := stepSpace Y) (N := op b) (a := op a) (V.rectValue D c f g h) where
  mark v := V.vertexMark D (SimplexCategory.const ⦋0⦌ b v ≫ c) (SimplexCategory.const ⦋0⦌ b v ≫ g)
  path v := V.headPath D (SimplexCategory.const ⦋0⦌ b v ≫ c) f
    (SimplexCategory.const ⦋0⦌ b v ≫ g) (isBelow_vertex h v)
  path_start v := (V.headPath_start D _ f _ _).trans (congrArg SSet.const
    ((V.rectValue_congr D rfl (Category.id_comp f).symm rfl _ _).trans
      (V.map_rectValue D c f g h (𝟙 a) (SimplexCategory.const ⦋0⦌ b v)).symm))
  path_end _ := V.headPath_end D _ f _ _

/-- **The point of the pinned space of steps at a rectangle along a chain.** -/
def rowPoint (c : b ⟶ ⦋1⦌) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    (((pinned (stepSpace Y)).obj (op b)).obj (op a)) _⦋0⦌ :=
  pinPoint (V.vertexPaths D c f g h)

/-- The points do not depend on how the rectangle is written. -/
theorem rowPoint_congr {c c' : b ⟶ ⦋1⦌} {f f' : a ⟶ n} {g g' : b ⟶ n} (hc : c = c')
    (hf : f = f') (hg : g = g') (h : IsBelow f g) (h' : IsBelow f' g') :
    V.rowPoint D c f g h = V.rowPoint D c' f' g' h' := by
  subst hc hf hg
  rfl

/-- The operators of the first direction act on the chain and the second map. -/
theorem levelMap_rowPoint {b' : SimplexCategory} (θ : b' ⟶ b) (c : b ⟶ ⦋1⦌) (f : a ⟶ n)
    (g : b ⟶ n) (h : IsBelow f g) :
    (((pinned (stepSpace Y)).map θ.op).app (op a)).app (op ⦋0⦌) (V.rowPoint D c f g h) =
      V.rowPoint D (θ ≫ c) f (θ ≫ g) ((Category.id_comp f) ▸ h.precomp (𝟙 a) θ) := by
  have hv : ∀ v, SimplexCategory.const ⦋0⦌ b (θ.toOrderHom v) =
      SimplexCategory.const ⦋0⦌ b' v ≫ θ := fun v ↦
    (SimplexCategory.const_comp _ _ _).symm
  refine levelMap_pinPoint θ.op _ _ ((V.map_rectValue D c f g h (𝟙 a) θ).trans
    (V.rectValue_congr D rfl (Category.id_comp f) rfl _ _)) (fun v ↦ ?_) fun v ↦ ?_
  · exact V.rectValue_congr D ((congrArg (· ≫ c) (hv v)).trans (Category.assoc _ _ _))
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _))
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _)) _ _
  · exact V.headPath_congr D ((congrArg (· ≫ c) (hv v)).trans (Category.assoc _ _ _)) rfl
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _)) _ _

/-- The operators of the second direction act on the first map. -/
theorem rowMap_rowPoint {a' : SimplexCategory} (s : a' ⟶ a) (c : b ⟶ ⦋1⦌) (f : a ⟶ n)
    (g : b ⟶ n) (h : IsBelow f g) :
    (((pinned (stepSpace Y)).obj (op b)).map s.op).app (op ⦋0⦌) (V.rowPoint D c f g h) =
      V.rowPoint D c (s ≫ f) g ((Category.id_comp g) ▸ h.precomp s (𝟙 b)) :=
  rowMap_pinPoint s.op _ _ ((V.map_rectValue D c f g h s (𝟙 b)).trans
    (V.rectValue_congr D (Category.id_comp c) rfl (Category.id_comp g) _ _)) rfl
    fun _ ↦ V.headPath_map D s _ f _ _

/-- Restrictions of families give the points of the family. -/
theorem rowPoint_comap {m : SimplexCategory} (φ : n ⟶ m) (D : RectangleData F m) (c : b ⟶ ⦋1⦌)
    (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    V.rowPoint (D.comap φ) c f g h = V.rowPoint D c (f ≫ φ) (g ≫ φ) (h.postcomp φ) := by
  refine pinPoint_congr rfl (funext fun v ↦ ?_) (funext fun v ↦ ?_)
  · exact V.rectValue_congr D rfl (Category.assoc _ _ _) (Category.assoc _ _ _) _ _
  · refine congrArg (fun x ↦ lift (SSet.const x) (𝟙 Δ[1]) ≫ V.head.app (op a))
      (V.rectValue_congr D rfl ?_ (Category.assoc _ _ _) _ _)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
    induction x using Fin.cases <;> rfl

/-- A chain at the last vertex at a vertex. -/
theorem const_vertex_last (v : Fin (b.len + 1)) :
    SimplexCategory.const ⦋0⦌ b v ≫ SimplexCategory.const b ⦋1⦌ 1 =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
  SimplexCategory.const_comp _ _ _

/-- **At the last vertex the points do not depend on the family.** -/
theorem rowPoint_last {n' : SimplexCategory} (D' : RectangleData F n') (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) (f' : a ⟶ n') (g' : b ⟶ n') (h' : IsBelow f' g') :
    V.rowPoint D (SimplexCategory.const b ⦋1⦌ 1) f g h =
      V.rowPoint D' (SimplexCategory.const b ⦋1⦌ 1) f' g' h' := by
  have e : ∀ (d : SimplexCategory) (i : ⦋0⦌ ⟶ n) (j : d ⟶ n) (hj : IsBelow j i) (i' : ⦋0⦌ ⟶ n')
      (j' : d ⟶ n') (hj' : IsBelow j' i') (v : Fin (b.len + 1)),
      V.rectValue D (SimplexCategory.const ⦋0⦌ b v ≫ SimplexCategory.const b ⦋1⦌ 1) j i hj =
        V.rectValue D' (SimplexCategory.const ⦋0⦌ b v ≫ SimplexCategory.const b ⦋1⦌ 1) j' i' hj' :=
    fun d i j hj i' j' hj' v ↦
      ((V.rectValue_congr D (const_vertex_last v) rfl rfl hj hj).trans (V.valueAt_last _)).trans
        ((V.rectValue_congr D' (const_vertex_last v) rfl rfl hj' hj').trans
          (V.valueAt_last _)).symm
  exact pinPoint_congr ((V.valueAt_last _).trans (V.valueAt_last _).symm)
    (funext fun v ↦ e ⦋0⦌ _ _ (isBelow_self _) _ _ (isBelow_self _) v)
    (funext fun v ↦ congrArg (fun x ↦ lift (SSet.const x) (𝟙 Δ[1]) ≫ V.head.app (op a))
      (e (shiftUp.obj a) _ _ (isBelow_consVertex _ _ _) _ _ (isBelow_consVertex _ _ _) v))

end SquareValues

end FusionFieldTheory.CosliceTwo
