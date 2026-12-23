/-
The cocone under the bar construction that consists of the restrictions to the end points.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.Constant
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.ValueCocone
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.CoconeHoms

/-!
# The cocone of end points

Let a diagram of finite families of finitely cocomplete categories on the chains of elements of
`[2]` be written by a collage `B` on `[2]`.  The restrictions of the chains from `0` to `2` without
gaps to their end points form a cocone under the bar construction.  Its value at a pair of
successive cells of `B` is their composite.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.endCocone`: the cocone of end points.
* `ComparisonTheorems.TCPresentation.endMul`: its value at a pair of cells is their composite.
* `ComparisonTheorems.TCPresentation.legIso_endMul`: the compatibility with the cuts of a point.
-/

universe u v w w' w''

open CategoryTheory Simplicial SSet Opposite Bicategory Canon InfinityCat DeltaN
open Published2.DuskinNerve FurtherNotions.CompositeChains

namespace ComparisonTheorems.TCPresentation

/-! ### The cocone -/

/-- The chain `0, 2`. -/
def ends : Fin 2 →o Fin 3 :=
  (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)).toOrderHom

/-- The 2-cells of the cocone of the values of a diagram, for other names of the edges. -/
theorem Diagrams.cellAt_valueCocone {J D : Type u} [Category.{v} J] [Category.{v} D] {G : J ⥤ D}
    (c : Limits.Cocone G) {E : Type w} [Bicategory.{w', w''} E] (X : Diagram (nerve D) E)
    {x y : (nerve J) _⦋0⦌} (e : Edge x y)
    {e' : Edge ((nerveMap G).app _ x) ((nerveMap G).app _ y)} (h : e.map (nerveMap G) = e')
    (T : Edge.CompStruct e' (legEdge c y) (legEdge c x)) :
    Diagrams.cellAt (X := ⟨X⟩) (valueCocone c X) e h = X.comp T := by
  subst h
  exact (cell_ofCells e).trans
    (congrArg (fun T => X.comp T) ((subsingleton_compStruct _ _ _).allEq _ _))

section

variable {k : Type w} [Field k] (X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k))

/-- The *cocone of end points* under the bar construction: the restrictions of the chains from `0`
to `2` to their end points. -/
noncomputable abbrev endCocone : Diagrams.restrictObj barInclusion X ⟶
    Diagrams.const barShape (X.as.obj (chainVertex ends)) :=
  valueCocone (DeltaN.ActCell.cocone endPoints) X.as

variable {r q : ℕ} {x : Fin (r + 1) →o Fin 3}

/-- The edge of the nerve from a chain to its end points. -/
noncomputable abbrev endEdge (hx : IsBarChain x) :
    Edge (chainVertex.{w + 2} x) (chainVertex ends) :=
  legEdge (DeltaN.ActCell.cocone endPoints.{w + 2}) (barVertex hx)

/-- The map of chains of the edge from a chain to its restriction. -/
theorem homEquiv_chainEdgeTo {y : Fin (q + 1) →o Fin 3} (v : Fin (q + 1) →o Fin (r + 1))
    (h : x.comp v = y) :
    (nerve.homEquiv (chainEdgeTo.{w + 2} x v h)).unop.left 0 = SimplexCategory.Hom.mk v := by
  subst h
  rfl

/-- The edge from a chain to its end points is that of the restriction to them. -/
theorem endEdge_eq (hx : IsBarChain x) (v : Fin 2 →o Fin (r + 1)) (h : x.comp v = ends)
    (h₀ : v 0 = 0) (h₁ : v 1 = Fin.last r) : endEdge.{w} hx = chainEdgeTo x v h := by
  refine nerve.homEquiv.injective (Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun i => ?_)))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine (congrArg (fun f : op (chainOver.{w + 2} x) ⟶ op (chainOver ends) => f.unop.left 0)
    (homEquiv_legEdge (DeltaN.ActCell.cocone endPoints.{w + 2}) (barVertex hx))).trans
      (Eq.trans ?_ (homEquiv_chainEdgeTo v h).symm)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
  fin_cases j
  · exact h₀.symm
  · exact h₁.symm

end

section Restrictions

variable {k : Type w} [Field k] {N q r s : ℕ} {B : Collage k (Fin (N + 1))}
  {X : Diagram (chainShape.{w + 2} N) (RexOp.{w} k)} (ρ : PointReading B X)

/-- The reading of the restriction along a map of chains, for another name of its edge. -/
def PointReading.restrictIsoOf (x : Fin (r + 1) →o Fin (N + 1)) {y : Fin (q + 1) →o Fin (N + 1)}
    (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y)
    {a : Edge (chainVertex.{w + 2} x) (chainVertex y)} (ha : a = chainEdgeTo x t h) :
    ρ.spine (chainVertex x) ⋙ (X.map a).functor ≅ stepsAlong B t h ⋙ ρ.total y := by
  subst ha
  exact ρ.restrictIsoTo x t h

/-- The reading of restrictions is compatible with composition, for other names of the edges. -/
theorem PointReading.restrictIsoOf_comp (x : Fin (r + 1) →o Fin (N + 1))
    (t : Fin (q + 1) →o Fin (r + 1)) {z : Fin (s + 1) →o Fin (N + 1)}
    (v : Fin (s + 1) →o Fin (q + 1)) (h : (x.comp t).comp v = z)
    {a : Edge (chainVertex.{w + 2} x) (chainVertex z)} (ha : a = chainEdgeTo x (t.comp v) h)
    {b : Edge (chainVertex.{w + 2} (x.comp t)) (chainVertex z)}
    (hb : b = chainEdgeTo (x.comp t) v h) (T : Edge.CompStruct (chainEdge x t) b a)
    (e : CollagePoint (B.restrict x)) :
    (X.comp T).hom.natTrans.app ((ρ.spine (chainVertex x)).obj e) ≫
        (ρ.restrictIsoOf x (t.comp v) h ha).hom.app e =
      (X.map b).functor.map ((ρ.restrictIso (chainEdge x t)).hom.app e) ≫
        (ρ.restrictIsoOf (x.comp t) v h hb).hom.app (e.restrict t) := by
  subst ha hb
  exact ρ.restrictIsoTo_comp x t v h T e

end Restrictions

section Values

variable {k : Type w} [Field k] {q r : ℕ} {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)} (ρ : PointReading B X.as)
  {x : Fin (r + 1) →o Fin 3}

/-- The value of the cocone of end points at a point over a chain is the cell between the ends. -/
noncomputable def endIso (hx : IsBarChain x) (v : Fin 2 →o Fin (r + 1)) (h : x.comp v = ends)
    (h₀ : v 0 = 0) (h₁ : v 1 = Fin.last r) :
    spine (B.restrict x) ⋙ stepLeg ρ (endCocone X) hx ≅ stepsAlong B v h ⋙ ρ.total ends :=
  ρ.restrictIsoOf x v h (endEdge_eq hx v h h₀ h₁)

/-- A morphism that is composed with the inverse of an isomorphism. -/
theorem map_inv_comp_comp_eq {A D : Type*} [Category A] [Category D] (L : A ⥤ D) {P Q : A}
    (i : P ≅ Q) {y z : D} {c : L.obj P ⟶ y} {p : y ⟶ z} {p' : L.obj Q ⟶ z}
    (h : c ≫ p = L.map i.hom ≫ p') : (L.map i.inv ≫ c) ≫ p = p' := by
  rw [Category.assoc, h, ← L.map_comp_assoc, i.inv_hom_id, L.map_id, Category.id_comp]

/-- The cell between the ends does not change when a point is restricted. -/
theorem legIso_endIso (hx : IsBarChain x) (t : Fin (q + 1) →o Fin (r + 1))
    (hy : IsBarChain (x.comp t)) (v : Fin 2 →o Fin (q + 1)) (h : (x.comp t).comp v = ends)
    (h₀ : t 0 = 0) (h₁ : t (Fin.last q) = Fin.last r) (h₀' : v 0 = 0) (h₁' : v 1 = Fin.last q)
    (h₀'' : t.comp v 0 = 0) (h₁'' : t.comp v 1 = Fin.last r) (e : CollagePoint (B.restrict x)) :
    (legIso ρ (endCocone X) hx hy t rfl h₀ h₁).hom.app e ≫
        (endIso ρ hx (t.comp v) h h₀'' h₁'').hom.app e =
      (endIso ρ hy v h h₀' h₁').hom.app (e.restrict t) := by
  have T : Edge.CompStruct (chainEdgeTo.{w + 2} x t rfl) (endEdge hy) (endEdge hx) :=
    (barEdge_map hx hy t rfl h₀ h₁) ▸ legTriangle _ _
  have h₂ := Diagrams.cellAt_valueCocone (DeltaN.ActCell.cocone endPoints.{w + 2}) X.as
    (barEdge hx hy t rfl h₀ h₁) (barEdge_map hx hy t rfl h₀ h₁) T
  refine (congrArg (fun α => ((X.as.map (endEdge hy)).functor.map
    ((ρ.restrictIso (chainEdge x t)).inv.app e) ≫ (RexOp.Hom₂.natTrans (Iso.hom α)).app
      ((ρ.spine (chainVertex x)).obj e)) ≫ _) h₂).trans ?_
  exact map_inv_comp_comp_eq (X.as.map (endEdge hy)).functor ((ρ.restrictIso (chainEdge x t)).app e)
    (ρ.restrictIsoOf_comp x t v h (endEdge_eq hx (t.comp v) h h₀'' h₁'')
      (endEdge_eq hy v h h₀' h₁') T e)

/-! ### Composites of pairs -/

variable (B) in
/-- A cell between the ends as a family over the step of the chain `0, 2`. -/
def cellSpine : B.Cell 0 2 (by decide) ⥤ Spine (B.restrict ends) :=
  Functor.pi' fun i => match i with
    | 0 => 𝟭 _

variable (B) in
/-- The cell of a point between the ends. -/
def outerCell (v : Fin 2 →o Fin (r + 1)) (h : x.comp v = ends) :
    CollagePoint (B.restrict x) ⥤ B.Cell 0 2 (by decide) :=
  cellFunctor (B.restrict x) (v 0) (v 1) (v.monotone (by decide)) ⋙
    castCell B (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1) _ _

variable (B) in
/-- The cell between the ends is the family of cells over the step of the restriction. -/
def outerCellIso (v : Fin 2 →o Fin (r + 1)) (h : x.comp v = ends) :
    outerCell B v h ⋙ cellSpine B ≅ stepsAlong B v h :=
  NatIso.ofComponents (fun e => Pi.isoMk fun i => match i with
    | 0 => Iso.refl _) (by
      intro e e' f
      funext i
      match i with
      | 0 =>
        exact (Category.comp_id ((outerCell B v h).map f)).trans
          (Category.id_comp ((outerCell B v h).map f)).symm)

/-- The functor from the cells between the ends to the family at the chain `0, 2`. -/
def endTotal : B.Cell 0 2 (by decide) ⥤ (X.as.obj (chainVertex ends)).total :=
  cellSpine B ⋙ ρ.total ends

/-- The value of the cocone of end points at a point over a chain, as a cell. -/
noncomputable def outerCellValue (hx : IsBarChain x) (v : Fin 2 →o Fin (r + 1))
    (h : x.comp v = ends) (h₀ : v 0 = 0) (h₁ : v 1 = Fin.last r) :
    spine (B.restrict x) ⋙ stepLeg ρ (endCocone X) hx ≅ outerCell B v h ⋙ endTotal ρ :=
  endIso ρ hx v h h₀ h₁ ≪≫ Functor.isoWhiskerRight (outerCellIso B v h).symm (ρ.total ends)

/-- The value does not change when a point is restricted. -/
theorem legIso_outerCellValue (hx : IsBarChain x) (t : Fin (q + 1) →o Fin (r + 1))
    (hy : IsBarChain (x.comp t)) (v : Fin 2 →o Fin (q + 1)) (h : (x.comp t).comp v = ends)
    (h₀ : t 0 = 0) (h₁ : t (Fin.last q) = Fin.last r) (h₀' : v 0 = 0) (h₁' : v 1 = Fin.last q)
    (h₀'' : t.comp v 0 = 0) (h₁'' : t.comp v 1 = Fin.last r) (e : CollagePoint (B.restrict x)) :
    (legIso ρ (endCocone X) hx hy t rfl h₀ h₁).hom.app e ≫
        (outerCellValue ρ hx (t.comp v) h h₀'' h₁'').hom.app e =
      (outerCellValue ρ hy v h h₀' h₁').hom.app (e.restrict t) :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (legIso_endIso ρ hx t hy v h h₀ h₁ h₀' h₁' h₀'' h₁'' e))

/-- The composite of two successive cells. -/
def stepMul (C : Collage k (Fin 3)) : Spine C ⥤ C.Cell 0 2 (by decide) :=
  Functor.prod' (Pi.eval _ 0) (Pi.eval _ 1) ⋙
    Functor.uncurry.obj (C.comp (i := 0) (j := 1) (l := 2) (by decide) (by decide))

/-- The composite of the two successive cells of a point is its third cell. -/
def stepMulIso (C : Collage k (Fin 3)) : spine C ⋙ stepMul C ≅ cellFunctor C 0 2 (by decide) :=
  NatIso.ofComponents
    (fun e => CollagePoint.compIso e (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    fun f => (PointHom.comp_comm f (i := 0) (j := 1) (l := 2) (by decide) (by decide)).symm

variable {y : Fin 3 →o Fin 3}

variable (B) in
/-- The composite of the two cells over the steps of a chain of length two. -/
def mulCell (hy : IsBarChain y) : Spine (B.restrict y) ⥤ B.Cell 0 2 (by decide) :=
  stepMul (B.restrict y) ⋙ castCell B hy.zero hy.last _ _

/-- A chain of length two has the ends `0` and `2`. -/
theorem IsBarChain.comp_ends (hy : IsBarChain y) : y.comp ends = ends := by
  ext i
  fin_cases i
  · exact congrArg Fin.val hy.zero
  · exact congrArg Fin.val hy.last

variable (B) in
/-- The cell of a point between the ends is the composite of the cells over the steps. -/
def mulCellIso (hy : IsBarChain y) :
    spine (B.restrict y) ⋙ mulCell B hy ≅ outerCell B ends hy.comp_ends :=
  Functor.isoWhiskerRight (stepMulIso (B.restrict y)) (castCell B hy.zero hy.last _ _)

/-- The value of the cocone of end points at a pair of cells is their composite. -/
noncomputable def endMul (hy : IsBarChain y) :
    stepLeg ρ (endCocone X) hy ≅ mulCell B hy ⋙ endTotal ρ :=
  ((Functor.whiskeringLeft _ _ _).obj (spine (B.restrict y))).preimageIso
    (outerCellValue ρ hy ends hy.comp_ends rfl rfl ≪≫
      Functor.isoWhiskerRight (mulCellIso B hy).symm (endTotal ρ))

/-- The value at the pair of cells of a point. -/
theorem endMul_app (hy : IsBarChain y) (e : CollagePoint (B.restrict y)) :
    (endMul ρ hy).hom.app ((spine (B.restrict y)).obj e) =
      (outerCellValue ρ hy ends hy.comp_ends rfl rfl).hom.app e ≫
        (endTotal ρ).map ((mulCellIso B hy).inv.app e) :=
  congrArg (fun η => NatTrans.app η e)
    (((Functor.whiskeringLeft _ _ _).obj (spine (B.restrict y))).map_preimage _)

/-- A morphism that is composed with the images of an isomorphism and its inverse. -/
theorem comp_map_inv_comp_map_hom {A D : Type*} [Category A] [Category D] (L : A ⥤ D) {z : D}
    {P Q : A} (f : z ⟶ L.obj Q) (i : P ≅ Q) : (f ≫ L.map i.inv) ≫ L.map i.hom = f := by
  rw [Category.assoc, ← L.map_comp, i.inv_hom_id, L.map_id, Category.comp_id]

/-- A morphism from a composite of cells, for other names of the indices, given in two steps. -/
def castMulTo {P : Type} [Preorder P] (C : Collage k P) {i i' i'' j j' l l' l'' : P} (hi : i = i')
    (hj : j = j') (hl : l = l') (hi' : i' = i'') (hl' : l' = l'') {h : i ≤ j} {h' : j ≤ l}
    (h₁ : i' ≤ j') (h₁' : j' ≤ l') (h₂ : i'' ≤ l'') {X : C.Cell i j h} {Y : C.Cell j l h'}
    {Z : C.Cell i l (h.trans h')} (f : C.mul h h' X Y ⟶ Z) :
    (castCell C hi' hl' (h₁.trans h₁') h₂).obj
        (C.mul h₁ h₁' ((castCell C hi hj h h₁).obj X) ((castCell C hj hl h' h₁').obj Y)) ⟶
      (castCell C (hi.trans hi') (hl.trans hl') (h.trans h') h₂).obj Z := by
  subst hi hj hl hi' hl'
  exact f

/-- If the first three names do not change, the morphism is moved to the other names. -/
theorem castMulTo_refl {P : Type} [Preorder P] (C : Collage k P) {i i' j l l' : P} (hi : i = i')
    (hl : l = l') {h : i ≤ j} {h' : j ≤ l} (h₂ : i' ≤ l') {X : C.Cell i j h} {Y : C.Cell j l h'}
    {Z : C.Cell i l (h.trans h')} (f : C.mul h h' X Y ⟶ Z) :
    castMulTo C rfl rfl rfl hi hl h h' h₂ f = (castCell C hi hl (h.trans h') h₂).map f := by
  subst hi hl
  rfl

/-- The value of the cocone of end points at the cells of a point that belong to a cut is the cell
between the ends. -/
theorem legIso_endMul (hx : IsBarChain x) (t : Fin 3 →o Fin (r + 1)) (h : x.comp t = y)
    (hy : IsBarChain y) (h₀ : t 0 = 0) (h₁ : t 2 = Fin.last r)
    (h' : x.comp (t.comp ends) = ends) (h₀' : t.comp ends 0 = 0) (h₁' : t.comp ends 1 = Fin.last r)
    (e : CollagePoint (B.restrict x)) :
    (legIso ρ (endCocone X) hx hy t h h₀ h₁).hom.app e ≫
        (outerCellValue ρ hx (t.comp ends) h' h₀' h₁').hom.app e =
      (endMul ρ hy).hom.app ((stepsAlong B t h).obj e) ≫
        (endTotal ρ).map (castMulTo B (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
          (DFunLike.congr_fun h 2) hy.zero hy.last _ _ _
          (e.compIso (i := t 0) (j := t 1) (l := t 2) (t.monotone (by decide))
            (t.monotone (by decide))).hom) := by
  subst h
  refine (legIso_outerCellValue ρ hx t hy ends hy.comp_ends h₀ h₁ rfl rfl h₀' h₁' e).trans ?_
  have h₂ := endMul_app ρ hy (e.restrict t)
  have h₃ := castMulTo_refl B hy.zero hy.last (by decide) (e.compIso (i := t 0) (j := t 1)
    (l := t 2) (t.monotone (by decide)) (t.monotone (by decide))).hom
  refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ (endTotal ρ).map b) h₂ h₃).symm
  exact (comp_map_inv_comp_map_hom (endTotal ρ)
    ((outerCellValue ρ hy ends hy.comp_ends rfl rfl).hom.app (e.restrict t))
    ((mulCellIso B hy).app (e.restrict t))).symm

end Values

section Whisker

variable {k : Type w} [Field k]

/-- The 2-cells of the composite of a cocone and a 1-cell. -/
theorem cellAt_comp_constMap_app {K L : SSet.{w + 2}} {X : Diagrams L (RexOp.{w} k)}
    {Z Z' : RexOp.{w} k} {f : K ⟶ L} (F : Diagrams.restrictObj f X ⟶ Diagrams.const K Z)
    (g : Z ⟶ Z') {x y : K _⦋0⦌} (e : Edge x y) {e' : Edge (f.app _ x) (f.app _ y)}
    (h : e.map f = e') (p : (X.as.obj (f.app _ x)).total) :
    (Diagrams.cellAt (F ≫ Diagrams.constMap K g) e h).hom.natTrans.app p =
      g.functor.map ((Diagrams.cellAt F e h).hom.natTrans.app p) := by
  subst h
  exact (congrArg (fun α => NatTrans.app (RexOp.Hom₂.natTrans α) p)
    (Diagrams.cell_comp_constMap F g e)).trans (Category.id_comp _)

variable {B : Collage k (Fin 3)} {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)}
  (ρ : PointReading B X.as) {Z Z' : RexOp.{w} k} {q r : ℕ}
  (F : Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape Z) (g : Z ⟶ Z')

/-- The comparison of the values of the composite of a cocone and a 1-cell. -/
theorem legIso_comp_constMap {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x)
    {y : Fin (q + 1) →o Fin 3} (hy : IsBarChain y) (t : Fin (q + 1) →o Fin (r + 1))
    (h : x.comp t = y) (h₀ : t 0 = 0) (h₁ : t (Fin.last q) = Fin.last r)
    (e : CollagePoint (B.restrict x)) :
    (legIso ρ (F ≫ Diagrams.constMap _ g) hx hy t h h₀ h₁).hom.app e =
      g.functor.map ((legIso ρ F hx hy t h h₀ h₁).hom.app e) :=
  (congrArg (_ ≫ ·) (cellAt_comp_constMap_app F g (barEdge hx hy t h h₀ h₁)
    (barEdge_map hx hy t h h₀ h₁) ((ρ.spine (chainVertex x)).obj e))).trans
      (g.functor.map_comp _ _).symm

end Whisker

end ComparisonTheorems.TCPresentation
