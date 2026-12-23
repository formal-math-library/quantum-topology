/-
The values of a cocone under the bar construction at the points of a collage.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Relative
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Algebra
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RelativeTensor.BarCocones
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex

/-!
# Cocones under the bar construction and points of a collage

Let a diagram of finite families of finitely cocomplete categories on the chains of elements of
`[2]` be written by a collage `B` on `[2]`.  The chains from `0` to `2` without gaps form the shape
of the two-sided bar construction.  A cocone under the restriction of the diagram to them has a
value at every point of `B` over such a chain, which does not change when the point is restricted.

## Main definitions

* `ComparisonTheorems.TCPresentation.barInclusion`: the inclusion of the shape of the bar construction in
  the chains of elements of `[2]`.
* `ComparisonTheorems.TCPresentation.stepLeg`: the values of a cocone on the cells over the steps of a
  chain.
* `ComparisonTheorems.TCPresentation.legIso`: they do not change when a point is restricted.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Opposite Bicategory Canon InfinityCat DeltaN
open Published2.DuskinNerve FurtherNotions.CompositeChains

namespace ComparisonTheorems.TCPresentation

/-- A triangle in the nerve of a category is determined by its edges. -/
theorem subsingleton_compStruct {C : Type u} [Category.{v} C] {x y z : (nerve C) _⦋0⦌}
    (e : Edge x y) (f : Edge y z) (g : Edge x z) : Subsingleton (Edge.CompStruct e f g) where
  allEq t t' := Edge.CompStruct.ext (by
    have h₀ := (nerve.δ₂_zero t.simplex).symm.trans ((t.d₀.trans t'.d₀.symm).trans
      (nerve.δ₂_zero t'.simplex))
    have h₂ := (nerve.δ₂_two t.simplex).symm.trans ((t.d₂.trans t'.d₂.symm).trans
      (nerve.δ₂_two t'.simplex))
    exact ComposableArrows.ext₂_of_arrow (ComposableArrows.arrowEquiv.symm.injective h₂)
      (ComposableArrows.arrowEquiv.symm.injective h₀))

namespace Diagrams

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {X : Diagrams L B} {Z : B}
  {g : K ⟶ L} (F : restrictObj g X ⟶ const K Z)

/-- The 2-cell of a cocone under a restricted diagram, for another name of the edge. -/
def cellAt {x y : K _⦋0⦌} (E : Edge x y) {e : Edge (g.app _ x) (g.app _ y)} (h : E.map g = e) :
    X.as.map e ≫ leg F y ≅ leg F x :=
  h ▸ cell F E

/-- The 2-cells of a cocone under a restricted diagram on the edges of a triangle are compatible,
for other names of the edges. -/
theorem cellAt_comp {x y z : K _⦋0⦌} {E : Edge x y} {E' : Edge y z} {E'' : Edge x z}
    (T : Edge.CompStruct E E' E'') {e : Edge (g.app _ x) (g.app _ y)}
    {e' : Edge (g.app _ y) (g.app _ z)} {e'' : Edge (g.app _ x) (g.app _ z)} (h : E.map g = e)
    (h' : E'.map g = e') (h'' : E''.map g = e'') (hs : Subsingleton (Edge.CompStruct e e' e''))
    (t : Edge.CompStruct e e' e'') :
    (X.as.comp t).hom ▷ leg F z ≫ (cellAt F E'' h'').hom =
      (α_ _ _ _).hom ≫ X.as.map e ◁ (cellAt F E' h').hom ≫ (cellAt F E h).hom := by
  subst h h' h''
  obtain rfl : t = T.map g := Subsingleton.elim _ _
  exact cell_comp F T

end Diagrams

/-! ### The shape of the bar construction -/

section BarShape

variable {q r : ℕ}

/-- The inclusion of the shape of the bar construction in the chains of elements of `[2]`. -/
def barInclusion : barShape.{u} ⟶ chainShape.{u} 2 :=
  nerveMap (ActCell.toOver endPoints.{u}).op

/-- The edge from a chain to its restriction, for another name of the restriction. -/
def chainEdgeTo {N : ℕ} (x : Fin (r + 1) →o Fin (N + 1)) {y : Fin (q + 1) →o Fin (N + 1)}
    (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y) :
    Edge (chainVertex.{u} x) (chainVertex y) :=
  h ▸ chainEdge x t

/-- The edges of the bar construction are restrictions of chains. -/
theorem barEdge_map {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) {y : Fin (q + 1) →o Fin 3}
    (hy : IsBarChain y) (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y) (h₀ : t 0 = 0)
    (h₁ : t (Fin.last q) = Fin.last r) :
    (barEdge.{u} hx hy t h h₀ h₁).map barInclusion = chainEdgeTo x t h := by
  subst h
  exact Edge.ext (InfinityCat.nerveMap_app_mk₁ _ _)

end BarShape

/-! ### Cells over the steps of a chain -/

section Steps

variable {k : Type w} [Field k]

/-- The cells between two indices, for other names of the indices. -/
def castCell {P : Type} [Preorder P] (B : Collage k P) {i i' j j' : P} (hi : i = i') (hj : j = j')
    (h : i ≤ j) (h' : i' ≤ j') : B.Cell i j h ⥤ B.Cell i' j' h' := by
  subst hi hj
  exact 𝟭 _

variable {N q r s : ℕ} (B : Collage k (Fin (N + 1)))

/-- The cells over the steps of a restriction of a point. -/
def stepsAlong {x : Fin (r + 1) →o Fin (N + 1)} {y : Fin (q + 1) →o Fin (N + 1)}
    (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y) :
    CollagePoint (B.restrict x) ⥤ Spine (B.restrict y) :=
  Functor.pi' fun i => cellFunctor (B.restrict x) (t i.castSucc) (t i.succ)
      (t.monotone Fin.castSucc_lt_succ.le) ⋙
    castCell B (DFunLike.congr_fun h i.castSucc) (DFunLike.congr_fun h i.succ) _ _

variable {B} {X : Diagram (chainShape.{w + 2} N) (RexOp.{w} k)}

/-- The functor from the cells over the steps of a chain to the product of the family at the
chain. -/
def CellReading.total (ρ : CellReading B X) (x : Fin (r + 1) →o Fin (N + 1)) :
    Spine (B.restrict x) ⥤ (X.obj (chainVertex x)).total :=
  Functor.pi' fun i => Pi.eval _ (Fin.cast (ρ.size_eq (chainVertex x)) i) ⋙ ρ.cell (chainVertex x) i

namespace PointReading

variable (ρ : PointReading B X)

/-- The reading of the restriction along a map of chains, for another name of the restriction. -/
def restrictIsoTo (x : Fin (r + 1) →o Fin (N + 1)) {y : Fin (q + 1) →o Fin (N + 1)}
    (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y) :
    ρ.spine (chainVertex x) ⋙ (X.map (chainEdgeTo x t h)).functor ≅
      stepsAlong B t h ⋙ ρ.total y := by
  subst h
  exact ρ.restrictIso (chainEdge x t)

/-- The reading of restrictions is compatible with composition, for another name of the composite
restriction. -/
theorem restrictIsoTo_comp (x : Fin (r + 1) →o Fin (N + 1)) (t : Fin (q + 1) →o Fin (r + 1))
    {z : Fin (s + 1) →o Fin (N + 1)} (v : Fin (s + 1) →o Fin (q + 1)) (h : (x.comp t).comp v = z)
    (T : Edge.CompStruct (chainEdge x t) (chainEdgeTo (x.comp t) v h) (chainEdgeTo x (t.comp v) h))
    (e : CollagePoint (B.restrict x)) :
    (X.comp T).hom.natTrans.app ((ρ.spine (chainVertex x)).obj e) ≫
        (ρ.restrictIsoTo x (t.comp v) h).hom.app e =
      (X.map (chainEdgeTo (x.comp t) v h)).functor.map
          ((ρ.restrictIso (chainEdge x t)).hom.app e) ≫
        (ρ.restrictIsoTo (x.comp t) v h).hom.app (e.restrict t) := by
  subst h
  refine (ρ.restrictIso_comp T e).trans (congrArg (_ ≫ ·) ?_)
  exact (congrArg (_ ≫ ·) ((ρ.spine _).map_id _)).trans (Category.comp_id _)

end PointReading

end Steps

/-! ### Values of cocones -/

section Legs

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)} (ρ : PointReading B X.as) {Z : RexOp.{w} k}
  {q r s : ℕ} (F : Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape Z)

/-- The value of a cocone on the cells over the steps of a chain. -/
def stepLeg {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) : Spine (B.restrict x) ⥤ Z.total :=
  ρ.total x ⋙ (Diagrams.leg F (barVertex hx)).functor

/-- The value of a cocone at a point over a chain does not change when the point is restricted. -/
def legIso {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) {y : Fin (q + 1) →o Fin 3}
    (hy : IsBarChain y) (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y) (h₀ : t 0 = 0)
    (h₁ : t (Fin.last q) = Fin.last r) :
    stepsAlong B t h ⋙ stepLeg ρ F hy ≅ spine (B.restrict x) ⋙ stepLeg ρ F hx :=
  Functor.isoWhiskerRight (ρ.restrictIsoTo x t h).symm (Diagrams.leg F (barVertex hy)).functor ≪≫
    Functor.isoWhiskerLeft (ρ.spine (chainVertex x)) (natIso
      (Diagrams.cellAt F (barEdge hx hy t h h₀ h₁) (barEdge_map hx hy t h h₀ h₁)))

/-- The compatibility of two isomorphisms that are built from isomorphisms in two steps. -/
theorem map_inv_comp_eq {A D : Type*} [Category A] [Category D] (L : A ⥤ D) {P Q R S : A}
    (f : P ≅ S) (g : Q ≅ S) (a : R ≅ Q) (m : R ⟶ P) (h : m ≫ f.hom = a.hom ≫ g.hom) {x y w : D}
    {c : L.obj P ⟶ w} {c' : L.obj R ⟶ x} {c'' : L.obj Q ⟶ y} (b : x ≅ y) {d : x ⟶ w}
    (h' : L.map m ≫ c = c' ≫ d) (h'' : L.map a.hom ≫ c'' = c' ≫ b.hom) :
    L.map f.inv ≫ c = (L.map g.inv ≫ c'') ≫ b.inv ≫ d := by
  have h₁ : f.inv = g.inv ≫ a.inv ≫ m := by
    rw [Iso.eq_inv_comp, Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h₂ : c'' = L.map a.inv ≫ c' ≫ b.hom := by
    rw [← h'', ← Category.assoc, ← L.map_comp, a.inv_hom_id, L.map_id, Category.id_comp]
  rw [h₁, h₂, L.map_comp, L.map_comp]
  simp [h']

/-- When a point is restricted in two steps, the comparisons of the values of a cocone are
composed. -/
theorem legIso_comp {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) {z : Fin (s + 1) →o Fin 3}
    (hz : IsBarChain z) (t : Fin (q + 1) →o Fin (r + 1)) (hy : IsBarChain (x.comp t))
    (v : Fin (s + 1) →o Fin (q + 1)) (h : (x.comp t).comp v = z) (h₀ : t 0 = 0)
    (h₁ : t (Fin.last q) = Fin.last r) (h₀' : v 0 = 0) (h₁' : v (Fin.last s) = Fin.last q)
    (h₀'' : t.comp v 0 = 0) (h₁'' : t.comp v (Fin.last s) = Fin.last r)
    (e : CollagePoint (B.restrict x)) :
    (legIso ρ F hx hz (t.comp v) h h₀'' h₁'').hom.app e =
      (legIso ρ F hy hz v h h₀' h₁').hom.app (e.restrict t) ≫
        (legIso ρ F hx hy t rfl h₀ h₁).hom.app e := by
  obtain ⟨T⟩ : Nonempty (Edge.CompStruct (barEdge.{w + 2} hx hy t rfl h₀ h₁)
      (barEdge hy hz v h h₀' h₁') (barEdge hx hz (t.comp v) h h₀'' h₁'')) :=
    (nerve.nonempty_compStruct_iff _ _ _).2 rfl
  obtain ⟨T'⟩ : Nonempty (Edge.CompStruct (chainEdgeTo.{w + 2} x t rfl)
      (chainEdgeTo (x.comp t) v h) (chainEdgeTo x (t.comp v) h)) := by
    rw [← barEdge_map hx hy t rfl h₀ h₁, ← barEdge_map hy hz v h h₀' h₁',
      ← barEdge_map hx hz (t.comp v) h h₀'' h₁'']
    exact ⟨T.map barInclusion⟩
  have h₂ := Diagrams.cellAt_comp F T (barEdge_map hx hy t rfl h₀ h₁)
    (barEdge_map hy hz v h h₀' h₁') (barEdge_map hx hz (t.comp v) h h₀'' h₁'')
    (subsingleton_compStruct _ _ _) T'
  have h₃ := congrArg (fun η => RexOp.Hom₂.natTrans η |>.app ((ρ.spine (chainVertex x)).obj e)) h₂
  have h₄ := ρ.restrictIsoTo_comp x t v h T' e
  exact map_inv_comp_eq (Diagrams.leg F (barVertex hz)).functor
    ((ρ.restrictIsoTo x (t.comp v) h).app e) ((ρ.restrictIsoTo (x.comp t) v h).app (e.restrict t))
    ((X.as.map (chainEdgeTo (x.comp t) v h)).functor.mapIso
      ((ρ.restrictIso (chainEdge x t)).app e)) _ h₄
    ((Diagrams.leg F (barVertex hy)).functor.mapIso ((ρ.restrictIso (chainEdge x t)).app e))
    (h₃.trans (Category.id_comp _))
    ((Diagrams.cellAt F (barEdge hy hz v h h₀' h₁')
      (barEdge_map hy hz v h h₀' h₁')).hom.natTrans.naturality _)

end Legs

end ComparisonTheorems.TCPresentation
