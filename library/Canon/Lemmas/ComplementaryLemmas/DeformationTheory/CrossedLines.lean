import Canon.AlgebraicGeometry.Prestack.DeformationTheory
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.SquareZeroElements
import Canon.Lemmas.DerivedGeometry.FunctorPrestackPoints
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement

/-!
# The union of the axes of the plane has no cotangent space at the origin

The functor `A ↦ {(a, b) | a = 0 or b = 0}` has as tangent vectors at the origin those of the two
axes.  They are no module, so it has no cotangent space there.

## Main definitions and results

* `ComplementaryLemmas.DeformationTheory.functorEdge F e a`: the points of the prestack of a functor along
  a map of algebras.
* `ComplementaryLemmas.DeformationTheory.exists_deformation`: edges of points as deformations.
* `ComplementaryLemmas.DeformationTheory.exists_forall_isEmpty_edge_axes`: two deformations of the origin
  to which no third one maps.
* `ComplementaryLemmas.DeformationTheory.exists_forall_not_isStronglyInitial_axes`: at the origin no
  deformation is initial.
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial MonoidalCategory
open InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

variable (k : Type u) [CommRing k]

/-- The union of the two axes of the plane: the pairs of elements one of which is zero. -/
def axes : CommAlgCat.{u} k ⥤ Type u where
  obj A := {p : Bool → A // ∃ i, p i = 0}
  map f := ↾fun p => ⟨fun i => f.hom (p.1 i),
    p.2.imp fun _ h => (congrArg f.hom h).trans (map_zero _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {k}

/-- The coordinates of a point of the axes. -/
def coordinate (y : (functorPrestack (axes k)).points _⦋0⦌) (i : Bool) :
    ((y.1.1 : ComposableArrows (axes k).Elements 0).obj 0).1 :=
  ((y.1.1 : ComposableArrows (axes k).Elements 0).obj 0).2.1 i

/-- A coordinate that is zero stays zero. -/
theorem coordinate_eq_zero_of_edge {y y' : (functorPrestack (axes k)).points _⦋0⦌} (e : Edge y y')
    {i : Bool} (h : coordinate y i = 0) : coordinate y' i = 0 := by
  obtain ⟨s, rfl, rfl⟩ := e
  let x : ComposableArrows (axes k).Elements 1 := s.1.1
  have hx : ((axes k).map x.hom.1 (x.obj 0).2).1 i = (x.obj 1).2.1 i :=
    congrArg (fun z => z.1 i) x.hom.2
  refine hx.symm.trans ?_
  exact (congrArg x.hom.1.hom h).trans (map_zero _)

/-- The edge of points of a functor that starts at an element over a map of algebras. -/
def functorEdge (F : CommAlgCat.{u} k ⥤ Type u) (e : (animatedAlgebras k) _⦋1⦌)
    (a : F.obj ((animatedAlgebras.piZero k).app _ e : ComposableArrows (CommAlgCat.{u} k) 1).left) :
    (functorPrestack F).points _⦋1⦌ :=
  let c : ComposableArrows (CommAlgCat.{u} k) 1 := (animatedAlgebras.piZero k).app _ e
  ⟨(ComposableArrows.mk₁
      (CategoryOfElements.homMk ⟨c.left, a⟩ ⟨c.right, F.map c.hom a⟩ c.hom rfl), e),
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)⟩

/-- Its end depends on the image of the element alone. -/
theorem functorEdge_target {F : CommAlgCat.{u} k ⥤ Type u} {e : (animatedAlgebras k) _⦋1⦌}
    {a b : F.obj ((animatedAlgebras.piZero k).app _ e : ComposableArrows (CommAlgCat.{u} k) 1).left}
    (h : F.map ((animatedAlgebras.piZero k).app _ e : ComposableArrows (CommAlgCat.{u} k) 1).hom a =
      F.map ((animatedAlgebras.piZero k).app _ e : ComposableArrows (CommAlgCat.{u} k) 1).hom b) :
    (functorPrestack F).points.δ 0 (functorEdge F e a) =
      (functorPrestack F).points.δ 0 (functorEdge F e b) :=
  Subtype.ext (Prod.ext (ComposableArrows.ext₀ (congrArg (Sigma.mk _) h)) rfl)

section

variable (Y : Prestack k)

/-- The deformed point of a deformation of `y`. -/
def deformationsAt.start (y : Y.points _⦋0⦌) : deformationsAt Y y ⟶ Y.points :=
  (InfinityCat.fibre (deformations.point Y) y).ι ≫ pullback.fst _ _ ≫
    evalAt _ (stdSimplex.obj₀Equiv.symm 0)

variable {Y}

/-- An edge of points over the augmentation of a pair is a deformation of its end. -/
theorem exists_deformation (s : Y.points _⦋1⦌) (v : (animatedModules k) _⦋0⦌)
    (h : Y.proj.app _ s = SSet.yonedaEquiv (homOfVertex ((augmentation k).app _ v))) :
    ∃ w : (deformationsAt Y (Y.points.δ 0 s)) _⦋0⦌,
      (deformationsAt.start Y _).app _ w = Y.points.δ 1 s := by
  obtain ⟨w, hw, -⟩ := exists_pullback_vertex ((ihom (Δ[1] : SSet.{u + 1})).map Y.proj)
    (augmentation k) (diagramVertex (SSet.yonedaEquiv.symm s)) v (by
      rw [← diagramVertex_homOfVertex_eq ((augmentation k).app _ v),
        ← diagramVertex_homOfVertex_eq (((ihom _).map Y.proj).app _ _), homOfVertex_map,
        homOfVertex_diagramVertex_eq, SSet.yonedaEquiv_symm_comp, h, Equiv.symm_apply_apply])
  have hw' (i : Fin 2) : (evalAt Y.points (stdSimplex.obj₀Equiv.symm i)).app _
      ((pullback.fst _ _ : deformations Y ⟶ _).app _ w) =
        (SSet.yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm i) := by
    rw [hw, evalAt_app_diagramVertex]
  exact ⟨⟨w, (vertex_mem_fibre_iff _ _ _).2 ((hw' 1).trans (yonedaEquiv_symm_app_one s))⟩,
    (hw' 0).trans (yonedaEquiv_symm_app_zero s)⟩

end

variable (k) in
/-- **The union of the axes of the plane**: the tangent vectors of the two axes at the origin do not
come from one deformation. -/
theorem exists_forall_isEmpty_edge_axes [Nontrivial k] :
    ∃ (y : (functorPrestack (axes k)).points _⦋0⦌)
      (w : Bool → (deformationsAt (functorPrestack (axes k)) y) _⦋0⦌),
      ∀ v, ∃ i, IsEmpty (Edge v (w i)) := by
  let Y := functorPrestack (axes k)
  let V := animatedModules.ofModule (k := k) k k
  obtain ⟨e, he⟩ : ∃ e, e = SSet.yonedaEquiv (homOfVertex ((augmentation k).app _ V)) := ⟨_, rfl⟩
  let c : ComposableArrows (CommAlgCat.{u} k) 1 := (animatedAlgebras.piZero k).app _ e
  obtain ⟨m, hm, hm₀⟩ : ∃ m : c.left, c.hom.hom m = 0 ∧ m ≠ 0 := by
    by_contra! hc
    subst he
    exact not_injective_piZero_augmentation k k (homOfVertex_augmentation V)
      ((injective_iff_map_eq_zero _).2 hc)
  let s (i : Bool) : Y.points _⦋1⦌ :=
    functorEdge (axes k) e ⟨fun j => if j = i then m else 0, !i, by simp⟩
  let y : Y.points _⦋0⦌ := Y.points.δ 0 (functorEdge (axes k) e ⟨0, true, rfl⟩)
  have hs (i : Bool) : Y.points.δ 0 (s i) = y :=
    functorEdge_target (Subtype.ext (funext fun j => by
      change c.hom.hom (if j = i then m else 0) = c.hom.hom 0
      split_ifs
      exacts [hm.trans (map_zero _).symm, rfl]))
  have hw (i : Bool) : ∃ w : (deformationsAt Y y) _⦋0⦌,
      (deformationsAt.start Y y).app _ w = Y.points.δ 1 (s i) :=
    hs i ▸ exists_deformation (s i) V he
  choose w hw using hw
  refine ⟨y, w, fun v => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, coordinate ((deformationsAt.start Y y).app _ v) i = 0 :=
    ((((deformationsAt.start Y y).app _ v).1.1 : ComposableArrows (axes k).Elements 0).obj 0).2.2
  refine ⟨i, ⟨fun g => ?_⟩⟩
  have := coordinate_eq_zero_of_edge (g.map (deformationsAt.start Y y)) hi
  rw [hw] at this
  exact hm₀ ((if_pos rfl).symm.trans this)

variable (k) in
/-- The deformations of the origin of the axes have no initial object. -/
theorem exists_forall_not_isStronglyInitial_axes [Nontrivial k] :
    ∃ y : (functorPrestack (axes k)).points _⦋0⦌,
      ∀ v : (deformationsAt (functorPrestack (axes k)) y) _⦋0⦌, ¬ IsStronglyInitial v :=
  let ⟨y, w, h⟩ := exists_forall_isEmpty_edge_axes k
  ⟨y, fun v hv =>
    let ⟨i, _⟩ := h v
    let ⟨g⟩ := hv.nonempty_edge (w i)
    IsEmpty.false g⟩

end ComplementaryLemmas.DeformationTheory

end
