import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasTuples
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartTuplePoints
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Initial tuples give universal tuples of points

For a family of points `u i` with a strongly initial tuple in the tuples of their affines with
given entries, the initial tuples are universal tuples of points: the map of rings to any tuple of
legs is that of an edge from the initial one.

## Main definitions and results

* `DerivedGeometry.TuplePoints.ofInitial`: the universal tuples of a choice of initial tuples.
* `DerivedGeometry.Prestack.exists_tuplePoints`: universal tuples at smooth points, for a family
  of smooth points.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry

variable {Y : SSet.{u + 1}} {ι : Type (u + 1)} (u : ι → Y _⦋0⦌)

/-- A simplex of the atlas with known member, as a simplex of the affine of that member. -/
def atlasComponent {i : ι} {m : SimplexCategoryᵒᵖ} (y : (sliceUnion u).obj m) (h : y.1 = i) :
    (altSlice (SSet.const (u i) : Δ[0] ⟶ Y)).obj m :=
  h ▸ y.2

variable {u} in
theorem forget_atlasComponent {i : ι} {m : SimplexCategoryᵒᵖ} (y : (sliceUnion u).obj m)
    (h : y.1 = i) :
    (altSlice.forget (SSet.const (u i) : Δ[0] ⟶ Y)).app m (atlasComponent u y h) =
      (sliceUnion.proj u).app m y := by
  subst h
  rfl

variable {u} in
theorem sigma_atlasComponent {i : ι} {m : SimplexCategoryᵒᵖ} (y : (sliceUnion u).obj m)
    (h : y.1 = i) : (⟨i, atlasComponent u y h⟩ : (sliceUnion u).obj m) = y := by
  subst h
  rfl

variable {u} in
theorem atlasComponent_map {i : ι} {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    (y : (sliceUnion u).obj m) (h : y.1 = i) :
    atlasComponent u (i := i) ((sliceUnion u).map θ y) h =
      (altSlice (SSet.const (u i) : Δ[0] ⟶ Y)).map θ (atlasComponent u y h) := by
  subst h
  rfl

/-- The component at a position of the tuples of the atlas with members `l`. -/
noncomputable def atlasPartComponent (n : SimplexCategory) (l : Fin (n.len + 1) → ι)
    (p : Fin (n.len + 1)) :
    (atlasPart u n l : SSet.{u + 1}) ⟶ altSlice (SSet.const (u (l p)) : Δ[0] ⟶ Y) where
  app _ := ↾fun t => atlasComponent u (t.1.1.2 p) (t.2 p)
  naturality m m' θ := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    exact atlasComponent_map θ (t.1.1.2 p) (t.2 p)

@[reassoc]
theorem atlasPartComponent_forget (n : SimplexCategory) (l : Fin (n.len + 1) → ι)
    (p : Fin (n.len + 1)) :
    atlasPartComponent u n l p ≫ altSlice.forget (SSet.const (u (l p)) : Δ[0] ⟶ Y) =
      atlasPartImage u n l := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t => ?_
  exact (forget_atlasComponent (t.1.1.2 p) (t.2 p)).trans (t.1.2 p)

namespace TuplePoints

variable {u}

/-- The tuples of the atlas with the entries of a labelled tuple. -/
noncomputable abbrev part (u : ι → Y _⦋0⦌) (a : LabelledTuple.{u} ι) : SSet.{u + 1} :=
  (atlasPart u ⦋a.len⦌ a.label : SSet.{u + 1})

/-- The image of these tuples. -/
noncomputable abbrev partImage (u : ι → Y _⦋0⦌) (a : LabelledTuple.{u} ι) : part u a ⟶ Y :=
  atlasPartImage u ⦋a.len⦌ a.label

/-- The legs of a tuple. -/
noncomputable def legsOf (a : LabelledTuple.{u} ι) (t : (part u a) _⦋0⦌) (p : Fin (a.len + 1)) :
    PointOver u (a.label p) ((partImage u a).app _ t) :=
  ⟨(atlasPartComponent u ⦋a.len⦌ a.label p).app _ t,
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (atlasPartComponent_forget u ⦋a.len⦌ a.label p) (op ⦋0⦌)) t⟩

/-- Legs, as a tuple. -/
def tupleVertex (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌} (X : ∀ p, PointOver u (a.label p) z) :
    (part u a) _⦋0⦌ :=
  ⟨⟨(z, fun p => ⟨a.label p, (X p).1⟩), fun p => (X p).2⟩, fun _ => rfl⟩

theorem tupleVertex_legsOf (a : LabelledTuple.{u} ι) (t : (part u a) _⦋0⦌) :
    tupleVertex a (legsOf a t) = t :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun p => sigma_atlasComponent _ (t.2 p))))

/-- Tuples, moved along an arrow of labelled tuples. -/
noncomputable def partComap {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) : part u b ⟶ part u a where
  app _ := ↾fun t => ⟨⟨(t.1.1.1, fun p => t.1.1.2 (θ.toOrderHom p)),
    fun p => t.1.2 (θ.toOrderHom p)⟩, fun p => (t.2 (θ.toOrderHom p)).trans (θ.label_eq p)⟩
  naturality _ _ _ := rfl

/-- The two simplices of the atlas of a simplex of an overlap. -/
noncomputable def overlapLegs (u : ι → Y _⦋0⦌) (i j : ι) (m : SimplexCategoryᵒᵖ)
    (w : (overlap u i j : SSet.{u + 1}).obj m) : Fin 2 → (sliceUnion u).obj m :=
  Fin.cons ⟨i, w.1.2.1⟩ (Fin.cons ⟨j, w.1.2.2⟩ finZeroElim)

theorem overlapLegs_map (i j : ι) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    (w : (overlap u i j : SSet.{u + 1}).obj m) :
    overlapLegs u i j m' ((overlap u i j : SSet.{u + 1}).map θ w) =
      fun p => (sliceUnion u).map θ (overlapLegs u i j m w p) :=
  funext fun p => by fin_cases p <;> rfl

theorem overlapLegs_proj (i j : ι) {m : SimplexCategoryᵒᵖ}
    (w : (overlap u i j : SSet.{u + 1}).obj m) (p : Fin 2) :
    (sliceUnion.proj u).app m (overlapLegs u i j m w p) = w.1.1 := by
  fin_cases p
  · exact w.2.1
  · exact w.2.2

theorem overlapLegs_label (i j : ι) {m : SimplexCategoryᵒᵖ}
    (w : (overlap u i j : SSet.{u + 1}).obj m) (p : Fin 2) :
    (overlapLegs u i j m w p).1 = ![i, j] p := by
  fin_cases p <;> rfl

/-- The pairs of legs, as tuples. -/
noncomputable def overlapToPart (u : ι → Y _⦋0⦌) (i j : ι) :
    (overlap u i j : SSet.{u + 1}) ⟶ part u (LabelledTuple.pair i j) where
  app m := ↾fun w => ⟨⟨(w.1.1, overlapLegs u i j m w), overlapLegs_proj i j w⟩,
    overlapLegs_label i j w⟩
  naturality m m' θ := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (overlapLegs_map i j θ w)))

theorem tupleVertex_pairLegs {i j : ι} (w : (overlap u i j : SSet.{u + 1}) _⦋0⦌) :
    tupleVertex (LabelledTuple.pair i j) (pairLegs (overlap.fst w) (overlap.snd w)) =
      (overlapToPart u i j).app _ w := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun p => ?_)))
  fin_cases p <;> rfl

theorem sigma_legCast {i j : ι} {z : Y _⦋0⦌} (h : i = j) (x : PointOver u i z) :
    (⟨j, (legCast h x).1⟩ : (sliceUnion u).obj (op ⦋0⦌)) = ⟨i, x.1⟩ := by
  subst h
  rfl

theorem tupleVertex_tupleComap {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (b.label p) z) :
    tupleVertex a (tupleComap θ X) = (partComap θ).app _ (tupleVertex b X) :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ => sigma_legCast _ _)))

variable {k : Type u} [CommRing k] {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (q : Y ⟶ B) [Quasicategory Y]

omit [Quasicategory Y] in
/-- The identity edge gives the identity of rings. -/
theorem pointMap_id (y : Y _⦋0⦌) : pointMap π q (SSet.Edge.id y) = 𝟙 (pointRing π q y) :=
  (congrArg nerve.homEquiv (SSet.Edge.map_id _ _)).trans (nerve.homEquiv_id _)

omit [Quasicategory Y] in
/-- The map of rings depends only on the simplex of an edge. -/
theorem pointMap_heq_of_edge_eq {y z y' z' : Y _⦋0⦌} (e : SSet.Edge y z) (e' : SSet.Edge y' z')
    (h : e.edge = e'.edge) : pointMap π q e ≍ pointMap π q e' := by
  obtain rfl : y = y' := e.src_eq.symm.trans ((congrArg (Y.δ 1) h).trans e'.src_eq)
  obtain rfl : z = z' := e.tgt_eq.symm.trans ((congrArg (Y.δ 0) h).trans e'.tgt_eq)
  obtain rfl : e = e' := SSet.Edge.ext h
  rfl

omit [Quasicategory Y] in
/-- Edges out of a strongly initial point give one map of rings in the image. -/
theorem pointMap_map_eq {A : SSet.{u + 1}} [Quasicategory A] (g : A ⟶ Y) {x y : A _⦋0⦌}
    (hx : IsStronglyInitial x) (e e' : SSet.Edge x y) :
    pointMap π q (e.map g) = pointMap π q (e'.map g) := by
  obtain ⟨t⟩ := hx.nonempty_compStruct e (SSet.Edge.id y) e'
  have h := AffineOpenPoints.pointMap_comp π q (t.map g)
  rwa [show (SSet.Edge.id y).map g = SSet.Edge.id (g.app _ y) from SSet.Edge.map_id _ _,
    pointMap_id, Category.comp_id] at h

omit [Quasicategory Y] in
/-- The edge carried by the identity vertex of an affine is degenerate. -/
theorem slicePointEdge_identity (y : Y _⦋0⦌) :
    (slicePointEdge (altSlice.coconeVertexOf (p := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (SSet.const y) y (comp_const _ _) (comp_const _ _))).edge = (SSet.Edge.id y).edge := by
  exact (congrArg SSet.yonedaEquiv (comp_const _ _)).trans (SSet.yonedaEquiv_const_one y)

/-- A strongly initial point of the affine of a member carries an isomorphism of rings. -/
theorem bijective_projectionMap_of_isStronglyInitial {i : ι} {z : Y _⦋0⦌} (x : PointOver u i z)
    (hx : IsStronglyInitial x.1) : Function.Bijective (projectionMap π q u x) := by
  let v₀ : (altSlice (SSet.const (u i) : Δ[0] ⟶ Y)) _⦋0⦌ :=
    altSlice.coconeVertexOf (p := (SSet.const (u i) : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (SSet.const (u i)) (u i) (comp_const _ _) (comp_const _ _)
  have hv₀ : IsStronglyInitial v₀ := HomInitial.isStronglyInitial_identity (u i)
  let x₀ : PointOver u i (u i) := ⟨v₀, SSet.yonedaEquiv_const _⟩
  have h₀ : projectionMap π q u x₀ = RingHom.id _ :=
    congrArg (fun φ => φ.hom.toRingHom) ((eq_of_heq (pointMap_heq_of_edge_eq π q _
      (SSet.Edge.id (u i)) (slicePointEdge_identity (u i)))).trans (pointMap_id π q _))
  obtain ⟨s⟩ := hv₀.nonempty_edge x.1
  obtain ⟨s'⟩ := hx.nonempty_edge v₀
  let g : SSet.Edge (u i) z := SSet.Edge.mk _
    ((forgetEdge s).src_eq.trans (SSet.yonedaEquiv_const _)) ((forgetEdge s).tgt_eq.trans x.2)
  let g' : SSet.Edge z (u i) := SSet.Edge.mk _
    ((forgetEdge s').src_eq.trans x.2) ((forgetEdge s').tgt_eq.trans (SSet.yonedaEquiv_const _))
  have h₁ := projectionMap_comp π q u (x := x₀) (x' := x) s g rfl
  have h₂ := projectionMap_comp π q u (x := x) (x' := x₀) s' g' rfl
  have := (altSlice.leftFibrations_forget (SSet.const (u i) : Δ[0] ⟶ Y)).innerFibration
  have : Quasicategory (altSlice (SSet.const (u i) : Δ[0] ⟶ Y)) :=
    quasicategory_of_innerFibration (altSlice.forget (SSet.const (u i) : Δ[0] ⟶ Y))
  rw [h₀, RingHom.comp_id] at h₁
  have h₃ : pointMap π q g' ≫ pointMap π q g = 𝟙 _ := by
    obtain ⟨x, rfl⟩ := x
    obtain ⟨c, ⟨t⟩⟩ := exists_compStruct (E := altSlice (SSet.const (u i) : Δ[0] ⟶ Y)) s' s
    let f : SSet.Edge ((atlasMap u i).app _ x) ((atlasMap u i).app _ x) := c.map (atlasMap u i)
    have t' : SSet.Edge.CompStruct g' g f := (t.map (atlasMap u i)).ofEq rfl rfl rfl
    have hc : pointMap π q f = pointMap π q (SSet.Edge.id _) :=
      (pointMap_map_eq π q (atlasMap u i) hx c (SSet.Edge.id _)).trans
        (congrArg (pointMap π q) (SSet.Edge.map_id _ _))
    exact (AffineOpenPoints.pointMap_comp π q t').trans (hc.trans (pointMap_id π q _))
  rw [h₀] at h₂
  refine Function.bijective_iff_has_inverse.2
    ⟨(pointMap π q g').hom, fun r => (RingHom.congr_fun h₂ r).symm, fun r => ?_⟩
  rw [h₁]
  exact ConcreteCategory.congr_hom h₃ r

variable (hL : ∀ a : LabelledTuple.{u} ι, leftFibrations (partImage u a))
  (x : ∀ a : LabelledTuple.{u} ι, (part u a) _⦋0⦌) (hx : ∀ a, IsStronglyInitial (x a))

/-- The map of rings from an initial tuple to a tuple of legs. -/
noncomputable def ringMapOf (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (a.label p) z) :
    pointRing π q ((partImage u a).app _ (x a)) ⟶ pointRing π q z :=
  pointMap π q (((hx a).nonempty_edge (tupleVertex a X)).some.map (partImage u a))

include hL in
/-- The map of rings is that of any edge from the initial tuple. -/
theorem ringMapOf_heq (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (a.label p) z) {t : (part u a) _⦋0⦌} (h : tupleVertex a X = t)
    (e : SSet.Edge (x a) t) :
    ringMapOf π q x hx a X ≍ pointMap π q (e.map (partImage u a)) := by
  subst h
  have := (hL a).innerFibration
  have : Quasicategory (part u a) := quasicategory_of_innerFibration (partImage u a)
  exact heq_of_eq (pointMap_map_eq π q (partImage u a) (hx a) _ _)

include hL in
theorem ringMapOf_self (a : LabelledTuple.{u} ι) :
    ringMapOf π q x hx a (legsOf a (x a)) = 𝟙 _ :=
  (eq_of_heq (ringMapOf_heq π q hL x hx a _ (tupleVertex_legsOf a (x a))
    (SSet.Edge.id (x a)))).trans
      ((congrArg (pointMap π q) (SSet.Edge.map_id _ _)).trans (pointMap_id π q _))

include hL in
theorem ringMapOf_comap {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (b.label p) z) :
    ringMapOf π q x hx a (tupleComap θ X) =
      ringMapOf π q x hx a (tupleComap θ (legsOf b (x b))) ≫ ringMapOf π q x hx b X := by
  have := (hL a).innerFibration
  have : Quasicategory (part u a) := quasicategory_of_innerFibration (partImage u a)
  obtain ⟨e₁⟩ := (hx a).nonempty_edge ((partComap θ).app _ (x b))
  let e₂ := ((hx b).nonempty_edge (tupleVertex b X)).some.map (partComap θ)
  obtain ⟨e₃, ⟨t⟩⟩ := exists_compStruct e₁ e₂
  have h₁ := eq_of_heq (ringMapOf_heq π q hL x hx a (tupleComap θ (legsOf b (x b)))
    ((tupleVertex_tupleComap θ _).trans
      (congrArg ((partComap θ).app _) (tupleVertex_legsOf b (x b)))) e₁)
  have h₃ := eq_of_heq (ringMapOf_heq π q hL x hx a (tupleComap θ X)
    (tupleVertex_tupleComap θ X) e₃)
  rw [h₁, h₃]
  exact (AffineOpenPoints.pointMap_comp π q (t.map (partImage u a))).symm

omit [Quasicategory Y] in
theorem projectionMap_ringMapOf (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (a.label p) z) (p : Fin (a.len + 1)) :
    projectionMap π q u (X p) = (ringMapOf π q x hx a X).hom.toRingHom.comp
      (projectionMap π q u (legsOf a (x a) p)) :=
  projectionMap_comp π q u (x := legsOf a (x a) p) (x' := X p)
    (((hx a).nonempty_edge (tupleVertex a X)).some.map (atlasPartComponent u ⦋a.len⦌ a.label p))
    _ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (atlasPartComponent_forget u ⦋a.len⦌ a.label p) (op ⦋1⦌)) _)

omit [Quasicategory Y] in
/-- The components of tuples of length one are isomorphisms. -/
theorem isIso_atlasPartComponent_vertex (i : ι) :
    IsIso (atlasPartComponent u ⦋(LabelledTuple.vertex.{u} i).len⦌ (fun _ => i) 0) := by
  have : ∀ m, IsIso ((atlasPartComponent u ⦋0⦌ (fun _ => i) 0).app m) := fun m =>
    (isIso_iff_bijective _).2 ⟨fun t t' h => ?_, fun y => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · have h' : t.1.1.2 0 = t'.1.1.2 0 :=
      (sigma_atlasComponent _ (t.2 0)).symm.trans
        ((congrArg (Sigma.mk i) h).trans (sigma_atlasComponent _ (t'.2 0)))
    exact Subtype.ext (Subtype.ext (Prod.ext
      ((t.1.2 0).symm.trans ((congrArg ((sliceUnion.proj u).app m) h').trans (t'.1.2 0)))
      (funext fun p => by rw [Fin.eq_zero p]; exact h')))
  · exact ⟨⟨⟨((altSlice.forget (SSet.const (u i) : Δ[0] ⟶ Y)).app m y, fun _ => ⟨i, y⟩),
      fun _ => rfl⟩, fun _ => rfl⟩, rfl⟩

omit [Quasicategory Y] in
theorem isPairMap_ringMapOf (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (a.label p) z) (p p' : Fin (a.len + 1)) :
    IsPairMap π q u (legsOf a (x a) p) (legsOf a (x a) p') (X p) (X p')
      (ringMapOf π q x hx a X) := by
  let c := atlasPartComponent u ⦋a.len⦌ a.label
  let P : part u a ⟶ overlap u (a.label p) (a.label p') :=
    Subcomplex.lift (lift (partImage u a) (lift (c p) (c p'))) (by
      rintro m _ ⟨t, rfl⟩
      exact ⟨(forget_atlasComponent (t.1.1.2 p) (t.2 p)).trans (t.1.2 p),
        (forget_atlasComponent (t.1.1.2 p') (t.2 p')).trans (t.1.2 p')⟩)
  exact ⟨((hx a).nonempty_edge (tupleVertex a X)).some.map P, rfl⟩

include hL in
theorem ringMapOf_edge {i j : ι} (w w' : (overlap u i j : SSet.{u + 1}) _⦋0⦌)
    (e : SSet.Edge w w') :
    ringMapOf π q x hx (LabelledTuple.pair i j) (pairLegs (overlap.fst w') (overlap.snd w')) =
      ringMapOf π q x hx (LabelledTuple.pair i j) (pairLegs (overlap.fst w) (overlap.snd w)) ≫
        pointMap π q (overlap.edge e) := by
  let a := LabelledTuple.pair.{u} i j
  have := (hL a).innerFibration
  have : Quasicategory (part u a) := quasicategory_of_innerFibration (partImage u a)
  obtain ⟨e₁⟩ := (hx a).nonempty_edge ((overlapToPart u i j).app _ w)
  obtain ⟨e₃, ⟨t⟩⟩ := exists_compStruct e₁ (e.map (overlapToPart u i j))
  rw [eq_of_heq (ringMapOf_heq π q hL x hx a _ (tupleVertex_pairLegs w) e₁),
    eq_of_heq (ringMapOf_heq π q hL x hx a _ (tupleVertex_pairLegs w') e₃)]
  exact (AffineOpenPoints.pointMap_comp π q (t.map (partImage u a))).symm

/-- **Initial tuples are universal tuples of points.** -/
noncomputable def ofInitial : TuplePoints π q u where
  base a := (partImage u a).app _ (x a)
  leg a := legsOf a (x a)
  ringMap a := ringMapOf π q x hx a
  ringMap_self := ringMapOf_self π q hL x hx
  ringMap_comap θ := ringMapOf_comap π q hL x hx θ
  projectionMap_eq a _ := projectionMap_ringMapOf π q x hx a
  bijective_projectionMap i := by
    have := isIso_atlasPartComponent_vertex (u := u) i
    exact bijective_projectionMap_of_isStronglyInitial π q _
      ((isStronglyInitial_app_iff_of_isIso _ _).2 (hx _))
  isPairMap a _ := isPairMap_ringMapOf π q x hx a
  ringMap_edge := ringMapOf_edge π q hL x hx

end TuplePoints

namespace Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌}

/-- **A family of smooth points has universal tuples of points, at smooth points**, each the image
of a strongly initial tuple of the affines of its entries. -/
theorem exists_tuplePoints (hv : ∀ i, IsSmoothPoint Y (v i)) :
    ∃ P : TuplePoints (animatedAlgebras.piZero k) Y.proj v,
      ∀ a, IsSmoothPoint Y (P.base a) ∧ ∃ x : (TuplePoints.part v a) _⦋0⦌,
        IsStronglyInitial x ∧ (TuplePoints.partImage v a).app _ x = P.base a ∧
        TuplePoints.tupleVertex a (P.leg a) = x := by
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  choose hL x hx hxs using fun a : LabelledTuple.{u} ι =>
    exists_atlasTuple_points hv ⦋a.len⦌ a.label
  exact ⟨TuplePoints.ofInitial _ _ hL x hx,
    fun a => ⟨hxs a, x a, hx a, rfl, TuplePoints.tupleVertex_legsOf a (x a)⟩⟩

end Prestack

end DerivedGeometry
