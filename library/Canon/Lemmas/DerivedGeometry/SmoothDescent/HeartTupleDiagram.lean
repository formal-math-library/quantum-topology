import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedFlat
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartFamilyEdges
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartTupleRings
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.SmoothDiagram
import Canon.Lemmas.DerivedGeometry.SmoothDescent.TupleDiagram

/-!
# The diagram of initial tuples of an atlas, on labelled tuples

The initial dg tuples of a smooth atlas form a diagram of smooth dg points on labelled tuples
along which sheaves descend, given flat descent.  The tuples of its images are universal tuples of
points, their rings are the homology in degree zero of its algebras, and it is flat out of the
one-entry tuples.

## Main results

* `DerivedGeometry.Prestack.exists_heartDiagram`: the diagram.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open InfinityCat.MappingFamily (family toBase toFamily isPullback_toFamily_toBase)

noncomputable section

namespace DerivedGeometry

namespace LabelledTuple

variable {ι : Type (u + 1)}

/-- Labelled tuples, as labelled simplices. -/
def toIndex : LabelledTuple.{u} ι ⥤ LabelledIndex smallSimplices.{u + 1} ι where
  obj a := ⟨AsSmall.up.obj ⦋a.len⦌, a.label⟩
  map θ := ⟨AsSmall.up.map (SimplexCategory.Hom.mk θ.toOrderHom), θ.label_eq⟩

/-- Labelled simplices, as labelled tuples. -/
def ofIndex : LabelledIndex smallSimplices.{u + 1} ι ⥤ LabelledTuple.{u} ι where
  obj j := ⟨(smallSimplices.obj j.obj).len, j.label⟩
  map g := ⟨(smallSimplices.map g.1).toOrderHom, g.2⟩

/-- The two descriptions are isomorphic. -/
theorem isIso_nerveMap_toIndex :
    IsIso (nerveMap (toIndex (ι := ι)) :
      (nerve (LabelledTuple.{u} ι) : SSet.{u + 1}) ⟶ nerve (LabelledIndex smallSimplices.{u + 1} ι)) :=
  ⟨nerveMap ofIndex, rfl, rfl⟩

end LabelledTuple

namespace Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌}

/-- The tuples over the dg points with the entries of a labelled tuple. -/
abbrev dgPart (v : ι → Y.points _⦋0⦌) (a : LabelledTuple.{u} ι) : SSet.{u + 1} :=
  (labelledTuples smallSimplices (toBase (sliceUnion.proj v) (dgPoints.point Y))
    (familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y))
    (fun _ _ => rfl)).obj (op (LabelledTuple.toIndex.obj a))

/-- The image of these tuples. -/
abbrev dgPartImage (v : ι → Y.points _⦋0⦌) (a : LabelledTuple.{u} ι) :
    dgPart v a ⟶ (dgPoints Y : SSet.{u + 1}) :=
  (labelledTuplesImage smallSimplices (toBase (sliceUnion.proj v) (dgPoints.point Y))
    (familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y))
    (fun _ _ => rfl)).app (op (LabelledTuple.toIndex.obj a))

/-- A tuple over the dg points, as a tuple of points. -/
def dgPartPoint (v : ι → Y.points _⦋0⦌) (a : LabelledTuple.{u} ι) :
    dgPart v a ⟶ TuplePoints.part v a where
  app m := ↾fun w => ⟨⟨((dgPoints.point Y).app m w.1.1.1, fun p => (w.1.1.2 p).1.1),
    fun p => (w.1.1.2 p).2.trans (congrArg ((dgPoints.point Y).app m) (w.1.2 p))⟩, w.2⟩
  naturality m m' θ := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    exact NatTrans.naturality_apply (dgPoints.point Y) θ _

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Initial tuples over the dg points give initial tuples of points. -/
theorem isStronglyInitial_dgPartPoint (hT : InfinityCat.IsEquivalence (toAnimated k))
    {a : LabelledTuple.{u} ι} (hL : leftFibrations (TuplePoints.partImage v a))
    {x : (dgPart v a) _⦋0⦌} (hx : IsStronglyInitial x) :
    IsStronglyInitial ((dgPartPoint v a).app _ x) := by
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have ht : InfinityCat.IsEquivalence (dgPoints.point Y) := isEquivalence_dgPoints_fst hT Y
  obtain ⟨-, -, G, -, hG⟩ := id ht
  let j := LabelledTuple.toIndex.obj a
  let p := labelledPartImage (e := smallSimplices) (c := atlasLabel v) (fun _ _ => rfl)
    (sliceUnion.proj v) j
  have hp : leftFibrations p := hL
  obtain ⟨hm, -⟩ := (SSet.leftFibrations.isCoCartesianFibration hp)
    |>.exists_isEquivalence_lift_of_isPullback (isPullback_toFamily_toBase p (dgPoints.point Y))
      ht hG.symm
  have := isIso_labelledPartBaseChange (e := smallSimplices) (c := atlasLabel v) (fun _ _ => rfl)
    (sliceUnion.proj v) (dgPoints.point Y) j
  let β := labelledPartBaseChange (e := smallSimplices) (c := atlasLabel v) (fun _ _ => rfl)
    (sliceUnion.proj v) (dgPoints.point Y) j
  obtain ⟨w, rfl⟩ : ∃ w, β.app (op ⦋0⦌) w = x :=
    ((isIso_iff_bijective (β.app (op ⦋0⦌))).1 inferInstance).2 x
  have hw := (isStronglyInitial_app_iff_of_isIso β w).1 hx
  refine (congrArg IsStronglyInitial (?_ : _ = (toFamily p (dgPoints.point Y)).app (op ⦋0⦌) w)).mpr
    (hm.isStronglyInitial_app hw)
  exact Subtype.ext (Subtype.ext (Prod.ext w.2.symm rfl))

/-- A map of semifree algebras under a flat edge of dg points is flat. -/
theorem isFlatMap_of_isFlat_point {z : (dgPoints Y : SSet.{u + 1}) _⦋1⦌}
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app (op ⦋1⦌) z)
    (h : animatedAlgebras.IsFlat ((dgPoints.point Y ≫ Y.proj).app (op ⦋1⦌) z)) :
    CommDGAlgCat.IsFlatMap φ := by
  refine isFlatMap_of_isFlat φ ?_
  rw [hφ]
  exact Eq.mp (congrArg animatedAlgebras.IsFlat z.2) h

/-- **The arrows out of one-entry tuples are smooth.** -/
theorem isSmooth_dgPart_edge (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hv : ∀ i, IsSmoothPoint Y (v i)) {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) (ha : a.len = 0)
    {x : (dgPart v a) _⦋0⦌} (hx : IsStronglyInitial x) {y : (dgPart v b) _⦋0⦌}
    (hy : IsStronglyInitial y)
    (e : SSet.Edge x (((labelledTuples smallSimplices _ _ _).map
      (LabelledTuple.toIndex.map θ).op).app _ y)) :
    animatedAlgebras.IsSmooth ((dgPoints.point Y ≫ Y.proj).app _
      ((dgPartImage v a).app _ e.edge)) := by
  let j' : LabelledIndex semiSimplices.{u + 1} ι := ⟨AsSmall.up.obj ⟨a.len⟩, a.label⟩
  let l' : LabelledIndex semiSimplices.{u + 1} ι := ⟨AsSmall.up.obj ⟨b.len⟩, b.label⟩
  have hs : StrictMono θ.toOrderHom := fun p q h => by
    have := p.2
    have := q.2
    have : (p : ℕ) < q := h
    omega
  let g : j' ⟶ l' := ⟨semiHom (i := j'.obj) (j := l'.obj) θ.toOrderHom hs,
    fun p => (congrArg b.label (semiHom_apply _ _ _)).trans (θ.label_eq p)⟩
  refine isSmooth_tupleEdge hT hv g e.edge
    (Eq.mpr (congrArg IsStronglyInitial e.src_eq) hx) y hy (e.tgt_eq.trans ?_)
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun p => ?_)))
  exact congrArg y.1.1.2 (semiHom_apply (i := j'.obj) (j := l'.obj) θ.toOrderHom hs p).symm

/-- **The diagram of initial tuples on labelled tuples.**  Sheaves descend along it, it lies over
smooth points, the rings of the universal tuples at its images are the homology in degree zero of
its algebras by the identification of components, its arrows are images of edges to the restricted
tuples, and the one-entry tuples are flat roots. -/
theorem exists_heartDiagram (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    [Small.{u} ι] (hv : IsSmoothAtlas Y v) :
    ∃ (j : nerve (LabelledTuple.{u} ι) ⟶ (dgPoints Y : SSet.{u + 1}))
      (P : TuplePoints (animatedAlgebras.piZero k) Y.proj v)
      (D : DiagramRings (j ≫ dgPoints.algebra Y) P.rings),
      FlatRoots (j ≫ dgPoints.algebra Y) {a | a.len = 0} ∧
      (∀ a, (dgPoints.point Y).app _ (j.app (op ⦋0⦌) (nerveEquiv.symm a)) = P.base a) ∧
      (∀ a, IsSmoothPoint Y (P.base a)) ∧
      (∀ a, ∃ x : (TuplePoints.part v a) _⦋0⦌, IsStronglyInitial x ∧
        TuplePoints.tupleVertex a (P.leg a) = x) ∧
      (∀ {a b : LabelledTuple.{u} ι} (θ : a ⟶ b),
        ∃ e : SSet.Edge (TuplePoints.tupleVertex a (P.leg a))
            (TuplePoints.tupleVertex a (tupleComap θ (P.leg b))),
          (TuplePoints.partImage v a).app _ e.edge =
            (dgPoints.point Y).app _ (j.app (op ⦋1⦌) (nerve.edgeMk θ).edge)) ∧
      (∀ (a : LabelledTuple.{u} ι) (r : P.rings.obj a)
        (r' : (NerveEdge.obj (C := CommAlgCat.{u} k) ((animatedAlgebras.piZero k).app (op ⦋0⦌) ((toAnimated k).app (op ⦋0⦌)
          ((j ≫ dgPoints.algebra Y).app (op ⦋0⦌) (nerveEquiv.symm a)))) : CommAlgCat.{u} k)),
        r ≍ r' → (D.iso a).hom.hom r = componentsEquiv _ r') ∧
      (∀ (a : LabelledTuple.{u} ι) {z : Y.points _⦋0⦌} (X : ∀ p, PointOver v (a.label p) z)
        (e : SSet.Edge (TuplePoints.tupleVertex a (P.leg a)) (TuplePoints.tupleVertex a X)),
        P.ringMap a X ≍
          pointMap (animatedAlgebras.piZero k) Y.proj (e.map (TuplePoints.partImage v a))) ∧
      Descends (moduleFamilyProj k)
        (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) j := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_dgPoints Y
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  obtain ⟨d, x, hx, hedge, hd⟩ := exists_tupleSection_descends hT hflat Y v hv
  let G := LabelledTuple.toIndex (ι := ι)
  let j := nerveMap G ≫ d
  choose hL x₀ hx₀ hx₀s using fun a : LabelledTuple.{u} ι =>
    exists_atlasTuple_points hv.1 ⦋a.len⦌ a.label
  let t : ∀ a, (TuplePoints.part v a) _⦋0⦌ := fun a =>
    (dgPartPoint v a).app _ (x (G.obj a))
  have ht : ∀ a, IsStronglyInitial (t a) := fun a =>
    isStronglyInitial_dgPartPoint hT (hL a) (hx _).1
  have hpt : ∀ a, (dgPoints.point Y).app _ (j.app (op ⦋0⦌) (nerveEquiv.symm a)) =
      (TuplePoints.partImage v a).app _ (t a) := fun a =>
    congrArg ((dgPoints.point Y).app _)
      ((congrArg (d.app _) (ComposableArrows.ext₀ rfl)).trans (hx (G.obj a)).2)
  have hedge' : ∀ {a b : LabelledTuple.{u} ι} (θ : a ⟶ b),
      ∃ e : SSet.Edge (x (G.obj a)) (((labelledTuples smallSimplices _ _ _).map
          (G.map θ).op).app _ (x (G.obj b))),
        (dgPartImage v a).app _ e.edge = j.app (op ⦋1⦌) (nerve.edgeMk θ).edge := fun {a b} θ => by
    obtain ⟨e, he⟩ := hedge (G.map θ)
    exact ⟨e, he.trans (congrArg (d.app _) (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))⟩
  have hθ : ∀ {a b : LabelledTuple.{u} ι} (θ : a ⟶ b),
      ∃ e : SSet.Edge (t a) ((TuplePoints.partComap θ).app _ (t b)),
        (TuplePoints.partImage v a).app _ e.edge =
          (dgPoints.point Y).app _ (j.app (op ⦋1⦌) (nerve.edgeMk θ).edge) := fun {a b} θ => by
    obtain ⟨e, he⟩ := hedge' θ
    exact ⟨(e.map (dgPartPoint v a)).ofEq rfl rfl, congrArg ((dgPoints.point Y).app _) he⟩
  let η := TuplePoints.ringsIso (animatedAlgebras.piZero k) Y.proj hL t ht (j ≫ dgPoints.point Y)
    hpt hθ
  have hcond : dgPoints.point Y ≫ Y.proj = dgPoints.algebra Y ≫ toAnimated k :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun w => w.2
  have hsq : (j ≫ dgPoints.point Y) ≫ Y.proj ≫ animatedAlgebras.piZero k =
      (j ≫ dgPoints.algebra Y) ≫ toAnimated k ≫ animatedAlgebras.piZero k :=
    (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ animatedAlgebras.piZero k) hcond).trans (Category.assoc _ _ _)))).trans
        (Category.assoc _ _ _).symm)
  refine ⟨j, TuplePoints.ofInitial _ _ hL t ht,
    DiagramRings.ofValues (η ≪≫ eqToIso (congrArg nerveValues hsq)), ⟨fun a => ?_, ?_⟩, hpt,
    fun a => isSmoothPoint_of_isStronglyInitial (p := TuplePoints.partImage v a) (hx₀ a) (ht a)
      (hx₀s a),
    fun a => ⟨t a, ht a, TuplePoints.tupleVertex_legsOf a (t a)⟩, fun {a b} θ => ?_,
    fun a r r' hr => hom_apply_eq_of_inv_heq _ _ (fun z => DiagramRings.ofValues_inv_heq η
      (congrArg nerveValues hsq) a (congrArg (pointRing _ _) (hpt a).symm) rfl z) hr, fun a {z} X e => ?_, ?_⟩
  · exact ⟨LabelledTuple.vertex (a.label 0), rfl, ⟨a.position 0⟩⟩
  · intro a b θ R S φ ha hφ
    obtain ⟨e, he⟩ := hedge' θ
    exact isFlatMap_of_isFlat_point (z := (dgPartImage v a).app _ e.edge) φ
      (hφ.trans (congrArg ((dgPoints.algebra Y).app _) he.symm))
      (isSmooth_dgPart_edge hT hv.1 θ ha (hx _).1 (hx _).1 e).1
  · obtain ⟨e, he⟩ := hθ θ
    exact ⟨e.ofEq (TuplePoints.tupleVertex_legsOf a (t a)).symm
      ((congrArg ((TuplePoints.partComap θ).app _)
        (TuplePoints.tupleVertex_legsOf b (t b)).symm).trans
          (TuplePoints.tupleVertex_tupleComap θ _).symm), he⟩
  · exact (TuplePoints.ringMapOf_heq (animatedAlgebras.piZero k) Y.proj hL t ht a X rfl
      (e.ofEq (TuplePoints.tupleVertex_legsOf a (t a)) rfl)).trans
        (TuplePoints.pointMap_heq_of_edge_eq _ _ _ _ rfl)
  · have := LabelledTuple.isIso_nerveMap_toIndex (ι := ι)
    exact hd.comp (MarkedPair.descends_of_isIso hq.1 (nerveMap G))

end Prestack

end DerivedGeometry

end
