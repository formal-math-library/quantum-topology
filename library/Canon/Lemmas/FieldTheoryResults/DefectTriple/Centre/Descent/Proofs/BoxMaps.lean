/-
Singular anchors of the maps of little cubes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Crossing
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance
import Canon.Lemmas.Export.Higher.SingularFibration
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.BoxRefinements
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ExtendBack

/-!
# Singular anchors of the maps of little cubes

Fix disjoint boxes in the cube, one for each cube of a vertex.  The maps into the vertex map to
the singular anchors by a fibration which is a weak equivalence, and so do, for boxes inside the
given ones, the maps which factor through their morphism.  Composing with a morphism whose map of
pointed sets is injective off the base point is reindexing of anchors.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.anchorsMap`, `FieldTheoryResults.DefectTriple.BoxRefinement.partAnchors`
* `FieldTheoryResults.DefectTriple.precompHom_anchorsMap`
-/

open CategoryTheory Simplicial Opposite CoherentNerve HomotopicalAlgebra
open SSet.modelCategoryQuillen SSet.coneSlice InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The number of cubes of a vertex. -/
abbrev cubeCount {d : ℕ} (z : (SimplicialNerve (CubeFam d)) _⦋0⦌) : ℕ := point (C := CubeFam d) z

variable {d : ℕ} {y z : (SimplicialNerve (CubeFam d)) _⦋0⦌}
  {P : Fin (cubeCount y) → RectEmb d}

/-- The singular simplices of the anchors. -/
abbrev singAnchors {E : Type} [NormedAddCommGroup E] (m : ℕ) (V : Set E) : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of (Anchors (Fin m) V))

/-- Anchors in a smaller set as anchors in a larger one. -/
def anchorsIncl {E ι : Type*} [NormedAddCommGroup E] {V V' : Set E} (h : V' ⊆ V) :
    C(Anchors ι V', Anchors ι V) :=
  ⟨fun c => ⟨c.1, fun i y hy => h (c.2.1 i y hy), c.2.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- A lift of a space of maps to the universe of the nerve is the space. -/
def spaceDown (z y : (SimplicialNerve (CubeFam d)) _⦋0⦌) :
    homSpace z y ≅ TopCat.toSSet.obj (TopCat.of (CubeFam.Hom d (cubeCount z) (cubeCount y))) :=
  NatIso.ofComponents (fun m => Equiv.toIso Equiv.ulift) fun _ => rfl

/-- The anchors of the maps into the vertex. -/
def anchorsMap (x : Fin (cubeCount z) → openCube d) (hP : AreDisjointBoxes P) :
    homSpace z y ⟶ singAnchors (cubeCount z) (boxUnion P) :=
  (spaceDown z y).hom ≫ TopCat.toSSet.map (TopCat.ofHom (boxAnchors x hP))

theorem fibration_anchorsMap (x : Fin (cubeCount z) → openCube d) (hP : AreDisjointBoxes P) :
    Fibration (anchorsMap x hP) := by
  have := Export.SingularFibration.fibration_toSSet_map (TopCat.ofHom (boxAnchors x hP))
    (isSerreFibration_boxAnchors x hP)
  exact inferInstanceAs (Fibration (_ ≫ _))

theorem isWeakEquivalence_toSSet_boxAnchors {N m : ℕ} {b : Fin N → RectEmb d}
    (x : Fin m → openCube d) (hb : AreDisjointBoxes b) :
    Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom (boxAnchors x hb))) := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_boxAnchors x hb
  exact he ▸ Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of _) (Y := TopCat.of _) e

theorem isWeakEquivalence_anchorsMap (x : Fin (cubeCount z) → openCube d)
    (hP : AreDisjointBoxes P) : Canon.IsWeakEquivalence (anchorsMap x hP) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_toSSet_boxAnchors x hP)

theorem kanComplex_homSpace (z y : (SimplicialNerve (CubeFam d)) _⦋0⦌) :
    SSet.KanComplex (homSpace z y) :=
  Canon.kanComplex_of_iso (spaceDown z y).symm

namespace BoxRefinement

variable (R : BoxRefinement P)

theorem continuous_comp_toHom (n : ℕ) :
    Continuous fun g : CubeFam.Hom d n R.card => g.comp R.toHom :=
  Continuous.subtype_mk (continuous_pi fun i => show Continuous fun g : CubeFam.Hom d n R.card =>
    CubeFam.Slot.comp R.toHom.1 (g.1 i) from CubeFam.Slot.continuous_comp.comp
      (continuous_const.prodMk ((continuous_apply i).comp continuous_subtype_val))) _

/-- The maps into the boxes as maps into the vertex. -/
def mapsInto (z : (SimplicialNerve (CubeFam d)) _⦋0⦌) :
    TopCat.toSSet.obj (TopCat.of (CubeFam.Hom d (cubeCount z) R.card)) ⟶ homSpace z y :=
  TopCat.toSSet.map (TopCat.ofHom ⟨_, R.continuous_comp_toHom (cubeCount z)⟩) ≫ (spaceDown z y).inv

/-- The number of boxes as an object. -/
abbrev source : CubeFam d := R.card

theorem toSSetObjEquiv_sComp_toHom {X : CubeFam d} {L : SimplexCategoryᵒᵖ}
    (f : (SimplicialCategory.sHom X R.source).obj L) (t) :
    TopCat.toSSetObjEquiv (TopCat.of (X ⟶ point (C := CubeFam d) y)) L
      (sComp f (constSimplex (show R.source ⟶ point (C := CubeFam d) y from R.toHom) L)) t =
    CubeFam.Hom.comp (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ R.source)) L f t) R.toHom :=
  (CubeFam.toSSetObjEquiv_sComp f _ t).trans
    (congrArg (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ R.source)) L f t ≫ ·)
      (CubeFam.toSSetObjEquiv_constSimplex
        (show R.source ⟶ point (C := CubeFam d) y from R.toHom) L t))

/-- The morphism of the boxes as an arrow to the vertex. -/
def arrow : Arrow (point (C := CubeFam d) y) where
  obj := R.source
  hom := R.toHom
  injective X L f f' h := by
    refine (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ R.source)) L).injective
      (ContinuousMap.ext fun t => R.comp_toHom_injective ?_)
    have h' := congrArg (fun q => TopCat.toSSetObjEquiv (TopCat.of (X ⟶ point y)) L q t) h
    exact (R.toSSetObjEquiv_sComp_toHom f t).symm.trans
      (h'.trans (R.toSSetObjEquiv_sComp_toHom f' t))

theorem sComp_arrow {L : SimplexCategoryᵒᵖ}
    (f : (SimplicialCategory.sHom (point z) R.arrow.obj).obj L) :
    sComp f (constSimplex R.arrow.hom L) = ((R.mapsInto z).app L f).down := by
  refine (TopCat.toSSetObjEquiv (TopCat.of (point z ⟶ point y)) L).injective
    (ContinuousMap.ext fun t => ?_)
  exact R.toSSetObjEquiv_sComp_toHom f t

/-- The maps into the boxes as the maps factoring through their morphism. -/
def toPartHom (z : (SimplicialNerve (CubeFam d)) _⦋0⦌) :
    TopCat.toSSet.obj (TopCat.of (CubeFam.Hom d (cubeCount z) R.card)) ⟶
      (upPart.{0} (factorPart R.arrow (point z)) : SSet.{0}) :=
  SSet.Subcomplex.lift (R.mapsInto z) (by
    rintro m - ⟨f, rfl⟩
    exact ⟨f, R.sComp_arrow f⟩)

theorem toPartHom_ι (z : (SimplicialNerve (CubeFam d)) _⦋0⦌) :
    R.toPartHom z ≫ (upPart.{0} (factorPart R.arrow (point z))).ι = R.mapsInto z :=
  SSet.Subcomplex.lift_ι _ _

instance (z : (SimplicialNerve (CubeFam d)) _⦋0⦌) : IsIso (R.toPartHom z) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun m => (isIso_iff_bijective _).2 ⟨fun f f' h => ?_, fun ⟨g, hg⟩ => ?_⟩
  · refine R.arrow.injective (point (C := CubeFam d) z) m ?_
    refine (R.sComp_arrow f).trans (Eq.trans ?_ (R.sComp_arrow f').symm)
    exact congrArg (fun q => ULift.down q.1) h
  · obtain ⟨f, hf⟩ := hg
    exact ⟨f, Subtype.ext (congrArg ULift.up ((R.sComp_arrow f).symm.trans hf))⟩

theorem kanComplex_part (z : (SimplicialNerve (CubeFam d)) _⦋0⦌) :
    SSet.KanComplex (upPart.{0} (factorPart R.arrow (point z)) : SSet.{0}) :=
  Canon.kanComplex_of_iso (asIso (R.toPartHom z))

/-- The anchors, in the boxes, of the maps factoring through their morphism. -/
def partAnchors (x : Fin (cubeCount z) → openCube d) :
    (upPart.{0} (factorPart R.arrow (point z)) : SSet.{0}) ⟶
      singAnchors (cubeCount z) (boxUnion R.box) :=
  inv (R.toPartHom z) ≫ TopCat.toSSet.map (TopCat.ofHom (boxAnchors x R.disjoint))

theorem fibration_partAnchors (x : Fin (cubeCount z) → openCube d) :
    Fibration (R.partAnchors x) := by
  have := Export.SingularFibration.fibration_toSSet_map (TopCat.ofHom (boxAnchors x R.disjoint))
    (isSerreFibration_boxAnchors x R.disjoint)
  exact inferInstanceAs (Fibration (_ ≫ _))

theorem isWeakEquivalence_partAnchors (x : Fin (cubeCount z) → openCube d) :
    Canon.IsWeakEquivalence (R.partAnchors x) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_toSSet_boxAnchors x R.disjoint)

/-- The anchors in the boxes are those in the given ones. -/
theorem partAnchors_incl (x : Fin (cubeCount z) → openCube d) (hP : AreDisjointBoxes P) :
    R.partAnchors x ≫ TopCat.toSSet.map (TopCat.ofHom (anchorsIncl R.boxUnion_subset)) =
      (upPart.{0} (factorPart R.arrow (point z))).ι ≫ anchorsMap x hP := by
  rw [partAnchors, Category.assoc, IsIso.inv_comp_eq, reassoc_of% R.toPartHom_ι, mapsInto,
    anchorsMap, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg TopCat.toSSet.map (TopCat.hom_ext (ContinuousMap.ext fun g => Subtype.ext ?_))
  exact (R.boxAnchors_comp_toHom hP x g).symm

end BoxRefinement

/-! ### Composing with a morphism -/

variable {W U : (SimplicialNerve (CubeFam d)) _⦋0⦌}

/-- The index of a morphism is injective off the base point. -/
abbrev IsFineHom {m n : ℕ} (f : CubeFam.Hom d m n) : Prop :=
  ∀ i i' a, f.index i = some a → f.index i' = some a → i = i'

theorem exists_marks {m n : ℕ} {f : CubeFam.Hom d m n} (hf : IsFineHom f)
    (x : Fin m → openCube d) :
    ∃ x' : Fin n → openCube d, ∀ j u c, f.1 j = Sum.inr ⟨u, c⟩ →
      (x' u).1 = c.toFun (x j).1 := by
  classical
  refine ⟨fun u => if h : ∃ q : Fin m × RectEmb d, f.1 q.1 = Sum.inr ⟨u, q.2⟩ then
    ⟨h.choose.2.toFun (x h.choose.1).1, h.choose.2.toFun_mem (x h.choose.1).2⟩
    else ⟨0, zero_mem_openCube d⟩, fun j u c h => ?_⟩
  have hex : ∃ q : Fin m × RectEmb d, f.1 q.1 = Sum.inr ⟨u, q.2⟩ := ⟨(j, c), h⟩
  show ((dite _ _ _ : openCube d) : Fin d → ℝ) = _
  rw [dif_pos hex]
  have hj : hex.choose.1 = j := hf _ _ u (congrArg CubeFam.Slot.index hex.choose_spec)
    (congrArg CubeFam.Slot.index h)
  have hc : hex.choose.2 = c := by
    have e := hex.choose_spec
    rw [hj] at e
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (e.symm.trans h))).2
  show hex.choose.2.toFun (x hex.choose.1).1 = _
  rw [hc, hj]

/-- The anchors of a composite are the anchors of the second morphism read along the first. -/
theorem boxAnchors_comp {m n N : ℕ} {b : Fin N → RectEmb d} (hb : AreDisjointBoxes b)
    {f : CubeFam.Hom d m n} (hf : IsFineHom f) {x : Fin m → openCube d}
    {x' : Fin n → openCube d}
    (hx : ∀ j u c, f.1 j = Sum.inr ⟨u, c⟩ → (x' u).1 = c.toFun (x j).1)
    (g : CubeFam.Hom d n N) :
    boxAnchors x hb (f.comp g) = reindexAnchors f.index hf _ (boxAnchors x' hb g) := by
  refine Subtype.ext (funext fun j => ?_)
  show slotAnchor b x j (CubeFam.Slot.comp g.1 (f.1 j)) =
    (f.index j).elim (Sum.inl PUnit.unit) fun u => slotAnchor b x' u (g.1 u)
  rw [CubeFam.Hom.index]
  rcases hj : f.1 j with q | ⟨u, c⟩
  · rfl
  · show slotAnchor b x j (CubeFam.Slot.comp g.1 (Sum.inr ⟨u, c⟩)) = slotAnchor b x' u (g.1 u)
    rcases hg : g.1 u with q | ⟨l, c'⟩
    · rw [CubeFam.Slot.comp_inr_inl _ _ _ hg]
      rfl
    · rw [CubeFam.Slot.comp_inr_inr _ _ _ hg]
      show Sum.inr ((b l).toFun ((c'.comp c).toFun (x j).1)) =
        Sum.inr ((b l).toFun (c'.toFun (x' u).1))
      rw [RectEmb.toFun_comp, hx j u c hj]

theorem continuous_comp_hom {m n N : ℕ} (f : CubeFam.Hom d m n) :
    Continuous fun g : CubeFam.Hom d n N => f.comp g :=
  Continuous.subtype_mk (continuous_pi fun i => show Continuous fun g : CubeFam.Hom d n N =>
    CubeFam.Slot.comp g.1 (f.1 i) from CubeFam.Slot.continuous_comp.comp
      (continuous_subtype_val.prodMk continuous_const)) _

/-- Composition with a morphism on singular simplices. -/
theorem precompHom_eq (f : point W ⟶ point U) :
    precompHom f y = (spaceDown U y).hom ≫
      TopCat.toSSet.map (TopCat.ofHom (X := CubeFam.Hom d (cubeCount U) (cubeCount y))
        (Y := CubeFam.Hom d (cubeCount W) (cubeCount y))
          ⟨_, continuous_comp_hom (m := cubeCount W) f⟩) ≫ (spaceDown W y).inv := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun q => ?_
  refine congrArg ULift.up ?_
  refine (TopCat.toSSetObjEquiv (TopCat.of (point W ⟶ point y)) m).injective
    (ContinuousMap.ext fun t => ?_)
  refine (CubeFam.toSSetObjEquiv_sComp _ q.down t).trans ?_
  rw [CubeFam.toSSetObjEquiv_constSimplex]
  rfl

/-- Composing with a morphism is reindexing of the anchors. -/
theorem precompHom_anchorsMap (hP : AreDisjointBoxes P) {f : point W ⟶ point U}
    (hf : IsFineHom f) {x : Fin (cubeCount W) → openCube d} {x' : Fin (cubeCount U) → openCube d}
    (hx : ∀ j u c, f.1 j = Sum.inr ⟨u, c⟩ → (x' u).1 = c.toFun (x j).1) :
    precompHom f y ≫ anchorsMap x hP = anchorsMap x' hP ≫
      TopCat.toSSet.map (TopCat.ofHom (reindexAnchors (CubeFam.Hom.index f) hf (boxUnion P))) := by
  rw [precompHom_eq, anchorsMap, anchorsMap, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun a => _ ≫ TopCat.toSSet.map a)
    (TopCat.hom_ext (ContinuousMap.ext fun g => boxAnchors_comp hP hf hx g))

end FieldTheoryResults.DefectTriple
