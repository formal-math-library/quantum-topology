/-
Disjoint unions of framed or oriented surfaces with corners.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceQuadrant
import Canon.Lemmas.FactorizationHomology.SumTopology
import Canon.Lemmas.Manifold.FramingSum
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.InfinityCat.DisjointUnion

/-!
# Disjoint unions of surfaces

Two framed, or two oriented, surfaces with corners have a disjoint union in the category of
surfaces: a surface `S` with two strict morphisms `inl : A ⟶ S` and `inr : B ⟶ S` whose images
are disjoint and cover `S`, such that the embeddings of `S` in a surface `Z` are, as a space,
the pairs of embeddings of `A` and of `B` in `Z` with disjoint images.

## Main results

* `FactorizationHomology.Surface.exists_isBinaryDisjointUnion`
-/

universe u

open CategoryTheory Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

/-- The quadrant, as a model space. -/
abbrev Quadrant : Type :=
  Orthant (Finset.univ : Finset (Fin 2))

/-- The model with corners of the quadrant. -/
abbrev quadrantCorners : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) Quadrant :=
  orthantCorners Finset.univ

/-- The group of invertible linear maps of the plane. -/
abbrev PlaneUnits : Type :=
  (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ

namespace Surface

variable (X Y : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [ChartedSpace Quadrant X] [IsManifold quadrantCorners ∞ X] [TopologicalSpace Y] [T2Space Y]
  [ParacompactSpace Y]
  [ChartedSpace Quadrant Y] [IsManifold quadrantCorners ∞ Y]

/-- The disjoint union of two paracompact spaces charted over the quadrant is paracompact. -/
instance paracompactSpace_sum_quadrant : ParacompactSpace (X ⊕ Y) :=
  paracompactSpace_sum

variable {X Y}

/-- The framing or the orientation of a disjoint union given by those of the summands. -/
def sumTangential : {s : Bool} → TangentialDatum s quadrantCorners X →
    TangentialDatum s quadrantCorners Y →
    TangentialDatum s quadrantCorners (X ⊕ Y)
  | true, tX, tY => ⟨Manifold.sumFraming tX.1 tY.1, Manifold.isTangentFraming_sumFraming tX.2 tY.2⟩
  | false, tX, tY => Manifold.Orientation.sum tX tY

/-- The disjoint union of two surfaces modelled on the quadrant. -/
abbrev sumQuadrant {s : Bool} (tX : TangentialDatum s quadrantCorners X)
    (tY : TangentialDatum s quadrantCorners Y) :
    Surface.{u} s :=
  mkQuadrant (X ⊕ Y) (sumTangential tX tY)

section Framed

variable (tX : TangentialDatum true quadrantCorners X) (tY : TangentialDatum true quadrantCorners Y)

/-- The inclusion of the left summand of a disjoint union of framed surfaces, with the constant
homotopy. -/
def framedInl : FramedEmbedding (mkQuadrant X tX) (sumQuadrant tX tY) :=
  ⟨(⟨Sum.inl, continuous_inl⟩, ContinuousMap.const _ 1),
    ⟨Sum.inl_injective, fun x => isLocalDiffeomorphAt_inl x⟩, fun p v => by
      change v = (Manifold.sumFraming tX.1 tY.1 (Sum.inl p)).symm
        (mfderiv quadrantCorners quadrantCorners (Sum.inl : X → X ⊕ Y) p (tX.1 p v))
      rw [mfderiv_sumInl (p := (Sum.inl p : X ⊕ Y))]
      exact ((tX.1 p).symm_apply_apply v).symm, fun _ => rfl⟩

/-- The inclusion of the right summand of a disjoint union of framed surfaces, with the
constant homotopy. -/
def framedInr : FramedEmbedding (mkQuadrant Y tY) (sumQuadrant tX tY) :=
  ⟨(⟨Sum.inr, continuous_inr⟩, ContinuousMap.const _ 1),
    ⟨Sum.inr_injective, fun x => isLocalDiffeomorphAt_inr x⟩, fun p v => by
      change v = (Manifold.sumFraming tX.1 tY.1 (Sum.inr p)).symm
        (mfderiv quadrantCorners quadrantCorners (Sum.inr : Y → X ⊕ Y) p (tY.1 p v))
      rw [mfderiv_sumInr]
      exact ((tY.1 p).symm_apply_apply v).symm, fun _ => rfl⟩

variable {tX tY} {Z : Surface.{u} true}

/-- The framed embedding of a disjoint union given by framed embeddings of the two summands
with disjoint images. -/
def framedDesc (f : FramedEmbedding (mkQuadrant X tX) Z) (g : FramedEmbedding (mkQuadrant Y tY) Z)
    (hfg : Disjoint (range f.toContinuousMap) (range g.toContinuousMap)) :
    FramedEmbedding (sumQuadrant tX tY) Z :=
  ⟨(⟨Sum.elim f.toContinuousMap g.toContinuousMap,
      Continuous.sumElim f.toContinuousMap.continuous g.toContinuousMap.continuous⟩,
    ⟨fun q => Sum.elim (fun x => f.homotopy (x, q.2)) (fun y => g.homotopy (y, q.2)) q.1,
      Manifold.continuous_sum_prod_dom (f.homotopy.continuous.congr fun _ => rfl)
        (g.homotopy.continuous.congr fun _ => rfl)⟩),
    ⟨Function.Injective.sumElim f.isEmbedding.1 g.isEmbedding.1 fun a b h =>
        disjoint_left.1 hfg ⟨a, rfl⟩ ⟨b, h.symm⟩,
      isLocalDiffeomorph_sum_iff.2 ⟨f.isEmbedding.2, g.isEmbedding.2⟩⟩,
    fun p v => by
      rcases p with x | y
      · change (f.homotopy (x, 0)).1 v = (Z.framing (f.toContinuousMap x)).symm
          (mfderiv quadrantCorners Z.corners (Sum.elim f.toContinuousMap g.toContinuousMap)
            (Sum.inl x) (tX.1 x v))
        rw [← Manifold.mfderiv_comp_inl]
        exact f.homotopy_zero x v
      · change (g.homotopy (y, 0)).1 v = (Z.framing (g.toContinuousMap y)).symm
          (mfderiv quadrantCorners Z.corners (Sum.elim f.toContinuousMap g.toContinuousMap)
            (Sum.inr y) (tY.1 y v))
        rw [← Manifold.mfderiv_comp_inr]
        exact g.homotopy_zero y v,
    fun p => by
      rcases p with x | y
      · exact f.homotopy_one x
      · exact g.homotopy_one y⟩

/-- The composite of the inclusion of the left summand with the framed embedding of a disjoint union
given by `f` and `g` is `f`. -/
theorem framedInl_comp_framedDesc (f : FramedEmbedding (mkQuadrant X tX) Z)
    (g : FramedEmbedding (mkQuadrant Y tY) Z)
    (hfg : Disjoint (range f.toContinuousMap) (range g.toContinuousMap)) :
    (framedInl tX tY).comp (framedDesc f g hfg) = f :=
  FramedEmbedding.ext rfl (ContinuousMap.ext fun x => mul_one (f.homotopy x))

/-- The composite of the inclusion of the right summand with the framed embedding of a disjoint
union given by `f` and `g` is `g`. -/
theorem framedInr_comp_framedDesc (f : FramedEmbedding (mkQuadrant X tX) Z)
    (g : FramedEmbedding (mkQuadrant Y tY) Z)
    (hfg : Disjoint (range f.toContinuousMap) (range g.toContinuousMap)) :
    (framedInr tX tY).comp (framedDesc f g hfg) = g :=
  FramedEmbedding.ext rfl (ContinuousMap.ext fun x => mul_one (g.homotopy x))

variable (tX tY) (Z)

/-- The spaces of framed embeddings of a disjoint union: the restrictions to the two summands
are a topological embedding in the product of the spaces of framed embeddings of the
summands. -/
theorem isEmbedding_framed_restrict :
    Topology.IsEmbedding fun k : FramedEmbedding (sumQuadrant tX tY) Z =>
      ((framedInl tX tY).comp k, (framedInr tX tY).comp k) := by
  have hφ : Continuous fun k : FramedEmbedding (sumQuadrant tX tY) Z =>
      ((framedInl tX tY).comp k, (framedInr tX tY).comp k) :=
    ((FramedEmbedding.continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)).prodMk
      ((FramedEmbedding.continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id))
  constructor
  · have hval : Continuous (Prod.map
        (Subtype.val : FramedEmbedding (mkQuadrant X tX) Z →
          C(X, Z) × C(X × unitInterval, PlaneUnits))
        (Subtype.val : FramedEmbedding (mkQuadrant Y tY) Z →
          C(Y, Z) × C(Y × unitInterval, PlaneUnits))) :=
      continuous_subtype_val.prodMap continuous_subtype_val
    refine IsInducing.of_comp hφ hval ?_
    have hT := (Homeomorph.prodProdProdComm C(X, Z) C(Y, Z) C(X × unitInterval, PlaneUnits)
      C(Y × unitInterval, PlaneUnits)).isInducing.comp
        ((isInducing_comp_inl_inr X Y Z).prodMap
          (isInducing_comp_inl_inr_prod X Y unitInterval PlaneUnits))
    have h := hT.comp (Topology.IsEmbedding.subtypeVal
      (p := fun f : C(X ⊕ Y, Z) × C((X ⊕ Y) × unitInterval, PlaneUnits) =>
        IsEmbedding (sumQuadrant tX tY) Z f.1 ∧
          (∀ (p : X ⊕ Y) (v : EuclideanSpace ℝ (Fin 2)), (f.2 (p, 0)).1 v =
            (Z.framing (f.1 p)).symm (mfderiv quadrantCorners Z.corners f.1 p
              ((sumQuadrant tX tY).framing p v))) ∧
          ∀ p : X ⊕ Y, f.2 (p, 1) = 1)).isInducing
    refine Eq.mpr (congrArg (fun f => IsInducing f) ?_) h
    funext k
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
    · exact ContinuousMap.ext fun x => mul_one _
    · exact ContinuousMap.ext fun x => mul_one _
  · intro k k' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine FramedEmbedding.ext (ContinuousMap.ext ?_) (ContinuousMap.ext ?_)
    · rintro (x | y)
      · exact congrArg (fun m : FramedEmbedding (mkQuadrant X tX) Z => m.toContinuousMap x) h1
      · exact congrArg (fun m : FramedEmbedding (mkQuadrant Y tY) Z => m.toContinuousMap y) h2
    · rintro ⟨x | y, t⟩
      · have h3 := congrArg (fun m : FramedEmbedding (mkQuadrant X tX) Z => m.homotopy (x, t)) h1
        exact (mul_one _).symm.trans (h3.trans (mul_one _))
      · have h3 := congrArg (fun m : FramedEmbedding (mkQuadrant Y tY) Z => m.homotopy (y, t)) h2
        exact (mul_one _).symm.trans (h3.trans (mul_one _))

end Framed

section Oriented

variable (oX : TangentialDatum false quadrantCorners X)
  (oY : TangentialDatum false quadrantCorners Y)

/-- The inclusion of the left summand of a disjoint union of oriented surfaces. -/
def orientedInl : OrientedEmbedding (mkQuadrant X oX) (sumQuadrant oX oY) :=
  ⟨⟨Sum.inl, continuous_inl⟩, ⟨Sum.inl_injective, fun x => isLocalDiffeomorphAt_inl x⟩,
    Manifold.Orientation.preserves_inl (I := quadrantCorners) (M := X) (M' := Y) oX oY⟩

/-- The inclusion of the right summand of a disjoint union of oriented surfaces. -/
def orientedInr : OrientedEmbedding (mkQuadrant Y oY) (sumQuadrant oX oY) :=
  ⟨⟨Sum.inr, continuous_inr⟩, ⟨Sum.inr_injective, fun x => isLocalDiffeomorphAt_inr x⟩,
    Manifold.Orientation.preserves_inr (I := quadrantCorners) (M := X) (M' := Y) oX oY⟩

variable {oX oY} {Z : Surface.{u} false}

/-- The oriented embedding of a disjoint union given by oriented embeddings of the two
summands with disjoint images. -/
def orientedDesc (f : OrientedEmbedding (mkQuadrant X oX) Z)
    (g : OrientedEmbedding (mkQuadrant Y oY) Z) (hfg : Disjoint (range f.1) (range g.1)) :
    OrientedEmbedding (sumQuadrant oX oY) Z :=
  ⟨⟨Sum.elim f.1 g.1, Continuous.sumElim f.1.continuous g.1.continuous⟩,
    ⟨Function.Injective.sumElim f.2.1.1 g.2.1.1 fun a b h =>
        disjoint_left.1 hfg ⟨a, rfl⟩ ⟨b, h.symm⟩,
      isLocalDiffeomorph_sum_iff.2 ⟨f.2.1.2, g.2.1.2⟩⟩,
    (Manifold.Orientation.preserves_sum_iff (I := quadrantCorners) (M := X) (M' := Y) oX oY
      Z.orientation
      (Sum.elim f.1 g.1)).2 ⟨f.2.2, g.2.2⟩⟩

variable (oX oY) (Z)

/-- The spaces of oriented embeddings of a disjoint union: the restrictions to the two
summands are a topological embedding in the product of the spaces of oriented embeddings of
the summands. -/
theorem isEmbedding_oriented_restrict :
    Topology.IsEmbedding fun k : OrientedEmbedding (sumQuadrant oX oY) Z =>
      ((orientedInl oX oY).comp k, (orientedInr oX oY).comp k) := by
  have hφ : Continuous fun k : OrientedEmbedding (sumQuadrant oX oY) Z =>
      ((orientedInl oX oY).comp k, (orientedInr oX oY).comp k) :=
    (Continuous.subtype_mk ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val)
      _).prodMk
      (Continuous.subtype_mk ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val) _)
  constructor
  · have hval : Continuous (Prod.map
        (Subtype.val : OrientedEmbedding (mkQuadrant X oX) Z → C(X, Z))
        (Subtype.val : OrientedEmbedding (mkQuadrant Y oY) Z → C(Y, Z))) :=
      continuous_subtype_val.prodMap continuous_subtype_val
    refine IsInducing.of_comp hφ hval ?_
    exact (isInducing_comp_inl_inr X Y Z).comp (Topology.IsEmbedding.subtypeVal
      (p := fun e : C(X ⊕ Y, Z) => IsEmbedding (sumQuadrant oX oY) Z e ∧
        (sumQuadrant oX oY).orientation.Preserves Z.orientation e)).isInducing
  · intro k k' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Subtype.ext (ContinuousMap.ext ?_)
    rintro (x | y)
    · exact congrArg (fun m : OrientedEmbedding (mkQuadrant X oX) Z => m.1 x) h1
    · exact congrArg (fun m : OrientedEmbedding (mkQuadrant Y oY) Z => m.1 y) h2

end Oriented

/-- The range of the underlying map of an embedding of surfaces is the range of its continuous map.
-/
theorem range_forget_map {s : Bool} {M N : Surface.{u} s} (f : M ⟶ N) :
    range ((forget s).map f) = range (Hom.toContinuousMap f) :=
  rfl

/-- The underlying map of an embedding of surfaces is injective. -/
theorem injective_forget_map {s : Bool} {M N : Surface.{u} s} (f : M ⟶ N) :
    Function.Injective ((forget s).map f) :=
  Hom.injective f

/-- Two surfaces modelled on the quadrant have a disjoint union, with strict inclusions. -/
theorem exists_isBinaryDisjointUnion_mkQuadrant : {s : Bool} →
    (tX : TangentialDatum s quadrantCorners X) → (tY : TangentialDatum s quadrantCorners Y) →
    ∃ (inl : mkQuadrant X tX ⟶ sumQuadrant tX tY) (inr : mkQuadrant Y tY ⟶ sumQuadrant tX tY),
      Hom.IsStrict inl ∧ Hom.IsStrict inr ∧
        InfinityCat.IsBinaryDisjointUnion (forget s) (mkQuadrant X tX) (mkQuadrant Y tY)
          (sumQuadrant tX tY) inl inr
  | true, tX, tY => by
    refine ⟨framedInl tX tY, framedInr tX tY, fun _ => rfl, fun _ => rfl,
      ⟨Sum.inl_injective, Sum.inr_injective⟩, ?_, ?_, fun Z => isEmbedding_framed_restrict tX tY Z,
      fun Z f g _ _ hfg => ⟨framedDesc f g hfg, framedInl_comp_framedDesc f g hfg,
        framedInr_comp_framedDesc f g hfg⟩⟩
    · exact disjoint_left.2 fun z ⟨x, hx⟩ ⟨y, hy⟩ => Sum.inl_ne_inr (hx.trans hy.symm)
    · refine eq_univ_of_forall ?_
      rintro (x | y)
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨y, rfl⟩
  | false, oX, oY => by
    refine ⟨orientedInl oX oY, orientedInr oX oY, trivial, trivial,
      ⟨Sum.inl_injective, Sum.inr_injective⟩, ?_, ?_,
      fun Z => isEmbedding_oriented_restrict oX oY Z,
      fun Z f g _ _ hfg => ⟨orientedDesc f g hfg, rfl, rfl⟩⟩
    · exact disjoint_left.2 fun z ⟨x, hx⟩ ⟨y, hy⟩ => Sum.inl_ne_inr (hx.trans hy.symm)
    · refine eq_univ_of_forall ?_
      rintro (x | y)
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨y, rfl⟩

/-- Two surfaces have a disjoint union in the category of surfaces, with strict inclusions. -/
theorem exists_isBinaryDisjointUnion {s : Bool} (A B : Surface.{u} s) :
    ∃ (S : Surface.{u} s) (inl : A ⟶ S) (inr : B ⟶ S), Hom.IsStrict inl ∧ Hom.IsStrict inr ∧
      InfinityCat.IsBinaryDisjointUnion (forget s) A B S inl inr := by
  obtain ⟨eA, heA⟩ := exists_iso_toQuadrant A
  obtain ⟨eB, heB⟩ := exists_iso_toQuadrant B
  obtain ⟨inl, inr, hl, hr, h⟩ := exists_isBinaryDisjointUnion_mkQuadrant
    (quadrantTangential A) (quadrantTangential B)
  exact ⟨_, eA.hom ≫ inl, eB.hom ≫ inr, heA.comp hl, heB.comp hr,
    h.of_iso (continuous_comp s) eA eB⟩

end Surface

end FactorizationHomology
