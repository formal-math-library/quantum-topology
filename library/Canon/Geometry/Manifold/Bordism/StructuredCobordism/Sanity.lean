/-
Tests for the cobordism category of manifolds with a background structure.
-/
import Canon.Geometry.Manifold.Bordism.StructuredCobordism
import Canon.Geometry.Manifold.Bordism.Cobordism.Sanity
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Units
import Canon.Geometry.Manifold.Bordism.HQFTBridge.OddRowMeaning
import Canon.Geometry.Manifold.Bordism.NormalSide.Injective
import Canon.Geometry.Manifold.Bordism.NormalSide.Pointwise
import Canon.Geometry.Manifold.Bordism.SmoothCob
import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Reparam
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.CylinderEnd
import Mathlib.CategoryTheory.Category.Basic

/-!
# Tests for the cobordism category of manifolds with a background structure

Background structures: orientations (`BackgroundStructure.orientation`), with the opposite
orientation as reversal, and no structure at all (`BackgroundStructure.bare`). The reversal is an
involution, it is not the identity for orientations, and it is fixed by the cylinder: a structure
induced on the end `0` of the cylinder over `Y` is that of `Y`, and one induced on the end `1` is
its reverse.

Cobordisms: for orientations they are exactly the oriented cobordisms
(`BackgroundStructure.cobordismEquiv`), so the oriented interval is a cobordism from the positive
point to itself; in general they are the structured cobordisms of the bordism structure with the
same boundary conventions (`BackgroundStructure.cobordismEquivStar`). The incoming end carries
the induced structure, the outgoing end the reverse of the induced structure and never, for
orientations, the induced structure itself. Equivalence is an equivalence relation, for
orientations it is oriented diffeomorphism respecting the ends, and the straight and the crossing
strands are not equivalent. Gluing: for orientations it is the gluing of oriented cobordisms; the
interval is glued from two intervals, and the crossing strands are not glued from straight ones.
Cylinders: every closed structured manifold has one, any two are equivalent, a cobordism
equivalent to a cylinder is a cylinder, and the crossing strands are not the cylinder over two
points.

The cobordism category: two cobordisms give the same morphism exactly when they are equivalent,
and there is a morphism exactly when there is a cobordism; a cobordism category is a category
(`BackgroundStructure.CobordismCategory.toCategory`) and it is unique; in it the composite does
not depend on the gluing, gluing a cylinder to a cobordism gives an equivalent cobordism, and
for orientations the identity of two points is not the class of the crossing strands. The
cobordism of a diffeomorphism (`BackgroundStructure.ofDiffeomorph`) is the cylinder left through
the diffeomorphism: that of the identity is the cylinder, two of them are equivalent exactly when
the diffeomorphisms are pseudo-isotopic, composing with one reparametrises the outgoing end, and
they compose like the diffeomorphisms. For
orientations the cobordism category exists (`BackgroundStructure.orientationCategory`): its
composition is the gluing of oriented cobordisms, so the interval composed with itself is the
interval, and its identities are the classes of the product cylinders.
-/

namespace BackgroundStructure

open Set Topology Manifold Module
open scoped Manifold ContDiff

universe u

noncomputable section

variable {d : ℕ}

/-! ### Background structures -/

/-- The closed oriented manifold of a closed manifold with an orientation as its structure. -/
def toOriented (Y : ClosedStarManifold (ExtraStructure.orientation.{u} (𝓡 d) d finrank_euclideanSpace_fin)) :
    ClosedOrientedManifold.{u} d :=
  @ClosedOrientedManifold.mk d Y.carrier _ _ _ Y.compactSpace Y.t2Space Y.str

/-- Example (orientations). The structures are the orientations, the reversed structure is the
opposite orientation, a map restricts an orientation to another when it preserves them, and an
orientation of `W` induces on a piece of its boundary the orientation whose reverse is the
boundary orientation, outward vector last. The cylinder carries the product orientation. -/
def orientation (d : ℕ) : BackgroundStructure.{u} d where
  slice := ExtraStructure.orientation (𝓡 d) d finrank_euclideanSpace_fin
  bulk := ExtraStructure.orientation ((𝓡 d).prod (𝓡∂ 1)) (d + 1) (by simp)
  neg s := TangentOrientation.neg s
  Restricts b j b' := TangentOrientation.IsPreservedBy b' b j
  IsBoundary b ι s := TangentOrientation.IsBoundaryOrientation b ι fun y => -s.toFun y
  cylinder Y := BordismConstruction.cylOr_orient (toOriented Y)
  neg_neg s := TangentOrientation.ext_toFun fun x => _root_.neg_neg (s.toFun x)
  preserves_neg h x b b' hb := SmoothCob.neg_iff_neg b b' _ _ (h x b b' hb)
  restricts_iff_preserves _ _ _ := Iff.rfl
  restricts_unique := by
    intro W W' _ _ _ _ _ _ b j b' b'' hj h h'
    have hb : b' = b'' := TangentOrientationSanity.eq_of_isPreservedBy b' b'' b j
      (fun x =>
        haveI : FiniteDimensional ℝ (TangentSpace ((𝓡 d).prod (𝓡∂ 1)) x) :=
          inferInstanceAs
            (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)))
        ⟨LinearEquiv.ofInjectiveEndo
          (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) j x).toLinearMap (hj x),
          fun _ => rfl⟩) h h'
    subst hb
    exact (ExtraStructure.orientation ((𝓡 d).prod (𝓡∂ 1)) (d + 1) (by simp)).preserves_refl b'
  isBoundary_comp := by
    intro W Y Y' _ _ _ _ _ _ _ _ _ b ι s s' φ hι h hφ y c e hc hn
    let D := φ.mfderivToContinuousLinearEquiv (by simp) y
    let e' : Basis (Fin d) ℝ (TangentSpace (𝓡 d) (φ y)) := e.map D.toLinearEquiv
    have hD : ∀ i, e' i = mfderiv (𝓡 d) (𝓡 d) φ y (e i) := fun i => rfl
    have hc' : ∀ i, c i.castSucc = mfderiv (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ι (φ y) (e' i) := by
      intro i
      rw [hc i, hD i, mfderiv_comp y ((hι (φ y)).mdifferentiableAt (by simp))
        ((φ.contMDiff y).mdifferentiableAt (by simp))]
      rfl
    exact (h (φ y) c e' hc' hn).trans (SmoothCob.neg_iff_neg e e' _ _ (hφ y e e' hD)).symm
  isBoundary_unique := by
    intro W Y _ _ _ _ _ _ b ι s s' hι hr h h'
    have hs : s = s' := TangentOrientation.ext_toFun fun y => neg_injective
      (Bordism.HQFTBridge.isBoundaryOrientation_unique h h' y
        (NormalSide.mfderivInjective ι hι y) fun u => NormalSide.lastCoord_mfderiv ι y
          (NormalSide.lastCoord_eq_zero_of_mem_boundary (hr ⟨y, rfl⟩)) u)
    subst hs
    exact (ExtraStructure.orientation (𝓡 d) d finrank_euclideanSpace_fin).preserves_refl s
  isBoundary_cylinder_zero Y := BordismConstruction.cylOr_hi (toOriented Y)
  isBoundary_cylinder_one Y := fun y c e hc hn =>
    (BordismConstruction.cylOr_ho (toOriented Y) y c e hc hn).trans
      ⟨fun h => h.trans (_root_.neg_neg ((toOriented Y).orientation.toFun y)).symm,
        fun h => h.trans (_root_.neg_neg ((toOriented Y).orientation.toFun y))⟩

/-- Example (no structure). Every manifold has exactly one structure, every diffeomorphism
preserves it, and the reversal is the identity: the background structure of bare manifolds. -/
def bare (d : ℕ) : BackgroundStructure.{u} d where
  slice := ⟨fun _ _ _ _ => PUnit, fun _ _ _ => True, fun _ => trivial,
    fun _ _ => trivial, fun _ _ => ⟨PUnit.unit, trivial⟩, fun _ => rfl⟩
  bulk := ⟨fun _ _ _ _ => PUnit, fun _ _ _ => True, fun _ => trivial,
    fun _ _ => trivial, fun _ _ => ⟨PUnit.unit, trivial⟩, fun _ => rfl⟩
  neg s := s
  Restricts _ _ _ := True
  IsBoundary _ _ _ := True
  cylinder _ := PUnit.unit
  neg_neg _ := rfl
  preserves_neg _ := trivial
  restricts_iff_preserves _ _ _ := Iff.rfl
  restricts_unique _ _ _ := trivial
  isBoundary_comp _ _ _ := trivial
  isBoundary_unique _ _ _ _ := trivial
  isBoundary_cylinder_zero _ := trivial
  isBoundary_cylinder_one _ := trivial

/-- The reversal is an involution. -/
theorem neg_involutive (B : BackgroundStructure.{u} d) {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] [IsManifold (𝓡 d) ∞ Y] :
    Function.Involutive (B.neg : B.slice.Str Y → B.slice.Str Y) :=
  B.neg_neg

/-- For orientations the reversal is the opposite orientation of every tangent space. -/
theorem orientation_neg_toFun {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] [IsManifold (𝓡 d) ∞ Y]
    (s : TangentOrientation (𝓡 d) Y d) (y : Y) :
    ((orientation.{u} d).neg s : TangentOrientation (𝓡 d) Y d).toFun y = -s.toFun y :=
  rfl

/-- For orientations the reversal is not the identity: on a nonempty manifold no orientation is
its own reverse. -/
theorem orientation_neg_ne {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] [IsManifold (𝓡 d) ∞ Y] [Nonempty Y]
    (s : TangentOrientation (𝓡 d) Y d) : (orientation.{u} d).neg s ≠ s :=
  TangentOrientationSanity.neg_ne s

/-- For orientations, an orientation of `W` restricts along a map to an orientation of `W'`
exactly when the map preserves the orientations. -/
theorem orientation_restricts_iff {W W' : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W']
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W']
    (b : TangentOrientation ((𝓡 d).prod (𝓡∂ 1)) W (d + 1)) (j : W' → W)
    (b' : TangentOrientation ((𝓡 d).prod (𝓡∂ 1)) W' (d + 1)) :
    (orientation.{u} d).Restricts b j b' ↔ b'.IsPreservedBy b j :=
  Iff.rfl

/-- For orientations, an orientation of `W` induces the orientation `s` on a piece of the
boundary exactly when the boundary orientation of that piece, outward vector last, is the
opposite of `s`. -/
theorem orientation_isBoundary_iff {W Y : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] [IsManifold (𝓡 d) ∞ Y]
    (b : TangentOrientation ((𝓡 d).prod (𝓡∂ 1)) W (d + 1)) (ι : Y → W)
    (s : TangentOrientation (𝓡 d) Y d) :
    (orientation.{u} d).IsBoundary b ι s ↔
      TangentOrientation.IsBoundaryOrientation b ι fun y => -s.toFun y :=
  Iff.rfl

/-- The end `1` of the cylinder over `Y` lies in its boundary. -/
theorem range_one_subset_boundary (Y : Type u) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] :
    (range fun y : Y => (y, (1 : unitInterval))) ⊆
      ((𝓡 d).prod (𝓡∂ 1)).boundary (Y × unitInterval) := by
  rw [boundary_prod_unitInterval]
  rintro _ ⟨y, rfl⟩
  exact ⟨mem_univ _, Or.inr rfl⟩

/-- The end `0` of the cylinder over `Y` lies in its boundary. -/
theorem range_zero_subset_boundary (Y : Type u) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] :
    (range fun y : Y => (y, (0 : unitInterval))) ⊆
      ((𝓡 d).prod (𝓡∂ 1)).boundary (Y × unitInterval) := by
  rw [boundary_prod_unitInterval]
  rintro _ ⟨y, rfl⟩
  exact ⟨mem_univ _, Or.inl rfl⟩

/-- A structure induced on the end `0` of the cylinder over `Y` is the structure of `Y`. -/
theorem preserves_of_isBoundary_cylinder_zero (B : BackgroundStructure.{u} d)
    (Y : ClosedStarManifold B.slice) {s : B.slice.Str Y.carrier}
    (h : B.IsBoundary (B.cylinder Y) (fun y : Y.carrier => (y, (0 : unitInterval))) s) :
    B.slice.Preserves s Y.str (Diffeomorph.refl (𝓡 d) Y.carrier ∞) :=
  B.isBoundary_unique
    (isSmoothEmbedding_prodMk_end (Diffeomorph.refl (𝓡 d) Y.carrier ∞) (Or.inl rfl))
    (range_zero_subset_boundary Y.carrier) h (B.isBoundary_cylinder_zero Y)

/-- The reversal is fixed by the cylinder: a structure induced on the end `1` of the cylinder
over `Y` is the reverse of the structure of `Y`. -/
theorem preserves_neg_of_isBoundary_cylinder_one (B : BackgroundStructure.{u} d)
    (Y : ClosedStarManifold B.slice) {s : B.slice.Str Y.carrier}
    (h : B.IsBoundary (B.cylinder Y) (fun y : Y.carrier => (y, (1 : unitInterval))) s) :
    B.slice.Preserves s (B.neg Y.str) (Diffeomorph.refl (𝓡 d) Y.carrier ∞) :=
  B.isBoundary_unique
    (isSmoothEmbedding_prodMk_end (Diffeomorph.refl (𝓡 d) Y.carrier ∞) (Or.inr rfl))
    (range_one_subset_boundary Y.carrier) h (B.isBoundary_cylinder_one Y)

/-- For orientations, the end `1` of the cylinder over a nonempty `Y` does not carry the
orientation of `Y` itself: the boundary of the cylinder is `Y` together with its reverse. -/
theorem not_isBoundary_cylinder_one_orientation
    (Y : ClosedStarManifold (orientation.{u} d).slice) [Nonempty Y.carrier] :
    ¬ (orientation.{u} d).IsBoundary ((orientation.{u} d).cylinder Y)
      (fun y : Y.carrier => (y, (1 : unitInterval))) Y.str := fun h =>
  TangentOrientationSanity.not_isPreservedBy_id_neg
    (Y.str : TangentOrientation (𝓡 d) Y.carrier d)
    (preserves_neg_of_isBoundary_cylinder_one (orientation.{u} d) Y h)

/-! ### Cobordisms -/

/-- A closed oriented manifold as a closed manifold with its orientation as structure. -/
def ofOriented (Y : ClosedOrientedManifold.{u} d) :
    ClosedStarManifold (orientation.{u} d).slice :=
  { carrier := Y.carrier, str := Y.orientation }

/-- For orientations the cobordisms are exactly the oriented cobordisms: the same manifold, the
same orientation and the same inclusions of the ends. The incoming end carries the reverse of the
boundary orientation and the outgoing end the boundary orientation. -/
def cobordismEquiv (Y₀ Y₁ : ClosedOrientedManifold.{u} d) :
    Y₀.Cobordism Y₁ ≃ (orientation.{u} d).Cobordism (ofOriented Y₀) (ofOriented Y₁) where
  toFun W :=
    { carrier := W.W
      str := W.orientation
      inclIn := W.inclIn
      inclOut := W.inclOut
      isSmoothEmbedding_inclIn := W.isSmoothEmbedding_inclIn
      isSmoothEmbedding_inclOut := W.isSmoothEmbedding_inclOut
      disjoint_range := W.disjoint_range
      range_union := W.range_union
      isBoundary_in := W.isBoundaryOrientation_in
      isBoundary_out := fun y c e hc hn => (W.isBoundaryOrientation_out y c e hc hn).trans
        ⟨fun h => h.trans (_root_.neg_neg (Y₁.orientation.toFun y)).symm,
          fun h => h.trans (_root_.neg_neg (Y₁.orientation.toFun y))⟩ }
  invFun M :=
    { W := M.carrier
      compactSpace := M.compactSpace
      t2Space := M.t2Space
      orientation := M.str
      inclIn := M.inclIn
      inclOut := M.inclOut
      isSmoothEmbedding_inclIn := M.isSmoothEmbedding_inclIn
      isSmoothEmbedding_inclOut := M.isSmoothEmbedding_inclOut
      disjoint_range := M.disjoint_range
      range_union := M.range_union
      isBoundaryOrientation_in := M.isBoundary_in
      isBoundaryOrientation_out := fun y c e hc hn => (M.isBoundary_out y c e hc hn).trans
        ⟨fun h => h.trans (_root_.neg_neg (Y₁.orientation.toFun y)),
          fun h => h.trans (_root_.neg_neg (Y₁.orientation.toFun y)).symm⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The boundary of a background structure is given by its bulk: every embedded piece of the
boundary gets a structure at either end, and structure-preserving diffeomorphisms restrict to
structure-preserving maps of the pieces. -/
structure BoundaryIsInduced (B : BackgroundStructure.{u} d) : Prop where
  exists_boundary : ∀ (outgoing : Bool) {W Y : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] [IsManifold (𝓡 d) ∞ Y] (b : B.bulk.Str W)
    {ι : Y → W}, IsSmoothEmbedding (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞ ι →
    range ι ⊆ ((𝓡 d).prod (𝓡∂ 1)).boundary W →
    ∃ s, B.IsBoundary b ι (bif outgoing then B.neg s else s)
  preserves : ∀ {outgoing : Bool} {W W' Y Y' : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W']
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W'] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] [IsManifold (𝓡 d) ∞ Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y'] [IsManifold (𝓡 d) ∞ Y'] {b : B.bulk.Str W}
    {b' : B.bulk.Str W'} {ι : Y → W} {ι' : Y' → W'} {s : B.slice.Str Y} {s' : B.slice.Str Y'}
    (φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) W W' ∞)
    (a : Diffeomorph (𝓡 d) (𝓡 d) Y Y' ∞),
    IsSmoothEmbedding (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞ ι →
    IsSmoothEmbedding (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞ ι' →
    range ι ⊆ ((𝓡 d).prod (𝓡∂ 1)).boundary W → range ι' ⊆ ((𝓡 d).prod (𝓡∂ 1)).boundary W' →
    φ ∘ ι = ι' ∘ a → B.bulk.Preserves b b' φ →
    B.IsBoundary b ι (bif outgoing then B.neg s else s) →
    B.IsBoundary b' ι' (bif outgoing then B.neg s' else s') → B.slice.Preserves s s' a

/-- The bordism structure of a background structure whose boundary is given by its bulk: along an
incoming end a structure of the bulk induces a structure of the end, along an outgoing end the
structure whose reverse it induces. -/
def toBordismStructure (B : BackgroundStructure.{u} d) (hB : BoundaryIsInduced B) :
    BordismStructure.{u} d where
  bulk := B.bulk
  slice := B.slice
  Induces outgoing := fun b ι s => B.IsBoundary b ι (bif outgoing then B.neg s else s)
  exists_induces := hB.exists_boundary
  preserves_of_induces := hB.preserves

/-- For orientations the boundary is given by the bulk. -/
theorem boundaryIsInduced_orientation (d : ℕ) : BoundaryIsInduced (orientation.{u} d) where
  exists_boundary := by
    intro outgoing W Y _ _ _ _ _ _ b ι hι hr
    obtain ⟨s, hs⟩ :=
      (BordismStructure.orientation.{u} d).exists_induces outgoing b hι hr
    refine ⟨s, ?_⟩
    cases outgoing
    · exact hs
    · exact fun y c e hc hn => (hs y c e hc hn).trans
        ⟨fun h => h.trans (_root_.neg_neg ((TangentOrientation.toFun s) y)).symm, fun h => h.trans (_root_.neg_neg ((TangentOrientation.toFun s) y))⟩
  preserves := by
    intro outgoing W W' Y Y' _ _ _ _ _ _ _ _ _ _ _ _ b b' ι ι' s s' φ a hι hι' hr hr' hc hφ h h'
    refine (BordismStructure.orientation.{u} d).preserves_of_induces (outgoing := outgoing) φ a
      hι hι' hr hr' hc hφ ?_ ?_
    · cases outgoing
      · exact h
      · exact fun y c e hc hn => (h y c e hc hn).trans
          ⟨fun h => h.trans (_root_.neg_neg ((TangentOrientation.toFun s) y)), fun h => h.trans (_root_.neg_neg ((TangentOrientation.toFun s) y)).symm⟩
    · cases outgoing
      · exact h'
      · exact fun y c e hc hn => (h' y c e hc hn).trans
          ⟨fun h => h.trans (_root_.neg_neg ((TangentOrientation.toFun s') y)), fun h => h.trans (_root_.neg_neg ((TangentOrientation.toFun s') y)).symm⟩

/-- The cobordisms of a background structure are exactly the structured cobordisms of its bordism
structure: the same manifold, the same structure and the same inclusions of the ends. -/
def cobordismEquivStar (B : BackgroundStructure.{u} d) (hB : BoundaryIsInduced B)
    (Y₀ Y₁ : ClosedStarManifold B.slice) :
    B.Cobordism Y₀ Y₁ ≃ StarCobordism (B.toBordismStructure hB) Y₀ Y₁ where
  toFun M :=
    { W := M.carrier
      compactSpace := M.compactSpace
      t2Space := M.t2Space
      str := M.str
      inclIn := M.inclIn
      inclOut := M.inclOut
      isSmoothEmbedding_inclIn := M.isSmoothEmbedding_inclIn
      isSmoothEmbedding_inclOut := M.isSmoothEmbedding_inclOut
      disjoint_range := M.disjoint_range
      range_union := M.range_union
      induces_in := M.isBoundary_in
      induces_out := M.isBoundary_out }
  invFun M :=
    { carrier := M.W
      topologicalSpace := M.topologicalSpace
      chartedSpace := M.chartedSpace
      isManifold := M.isManifold
      compactSpace := M.compactSpace
      t2Space := M.t2Space
      str := M.str
      inclIn := M.inclIn
      inclOut := M.inclOut
      isSmoothEmbedding_inclIn := M.isSmoothEmbedding_inclIn
      isSmoothEmbedding_inclOut := M.isSmoothEmbedding_inclOut
      disjoint_range := M.disjoint_range
      range_union := M.range_union
      isBoundary_in := M.induces_in
      isBoundary_out := M.induces_out }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Example: the oriented unit interval is a cobordism from the positive point to itself. -/
def interval : (orientation.{0} 0).Cobordism (ofOriented ClosedOrientedManifold.ptPlus)
    (ofOriented ClosedOrientedManifold.ptPlus) :=
  cobordismEquiv _ _ ClosedOrientedManifold.Cobordism.interval

/-- Example: the two oriented strands over two positive points, the strand entered at the point
`y` being left at the point `σ y`. -/
def strands (σ : ClosedOrientedManifold.twoPoints ≃ₜ ClosedOrientedManifold.twoPoints) :
    (orientation.{0} 0).Cobordism (ofOriented ClosedOrientedManifold.twoPoints)
      (ofOriented ClosedOrientedManifold.twoPoints) :=
  cobordismEquiv _ _ (ClosedOrientedManifold.Cobordism.strands σ)

namespace Cobordism

variable {B : BackgroundStructure.{u} d} {Y₀ Y₁ Y₂ : ClosedStarManifold B.slice}

/-- The outgoing end of a cobordism lies in its boundary. -/
theorem range_inclOut_subset_boundary (M : B.Cobordism Y₀ Y₁) :
    range M.inclOut ⊆ ((𝓡 d).prod (𝓡∂ 1)).boundary M.carrier :=
  M.range_union ▸ subset_union_right

/-- The incoming end of a cobordism lies in its boundary. -/
theorem range_inclIn_subset_boundary (M : B.Cobordism Y₀ Y₁) :
    range M.inclIn ⊆ ((𝓡 d).prod (𝓡∂ 1)).boundary M.carrier :=
  M.range_union ▸ subset_union_left

/-- The structure induced on the incoming end is that of `Y₀`, and no other. -/
theorem preserves_of_isBoundary_inclIn (M : B.Cobordism Y₀ Y₁) {s : B.slice.Str Y₀.carrier}
    (h : B.IsBoundary M.str M.inclIn s) :
    B.slice.Preserves s Y₀.str (Diffeomorph.refl (𝓡 d) Y₀.carrier ∞) :=
  B.isBoundary_unique M.isSmoothEmbedding_inclIn M.range_inclIn_subset_boundary h
    M.isBoundary_in

/-- The structure induced on the outgoing end is the reverse of that of `Y₁`, and no other: any
structure induced along the inclusion of the outgoing end is the reverse of that of `Y₁`. -/
theorem preserves_neg_of_isBoundary_inclOut (M : B.Cobordism Y₀ Y₁) {s : B.slice.Str Y₁.carrier}
    (h : B.IsBoundary M.str M.inclOut s) :
    B.slice.Preserves s (B.neg Y₁.str) (Diffeomorph.refl (𝓡 d) Y₁.carrier ∞) :=
  B.isBoundary_unique M.isSmoothEmbedding_inclOut M.range_inclOut_subset_boundary h
    M.isBoundary_out

/-- Something that fails it: for orientations, the outgoing end of a cobordism to a nonempty
manifold does not carry the induced structure itself. -/
theorem not_isBoundary_inclOut_orientation
    {Y₀ Y₁ : ClosedStarManifold (orientation.{u} d).slice} [Nonempty Y₁.carrier]
    (M : (orientation.{u} d).Cobordism Y₀ Y₁) :
    ¬ (orientation.{u} d).IsBoundary M.str M.inclOut Y₁.str := fun h =>
  TangentOrientationSanity.not_isPreservedBy_id_neg
    (Y₁.str : TangentOrientation (𝓡 d) Y₁.carrier d) (M.preserves_neg_of_isBoundary_inclOut h)

/-! ### Equivalence -/

/-- Every cobordism is equivalent to itself. -/
theorem Equivalent.refl (M : B.Cobordism Y₀ Y₁) : M.Equivalent M :=
  ⟨Diffeomorph.refl _ _ _, B.bulk.preserves_refl M.str, rfl, rfl⟩

/-- Equivalence of cobordisms is symmetric. -/
theorem Equivalent.symm {M M' : B.Cobordism Y₀ Y₁} (h : M.Equivalent M') : M'.Equivalent M := by
  obtain ⟨φ, hφ, h₀, h₁⟩ := h
  refine ⟨φ.symm, B.bulk.preserves_symm hφ, funext fun y => ?_, funext fun y => ?_⟩
  · rw [← h₀]
    exact φ.symm_apply_apply _
  · rw [← h₁]
    exact φ.symm_apply_apply _

/-- Equivalence of cobordisms is transitive. -/
theorem Equivalent.trans {M M' M'' : B.Cobordism Y₀ Y₁} (h : M.Equivalent M')
    (h' : M'.Equivalent M'') : M.Equivalent M'' := by
  obtain ⟨φ, hφ, h₀, h₁⟩ := h
  obtain ⟨ψ, hψ, k₀, k₁⟩ := h'
  refine ⟨φ.trans ψ, B.bulk.preserves_trans hφ hψ, funext fun y => ?_, funext fun y => ?_⟩
  · rw [← k₀, ← h₀]
    rfl
  · rw [← k₁, ← h₁]
    rfl

end Cobordism

/-- For orientations, two cobordisms are equivalent exactly when they are diffeomorphic as
oriented cobordisms. -/
theorem equivalent_iff_diffeomorphic {Y₀ Y₁ : ClosedOrientedManifold.{u} d}
    (W W' : Y₀.Cobordism Y₁) :
    (cobordismEquiv Y₀ Y₁ W).Equivalent (cobordismEquiv Y₀ Y₁ W') ↔ W.Diffeomorphic W' :=
  Iff.rfl

/-- Two cobordisms of a background structure are equivalent exactly when they are diffeomorphic
as structured cobordisms of its bordism structure. -/
theorem equivalent_iff_starCobordism_diffeomorphic (B : BackgroundStructure.{u} d)
    (hB : BoundaryIsInduced B)
    {Y₀ Y₁ : ClosedStarManifold B.slice} (M M' : B.Cobordism Y₀ Y₁) :
    M.Equivalent M' ↔
      (cobordismEquivStar B hB Y₀ Y₁ M).Diffeomorphic (cobordismEquivStar B hB Y₀ Y₁ M') :=
  Iff.rfl

/-- Example: the interval with the opposite orientation, entered at `1` and left at `0`, is
equivalent to the interval: two cobordisms that give the same morphism. -/
theorem interval_dual_equivalent :
    (cobordismEquiv _ _ ClosedOrientedManifold.Cobordism.interval.dual).Equivalent interval :=
  ClosedOrientedManifold.Cobordism.interval_dual_diffeomorphic

/-- Something that fails it: the two straight strands and the two crossing strands are not
equivalent. -/
theorem not_equivalent_strands_swapPoints :
    ¬ (strands (Homeomorph.refl _)).Equivalent (strands ClosedOrientedManifold.swapPoints) :=
  ClosedOrientedManifold.Cobordism.not_diffeomorphic_strands_swapPoints

/-- Something that fails it: the identification of the outgoing end matters. There are two
cobordisms with the same structured manifold and the same inclusion of the incoming end which
are not equivalent, the straight strands and the crossing strands. -/
theorem exists_not_equivalent :
    ∃ (B : BackgroundStructure.{0} 0) (Y₀ Y₁ : ClosedStarManifold B.slice)
      (M M' : B.Cobordism Y₀ Y₁), M.toStarManifold = M'.toStarManifold ∧
        HEq M.inclIn M'.inclIn ∧ ¬ M.Equivalent M' :=
  ⟨orientation 0, _, _, strands (Homeomorph.refl _), strands ClosedOrientedManifold.swapPoints,
    rfl, HEq.rfl, not_equivalent_strands_swapPoints⟩

/-! ### Gluing -/

/-- For orientations, gluing is the gluing of oriented cobordisms. -/
theorem isGluing_iff {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} d} (W₁ : Y₀.Cobordism Y₁)
    (W₂ : Y₁.Cobordism Y₂) (W : Y₀.Cobordism Y₂) :
    (cobordismEquiv Y₀ Y₁ W₁).IsGluing (cobordismEquiv Y₁ Y₂ W₂) (cobordismEquiv Y₀ Y₂ W) ↔
      W₁.IsGluing W₂ W :=
  Iff.rfl

/-- Example: the interval is glued from two intervals, its first half and its second half. -/
theorem interval_isGluing : interval.IsGluing interval interval :=
  ClosedOrientedManifold.Cobordism.interval_isGluing

/-- Example: there is a gluing along a nonempty common end, that of the interval from two
intervals along a point. -/
theorem exists_isGluing_nonempty :
    ∃ (B : BackgroundStructure.{0} 0) (Y₀ Y₁ Y₂ : ClosedStarManifold B.slice)
      (M₁ : B.Cobordism Y₀ Y₁) (M₂ : B.Cobordism Y₁ Y₂) (M : B.Cobordism Y₀ Y₂),
      Nonempty Y₁.carrier ∧ M₁.IsGluing M₂ M :=
  ⟨orientation 0, _, _, _, interval, interval, interval, ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩,
    interval_isGluing⟩

/-- Something that fails it: gluing the two straight strands to themselves does not give the two
crossing strands. -/
theorem not_isGluing_strands_swapPoints :
    ¬ (strands (Homeomorph.refl _)).IsGluing (strands (Homeomorph.refl _))
      (strands ClosedOrientedManifold.swapPoints) :=
  ClosedOrientedManifold.Cobordism.not_isGluing_strands_swapPoints

/-- The seam of a gluing: the two pieces meet along the common end, each point of which is a
point of both. -/
theorem Cobordism.IsGluing.exists_seam {B : BackgroundStructure.{u} d}
    {Y₀ Y₁ Y₂ : ClosedStarManifold B.slice} {M₁ : B.Cobordism Y₀ Y₁} {M₂ : B.Cobordism Y₁ Y₂}
    {M : B.Cobordism Y₀ Y₂} (h : M₁.IsGluing M₂ M) :
    ∃ (j₁ : M₁.carrier → M.carrier) (j₂ : M₂.carrier → M.carrier),
      (∀ y, j₁ (M₁.inclOut y) = j₂ (M₂.inclIn y)) ∧
      range j₁ ∩ range j₂ = range (j₁ ∘ M₁.inclOut) ∧ range j₁ ∪ range j₂ = univ := by
  obtain ⟨j₁, j₂, -, -, -, -, -, -, -, -, hu, hi, hs, -, -⟩ := h
  exact ⟨j₁, j₂, fun y => congrFun hs y, hi, hu⟩

/-! ### Cylinders -/

/-- The cylinder over a closed structured manifold, with the structure of the cylinder, entered
at the end `0` and left at the end `1`. -/
def cylinderCobordism (B : BackgroundStructure.{u} d) (Y : ClosedStarManifold B.slice) :
    B.Cobordism Y Y :=
  haveI := Y.compactSpace
  haveI := Y.t2Space
  { carrier := Y.carrier × unitInterval
    str := B.cylinder Y
    inclIn := fun y => (y, 0)
    inclOut := fun y => (y, 1)
    isSmoothEmbedding_inclIn :=
      isSmoothEmbedding_prodMk_end (Diffeomorph.refl (𝓡 d) Y.carrier ∞) (Or.inl rfl)
    isSmoothEmbedding_inclOut :=
      isSmoothEmbedding_prodMk_end (Diffeomorph.refl (𝓡 d) Y.carrier ∞) (Or.inr rfl)
    disjoint_range := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨y, rfl⟩ ⟨y', h⟩
      exact one_ne_zero (congrArg (fun p : Y.carrier × unitInterval => (p.2 : ℝ)) h)
    range_union := by
      rw [boundary_prod_unitInterval]
      ext ⟨y, t⟩
      constructor
      · rintro (⟨y', h⟩ | ⟨y', h⟩)
        · exact ⟨mem_univ _, Or.inl (congrArg Prod.snd h).symm⟩
        · exact ⟨mem_univ _, Or.inr (congrArg Prod.snd h).symm⟩
      · rintro ⟨-, h | h⟩
        · exact Or.inl ⟨y, Prod.ext rfl h.symm⟩
        · exact Or.inr ⟨y, Prod.ext rfl h.symm⟩
    isBoundary_in := B.isBoundary_cylinder_zero Y
    isBoundary_out := B.isBoundary_cylinder_one Y }

/-- Every closed structured manifold has a cylinder, the representative of its identity
morphism: the product with the unit interval, entered at `0` and left at `1`. -/
theorem exists_isCylinder (B : BackgroundStructure.{u} d) (Y : ClosedStarManifold B.slice) :
    ∃ M : B.Cobordism Y Y, M.IsCylinder ∧ M.carrier = (Y.carrier × unitInterval) :=
  ⟨cylinderCobordism B Y, ⟨Diffeomorph.refl _ _ _, B.bulk.preserves_refl _, fun _ => rfl,
    fun _ => rfl⟩, rfl⟩

namespace Cobordism

variable {B : BackgroundStructure.{u} d} {Y : ClosedStarManifold B.slice}

/-- Any two cylinders over `Y` are equivalent: the identity morphism is one class. -/
theorem IsCylinder.equivalent {M M' : B.Cobordism Y Y} (h : M.IsCylinder) (h' : M'.IsCylinder) :
    M.Equivalent M' := by
  obtain ⟨φ, hφ, h₀, h₁⟩ := h
  obtain ⟨ψ, hψ, k₀, k₁⟩ := h'
  refine ⟨φ.symm.trans ψ, B.bulk.preserves_trans (B.bulk.preserves_symm hφ) hψ,
    funext fun y => ?_, funext fun y => ?_⟩
  · show ψ (φ.symm (M.inclIn y)) = M'.inclIn y
    rw [← h₀ y, φ.symm_apply_apply, k₀]
  · show ψ (φ.symm (M.inclOut y)) = M'.inclOut y
    rw [← h₁ y, φ.symm_apply_apply, k₁]

/-- A cobordism equivalent to a cylinder is a cylinder. -/
theorem IsCylinder.of_equivalent {M M' : B.Cobordism Y Y} (h : M.IsCylinder)
    (e : M.Equivalent M') : M'.IsCylinder := by
  obtain ⟨φ, hφ, h₀, h₁⟩ := h
  obtain ⟨ψ, hψ, k₀, k₁⟩ := e
  refine ⟨φ.trans ψ, B.bulk.preserves_trans hφ hψ, fun y => ?_, fun y => ?_⟩
  · show ψ (φ (y, 0)) = M'.inclIn y
    rw [h₀, ← k₀]
    rfl
  · show ψ (φ (y, 1)) = M'.inclOut y
    rw [h₁, ← k₁]
    rfl

end Cobordism

/-- Something that fails it: the two crossing strands are not the cylinder over the two points,
because a cylinder joins every point of the incoming end to the same point of the outgoing
end. -/
theorem not_isCylinder_strands_swapPoints :
    ¬ (strands ClosedOrientedManifold.swapPoints).IsCylinder := by
  rintro ⟨φ, -, h₀, h₁⟩
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have hp : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  let y : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0) := Sum.inl 0
  have hc : Continuous fun t : unitInterval => (φ (y, t)).1 :=
    continuous_fst.comp (φ.continuous.comp (continuous_const.prodMk continuous_id))
  have h3 := hp.constant hc (x := 0) (y := 1)
  rw [h₀ y, h₁ y] at h3
  exact Sum.inl_ne_inr h3

/-! ### The cobordism category -/

namespace Cobordism

variable {B : BackgroundStructure.{u} d} {Y₀ Y₁ : ClosedStarManifold B.slice}

/-- Equivalence of cobordisms is an equivalence relation. -/
theorem equivalent_equivalence :
    Equivalence (Equivalent (B := B) (Y₀ := Y₀) (Y₁ := Y₁)) :=
  ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

/-- The two ends of a cobordism together embed their disjoint union: no point of the boundary
is reached twice. -/
theorem injective_sumElim_inclusions (M : B.Cobordism Y₀ Y₁) :
    Function.Injective (Sum.elim M.inclIn M.inclOut) :=
  M.isSmoothEmbedding_inclIn.isEmbedding.injective.sumElim
    M.isSmoothEmbedding_inclOut.isEmbedding.injective fun a b =>
      M.disjoint_range.ne_of_mem ⟨a, rfl⟩ ⟨b, rfl⟩

/-- Two cobordisms give the same morphism exactly when they are equivalent. -/
theorem toClass_eq_iff (M M' : B.Cobordism Y₀ Y₁) :
    M.toClass = M'.toClass ↔ M.Equivalent M' :=
  equivalent_equivalence.quot_mk_eq_iff M M'

end Cobordism

/-- Every morphism is the class of a cobordism. -/
theorem CobordismClass.exists_toClass_eq {B : BackgroundStructure.{u} d}
    {Y₀ Y₁ : ClosedStarManifold B.slice} (f : B.CobordismClass Y₀ Y₁) :
    ∃ M : B.Cobordism Y₀ Y₁, M.toClass = f :=
  Quot.exists_rep f

/-- There is a morphism from `Y₀` to `Y₁` exactly when there is a cobordism from `Y₀` to `Y₁`. -/
theorem nonempty_cobordismClass_iff (B : BackgroundStructure.{u} d)
    (Y₀ Y₁ : ClosedStarManifold B.slice) :
    Nonempty (B.CobordismClass Y₀ Y₁) ↔ Nonempty (B.Cobordism Y₀ Y₁) :=
  ⟨fun ⟨f⟩ => (CobordismClass.exists_toClass_eq f).elim fun M _ => ⟨M⟩, fun ⟨M⟩ => ⟨M.toClass⟩⟩

/-- Example: the interval with the opposite orientation, entered at `1` and left at `0`, gives
the same morphism of the positive point as the interval. -/
theorem interval_dual_toClass :
    (cobordismEquiv _ _ ClosedOrientedManifold.Cobordism.interval.dual).toClass =
      interval.toClass :=
  (Cobordism.toClass_eq_iff _ _).2 interval_dual_equivalent

/-- Something that fails it: the straight and the crossing strands give different morphisms. -/
theorem strands_toClass_ne :
    (strands (Homeomorph.refl _)).toClass ≠ (strands ClosedOrientedManifold.swapPoints).toClass :=
  fun h => not_equivalent_strands_swapPoints ((Cobordism.toClass_eq_iff _ _).1 h)

namespace CobordismCategory

variable {B : BackgroundStructure.{u} d}

/-- A cobordism category is a category: its objects are the closed structured manifolds, its
morphisms the classes of cobordisms. -/
@[instance_reducible]
def toCategory (C : B.CobordismCategory) :
    CategoryTheory.Category (ClosedStarManifold B.slice) where
  Hom := B.CobordismClass
  id := C.id
  comp := C.comp
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc

/-- In a cobordism category, two cobordisms glued from the same pair are equivalent: the
composite does not depend on the gluing. -/
theorem equivalent_of_isGluing (C : B.CobordismCategory) {Y₀ Y₁ Y₂ : ClosedStarManifold B.slice}
    {M₁ : B.Cobordism Y₀ Y₁} {M₂ : B.Cobordism Y₁ Y₂} {M M' : B.Cobordism Y₀ Y₂}
    (h : M₁.IsGluing M₂ M) (h' : M₁.IsGluing M₂ M') : M.Equivalent M' :=
  (Cobordism.toClass_eq_iff M M').1 ((C.comp_toClass h).symm.trans (C.comp_toClass h'))

/-- The identity of `Y` is the class of the product of `Y` with the unit interval. -/
theorem id_eq_toClass_cylinderCobordism (C : B.CobordismCategory)
    (Y : ClosedStarManifold B.slice) : C.id Y = (cylinderCobordism B Y).toClass :=
  C.id_eq_toClass ⟨Diffeomorph.refl _ _ _, B.bulk.preserves_refl _, fun _ => rfl, fun _ => rfl⟩

/-- The unit law on the left, for cobordisms: gluing a cylinder over `Y₀` to a cobordism `M`
from `Y₀` gives a cobordism equivalent to `M`. -/
theorem equivalent_of_isGluing_isCylinder_left (C : B.CobordismCategory)
    {Y₀ Y₁ : ClosedStarManifold B.slice} {U : B.Cobordism Y₀ Y₀} {M M' : B.Cobordism Y₀ Y₁}
    (hU : U.IsCylinder) (h : U.IsGluing M M') : M'.Equivalent M :=
  (Cobordism.toClass_eq_iff M' M).1 ((C.comp_toClass h).symm.trans
    ((congrArg (fun f => C.comp f M.toClass) (C.id_eq_toClass hU).symm).trans
      (C.id_comp M.toClass)))

/-- The unit law on the right, for cobordisms: gluing a cobordism `M` to `Y₁` to a cylinder over
`Y₁` gives a cobordism equivalent to `M`. -/
theorem equivalent_of_isGluing_isCylinder_right (C : B.CobordismCategory)
    {Y₀ Y₁ : ClosedStarManifold B.slice} {U : B.Cobordism Y₁ Y₁} {M M' : B.Cobordism Y₀ Y₁}
    (hU : U.IsCylinder) (h : M.IsGluing U M') : M'.Equivalent M :=
  (Cobordism.toClass_eq_iff M' M).1 ((C.comp_toClass h).symm.trans
    ((congrArg (fun f => C.comp M.toClass f) (C.id_eq_toClass hU).symm).trans
      (C.comp_id M.toClass)))

/-- The cobordism category of a background structure is unique: gluing determines the
composition, and the cylinders determine the identities. -/
theorem eq (C C' : B.CobordismCategory) : C = C' := by
  have hid : C.id = C'.id := funext fun Y =>
    (C.id_eq_toClass_cylinderCobordism Y).trans (C'.id_eq_toClass_cylinderCobordism Y).symm
  have hcomp : @CobordismCategory.comp _ _ C = @CobordismCategory.comp _ _ C' := by
    funext Y₀ Y₁ Y₂ f g
    obtain ⟨M₁, rfl⟩ := CobordismClass.exists_toClass_eq f
    obtain ⟨M₂, rfl⟩ := CobordismClass.exists_toClass_eq g
    obtain ⟨M, hM⟩ := C.exists_isGluing M₁ M₂
    exact (C.comp_toClass hM).trans (C'.comp_toClass hM).symm
  cases C
  cases C'
  cases hid
  cases hcomp
  rfl

/-- Something that fails it: for orientations, the identity of the two points is not the class
of the crossing strands. -/
theorem id_ne_toClass_strands_swapPoints (C : (orientation.{0} 0).CobordismCategory) :
    C.id (ofOriented ClosedOrientedManifold.twoPoints) ≠
      (strands ClosedOrientedManifold.swapPoints).toClass := fun h =>
  not_isCylinder_strands_swapPoints
    (Cobordism.IsCylinder.of_equivalent
      ⟨Diffeomorph.refl _ _ _, (orientation.{0} 0).bulk.preserves_refl _, fun _ => rfl,
        fun _ => rfl⟩
      ((Cobordism.toClass_eq_iff _ _).1
        ((C.id_eq_toClass_cylinderCobordism _).symm.trans h)))

end CobordismCategory

/-! ### The cobordism of a diffeomorphism -/

namespace Cobordism

variable {B : BackgroundStructure.{u} d} {Y₀ Y₁ Y₁' : ClosedStarManifold B.slice}

/-- The cobordism `M` with its outgoing end reparametrised by a structure-preserving
diffeomorphism `φ` from `Y₁` to `Y₁'`: the point `φ y` of `Y₁'` sits where `y` sat. -/
def reparamOut (M : B.Cobordism Y₀ Y₁)
    (φ : Diffeomorph (𝓡 d) (𝓡 d) Y₁.carrier Y₁'.carrier ∞)
    (hφ : B.slice.Preserves Y₁.str Y₁'.str φ) : B.Cobordism Y₀ Y₁' :=
  haveI := M.compactSpace
  haveI := M.t2Space
  { carrier := M.carrier
    str := M.str
    inclIn := M.inclIn
    inclOut := M.inclOut ∘ φ.symm
    isSmoothEmbedding_inclIn := M.isSmoothEmbedding_inclIn
    isSmoothEmbedding_inclOut := M.isSmoothEmbedding_inclOut.comp_diffeomorph φ.symm
    disjoint_range := by
      rw [show range (M.inclOut ∘ φ.symm) = range M.inclOut from
        Function.Surjective.range_comp (f := (φ.symm : Y₁'.carrier → Y₁.carrier))
          φ.symm.surjective M.inclOut]
      exact M.disjoint_range
    range_union := by
      rw [show range (M.inclOut ∘ φ.symm) = range M.inclOut from
        Function.Surjective.range_comp (f := (φ.symm : Y₁'.carrier → Y₁.carrier))
          φ.symm.surjective M.inclOut]
      exact M.range_union
    isBoundary_in := M.isBoundary_in
    isBoundary_out := B.isBoundary_comp M.isSmoothEmbedding_inclOut.isImmersion.contMDiff
      M.isBoundary_out (B.preserves_neg (B.slice.preserves_symm hφ)) }

end Cobordism

/-- The cobordism of a structure-preserving diffeomorphism `φ` from `Y` to `Y'`: the cylinder
over `Y`, entered at `0` by `y ↦ (y, 0)` and left at `1` through `φ`, the point `φ y` of `Y'`
sitting at `(y, 1)`. -/
def ofDiffeomorph (B : BackgroundStructure.{u} d) {Y Y' : ClosedStarManifold B.slice}
    (φ : Diffeomorph (𝓡 d) (𝓡 d) Y.carrier Y'.carrier ∞)
    (hφ : B.slice.Preserves Y.str Y'.str φ) : B.Cobordism Y Y' :=
  (cylinderCobordism B Y).reparamOut φ hφ

/-- Example: the cobordism of the identity diffeomorphism is the cylinder. -/
theorem isCylinder_ofDiffeomorph_refl (B : BackgroundStructure.{u} d)
    (Y : ClosedStarManifold B.slice) :
    (ofDiffeomorph B (Diffeomorph.refl (𝓡 d) Y.carrier ∞)
      (B.slice.preserves_refl Y.str)).IsCylinder :=
  ⟨Diffeomorph.refl _ _ _, B.bulk.preserves_refl _, fun _ => rfl, fun _ => rfl⟩

/-- The cobordisms of two diffeomorphisms `φ` and `ψ` from `Y` to `Y'` are equivalent exactly
when `φ` and `ψ` are pseudo-isotopic: a structure-preserving diffeomorphism of the cylinder over
`Y` is the identity on the end `0` and `ψ⁻¹ ∘ φ` on the end `1`. -/
theorem ofDiffeomorph_equivalent_iff (B : BackgroundStructure.{u} d)
    {Y Y' : ClosedStarManifold B.slice} (φ ψ : Diffeomorph (𝓡 d) (𝓡 d) Y.carrier Y'.carrier ∞)
    (hφ : B.slice.Preserves Y.str Y'.str φ) (hψ : B.slice.Preserves Y.str Y'.str ψ) :
    (ofDiffeomorph B φ hφ).Equivalent (ofDiffeomorph B ψ hψ) ↔
      ∃ g : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (Y.carrier × unitInterval)
          (Y.carrier × unitInterval) ∞,
        B.bulk.Preserves (B.cylinder Y) (B.cylinder Y) g ∧ (∀ y, g (y, 0) = (y, 0)) ∧
          ∀ y, g (y, 1) = (ψ.symm (φ y), 1) := by
  constructor
  · rintro ⟨g, hg, h₀, h₁⟩
    refine ⟨g, hg, fun y => congrFun h₀ y, fun y => ?_⟩
    have h : g (φ.symm (φ y), 1) = (ψ.symm (φ y), 1) := congrFun h₁ (φ y)
    rwa [φ.symm_apply_apply] at h
  · rintro ⟨g, hg, h₀, h₁⟩
    refine ⟨g, hg, funext h₀, funext fun y' => ?_⟩
    show g (φ.symm y', 1) = (ψ.symm y', 1)
    rw [h₁, φ.apply_symm_apply]

namespace CobordismCategory

variable {B : BackgroundStructure.{u} d}

/-- The identity of `Y` is the class of the cobordism of the identity diffeomorphism. -/
theorem id_eq_toClass_ofDiffeomorph_refl (C : B.CobordismCategory)
    (Y : ClosedStarManifold B.slice) :
    C.id Y = (ofDiffeomorph B (Diffeomorph.refl (𝓡 d) Y.carrier ∞)
      (B.slice.preserves_refl Y.str)).toClass :=
  C.id_eq_toClass (isCylinder_ofDiffeomorph_refl B Y)

/-- Composing with the cobordism of a diffeomorphism reparametrises the outgoing end. -/
theorem comp_toClass_ofDiffeomorph (C : B.CobordismCategory)
    {Y₀ Y₁ Y₁' : ClosedStarManifold B.slice} (M : B.Cobordism Y₀ Y₁)
    (φ : Diffeomorph (𝓡 d) (𝓡 d) Y₁.carrier Y₁'.carrier ∞)
    (hφ : B.slice.Preserves Y₁.str Y₁'.str φ) :
    C.comp M.toClass (ofDiffeomorph B φ hφ).toClass = (M.reparamOut φ hφ).toClass := by
  obtain ⟨G, hG⟩ := C.exists_isGluing M (cylinderCobordism B Y₁)
  obtain ⟨f, hf, h₀, h₁⟩ := C.equivalent_of_isGluing_isCylinder_right
    ⟨Diffeomorph.refl _ _ _, B.bulk.preserves_refl _, fun _ => rfl, fun _ => rfl⟩ hG
  obtain ⟨j₁, j₂, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hG
  have hG' : M.IsGluing (ofDiffeomorph B φ hφ) (G.reparamOut φ hφ) :=
    ⟨j₁, j₂, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, by
      show j₂ ∘ ((cylinderCobordism B Y₁).inclOut ∘ φ.symm) = G.inclOut ∘ φ.symm
      rw [← a13]
      rfl⟩
  rw [C.comp_toClass hG']
  exact (Cobordism.toClass_eq_iff _ _).2 ⟨f, hf, h₀, by
    show f ∘ (G.inclOut ∘ φ.symm) = M.inclOut ∘ φ.symm
    rw [← h₁]
    rfl⟩

/-- The cobordisms of diffeomorphisms compose like the diffeomorphisms. -/
theorem comp_toClass_ofDiffeomorph_ofDiffeomorph (C : B.CobordismCategory)
    {Y Y' Y'' : ClosedStarManifold B.slice}
    (φ : Diffeomorph (𝓡 d) (𝓡 d) Y.carrier Y'.carrier ∞)
    (hφ : B.slice.Preserves Y.str Y'.str φ)
    (ψ : Diffeomorph (𝓡 d) (𝓡 d) Y'.carrier Y''.carrier ∞)
    (hψ : B.slice.Preserves Y'.str Y''.str ψ) :
    C.comp (ofDiffeomorph B φ hφ).toClass (ofDiffeomorph B ψ hψ).toClass =
      (ofDiffeomorph B (φ.trans ψ) (B.slice.preserves_trans hφ hψ)).toClass := by
  rw [C.comp_toClass_ofDiffeomorph]
  exact (Cobordism.toClass_eq_iff _ _).2
    ⟨Diffeomorph.refl _ _ _, B.bulk.preserves_refl _, rfl, rfl⟩

end CobordismCategory

/-! ### The oriented cobordism category -/

/-- For orientations, the classes of cobordisms are the classes of oriented cobordisms. -/
def classEquiv (Y₀ Y₁ : ClosedStarManifold (orientation.{u} d).slice) :
    ClosedOrientedManifold.CobordismClass (toOriented Y₀) (toOriented Y₁) ≃
      (orientation.{u} d).CobordismClass Y₀ Y₁ :=
  Quot.congr (cobordismEquiv (toOriented Y₀) (toOriented Y₁)) fun _ _ => Iff.rfl

/-- Example: the cobordism category of oriented manifolds. The composite of two classes is the
class of a gluing of two of their members, and the identity is the class of the cylinder. -/
def orientationCategory (d : ℕ) : (orientation.{u} d).CobordismCategory where
  id Y := classEquiv Y Y (SmoothCob.idClass (toOriented Y))
  comp {Y₀ Y₁ Y₂} f g := classEquiv Y₀ Y₂
    (SmoothCob.compClass ((classEquiv Y₀ Y₁).symm f) ((classEquiv Y₁ Y₂).symm g))
  exists_isGluing {Y₀ Y₁ Y₂} M₁ M₂ := by
    obtain ⟨W, hW⟩ := BordismConstruction.exists_isGluing d
      ((cobordismEquiv (toOriented Y₀) (toOriented Y₁)).symm M₁)
      ((cobordismEquiv (toOriented Y₁) (toOriented Y₂)).symm M₂)
    exact ⟨cobordismEquiv (toOriented Y₀) (toOriented Y₂) W, hW⟩
  comp_toClass {Y₀ Y₁ Y₂ M₁ M₂ M} h :=
    congrArg (classEquiv Y₀ Y₂)
      (SmoothCob.comp_eq_of_isGluing (X := ⟨toOriented Y₀⟩) (Y := ⟨toOriented Y₁⟩)
        (Z := ⟨toOriented Y₂⟩)
        (W₁ := (cobordismEquiv (toOriented Y₀) (toOriented Y₁)).symm M₁)
        (W₂ := (cobordismEquiv (toOriented Y₁) (toOriented Y₂)).symm M₂)
        (W := (cobordismEquiv (toOriented Y₀) (toOriented Y₂)).symm M) h)
  id_eq_toClass {Y M} hM := by
    obtain ⟨φ, hφ, h₀, h₁⟩ := hM
    have key : SmoothCob.idClass (toOriented Y) =
        ((cobordismEquiv (toOriented Y) (toOriented Y)).symm M).toClass := by
      rcases isEmpty_or_nonempty Y.carrier with hY | hY
      · have hY' : IsEmpty (toOriented Y) := hY
        obtain ⟨U, hE, hU⟩ := SmoothCob.id_eq_empty (⟨toOriented Y⟩ : SmoothCob.{u} d)
        have hM' : IsEmpty ((cobordismEquiv (toOriented Y) (toOriented Y)).symm M).W :=
          Function.isEmpty φ.symm
        exact hU.symm.trans (Quot.sound
          ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
             contMDiff_toFun := fun x => isEmptyElim x
             contMDiff_invFun := fun x => isEmptyElim x }, fun x => isEmptyElim x,
            funext fun y => isEmptyElim y, funext fun y => isEmptyElim y⟩)
      · have hY' : Nonempty (toOriented Y) := hY
        exact (SmoothCob.id_eq_toClass (⟨toOriented Y⟩ : SmoothCob.{u} d) _
          (BordismConstruction.cylinder_isUnit (toOriented Y)).2).trans
          (Quot.sound ⟨φ, hφ, funext h₀, funext h₁⟩)
    exact congrArg (classEquiv Y Y) key
  id_comp {Y₀ Y₁} f := by
    show classEquiv Y₀ Y₁ (SmoothCob.compClass
      ((classEquiv Y₀ Y₀).symm (classEquiv Y₀ Y₀ (SmoothCob.idClass (toOriented Y₀))))
      ((classEquiv Y₀ Y₁).symm f)) = f
    rw [Equiv.symm_apply_apply, SmoothCob.idClass_compClass, Equiv.apply_symm_apply]
  comp_id {Y₀ Y₁} f := by
    show classEquiv Y₀ Y₁ (SmoothCob.compClass ((classEquiv Y₀ Y₁).symm f)
      ((classEquiv Y₁ Y₁).symm (classEquiv Y₁ Y₁ (SmoothCob.idClass (toOriented Y₁))))) = f
    rw [Equiv.symm_apply_apply, SmoothCob.compClass_idClass, Equiv.apply_symm_apply]
  assoc {Y₀ Y₁ Y₂ Y₃} f g h := by
    show classEquiv Y₀ Y₃ (SmoothCob.compClass ((classEquiv Y₀ Y₂).symm (classEquiv Y₀ Y₂
        (SmoothCob.compClass ((classEquiv Y₀ Y₁).symm f) ((classEquiv Y₁ Y₂).symm g))))
        ((classEquiv Y₂ Y₃).symm h)) =
      classEquiv Y₀ Y₃ (SmoothCob.compClass ((classEquiv Y₀ Y₁).symm f)
        ((classEquiv Y₁ Y₃).symm (classEquiv Y₁ Y₃
          (SmoothCob.compClass ((classEquiv Y₁ Y₂).symm g) ((classEquiv Y₂ Y₃).symm h)))))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, SmoothCob.compClass_assoc]

/-- In the oriented cobordism category the composite of the classes of two oriented cobordisms
is the class of every oriented cobordism glued from them. -/
theorem orientationCategory_comp_toClass {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} d}
    {W₁ : Y₀.Cobordism Y₁} {W₂ : Y₁.Cobordism Y₂} {W : Y₀.Cobordism Y₂}
    (h : W₁.IsGluing W₂ W) :
    (orientationCategory.{u} d).comp (cobordismEquiv Y₀ Y₁ W₁).toClass
      (cobordismEquiv Y₁ Y₂ W₂).toClass = (cobordismEquiv Y₀ Y₂ W).toClass :=
  (orientationCategory.{u} d).comp_toClass h

/-- Example: in the oriented cobordism category the composite of the interval with itself is
the interval. -/
theorem orientationCategory_comp_interval :
    (orientationCategory.{0} 0).comp interval.toClass interval.toClass = interval.toClass :=
  (orientationCategory.{0} 0).comp_toClass interval_isGluing

/-- In the oriented cobordism category the identity of `Y` is the class of the product of `Y`
with the unit interval, with the product orientation. -/
theorem orientationCategory_id (Y : ClosedOrientedManifold.{u} d) :
    (orientationCategory.{u} d).id (ofOriented Y) =
      (cylinderCobordism (orientation.{u} d) (ofOriented Y)).toClass :=
  (orientationCategory.{u} d).id_eq_toClass_cylinderCobordism (ofOriented Y)

end

end BackgroundStructure
