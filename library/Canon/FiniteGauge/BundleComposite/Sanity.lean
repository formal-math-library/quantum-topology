/-
Tests for the composite of two based bundles glued along circles.
-/
import Canon.FiniteGauge.BundleComposite
import Canon.FiniteGauge.CylinderGroupoid.Sanity
import Canon.Lemmas.FiniteGauge.BundleMapGluing
import Canon.Lemmas.FiniteGauge.CylinderCircleCut
import Canon.Lemmas.FiniteGauge.CylinderSurface

/-!
# Tests for `FiniteGauge.BasedBundle.IsComposite`

* The cuts (`FiniteGauge.IsCircleCut`): the two pieces of a cut meet exactly in the circles,
  which are embedded in both pieces, and the whole space has the topology glued from the two
  pieces.  The copy of a circle in the first piece has the sign `+` and the copy in the second
  piece has the sign `-`: there is no cut along a circle whose copy in the first piece has the
  sign `-`.
* The signs are those of the orientations (`FiniteGauge.IsParametrisedBoundary`): reversing
  the orientation of a surface negates them, the boundary circles `z ↦ (0, z)` and `z ↦ (1, z)`
  of the cylinder `[0, 1] × S¹` have the signs `-` and `+` and no others, and the two halves are
  a cut of the oriented cylinder, which fails with the orientation of one half reversed.
* A composite is a composite along a cut, and it is a notion of isomorphism classes: it is kept
  by isomorphisms of the three bundles.
* A composite exists only if the restrictions of the two bundles to the two copies of each
  circle are isomorphic as based bundles over the circle.
* A composite is glued from the two bundles: their total spaces are closed subspaces of the total
  space of the composite which cover it and meet over the circles of the cut only.
* The composite is well defined up to isomorphism: two composites of the same two based bundles
  along a cut are isomorphic as based bundles.
* The cylinder, cut along its middle circle into two cylinders: `Q` is the composite of `Q₁` and
  `Q₂` exactly when the class of `Q` is the composite of the classes of `Q₁` and `Q₂` in the
  groupoid of based bundles over the cylinder (`FiniteGauge.cylinderGroupoid`).  So for the
  models `[T]_{⟨x₁, g₁⟩}` and `[T]_{⟨x₂, g₂⟩}` a composite exists exactly when
  `x₂ = g₁ x₁ g₁⁻¹`, it is `[T]_{⟨x₁, g₂ g₁⟩}`, and two composites of the same bundles are
  isomorphic.
* The same with all the data written out: for the circles `z ↦ (0, z)` and `z ↦ (1, z)`, the
  halves `(t, z) ↦ (t / 2, z)` and `(t, z) ↦ ((1 + t) / 2, z)`, and the labels read from lifted
  paths (`FiniteGauge.BasedBundle.HasLabels`); the product bundles with the chosen points
  `(0, 1, 1)` and `(1, 1, h)` compose by the product of the `h`.
* Non-examples: a based bundle over the cylinder with non-trivial holonomy around the boundary
  circle and a product bundle have no composite; with signs which do not follow the orientation,
  or with the sign `-` on the copy of the middle circle in the first half, there is no composite
  at all.
-/

namespace FiniteGauge

universe u v w

open CategoryTheory MulOpposite unitInterval _root_.FiniteGauge.PrincipalBundleB
open Module (finrank)
open scoped Manifold ContDiff

noncomputable section

/-! ### The cuts -/

section Cut

variable {Y₁ Y₂ Y : Type u} [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Y]
  {ι₁ ι₂ ι S : Type w} {φ₁ : ι₁ → C(Circle, Y₁)} {ε₁ : ι₁ → ℤˣ} {φ₂ : ι₂ → C(Circle, Y₂)}
  {ε₂ : ι₂ → ℤˣ} {φ : ι → C(Circle, Y)} {ε : ι → ℤˣ} {inl : C(Y₁, Y)} {inr : C(Y₂, Y)}
  {left : S → ι₁} {right : S → ι₂} {index : ι → ι₁ ⊕ ι₂}

/-- The two copies of a circle of a cut are glued by their parametrisations. -/
theorem IsCircleCut.inl_eq_inr (h : IsCircleCut φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index)
    (s : S) (z : Circle) : inl (φ₁ (left s) z) = inr (φ₂ (right s) z) :=
  (h.2.2.2.1 _ _).mpr ⟨s, z, rfl, rfl⟩

/-- The circles of a cut are embedded and pairwise disjoint in the second piece too. -/
theorem IsCircleCut.injective_right (h : IsCircleCut φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index) :
    Function.Injective fun q : S × Circle => φ₂ (right q.1) q.2 := by
  intro q q' hq
  refine h.2.2.2.2.1 (h.1.injective ?_)
  change inl (φ₁ (left q.1) q.2) = inl (φ₁ (left q'.1) q'.2)
  rw [h.inl_eq_inr, h.inl_eq_inr]
  exact congrArg inr hq

/-- The two pieces of a cut meet exactly in the circles of the cut. -/
theorem IsCircleCut.range_inter_range
    (h : IsCircleCut φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index) :
    Set.range inl ∩ Set.range inr = ⋃ s, Set.range fun z => inl (φ₁ (left s) z) := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨a, rfl⟩, b, hb⟩
    obtain ⟨s, z, rfl, -⟩ := (h.2.2.2.1 a b).mp hb.symm
    exact ⟨s, z, rfl⟩
  · rintro ⟨s, z, rfl⟩
    exact ⟨⟨_, rfl⟩, _, (h.inl_eq_inr s z).symm⟩

/-- The copies of distinct circles of a cut in the first piece are distinct boundary circles,
and so are those in the second piece. -/
theorem IsCircleCut.injective_left_right
    (h : IsCircleCut φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index) :
    Function.Injective left ∧ Function.Injective right := by
  constructor
  · intro s s' hs
    have h1 : φ₁ (left s) 1 = φ₁ (left s') 1 := by rw [hs]
    exact congrArg Prod.fst (h.2.2.2.2.1 (a₁ := (s, 1)) (a₂ := (s', 1)) h1)
  · intro s s' hs
    have h1 : φ₂ (right s) 1 = φ₂ (right s') 1 := by rw [hs]
    exact congrArg Prod.fst (h.injective_right (a₁ := (s, 1)) (a₂ := (s', 1)) h1)

/-- The whole space of a cut is glued from the two pieces: a map out of it is continuous
exactly when it is continuous on each piece. -/
theorem IsCircleCut.continuous_iff (h : IsCircleCut φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index)
    {Z : Type*} [TopologicalSpace Z] (f : Y → Z) :
    Continuous f ↔ Continuous (f ∘ inl) ∧ Continuous (f ∘ inr) := by
  refine ⟨fun hf => ⟨hf.comp inl.continuous, hf.comp inr.continuous⟩, fun hf => ?_⟩
  rw [continuous_iff_isClosed]
  intro C hC
  have hset : f ⁻¹' C = inl '' ((f ∘ inl) ⁻¹' C) ∪ inr '' ((f ∘ inr) ⁻¹' C) := by
    ext p
    constructor
    · intro hp
      rcases (Set.eq_univ_iff_forall.mp h.2.2.1) p with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨a, hp, rfl⟩
      · exact Or.inr ⟨b, hp, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ha
      · exact hb
  rw [hset]
  exact (h.1.isClosedMap _ (hC.preimage hf.1)).union (h.2.1.isClosedMap _ (hC.preimage hf.2))

/-- The base points of the boundary circles of the whole space are the images of the base
points of the boundary circles of the pieces which are no copies of circles of the cut. -/
theorem IsCircleCut.param_one (h : IsCircleCut φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index)
    (j : ι) :
    φ j 1 = Sum.elim (fun i => inl (φ₁ i 1)) (fun i => inr (φ₂ i 1)) (index j) ∧
      ∀ s, index j ≠ Sum.inl (left s) ∧ index j ≠ Sum.inr (right s) := by
  refine ⟨?_, fun s => ?_⟩
  · rw [(h.2.2.2.2.2.2.2.2 j).1]
    rcases index j with i | i <;> rfl
  · have hj : index j ∈ Set.range index := ⟨j, rfl⟩
    rw [h.2.2.2.2.2.2.2.1] at hj
    exact hj s

/-- Non-example: the copy of a circle of a cut in the first piece has the sign `+`, so there is
no cut along a circle when all the boundary circles of the first piece have the sign `-`. -/
theorem not_isCircleCut_of_sign_eq_neg_one [Nonempty S] :
    ¬ IsCircleCut φ₁ (fun _ => -1) φ₂ ε₂ φ ε inl inr left right index := by
  intro h
  obtain ⟨s⟩ := ‹Nonempty S›
  have h1 : (-1 : ℤˣ) = 1 := (h.2.2.2.2.2.1 s).1
  exact absurd h1 (by decide)

end Cut

/-! ### The signs of a parametrised boundary -/

section Signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}

/-- The signs follow the orientation: for the reversed orientation every sign is negated. -/
theorem IsParametrisedBoundary.neg {Y : Type u} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold J ∞ Y] {ι : Type w} {o : Manifold.Orientation J Y} {φ : ι → C(Circle, Y)}
    {ε : ι → ℤˣ} (h : IsParametrisedBoundary o φ ε) : IsParametrisedBoundary (-o) φ (-ε) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨h₁, h₂, h₃, h₄, fun i t c hc₀ hc₁ => ?_⟩
  have h' := h₅ i t c hc₀ hc₁
  rcases Module.Basis.orientation_eq_or_eq_neg
    (c.reindex (finCongr (Fact.out : finrank ℝ E = 2).symm))
    (o.toFun (φ i (Circle.exp t))) with ho | ho
  · have hε : ε i = 1 := h'.mp ho.symm
    refine iff_of_false (fun hb => Module.Ray.ne_neg_self _ (ho.trans hb)) ?_
    simp [hε]
  · have hb : (c.reindex (finCongr (Fact.out : finrank ℝ E = 2).symm)).orientation =
        -o.toFun (φ i (Circle.exp t)) := by rw [ho, _root_.Orientation.neg_neg_eq]
    have hε : ε i = -1 := (Int.units_eq_one_or (ε i)).resolve_left fun h1 =>
      Module.Ray.ne_neg_self _ ((h'.mpr h1).symm.trans hb)
    exact iff_of_true hb (by simp [hε])

attribute [local instance] fact_finrank_cylinder

/-- The boundary circles `z ↦ (0, z)` and `z ↦ (1, z)` of the cylinder `[0, 1] × S¹`, oriented
by the interval first and the counterclockwise circle second, have the signs `-` and `+`. -/
theorem isParametrisedBoundary_cylinderParam :
    IsParametrisedBoundary cylinderOrientation cylinderParam cylinderSigns :=
  ⟨contMDiff_cylinderParam, injective_mfderiv_cylinderParam, injective_cylinderParam,
    iUnion_range_cylinderParam, cylinder_sign_iff⟩

/-- They have no other signs: the sign `+` belongs to the circle `z ↦ (1, z)`, along which the
outward normal followed by the velocity is a positive basis, and to this circle only. -/
theorem isParametrisedBoundary_cylinderParam_iff (ε : Fin 2 → ℤˣ) :
    IsParametrisedBoundary cylinderOrientation cylinderParam ε ↔ ε = cylinderSigns := by
  refine ⟨fun h => funext fun i => ?_, by rintro rfl; exact isParametrisedBoundary_cylinderParam⟩
  obtain ⟨c, hc₀, hc₁⟩ := exists_cylinder_outward_frame i 0
  have h' := (h.2.2.2.2 i 0 c hc₀ hc₁).symm.trans (cylinder_sign_iff i 0 c hc₀ hc₁)
  rcases Int.units_eq_one_or (ε i) with h1 | h1 <;>
    rcases Int.units_eq_one_or (cylinderSigns i) with h2 | h2 <;>
    simp_all

/-- Non-example: the two circles `z ↦ (0, z)` and `z ↦ (1, z)` cannot both have the sign `+`,
although both are embedded boundary circles of the cylinder. -/
theorem not_isParametrisedBoundary_cylinderParam_one :
    ¬ IsParametrisedBoundary cylinderOrientation cylinderParam (fun _ => 1) := fun h =>
  absurd (congrFun ((isParametrisedBoundary_cylinderParam_iff _).mp h) 0) (by decide)

/-- The cylinder, with the halves `(t, z) ↦ (t / 2, z)` and `(t, z) ↦ ((1 + t) / 2, z)`, is an
oriented surface cut along its middle circle. -/
theorem isOrientedSurfaceCut_cylinder :
    IsOrientedSurfaceCut cylinderOrientation cylinderOrientation cylinderOrientation cylinderParam
      cylinderSigns cylinderParam cylinderSigns cylinderParam cylinderSigns (cylinderSmoothHalf 0)
      (cylinderSmoothHalf 1) (fun _ : Unit => (1 : Fin 2)) (fun _ : Unit => (0 : Fin 2))
      cylinderIndex :=
  ⟨isParametrisedBoundary_cylinderParam, isParametrisedBoundary_cylinderParam,
    isParametrisedBoundary_cylinderParam, preserves_cylinderHalf 0, preserves_cylinderHalf 1,
    isCircleCut_cylinder⟩

/-- Non-example: it is no cut when the first half carries the reversed orientation, whatever
signs its boundary circles get. -/
theorem not_isOrientedSurfaceCut_cylinder_neg (ε₁ : Fin 2 → ℤˣ) :
    ¬ IsOrientedSurfaceCut (-cylinderOrientation) cylinderOrientation cylinderOrientation
      cylinderParam ε₁ cylinderParam cylinderSigns cylinderParam cylinderSigns (cylinderSmoothHalf 0)
      (cylinderSmoothHalf 1) (fun _ : Unit => (1 : Fin 2)) (fun _ : Unit => (0 : Fin 2))
      cylinderIndex := fun h =>
  (preserves_cylinderHalf 0 (0, 1)).not_neg
    (Manifold.Orientation.preservesAt_neg_neg_iff.1 (by
      rw [show - -cylinderOrientation = cylinderOrientation from
        Manifold.Orientation.ext fun p => _root_.Orientation.neg_neg_eq _]
      exact h.2.2.2.1 (0, 1)))

end Signs

/-! ### Isomorphisms and restrictions to the circles -/

section General

variable {Γ : Type v} [Group Γ] {Y₁ Y₂ Y : Type u} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
  [TopologicalSpace Y] {ι₁ ι₂ ι S : Type w} {φ₁ : ι₁ → C(Circle, Y₁)} {ε₁ : ι₁ → ℤˣ}
  {φ₂ : ι₂ → C(Circle, Y₂)} {ε₂ : ι₂ → ℤˣ} {φ : ι → C(Circle, Y)} {ε : ι → ℤˣ}
  {left : S → ι₁} {right : S → ι₂} {index : ι → ι₁ ⊕ ι₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H Y₁] [IsManifold J ∞ Y₁] [CompactSpace Y₁] [T2Space Y₁]
  [ChartedSpace H Y₂] [IsManifold J ∞ Y₂] [CompactSpace Y₂] [T2Space Y₂]
  [ChartedSpace H Y] [IsManifold J ∞ Y] [CompactSpace Y] [T2Space Y]
  {o₁ : Manifold.Orientation J Y₁} {o₂ : Manifold.Orientation J Y₂}
  {o : Manifold.Orientation J Y} {inl : C^∞⟮J, Y₁; J, Y⟯} {inr : C^∞⟮J, Y₂; J, Y⟯}

/-- A composite is a composite along a cut. -/
theorem BasedBundle.IsComposite.isCircleCut {Q₁ : BasedBundle Γ fun i => φ₁ i 1}
    {Q₂ : BasedBundle Γ fun i => φ₂ i 1} {Q : BasedBundle Γ fun j => φ j 1}
    (h : BasedBundle.IsComposite o₁ o₂ o φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index Q₁ Q₂ Q) :
    IsCircleCut φ₁ ε₁ φ₂ ε₂ φ ε ⟨inl, inl.contMDiff.continuous⟩ ⟨inr, inr.contMDiff.continuous⟩
      left right index :=
  h.1.2.2.2.2.2

/-- In a composite the signs are those of the orientations of the three surfaces. -/
theorem BasedBundle.IsComposite.isParametrisedBoundary {Q₁ : BasedBundle Γ fun i => φ₁ i 1}
    {Q₂ : BasedBundle Γ fun i => φ₂ i 1} {Q : BasedBundle Γ fun j => φ j 1}
    (h : BasedBundle.IsComposite o₁ o₂ o φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index Q₁ Q₂ Q) :
    IsParametrisedBoundary o₁ φ₁ ε₁ ∧ IsParametrisedBoundary o₂ φ₂ ε₂ ∧
      IsParametrisedBoundary o φ ε :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩

/-- The composite is a notion of isomorphism classes: if `Q` is a composite of `Q₁` and `Q₂`,
then every based bundle isomorphic to `Q` is a composite of every two based bundles isomorphic
to `Q₁` and `Q₂`. -/
theorem BasedBundle.IsComposite.of_hom {Q₁ Q₁' : BasedBundle Γ fun i => φ₁ i 1}
    {Q₂ Q₂' : BasedBundle Γ fun i => φ₂ i 1} {Q Q' : BasedBundle Γ fun j => φ j 1}
    (h : BasedBundle.IsComposite o₁ o₂ o φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index Q₁ Q₂ Q)
    (f₁ : Q₁' ⟶ Q₁) (f₂ : Q₂' ⟶ Q₂) (f : Q ⟶ Q') :
    BasedBundle.IsComposite o₁ o₂ o φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index Q₁' Q₂' Q' := by
  obtain ⟨hcut, Φ₁, Φ₂, h₁, h₂, hS, hP⟩ := h
  refine ⟨hcut,
    (Hom.toContinuousBundleMap f₁.hom).comp (Φ₁.comp (Hom.toContinuousBundleMap f.hom)),
    (Hom.toContinuousBundleMap f₂.hom).comp (Φ₂.comp (Hom.toContinuousBundleMap f.hom)),
    fun e => ?_, fun e => ?_, fun s => ?_, fun j => ?_⟩
  · exact (f.hom.proj_toFun _).trans ((h₁ _).trans (congrArg inl (f₁.hom.proj_toFun e)))
  · exact (f.hom.proj_toFun _).trans ((h₂ _).trans (congrArg inr (f₂.hom.proj_toFun e)))
  · change f.hom.toFun (Φ₁.toFun (f₁.hom.toFun (Q₁'.point (left s)))) =
      f.hom.toFun (Φ₂.toFun (f₂.hom.toFun (Q₂'.point (right s))))
    rw [f₁.map_point, f₂.map_point, hS]
  · rw [← f.map_point j, hP j]
    rcases index j with i | i
    · exact congrArg (fun p => f.hom.toFun (Φ₁.toFun p)) (f₁.map_point i).symm
    · exact congrArg (fun p => f.hom.toFun (Φ₂.toFun p)) (f₂.map_point i).symm

end General

section Restriction

variable {Γ : Type v} [Group Γ] {X : Type} [TopologicalSpace X] {ι : Type w}

/-- The restriction of a based bundle to one of the parametrised circles: a based bundle over
the circle, with the chosen point over the base point of this circle. -/
def BasedBundle.restrictCircle {φ : ι → C(Circle, X)} (Q : BasedBundle Γ fun i => φ i 1)
    (i : ι) : BasedBundle Γ (fun _ : Unit => (1 : Circle)) where
  bundle := Q.bundle.pullback (φ i)
  point _ := ⟨(1, Q.point i), (Q.proj_point i).symm⟩
  proj_point _ := rfl

variable {Y₁ Y₂ Y : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Y]
  {ι₁ ι₂ S : Type w} {φ₁ : ι₁ → C(Circle, Y₁)} {ε₁ : ι₁ → ℤˣ} {φ₂ : ι₂ → C(Circle, Y₂)}
  {ε₂ : ι₂ → ℤˣ} {φ : ι → C(Circle, Y)} {ε : ι → ℤˣ}
  {left : S → ι₁} {right : S → ι₂} {index : ι → ι₁ ⊕ ι₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H Y₁] [IsManifold J ∞ Y₁] [CompactSpace Y₁] [T2Space Y₁]
  [ChartedSpace H Y₂] [IsManifold J ∞ Y₂] [CompactSpace Y₂] [T2Space Y₂]
  [ChartedSpace H Y] [IsManifold J ∞ Y] [CompactSpace Y] [T2Space Y]
  {o₁ : Manifold.Orientation J Y₁} {o₂ : Manifold.Orientation J Y₂}
  {o : Manifold.Orientation J Y} {inl : C^∞⟮J, Y₁; J, Y⟯} {inr : C^∞⟮J, Y₂; J, Y⟯}

/-- A composite exists only if the restrictions of the two based bundles to the two copies of
each circle of the cut are isomorphic as based bundles over the circle: the isomorphism takes
the chosen point to the chosen point. -/
theorem BasedBundle.IsComposite.nonempty_hom_restrictCircle
    {Q₁ : BasedBundle Γ fun i => φ₁ i 1} {Q₂ : BasedBundle Γ fun i => φ₂ i 1}
    {Q : BasedBundle Γ fun j => φ j 1}
    (h : BasedBundle.IsComposite o₁ o₂ o φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index Q₁ Q₂ Q) (s : S) :
    Nonempty (Q₁.restrictCircle (left s) ⟶ Q₂.restrictCircle (right s)) := by
  obtain ⟨⟨-, -, -, -, -, hcut⟩, Φ₁, Φ₂, h₁, h₂, hS, -⟩ := h
  let g₁ : Q₁.bundle.pullback (φ₁ (left s)) ⟶ Q.bundle.pullback ((⟨inl, inl.contMDiff.continuous⟩ : C(Y₁, Y)).comp (φ₁ (left s))) :=
    ((ContinuousBundleMap.ofPullback Q₁.bundle (φ₁ (left s))).comp Φ₁).toPullback _ fun q =>
      (h₁ _).trans (congrArg inl q.2.symm)
  let g₂ : Q₂.bundle.pullback (φ₂ (right s)) ⟶ Q.bundle.pullback ((⟨inl, inl.contMDiff.continuous⟩ : C(Y₁, Y)).comp (φ₁ (left s))) :=
    ((ContinuousBundleMap.ofPullback Q₂.bundle (φ₂ (right s))).comp Φ₂).toPullback _
      fun q => (h₂ _).trans ((congrArg inr q.2.symm).trans (hcut.inl_eq_inr s _).symm)
  have hg₂ : IsIso g₂ := PrincipalBundleB.isIso_hom g₂
  let k : Q₁.bundle.pullback (φ₁ (left s)) ⟶ Q₂.bundle.pullback (φ₂ (right s)) := g₁ ≫ inv g₂
  refine ⟨⟨k, fun _ => ?_⟩⟩
  have h3 : g₁.toFun ⟨(1, Q₁.point (left s)), (Q₁.proj_point _).symm⟩ =
      g₂.toFun ⟨(1, Q₂.point (right s)), (Q₂.proj_point _).symm⟩ :=
    Subtype.ext (Prod.ext rfl (hS s))
  exact (congrArg (inv g₂).toFun h3).trans
    (congrFun (congrArg PrincipalBundleB.Hom.toFun (IsIso.hom_inv_id g₂)) _)

/-- The composite is glued from the two bundles: the maps of bundles from `Q₁` and `Q₂` to a
composite `Q` are closed embeddings of the total spaces, and their images cover the total space
of `Q`. -/
theorem BasedBundle.IsComposite.exists_isClosedEmbedding {Q₁ : BasedBundle Γ fun i => φ₁ i 1}
    {Q₂ : BasedBundle Γ fun i => φ₂ i 1} {Q : BasedBundle Γ fun j => φ j 1}
    (h : BasedBundle.IsComposite o₁ o₂ o φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index Q₁ Q₂ Q) :
    ∃ (Φ₁ : ContinuousBundleMap Q₁.bundle Q.bundle)
      (Φ₂ : ContinuousBundleMap Q₂.bundle Q.bundle),
      Topology.IsClosedEmbedding Φ₁.toFun ∧ Topology.IsClosedEmbedding Φ₂.toFun ∧
        Set.range Φ₁.toFun ∪ Set.range Φ₂.toFun = Set.univ ∧
        (∀ s, Φ₁.toFun (Q₁.point (left s)) = Φ₂.toFun (Q₂.point (right s))) ∧
        ∀ e₁ e₂, Φ₁.toFun e₁ = Φ₂.toFun e₂ →
          ∃ s z, φ₁ (left s) z = Q₁.bundle.proj e₁ ∧ φ₂ (right s) z = Q₂.bundle.proj e₂ := by
  obtain ⟨⟨-, -, -, -, -, hcut⟩, Φ₁, Φ₂, h₁, h₂, hS, -⟩ := h
  refine ⟨Φ₁, Φ₂, Φ₁.isClosedEmbedding_of_isClosedEmbedding ⟨inl, inl.contMDiff.continuous⟩ h₁ hcut.1,
    Φ₂.isClosedEmbedding_of_isClosedEmbedding ⟨inr, inr.contMDiff.continuous⟩ h₂ hcut.2.1, ?_, hS, fun e₁ e₂ he => ?_⟩
  · refine Set.eq_univ_of_forall fun e => ?_
    rcases (Set.eq_univ_iff_forall.mp hcut.2.2.1) (Q.bundle.proj e) with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Or.inl (Φ₁.exists_apply_eq h₁ hx.symm)
    · exact Or.inr (Φ₂.exists_apply_eq h₂ hx.symm)
  · exact (hcut.2.2.2.1 _ _).mp ((h₁ e₁).symm.trans ((congrArg _ he).trans (h₂ e₂)))

/-- The composite is well defined up to isomorphism: two composites of the same based bundles
along a cut are isomorphic as based bundles.  The two bundles are glued along the circles of the
cut by the isomorphism of their restrictions which takes chosen point to chosen point, and there
is only one such isomorphism. -/
theorem BasedBundle.IsComposite.nonempty_hom {Q₁ : BasedBundle Γ fun i => φ₁ i 1}
    {Q₂ : BasedBundle Γ fun i => φ₂ i 1} {Q Q' : BasedBundle Γ fun j => φ j 1}
    (h : BasedBundle.IsComposite o₁ o₂ o φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index Q₁ Q₂ Q)
    (h' : BasedBundle.IsComposite o₁ o₂ o φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index Q₁ Q₂ Q') :
    Nonempty (Q ⟶ Q') := by
  obtain ⟨⟨-, -, -, -, -, hcut⟩, Φ₁, Φ₂, h₁, h₂, hS, hP⟩ := h
  obtain ⟨-, Φ₁', Φ₂', h₁', h₂', hS', hP'⟩ := h'
  obtain ⟨ψ, hψ₁, hψ₂⟩ := ContinuousBundleMap.exists_hom_of_cover
    ⟨inl, inl.contMDiff.continuous⟩ ⟨inr, inr.contMDiff.continuous⟩ hcut.1 hcut.2.1 hcut.2.2.1
    Φ₁ Φ₂ Φ₁' Φ₂' h₁ h₂ h₁' h₂' fun _ _ he =>
      BasedBundle.apply_eq_apply_of_isCircleCut hcut Φ₁ Φ₂ Φ₁' Φ₂' h₁ h₂ h₁' h₂' hS hS' he
  refine ⟨⟨ψ, fun j => ?_⟩⟩
  rw [hP j, hP' j]
  rcases index j with i | i
  · exact hψ₁ _
  · exact hψ₂ _

end Restriction

/-! ### The cylinder -/

section Cylinder

variable {Γ : Type v} [Group Γ]

attribute [local instance] fact_finrank_cylinder

/-- The cylinder is cut along its middle circle into its two halves, the maps
`(t, z) ↦ (t / 2, z)` and `(t, z) ↦ ((1 + t) / 2, z)`: the boundary circle `{1} × S¹` of the
first half, of sign `+`, is glued to the boundary circle `{0} × S¹` of the second half, of sign
`-`. -/
theorem isCircleCut_cylinderHalf (t : I) (z : Circle) :
    IsCircleCut cylinderParam cylinderSigns cylinderParam cylinderSigns cylinderParam
        cylinderSigns (cylinderHalf 0) (cylinderHalf 1) (fun _ : Unit => (1 : Fin 2))
        (fun _ : Unit => (0 : Fin 2)) cylinderIndex ∧
      cylinderSigns 1 = 1 ∧ cylinderSigns 0 = -1 ∧
      cylinderParam 1 z = (1, z) ∧ cylinderParam 0 z = (0, z) ∧
      ((cylinderHalf 0 (t, z)).1 : ℝ) = t / 2 ∧ ((cylinderHalf 1 (t, z)).1 : ℝ) = (1 + t) / 2 := by
  refine ⟨isCircleCut_cylinder, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> simp [cylinderHalf]

/-- The cylinder and its cut, spelled out: the boundary circles `z ↦ (0, z)`, of sign `-`, and
`z ↦ (1, z)`, of sign `+`, and the halves `(t, z) ↦ (t / 2, z)` and
`(t, z) ↦ ((1 + t) / 2, z)` are the data of the cut of the cylinder along its middle circle. -/
theorem eq_cylinder_of_apply {φ : Fin 2 → C(Circle, I × Circle)}
    (hφ : ∀ z, φ 0 z = (0, z) ∧ φ 1 z = (1, z)) {ε : Fin 2 → ℤˣ} (hε : ε 0 = -1 ∧ ε 1 = 1)
    {inl inr : C(I × Circle, I × Circle)}
    (hin : ∀ (t : I) (z : Circle), ((inl (t, z)).1 : ℝ) = t / 2 ∧ (inl (t, z)).2 = z ∧
      ((inr (t, z)).1 : ℝ) = (1 + t) / 2 ∧ (inr (t, z)).2 = z) :
    φ = cylinderParam ∧ ε = cylinderSigns ∧ inl = cylinderHalf 0 ∧ inr = cylinderHalf 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i
    · exact ContinuousMap.ext fun z => (hφ z).1
    · exact ContinuousMap.ext fun z => (hφ z).2
  · funext i
    fin_cases i
    · exact hε.1
    · exact hε.2
  · exact ContinuousMap.ext fun q =>
      Prod.ext (Subtype.ext (by rw [(hin q.1 q.2).1]; simp [cylinderHalf])) (hin q.1 q.2).2.1
  · exact ContinuousMap.ext fun q =>
      Prod.ext (Subtype.ext (by rw [(hin q.1 q.2).2.2.1]; simp [cylinderHalf]))
        (hin q.1 q.2).2.2.2

/-- The composite on the cylinder, cut along its middle circle, is the composition of the groupoid
of based bundles over the cylinder (`FiniteGauge.cylinderGroupoid`). -/
theorem isComposite_cylinder_iff (Q₁ Q₂ Q : BasedBundle Γ fun i => cylinderParam i 1) :
    BasedBundle.IsComposite cylinderOrientation cylinderOrientation cylinderOrientation
        cylinderParam cylinderSigns cylinderParam cylinderSigns cylinderParam cylinderSigns
        (cylinderSmoothHalf 0) (cylinderSmoothHalf 1) (fun _ : Unit => (1 : Fin 2))
        (fun _ : Unit => (0 : Fin 2)) cylinderIndex Q₁ Q₂ Q ↔
      IsCylinderGluing (Quotient.mk _ (Q₁.copy cylinderParam_one))
        (Quotient.mk _ (Q₂.copy cylinderParam_one)) (Quotient.mk _ (Q.copy cylinderParam_one)) := by
  constructor
  · rintro ⟨-, Φ₁, Φ₂, h₁, h₂, hS, hP⟩
    obtain ⟨p, hp, ha, hb⟩ := exists_mk_cylinderFirst_eq_of_bundleMap
      (Q₁ := Q₁.copy cylinderParam_one) (Q₂ := Q₂.copy cylinderParam_one)
      (Q := Q.copy cylinderParam_one) Φ₁ Φ₂ h₁ h₂ (hS ()) (hP 0) (hP 1)
    exact ⟨_, p, hp, ha, hb, rfl⟩
  · rintro ⟨Q', p, hp, ha, hb, hc⟩
    obtain ⟨f₁⟩ := BasedBundle.mk_eq_mk_iff_nonempty_hom.mp ha.symm
    obtain ⟨f₂⟩ := BasedBundle.mk_eq_mk_iff_nonempty_hom.mp hb.symm
    obtain ⟨f⟩ := BasedBundle.mk_eq_mk_iff_nonempty_hom.mp hc
    obtain ⟨Φ₁, Φ₂, h₁, h₂, hS, h0, h1⟩ := exists_bundleMap_of_hom_cylinderFirst p hp f₁ f₂
    have h : BasedBundle.IsComposite cylinderOrientation cylinderOrientation cylinderOrientation
        cylinderParam cylinderSigns cylinderParam cylinderSigns cylinderParam cylinderSigns
        (cylinderSmoothHalf 0) (cylinderSmoothHalf 1) (fun _ : Unit => (1 : Fin 2))
        (fun _ : Unit => (0 : Fin 2)) cylinderIndex Q₁ Q₂ (Q'.copy cylinderPoints_eq) :=
      ⟨isOrientedSurfaceCut_cylinder, Φ₁, Φ₂, h₁, h₂, fun _ => hS,
        Fin.forall_fin_two.2 ⟨h0, h1⟩⟩
    exact h.of_hom (𝟙 Q₁) (𝟙 Q₂) ⟨f.hom, f.map_point⟩

/-- The rule of composition: the models `[T]_{⟨x₁, g₁⟩}` and `[T]_{⟨x₂, g₂⟩}` over the two halves
of the cylinder have a composite exactly when `x₂ = g₁ x₁ g₁⁻¹`, and it is
`[T]_{⟨x₁, g₂ g₁⟩}`. -/
theorem isComposite_cylinderModel_iff (R₁ R₂ : PrincipalBundleB Γ Circle) (e₁ : R₁.TotalSpace)
    (he₁ : R₁.proj e₁ = 1) (e₂ : R₂.TotalSpace) (he₂ : R₂.proj e₂ = 1) (g₁ g₂ : Γ)
    (Q : BasedBundle Γ fun i => cylinderParam i 1) :
    BasedBundle.IsComposite cylinderOrientation cylinderOrientation cylinderOrientation
        cylinderParam cylinderSigns cylinderParam cylinderSigns cylinderParam cylinderSigns
        (cylinderSmoothHalf 0) (cylinderSmoothHalf 1) (fun _ : Unit => (1 : Fin 2))
        (fun _ : Unit => (0 : Fin 2)) cylinderIndex
        ((cylinderModel R₁ e₁ he₁ g₁).copy cylinderPoints_eq)
        ((cylinderModel R₂ e₂ he₂ g₂).copy cylinderPoints_eq) Q ↔
      circleLoopHolonomy R₂ e₂ he₂ = g₁ * circleLoopHolonomy R₁ e₁ he₁ * g₁⁻¹ ∧
        Quotient.mk _ (Q.copy cylinderParam_one) = cylinderClass R₁ e₁ he₁ (g₂ * g₁) :=
  (isComposite_cylinder_iff _ _ Q).trans
    (isCylinderComposite_cylinderClass_iff R₁ R₂ e₁ he₁ e₂ he₂ g₁ g₂ _)

/-- The cylinder with all the data written out: when the bundles have the labels `⟨x₁, g₁⟩` and
`⟨x₂, g₂⟩`, read from lifted paths, the composites are the bundles with the labels
`⟨x₁, g₂ g₁⟩`, and there are none unless `x₂ = g₁ x₁ g₁⁻¹`. -/
theorem isComposite_cylinder_iff_hasLabels {φ : Fin 2 → C(Circle, I × Circle)}
    (hφ : ∀ z, φ 0 z = (0, z) ∧ φ 1 z = (1, z)) {ε : Fin 2 → ℤˣ} (hε : ε 0 = -1 ∧ ε 1 = 1)
    {inl inr : C^∞⟮(𝓡∂ 1).prod (𝓡 1), I × Circle; (𝓡∂ 1).prod (𝓡 1), I × Circle⟯}
    (hin : ∀ (t : I) (z : Circle), ((inl (t, z)).1 : ℝ) = t / 2 ∧ (inl (t, z)).2 = z ∧
      ((inr (t, z)).1 : ℝ) = (1 + t) / 2 ∧ (inr (t, z)).2 = z)
    (hy : ∀ i, φ i 1 = cylinderPoints i) (Q₁ Q₂ Q : BasedBundle Γ fun i => φ i 1)
    {x₁ g₁ x₂ g₂ : Γ} (h₁ : (Q₁.copy hy).HasLabels x₁ g₁) (h₂ : (Q₂.copy hy).HasLabels x₂ g₂) :
    BasedBundle.IsComposite ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation)
        ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation)
        ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) φ ε φ ε φ ε inl inr
        (fun _ : Unit => (1 : Fin 2)) (fun _ : Unit => (0 : Fin 2)) ![Sum.inl 0, Sum.inr 1]
        Q₁ Q₂ Q ↔
      x₂ = g₁ * x₁ * g₁⁻¹ ∧ (Q.copy hy).HasLabels x₁ (g₂ * g₁) := by
  obtain ⟨rfl, rfl, hl, hr⟩ := eq_cylinder_of_apply hφ hε (inl := ⟨inl, inl.contMDiff.continuous⟩)
    (inr := ⟨inr, inr.contMDiff.continuous⟩) hin
  obtain rfl : inl = cylinderSmoothHalf 0 :=
    ContMDiffMap.ext fun x => DFunLike.congr_fun hl x
  obtain rfl : inr = cylinderSmoothHalf 1 :=
    ContMDiffMap.ext fun x => DFunLike.congr_fun hr x
  exact (isComposite_cylinder_iff Q₁ Q₂ Q).trans
    (exists_isCylinderComposite_iff_hasLabels _ _ _ h₁ h₂)

/-- Example: the product bundles with the chosen points `(0, 1, 1)` and `(1, 1, h)` compose by
the product of the `h`. -/
theorem isComposite_cylinder_trivial_iff (h₁ h₂ h : Γ) :
    BasedBundle.IsComposite cylinderOrientation cylinderOrientation cylinderOrientation
        cylinderParam cylinderSigns cylinderParam cylinderSigns cylinderParam cylinderSigns
        (cylinderSmoothHalf 0) (cylinderSmoothHalf 1) (fun _ : Unit => (1 : Fin 2))
        (fun _ : Unit => (0 : Fin 2)) cylinderIndex
        ((BasedBundle.trivial cylinderPoints ![1, h₁]).copy cylinderPoints_eq)
        ((BasedBundle.trivial cylinderPoints ![1, h₂]).copy cylinderPoints_eq)
        ((BasedBundle.trivial cylinderPoints ![1, h]).copy cylinderPoints_eq) ↔
      h = h₁ * h₂ :=
  (isComposite_cylinder_iff _ _ _).trans (isCylinderComposite_trivial_iff h₁ h₂ h)

/-- Non-example: a based bundle with non-trivial holonomy around the boundary circle has no
composite with a product bundle. -/
theorem not_isComposite_cylinder_trivial_of_holonomy_ne_one (R : PrincipalBundleB Γ Circle)
    (e : R.TotalSpace) (he : R.proj e = 1) (hx : circleLoopHolonomy R e he ≠ 1) (g h : Γ)
    (Q : BasedBundle Γ fun i => cylinderParam i 1) :
    ¬ BasedBundle.IsComposite cylinderOrientation cylinderOrientation cylinderOrientation
      cylinderParam cylinderSigns cylinderParam cylinderSigns cylinderParam cylinderSigns
      (cylinderSmoothHalf 0) (cylinderSmoothHalf 1) (fun _ : Unit => (1 : Fin 2))
      (fun _ : Unit => (0 : Fin 2)) cylinderIndex
      ((cylinderModel R e he g).copy cylinderPoints_eq)
      ((BasedBundle.trivial cylinderPoints ![1, h]).copy cylinderPoints_eq) Q := fun hQ =>
  not_isCylinderComposite_trivial_of_holonomy_ne_one R e he hx g h _
    ((isComposite_cylinder_iff _ _ _).mp hQ)

/-- Non-example: with the sign `+` on both boundary circles of every cylinder no based bundle is
a composite, because the signs follow the orientation. -/
theorem not_isComposite_cylinder_of_sign_one (Q₁ Q₂ Q : BasedBundle Γ fun i => cylinderParam i 1) :
    ¬ BasedBundle.IsComposite cylinderOrientation cylinderOrientation cylinderOrientation
      cylinderParam cylinderSigns cylinderParam cylinderSigns cylinderParam (fun _ => 1)
      (cylinderSmoothHalf 0) (cylinderSmoothHalf 1) (fun _ : Unit => (1 : Fin 2))
      (fun _ : Unit => (0 : Fin 2)) cylinderIndex Q₁ Q₂ Q :=
  fun h => not_isParametrisedBoundary_cylinderParam_one h.isParametrisedBoundary.2.2

/-- Non-example: with the sign `-` on both boundary circles of the first half of the cylinder,
no based bundle is a composite: the copy of the middle circle in the first piece must have the
sign `+`. -/
theorem not_isComposite_cylinder_of_sign (Q₁ Q₂ Q : BasedBundle Γ fun i => cylinderParam i 1) :
    ¬ BasedBundle.IsComposite cylinderOrientation cylinderOrientation cylinderOrientation
      cylinderParam (fun _ => -1) cylinderParam cylinderSigns cylinderParam cylinderSigns
      (cylinderSmoothHalf 0) (cylinderSmoothHalf 1) (fun _ : Unit => (1 : Fin 2))
      (fun _ : Unit => (0 : Fin 2)) cylinderIndex Q₁ Q₂ Q :=
  fun h => not_isCircleCut_of_sign_eq_neg_one h.isCircleCut

end Cylinder

end

end FiniteGauge
