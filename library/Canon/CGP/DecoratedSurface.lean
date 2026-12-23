/-
Decorated surfaces of Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Bordism.Extended
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Topology.SumComponent
import Canon.Manifold.Orientation.Euclidean
import Canon.QuantumGroup.UnrolledWeight

/-!
# Decorated surfaces

The topological quantum field theories of Blanchet, Costantino, Geer and Patureau-Mirand are
defined on surfaces with a decoration: base points, framed points coloured by weight modules of
the unrolled quantum group, a cohomology class with coefficients in `ℂ / 2ℤ` on the complement
of these points, and a Lagrangian subspace.

## Main definitions

* `CGP.MarkedPoint r S`: a framed signed point of the surface `S` with a homogeneous colour.
* `CGP.IsPositiveLoopAround S P x γ`: the loop `γ` is the boundary of a disc around the point
  `x` which contains no other point of `P`, run in the positive sense.
* `CGP.DecoratedSurface r`: decorated surfaces.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP

/-- A **homogeneous coloured oriented framed point** of the closed oriented surface `S`, at
level `r`: a point `pt` of `S` with a sign (`positive`), a non-zero tangent vector `vec` at the
point, and a colour, a weight module `colour` of the unrolled quantum group at level `r` which is
homogeneous of degree `degree`, a class of `ℂ / 2ℤ`.

See more: bcgp-non-semisimple-tqft p.10
Convention: the degree of the colour is a datum of the point, since the zero module is homogeneous of every degree. -/
structure MarkedPoint (r : ℕ) (S : ClosedOrientedManifold 2) where
  /-- The point of the surface. -/
  pt : S.carrier
  /-- The sign of the point: `true` for `+`, `false` for `-`. -/
  positive : Bool
  /-- The framing: a tangent vector at the point. -/
  vec : TangentSpace (𝓡 2) pt
  /-- The framing vector is not zero. -/
  vec_ne_zero : vec ≠ 0
  /-- The colour of the point. -/
  colour : WeightModuleB r
  /-- The degree of the colour, a class of `ℂ / 2ℤ`. -/
  degree : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)
  /-- The colour is homogeneous of this degree. -/
  hasDegree : WeightModuleB.hasDegree r degree colour

/-- The loop `γ` of the complement of the set `P` in the closed oriented surface `S` runs once,
in the positive sense, along the boundary of a disc around the point `x` that contains no other
point of `P`: there is an orientation-preserving smooth open embedding `e` of the plane into `S`
with `e 0 = x`, such that `x` is the only point of `P` in the image of the closed unit disc, and
`γ t = e (cos 2πt, sin 2πt)`.  The unit circle is run counterclockwise, which is its orientation
as the boundary of the unit disc. -/
def IsPositiveLoopAround (S : ClosedOrientedManifold 2) (P : Set S.carrier) (x : S.carrier)
    {y : ↥Pᶜ} (γ : Path y y) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin 2) → S.carrier,
    Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
    (Manifold.Orientation.euclidean 2).Preserves S.orientation e ∧ e 0 = x ∧
    e '' Metric.closedBall 0 1 ∩ P = {x} ∧
    ∀ t : unitInterval,
      (γ t : S.carrier) = e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

namespace MarkedPoint

variable {r : ℕ} {S S' : ClosedOrientedManifold 2}

/-- The marked point of the disjoint union `S ⊔ S'` given by a marked point of `S`, with the
same sign, tangent vector and colour. -/
def inl (p : MarkedPoint r S) : MarkedPoint r (S.sum S') where
  pt := Sum.inl p.pt
  positive := p.positive
  vec := p.vec
  vec_ne_zero := p.vec_ne_zero
  colour := p.colour
  degree := p.degree
  hasDegree := p.hasDegree

/-- The marked point of the disjoint union `S ⊔ S'` given by a marked point of `S'`, with the
same sign, tangent vector and colour. -/
def inr (p : MarkedPoint r S') : MarkedPoint r (S.sum S') where
  pt := Sum.inr p.pt
  positive := p.positive
  vec := p.vec
  vec_ne_zero := p.vec_ne_zero
  colour := p.colour
  degree := p.degree
  hasDegree := p.hasDegree

end MarkedPoint

/-- A positive loop around a point of a surface is a positive loop around it in a disjoint
union with a second surface. -/
theorem IsPositiveLoopAround.inl {S S' : ClosedOrientedManifold 2} {P : Set S.carrier}
    {Q : Set (S.sum S').carrier} (hQ : ∀ a : S.carrier, Sum.inl a ∈ Q ↔ a ∈ P) {x : S.carrier}
    {y : ↥Pᶜ} {γ : Path y y} (h : IsPositiveLoopAround S P x γ) (f : C(↥Pᶜ, ↥Qᶜ))
    (hf : ∀ z, (f z : (S.sum S').carrier) = Sum.inl (z : S.carrier)) :
    IsPositiveLoopAround (S.sum S') Q (Sum.inl x) (γ.map f.continuous) := by
  obtain ⟨e, he, hes, heo, he0, heP, heγ⟩ := h
  refine ⟨Sum.inl ∘ e, Topology.IsOpenEmbedding.inl.comp he, ContMDiff.inl.comp hes,
    (Manifold.Orientation.preserves_inl_comp_iff _ _ _ e).2 heo, congrArg Sum.inl he0, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      have h1 : e w ∈ e '' Metric.closedBall 0 1 ∩ P := ⟨⟨w, hw, rfl⟩, (hQ _).1 hz⟩
      rw [heP] at h1
      exact congrArg Sum.inl h1
    · rintro rfl
      have h1 : x ∈ e '' Metric.closedBall 0 1 ∩ P := by rw [heP]; rfl
      obtain ⟨⟨w, hw, hwx⟩, hxP⟩ := h1
      exact ⟨⟨w, hw, congrArg Sum.inl hwx⟩, (hQ _).2 hxP⟩
  · intro t
    change (f (γ t) : (S.sum S').carrier) = _
    rw [hf, heγ t]
    rfl

/-- A positive loop around a point of a surface is a positive loop around it in a disjoint
union with a first surface. -/
theorem IsPositiveLoopAround.inr {S S' : ClosedOrientedManifold 2} {P : Set S'.carrier}
    {Q : Set (S.sum S').carrier} (hQ : ∀ a : S'.carrier, Sum.inr a ∈ Q ↔ a ∈ P) {x : S'.carrier}
    {y : ↥Pᶜ} {γ : Path y y} (h : IsPositiveLoopAround S' P x γ) (f : C(↥Pᶜ, ↥Qᶜ))
    (hf : ∀ z, (f z : (S.sum S').carrier) = Sum.inr (z : S'.carrier)) :
    IsPositiveLoopAround (S.sum S') Q (Sum.inr x) (γ.map f.continuous) := by
  obtain ⟨e, he, hes, heo, he0, heP, heγ⟩ := h
  refine ⟨Sum.inr ∘ e, Topology.IsOpenEmbedding.inr.comp he, ContMDiff.inr.comp hes,
    (Manifold.Orientation.preserves_inr_comp_iff _ _ _ e).2 heo, congrArg Sum.inr he0, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      have h1 : e w ∈ e '' Metric.closedBall 0 1 ∩ P := ⟨⟨w, hw, rfl⟩, (hQ _).1 hz⟩
      rw [heP] at h1
      exact congrArg Sum.inr h1
    · rintro rfl
      have h1 : x ∈ e '' Metric.closedBall 0 1 ∩ P := by rw [heP]; rfl
      obtain ⟨⟨w, hw, hwx⟩, hxP⟩ := h1
      exact ⟨⟨w, hw, congrArg Sum.inr hwx⟩, (hQ _).2 hxP⟩
  · intro t
    change (f (γ t) : (S.sum S').carrier) = _
    rw [hf, heγ t]
    rfl

/-- A **decorated surface** at level `r`: a closed oriented surface with

* an order of its connected components and a base point on each of them: the points `base i`,
  for `i < numComponentsB`, one in every component;
* a finite set `marks` of framed signed points coloured by homogeneous weight modules of the
  unrolled quantum group at level `r`, at pairwise distinct positions other than the base points;
* a class `cohomologyClass` in the first cohomology, with coefficients in `ℂ / 2ℤ`, of the
  complement of the marked points relative to the base points, such that every marked point `p`
  has a meridian, the boundary of a disc around `p` run in the positive sense, on which the
  value of the class is the degree of the colour of `p` if `p` is negative and minus this degree
  if `p` is positive;
* a Lagrangian subspace of the first real cohomology of the surface, for the intersection form.

See more: bcgp-non-semisimple-tqft p.10
Convention: the class takes the value `-degree` on the positively oriented boundary of a disc around a positive point, `degree` at a negative point, and one disc is asked for; the Lagrangian subspace is given by its Poincaré dual in the first real cohomology, as in `BordismB.ExtendedSurface`. -/
structure DecoratedSurface (r : ℕ) extends ExtendedSurface where
  /-- The number of connected components. -/
  numComponentsB : ℕ
  /-- The base points, in the order of the components. -/
  base : Fin numComponentsB → surface.carrier
  /-- Every connected component contains exactly one base point. -/
  existsUnique_base : ∀ x : surface.carrier, ∃! i, base i ∈ connectedComponent x
  /-- The marked points. -/
  marks : Set (MarkedPoint r surface)
  /-- There are finitely many marked points. -/
  finite_marks : marks.Finite
  /-- Distinct marked points are at distinct positions. -/
  injOn_pt : Set.InjOn MarkedPoint.pt marks
  /-- No marked point is at a base point. -/
  base_notMem : ∀ i, base i ∉ MarkedPoint.pt '' marks
  /-- The cohomology class of the complement of the marked points relative to the base points. -/
  cohomologyClass : relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' Set.range base) 1
  /-- The value of the class on the meridian of a marked point is the degree of its colour. -/
  exists_loop : ∀ p ∈ marks, ∃ (y : ↥(MarkedPoint.pt '' marks)ᶜ) (γ : Path y y),
    IsPositiveLoopAround surface (MarkedPoint.pt '' marks) p.pt γ ∧
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ cohomologyClass =
        if p.positive then -p.degree else p.degree

namespace DecoratedSurface

variable {r : ℕ}

/-- The period homomorphism of the cohomology class of a decorated surface: the homomorphism
from the first integral singular homology of the complement of the marked points to `ℂ / 2ℤ`
given by the Kronecker pairing with the class, after forgetting the base points.  Its value on
the class of a closed curve is the value of the class on the curve. -/
def periodHom (S : DecoratedSurface r) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(MarkedPoint.pt '' S.marks)ᶜ) →ₗ[ℤ]
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  singularCohomologyB.kronecker ℤ _ _ 1
    (relativeCohomology.forget ℤ ↥(MarkedPoint.pt '' S.marks)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' Set.range S.base) 1
      S.cohomologyClass)

/-- The **empty decorated surface**: the empty surface, without components and marked points,
with the zero class and the zero Lagrangian subspace.  It is the unit for the disjoint union of
decorated surfaces.

See more: bcgp-non-semisimple-tqft p.14 -/
def empty (r : ℕ) : DecoratedSurface r where
  toExtendedSurface := ExtendedSurface.empty
  numComponentsB := 0
  base := Fin.elim0
  existsUnique_base x := (IsEmpty.false x).elim
  marks := ∅
  finite_marks := Set.finite_empty
  injOn_pt := Set.injOn_empty _
  base_notMem i := i.elim0
  cohomologyClass := 0
  exists_loop p hp := (Set.notMem_empty p hp).elim

/-- The surface of the empty decorated surface has no point. -/
@[instance]
theorem isEmpty_surface_empty (r : ℕ) : IsEmpty (empty r).surface.carrier :=
  inferInstanceAs (IsEmpty ExtendedSurface.empty.surface.carrier)

section Sum

variable (S S' : DecoratedSurface r)

/-- The marked points of the disjoint union of two decorated surfaces: those of the first and
those of the second. -/
def sumMarks : Set (MarkedPoint r (S.surface.sum S'.surface)) :=
  MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' S'.marks

/-- The base points of the disjoint union of two decorated surfaces: those of the first, then
those of the second. -/
def sumBase : Fin (S.numComponentsB + S'.numComponentsB) → (S.surface.sum S'.surface).carrier :=
  Fin.addCases (fun i => Sum.inl (S.base i)) (fun j => Sum.inr (S'.base j))

theorem inl_mem_pt_sumMarks (a : S.surface.carrier) :
    Sum.inl a ∈ MarkedPoint.pt '' S.sumMarks S' ↔ a ∈ MarkedPoint.pt '' S.marks := by
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, h⟩
    · exact ⟨p, hp, Sum.inl_injective h⟩
    · exact (Sum.inr_ne_inl h).elim
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.inl, Or.inl ⟨p, hp, rfl⟩, rfl⟩

theorem inr_mem_pt_sumMarks (a : S'.surface.carrier) :
    Sum.inr a ∈ MarkedPoint.pt '' S.sumMarks S' ↔ a ∈ MarkedPoint.pt '' S'.marks := by
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, h⟩
    · exact (Sum.inl_ne_inr h).elim
    · exact ⟨p, hp, Sum.inr_injective h⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.inr, Or.inr ⟨p, hp, rfl⟩, rfl⟩

theorem sumBase_castAdd (i : Fin S.numComponentsB) :
    S.sumBase S' (Fin.castAdd _ i) = Sum.inl (S.base i) :=
  Fin.addCases_left _

theorem sumBase_natAdd (j : Fin S'.numComponentsB) :
    S.sumBase S' (Fin.natAdd _ j) = Sum.inr (S'.base j) :=
  Fin.addCases_right _

theorem inl_mem_range_sumBase (a : S.surface.carrier) :
    Sum.inl a ∈ Set.range (S.sumBase S') ↔ a ∈ Set.range S.base := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact ⟨i, Sum.inl_injective ((S.sumBase_castAdd S' i).symm.trans hi)⟩
    | right j => exact (Sum.inr_ne_inl ((S.sumBase_natAdd S' j).symm.trans hi)).elim
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castAdd _ i, S.sumBase_castAdd S' i⟩

theorem inr_mem_range_sumBase (a : S'.surface.carrier) :
    Sum.inr a ∈ Set.range (S.sumBase S') ↔ a ∈ Set.range S'.base := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact (Sum.inl_ne_inr ((S.sumBase_castAdd S' i).symm.trans hi)).elim
    | right j => exact ⟨j, Sum.inr_injective ((S.sumBase_natAdd S' j).symm.trans hi)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.natAdd _ j, S.sumBase_natAdd S' j⟩

/-- The inclusion of the complement of the marked points of the first of two decorated surfaces
into the complement of the marked points of their disjoint union. -/
def sumInl : C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥(MarkedPoint.pt '' S.sumMarks S')ᶜ) where
  toFun z := ⟨Sum.inl z.1, fun h => z.2 ((S.inl_mem_pt_sumMarks S' _).1 h)⟩
  continuous_toFun := (continuous_inl.comp continuous_subtype_val).subtype_mk _

/-- The inclusion of the complement of the marked points of the second of two decorated
surfaces into the complement of the marked points of their disjoint union. -/
def sumInr : C(↥(MarkedPoint.pt '' S'.marks)ᶜ, ↥(MarkedPoint.pt '' S.sumMarks S')ᶜ) where
  toFun z := ⟨Sum.inr z.1, fun h => z.2 ((S.inr_mem_pt_sumMarks S' _).1 h)⟩
  continuous_toFun := (continuous_inr.comp continuous_subtype_val).subtype_mk _

theorem isEmbedding_sumInl : Topology.IsEmbedding (S.sumInl S') :=
  Topology.IsEmbedding.of_comp (S.sumInl S').continuous continuous_subtype_val
    (Topology.IsEmbedding.inl.comp Topology.IsEmbedding.subtypeVal)

theorem isEmbedding_sumInr : Topology.IsEmbedding (S.sumInr S') :=
  Topology.IsEmbedding.of_comp (S.sumInr S').continuous continuous_subtype_val
    (Topology.IsEmbedding.inr.comp Topology.IsEmbedding.subtypeVal)

theorem range_sumInl : Set.range (S.sumInl S') = Subtype.val ⁻¹'
    Set.range (Sum.inl : S.surface.carrier → (S.surface.sum S'.surface).carrier) := by
  ext ⟨z, hz⟩
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.1, congrArg Subtype.val hw⟩
  · rintro ⟨a, ha⟩
    have ha' : (Sum.inl a : (S.surface.sum S'.surface).carrier) = z := ha
    subst ha'
    exact ⟨⟨a, fun h => hz ((S.inl_mem_pt_sumMarks S' _).2 h)⟩, rfl⟩

theorem range_sumInr : Set.range (S.sumInr S') = Subtype.val ⁻¹'
    Set.range (Sum.inr : S'.surface.carrier → (S.surface.sum S'.surface).carrier) := by
  ext ⟨z, hz⟩
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.1, congrArg Subtype.val hw⟩
  · rintro ⟨a, ha⟩
    have ha' : (Sum.inr a : (S.surface.sum S'.surface).carrier) = z := ha
    subst ha'
    exact ⟨⟨a, fun h => hz ((S.inr_mem_pt_sumMarks S' _).2 h)⟩, rfl⟩

theorem isClopen_range_sumInl : IsClopen (Set.range (S.sumInl S')) := by
  rw [range_sumInl]
  have h1 : IsClosed (Set.range
      (Sum.inl : S.surface.carrier → (S.surface.sum S'.surface).carrier)) := isClosed_range_inl
  have h2 : IsOpen (Set.range
      (Sum.inl : S.surface.carrier → (S.surface.sum S'.surface).carrier)) := isOpen_range_inl
  exact ⟨h1.preimage continuous_subtype_val, h2.preimage continuous_subtype_val⟩

theorem isClopen_range_sumInr : IsClopen (Set.range (S.sumInr S')) := by
  rw [range_sumInr]
  have h1 : IsClosed (Set.range
      (Sum.inr : S'.surface.carrier → (S.surface.sum S'.surface).carrier)) := isClosed_range_inr
  have h2 : IsOpen (Set.range
      (Sum.inr : S'.surface.carrier → (S.surface.sum S'.surface).carrier)) := isOpen_range_inr
  exact ⟨h1.preimage continuous_subtype_val, h2.preimage continuous_subtype_val⟩

theorem connectedComponent_inl (a : S.surface.carrier) :
    connectedComponent (Sum.inl a : (S.surface.sum S'.surface).carrier) =
      Sum.inl '' connectedComponent a :=
  connectedComponent_sumInl a

theorem connectedComponent_inr (b : S'.surface.carrier) :
    connectedComponent (Sum.inr b : (S.surface.sum S'.surface).carrier) =
      Sum.inr '' connectedComponent b :=
  connectedComponent_sumInr b

theorem existsUnique_sumBase (x : (S.surface.sum S'.surface).carrier) :
    ∃! i, S.sumBase S' i ∈ connectedComponent x := by
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ : (∃ a : S.surface.carrier, x = Sum.inl a) ∨
      ∃ b : S'.surface.carrier, x = Sum.inr b := by
    rcases x with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  · obtain ⟨i, hi, huniq⟩ := S.existsUnique_base a
    have key := fun z => Set.ext_iff.1 (S.connectedComponent_inl S' a) z
    refine ⟨Fin.castAdd _ i, (key _).2 ⟨_, hi, S.sumBase_castAdd S' i |>.symm⟩, ?_⟩
    intro j hj
    obtain ⟨c, hc, hcj⟩ := (key _).1 hj
    induction j using Fin.addCases with
    | left j =>
      rw [sumBase_castAdd] at hcj
      rw [huniq j (show S.base j ∈ connectedComponent a from Sum.inl_injective hcj ▸ hc)]
    | right j =>
      rw [sumBase_natAdd] at hcj
      exact (Sum.inl_ne_inr hcj).elim
  · obtain ⟨i, hi, huniq⟩ := S'.existsUnique_base b
    have key := fun z => Set.ext_iff.1 (S.connectedComponent_inr S' b) z
    refine ⟨Fin.natAdd _ i, (key _).2 ⟨_, hi, S.sumBase_natAdd S' i |>.symm⟩, ?_⟩
    intro j hj
    obtain ⟨c, hc, hcj⟩ := (key _).1 hj
    induction j using Fin.addCases with
    | left j =>
      rw [sumBase_castAdd] at hcj
      exact (Sum.inr_ne_inl hcj).elim
    | right j =>
      rw [sumBase_natAdd] at hcj
      rw [huniq j (show S'.base j ∈ connectedComponent b from Sum.inr_injective hcj ▸ hc)]

theorem injOn_pt_sumMarks : Set.InjOn MarkedPoint.pt (S.sumMarks S') := by
  rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) h
  · rw [S.injOn_pt hp hq (Sum.inl_injective h)]
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · rw [S'.injOn_pt hp hq (Sum.inr_injective h)]

theorem sumBase_notMem (i : Fin (S.numComponentsB + S'.numComponentsB)) :
    S.sumBase S' i ∉ MarkedPoint.pt '' S.sumMarks S' := by
  induction i using Fin.addCases with
  | left i =>
    intro h
    rw [sumBase_castAdd] at h
    exact S.base_notMem i ((S.inl_mem_pt_sumMarks S' _).1 h)
  | right j =>
    intro h
    rw [sumBase_natAdd] at h
    exact S'.base_notMem j ((S.inr_mem_pt_sumMarks S' _).1 h)

theorem sumInl_preimage_subset :
    S.sumInl S' ⁻¹' (Subtype.val ⁻¹' Set.range (S.sumBase S')) ⊆
      Subtype.val ⁻¹' Set.range S.base :=
  fun z hz => (S.inl_mem_range_sumBase S' z.1).1 hz

theorem sumInr_preimage_subset :
    S.sumInr S' ⁻¹' (Subtype.val ⁻¹' Set.range (S.sumBase S')) ⊆
      Subtype.val ⁻¹' Set.range S'.base :=
  fun z hz => (S.inr_mem_range_sumBase S' z.1).1 hz

/-- The class of the disjoint union of two decorated surfaces: the class, relative to the base
points, of the cocycle which is a cocycle of the class of the first surface on the singular
simplices of the first surface and a cocycle of the class of the second surface on those of the
second. -/
def sumClass : relativeCohomology ℤ ↥(MarkedPoint.pt '' S.sumMarks S')ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' Set.range (S.sumBase S')) 1 :=
  relativeCohomology.extend ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.sumInl S')
      (S.isEmbedding_sumInl S') (S.isClopen_range_sumInl S')
      (S.sumInl_preimage_subset S') S.cohomologyClass +
    relativeCohomology.extend ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.sumInr S')
      (S.isEmbedding_sumInr S') (S.isClopen_range_sumInr S')
      (S.sumInr_preimage_subset S') S'.cohomologyClass

theorem exists_loop_sumClass (p : MarkedPoint r (S.surface.sum S'.surface))
    (hp : p ∈ S.sumMarks S') :
    ∃ (y : ↥(MarkedPoint.pt '' S.sumMarks S')ᶜ) (γ : Path y y),
      IsPositiveLoopAround (S.surface.sum S'.surface) (MarkedPoint.pt '' S.sumMarks S') p.pt γ ∧
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ (S.sumClass S') =
          if p.positive then -p.degree else p.degree := by
  obtain ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ := hp
  · obtain ⟨y, γ, hγ, hval⟩ := S.exists_loop p hp
    refine ⟨S.sumInl S' y, γ.map (S.sumInl S').continuous,
      hγ.inl (S.inl_mem_pt_sumMarks S') (S.sumInl S') (fun _ => rfl), ?_⟩
    rw [sumClass, map_add, relativeCohomology.evalLoop_extend,
      relativeCohomology.evalLoop_extend_of_notMem, add_zero]
    · exact hval
    · rintro ⟨w, hw⟩
      exact Sum.inr_ne_inl (congrArg Subtype.val hw)
  · obtain ⟨y, γ, hγ, hval⟩ := S'.exists_loop p hp
    refine ⟨S.sumInr S' y, γ.map (S.sumInr S').continuous,
      hγ.inr (S.inr_mem_pt_sumMarks S') (S.sumInr S') (fun _ => rfl), ?_⟩
    rw [sumClass, map_add, relativeCohomology.evalLoop_extend_of_notMem,
      relativeCohomology.evalLoop_extend, zero_add]
    · exact hval
    · rintro ⟨w, hw⟩
      exact Sum.inl_ne_inr (congrArg Subtype.val hw)

/-- The **disjoint union** of two decorated surfaces: the disjoint union of the two surfaces,
whose components are those of the first surface followed by those of the second, with the base
points and the marked points of both, the class which restricts to the two given classes, and
the direct sum of the two Lagrangian subspaces.  The order matters: `S ⊔ S'` and `S' ⊔ S` are
different decorated surfaces.

See more: bcgp-non-semisimple-tqft p.13 -/
def sum : DecoratedSurface r where
  toExtendedSurface := S.toExtendedSurface.sum S'.toExtendedSurface
  numComponentsB := S.numComponentsB + S'.numComponentsB
  base := S.sumBase S'
  existsUnique_base := S.existsUnique_sumBase S'
  marks := S.sumMarks S'
  finite_marks := (S.finite_marks.image _).union (S'.finite_marks.image _)
  injOn_pt := S.injOn_pt_sumMarks S'
  base_notMem := S.sumBase_notMem S'
  cohomologyClass := S.sumClass S'
  exists_loop := S.exists_loop_sumClass S'

instance [IsEmpty S.surface.carrier] [IsEmpty S'.surface.carrier] :
    IsEmpty (S.sum S').surface.carrier :=
  inferInstanceAs (IsEmpty (S.toExtendedSurface.sum S'.toExtendedSurface).surface.carrier)

end Sum

end DecoratedSurface

end CGP
