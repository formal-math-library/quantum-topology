/-
Tests for decorated surfaces.
-/
import Canon.CGP.DecoratedSurface
import Canon.DGGPR.DecoratedSurface
import Canon.Lemmas.AlgebraicTopology.RelativePath
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.CGP.MeridianValue
import Canon.Lemmas.CGP.SphereLoop
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.QuantumGroup.UnrolledWeight.Sanity

namespace CGP

namespace DecoratedSurface

namespace Sanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2

section Sphere

variable (r : ℕ)

/-- The decorated sphere with the zero class: the sphere `S²` with the zero Lagrangian subspace,
the base point `b`, a finite set `P` of marked points at distinct positions other than `b`, all
of degree zero, and the zero cohomology class. -/
noncomputable def zeroSphere (b : (ClosedOrientedManifold.sphere 2).carrier)
    (P : Set (MarkedPoint r (ClosedOrientedManifold.sphere 2)))
    (hP : P.Finite) (hinj : Set.InjOn MarkedPoint.pt P) (hb : b ∉ MarkedPoint.pt '' P)
    (hdeg : ∀ p ∈ P, p.degree = 0) : DecoratedSurface r where
  toExtendedSurface := extendedSphere
  numComponentsB := 1
  base := fun _ => b
  existsUnique_base := fun x =>
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ x]; trivial,
      fun j _ => Subsingleton.elim _ _⟩
  marks := P
  finite_marks := hP
  injOn_pt := hinj
  base_notMem := fun _ => hb
  cohomologyClass := 0
  exists_loop := fun p hp => by
    obtain ⟨y, γ, hγ⟩ := exists_isPositiveLoopAround (ClosedOrientedManifold.sphere 2)
      (hP.image MarkedPoint.pt) (Set.mem_image_of_mem _ hp)
    refine ⟨y, γ, hγ, ?_⟩
    rw [map_zero, hdeg p hp]
    simp

/-- **The sphere without marked points** `S²_∅` of the source, with its base point at the
bottom, the zero class and the zero Lagrangian subspace, is a decorated surface. -/
noncomputable def sphereEmpty : DecoratedSurface r :=
  zeroSphere r bottomPole ∅ Set.finite_empty (Set.injOn_empty _) (by simp)
    (fun p hp => absurd hp (by simp))

variable {r}

/-- The two marked points of the polar sphere: a positive point at `(-1, 0, 0)` and a negative
point at `(1, 0, 0)`, both coloured by `V` and framed by the vector `(0, 1, 0)` of space. -/
noncomputable def polarMarks (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) : Set (MarkedPoint r (ClosedOrientedManifold.sphere 2)) :=
  {sphereMark r leftPole leftPole_one true V d hV,
    sphereMark r rightPole rightPole_one false V d hV}

theorem rightPole_mem_polarMarks (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) : rightPole ∈ MarkedPoint.pt '' polarMarks V d hV :=
  ⟨_, Or.inr rfl, rfl⟩

theorem leftPole_mem_polarMarks (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) : leftPole ∈ MarkedPoint.pt '' polarMarks V d hV :=
  ⟨_, Or.inl rfl, rfl⟩

/-- **The sphere `S²_U` of the source for the sequence `U = ((V, +), (V, -))`**, where `V` is
homogeneous of degree `d`: a positive point at `(-1, 0, 0)` and a negative point at `(1, 0, 0)`,
both coloured by `V`, the base point at the bottom, the zero Lagrangian subspace, and the class
that takes the value `d` on the loops winding once counterclockwise in longitude.  The class is
not zero when `d` is not. -/
noncomputable def polarSphere (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) : DecoratedSurface r where
  toExtendedSurface := extendedSphere
  numComponentsB := 1
  base := fun _ => bottomPole
  existsUnique_base := fun x =>
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ x]; trivial,
      fun j _ => Subsingleton.elim _ _⟩
  marks := polarMarks V d hV
  finite_marks := (Set.finite_singleton _).insert _
  injOn_pt := by
    rintro x (rfl | rfl) y (rfl | rfl) h
    · rfl
    · exact absurd h.symm rightPole_ne_leftPole
    · exact absurd h rightPole_ne_leftPole
    · rfl
  base_notMem := by
    rintro - ⟨x, (rfl | rfl), h⟩
    · exact bottomPole_ne_leftPole h.symm
    · exact bottomPole_ne_rightPole h.symm
  cohomologyClass := polarClass _ (rightPole_mem_polarMarks V d hV)
    (leftPole_mem_polarMarks V d hV) _ (subsingleton_preimage_range_const bottomPole) d
  exists_loop := by
    rintro p (rfl | rfl)
    · exact exists_loop_polarClass_left _ _ _ _ d (((Set.finite_singleton _).insert _).image _)
    · exact exists_loop_polarClass_right _ _ _ _ d (((Set.finite_singleton _).insert _).image _)

/-- **The sphere with two points coloured by the typical module `V_α`**, of degree the class of
`α + r - 1`: for `α = 0` it is the sphere `Ŝ_0` of the source. -/
noncomputable def typicalSphere (r : ℕ) (α : ℂ) : DecoratedSurface r :=
  polarSphere (typicalModule r α) ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hasDegree_highestWeightRep _ le_rfl)

end Sphere

section Values

variable (r : ℕ)

/-- The empty decorated surface has no point, no component and no marked point. -/
theorem empty_numComponents :
    IsEmpty (DecoratedSurface.empty r).surface.carrier ∧
      (DecoratedSurface.empty r).numComponentsB = 0 ∧ (DecoratedSurface.empty r).marks = ∅ :=
  ⟨inferInstanceAs (IsEmpty ExtendedSurface.empty.surface.carrier), rfl, rfl⟩

/-- **The surface of the empty decorated surface has no point.** -/
theorem isEmpty_carrier_empty : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
  inferInstance

/-- The data of the empty decorated surface are forced: a decorated surface without points has
no base point and no marked point. -/
theorem numComponents_eq_zero_of_isEmpty (S : DecoratedSurface r) [IsEmpty S.surface.carrier] :
    S.numComponentsB = 0 ∧ S.marks = ∅ := by
  refine ⟨?_, Set.eq_empty_iff_forall_notMem.2 fun p _ => isEmptyElim p.pt⟩
  by_contra h
  exact isEmptyElim (S.base ⟨0, Nat.pos_of_ne_zero h⟩)

/-- The base points of a decorated surface are points of it: a decorated surface with a base
point, such as the spheres, is not the empty decorated surface. -/
theorem ne_empty_of_numComponents_ne_zero (S : DecoratedSurface r) (h : S.numComponentsB ≠ 0) :
    S ≠ DecoratedSurface.empty r := by
  rintro rfl
  exact h (numComponents_eq_zero_of_isEmpty r _).1

/-- **The sphere without marked points is not the empty decorated surface**: it has a point. -/
theorem sphereEmpty_ne_empty :
    sphereEmpty r ≠ DecoratedSurface.empty r ∧ Nonempty (sphereEmpty r).surface.carrier :=
  ⟨ne_empty_of_numComponents_ne_zero r _ one_ne_zero, ⟨bottomPole⟩⟩

/-- The sphere without marked points is a sphere with one base point and no marked point. -/
theorem sphereEmpty_marks :
    (sphereEmpty r).surface = ClosedOrientedManifold.sphere 2 ∧ (sphereEmpty r).numComponentsB = 1 ∧
      (sphereEmpty r).marks = ∅ :=
  ⟨rfl, rfl, rfl⟩

variable {r}

/-- The polar sphere is a sphere with one base point and two marked points, at the two poles;
exactly one of them is positive, the one at `(-1, 0, 0)`. -/
theorem polarSphere_marks (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) :
    (polarSphere V d hV).surface = ClosedOrientedManifold.sphere 2 ∧
      (polarSphere V d hV).numComponentsB = 1 ∧
      MarkedPoint.pt '' (polarSphere V d hV).marks = {leftPole, rightPole} ∧
      (∀ p ∈ (polarSphere V d hV).marks, p.positive = true ↔ p.pt = leftPole) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact Set.image_pair _ _ _
  · rintro p (rfl | rfl)
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by simp [sphereMark]), fun h => absurd h rightPole_ne_leftPole⟩

/-- **The class of the polar sphere on the positive loops around its positive point**: on every
loop that runs once, in the positive sense, along the boundary of a disc around the positive
point `(-1, 0, 0)` which does not contain the other marked point, the class takes the value
`-d`, minus the degree of the colour. -/
theorem evalLoop_polarSphere_left (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) {y : ↥(MarkedPoint.pt '' (polarSphere V d hV).marks)ᶜ}
    {γ : Path y y} (h : IsPositiveLoopAround (polarSphere V d hV).surface
      (MarkedPoint.pt '' (polarSphere V d hV).marks) leftPole γ) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
      (polarSphere V d hV).cohomologyClass = -d :=
  IsPositiveLoopAround.evalLoop_polarClass_left _ _ _
    (subsingleton_preimage_range_const bottomPole) d h

/-- **The class of the polar sphere on the positive loops around its negative point**: on every
loop that runs once, in the positive sense, along the boundary of a disc around the negative
point `(1, 0, 0)` which does not contain the other marked point, the class takes the value `d`,
the degree of the colour. -/
theorem evalLoop_polarSphere_right (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) {y : ↥(MarkedPoint.pt '' (polarSphere V d hV).marks)ᶜ}
    {γ : Path y y} (h : IsPositiveLoopAround (polarSphere V d hV).surface
      (MarkedPoint.pt '' (polarSphere V d hV).marks) rightPole γ) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
      (polarSphere V d hV).cohomologyClass = d :=
  IsPositiveLoopAround.evalLoop_polarClass_right _ _ _
    (subsingleton_preimage_range_const bottomPole) d h

/-- The class of the polar sphere is not zero when the degree of the colour is not. -/
theorem cohomologyClass_polarSphere_ne_zero (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) (hd : d ≠ 0) :
    (polarSphere V d hV).cohomologyClass ≠ 0 := by
  intro h0
  obtain ⟨y, γ, hγ⟩ := exists_isPositiveLoopAround (polarSphere V d hV).surface
    (P := MarkedPoint.pt '' (polarSphere V d hV).marks)
    ((polarSphere V d hV).finite_marks.image _) (rightPole_mem_polarMarks V d hV)
  have h := evalLoop_polarSphere_right V d hV hγ
  rw [h0, map_zero] at h
  exact hd h.symm

/-- **At level `2` the class of the sphere `Ŝ_0` is not zero**: the module `V_0` has degree the
class of `1`. -/
theorem cohomologyClass_typicalSphere_two_ne_zero :
    (typicalSphere 2 0).cohomologyClass ≠ 0 := by
  apply cohomologyClass_polarSphere_ne_zero
  rw [Ne, QuotientAddGroup.eq_zero_iff]
  rintro ⟨m, hm⟩
  have h2 : (m : ℂ) * 2 = 1 := by
    simp only [zsmul_eq_mul] at hm
    rw [hm]
    norm_num
  have h3 : ((m * 2 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; exact h2
  have h4 : m * 2 = 1 := Int.cast_injective h3
  omega

end Values

section Properties

variable {r : ℕ} (S : DecoratedSurface r)

/-- The base points of a decorated surface are distinct. -/
theorem base_injective : Function.Injective S.base := by
  intro i j h
  obtain ⟨k, -, hk⟩ := S.existsUnique_base (S.base i)
  rw [hk i mem_connectedComponent, hk j (h ▸ mem_connectedComponent)]

/-- **The number of base points is the number of connected components**: sending a base point to
its component is a bijection. -/
theorem card_connectedComponents :
    Nat.card (ConnectedComponents S.surface.carrier) = S.numComponentsB := by
  have hbij : Function.Bijective
      (fun i : Fin S.numComponentsB => (S.base i : ConnectedComponents S.surface.carrier)) := by
    constructor
    · intro i j h
      have hi : S.base i ∈ connectedComponent (S.base j) := ConnectedComponents.coe_eq_coe'.1 h
      obtain ⟨k, -, hk⟩ := S.existsUnique_base (S.base j)
      rw [hk i hi, hk j mem_connectedComponent]
    · intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi, -⟩ := S.existsUnique_base x
      exact ⟨i, ConnectedComponents.coe_eq_coe'.2 hi⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

/-- A connected decorated surface has exactly one base point. -/
theorem numComponents_eq_one_of_connectedSpace [ConnectedSpace S.surface.carrier] :
    S.numComponentsB = 1 := by
  rw [← card_connectedComponents, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, inferInstance⟩

/-- The positions of the marked points are as many as the marked points. -/
theorem ncard_image_pt : (MarkedPoint.pt '' S.marks).ncard = S.marks.ncard :=
  S.injOn_pt.ncard_image

/-- **The base points lie in the complement of the marked points**: the points of this
complement which are base points are as many as the connected components, so the class of a
decorated surface is a class relative to one point in each component. -/
theorem card_basePoints :
    Nat.card ↥(Subtype.val ⁻¹' Set.range S.base : Set ↥(MarkedPoint.pt '' S.marks)ᶜ) =
      S.numComponentsB := by
  have hbij : Function.Bijective (fun i : Fin S.numComponentsB =>
      (⟨⟨S.base i, S.base_notMem i⟩, ⟨i, rfl⟩⟩ :
        ↥(Subtype.val ⁻¹' Set.range S.base : Set ↥(MarkedPoint.pt '' S.marks)ᶜ))) := by
    constructor
    · intro i j h
      exact base_injective S (congrArg (fun z => (z.1.1 : S.surface.carrier)) h)
    · rintro ⟨⟨z, hz⟩, ⟨i, hi⟩⟩
      exact ⟨i, Subtype.ext (Subtype.ext hi)⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

/-- In a disjoint union the components of the first surface come first: the numbers of
components add, the first base points are those of the first surface and the last ones those of
the second. -/
theorem sum_base (S' : DecoratedSurface r) :
    (S.sum S').numComponentsB = S.numComponentsB + S'.numComponentsB ∧
      (∀ i, (S.sum S').base (Fin.castAdd _ i) = Sum.inl (S.base i)) ∧
      ∀ j, (S.sum S').base (Fin.natAdd _ j) = Sum.inr (S'.base j) :=
  ⟨rfl, S.sumBase_castAdd S', S.sumBase_natAdd S'⟩

/-- The marked points of a disjoint union are those of the two surfaces, at the same positions
in the two summands. -/
theorem image_pt_sum_marks (S' : DecoratedSurface r) :
    MarkedPoint.pt '' (S.sum S').marks =
      (Sum.inl '' (MarkedPoint.pt '' S.marks) ∪ Sum.inr '' (MarkedPoint.pt '' S'.marks) :
        Set (S.surface.sum S'.surface).carrier) := by
  ext z
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ : (∃ a : S.surface.carrier, z = Sum.inl a) ∨
      ∃ b : S'.surface.carrier, z = Sum.inr b := by
    rcases z with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  · refine (S.inl_mem_pt_sumMarks S' a).trans ?_
    constructor
    · exact fun h => Or.inl ⟨a, h, rfl⟩
    · rintro (⟨c, hc, h⟩ | ⟨c, -, h⟩)
      · exact Sum.inl_injective h ▸ hc
      · exact (Sum.inr_ne_inl h).elim
  · refine (S.inr_mem_pt_sumMarks S' b).trans ?_
    constructor
    · exact fun h => Or.inr ⟨b, h, rfl⟩
    · rintro (⟨c, -, h⟩ | ⟨c, hc, h⟩)
      · exact (Sum.inl_ne_inr h).elim
      · exact Sum.inr_injective h ▸ hc

/-- **The class of a disjoint union restricts to the classes of the two surfaces**: on every
closed curve of the first surface outside its marked points, the class of the disjoint union
takes the value of the class of the first surface; likewise for the second surface. -/
theorem evalLoop_sum (S' : DecoratedSurface r) :
    (∀ (y : ↥(MarkedPoint.pt '' S.marks)ᶜ) (γ : Path y y),
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            (γ.map (S.sumInl S').continuous) (S.sum S').cohomologyClass =
          relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
            S.cohomologyClass) ∧
      ∀ (y : ↥(MarkedPoint.pt '' S'.marks)ᶜ) (γ : Path y y),
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            (γ.map (S.sumInr S').continuous) (S.sum S').cohomologyClass =
          relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
            S'.cohomologyClass := by
  refine ⟨fun y γ => ?_, fun y γ => ?_⟩
  · change relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
      (γ.map (S.sumInl S').continuous) (S.sumClass S') = _
    rw [sumClass, map_add, relativeCohomology.evalLoop_extend,
      relativeCohomology.evalLoop_extend_of_notMem, add_zero]
    rintro ⟨w, hw⟩
    exact Sum.inr_ne_inl (congrArg Subtype.val hw)
  · change relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
      (γ.map (S.sumInr S').continuous) (S.sumClass S') = _
    rw [sumClass, map_add, relativeCohomology.evalLoop_extend_of_notMem,
      relativeCohomology.evalLoop_extend, zero_add]
    rintro ⟨w, hw⟩
    exact Sum.inl_ne_inr (congrArg Subtype.val hw)

/-- The empty decorated surface is a unit for the disjoint union, up to the identification of
`∅ ⊔ Σ` with `Σ`: the union has the components and the marked points of `Σ`. -/
theorem empty_sum :
    ((DecoratedSurface.empty r).sum S).numComponentsB = 0 + S.numComponentsB ∧
      MarkedPoint.pt '' ((DecoratedSurface.empty r).sum S).marks =
        (Sum.inr '' (MarkedPoint.pt '' S.marks) :
          Set ((DecoratedSurface.empty r).surface.sum S.surface).carrier) := by
  refine ⟨rfl, ?_⟩
  have h : MarkedPoint.pt '' (DecoratedSurface.empty r).marks = ∅ := Set.image_empty _
  rw [image_pt_sum_marks, h]
  exact (congrArg (· ∪ _) (Set.image_empty _)).trans (Set.empty_union _)

/-- The empty decorated surface is a unit for the disjoint union on the right, up to the
identification of `Σ ⊔ ∅` with `Σ`: the union has the components and the marked points of `Σ`,
and it has no point when `Σ` has none. -/
theorem sum_empty :
    (S.sum (DecoratedSurface.empty r)).numComponentsB = S.numComponentsB + 0 ∧
      MarkedPoint.pt '' (S.sum (DecoratedSurface.empty r)).marks =
        (Sum.inl '' (MarkedPoint.pt '' S.marks) :
          Set (S.surface.sum (DecoratedSurface.empty r).surface).carrier) ∧
      (IsEmpty S.surface.carrier →
        IsEmpty (S.sum (DecoratedSurface.empty r)).surface.carrier) := by
  refine ⟨rfl, ?_, fun _ => inferInstance⟩
  have h : MarkedPoint.pt '' (DecoratedSurface.empty r).marks = ∅ := Set.image_empty _
  rw [image_pt_sum_marks, h]
  exact (congrArg (_ ∪ ·) (Set.image_empty _)).trans (Set.union_empty _)

/-- The period homomorphism of the empty decorated surface is zero. -/
theorem periodHom_empty : (DecoratedSurface.empty r).periodHom = 0 := by
  unfold periodHom
  have h : (DecoratedSurface.empty r).cohomologyClass = 0 := rfl
  rw [h, map_zero, map_zero]

/-- The disjoint union of the empty decorated surface with itself has no point, no component
and no marked point. -/
theorem empty_sum_empty :
    IsEmpty ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).surface.carrier ∧
      ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).numComponentsB = 0 ∧
      ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).marks = ∅ := by
  refine ⟨inferInstance, rfl, ?_⟩
  change MarkedPoint.inl '' (∅ : Set _) ∪ MarkedPoint.inr '' (∅ : Set _) = ∅
  rw [Set.image_empty, Set.image_empty, Set.union_empty]

/-- The marked points of a disjoint union are as many as those of the two surfaces together. -/
theorem ncard_sum_marks (S' : DecoratedSurface r) :
    (S.sum S').marks.ncard = S.marks.ncard + S'.marks.ncard := by
  have hdisj : Disjoint
      (Sum.inl '' (MarkedPoint.pt '' S.marks) : Set (S.surface.sum S'.surface).carrier)
      (Sum.inr '' (MarkedPoint.pt '' S'.marks)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    exact Sum.inr_ne_inl h
  calc (S.sum S').marks.ncard = (MarkedPoint.pt '' (S.sum S').marks).ncard :=
        (ncard_image_pt (S.sum S')).symm
    _ = (Sum.inl '' (MarkedPoint.pt '' S.marks) ∪ Sum.inr '' (MarkedPoint.pt '' S'.marks) :
          Set (S.surface.sum S'.surface).carrier).ncard :=
        congrArg Set.ncard (image_pt_sum_marks S S')
    _ = (Sum.inl '' (MarkedPoint.pt '' S.marks) : Set (S.surface.sum S'.surface).carrier).ncard +
          (Sum.inr '' (MarkedPoint.pt '' S'.marks) :
            Set (S.surface.sum S'.surface).carrier).ncard :=
        Set.ncard_union_eq hdisj ((S.finite_marks.image _).image _)
          ((S'.finite_marks.image _).image _)
    _ = (MarkedPoint.pt '' S.marks).ncard + (MarkedPoint.pt '' S'.marks).ncard :=
        congrArg₂ (· + ·) (Set.ncard_image_of_injective _ Sum.inl_injective)
          (Set.ncard_image_of_injective _ Sum.inr_injective)
    _ = S.marks.ncard + S'.marks.ncard := by rw [ncard_image_pt, ncard_image_pt]

/-- The connected components of a disjoint union are as many as those of the two surfaces
together. -/
theorem card_connectedComponents_sum (S' : DecoratedSurface r) :
    Nat.card (ConnectedComponents (S.sum S').surface.carrier) =
      Nat.card (ConnectedComponents S.surface.carrier) +
        Nat.card (ConnectedComponents S'.surface.carrier) := by
  rw [card_connectedComponents, card_connectedComponents, card_connectedComponents]
  rfl

/-- The order matters in a disjoint union: the union of the sphere with two marked points and
of the sphere without marked points is not their union in the other order. -/
theorem polarSphere_sum_sphereEmpty_ne (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    (polarSphere V d hV).sum (sphereEmpty r) ≠ (sphereEmpty r).sum (polarSphere V d hV) := by
  intro h
  have hm : HEq ((polarSphere V d hV).sum (sphereEmpty r)).marks
      ((sphereEmpty r).sum (polarSphere V d hV)).marks := by rw [h]
  have hm' : (polarSphere V d hV).sumMarks (sphereEmpty r) =
      (sphereEmpty r).sumMarks (polarSphere V d hV) := eq_of_heq hm
  have hmem : (sphereMark r rightPole rightPole_one false V d hV).inl ∈
      (polarSphere V d hV).sumMarks (sphereEmpty r) := Or.inl ⟨_, Or.inr rfl, rfl⟩
  rw [hm'] at hmem
  obtain ⟨p, hp, -⟩ | ⟨p, -, hp⟩ := hmem
  · exact hp
  · exact Sum.inr_ne_inl (congrArg MarkedPoint.pt hp)

end Properties

section Isomorphisms

variable {r : ℕ} (S : DecoratedSurface r)

/-- **The components of the first surface come first.**  In a disjoint union `S ⊔ S'`, a marked
point that lies in the component of one of the first base points, as many as the components of
`S`, has the sign, the colour and the degree of a marked point of `S`. -/
theorem exists_mem_marks_of_mem_connectedComponent_base (S' : DecoratedSurface r) (i : ℕ)
    (hi : i < S.numComponentsB) (hi' : i < (S.sum S').numComponentsB)
    (p : MarkedPoint r (S.sum S').surface) (hp : p ∈ (S.sum S').marks)
    (h : p.pt ∈ connectedComponent ((S.sum S').base ⟨i, hi'⟩)) :
    ∃ q ∈ S.marks, q.positive = p.positive ∧ q.colour = p.colour ∧ q.degree = p.degree := by
  obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hp
  · exact ⟨q, hq, rfl, rfl, rfl⟩
  · exfalso
    have hb : (S.sum S').base ⟨i, hi'⟩ = Sum.inl (S.base ⟨i, hi⟩) :=
      S.sumBase_castAdd S' ⟨i, hi⟩
    rw [hb] at h
    have h2 : (Sum.inr q.pt : (S.surface.sum S'.surface).carrier) ∈
        Sum.inl '' connectedComponent (S.base ⟨i, hi⟩) := by
      rw [← S.connectedComponent_inl S']
      exact h
    obtain ⟨a, -, ha⟩ := h2
    exact Sum.inl_ne_inr ha

/-- **The empty decorated surface is a unit for the disjoint union, up to isomorphism.**  The
diffeomorphism `∅ ⊔ S ≃ S`, the inverse of the inclusion of `S`, preserves orientation and
carries the base points of `∅ ⊔ S`, in their order, and its Lagrangian subspace to those of
`S`. -/
theorem exists_empty_sum_diffeomorph :
    ∃ f : ((DecoratedSurface.empty r).sum S).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      ((DecoratedSurface.empty r).sum S).surface.orientation.Preserves S.surface.orientation f ∧
      (∀ x, f (Sum.inr x) = x) ∧
      (∀ j, f (((DecoratedSurface.empty r).sum S).base (Fin.natAdd _ j)) = S.base j) ∧
      ((DecoratedSurface.empty r).sum S).lagrangian.comap
          (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian := by
  refine ⟨ClosedOrientedManifold.emptySum S.surface,
    ClosedOrientedManifold.preserves_emptySum S.surface, fun x => rfl, fun j => ?_,
    sumLagrangian_comap_emptySum S.lagrangian⟩
  exact congrArg (ClosedOrientedManifold.emptySum S.surface)
    ((DecoratedSurface.empty r).sumBase_natAdd S j)

/-- **The inclusion of `S` in `∅ ⊔ S` carries the marked points and the class of `S` to those of
`∅ ⊔ S`**: the marked points of `∅ ⊔ S` are those of `S`, and on every closed curve of `S`
outside the marked points the class of `∅ ⊔ S` takes the value of the class of `S`. -/
theorem empty_sum_marks_and_class :
    ((DecoratedSurface.empty r).sum S).marks = MarkedPoint.inr '' S.marks ∧
      ∀ (y : ↥(MarkedPoint.pt '' S.marks)ᶜ) (γ : Path y y),
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            (γ.map ((DecoratedSurface.empty r).sumInr S).continuous)
            ((DecoratedSurface.empty r).sum S).cohomologyClass =
          relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
            S.cohomologyClass := by
  refine ⟨?_, (evalLoop_sum (DecoratedSurface.empty r) S).2⟩
  change MarkedPoint.inl '' (∅ : Set _) ∪ MarkedPoint.inr '' S.marks = _
  rw [Set.image_empty, Set.empty_union]

/-- **The empty decorated surface is a unit for the disjoint union on the right, up to
isomorphism.**  The diffeomorphism `S ⊔ ∅ ≃ S`, the inverse of the inclusion of `S`, preserves
orientation and carries the base points of `S ⊔ ∅`, in their order, and its Lagrangian subspace
to those of `S`. -/
theorem exists_sum_empty_diffeomorph :
    ∃ f : (S.sum (DecoratedSurface.empty r)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      (S.sum (DecoratedSurface.empty r)).surface.orientation.Preserves S.surface.orientation f ∧
      (∀ x, f (Sum.inl x) = x) ∧
      (∀ i, f ((S.sum (DecoratedSurface.empty r)).base (Fin.castAdd _ i)) = S.base i) ∧
      (S.sum (DecoratedSurface.empty r)).lagrangian.comap
          (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian := by
  refine ⟨ClosedOrientedManifold.sumEmpty S.surface,
    ClosedOrientedManifold.preserves_sumEmpty S.surface, fun x => rfl, fun i => ?_,
    sumLagrangian_comap_sumEmpty S.lagrangian⟩
  exact congrArg (ClosedOrientedManifold.sumEmpty S.surface)
    (S.sumBase_castAdd (DecoratedSurface.empty r) i)

/-- **The inclusion of `S` in `S ⊔ ∅` carries the marked points and the class of `S` to those of
`S ⊔ ∅`**: the marked points of `S ⊔ ∅` are those of `S`, and on every closed curve of `S`
outside the marked points the class of `S ⊔ ∅` takes the value of the class of `S`. -/
theorem sum_empty_marks_and_class :
    (S.sum (DecoratedSurface.empty r)).marks = MarkedPoint.inl '' S.marks ∧
      ∀ (y : ↥(MarkedPoint.pt '' S.marks)ᶜ) (γ : Path y y),
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            (γ.map (S.sumInl (DecoratedSurface.empty r)).continuous)
            (S.sum (DecoratedSurface.empty r)).cohomologyClass =
          relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
            S.cohomologyClass := by
  refine ⟨?_, (evalLoop_sum S (DecoratedSurface.empty r)).1⟩
  change MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' (∅ : Set _) = _
  rw [Set.image_empty, Set.union_empty]

/-- **The disjoint union is commutative up to isomorphism and the order of the components.**  The
exchange `S ⊔ S' ≃ S' ⊔ S` of the two summands is a diffeomorphism which preserves orientation
and carries the Lagrangian subspace of `S ⊔ S'` to that of `S' ⊔ S`. -/
theorem exists_sum_comm_diffeomorph (S' : DecoratedSurface r) :
    ∃ f : (S.sum S').surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S'.sum S).surface.carrier,
      (S.sum S').surface.orientation.Preserves (S'.sum S).surface.orientation f ∧
      (∀ x, f (Sum.inl x) = Sum.inr x) ∧ (∀ y, f (Sum.inr y) = Sum.inl y) ∧
      (S.sum S').lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
        (S'.sum S).lagrangian :=
  ⟨ClosedOrientedManifold.sumComm S.surface S'.surface,
    ClosedOrientedManifold.preserves_sumComm S.surface S'.surface, fun _ => rfl, fun _ => rfl,
    sumLagrangian_comap_sumComm S.lagrangian S'.lagrangian⟩

/-- **The exchange of the two summands changes the order of the base points**: it carries the
base points of `S`, the first ones of `S ⊔ S'`, to the last ones of `S' ⊔ S`, and the base
points of `S'`, the last ones of `S ⊔ S'`, to the first ones of `S' ⊔ S`. -/
theorem sum_comm_base (S' : DecoratedSurface r)
    (f : (S.sum S').surface.carrier → (S'.sum S).surface.carrier)
    (hl : ∀ x, f (Sum.inl x) = Sum.inr x) (hr : ∀ y, f (Sum.inr y) = Sum.inl y) :
    (∀ i, f ((S.sum S').base (Fin.castAdd _ i)) = (S'.sum S).base (Fin.natAdd _ i)) ∧
      ∀ j, f ((S.sum S').base (Fin.natAdd _ j)) = (S'.sum S).base (Fin.castAdd _ j) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact ((congrArg f (S.sumBase_castAdd S' i)).trans (hl _)).trans
      (S'.sumBase_natAdd S i).symm
  · exact ((congrArg f (S.sumBase_natAdd S' j)).trans (hr _)).trans
      (S'.sumBase_castAdd S j).symm

/-- **The exchange of the two summands carries the marked points and the class of `S ⊔ S'` to
those of `S' ⊔ S`**: the marked points of `S' ⊔ S` are those of `S`, in the second summand, and
those of `S'`, in the first; and on a closed curve of `S` or of `S'` outside the marked points
the classes of `S' ⊔ S` and of `S ⊔ S'` take the same value. -/
theorem sum_comm_marks_and_class (S' : DecoratedSurface r) :
    (S'.sum S).marks = MarkedPoint.inr '' S.marks ∪ MarkedPoint.inl '' S'.marks ∧
      (∀ (y : ↥(MarkedPoint.pt '' S.marks)ᶜ) (γ : Path y y),
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            (γ.map (S'.sumInr S).continuous) (S'.sum S).cohomologyClass =
          relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            (γ.map (S.sumInl S').continuous) (S.sum S').cohomologyClass) ∧
      ∀ (y : ↥(MarkedPoint.pt '' S'.marks)ᶜ) (γ : Path y y),
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            (γ.map (S'.sumInl S).continuous) (S'.sum S).cohomologyClass =
          relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
            (γ.map (S.sumInr S').continuous) (S.sum S').cohomologyClass :=
  ⟨Set.union_comm _ _,
    fun y γ => ((evalLoop_sum S' S).2 y γ).trans ((evalLoop_sum S S').1 y γ).symm,
    fun y γ => ((evalLoop_sum S' S).1 y γ).trans ((evalLoop_sum S S').2 y γ).symm⟩

/-- **The Lagrangian subspace of a disjoint union is the direct sum of the two Lagrangian
subspaces**: a class of `S ⊔ S'` lies in it exactly when its restriction to `S` lies in the
Lagrangian subspace of `S` and its restriction to `S'` in that of `S'`. -/
theorem mem_sum_lagrangian_iff (S' : DecoratedSurface r)
    (a : singularCohomologyB ℝ (S.sum S').surface.carrier ℝ 1) :
    a ∈ (S.sum S').lagrangian ↔
      singularCohomologyB.map ℝ ℝ 1
          (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.sum S').surface.carrier)) a ∈
        S.lagrangian ∧
      singularCohomologyB.map ℝ ℝ 1
          (⟨Sum.inr, continuous_inr⟩ : C(S'.surface.carrier, (S.sum S').surface.carrier)) a ∈
        S'.lagrangian :=
  Iff.rfl

end Isomorphisms

section MarkedPoints

variable {r : ℕ} {S : ClosedOrientedManifold 2}

/-- **The degree of a non-zero colour is determined by the colour**: two marked points with the
same non-zero colour have the same degree. -/
theorem degree_eq_of_colour_eq (p q : MarkedPoint r S) (h : p.colour = q.colour)
    (hX : Nontrivial p.colour.obj.V) : p.degree = q.degree :=
  hasDegree_unique r p.colour hX _ _ p.hasDegree (h ▸ q.hasDegree)

/-- The framing of a marked point spans a line of the tangent plane. -/
theorem finrank_span_vec (p : MarkedPoint r S) :
    Module.finrank ℝ (Submodule.span ℝ {p.vec}) = 1 :=
  finrank_span_singleton p.vec_ne_zero

/-- The empty surface has no marked point. -/
theorem isEmpty_markedPoint_empty : IsEmpty (MarkedPoint r ExtendedSurface.empty.surface) :=
  ⟨fun p => (inferInstance : IsEmpty ExtendedSurface.empty.surface.carrier).false p.pt⟩

/-- A marked point of a surface, seen in a disjoint union, keeps its sign, colour and degree. -/
theorem inl_inr_fields {S' : ClosedOrientedManifold 2} (p : MarkedPoint r S)
    (q : MarkedPoint r S') :
    ((p.inl : MarkedPoint r (S.sum S')).pt = Sum.inl p.pt ∧
        (p.inl : MarkedPoint r (S.sum S')).positive = p.positive ∧
        (p.inl : MarkedPoint r (S.sum S')).colour = p.colour ∧
        (p.inl : MarkedPoint r (S.sum S')).degree = p.degree) ∧
      ((q.inr : MarkedPoint r (S.sum S')).pt = Sum.inr q.pt ∧
        (q.inr : MarkedPoint r (S.sum S')).positive = q.positive ∧
        (q.inr : MarkedPoint r (S.sum S')).colour = q.colour ∧
        (q.inr : MarkedPoint r (S.sum S')).degree = q.degree) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **The framing of a marked point in a disjoint union**: the framing vector of a marked point
of a surface, seen in a disjoint union, is the image of its framing vector under the
differential of the inclusion of the surface. -/
theorem vec_inl_inr {S' : ClosedOrientedManifold 2} (p : MarkedPoint r S)
    (q : MarkedPoint r S') :
    (p.inl : MarkedPoint r (S.sum S')).vec =
        mfderiv (𝓡 2) (𝓡 2) (Sum.inl : S.carrier → (S.sum S').carrier) p.pt p.vec ∧
      (q.inr : MarkedPoint r (S.sum S')).vec =
        mfderiv (𝓡 2) (𝓡 2) (Sum.inr : S'.carrier → (S.sum S').carrier) q.pt q.vec := by
  constructor
  · rw [mfderiv_sumInl (p := Sum.inl p.pt)]
    rfl
  · rw [mfderiv_sumInr]
    rfl

end MarkedPoints

section Loops

variable (S : ClosedOrientedManifold 2) {P : Set S.carrier} {x : S.carrier}

/-- **Every point of a finite set of points of a closed oriented surface has a positive loop
around it**: a small disc in a chart, with the orientation of the surface. -/
theorem exists_isPositiveLoopAround (hP : P.Finite) (hx : x ∈ P) :
    ∃ (y : ↥Pᶜ) (γ : Path y y), IsPositiveLoopAround S P x γ :=
  exists_positive_loop_around S hP hx

variable {S}

/-- The centre of a positive loop around a point of `P` is a point of `P`. -/
theorem mem_of_isPositiveLoopAround {y : ↥Pᶜ} {γ : Path y y} (h : IsPositiveLoopAround S P x γ) :
    x ∈ P := by
  obtain ⟨e, -, -, -, -, heP, -⟩ := h
  have hx : x ∈ e '' Metric.closedBall 0 1 ∩ P := by rw [heP]; rfl
  exact hx.2

/-- **A positive loop is not constant**: it passes through two distinct points, at the times
`0` and `1 / 2`.  So the constant loop is not a positive loop around any point. -/
theorem apply_half_ne_of_isPositiveLoopAround {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround S P x γ) :
    γ ⟨1 / 2, by norm_num, by norm_num⟩ ≠ γ 0 := by
  obtain ⟨e, he, -, -, -, -, heγ⟩ := h
  intro hcon
  have h1 := (heγ ⟨1 / 2, by norm_num, by norm_num⟩).symm.trans
    ((congrArg Subtype.val hcon).trans (heγ 0))
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (he.injective h1)
  have h3 : Real.cos (2 * Real.pi * (1 / 2)) = Real.cos (2 * Real.pi * 0) := by simpa using h2
  rw [mul_zero, Real.cos_zero, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at h3
  norm_num at h3

/-- The constant loop is not a positive loop. -/
theorem not_isPositiveLoopAround_refl (y : ↥Pᶜ) : ¬ IsPositiveLoopAround S P x (Path.refl y) :=
  fun h => apply_half_ne_of_isPositiveLoopAround h rfl

/-- **The value of a class on a positive loop around a point does not depend on the disc**: two
loops that run once, in the positive sense, along the boundaries of two discs around the same
point, each meeting `P` only at this point, are freely homotopic in the complement of `P`, and
every class of degree one takes the same value on both. -/
theorem evalLoop_eq_of_isPositiveLoopAround {y y' : ↥Pᶜ} {γ : Path y y} {γ' : Path y' y'}
    (h : IsPositiveLoopAround S P x γ) (h' : IsPositiveLoopAround S P x γ')
    {A : Type*} [AddCommGroup A] (T : Set ↥Pᶜ) (c : relativeCohomology ℤ ↥Pᶜ A T 1) :
    relativeCohomology.evalLoop ℤ A T γ c = relativeCohomology.evalLoop ℤ A T γ' c :=
  evalLoop_eq_of_positive_loops h h' T c

end Loops

section Meridians

variable {r : ℕ} (S : DecoratedSurface r)

/-- **The meridians of the source.**  Every marked point `p` has a meridian, the boundary of a
disc around `p` run in the positive sense if `p` is negative and in the negative sense if `p`
is positive, on which the class takes the value `degree p`. -/
theorem exists_meridian {p : MarkedPoint r S.surface} (hp : p ∈ S.marks) :
    ∃ (y : ↥(MarkedPoint.pt '' S.marks)ᶜ) (γ : Path y y),
      IsPositiveLoopAround S.surface (MarkedPoint.pt '' S.marks) p.pt γ ∧
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
          (if p.positive then γ.symm else γ) S.cohomologyClass = p.degree := by
  obtain ⟨y, γ, hγ, h⟩ := S.exists_loop p hp
  refine ⟨y, γ, hγ, ?_⟩
  cases hpos : p.positive
  · rw [hpos] at h
    simpa using h
  · rw [hpos] at h
    simp only [if_true] at h ⊢
    rw [relativeCohomology.evalLoop_symm, h, neg_neg]

/-- **The meridian law holds for every disc.**  On every loop that runs once, in the positive
sense, along the boundary of a disc around a marked point `p` which contains no other marked
point, the class of a decorated surface takes the value `-degree p` if `p` is positive and
`degree p` if `p` is negative: the disc asked for in the definition may be any disc. -/
theorem evalLoop_of_isPositiveLoopAround {p : MarkedPoint r S.surface} (hp : p ∈ S.marks)
    {y : ↥(MarkedPoint.pt '' S.marks)ᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround S.surface (MarkedPoint.pt '' S.marks) p.pt γ) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ S.cohomologyClass =
      if p.positive then -p.degree else p.degree := by
  obtain ⟨y', γ', hγ', h'⟩ := S.exists_loop p hp
  rw [← h']
  exact evalLoop_eq_of_positive_loops h hγ' _ _

/-- **Where every loop can be contracted, the colours have degree zero**: if the complement of
the marked points is simply connected, every marked point has a colour of degree zero. -/
theorem degree_eq_zero_of_simplyConnectedSpace
    [SimplyConnectedSpace ↥(MarkedPoint.pt '' S.marks)ᶜ] {p : MarkedPoint r S.surface}
    (hp : p ∈ S.marks) : p.degree = 0 := by
  obtain ⟨y, γ, -, h⟩ := S.exists_loop p hp
  rw [relativeCohomology.evalLoop_eq_of_homotopic _
    (SimplyConnectedSpace.paths_homotopic γ (Path.refl y)), relativeCohomology.evalLoop_refl] at h
  cases hpos : p.positive
  · rw [hpos] at h
    simpa using h.symm
  · rw [hpos] at h
    simpa using h.symm

/-- **A sphere with a single marked point**: on a decorated surface homeomorphic to the sphere
whose only marked point is `p`, the colour of `p` has degree zero.  So a sphere with one point
coloured by a module of non-zero degree carries no compatible class, and is not a decorated
surface. -/
theorem degree_eq_zero_of_marks_eq_singleton
    (e : S.surface.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {p : MarkedPoint r S.surface} (hp : S.marks = {p}) : p.degree = 0 := by
  have h1 : MarkedPoint.pt '' S.marks = {p.pt} := by rw [hp, Set.image_singleton]
  have hc : ContractibleSpace ↥(MarkedPoint.pt '' S.marks)ᶜ := by
    rw [h1]
    have := Metric.contractibleSpace_sphere_compl_singleton (e p.pt)
    exact (e.subtype (p := fun z => z ∈ ({p.pt}ᶜ : Set S.surface.carrier))
      (q := fun w => w ∈ ({e p.pt}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
      (fun z => by simp [e.injective.eq_iff])).contractibleSpace
  exact degree_eq_zero_of_simplyConnectedSpace S (by rw [hp]; rfl)

end Meridians

section ColouredByACategory

variable {r : ℕ}

/-- The framed signed point coloured by an object of the category of weight modules that
underlies a marked point: the degree of the colour is forgotten. -/
def forgetDegree {S : ClosedOrientedManifold 2} (p : MarkedPoint r S) :
    DGGPR.MarkedPoint (WeightModuleB r) S where
  pt := p.pt
  positive := p.positive
  vec := p.vec
  vec_ne_zero := p.vec_ne_zero
  colour := p.colour

/-- The decorated surface coloured by the category of weight modules, in the sense of
`DGGPR.DecoratedSurface`, that underlies a decorated surface: the base points, the cohomology
class and the degrees of the colours are forgotten. -/
def forgetClass (S : DecoratedSurface r) : DGGPR.DecoratedSurface (WeightModuleB r) where
  toExtendedSurface := S.toExtendedSurface
  marks := forgetDegree '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]

/-- **The two empty decorated surfaces agree**: what underlies the empty decorated surface of
this file is the empty decorated surface coloured by a category. -/
theorem forgetClass_empty :
    forgetClass (DecoratedSurface.empty r) = DGGPR.DecoratedSurface.empty := by
  refine (DGGPR.DecoratedSurface.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_⟩
  exact Set.image_empty _

/-- **The two disjoint unions agree**: what underlies the disjoint union of two decorated
surfaces of this file is the disjoint union of the underlying decorated surfaces coloured by a
category. -/
theorem forgetClass_sum (S S' : DecoratedSurface r) :
    forgetClass (S.sum S') = (forgetClass S).sum (forgetClass S') := by
  refine (DGGPR.DecoratedSurface.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_⟩
  change forgetDegree '' (MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' S'.marks) =
    DGGPR.MarkedPoint.inl '' (forgetDegree '' S.marks) ∪
      DGGPR.MarkedPoint.inr '' (forgetDegree '' S'.marks)
  rw [Set.image_union, Set.image_image, Set.image_image, Set.image_image, Set.image_image]
  rfl

end ColouredByACategory

end Sanity

end DecoratedSurface

end CGP
