/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.ClosedSubfunctor
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.CategoryTheory.Yoneda
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for closed subfunctors, the Zariski topology on points and the reduced closure

On the functor of points of an affine scheme the closed subfunctors are the closed subschemes and
the topology on rational points is the classical Zariski topology; on the affine line over `ℚ` the
points other than `0` are not closed, and the closure of `0` is reduced.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Polynomial Topology

namespace AlgebraicGeometry.ClosedSubfunctorTests

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The maps that kill a given ideal. -/
def killing (J : Ideal A) : Subfunctor (coyoneda.obj (op A)) where
  obj R := {f : A ⟶ R | ∀ a ∈ J, f a = 0}
  map φ f hf a ha := by
    show φ ((show A ⟶ _ from f) a) = 0
    rw [hf a ha]
    exact map_zero φ.hom

/-- The maps that kill an ideal form a closed subfunctor. -/
theorem isClosedSubfunctor_killing (J : Ideal A) : IsClosedSubfunctor (killing A J) := by
  intro R f
  refine ⟨J.map (show A ⟶ R from f).hom, fun S φ => ?_⟩
  constructor
  · intro h a ha
    exact (Ideal.map_le_iff_le_comap.2 fun b hb => h b hb :
      J.map (show A ⟶ R from f).hom ≤ RingHom.ker φ.hom) ha
  · intro h a ha
    exact h _ (Ideal.mem_map_of_mem _ ha)

/-- On an affine scheme the closed sets of rational points are the zero loci of ideals. -/
theorem isClosed_iff_zeroLocus [IsDomain k] (s : Set (A ⟶ CommAlgCat.of k k)) :
    IsClosed[zariskiTopologyPoints (coyoneda.obj (op A))] s ↔
      ∃ J : Ideal A, s = {f | ∀ a ∈ J, f a = 0} := by
  constructor
  · intro hs
    obtain ⟨Z, hZ, rfl⟩ :=
      (isClosed_zariskiTopologyPoints_iff (F := coyoneda.obj (op A))).1 hs
    obtain ⟨J, hJ⟩ := hZ A (𝟙 A)
    refine ⟨J, Set.ext fun f => ?_⟩
    rw [Set.mem_ofPred_eq, ← hJ]
    simp
  · rintro ⟨J, hJ⟩
    exact (isClosed_zariskiTopologyPoints_iff (F := coyoneda.obj (op A))).2
      ⟨killing A J, isClosedSubfunctor_killing A J, hJ.symm⟩

/-- On an affine scheme the closure of a set of points is cut out by the functions vanishing at
all of them; it is the closed subscheme of a radical ideal when `k` is reduced. -/
theorem mem_pointsClosure_affine (s : Set (A ⟶ CommAlgCat.of k k)) (R : CommAlgCat.{u} k)
    (f : A ⟶ R) :
    f ∈ (pointsClosure (coyoneda.obj (op A)) s).obj R ↔
      ∀ a ∈ ⨅ g ∈ s, RingHom.ker (show A ⟶ CommAlgCat.of k k from g).hom, f a = 0 := by
  refine ⟨fun hf => mem_pointsClosure.1 hf _ (isClosedSubfunctor_killing A _)
    fun g hg a ha => Submodule.mem_iInf _ |>.1 (Submodule.mem_iInf _ |>.1 ha g) hg, fun hf => ?_⟩
  refine mem_pointsClosure.2 fun Z hZ hs => ?_
  obtain ⟨J, hJ⟩ := hZ A (𝟙 A)
  have hle : J ≤ ⨅ g ∈ s, RingHom.ker (show A ⟶ CommAlgCat.of k k from g).hom :=
    le_iInf₂ fun g hg a ha => (hJ _ g).1 (by simpa using hs hg) a ha
  simpa using (hJ R f).2 fun a ha => hf a (hle ha)

/-- Over a reduced ring the ideal of a set of points is radical. -/
theorem isRadical_iInf_ker [_root_.IsReduced k] (s : Set (A ⟶ CommAlgCat.of k k)) :
    (⨅ g ∈ s, RingHom.ker (show A ⟶ CommAlgCat.of k k from g).hom).IsRadical := by
  intro a ha
  obtain ⟨n, hn⟩ := ha
  refine Submodule.mem_iInf _ |>.2 fun g => Submodule.mem_iInf _ |>.2 fun hg => ?_
  have h : (show A ⟶ CommAlgCat.of k k from g).hom (a ^ n) = 0 :=
    Submodule.mem_iInf _ |>.1 (Submodule.mem_iInf _ |>.1 hn g) hg
  rw [map_pow] at h
  exact IsNilpotent.eq_zero ⟨n, h⟩

/-- The affine line over `ℚ`. -/
abbrev line : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ[X]

/-- The point with a given coordinate. -/
abbrev linePoint {R : CommAlgCat.{0} ℚ} (r : R) : line ⟶ R :=
  CommAlgCat.ofHom (aeval r)

/-- An ideal vanishing at all points but `0` vanishes at `0`. -/
theorem vanishing_of_punctured (J : Ideal ℚ[X])
    (h : ∀ r : ℚ, r ≠ 0 → ∀ a ∈ J, a.eval r = 0) : J = ⊥ := by
  refine (Submodule.eq_bot_iff J).2 fun a ha => ?_
  refine Polynomial.eq_zero_of_infinite_isRoot a ?_
  exact (Set.finite_singleton (0 : ℚ)).infinite_compl.mono fun r hr => h r hr a ha

/-- The punctured line is not closed. -/
theorem not_isClosed_punctured :
    ¬ IsClosed[zariskiTopologyPoints (coyoneda.obj (op line))]
      {f : line ⟶ CommAlgCat.of ℚ ℚ | f X ≠ 0} := by
  rw [isClosed_iff_zeroLocus]
  rintro ⟨J, hJ⟩
  have hbot : J = ⊥ := vanishing_of_punctured J fun r hr a ha => by
    have hmem : linePoint (R := CommAlgCat.of ℚ ℚ) r ∈
        {f : line ⟶ CommAlgCat.of ℚ ℚ | f X ≠ 0} := by simpa using hr
    rw [hJ] at hmem
    have h := hmem a ha
    change aeval r a = 0 at h
    rwa [← coe_aeval_eq_eval]
  have hmem : linePoint (R := CommAlgCat.of ℚ ℚ) 0 ∈
      {f : line ⟶ CommAlgCat.of ℚ ℚ | ∀ a ∈ J, f a = 0} := by simp [hbot]
  rw [← hJ] at hmem
  simp at hmem

/-- The locus where the coordinate is invertible is no closed subfunctor. -/
theorem not_isClosedSubfunctor_units (U : Subfunctor (coyoneda.obj (op line)))
    (hU : ∀ R (f : line ⟶ R), f ∈ U.obj R ↔ IsUnit (f X)) : ¬ IsClosedSubfunctor U := by
  intro h
  refine not_isClosed_punctured (isClosed_zariskiTopologyPoints_iff.2 ⟨U, h, Set.ext fun f => ?_⟩)
  rw [hU]
  exact isUnit_iff_ne_zero

/-- The closure of the punctured line contains `0`. -/
theorem zero_mem_pointsClosure_punctured :
    linePoint (R := CommAlgCat.of ℚ ℚ) 0 ∈
      (pointsClosure (coyoneda.obj (op line))
        {f : line ⟶ CommAlgCat.of ℚ ℚ | f X ≠ 0}).obj (CommAlgCat.of ℚ ℚ) := by
  by_contra h
  refine not_isClosed_punctured (isClosed_zariskiTopologyPoints_iff.2
    ⟨_, isClosedSubfunctor_pointsClosure _, Set.Subset.antisymm (fun f hf hf0 => h ?_)
      (subset_pointsClosure _)⟩)
  have hf' : f = linePoint (R := CommAlgCat.of ℚ ℚ) 0 :=
    CommAlgCat.hom_ext (Polynomial.algHom_ext (by simpa using hf0))
  exact hf' ▸ hf

/-- The closure of `0` is the reduced point: it misses `ε`, and no other rational point lies
in it. -/
theorem pointsClosure_zero (R : CommAlgCat.{0} ℚ) (f : line ⟶ R)
    (hf : f ∈ (pointsClosure (coyoneda.obj (op line))
      {linePoint (R := CommAlgCat.of ℚ ℚ) 0}).obj R) : f X = 0 := by
  refine mem_pointsClosure.1 hf _ (isClosedSubfunctor_killing line (Ideal.span {X}))
    (Set.singleton_subset_iff.2 fun a ha => ?_) X (Ideal.mem_span_singleton_self X)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  simp

/-- A point in an algebra lies in the closure of `0` exactly when its coordinate vanishes: the
closure is the closed subscheme `X = 0`. -/
theorem mem_pointsClosure_zero_iff (R : CommAlgCat.{0} ℚ) (f : line ⟶ R) :
    f ∈ (pointsClosure (coyoneda.obj (op line))
      {linePoint (R := CommAlgCat.of ℚ ℚ) 0}).obj R ↔ f X = 0 := by
  refine ⟨pointsClosure_zero R f, fun hf => ?_⟩
  have h := (pointsClosure (coyoneda.obj (op line))
    {linePoint (R := CommAlgCat.of ℚ ℚ) 0}).map (CommAlgCat.ofHom (Algebra.ofId ℚ R))
    (subset_pointsClosure (F := coyoneda.obj (op line))
      {linePoint (R := CommAlgCat.of ℚ ℚ) 0} (Set.mem_singleton _))
  have e : f = linePoint (R := CommAlgCat.of ℚ ℚ) 0 ≫ CommAlgCat.ofHom (Algebra.ofId ℚ R) :=
    CommAlgCat.hom_ext (Polynomial.algHom_ext (hf.trans (by
      show (0 : R) = Algebra.ofId ℚ R (aeval (R := ℚ) (0 : ℚ) X)
      simp)))
  exact e ▸ h

/-- The point `ε` lies outside the closure of `0`. -/
theorem eps_notMem_pointsClosure_zero :
    linePoint (R := CommAlgCat.of ℚ (DualNumber ℚ)) DualNumber.eps ∉
      (pointsClosure (coyoneda.obj (op line))
        {linePoint (R := CommAlgCat.of ℚ ℚ) 0}).obj _ := by
  intro h
  have := pointsClosure_zero _ _ h
  simp [TrivSqZeroExt.ext_iff] at this

/-- A finite set of points, here `{0, 1}`, is closed. -/
theorem isClosed_pair :
    IsClosed[zariskiTopologyPoints (coyoneda.obj (op line))]
      {f : line ⟶ CommAlgCat.of ℚ ℚ | f X = 0 ∨ f X = 1} := by
  rw [isClosed_iff_zeroLocus]
  refine ⟨Ideal.span {X * (X - 1)}, Set.ext fun f => ⟨fun hf a ha => ?_, fun hf => ?_⟩⟩
  · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    show f.hom (b * (X * (X - 1))) = 0
    rcases hf with h | h <;> simp [show f.hom X = _ from h]
  · have h := hf _ (Ideal.mem_span_singleton_self _)
    change f.hom (X * (X - 1)) = 0 at h
    simp only [map_mul, map_sub, map_one, mul_eq_zero, sub_eq_zero] at h
    exact h

end AlgebraicGeometry.ClosedSubfunctorTests

end
