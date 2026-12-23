import Canon.AlgebraicGeometry.AlgebraicCycle.Numerical
import Mathlib.FieldTheory.IsAlgClosed.Basic

universe u

open CategoryTheory Order

noncomputable section

namespace AlgebraicGeometry.DegreeWidening

/-- The degree is the push-forward `f_* c` along quasi-compact `f` to `Spec k`, read at its point.

Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Stacks Project, Tag 0AZ1.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem map_apply_eq_cycleDegree {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [QuasiCompact f] [CompactSpace X] (c : AlgebraicCycle X ℤ)
    (y : Spec (.of k)) :
    AlgebraicCycle.map f Order.height Order.height c y = f.cycleDegree c := by
  obtain rfl : y = default := Subsingleton.elim _ _
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, ← Set.univ_unique,
    Set.preimage_univ, finsum_mem_univ]
  rfl

/-- On `Spec K` over `K` the degree of a cycle is its coefficient at the point.

Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Stacks Project, Tag 0AZ1.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem cycleDegree_id_spec (K : Type u) [Field K] (c : AlgebraicCycle (Spec (.of K)) ℤ) :
    Scheme.Hom.cycleDegree (𝟙 (Spec (.of K))) c = c default := by
  rw [← map_apply_eq_cycleDegree (𝟙 _) c default, AlgebraicCycle.map_id]

/-- There are no nonzero cycles rationally equivalent to zero in codimension `0`.

Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties; Bauer, Characteristic classes in
topology, geometry, and algebra; Stacks Project, chapter intersection.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem rationalEquivalence_zero_eq_bot (X : Scheme.{u}) : X.rationalEquivalence 0 = ⊥ := by
  refine AddSubgroup.closure_eq_bot_iff.2 fun c hc ↦ ?_
  obtain ⟨W, ι, _, _, _, g, _, h, _⟩ := hc
  simp at h

/-- On `Spec K` the degree kills rational equivalence in every codimension: in codimension `0`
rational equivalence is trivial, in positive codimension there are no nonzero cycles.

Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Stacks Project, Tag 0AZ1.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem hdeg_spec (K : Type u) [Field K] (n : ℕ) :
    ((Spec (.of K)).rationalEquivalence n).addSubgroupOf ((Spec (.of K)).cycles n) ≤
      ((Scheme.Hom.cycleDegree (𝟙 (Spec (.of K)))).comp ((Spec (.of K)).cycles n).subtype).ker := by
  rintro ⟨c, hc⟩ h
  rcases eq_or_ne n 0 with rfl | hn
  · rw [AddSubgroup.mem_addSubgroupOf, rationalEquivalence_zero_eq_bot] at h
    simp only [AddSubgroup.mem_bot] at h
    subst h
    simp
  · have hc0 : c = 0 := Function.locallyFinsuppWithin.ext fun x ↦ by_contra fun hx ↦ hn (by
      have h0 := (show ∀ x, c x ≠ 0 → coheight x = n from hc) x hx
      rw [coheight_eq_zero.2 fun y _ ↦ (Subsingleton.elim x y ▸ le_rfl)] at h0
      exact_mod_cast h0.symm)
    subst hc0
    simp

open scoped Classical in
/-- The cycle `3 [pt]` on `Spec ℚ`.

Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties; Bauer, Characteristic classes in
topology, geometry, and algebra; Stacks Project, chapter intersection.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
def threePoints : (Spec (.of ℚ)).cycles 0 :=
  ⟨(3 : ℤ) • Function.locallyFinsuppWithin.single default 1, fun x _ ↦ by
    rw [coheight_eq_zero.2 fun y _ ↦ (Subsingleton.elim x y ▸ le_rfl), Nat.cast_zero]⟩

open scoped Classical in
/-- The cycle `3 [pt]` has coefficient `3` at the point.

Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties; Bauer, Characteristic classes in
topology, geometry, and algebra; Stacks Project, chapter intersection.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem threePoints_apply :
    (threePoints : AlgebraicCycle (Spec (.of ℚ)) ℤ) default = 3 := by
  show ((3 : ℤ) • Function.locallyFinsuppWithin.single default (1 : ℤ) :
    AlgebraicCycle (Spec (.of ℚ)) ℤ) default = 3
  rw [Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply,
    Function.locallyFinsuppWithin.single_apply, if_pos rfl, smul_eq_mul, mul_one]

/-- The declaration at `k = ℚ`: the degree of `3 [pt]` on `Spec ℚ` is `3`.
Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties; Bauer, Characteristic classes in
topology, geometry, and algebra; Stacks Project, chapter intersection.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem cycleDegree_threePoints :
    Scheme.Hom.cycleDegree (𝟙 (Spec (.of ℚ))) threePoints = 3 := by
  rw [cycleDegree_id_spec, threePoints_apply]

/-- The declaration at `k = ℚ`: the degree of the class of `3 [pt]` in `CH^0(Spec ℚ)` is `3`.
Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Stacks Project, Tag 0AZ1.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem chowDegree_threePoints :
    Scheme.Hom.chowDegree (𝟙 (Spec (.of ℚ))) (hdeg_spec ℚ) 0
      (QuotientAddGroup.mk threePoints) = 3 :=
  cycleDegree_threePoints

/-- The usual assumption fails at `k = ℚ`: `ℚ` is not algebraically closed, since `-1` is not
a square in `ℚ`.
Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties; Bauer, Characteristic classes in
topology, geometry, and algebra; Stacks Project, chapter intersection.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := by
  intro h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
  linarith [mul_self_nonneg z]

/-- The widening, both facts at one instance: over `ℚ` the degree of `3 [pt]` is `3`, on cycles
and on Chow classes, while `ℚ` is excluded by the usual standing assumption (`k`
algebraically closed).
Original citation: Milne, Lectures on Étale Cohomology, p. 142.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties; Bauer, Characteristic classes in
topology, geometry, and algebra; Stacks Project, chapter intersection.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem widening :
    Scheme.Hom.cycleDegree (𝟙 (Spec (.of ℚ))) threePoints = 3 ∧
      Scheme.Hom.chowDegree (𝟙 (Spec (.of ℚ))) (hdeg_spec ℚ) 0
        (QuotientAddGroup.mk threePoints) = 3 ∧ ¬ IsAlgClosed ℚ :=
  ⟨cycleDegree_threePoints, chowDegree_threePoints, not_isAlgClosed_rat⟩

end AlgebraicGeometry.DegreeWidening
