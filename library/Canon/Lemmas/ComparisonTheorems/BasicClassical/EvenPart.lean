import Canon.Lemmas.ComparisonTheorems.BasicClassical.TraceReductive
import Canon.Lemmas.LieSuper.Kac.EvenPart
import Canon.Lemmas.LieSuper.Ladder.Equiv

/-!
# When the even part of a metrized Lie superalgebra is reductive

An isomorphism of Lie superalgebras restricts to an isomorphism of the Lie algebras of even
elements, so the even parts have central radicals together.  A metrizing form is nondegenerate on
the even part; if the brackets with the radical of the even part are orthogonal to everything, the
even part is reductive.

## Main results

* `ComparisonTheorems.BasicClassical.hasCentralRadical_part_zero_of_isMetrized`: the criterion.
* `ComparisonTheorems.BasicClassical.hasCentralRadical_part_zero_of_isIsomorphic`: isomorphic Lie
  superalgebras have reductive even parts together.
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB

/-- A Lie algebra isomorphic to one whose radical is its centre has the same property. -/
theorem hasCentralRadical_of_lieEquiv {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] [Module.Finite K L] [Module.Finite K L'] (e : L ≃ₗ⁅K⁆ L')
    (h : LieAlgebra.HasCentralRadical K L) : LieAlgebra.HasCentralRadical K L' := by
  refine LieAlgebra.hasCentralRadical_of_radical_le K L' fun y hy ↦ ?_
  have hsol : LieAlgebra.IsSolvable ((LieAlgebra.radical K L').comap e.toLieHom) := by
    let r : (LieAlgebra.radical K L').comap e.toLieHom →ₗ⁅K⁆ LieAlgebra.radical K L' :=
      { toFun := fun x ↦ ⟨e x.1, LieIdeal.mem_comap.1 x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1)
        map_lie' := fun {x y} ↦ Subtype.ext (LieEquiv.map_lie e x.1 y.1) }
    have hr : Function.Injective r := fun x y hxy ↦
      Subtype.ext (e.injective (congrArg Subtype.val hxy))
    exact hr.lieAlgebra_isSolvable
  have h1 : e.symm y ∈ LieAlgebra.center K L := by
    rw [← h.radical_eq_center]
    refine (LieAlgebra.LieIdeal.solvable_iff_le_radical K L _).1 hsol (LieIdeal.mem_comap.2 ?_)
    exact (e.apply_symm_apply y).symm ▸ hy
  refine (LieModule.mem_maxTrivSubmodule K L' L' y).2 fun x ↦ ?_
  have h2 := congrArg e ((LieModule.mem_maxTrivSubmodule K L L _).1 h1 (e.symm x))
  rwa [LieEquiv.map_lie, map_zero, e.apply_symm_apply, e.apply_symm_apply] at h2

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  {L' : Type*} [AddCommGroup L'] [Module K L'] {g : LieSuperalgebraB K L}
  {g' : LieSuperalgebraB K L'}

/-- An isomorphism of Lie superalgebras restricts to an isomorphism of the Lie algebras of their
even elements. -/
theorem nonempty_lieEquiv_part_zero (h : g.IsIsomorphic g') :
    Nonempty (g.part 0 ≃ₗ⁅K⁆ g'.part 0) := by
  obtain ⟨e, hp, hb⟩ := h
  exact ⟨
    { toFun := fun x ↦ ⟨e x.1, hp 0 _ x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1)
      map_lie' := fun {x y} ↦ Subtype.ext (hb x.1 y.1)
      invFun := fun y ↦ ⟨e.symm y.1, symm_mem_part_of_linearEquiv e hp 0 _ y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }⟩

/-- If the even part of a Lie superalgebra has central radical, so has the even part of every
isomorphic Lie superalgebra. -/
theorem hasCentralRadical_part_zero_of_isIsomorphic [Module.Finite K L]
    (h : g.IsIsomorphic g') (hg : LieAlgebra.HasCentralRadical K (g.part 0)) :
    LieAlgebra.HasCentralRadical K (g'.part 0) := by
  obtain ⟨e, -, -⟩ := id h
  have : Module.Finite K L' := Module.Finite.equiv e
  obtain ⟨e'⟩ := nonempty_lieEquiv_part_zero h
  exact hasCentralRadical_of_lieEquiv e' hg

/-- **A criterion for a reductive even part.**  If the brackets of even elements with elements of
the radical of the even part are orthogonal to all even elements for a metrizing form, then the
radical of the even part is its centre. -/
theorem hasCentralRadical_part_zero_of_isMetrized {B : LinearMap.BilinForm K L}
    (h : g.IsMetrized B)
    (hB : ∀ x y z : g.part 0, y ∈ LieAlgebra.radical K (g.part 0) → B (g.bracket x y) z = 0) :
    LieAlgebra.HasCentralRadical K (g.part 0) := by
  refine hasCentralRadical_of_forall_lie (B.restrict (g.part 0)) (fun x hx ↦ Subtype.ext ?_)
    fun x y z hy ↦ hB x y z hy
  refine h.nondegenerate.1 x.1 fun z ↦ ?_
  obtain ⟨z0, hz0, z1, hz1, rfl⟩ := Submodule.mem_sup.1
    (g.isCompl.sup_eq_top ▸ Submodule.mem_top : z ∈ g.part 0 ⊔ g.part 1)
  rw [map_add, (h.even x.1 x.2 z1 hz1).1, add_zero]
  exact hx ⟨z0, hz0⟩

/-- A metrizing form and a reductive even part are passed on to isomorphic Lie superalgebras. -/
theorem exists_isMetrized_of_isIsomorphic [Module.Finite K L] {B : LinearMap.BilinForm K L}
    (h : g.IsIsomorphic g') (hB : g.IsMetrized B)
    (hg : LieAlgebra.HasCentralRadical K (g.part 0)) :
    (∃ B', g'.IsMetrized B') ∧ LieAlgebra.HasCentralRadical K (g'.part 0) := by
  refine ⟨?_, hasCentralRadical_part_zero_of_isIsomorphic h hg⟩
  obtain ⟨e, hp, hb⟩ := h
  exact ⟨_, hB.of_linearEquiv e hp hb⟩

end ComparisonTheorems.BasicClassical
