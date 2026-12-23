/-
Every map of first cohomology has exactly one dual on first homology modulo torsion.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Manifold3.FreeFirstHomology
import Canon.Lemmas.SingularCohomology.LoopClassKronecker
import Canon.Manifold3.FirstHomologyDual

/-!
# The dual of a map of first cohomology exists and is unique

`Manifold3.IsDualHom g h` says that the homomorphism `h` of first homology modulo torsion is the
dual of the map `g` of first cohomology, by the values of classes on loops.  If the fundamental
group of the path-connected space `Y` is finitely generated, as it is for a closed connected
manifold, the first cohomology of `Y` is the dual of its first homology modulo torsion, and every
`g` has exactly one dual.

## Main results

* `Checks.FirstHomologyDual.existsUnique_isDualHom`: existence and uniqueness of the dual.
* `Checks.FirstHomologyDual.existsUnique_isDualHom_of_compact`: the case of a closed connected
  manifold.
-/

open AlgebraicTopology Manifold3

namespace Checks.FirstHomologyDual

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- Every element of first homology modulo torsion is the class of a loop. -/
theorem exists_freeClass_eq (a : FreeFirstHomology X x₀) :
    ∃ p : FundamentalGroup X x₀, freeClass (Additive.ofMul (Abelianization.of p)) = a := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective c.toMul
  exact ⟨p, congrArg (fun d => freeClass (Additive.ofMul d)) hp⟩

/-- A homomorphism from the fundamental group to the integers factors through first homology
modulo torsion. -/
theorem exists_freeClass_apply (f : Additive (FundamentalGroup X x₀) →+ ℤ) :
    ∃ ψ : FreeFirstHomology X x₀ →+ ℤ, ∀ p : FundamentalGroup X x₀,
      ψ (freeClass (Additive.ofMul (Abelianization.of p))) = f (Additive.ofMul p) :=
  ⟨QuotientAddGroup.lift _ (MonoidHom.toAdditiveLeft (Abelianization.lift
      (AddMonoidHom.toMultiplicativeRight f))) fun a ha => by
    rw [AddMonoidHom.mem_ker]
    exact (isAddTorsionFree_iff_not_isOfFinAddOrder.1 inferInstance).mtr
      ((MonoidHom.toAdditiveLeft _).isOfFinAddOrder ha), fun p => rfl⟩

/-- The values of a class of degree one on loops are a homomorphism on first homology modulo
torsion. -/
theorem exists_freeClass_apply_eq_loopValue (x₀ : X) (β : singularCohomologyB ℤ X ℤ 1) :
    ∃ ψ : FreeFirstHomology X x₀ →+ ℤ, ∀ p : FundamentalGroup X x₀,
      ψ (freeClass (Additive.ofMul (Abelianization.of p))) = loopValue β p :=
  exists_freeClass_apply (((singularCohomologyB.kronecker ℤ X ℤ 1 β).toAddMonoidHom).comp
    ((Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv x₀)))

/-- Every homomorphism from first homology modulo torsion to the integers is given by the values
of a class of degree one. -/
theorem exists_loopValue_eq [PathConnectedSpace Y] (ψ : FreeFirstHomology Y y₀ →+ ℤ) :
    ∃ α : singularCohomologyB ℤ Y ℤ 1, ∀ q : FundamentalGroup Y y₀,
      loopValue α q = ψ (freeClass (Additive.ofMul (Abelianization.of q))) :=
  ⟨(singularCohomologyOneEquivHom ℤ Y ℤ y₀).symm (ψ.comp (freeClass.comp
    (MonoidHom.toAdditive Abelianization.of))), fun q => by
    rw [loopValue, singularCohomologyB.kronecker_loopClass, LinearEquiv.apply_symm_apply]
    rfl⟩

/-- A class of degree one of a path-connected space is determined by its values on loops. -/
theorem eq_of_loopValue_eq [PathConnectedSpace Y] {α β : singularCohomologyB ℤ Y ℤ 1}
    (h : ∀ q : FundamentalGroup Y y₀, loopValue α q = loopValue β q) : α = β := by
  refine (singularCohomologyOneEquivHom ℤ Y ℤ y₀).injective (AddMonoidHom.ext fun q => ?_)
  have h1 := h q.toMul
  rwa [loopValue, loopValue, singularCohomologyB.kronecker_loopClass,
    singularCohomologyB.kronecker_loopClass] at h1

/-- The value of a class on a loop is linear in the class. -/
theorem loopValue_sum {ι : Type*} (s : Finset ι) (c : ι → ℤ) (α : ι → singularCohomologyB ℤ X ℤ 1)
    (p : FundamentalGroup X x₀) :
    loopValue (∑ i ∈ s, c i • α i) p = ∑ i ∈ s, c i * loopValue (α i) p := by
  simp only [loopValue, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul]; rfl

/-- **The dual exists and is unique.**  If the fundamental group of the path-connected space `Y` is
finitely generated, every homomorphism `g` from the first cohomology of `Y` to that of `X` has
exactly one dual from the first homology of `X` modulo torsion to that of `Y`. -/
theorem existsUnique_isDualHom [PathConnectedSpace Y] [Group.FG (FundamentalGroup Y y₀)]
    (g : singularCohomologyB ℤ Y ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ X ℤ 1) :
    ∃! h : FreeFirstHomology X x₀ →+ FreeFirstHomology Y y₀, IsDualHom g h := by
  obtain ⟨_, _⟩ := free_finite_freeFirstHomology (X := Y) (x₀ := y₀)
  let b := Module.finBasis ℤ (FreeFirstHomology Y y₀)
  choose α hα using fun i => exists_loopValue_eq (y₀ := y₀) (b.coord i).toAddMonoidHom
  choose ψ hψ using exists_freeClass_apply_eq_loopValue x₀
  refine ⟨(∑ i, (ψ (g (α i))).toIntLinearMap.smulRight (b i)).toAddMonoidHom, ?_, ?_⟩
  · intro β p q hpq
    obtain ⟨φ, hφ⟩ := exists_freeClass_apply_eq_loopValue y₀ β
    have hβ : β = ∑ i, φ (b i) • α i := by
      refine eq_of_loopValue_eq (y₀ := y₀) fun q => ?_
      rw [loopValue_sum, ← hφ q]
      conv_lhs => rw [← b.sum_repr (freeClass (Additive.ofMul (Abelianization.of q)))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, hα, smul_eq_mul, mul_comm]
      rfl
    have hgβ : g β = ∑ i, φ (b i) • g (α i) := by
      conv_lhs => rw [hβ]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_zsmul g _ _
    rw [← hφ q, ← hpq, hgβ, loopValue_sum]
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.sum_apply, LinearMap.smulRight_apply,
      map_sum, map_zsmul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← hψ]
    rfl
  · intro h hh
    refine AddMonoidHom.ext fun a => b.ext_elem fun i => ?_
    obtain ⟨p, rfl⟩ := exists_freeClass_eq a
    obtain ⟨q, hq⟩ := exists_freeClass_eq (h (freeClass (Additive.ofMul (Abelianization.of p))))
    have h1 := hh (α i) p q hq.symm
    rw [hα, hq] at h1
    refine h1.symm.trans ?_
    rw [← hψ]
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.sum_apply, LinearMap.smulRight_apply,
      map_sum, map_zsmul, b.repr_self]
    simp [Finsupp.single_apply]

/-- For a closed connected topological manifold `Y` every homomorphism from its first cohomology to
that of a space `X` has exactly one dual. -/
theorem existsUnique_isDualHom_of_compact (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (y₀ : Y)
    (g : singularCohomologyB ℤ Y ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ X ℤ 1) :
    ∃! h : FreeFirstHomology X x₀ →+ FreeFirstHomology Y y₀, IsDualHom g h := by
  have : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have : Group.FG (FundamentalGroup Y y₀) := ChartedSpace.fundamentalGroup_fg E Y y₀
  exact existsUnique_isDualHom g

end Checks.FirstHomologyDual
