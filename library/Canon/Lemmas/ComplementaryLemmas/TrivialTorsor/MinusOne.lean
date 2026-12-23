/-
The symmetries of the trivial torsor of degree at least `-1` for a reduction.
-/
import Canon.Lemmas.ComplementaryLemmas.Coefficients
import Canon.Lemmas.ComplementaryLemmas.TrivialTorsor.Symmetries
import Canon.RepresentationTheory.GeometricLanglands.Oper.Basic

/-!
# The filtration of the Atiyah algebroid of the trivial torsor

Let `B` be a closed subgroup of `G = Spec H`, with Lie algebras `𝔟` and `𝔤`.  The symmetries of the
trivial `G`-torsor over `Spec A` that preserve the trivial reduction to `B` are the sums of a vector
field on `Spec A` and an element of `A ⊗ 𝔟`.  Those whose brackets with `[𝔟, 𝔟]` preserve it are the
sums of a vector field and an element `x` of `A ⊗ 𝔤` with `[x, [𝔟, 𝔟]]` in `A ⊗ 𝔟`.

## Main results

* `ComplementaryLemmas.TrivialTorsor.field_mem_reductionModule_iff`,
  `ComplementaryLemmas.TrivialTorsor.mem_borelModule_iff`,
  `ComplementaryLemmas.TrivialTorsor.field_mem_minusOneModule_iff`: the three modules of symmetries.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplementaryLemmas.Coefficients

namespace ComplementaryLemmas.TrivialTorsor

section Modules

variable {k A H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing H] [HopfAlgebra k H]
  [Module.FaithfullyFlat k H]

theorem field_mem_atiyahModule (v : (A ⊗[k] PointDerivation k H) × Derivation k A A) :
    field v ∈ atiyahModule (torsor k A H) :=
  (symmetry ⟨v.1, v.2⟩).2

variable [Module.Free k A] [Algebra.FiniteType k H]

theorem exists_field_eq {D : Derivation k (A ⊗[k] H) (A ⊗[k] H)}
    (hD : D ∈ atiyahModule (torsor k A H)) : ∃ x d, field (x, d) = D := by
  obtain ⟨v, hv⟩ := bijective_symmetry.2 ⟨D, hD⟩
  exact ⟨v.left, v.right, congrArg Subtype.val hv⟩

theorem field_injective : Function.Injective (field (k := k) (A := A) (H := H)) := fun v w h ↦ by
  have := bijective_symmetry.1 (Subtype.ext h : symmetry ⟨v.1, v.2⟩ = symmetry ⟨w.1, w.2⟩)
  exact Prod.ext (congrArg LieAlgebra.SemiDirectSum.left this)
    (congrArg LieAlgebra.SemiDirectSum.right this)

variable {HB : Type*} [CommRing HB] [HopfAlgebra k HB] [Module.FaithfullyFlat k HB]
  {π : H →ₐc[k] HB} (hπ : Function.Surjective π)

/-- The Lie algebra of a closed subgroup. -/
abbrev subgroupLie (π : H →ₐc[k] HB) : Submodule k (PointDerivation k H) :=
  LinearMap.range (PointDerivation.map π).toLinearMap

theorem field_mem_reductionModule_iff {x : A ⊗[k] PointDerivation k H} {d : Derivation k A A} :
    field (x, d) ∈ reductionModule (torsor k A H) (RingHom.ker (reduction A π hπ).q) ↔
      x ∈ (subgroupLie π).baseChange A := by
  rw [mem_baseChange_range_iff]
  refine Iff.trans ?_ (symmetry_mem_borelSymmetries_iff hπ (v := ⟨x, d⟩))
  exact and_iff_right (field_mem_atiyahModule (x, d))

theorem mem_borelModule_iff {D : Derivation k (A ⊗[k] H) (A ⊗[k] H)} :
    D ∈ borelModule (torsor k A H) (RingHom.ker (reduction A π hπ).q) ↔
      ∃ x ∈ (subgroupLie π).baseChange A, field (x, 0) = D := by
  constructor
  · intro hD
    obtain ⟨x, d, rfl⟩ := exists_field_eq hD.1.1
    refine ⟨x, (field_mem_reductionModule_iff hπ).1 hD.1, ?_⟩
    congr 2
    refine Derivation.ext fun a ↦ ?_
    have h := congrArg (augment k A H) ((field_algebraMap x d a).symm.trans (hD.2 a))
    rw [AlgHom.commutes, map_zero] at h
    exact h.symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(field_mem_reductionModule_iff hπ).2 hx, fun a ↦ ?_⟩
    rw [field_algebraMap, Derivation.zero_apply, map_zero]

theorem field_mem_minusOneModule_iff {x : A ⊗[k] PointDerivation k H} {d : Derivation k A A} :
    field (x, d) ∈ minusOneModule (torsor k A H) (RingHom.ker (reduction A π hπ).q) ↔
      ∀ y ∈ (subgroupLie π).baseChange A, ∀ z ∈ (subgroupLie π).baseChange A,
        ⁅x, ⁅y, z⁆⁆ ∈ (subgroupLie π).baseChange A := by
  have key (y z : A ⊗[k] PointDerivation k H) (hyz : ⁅y, z⁆ ∈ (subgroupLie π).baseChange A) :
      ⁅field (x, d), ⁅field (y, 0), field (z, 0)⁆⁆ ∈
          reductionModule (torsor k A H) (RingHom.ker (reduction A π hπ).q) ↔
        ⁅x, ⁅y, z⁆⁆ ∈ (subgroupLie π).baseChange A := by
    have h0 : Lie.Derivation.ofDerivation (PointDerivation k H) (0 : Derivation k A A) = 0 :=
      map_zero _
    rw [lie_field, lie_field, field_mem_reductionModule_iff, lie_self, h0, LieDerivation.zero_apply,
      LieDerivation.zero_apply, LieDerivation.zero_apply, add_zero, sub_zero, sub_zero]
    exact Submodule.add_mem_iff_left _ (ofDerivation_mem_baseChange d hyz)
  have hlie {y z : A ⊗[k] PointDerivation k H} (hy : y ∈ (subgroupLie π).baseChange A)
      (hz : z ∈ (subgroupLie π).baseChange A) : ⁅y, z⁆ ∈ (subgroupLie π).baseChange A :=
    lie_mem_baseChange (by
      rintro _ ⟨ξ, rfl⟩ _ ⟨η, rfl⟩
      exact ⟨⁅ξ, η⁆, LieHom.map_lie _ ξ η⟩) hy hz
  constructor
  · intro h y hy z hz
    exact (key y z (hlie hy hz)).1 (h.2 _ ((mem_borelModule_iff hπ).2 ⟨y, hy, rfl⟩) _
      ((mem_borelModule_iff hπ).2 ⟨z, hz, rfl⟩))
  · intro h
    refine ⟨field_mem_atiyahModule _, fun b hb c hc ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := (mem_borelModule_iff hπ).1 hb
    obtain ⟨z, hz, rfl⟩ := (mem_borelModule_iff hπ).1 hc
    exact (key y z (hlie hy hz)).2 (h y hy z hz)

end Modules

end ComplementaryLemmas.TrivialTorsor
