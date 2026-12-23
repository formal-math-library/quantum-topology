import Canon.Braid.Arnold.Statements
import Canon.Lemmas.Braid.Arnold.Cohomology
import Canon.Lemmas.ConfigurationSpace.ConfigurationBetti
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The cohomology of the configuration space of the plane: proofs

Arnold's presentation of the integral cohomology ring and the freeness of its groups.
-/

open AlgebraicTopology DirectSum

namespace Braid

/-- The classes of pairs are symmetric and Arnold's algebra is the cohomology ring.

Route: by induction on the number of points, the space of `n + 1` points being the complement of
`n` disjoint sections in the product with the plane; removing one section after another by
Mayer–Vietoris gives the basis over `n` points
(`AlgebraicTopology.AvoidSections.bijective_avoidSum`,
`ConfigurationSpace.bijective_addPoint`).  The three-term relation is pulled back from the plane
without `0` and `1`, which has no cohomology in degree two
(`AlgebraicTopology.directionClass_three_term`), and the relations show that Arnold's algebra is
spanned over that of `n` points by the same basis (`ConfigurationSpace.mem_range_comb`,
`Braid.ArnoldAlgebra.bijective_toCohomology`, `Braid.ArnoldAlgebra.map_span_gen_pow_le`), so the
degrees correspond (`Braid.ArnoldAlgebra.map_span_gen_pow`).
Departure: the differential forms of the source are not used, the classes are singular ones; nor is
the spectral sequence of the bundle of Fadell and Neuwirth that forgets a point. -/
theorem arnoldAlgebra_equiv_cohomologyRing_proved (n : ℕ) (hn : 1 ≤ n) :
    (∀ i j : Fin n, arnoldClass i j = arnoldClass j i) ∧
      DirectSum.IsInternal (ArnoldAlgebra.grading n) ∧
      ∃ Φ : GradedRingHom (ArnoldAlgebra.grading n)
          (singularCohomologyRing.grading ℤ (TopCat.configurationSpace (Fin n) ℂ)),
        (∀ i j : Fin n, i ≠ j → Φ (ArnoldAlgebra.gen i j) =
          DirectSum.of (fun d => singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ d) 1
            (arnoldClass i j)) ∧
        Φ.IsIsomorphism := by
  have _ := hn
  refine ⟨fun i j => ?_, ArnoldAlgebra.isInternal_span_gen_pow n,
    { toRingHom := (ArnoldAlgebra.toCohomology n).toRingHom
      map_mem := fun {d x} hx => ArnoldAlgebra.map_span_gen_pow_le d ⟨x, hx, rfl⟩ },
    fun i j _ => ?_, ?_⟩
  · rw [arnoldClass_eq_pairClass, arnoldClass_eq_pairClass]
    exact ConfigurationSpace.pairClass_comm ℤ n i j
  · rw [arnoldClass_eq_pairClass]
    exact ArnoldAlgebra.toCohomology_gen i j
  · have hb := ArnoldAlgebra.bijective_toCohomology n
    let e := RingEquiv.ofBijective (ArnoldAlgebra.toCohomology n).toRingHom hb
    refine ⟨{ toRingHom := e.symm.toRingHom, map_mem := fun {d y} hy => ?_ },
      e.symm_apply_apply, e.apply_symm_apply⟩
    obtain ⟨a, ha, rfl⟩ := (SetLike.ext_iff.1 (ArnoldAlgebra.map_span_gen_pow d) y).2 hy
    show e.symm (e a) ∈ ArnoldAlgebra.grading n d
    rw [e.symm_apply_apply]
    exact ha

/-- Every integral cohomology group of the ordered configurations of the plane is free.

Route: as Arnold, by induction on the number of points.  Departure: the theorem of Fadell and
Neuwirth, that forgetting a point is a bundle with a section and trivial monodromy, and the spectral
sequence of this bundle are not used.  In their place disjoint sections are removed one after
another (`AlgebraicTopology.AvoidSections.bijective_avoidSum`), which gives a basis over the
cohomology for one point less (`ConfigurationSpace.bijective_addPointDegree`,
`ConfigurationSpace.free_finite_cohomology`); a free module over `ℤ` has no element of finite
order. -/
theorem free_cohomology_configurationSpace_proved (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    Module.Free ℤ (singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ k) ∧
      ∀ x : singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ k, x ≠ 0 →
        ¬ IsOfFinAddOrder x := by
  have _ := hn
  have h : Module.Free ℤ (singularCohomologyB ℤ (ConfigurationSpace.Tuples n) ℤ k) :=
    (ConfigurationSpace.free_finite_cohomology ℤ n k).1
  refine ⟨h, ?_⟩
  have key : ∀ x : singularCohomologyB ℤ (ConfigurationSpace.Tuples n) ℤ k,
      x ≠ 0 → ¬ IsOfFinAddOrder x := by
    intro x hx hfin
    obtain ⟨m, hm, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hfin
    let b := Module.Free.chooseBasis ℤ (singularCohomologyB ℤ (ConfigurationSpace.Tuples n) ℤ k)
    refine hx (b.repr.injective (Finsupp.ext fun i => ?_))
    have hi := DFunLike.congr_fun (congrArg b.repr hm0) i
    simp only [map_nsmul, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul,
      Pi.smul_apply] at hi ⊢
    rcases smul_eq_zero.1 hi with h0 | h0
    · omega
    · exact h0
  exact key

end Braid
