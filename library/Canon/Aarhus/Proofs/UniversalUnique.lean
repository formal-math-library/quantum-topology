import Canon.Aarhus.Proofs.Universal
import Canon.Bridge.Proofs.Export.FiniteType.MatchingBracketValue
import Canon.Export.FiniteType.YFiltrationLeSpanMatchingBracket.Proofs
import Canon.Lemmas.Checks.Proofs.FiniteTypeDegrees
import Canon.Lemmas.Jacobi.Vacuum.Glue
import Canon.Lemmas.FurtherNotions.MatchingClass

/-!
# The finite type invariants are the linear forms on the truncated Århus integral

The brackets of matched Y-graphs have any given leading terms, so the truncated values of the LMO
invariant on formal combinations of integral homology spheres fill the space of truncated series.
A linear form on this space is therefore determined by the invariant that it gives.

## Main results

* `Aarhus.Universality.exists_sub_map_mem_degreeGE`: every truncated series is a truncated value.
* `Aarhus.Universality.isFiniteTypeOfDegree_iff_of`: universality, with all linear forms and their
  uniqueness.
-/

open scoped Manifold

noncomputable section

namespace Aarhus.Universality

open Jacobi Manifold3

section Values

variable {Z : (HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ}
  (hZ : ∀ (M : BordismB.ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) (w : Space.Completed ℂ),
    LMO.IsValue M w → Space.Completed.baseChange (algebraMap ℚ ℂ)
      (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = w)

include hZ

/-- The LMO invariant of an element of the step `2 n + 1` of the filtration by Y-graphs has no term
of degree `n` or less. -/
theorem map_mem_degreeGE_succ {n : ℕ} {x : HomologySphereClass →₀ ℚ}
    (hx : x ∈ yFiltration ℚ (2 * n + 1)) :
    Z x ∈ GradedCompletion.degreeGE (Space.degreePart ℚ) (n + 1) := by
  have hn : 2 * n / 2 + 1 = n + 1 := by omega
  have hfin := ((LMO.omegaSeries_universal_proved).2.2 Z hZ (2 * n)).1
  rw [hn] at hfin
  have h : (GradedCompletion.degreeGE (Space.degreePart ℚ) (n + 1)).mkQ (Z x) = 0 :=
    (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => (hfin f).2 hx
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h

/-- The LMO invariant of an element of the step `2 n` of the filtration by Y-graphs has no term of
degree less than `n`. -/
theorem map_mem_degreeGE {n : ℕ} {x : HomologySphereClass →₀ ℚ}
    (hx : x ∈ yFiltration ℚ (2 * n)) :
    Z x ∈ GradedCompletion.degreeGE (Space.degreePart ℚ) n := by
  rcases n with - | n
  · exact GradedCompletion.mem_degreeGE.2 fun d hd => absurd hd (Nat.not_lt_zero d)
  · exact map_mem_degreeGE_succ hZ (Manifold3.antitone_yFiltration ℚ (by omega) hx)

/-- Every combination of trivalent graphs of degree `n` is the leading term of the LMO invariant of
an element of the step `2 n` of the filtration by Y-graphs. -/
theorem exists_component_map_eq {n : ℕ} {a : Space ℚ Empty} (ha : a ∈ Space.degreePart ℚ n) :
    ∃ x ∈ yFiltration ℚ (2 * n),
      GradedCompletion.component (Space.degreePart ℚ) n (Z x) = a := by
  have hvan : yFiltration ℚ (2 * n + 1) ≤
      LinearMap.ker (GradedCompletion.component (Space.degreePart ℚ) n ∘ₗ Z) := fun x hx =>
    GradedCompletion.mem_degreeGE.1 (map_mem_degreeGE_succ hZ hx) n n.lt_succ_self
  suffices h : Space.degreePart ℚ n ≤ (yFiltration ℚ (2 * n)).map
      (GradedCompletion.component (Space.degreePart ℚ) n ∘ₗ Z) from h ha
  refine Submodule.span_le.2 ?_
  rintro - ⟨D, rfl⟩
  have hτ : Function.Involutive D.slotPair := Vacuum.slotPair_slotPair D
  have hne : ∀ s, D.slotPair s ≠ s := Vacuum.slotPair_ne D
  obtain ⟨hex, hmem, -⟩ := Export.yFiltration_eq_span_matchingBrackets_proved (2 * n)
  obtain ⟨x, hx⟩ := hex D.slotPair hτ hne
  refine ⟨x, hmem _ x hx, ?_⟩
  rw [LinearMap.comp_apply, Export.component_map_isMatchingBracket hZ hvan hτ hne hx,
    FurtherNotions.SmallGraphs.matchingClass_eq_cls ℚ hτ hne (Vacuum.pair_inl D), Diagram.cls_fin]

/-- **Every truncated series is a truncated value of the LMO invariant** on a formal combination of
integral homology spheres. -/
theorem exists_sub_map_mem_degreeGE (n : ℕ) (z : Space.Completed ℚ) :
    ∃ x, z - Z x ∈ GradedCompletion.degreeGE (Space.degreePart ℚ) n := by
  induction n with
  | zero => exact ⟨0, GradedCompletion.mem_degreeGE.2 fun d hd => absurd hd (Nat.not_lt_zero d)⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy, hyn⟩ := exists_component_map_eq hZ ((z - Z x).2 n)
    refine ⟨x + y, GradedCompletion.mem_degreeGE.2 fun d hd => ?_⟩
    rw [map_add, ← sub_sub, map_sub, sub_eq_zero]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | rfl
    · rw [GradedCompletion.mem_degreeGE.1 hx d hd,
        GradedCompletion.mem_degreeGE.1 (map_mem_degreeGE hZ hy) d hd]
    · exact hyn.symm

end Values

/-- **Universality of the Århus integral, given its agreement with the LMO invariant**: the
invariants of degree at most `d`, for the filtration by algebraically split links, are the linear
forms on the integral truncated after the degree `d / 3`, and different linear forms give different
invariants.

Route: `Aarhus.integral_universal_of` and the finite type of the LMO invariant
(`LMO.omegaSeries_universal_proved`) give the linear forms; they are unique because brackets of
matched Y-graphs have any given leading terms (`Export.component_map_isMatchingBracket`). -/
theorem isFiniteTypeOfDegree_iff_of
    (h : ∀ M : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier →
        ∀ z w : Space.Completed ℂ, IsValue M z → LMO.IsValue M w → ∀ n : ℕ,
          GradedCompletion.component _ n z =
            (firstHomologyOrder M.carrier : ℂ)⁻¹ ^ n • GradedCompletion.component _ n w)
    (Z : (HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ)
    (hZ : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
      IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
        (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z)
    (d : ℕ) (v : (HomologySphereClass →₀ ℚ) →ₗ[ℚ] ℚ) :
    IsFiniteTypeOfDegree (asFiltration ℚ) d v ↔
      ∃! φ : (Space.Completed ℚ ⧸
          GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 3 + 1)) →ₗ[ℚ] ℚ,
        v = φ ∘ₗ (GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 3 + 1)).mkQ ∘ₗ Z := by
  obtain ⟨hexA, -, huniv⟩ := integral_universal_of h
  have hZ' : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) (w : Space.Completed ℂ),
      LMO.IsValue M w → Space.Completed.baseChange (algebraMap ℚ ℂ)
        (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = w := fun M hM w hw => by
    obtain ⟨z, hz⟩ := hexA M hM
    obtain ⟨hr, h1⟩ := isRationalHomologySphere_and_firstHomologyOrder_eq_one hM
    rw [hZ M hM z hz]
    refine GradedCompletion.ext fun n => ?_
    rw [h M hr z w hz hw n, h1, Nat.cast_one, inv_one, one_pow, one_smul]
  constructor
  · intro hv
    obtain ⟨φ, hφ⟩ := huniv Z hZ d v hv
    refine ⟨φ, hφ, fun φ' hφ' => LinearMap.ext fun y => ?_⟩
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x, hx⟩ := exists_sub_map_mem_degreeGE hZ' (d / 3 + 1) z
    rw [Submodule.mkQ_apply, (Submodule.Quotient.eq _).2 hx]
    exact (LinearMap.congr_fun hφ' x).symm.trans (LinearMap.congr_fun hφ x)
  · rintro ⟨φ, rfl, -⟩
    have hn : 2 * (d / 3) / 2 + 1 = d / 3 + 1 := by omega
    have hfin := ((LMO.omegaSeries_universal_proved).2.2 Z hZ' (2 * (d / 3))).1
    rw [hn] at hfin
    have has := (Checks.FiniteTypeDegrees.isFiniteTypeOfDegree_asFiltration_iff (d / 3) _
      (Nat.mod_lt d three_pos)).2 (hfin φ)
    rwa [Nat.div_add_mod] at has

end Aarhus.Universality
