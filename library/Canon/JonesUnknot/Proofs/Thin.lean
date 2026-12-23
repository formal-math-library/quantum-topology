/-
The Jones polynomial detects the unknot among the knots with thin Khovanov homology.
-/
import Canon.JonesUnknot.Proofs.SimpleDiagrams
import Canon.Khovanov.UnknotDetection.Proofs.TildeBound
import Canon.Khovanov.UnknotDetection.Proofs.Reduction
import Canon.Lemmas.Khovanov.ReducedEuler

/-!
# The Jones polynomial and the unknot: thin Khovanov homology

The Jones polynomial is the graded Euler characteristic of reduced Khovanov homology.  If the
reduced Khovanov homology of a knot over two elements lies on one diagonal, nothing cancels in this
Euler characteristic, so for Jones polynomial `1` its dimension is one.  Khovanov homology detects
the unknot, so the knot is trivial.

This is a special case of `JonesUnknot.isotopic_unknot_of_jones_eq_one`, not a proof of it.

## Main results

* `FurtherProofs.JonesUnknot.isotopic_unknot_of_finrank_reducedHomology_le_one`
* `FurtherProofs.JonesUnknot.isotopic_unknot_of_jones_eq_one_of_isThin`
-/

open scoped Manifold DirectSum

namespace FurtherProofs.JonesUnknot

open Diagram LinkPoly LaurentPolynomial KhovanovB

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}

/-- **Reduced Khovanov homology over two elements detects the unknot.**  A knot of the 3-sphere is
trivial if its reduced Khovanov homology over two elements has dimension at most one. -/
theorem isotopic_unknot_of_finrank_reducedHomology_le_one (hP : P.IsDiagramOfSphere o K)
    (p : P.Edge) (h : Module.finrank (ZMod 2)
      (⨁ b : ℤ × ℤ, reducedHomology (ZMod 2) P o p b.1 b.2) ≤ 1) :
    K.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨D, o', p', n, G, hD, hG, hbound⟩ := FarTopology.KH.exists_tilde_bound K
  have hiso : ∀ b : ℤ × ℤ, Nonempty (reducedHomology (ZMod 2) P o p b.1 b.2 ≃ₗ[ZMod 2]
      reducedHomology (ZMod 2) D o' p' b.1 b.2) := fun b =>
    nonempty_reducedHomology_equiv_of_isDiagramOfSphere hP hD p p' b.1 b.2
  have hD1 := (DFinsupp.mapRange.linearEquiv fun b => (hiso b).some).finrank_eq.symm.le.trans h
  replace hbound := hbound.trans (Nat.mul_le_mul_left _ hD1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := hG.elim (fun h => h.exists_add_two) fun h => h.exists_add_two
  refine FarTopology.KH.isotopicB_unknot_of_finrank_hatHomology_le_one hG 0 ?_
  rcases hG with hG | hG <;> exact FarTopology.KH.finrank_hatHomology_le_of_tilde hG 0 hbound

/-- A graded space that is zero outside one degree is at most as large as that degree. -/
theorem finrank_directSum_le_one {ι F : Type*} [Field F] [DecidableEq ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)] [Module.Finite F (⨁ i, M i)]
    (h : ∃ i₀, Module.finrank F (M i₀) ≤ 1 ∧ ∀ i, i ≠ i₀ → Module.finrank F (M i) = 0) :
    Module.finrank F (⨁ i, M i) ≤ 1 := by
  obtain ⟨i₀, h1, h0⟩ := h
  have hfin : ∀ i, Module.Finite F (M i) := fun i =>
    Module.Finite.of_surjective (DirectSum.component F ι M i) fun x =>
      ⟨DirectSum.lof F ι M i x, DirectSum.component.lof_self F i x⟩
  have hinj : Function.Injective (DirectSum.component F ι M i₀) := by
    intro x y hxy
    refine DFinsupp.ext fun i => ?_
    by_cases hi : i = i₀
    · subst hi
      exact hxy
    · have : Subsingleton (M i) := Module.finrank_zero_iff.1 (h0 i hi)
      exact Subsingleton.elim _ _
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans h1

/-- **The Jones polynomial detects the unknot among the knots with thin Khovanov homology.**  Let
`K` be a knot of the 3-sphere with a diagram `(P', o')` and a marked arc `p` such that the reduced
Khovanov homology over two elements lies on one diagonal `j - 2 i = a`.  If the Jones polynomial of
`K`, computed from any diagram of `K`, is `1`, then `K` is the unknot. -/
theorem isotopic_unknot_of_jones_eq_one_of_isThin (hP : P.IsDiagramOfSphere o K)
    (hV : jones P o = 1) (hP' : P'.IsDiagramOfSphere o' K) (p : P'.Edge) {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a → Subsingleton (reducedHomology (ZMod 2) P' o' p i j)) :
    K.IsotopicB Knot.unknot.toSphere := by
  have hV' : jones P' o' = 1 :=
    (ConjectureProofs.JonesUnknot.jones_eq_of_isDiagramOfSphere hP' hP).trans hV
  refine isotopic_unknot_of_finrank_reducedHomology_le_one hP' p ?_
  obtain ⟨e⟩ := nonempty_directSum_reducedHomology_equiv_total p (ZMod 2) o'
  have : Module.Finite (ZMod 2) (⨁ b : ℤ × ℤ, reducedHomology (ZMod 2) P' o' p b.1 b.2) :=
    Module.Finite.equiv e.symm
  have hrank : ∀ i : ℤ, (Module.finrank (ZMod 2) (reducedHomology (ZMod 2) P' o' p i (2 * i + a))) =
      if 2 * i + a = 0 then 1 else 0 := by
    intro i
    have h1 := negOnePow_mul_finrank_reducedHomology p (ZMod 2) P'.isPlanar o' h i
    rw [hV', map_one, ← T_zero, T_apply] at h1
    have h2 := congrArg Int.natAbs h1
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
    have h3 : ((i.negOnePow : ℤˣ) : ℤ).natAbs = 1 := Int.units_natAbs _
    rw [h3, one_mul] at h2
    rw [h2]
    split_ifs <;> first | rfl | omega
  have hoff : ∀ i j : ℤ, j ≠ 2 * i + a →
      Module.finrank (ZMod 2) (reducedHomology (ZMod 2) P' o' p i j) = 0 := fun i j hj => by
    have := h i j (by omega)
    exact Module.finrank_zero_of_subsingleton
  refine finrank_directSum_le_one _ ⟨(-a / 2, 2 * (-a / 2) + a), ?_, fun b hb => ?_⟩
  · rw [hrank]
    split_ifs <;> omega
  · by_cases hj : b.2 = 2 * b.1 + a
    · rw [hj, hrank, if_neg]
      intro h0
      exact hb (Prod.ext (by simp only; omega) (by simp only; omega))
    · exact hoff _ _ hj

end FurtherProofs.JonesUnknot
