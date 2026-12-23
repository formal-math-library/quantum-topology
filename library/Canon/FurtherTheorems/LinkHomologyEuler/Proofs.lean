/-
The sl(n) link homology of Khovanov and Rozansky is finite-dimensional and an invariant, and its
graded Euler characteristic is the quantum sl(n) link polynomial: proof.
-/
import Canon.Lemmas.FurtherTheorems.KhovanovRozansky.EulerCharacteristic
import Canon.FurtherTheorems.LinkHomologyEuler.Statements

/-!
# The graded Euler characteristic of `sl(n)` link homology: proof

* `FurtherTheorems.LinkHomologyEuler.coeff_gradedEulerChar`: the coefficients of the graded Euler
  characteristic of a family of modules, almost all of which are zero.
* `FurtherTheorems.LinkHomologyEuler.linkHomology_eulerCharacteristic_proved`: the homology `Hₙ(D)` is
  finite-dimensional, it depends only on the link, and its graded Euler characteristic is the
  quantum `sl(n)` link polynomial.
-/

open scoped DirectSum Manifold

namespace FurtherTheorems.LinkHomologyEuler

open KhovanovRozansky

/-- If almost all modules `H i j` are zero, then the coefficient of `q ^ j` in the graded Euler
characteristic is the alternating sum of the ranks of the `H i j` over `i`. -/
theorem coeff_gradedEulerChar {k : Type*} [Semiring k] [Nontrivial k] [StrongRankCondition k]
    {H : ℤ → ℤ → Type*} [∀ i j, AddCommMonoid (H i j)] [∀ i j, Module k (H i j)]
    {S : Finset (ℤ × ℤ)} (hS : ∀ i j, (i, j) ∉ S → Subsingleton (H i j)) (j : ℤ) :
    (Module.gradedEulerChar k H).coeff j =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (H i j) : ℤ) := by
  classical
  have h0 : ∀ i j, (i, j) ∉ S → (i.negOnePow : ℤ) * (Module.finrank k (H i j) : ℤ) = 0 := by
    intro i j hij
    have := hS i j hij
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  unfold Module.gradedEulerChar
  rw [finsum_eq_sum_of_support_subset (s := S.image Prod.fst ×ˢ insert j (S.image Prod.snd)) _
      fun p hp => ?_,
    finsum_eq_sum_of_support_subset (s := S.image Prod.fst) _ fun i hi => ?_, Finset.sum_product]
  · simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_insert_self, if_true]
  · by_contra hiS
    exact hi (h0 i j fun hij => hiS (Finset.mem_coe.2 (Finset.mem_image_of_mem Prod.fst hij)))
  · by_contra hpS
    refine hp ?_
    dsimp only
    rw [h0 p.1 p.2 fun h => hpS (Finset.mem_coe.2 (Finset.mem_product.2
      ⟨Finset.mem_image_of_mem Prod.fst h, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem Prod.snd h)⟩)), AddMonoidAlgebra.single_zero]

/-- **The `sl(n)` link homology categorifies the quantum `sl(n)` link polynomial**, proved.

Route: as in the source, the spaces are finite-dimensional because the complex is built from
finitely many graphs with finite-dimensional cohomology
(`FurtherTheorems.KREuler.finite_directSum_linkHomology`), and they depend only on the link by the
invariance of the complex under Reidemeister moves, the source's Theorem 2
(`FurtherTheorems.KREuler.nonempty_linkHomology_linearEquiv`).  Departure: the source reads the Euler
characteristic off the construction, since the cohomology of the graphs lifts the relations between
their values; here it is known for closures of braids, where the complex is compared with Soergel
bimodules, and every diagram is joined to such a closure by Reidemeister moves
(`Checks.KhovanovRozansky.exists_eulerCharacteristic_linkHomology`).  The uniqueness of the HOMFLY
polynomial identifies the result with `Pₙ`
(`FurtherTheorems.KREuler.finsum_negOnePow_finrank_eq_coeff_invert`). -/
theorem linkHomology_eulerCharacteristic_proved (n : ℕ) (hn : 0 < n) :
    (∀ {k : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L →
      FiniteDimensional ℚ (⨁ p : ℤ × ℤ, linkHomology n D o p.1 p.2) ∧
      ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOf o' L → ∀ i j : ℤ,
        Nonempty (linkHomology n D' o' i j ≃ₗ[ℚ] linkHomology n D o i j)) ∧
    ∀ {k : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k.succ)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L →
      Module.gradedEulerChar ℚ (fun i j : ℤ => linkHomology n D o i j) =
        LaurentPolynomial.invert (Homfly.quantumLinkPolynomial n L.toSphere) := by
  refine ⟨fun L D o hD => ⟨KREuler.finite_directSum_linkHomology n D o, fun D' o' hD' i j =>
    KREuler.nonempty_linkHomology_linearEquiv n hD' hD (Knot.Link.IsotopicB.refl L) i j⟩,
    fun L D o hD => ?_⟩
  obtain ⟨S, hS⟩ := KREuler.exists_finset_subsingleton_linkHomology n D o
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  rw [coeff_gradedEulerChar hS]
  exact KREuler.finsum_negOnePow_finrank_eq_coeff_invert hn hD.toSphere j

end FurtherTheorems.LinkHomologyEuler
