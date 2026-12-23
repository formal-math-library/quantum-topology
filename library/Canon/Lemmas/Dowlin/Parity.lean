/-
The total dimensions of reduced Khovanov homology and of hat grid homology of a knot are odd.
-/
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Dowlin.Reduction
import Canon.Lemmas.Grid.EulerCharacteristicHat
import Canon.Lemmas.Khovanov.ReducedEuler
import Canon.Lemmas.LinkPoly.ConwayParity
import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.LinkPoly.JonesSkein

/-!
# Parity of the total dimensions

For a knot, the graded Euler characteristic of reduced Khovanov homology is the Jones polynomial
and that of hat grid homology is the Alexander polynomial.  Both polynomials take an odd value at
one, so both total dimensions are odd, and their sum is even.

## Main results

* `KnotFloer.finrank_directSum_reducedHomology_cast_eq_one`: reduced Khovanov homology.
* `KnotFloer.finrank_directSum_gridHomology_cast_eq_one`: hat grid homology.
* `KnotFloer.even_finrank_add_finrank`: the parity needed for the spectral sequence.
-/

open scoped Manifold DirectSum
open LaurentPolynomial

namespace KnotFloer

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Evaluation of a Laurent polynomial at one, modulo two, sends a monomial to its coefficient. -/
theorem eval₂_one_single (a r : ℤ) :
    eval₂ (Int.castRingHom (ZMod 2)) 1 (AddMonoidAlgebra.single a r : ℤ[T;T⁻¹]) =
      (r : ZMod 2) := by
  rw [show (AddMonoidAlgebra.single a r : ℤ[T;T⁻¹]) = C r * T a from
    LaurentPolynomial.single_eq_C_mul_T r a, eval₂_C_mul_T]
  simp

/-- A finite Euler characteristic at one modulo two is the total dimension. -/
theorem eval₂_one_finsum (M : ℤ × ℤ → Type) [∀ b, AddCommGroup (M b)] [∀ b, Module ℚ (M b)]
    [Module.Finite ℚ (⨁ b, M b)] :
    eval₂ (Int.castRingHom (ZMod 2)) 1
        (∑ᶠ b : ℤ × ℤ, (AddMonoidAlgebra.single b.2
          ((b.1.negOnePow : ℤ) * (Module.finrank ℚ (M b) : ℤ)) : ℤ[T;T⁻¹])) =
      (Module.finrank ℚ (⨁ b, M b) : ZMod 2) := by
  have := SyntheticSpectralSequence.finite_summand ℚ M
  obtain ⟨t, ht⟩ := SyntheticSpectralSequence.exists_finset_subsingleton ℚ M
  have h0 : ∀ b, b ∉ t → Module.finrank ℚ (M b) = 0 := fun b hb =>
    haveI := ht b hb
    Module.finrank_zero_of_subsingleton
  rw [Module.finrank_directSum_of_subsingleton M t ht, Nat.cast_sum,
    finsum_eq_sum_of_support_subset _ (s := t) fun b hb => by
      by_contra hbt
      exact hb (by simp only [h0 b (by simpa using hbt), Nat.cast_zero, mul_zero,
        AddMonoidAlgebra.single_zero]),
    map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_one_single, Int.cast_mul, Int.cast_natCast,
    show ((b.1.negOnePow : ℤ) : ZMod 2) = 1 from
      Grid.intCast_units_eq_one_of_two_eq_zero (by decide) _, one_mul]

/-- The total reduced Khovanov homology of a diagram of a knot is odd-dimensional. -/
theorem finrank_directSum_reducedHomology_cast_eq_one {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) (p : D.Edge) :
    (Module.finrank ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) : ZMod 2) =
      1 := by
  have := finite_directSum_reducedHomology o p
  rw [← eval₂_one_finsum fun hq : ℤ × ℤ => KhovanovB.reducedHomology ℚ D o p hq.1 hq.2]
  have key := KhovanovB.finsum_negOnePow_finrank_reducedHomology_eq_jones p ℚ hD.isPlanar o
  have hmono : ∀ b : ℤ × ℤ, (AddMonoidAlgebra.single b.2 ((b.1.negOnePow : ℤ) *
      (Module.finrank ℚ (KhovanovB.reducedHomology ℚ D o p b.1 b.2) : ℤ)) : ℤ[T;T⁻¹]) =
      ((b.1.negOnePow : ℤ) *
        (Module.finrank ℚ (KhovanovB.reducedHomology ℚ D o p b.1 b.2) : ℤ)) • T b.2 := fun b => by
    rw [LaurentPolynomial.single_eq_C_mul_T, zsmul_eq_mul, eq_intCast C]
  simp only [hmono]
  rw [key, ← RingHom.comp_apply, LinkPoly.jones, LinkPoly.map_jonesAt,
    Subsingleton.elim (Units.map _ _) 1,
    LinkPoly.jonesAt_one D o (by rw [hD.numComponents_eq]; exact Nat.one_pos), hD.numComponents_eq]
  simp

/-- The total hat grid homology of a grid diagram of a knot is odd-dimensional. -/
theorem finrank_directSum_gridHomology_cast_eq_one {n : ℕ} {G : Grid.Diagram n}
    (hG : G.Presents K) (S : Grid.SignAssignment n) (c : Fin n) :
    (Module.finrank ℚ
        (⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) : ZMod 2) = 1 := by
  have := GridConcordance.finite_directSum_gridHomology hG S c
  rw [← eval₂_one_finsum fun MA : ℤ × ℤ => G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)]
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  obtain ⟨ε, hε⟩ := G.exists_mapDomain_gradedEulerChar_eq_symmetrizedAlexander K hG c D o hD ℚ
    (S.isSignFunction ℚ)
  let φ : ℤ[T;T⁻¹] →+* ZMod 2 := eval₂ (Int.castRingHom (ZMod 2)) 1
  have hdouble : φ.comp (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))) = φ :=
    AddMonoidAlgebra.ringHom_ext (fun r => RingHom.congr_fun (Subsingleton.elim
      ((φ.comp (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ)))).comp C)
      (φ.comp C)) r) fun a => by
        change φ (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single a 1)) = _
        rw [AddMonoidAlgebra.mapDomain_single]
        exact (eval₂_one_single _ _).trans (eval₂_one_single _ _).symm
  change φ (Module.gradedEulerChar ℚ fun d s : ℤ =>
    G.gridHomology ℚ S.sign {c} d fun _ => (s : ℚ)) = 1
  rw [← hdouble, RingHom.comp_apply]
  change φ (AddMonoidAlgebra.mapDomain (fun s : ℤ => 2 * s) _) = 1
  rw [hε, zsmul_eq_mul, map_mul, map_intCast,
    Grid.intCast_units_eq_one_of_two_eq_zero (by decide) ε, one_mul]
  have h1 := LinkPoly.eval₂_one_symmetrizedAlexander_of_numComponents_eq_one D o
    hD.numComponents_eq
  have hφ : φ = (Int.castRingHom (ZMod 2)).comp (eval₂ (RingHom.id ℤ) 1) :=
    AddMonoidAlgebra.ringHom_ext (fun r => RingHom.congr_fun (Subsingleton.elim (φ.comp C)
      (((Int.castRingHom (ZMod 2)).comp (eval₂ (RingHom.id ℤ) 1)).comp C)) r) fun a => by
        change φ (T a) = ((eval₂ (RingHom.id ℤ) 1 (T a) : ℤ) : ZMod 2)
        simp [φ]
  rw [hφ, RingHom.comp_apply, h1, map_one]

/-- The total dimensions of the reduced Khovanov homology of one knot and of the hat grid homology
of another have an even sum. -/
theorem even_finrank_add_finrank {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) (p : D.Edge) {n : ℕ} {G : Grid.Diagram n}
    (hG : G.Presents K') (S : Grid.SignAssignment n) (c : Fin n) :
    Even (Module.finrank ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) +
      Module.finrank ℚ (⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ))) := by
  rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_add,
    finrank_directSum_reducedHomology_cast_eq_one hD p,
    finrank_directSum_gridHomology_cast_eq_one hG S c]
  decide

end KnotFloer
