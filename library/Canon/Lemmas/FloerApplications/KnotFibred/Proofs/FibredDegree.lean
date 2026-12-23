/-
Lemmas only: the genus of a fibred knot is the degree of its Alexander polynomial and carries
grid homology.
-/
import Canon.Lemmas.GridConcordance.EulerCharacteristic.Sign
import Canon.Lemmas.LaurentPolynomial.BreadthMul
import Canon.Lemmas.LaurentPolynomial.FreeOrder
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.TwistedAlexander.Detection.KnotFibre

/-!
# The degree of the Alexander polynomial of a fibred knot

The commutator subgroup of the group of a fibred knot is the group of a surface of the genus `g`
with one boundary circle, so the Alexander module is free abelian of rank `2 g` and its order has
breadth `2 g`.  By symmetry the normalised polynomial has a coefficient at `g`, and as the Euler
characteristic of grid homology is this polynomial, grid homology does not vanish in Alexander
grading `g`.

## Main results

* `FarFloer.FibredDetection.coeff_eq_zero_of_subsingleton`: vanishing groups, vanishing
  coefficient.
* `FarFloer.FibredDetection.coeff_genus_ne_zero_of_isFibred`: the degree.
* `FarFloer.FibredDetection.exists_nontrivial_gridHomology_genus_of_isFibred`: the group.
-/

open Metric Module
open scoped Manifold LaurentPolynomial

noncomputable section

namespace FarFloer.FibredDetection

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A grading with vanishing hat groups has coefficient zero in the Alexander polynomial. -/
theorem coeff_eq_zero_of_subsingleton {n : ℕ} {G : Grid.Diagram n} (hG : G.Presents K) (i : Fin n)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (k : Type) [CommRing k] [IsDomain k] [IsNoetherianRing k] {S : Grid.EmptyRectB n → ℤˣ}
    (hS : Grid.IsSignFunction k S) {j : ℤ}
    (h : ∀ d, Subsingleton (G.gridHomology k S {i} d fun _ => (j : ℚ))) :
    Δ.coeff j = 0 := by
  classical
  set H : ℤ → ℤ → ModuleCat k :=
    fun d s => G.gridHomology k S {i} d fun _ => (s : ℚ)
  have hF := GridConcordance.finite_setOf_finrank_gridHomology_ne_zero hG i k hS
  have hchi := GridConcordance.gradedEulerChar_gridHomology_eq_normalizedAlexander hG i hΔ k hS
  set f : ℤ × ℤ → ℤ[T;T⁻¹] := fun p => AddMonoidAlgebra.single p.2
    ((p.1.negOnePow : ℤ) * (finrank k (H p.1 p.2) : ℤ)) with hf
  have hsup : (Function.support f).Finite :=
    hF.subset (Module.support_gradedEulerChar_term_subset fun d s => H d s)
  let φ : ℤ[T;T⁻¹] →+ ℤ :=
    (Finsupp.applyAddHom j).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hval : φ (∑ᶠ p, f p) = Δ.coeff j := congrArg φ hchi
  rw [← hval, φ.map_finsum hsup]
  refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
  change (f p).coeff j = 0
  by_cases hs : p.2 = j
  · obtain ⟨d, s⟩ := p
    obtain rfl : s = j := hs
    have : Subsingleton (H d s) := h d
    simp [hf, Module.finrank_zero_of_subsingleton]
  · simp only [hf, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hs)]

/-- **The genus of a fibred knot is the degree of its Alexander polynomial.** -/
theorem coeff_genus_ne_zero_of_isFibred (hK : Knot.IsFibred K) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    Δ.coeff (Knot.genus K : ℤ) ≠ 0 := by
  obtain ⟨⟨-, x, φ, hφ, hker, hord⟩, hinv, heval⟩ := hΔ
  obtain ⟨S, _, s, hS, ⟨e⟩⟩ := hK.exists_isOfType_mulEquiv_commutator x
  have := hS.connectedSpace
  obtain ⟨r, ⟨a⟩, hr, -⟩ := hS.exists_addEquiv_abelianization s
  let b : (Fin r → ℤ) ≃+ Alexander.Module φ hφ :=
    a.symm.trans (MulEquiv.toAdditive
      ((e.trans (MulEquiv.subgroupCongr hker.symm)).abelianizationCongr))
  have : Module.Free ℤ (Alexander.Module φ hφ) := Module.Free.of_equiv b.toIntLinearEquiv
  have : Module.Finite ℤ (Alexander.Module φ hφ) := Module.Finite.equiv b.toIntLinearEquiv
  obtain ⟨Δ', hΔ', -, hb⟩ :=
    TwistedAlexanderB.exists_isOrderB_isMonic_breadth_of_free (Alexander.Module φ hφ)
  rw [LaurentPolynomial.breadth_congr_of_associated (hΔ'.associated hord),
    ← b.toIntLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin] at hb
  have hne : Δ ≠ 0 := by
    rintro rfl
    simp at heval
  obtain ⟨m, M, -, hm, hM, hsupp, hbr⟩ := LaurentPolynomial.exists_extremes_breadth hne
  rw [hbr] at hb
  have hsym : ∀ p : ℤ, Δ.coeff (-p) = Δ.coeff p := fun p => by
    conv_rhs => rw [← hinv]
    rw [LaurentPolynomial.invert_apply]
  have hm' := hsupp (-m) (by rwa [hsym])
  have hM' := hsupp (-M) (by rwa [hsym])
  have hb' : (M - m).toNat = r := by exact_mod_cast hb
  have hr' := hr one_pos
  obtain rfl : M = (Knot.genus K : ℤ) := by omega
  exact hM

/-- **Grid homology of a fibred knot does not vanish at the genus**, over the integers and with
the signs of any assignment. -/
theorem exists_nontrivial_gridHomology_genus_of_isFibred (hK : Knot.IsFibred K) {n : ℕ}
    {G : Grid.Diagram n} (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n) :
    ∃ d, Nontrivial (G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℤ) : ℚ)) := by
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  by_contra h
  simp only [not_exists, not_nontrivial_iff_subsingleton] at h
  exact coeff_genus_ne_zero_of_isFibred hK hΔ
    (coeff_eq_zero_of_subsingleton hG i hΔ ℤ (S.isSignFunction ℤ) h)

end FarFloer.FibredDetection

end
