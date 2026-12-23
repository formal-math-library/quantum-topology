import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IAPositive
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reduction.Basis
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reduction.Models
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Face

/-!
# The duality from spanning and atomicity

The twelve clauses of the duality follow from four statements: on the `X`-space, a positive
multiple of every good Laurent polynomial is a combination of the canonical functions and in
every finite set of them each member is picked out by one coefficient in one chart; on the
charts of the ribbon graphs of the `A`-space, the same for the plain functions of the points
with given non-negative sums around the holes and the graded good functions of that degree.

## Main definitions

* `HasSpanX`, `HasAtomX`, `HasSpanA`, `HasAtomA`: the four statements.

## Main statements

* `extraction_canonicalA`, `extraction_canonicalX`, `duality_of_span_of_atom`.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- A positive multiple of every good Laurent polynomial of the `X`-space is a combination of the
canonical functions of the `A`-points. -/
def HasSpanX : Prop :=
  ∀ f ∈ goodLaurent (xAtlas Γ), ∃ N : ℕ, 0 < N ∧ ∃ c : ATropicalPoint Γ →₀ ℤ,
    Finsupp.linearCombination ℤ (canonicalA Γ) c = (N : FractionRing (MvPolynomial E ℤ)) * f

/-- In a finite set of `A`-points each is picked out by a coefficient of the canonical functions
in some chart. -/
def HasAtomX : Prop :=
  ∀ S : Finset (ATropicalPoint Γ), ∀ b ∈ S, ∃ (w : List E) (m : E → ℤ),
    (∀ P : LPoly E, evalLP (xAtlas Γ w) P = canonicalA Γ b → P.coeff m = 1) ∧
      ∀ a ∈ S, a ≠ b → ∀ P : LPoly E, evalLP (xAtlas Γ w) P = canonicalA Γ a → P.coeff m = 0

/-- A positive multiple of every good Laurent polynomial of degree `D` on the charts of the
ribbon graphs is a combination of the plain functions of the points with the sums `D` around the
holes. -/
def HasSpanA (D : Γ.Hole → ℤ) : Prop :=
  ∀ g ∈ goodLaurent (aAtlas Γ), IsGraded Γ D g → ∃ N : ℕ, 0 < N ∧ ∃ c : (E → ℤ) →₀ ℤ,
    (∀ x ∈ c.support, coordHoleSum Γ x = D) ∧
      Finsupp.linearCombination ℤ (plainCurve Γ) c = (N : FractionRing (MvPolynomial E ℤ)) * g

/-- In a finite set of points with the sums `D` around the holes each is picked out by a
coefficient of the plain functions in some chart. -/
def HasAtomA (D : Γ.Hole → ℤ) : Prop :=
  ∀ S : Finset (E → ℤ), (∀ x ∈ S, coordHoleSum Γ x = D) → ∀ b ∈ S, ∃ (w : List E) (m : E → ℤ),
    (∀ P : LPoly E, evalLP (aAtlas Γ w) P = plainCurve Γ b → P.coeff m = 1) ∧
      ∀ a ∈ S, a ≠ b → ∀ P : LPoly E, evalLP (aAtlas Γ w) P = plainCurve Γ a → P.coeff m = 0

section Reading

variable {K : Type*} [Field K]

open Classical in
/-- The coefficient at `m` of the Laurent polynomial of `f` in the coordinates `x`; zero if there
is none. -/
noncomputable def readCoeff (x : E → K) (m : E → ℤ) (f : K) : ℤ :=
  if h : ∃ P : LPoly E, evalLP x P = f then h.choose.coeff m else 0

omit [DecidableEq E] in
/-- The coefficient of a value at independent coordinates. -/
theorem readCoeff_evalLP {x : E → K} (hx : AlgebraicIndependent ℤ x) (m : E → ℤ) (P : LPoly E) :
    readCoeff x m (evalLP x P) = P.coeff m := by
  have h : ∃ Q : LPoly E, evalLP x Q = evalLP x P := ⟨P, rfl⟩
  rw [readCoeff, dif_pos h, evalLP_injective hx h.choose_spec]

end Reading

/-- The exponents of a homogeneous function have its degree. -/
theorem coeff_eq_zero_of_degree_ne {D : Γ.Hole → ℤ} {w : List E} {P : LPoly E}
    (hP : IsHomogeneous Γ D (evalLP (aAtlas Γ w) P)) {m : E → ℤ} (hm : chartDegree Γ w m ≠ D) :
    P.coeff m = 0 := by
  classical
  have h0 := sum_filter_degree_ne_eq_zero Γ w P D hP
  set s := P.coeff.support.filter (fun n => chartDegree Γ w n ≠ D) with hs
  have hQ : (∑ n ∈ s, AddMonoidAlgebra.single n (P.coeff n) : LPoly E) = 0 := by
    refine evalLP_injective (algebraicIndependent_aAtlas Γ w) ?_
    rw [evalLP_sum, evalLP_zero, ← h0]
    exact Finset.sum_congr rfl fun n _ => evalLP_single _ _ _
  by_contra hne
  have hc := congrArg (fun Q : LPoly E => Q.coeff m) hQ
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply, Finset.sum_ite_eq', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    at hc
  rw [if_pos (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, hm⟩)] at hc
  exact hne hc

/-- The field of rational functions has characteristic zero. -/
theorem charZero_ratFun (E : Type*) : CharZero (FractionRing (MvPolynomial E ℤ)) :=
  charZero_of_injective_ringHom
    (IsFractionRing.injective (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)))

/-- **Extraction data on the `X`-space.** -/
theorem extraction_canonicalA (hS : HasSpanX Γ) (hA : HasAtomX Γ) :
    Extraction (xAtlas Γ) (canonicalA Γ) (coefficient (canonicalA Γ)) := by
  have := charZero_ratFun E
  refine exists_extraction (fun l => IA.canonicalA_mem_goodPositive_xAtlas Γ l) hS
    fun S b hb => ?_
  obtain ⟨w, m, h1, h0⟩ := hA S b hb
  have hread : ∀ l, ∃ P : LPoly E, evalLP (xAtlas Γ w) P = canonicalA Γ l := fun l =>
    exists_evalLP_xAtlas Γ
      (mem_goodLaurent_of_mem_goodPositive (IA.canonicalA_mem_goodPositive_xAtlas Γ l)) w
  refine ⟨readCoeff (xAtlas Γ w) m, fun f hf g hg => ?_, fun f hf => ?_, ?_, fun a ha hab => ?_⟩
  · obtain ⟨P, rfl⟩ := exists_evalLP_xAtlas Γ hf w
    obtain ⟨Q, rfl⟩ := exists_evalLP_xAtlas Γ hg w
    have hx := algebraicIndependent_xAtlas Γ w
    rw [← evalLP_add, readCoeff_evalLP hx, readCoeff_evalLP hx, readCoeff_evalLP hx]
    rfl
  · obtain ⟨P, hP⟩ := exists_evalLP_xAtlas Γ (mem_goodLaurent_of_mem_goodPositive hf) w
    rw [← hP, readCoeff_evalLP (algebraicIndependent_xAtlas Γ w)]
    exact coeff_nonneg_xAtlas Γ hf hP m
  · obtain ⟨P, hP⟩ := hread b
    rw [← hP, readCoeff_evalLP (algebraicIndependent_xAtlas Γ w), h1 P hP]
  · obtain ⟨P, hP⟩ := hread a
    rw [← hP, readCoeff_evalLP (algebraicIndependent_xAtlas Γ w), h0 a ha hab P hP]

section ASpace

variable (hΓ : Γ.IsConnected)
  (hS : ∀ Δ : TrivalentRibbonGraph E, Δ.IsConnected → ∀ D : Δ.Hole → ℤ, (∀ q, 0 ≤ D q) →
    HasSpanA Δ D)
  (hA : ∀ Δ : TrivalentRibbonGraph E, Δ.IsConnected → ∀ D : Δ.Hole → ℤ, (∀ q, 0 ≤ D q) →
    HasAtomA Δ D)
include hΓ

include hS in
/-- A multiple of a graded good function is a combination of canonical functions. -/
theorem exists_multiple_of_graded {f : FractionRing (MvPolynomial E ℤ)} {D : Γ.Hole → ℤ}
    (hf : f ∈ goodLaurent (extendedAAtlas Γ)) (hD : IsGraded Γ D f) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : XTropicalPoint Γ →₀ ℤ,
      Finsupp.linearCombination ℤ (canonicalX Γ) c =
        (N : FractionRing (MvPolynomial E ℤ)) * f := by
  classical
  obtain ⟨hg, hgD⟩ := reduce_to_nonneg Γ hf hD
  set σ := negHoles Γ D
  set g := decorationInvolution Γ σ f
  have hg' := mem_goodLaurent_aAtlas_of_extended Γ hg
  obtain ⟨Δ, D', R, hΔ, hD', hat, hR, hpl, htr⟩ := exists_model Γ hΓ D
  obtain ⟨N, hN, c, hcs, hc⟩ :=
    hS Δ hΔ D' hD' g (by rw [hat]; exact hg') (htr g hg' hgD)
  refine ⟨N, hN, c.mapDomain fun y => XTropicalPoint.ofCoord (R.symm y), ?_⟩
  rw [Finsupp.linearCombination_mapDomain]
  have key : decorationInvolution Γ σ (Finsupp.linearCombination ℤ (plainCurve Δ) c) =
      Finsupp.linearCombination ℤ (canonicalX Γ ∘ fun y =>
        XTropicalPoint.ofCoord (R.symm y)) c := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun y hy => congrArg _ ?_
    have hy' : coordHoleSum Γ (R.symm y) = D :=
      (hR _).2 (by rw [Equiv.apply_symm_apply]; exact hcs y hy)
    rw [Function.comp_apply, canonicalX_eq_plainCurve]
    refine congrArg₂ (fun s z => decorationInvolution Γ s z) ?_ ?_
    · rw [show (XTropicalPoint.ofCoord (R.symm y) : XTropicalPoint Γ).holeSum = D from hy']
    · rw [← hpl]
      exact congrArg _ (R.apply_symm_apply y).symm
  rw [← key, hc, map_mul, map_natCast, decorationInvolution_invol]

include hS in
/-- A positive multiple of every good function of the extended atlas is a combination of the
canonical functions of the `X`-points. -/
theorem exists_multiple {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodLaurent (extendedAAtlas Γ)) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : XTropicalPoint Γ →₀ ℤ,
      Finsupp.linearCombination ℤ (canonicalX Γ) c =
        (N : FractionRing (MvPolynomial E ℤ)) * f := by
  classical
  obtain ⟨c, hc, rfl⟩ := exists_decomposition_laurent_extended Γ hf
  rw [Finsupp.sum]
  induction c.support using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, by simp⟩
  | insert D s hD ih =>
    obtain ⟨N, hN, a, ha⟩ := exists_multiple_of_graded Γ hΓ hS (hc D).1 (hc D).2
    obtain ⟨M, hM, b, hb⟩ := ih
    refine ⟨N * M, Nat.mul_pos hN hM, (M : ℤ) • a + (N : ℤ) • b, ?_⟩
    rw [map_add, map_smul, map_smul, ha, hb, Finset.sum_insert hD, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring

include hA in
/-- In a finite set of `X`-points each is picked out by a functional. -/
theorem hasDuals_canonicalX : HasDuals (extendedAAtlas Γ) (canonicalX Γ) := by
  classical
  intro S b hb
  set D := b.holeSum with hDdef
  obtain ⟨Δ, D', R, hΔ, hD', hat, hR, hpl, -⟩ := exists_model Γ hΓ D
  set S' := (S.filter fun a => a.holeSum = D).image fun a => R a.coord with hS'
  have hS'D : ∀ y ∈ S', coordHoleSum Δ y = D' := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact (hR _).1 ((coordHoleSum_coord Γ a).trans (Finset.mem_filter.1 ha).2)
  obtain ⟨w, m, h1, h0⟩ := hA Δ hΔ D' hD' S' hS'D (R b.coord)
    (Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, rfl⟩, rfl⟩)
  rw [hat] at h1 h0
  have hx := algebraicIndependent_aAtlas Γ w
  set σ := negHoles Γ D
  have hgood : ∀ f ∈ goodLaurent (extendedAAtlas Γ),
      ∃ P : LPoly E, evalLP (aAtlas Γ w) P = decorationInvolution Γ σ f := fun f hf =>
    exists_evalLP_aAtlas Γ ((mem_goodLaurent_extendedAAtlas Γ).1 hf σ) w
  have hmem : ∀ l, canonicalX Γ l ∈ goodLaurent (extendedAAtlas Γ) := fun l =>
    mem_goodLaurent_of_mem_goodPositive (IXFlip.canonicalX_mem_goodPositive_extended Γ l)
  have hsame : ∀ a : XTropicalPoint Γ, a.holeSum = D →
      decorationInvolution Γ σ (canonicalX Γ a) = plainCurve Δ (R a.coord) := fun a ha => by
    rw [canonicalX_eq_plainCurve, ha, decorationInvolution_invol, hpl]
  have hdeg : chartDegree Γ w m = fun p => |D p| := by
    obtain ⟨P, hP⟩ := hgood _ (hmem b)
    by_contra hne
    have hh : IsHomogeneous Γ (fun p => |D p|) (evalLP (aAtlas Γ w) P) := by
      rw [hP, hsame b rfl, hpl, plainCurve, IXFlip.ofCoord_coord]
      exact (isGraded_curveValue b).homogeneous
    have h := coeff_eq_zero_of_degree_ne Γ hh hne
    rw [h1 P (hP.trans (hsame b rfl))] at h
    exact one_ne_zero h
  refine ⟨fun f => readCoeff (aAtlas Γ w) m (decorationInvolution Γ σ f), fun f hf g hg => ?_,
    fun f hf => ?_, ?_, fun a ha hab => ?_⟩
  · obtain ⟨P, hP⟩ := hgood f hf
    obtain ⟨Q, hQ⟩ := hgood g hg
    simp only
    rw [map_add, ← hP, ← hQ, ← evalLP_add, readCoeff_evalLP hx, readCoeff_evalLP hx,
      readCoeff_evalLP hx]
    rfl
  · obtain ⟨P, hP⟩ := hgood f (mem_goodLaurent_of_mem_goodPositive hf)
    simp only
    rw [← hP, readCoeff_evalLP hx]
    exact coeff_nonneg_aAtlas Γ ((mem_goodPositive_extendedAAtlas Γ).1 hf σ) hP m
  · obtain ⟨P, hP⟩ := hgood _ (hmem b)
    simp only
    rw [← hP, readCoeff_evalLP hx, h1 P (hP.trans (hsame b rfl))]
  · obtain ⟨P, hP⟩ := hgood _ (hmem a)
    simp only
    rw [← hP, readCoeff_evalLP hx]
    by_cases haD : a.holeSum = D
    · refine h0 (R a.coord) (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, haD⟩, rfl⟩)
        (fun e => hab ?_) P (hP.trans (hsame a haD))
      rw [← IXFlip.ofCoord_coord Γ a, R.injective e, IXFlip.ofCoord_coord]
    · refine coeff_eq_zero_of_degree_ne Γ (D := reflect Γ σ a.holeSum) (w := w) ?_ ?_
      · rw [hP]
        exact ((isGraded_canonicalX a).decorationInvolution Γ σ).homogeneous
      · rw [hdeg, ← reflect_negHoles]
        intro e
        refine haD ?_
        rw [← reflect_reflect Γ σ a.holeSum, ← e, reflect_reflect]

include hS hA in
/-- **Extraction data on the extended `A`-space.** -/
theorem extraction_canonicalX :
    Extraction (extendedAAtlas Γ) (canonicalX Γ) (coefficient (canonicalX Γ)) := by
  have := charZero_ratFun E
  exact exists_extraction (IXFlip.canonicalX_mem_goodPositive_extended Γ)
    (fun f hf => exists_multiple Γ hΓ hS hf) (hasDuals_canonicalX Γ hΓ hA)

end ASpace

/-- **The duality from spanning and atomicity.** -/
theorem duality_of_span_of_atom (hΓ : Γ.IsConnected) (hSX : HasSpanX Γ) (hAX : HasAtomX Γ)
    (hSA : ∀ Δ : TrivalentRibbonGraph E, Δ.IsConnected → ∀ D : Δ.Hole → ℤ, (∀ q, 0 ≤ D q) →
      HasSpanA Δ D)
    (hAA : ∀ Δ : TrivalentRibbonGraph E, Δ.IsConnected → ∀ D : Δ.Hole → ℤ, (∀ q, 0 ≤ D q) →
      HasAtomA Δ D) :
    Set.BijOn (Finsupp.linearCombination ℕ (canonicalA Γ)) Set.univ (goodPositive (xAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℕ (canonicalX Γ)) Set.univ
      (goodPositive (extendedAAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℤ (canonicalA Γ)) Set.univ (goodLaurent (xAtlas Γ)) ∧
    Set.BijOn (Finsupp.linearCombination ℤ (canonicalX Γ)) Set.univ
      (goodLaurent (extendedAAtlas Γ)) ∧
    Set.BijOn (canonicalA Γ) Set.univ (extremal (xAtlas Γ)) ∧
    Set.BijOn (canonicalX Γ) Set.univ (extremal (extendedAAtlas Γ)) ∧
    (∀ f ∈ goodLaurent (xAtlas Γ),
      ∃! c : ATropicalPoint Γ →₀ ℤ, Finsupp.linearCombination ℤ (canonicalA Γ) c = f) ∧
    (∀ f ∈ goodLaurent (extendedAAtlas Γ),
      ∃! c : XTropicalPoint Γ →₀ ℤ, Finsupp.linearCombination ℤ (canonicalX Γ) c = f) ∧
    (∀ c : ATropicalPoint Γ →₀ ℤ,
      Finsupp.linearCombination ℤ (canonicalA Γ) c ∈ goodPositive (xAtlas Γ) → ∀ l, 0 ≤ c l) ∧
    (∀ c : XTropicalPoint Γ →₀ ℤ,
      Finsupp.linearCombination ℤ (canonicalX Γ) c ∈ goodPositive (extendedAAtlas Γ) →
        ∀ l, 0 ≤ c l) ∧
    (∀ l l' : ATropicalPoint Γ, l ≠ l' →
      canonicalA Γ l - canonicalA Γ l' ∉ goodPositive (xAtlas Γ)) ∧
    ∀ l l' : XTropicalPoint Γ, l ≠ l' →
      canonicalX Γ l - canonicalX Γ l' ∉ goodPositive (extendedAAtlas Γ) :=
  duality_clauses Γ (extraction_canonicalA Γ hSX hAX) (extraction_canonicalX Γ hΓ hSA hAA)

end ConjectureProofs.FGDuality
