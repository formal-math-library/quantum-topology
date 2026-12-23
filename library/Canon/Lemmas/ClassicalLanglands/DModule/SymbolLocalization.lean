import Canon.ClassicalLanglands.DModule.CotangentBundle
import Canon.Lemmas.ClassicalLanglands.DModule.OperatorLocalization
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Symbols on basic open subsets

For a smooth scheme in characteristic zero and a function `g` on an affine open `U`, restriction
`gr D_X(U) → gr D_X(D(g))` inverts the symbol of `g`, so the chart over `D(g)` is the open part of
the chart over `U` lying over `D(g)`.

## Main results

* `ClassicalLanglands.isLocalization_restrictSymbols`.
* `ClassicalLanglands.isOpenEmbedding_comap_restrictSymbols_basicOpen`,
  `ClassicalLanglands.range_comap_restrictSymbols_basicOpen`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing

section Graded

variable {D A : Type u} [Ring D] [Ring A] {F : ℕ → AddSubgroup D} (hF : IsCommutatorFiltration F)
  (ψ : A →+* D) (hψ : ∀ a, ψ a ∈ F 0)

theorem gradedClass_congr {p q : ℕ} (hpq : p = q) {P Q : D} (hP : P ∈ F p) (hQ : Q ∈ F q)
    (h : P = Q) : gradedClass hF P hP = gradedClass hF Q hQ := by
  subst hpq h
  rfl

theorem gradedDegreeZero_mul_gradedClass (a : A) {p : ℕ} {P : D} (hP : P ∈ F p) :
    gradedDegreeZero hF ψ hψ a * gradedClass hF P hP =
      gradedClass hF (ψ a * P) (by simpa using hF.mul_mem (hψ a) hP) := by
  have h0 : gradedDegreeZero hF ψ hψ a = gradedClass hF (ψ a) (hψ a) :=
    congrArg (Ideal.Quotient.mk _) (Subtype.ext (Polynomial.monomial_zero_left (a := ψ a)).symm)
  rw [h0, gradedClass_mul]
  exact gradedClass_congr hF (Nat.zero_add p) _ _ rfl

theorem gradedClass_eq_zero {p : ℕ} {P : D} (hP : P ∈ F p) (h : P ∈ belowDegree F p) :
    gradedClass hF P hP = 0 :=
  (gradedClass_eq_of_sub_mem _ hP (zero_mem _) (by rwa [sub_zero])).trans (gradedClass_zero _ p)

end Graded

section Ring

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U V : X.left.Opens}

variable (X U) in
/-- The ring structure of `gr D_X(U)`, as a shortcut for instance search. -/
@[implicit_reducible]
def symbolRingCommRing : CommRing (SymbolRing X U) :=
  inferInstance

attribute [local instance] symbolRingCommRing

theorem functionSymbol_mul_principalSymbol (a : Γ(X.left, U)) {p : ℕ}
    {P : differentialOperatorsOn X U} (hP : P ∈ orderFiltration X U p) :
    functionSymbol X U a * principalSymbol P hP =
      principalSymbol (mulOn X U a * P) (mulOn_mul_mem_orderFiltration a hP) :=
  gradedDegreeZero_mul_gradedClass _ (mulOn X U) (fun a => mulOn_mem_orderFiltration a) a hP

theorem restrictSymbols_functionSymbol (h : V ≤ U) (a : Γ(X.left, U)) :
    restrictSymbols X h (functionSymbol X U a) =
      functionSymbol X V (restrictSections X h a) :=
  (RingHom.congr_fun (functionSymbol_restrict X h) a).symm

/-- A point of the chart over an affine open lies over `D(g)` when the symbol of `g` does not
vanish at it. -/
theorem cotangentChartBase_mem_basicOpen (U : X.left.affineOpens) (g : Γ(X.left, U.1))
    (p : PrimeSpectrum (SymbolRing X U.1)) :
    cotangentChartBase X U p ∈ X.left.basicOpen g ↔
      p ∈ PrimeSpectrum.basicOpen (functionSymbol X U.1 g) := by
  exact Set.ext_iff.1 (congrArg SetLike.coe (U.2.fromSpec_preimage_basicOpen g))
    (PrimeSpectrum.comap (functionSymbol X U.1) p)

end Ring

attribute [local instance] symbolRingCommRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens}

/-- A symbol on `D(g)` becomes the restriction of one on `U` after multiplying by a power of the
symbol of `g`. -/
theorem exists_restrictSymbols_eq_pow_mul (hU : IsAffineOpen U) (g : Γ(X.left, U))
    (y : SymbolRing X (X.left.basicOpen g)) :
    ∃ (N : ℕ) (x : SymbolRing X U), restrictSymbols X (X.left.basicOpen_le g) x =
      functionSymbol X _ (restrictSections X (X.left.basicOpen_le g) g) ^ N * y := by
  let g' := restrictSections X (X.left.basicOpen_le g) g
  have hmap : restrictSymbols X (X.left.basicOpen_le g) (functionSymbol X U g) =
      functionSymbol X _ g' :=
    restrictSymbols_functionSymbol _ g
  obtain ⟨s, Q, hQ, rfl⟩ := exists_sum_gradedClass_eq _ y
  choose N P hP hPQ using fun a => exists_restrictOperators_eq_pow_mul hU g (hQ a)
  refine ⟨s.sup N,
    ∑ a ∈ s, functionSymbol X U g ^ (s.sup N - N a) * principalSymbol (P a) (hP a), ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e : restrictSymbols X (X.left.basicOpen_le g) (principalSymbol (P a) (hP a)) =
      functionSymbol X _ g' ^ N a * principalSymbol (Q a) (hQ a) := by
    rw [restrictSymbols_principalSymbol, ← map_pow, functionSymbol_mul_principalSymbol]
    exact principalSymbol_congr rfl _ _ (hPQ a)
  rw [map_mul, map_pow, hmap, e, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup ha)]
  rfl

/-- A symbol vanishing on `D(g)` is killed by a power of the symbol of `g`. -/
theorem exists_pow_mul_eq_zero (hU : IsAffineOpen U) (g : Γ(X.left, U)) (z : SymbolRing X U)
    (hz : restrictSymbols X (X.left.basicOpen_le g) z = 0) :
    ∃ N : ℕ, functionSymbol X U g ^ N * z = 0 := by
  obtain ⟨s, P, hP, rfl⟩ := exists_sum_gradedClass_eq _ z
  rw [map_sum] at hz
  have h' : ∑ a ∈ s, gradedClass (orderFiltration_isCommutatorFiltration (X := X)
      (U := X.left.basicOpen g)) (restrictOperators X (X.left.basicOpen_le g) (P a))
        (restrictOperators_mem_orderFiltration X _ (hP a)) = 0 :=
    (Finset.sum_congr rfl fun a _ => (restrictSymbols_principalSymbol _ (hP a)).symm).trans hz
  choose! N hN using fun a (ha : a ∈ s) => exists_pow_mul_mem_belowDegree hU g
    (coeff_mem_belowDegree_of_sum_gradedClass_eq_zero _ _ h' ha)
  refine ⟨s.sup N, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  have h0 : functionSymbol X U (g ^ N a) * principalSymbol (P a) (hP a) = 0 :=
    (functionSymbol_mul_principalSymbol _ (hP a)).trans (gradedClass_eq_zero _ _ (hN a ha))
  rw [(functionSymbol X U).map_pow] at h0
  rw [← Nat.sub_add_cancel (Finset.le_sup (f := N) ha), pow_add, mul_assoc]
  exact mul_eq_zero_of_right _ h0

/-- Restriction to a basic open inverts the symbol of the function. -/
theorem isLocalization_restrictSymbols (hU : IsAffineOpen U) (g : Γ(X.left, U)) :
    letI := (restrictSymbols X (X.left.basicOpen_le g)).toAlgebra
    IsLocalization.Away (functionSymbol X U g) (SymbolRing X (X.left.basicOpen g)) := by
  let := (restrictSymbols X (X.left.basicOpen_le g)).toAlgebra
  refine (isLocalization_iff _ _).2 ⟨?_, fun y => ?_, fun {x x'} h => ?_⟩
  · rintro ⟨_, N, rfl⟩
    have h := ((X.left.toRingedSpace.isUnit_res_basicOpen g).map (functionSymbol X _)).pow N
    exact Eq.mpr (congrArg IsUnit ((map_pow _ _ _).trans
      (congrArg (· ^ N) (restrictSymbols_functionSymbol _ g)))) h
  · obtain ⟨N, x, e⟩ := exists_restrictSymbols_eq_pow_mul hU g y
    refine ⟨⟨x, ⟨_, N, rfl⟩⟩, Eq.trans ?_ e.symm⟩
    rw [mul_comm, ← restrictSymbols_functionSymbol]
    exact congrArg (· * y) (map_pow _ _ _)
  · obtain ⟨N, e⟩ := exists_pow_mul_eq_zero hU g (x - x') (by
      rw [map_sub]
      exact sub_eq_zero.2 h)
    exact ⟨⟨_, N, rfl⟩, sub_eq_zero.1 ((mul_sub _ _ _).symm.trans e)⟩

/-- The chart over a basic open is open in the chart over the affine open. -/
theorem isOpenEmbedding_comap_restrictSymbols_basicOpen (hU : IsAffineOpen U)
    (g : Γ(X.left, U)) :
    Topology.IsOpenEmbedding (PrimeSpectrum.comap (restrictSymbols X (X.left.basicOpen_le g))) :=
  letI := (restrictSymbols X (X.left.basicOpen_le g)).toAlgebra
  haveI := isLocalization_restrictSymbols hU g
  PrimeSpectrum.localization_away_isOpenEmbedding (SymbolRing X (X.left.basicOpen g))
    (functionSymbol X U g)

/-- The chart over a basic open is the part where the symbol of the function does not vanish. -/
theorem range_comap_restrictSymbols_basicOpen (hU : IsAffineOpen U) (g : Γ(X.left, U)) :
    Set.range (PrimeSpectrum.comap (restrictSymbols X (X.left.basicOpen_le g))) =
      PrimeSpectrum.basicOpen (functionSymbol X U g) :=
  letI := (restrictSymbols X (X.left.basicOpen_le g)).toAlgebra
  haveI := isLocalization_restrictSymbols hU g
  PrimeSpectrum.localization_away_comap_range (SymbolRing X (X.left.basicOpen g))
    (functionSymbol X U g)

end ClassicalLanglands
