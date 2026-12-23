/-
The continuation map of the minus complex is a filtered homotopy equivalence.
-/
import Canon.Lemmas.FloerAnalysis.ALG.MinusCriterion
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.CONT.PositiveOrder
import Canon.Lemmas.FloerAnalysis.HS.Triangular
import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.ChainMap

/-!
# Continuation gives equivalent minus complexes

Let points over the classes of index zero give the chain map of
`MinusContinuation.map_comp_differential`, let their classes have non-negative domains, zero only
from a generator to itself, and let every generator have an odd number of points to itself in
classes that avoid the basepoint.  In an admissible diagram the map at `U = 0` is then unipotent
for the order by non-negative domains, so it is an equivalence of the filtered complexes; and
where both squares are multiples of the generators the multiples agree (Ozsváth and Szabó, p.48).

## Main results

* `FloerAnalysis.MinusContinuation.coeff_zero_map_self`: the diagonal.
* `FloerAnalysis.MinusContinuation.scalar_eq`: the multiples in the two squares agree.
* `FloerAnalysis.MinusContinuation.filteredHomotopyEquivalent`: the equivalence.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.MinusContinuation

variable {P : DoublyPointed} {T : Type*} {N : ∀ x y : P.D.Generator, Cls x y → Set T}

/-- Avoiding the basepoints of the diagram is multiplicity zero at the one basepoint. -/
theorem isWFree_iff_mult {x y : P.D.Generator} (φ : Cls x y) :
    IsWFree (range ∘ P.D.lower) (range ∘ P.D.upper) P.D.w φ ↔ ∀ n, Mult φ n ↔ n = 0 := by
  refine ⟨fun h => h P.m, fun h i n => ?_⟩
  obtain rfl : i = P.m := Fin.ext (by have := i.isLt; have := P.m.isLt; have := P.k_eq_one; omega)
  exact h n

/-- The constant term of the image of a generator at itself is one, when it has an odd number of
points to itself in classes of index zero that avoid the basepoint. -/
theorem coeff_zero_map_self (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (hdiag : ∀ x : P.D.Generator, (Nat.card (Σ φ : {φ : Cls x x //
      IsWFree (range ∘ P.D.lower) (range ∘ P.D.upper) P.D.w φ ∧ Idx φ 0}, N x x φ.1) : ZMod 2) = 1)
    (x : P.D.Generator) : MvPolynomial.coeff 0 (map N (Finsupp.single x 1) x) = 1 := by
  rw [coeff_map hfin, ← hdiag x]
  congr 1
  refine Nat.card_congr (Equiv.sigmaCongrLeft' (Equiv.subtypeEquivRight fun φ => ?_))
  rw [isWFree_iff_mult, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero]
  exact and_comm

/-- **The multiples agree.**  When both squares send every generator to a multiple of itself,
the two multiples at a generator are equal. -/
theorem scalar_eq {J J' : P.Path}
    (hcomm : P.differential J' ∘ₗ map N = map N ∘ₗ P.differential J)
    (hdiag : ∀ x, MvPolynomial.coeff 0 (map N (Finsupp.single x 1) x) = 1)
    {u u' : P.D.Generator → MvPolynomial (Fin 1) (ZMod 2)}
    (hu : ∀ x, P.differential J (P.differential J (Finsupp.single x 1)) = Finsupp.single x (u x))
    (hu' : ∀ x, P.differential J' (P.differential J' (Finsupp.single x 1)) =
      Finsupp.single x (u' x))
    (x : P.D.Generator) : u x = u' x :=
  have := P.D.finite_generator
  have := Fintype.ofFinite P.D.Generator
  scalar_eq_of_commute (P.differential J) (P.differential J') (map N) u u' hcomm.symm hu hu'
    fun h => by simpa [h] using hdiag x

/-- **The equivalence.**  In an admissible diagram the continuation map is a filtered homotopy
equivalence of the complexes of the two paths for gradings that change along classes as the
index and the multiplicities say. -/
theorem filteredHomotopyEquivalent {J J' : P.Path} (hD : P.D.IsAdmissible)
    {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin 1 → ℚ}
    (hM : ∀ (x y : P.D.Generator) (φ : Cls x y) (μ n : ℤ), Idx φ μ → Mult φ n →
      M x - M y = μ - 2 * n)
    (hA : ∀ (x y : P.D.Generator) (φ : Cls x y) (n m : ℤ), Mult φ n →
      IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) P.z φ m →
      A x 0 - A y 0 = (m : ℚ) - n)
    (h : Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) (P.differential J))
    (h' : Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) (P.differential J'))
    (hz : P.z ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (hnn : ∀ (x y : P.D.Generator) (φ : Cls x y), (N x y φ).Nonempty →
      ∃ f, IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ f ∧
        ∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), 0 ≤ f p)
    (hzero : ∀ (x y : P.D.Generator) (φ : Cls x y) (f : P.D.Surface → ℤ),
      (N x y φ).Nonempty → IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), f p = 0) → y = x)
    (hdiag : ∀ x, MvPolynomial.coeff 0 (map N (Finsupp.single x 1) x) = 1)
    (hcomm : P.differential J' ∘ₗ map N = map N ∘ₗ P.differential J) :
    FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) (P.differential J) (maslovPiece M) (alexanderLevel id A)
      (P.differential J') := by
  classical
  have := P.D.finite_generator
  have := Fintype.ofFinite P.D.Generator
  have hpoint : ∀ {x y : P.D.Generator} {k : Fin 1 →₀ ℕ},
      k ∈ (map N (Finsupp.single x 1) y).support → Nonempty (Points N k x y) := by
    intro x y k hk
    rw [MvPolynomial.mem_support_iff, coeff_map hfin] at hk
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hk
  have hMx : ∀ x y, ∀ k ∈ (map N (Finsupp.single x 1) y).support,
      M y - 2 * ∑ i, (k i : ℤ) = M x + 0 := fun x y k hk => by
    obtain ⟨⟨φ, h0, hk⟩, -⟩ := hpoint hk
    have := hM x y φ 0 (k 0) h0 ((hk _).2 rfl)
    rw [Fin.sum_univ_one]
    omega
  have hAx : ∀ x y, ∀ k ∈ (map N (Finsupp.single x 1) y).support, ∀ j,
      A y j - ∑ i ∈ Finset.univ.filter (fun i => id i = j), (k i : ℚ) ≤ A x j := by
    intro x y k hk j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain ⟨⟨φ, h0, hk⟩, u⟩ := hpoint hk
    obtain ⟨f, hf, hf0⟩ := hnn x y φ ⟨u, u.2⟩
    have := hA x y φ (k 0) (f P.z) ((hk _).2 rfl) ((hf _ hz _).2 rfl)
    have h1 : (0 : ℚ) ≤ f P.z := Int.cast_nonneg (hf0 _ hz)
    simp only [id_eq, Finset.sum_filter, Fin.sum_univ_one, if_true, Int.cast_natCast] at this ⊢
    linarith
  obtain ⟨w, hw⟩ := PointedDiagram.exists_weight_lt_of_nonneg_domain hD fun x φ f hφ hf =>
    ⟨f, by
      simpa using P.D.isPeriodicDomain_sub_const hf (c := 0) fun m =>
        ((hf _ (P.D.w_notMem m) 0).1 ((hφ m 0).2 rfl)).symm, fun p _ => rfl⟩
  have hentry : ∀ x y, constantPart (map N) (Finsupp.single x 1) y =
      MvPolynomial.coeff 0 (map N (Finsupp.single x 1) y) := fun x y => by
    rw [constantPart_single]
    rfl
  set F := HS.sameLevel A A (constantPart (map N))
  have hlow : ∀ x y, x ≠ y → F (Finsupp.single x 1) y ≠ 0 → w y < w x := by
    intro x y hne hF
    have h0 := (HS.of_projEntries_ne_zero hF).2
    rw [hentry, coeff_map hfin] at h0
    obtain ⟨⟨φ, hφ0, hk⟩, u⟩ := Counts.nonempty_of_natCard_ne_zero h0
    obtain ⟨f, hf, hf0⟩ := hnn x y φ ⟨u, u.2⟩
    refine hw x y φ f ((isWFree_iff_mult φ).2 fun n => ?_) hf hf0 ?_
    · simpa using hk n
    · by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      exact hne (hzero x y φ f ⟨u, u.2⟩ hf hc).symm
  have hbij : Function.Bijective F := by
    refine HS.bijective_of_acyclic (Equiv.refl P.D.Generator) F (fun x => ?_) fun x hx => ?_
    · rw [Equiv.refl_apply, HS.projEntries_apply, if_pos rfl, hentry, hdiag]
    · have key : ∀ {a b}, Relation.TransGen
          (fun x y => x ≠ y ∧ F (Finsupp.single x 1) ((Equiv.refl _) y) ≠ 0) a b → w b < w a := by
        intro a b hab
        induction hab with
        | single hab => exact hlow _ _ hab.1 hab.2
        | tail _ hbc ih => exact (hlow _ _ hbc.1 hbc.2).trans ih
      exact lt_irrefl _ (key hx)
  refine FilteredHomotopyEquivalent.of_sameLevel_bijective h h' (map N)
    (fun e c hc => by simpa using MinusCriterion.map_mem_maslovPiece hMx hc)
    (fun s c hc => MinusCriterion.map_mem_alexanderLevel hAx hc) hcomm.symm ?_
  set hF := sameLevel_constantPart_comm h.d_mem_level h'.d_mem_level
    (fun s c hc => MinusCriterion.map_mem_alexanderLevel hAx hc) hcomm.symm
  exact (homologyEquivOfEquiv (LinearEquiv.ofBijective F hbij) hF).bijective

end FloerAnalysis.MinusContinuation

end
