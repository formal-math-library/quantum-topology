/-
The continuation map of the link minus complex is a filtered homotopy equivalence.
-/
import Canon.Lemmas.FloerAnalysis.ALG.MinusCriterion
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.CONT.PositiveOrder
import Canon.Lemmas.FloerAnalysis.HS.Triangular
import Canon.Lemmas.FloerAnalysis.LINK.Continuation.ChainMap

/-!
# Continuation gives equivalent link minus complexes

Let points over the classes of index zero give a chain map, let their classes have non-negative
domains, zero only from a generator to itself, and let every generator have an odd number of
points to itself in classes that avoid the basepoints.  In an admissible diagram the map at
`U = 0` is unipotent for the order by non-negative domains, so it is an equivalence of the
filtered complexes; and where both squares are multiples of the generators the multiples agree.

## Main results

* `FloerAnalysis.Link.Continuation.coeff_zero_map_self`: the diagonal.
* `FloerAnalysis.Link.Continuation.scalar_eq`: the multiples in the two squares agree.
* `FloerAnalysis.Link.Continuation.filteredHomotopyEquivalent`: the equivalence.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.Link.Continuation

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k} {T : Type*}
  {N : ∀ x y : P.D.Generator, Cls x y → Set T}

/-- Avoiding the basepoints of the diagram is having the exponent zero. -/
theorem isWFree_iff_hasExponent_zero {x y : P.D.Generator} (φ : Cls x y) :
    IsWFree (range ∘ P.D.lower) (range ∘ P.D.upper) P.D.w φ ↔ HasExponent φ 0 := by
  refine ⟨fun h i n => ?_, fun h m n => ?_⟩
  · obtain ⟨m, hm⟩ := P.range_w ▸ mem_range_self i
    simpa [Mult, ← hm] using h m n
  · obtain ⟨i, hi⟩ : P.D.w m ∈ range P.w := P.range_w ▸ mem_range_self m
    simpa [← hi] using h i n

/-- The constant term of the image of a generator at itself is one, when it has an odd number of
points to itself in classes of index zero that avoid the basepoints. -/
theorem coeff_zero_map_self (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (hdiag : ∀ x : P.D.Generator, (Nat.card (Σ φ : {φ : Cls x x //
      IsWFree (range ∘ P.D.lower) (range ∘ P.D.upper) P.D.w φ ∧ Idx φ 0}, N x x φ.1) : ZMod 2) = 1)
    (x : P.D.Generator) : MvPolynomial.coeff 0 (map N (Finsupp.single x 1) x) = 1 := by
  rw [coeff_map hfin, ← hdiag x]
  congr 1
  refine Nat.card_congr (Equiv.sigmaCongrLeft' (Equiv.subtypeEquivRight fun φ => ?_))
  rw [isWFree_iff_hasExponent_zero]
  exact and_comm

/-- **The multiples agree.**  When both squares send every generator to a multiple of itself,
the two multiples at a generator are equal. -/
theorem scalar_eq {J J' : P.Path}
    (hcomm : P.differential J' ∘ₗ map N = map N ∘ₗ P.differential J)
    (hdiag : ∀ x, MvPolynomial.coeff 0 (map N (Finsupp.single x 1) x) = 1)
    {u u' : P.D.Generator → MvPolynomial (Fin k) (ZMod 2)}
    (hu : ∀ x, P.differential J (P.differential J (Finsupp.single x 1)) = Finsupp.single x (u x))
    (hu' : ∀ x, P.differential J' (P.differential J' (Finsupp.single x 1)) =
      Finsupp.single x (u' x))
    (x : P.D.Generator) : u x = u' x :=
  have := P.D.finite_generator
  have := Fintype.ofFinite P.D.Generator
  scalar_eq_of_commute (P.differential J) (P.differential J') (map N) u u' hcomm.symm hu hu'
    fun h => by simpa [h] using hdiag x

/-- **The equivalence.**  In an admissible diagram the continuation map is a filtered homotopy
equivalence of the complexes of the two paths for every relative grading. -/
theorem filteredHomotopyEquivalent {J J' : P.Path} (hD : P.D.IsAdmissible)
    {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin r → ℚ}
    (hMA : P.IsRelativeGrading comp M A)
    (h : Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) (P.differential J))
    (h' : Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) (P.differential J'))
    (hz : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (hnn : ∀ (x y : P.D.Generator) (φ : Cls x y), (N x y φ).Nonempty →
      ∃ f, IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ f ∧
        ∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), 0 ≤ f p)
    (hzero : ∀ (x y : P.D.Generator) (φ : Cls x y) (f : P.D.Surface → ℤ),
      (N x y φ).Nonempty → IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), f p = 0) → y = x)
    (hdiag : ∀ x, MvPolynomial.coeff 0 (map N (Finsupp.single x 1) x) = 1)
    (hcomm : P.differential J' ∘ₗ map N = map N ∘ₗ P.differential J) :
    FilteredHomotopyEquivalent (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) (P.differential J) (maslovPiece M) (alexanderLevel comp A)
      (P.differential J') := by
  classical
  have := P.D.finite_generator
  have := Fintype.ofFinite P.D.Generator
  have hpoint : ∀ {x y : P.D.Generator} {c : Fin k →₀ ℕ},
      c ∈ (map N (Finsupp.single x 1) y).support → Nonempty (Points N c x y) := by
    intro x y c hc
    rw [MvPolynomial.mem_support_iff, coeff_map hfin] at hc
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hc
  have hMx : ∀ x y, ∀ c ∈ (map N (Finsupp.single x 1) y).support,
      M y - 2 * ∑ i, (c i : ℤ) = M x + 0 := fun x y c hc => by
    obtain ⟨⟨φ, h0, hc⟩, -⟩ := hpoint hc
    have := hMA.1 x y φ 0 (fun i => (c i : ℤ)) h0 fun i => (hc i _).2 rfl
    simp only [maslovDifference] at this
    omega
  have hAx : ∀ x y, ∀ c ∈ (map N (Finsupp.single x 1) y).support, ∀ j,
      A y j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (c i : ℚ) ≤ A x j := by
    intro x y c hc j
    obtain ⟨⟨φ, h0, hc⟩, u⟩ := hpoint hc
    obtain ⟨f, hf, hf0⟩ := hnn x y φ ⟨u, u.2⟩
    have := hMA.2 x y φ j (fun i => (c i : ℤ)) (fun i => f (P.z i)) (fun i _ => (hc i _).2 rfl)
      fun i _ => (hf _ (hz i) _).2 rfl
    have h1 : (0 : ℚ) ≤ ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (f (P.z i) : ℚ) :=
      Finset.sum_nonneg fun i _ => Int.cast_nonneg (hf0 _ (hz i))
    simp only [alexanderDifference, Finset.sum_sub_distrib, Int.cast_natCast] at this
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
    obtain ⟨⟨φ, hφ0, hc⟩, u⟩ := Counts.nonempty_of_natCard_ne_zero h0
    obtain ⟨f, hf, hf0⟩ := hnn x y φ ⟨u, u.2⟩
    refine hw x y φ f ((isWFree_iff_hasExponent_zero φ).2 hc) hf hf0 ?_
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact hne (hzero x y φ f ⟨u, u.2⟩ hf hall).symm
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
    (fun e v hv => by simpa using MinusCriterion.map_mem_maslovPiece hMx hv)
    (fun s v hv => MinusCriterion.map_mem_alexanderLevel hAx hv) hcomm.symm ?_
  set hF := sameLevel_constantPart_comm h.d_mem_level h'.d_mem_level
    (fun s v hv => MinusCriterion.map_mem_alexanderLevel hAx hv) hcomm.symm
  exact (homologyEquivOfEquiv (LinearEquiv.ofBijective F hbij) hF).bijective

end FloerAnalysis.Link.Continuation

end
