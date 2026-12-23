/-
The scalar of a square with extra exponents under interchange of the families and continuation.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential
import Canon.Lemmas.FloerAnalysis.LINK.SquareSplitting
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.FloerAnalysis.MINUS.DegenerationAlgebra
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Dual

/-!
# The scalar of the square with extra exponents

The differential of the interchanged diagram for the reversed path is the transpose, so its square
has the same diagonal.  Points of index zero that commute with the discs of two paths, finitely
many, non-negative and odd in number from a generator to itself among those that avoid the
basepoints, show that the two paths have one diagonal, whatever the extra exponents.

## Main definitions

* `FloerAnalysis.Link.ContinuationFacts`: the facts about the points of index zero of two paths.

## Main results

* `FloerAnalysis.Link.squareScalar_dual`: the interchanged diagram.
* `FloerAnalysis.Link.sum_monomial_ne_zero`: an odd set of exponents is seen by finer exponents.
* `FloerAnalysis.Link.ContinuationFacts.squareScalar_eq`: two paths.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {D : PointedDiagram}
  {J J' : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {l : ℕ} {W : Fin l → D.Surface}

/-- **The transposed differential** at any exponents. -/
theorem minusDifferential_dual_apply (x y : (Duality.dual D).Generator) :
    minusDifferential (range ∘ D.upper) (range ∘ D.lower) W
        (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) J) (Finsupp.single x 1) y =
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) W J
        (Finsupp.single (Duality.dualGenerator D y) 1) (Duality.dualGenerator D x) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.upper) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.lower)) :=
    (Duality.dual D).finite_generator
  refine (MinusDifferential.single_apply _ _).trans
    (Eq.trans (finsum_congr fun k => congrArg (MvPolynomial.monomial k) ?_)
      (MinusDifferential.single_apply _ _).symm)
  refine Duality.diskCount_reverse (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses fun φ => ?_
  refine and_congr (forall_congr' fun μ => imp_congr (Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ μ) Iff.rfl) ?_
  exact forall_congr' fun i => forall_congr' fun n =>
    iff_congr (Duality.hasClassMultiplicity_classEquiv_iff φ n) Iff.rfl

/-- **The interchanged diagram has the same diagonal.** -/
theorem squareScalar_dual (x : (Duality.dual D).Generator) :
    squareScalar (Duality.dual D) (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) J) W x =
      squareScalar D J W (Duality.dualGenerator D x) := by
  classical
  have := D.finite_generator
  have := (Duality.dual D).finite_generator
  have := Fintype.ofFinite D.Generator
  have := Fintype.ofFinite (Duality.dual D).Generator
  rw [squareScalar, squareScalar, comp_apply_single, comp_apply_single]
  refine Fintype.sum_equiv (Duality.dualGenerator D) _ _ fun y => ?_
  exact (congrArg₂ (· * ·) (minusDifferential_dual_apply x y)
    (minusDifferential_dual_apply y x)).trans (mul_comm _ _)

/-- **An odd number stays visible.**  When an odd number of the elements of a finite type have a
property of their exponents, the sum of the monomials of the exponents is not zero. -/
theorem sum_monomial_ne_zero {T : Type*} [Fintype T] (e : T → Fin l →₀ ℕ) (P : T → Prop)
    (Q : (Fin l →₀ ℕ) → Prop) (hPQ : ∀ t, P t ↔ Q (e t))
    (hodd : (Nat.card {t // P t} : ZMod 2) ≠ 0) :
    (∑ t, MvPolynomial.monomial (e t) (1 : ZMod 2)) ≠ 0 := by
  classical
  intro h0
  refine hodd (BrokenCount.natCard_eq_zero_of_fibers (fun t : {t // P t} => e t.1) fun k => ?_)
  by_cases hk : Q k
  · have hcoeff := congrArg (MvPolynomial.coeff k) h0
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_boole,
      MvPolynomial.coeff_zero] at hcoeff
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hcoeff
    rw [← hcoeff]
    exact congrArg Nat.cast (Nat.card_congr
      { toFun := fun t => ⟨t.1.1, t.2⟩
        invFun := fun t => ⟨⟨t.1, (hPQ _).2 (t.2.symm ▸ hk)⟩, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  · have : IsEmpty {t : {t // P t} // e t.1 = k} := ⟨fun t => hk (t.2 ▸ (hPQ _).1 t.1.2)⟩
    simp

variable (D J J') in
/-- The facts about the points of index zero over the classes that compare two paths: finitely
many, non-negative off the circles, evenly many broken pairs over every class of index one, and an
odd number from each generator to itself in the classes that avoid the basepoints. -/
structure ContinuationFacts {T : Type*}
    (N : ∀ x y : Degeneration.Gen D.lower D.upper,
      Degeneration.Cls D.lower D.upper x y → Set T) : Prop where
  /-- The points are finitely many. -/
  finite : ∀ x y, Finite (Degeneration.Point N x y)
  /-- The points are non-negative off the circles. -/
  nonneg : ∀ x y φ, (N x y φ).Nonempty → ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n → 0 ≤ n
  /-- The broken pairs over a class of index one are even. -/
  even : ∀ (x v : Degeneration.Gen D.lower D.upper) (χ : Degeneration.Cls D.lower D.upper x v),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1 →
    (Nat.card ((Σ (y : Degeneration.Gen D.lower D.upper)
        (φ : {φ : Degeneration.Cls D.lower D.upper x y //
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1})
        (ψ : {ψ : Degeneration.Cls D.lower D.upper y v //
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 0 ∧ juxtapose φ.1 ψ = χ}),
          ↥(Degeneration.Orbits D.lower D.upper J φ.1) × ↥(N y v ψ.1)) ⊕
      (Σ (y : Degeneration.Gen D.lower D.upper)
        (φ : {φ : Degeneration.Cls D.lower D.upper x y //
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0})
        (ψ : {ψ : Degeneration.Cls D.lower D.upper y v //
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 ∧ juxtapose φ.1 ψ = χ}),
          ↥(N x y φ.1) × ↥(Degeneration.Orbits D.lower D.upper J' ψ.1))) : ZMod 2) = 0
  /-- From a generator to itself an odd number avoid the basepoints. -/
  self : ∀ x, (Nat.card {t : Degeneration.Point N x x //
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w t.1.1} : ZMod 2) ≠ 0

section Continuation

variable {T : Type*} {N : ∀ x y : Degeneration.Gen D.lower D.upper,
  Degeneration.Cls D.lower D.upper x y → Set T}

/-- The monomial sum of the discs is the entry of the differential. -/
theorem SquareFacts.single_apply (h : SquareFacts D J)
    (hW : ∀ i, W i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (x y : D.Generator)
    [Fintype (Degeneration.Disc D.lower D.upper J x y)] :
    minusDifferential (range ∘ D.lower) (range ∘ D.upper) W J (Finsupp.single x 1) y =
      ∑ t : Degeneration.Disc D.lower D.upper J x y,
        MvPolynomial.monomial (Degeneration.exponent D.lower D.upper W t.1.1) 1 := by
  have := D.finite_generator
  refine MinusTriangle.differential_single_eq_sum (fun φ => Degeneration.exponent _ _ W φ)
    fun φ hφ hne => ⟨fun μ hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses φ).unique hμ hφ, fun i n => ?_⟩
  obtain ⟨m, hm, hu⟩ := Degeneration.existsUnique_mult φ (hW i)
  have h0 := h.nonneg x y φ hne _ (hW i) m hm
  rw [Degeneration.exponent_apply hW hm, Int.toNat_of_nonneg h0]
  exact ⟨fun hn => hu n hn, fun hn => hn ▸ hm⟩

/-- **Continuation keeps the diagonal** at all exponents that include the basepoints. -/
theorem ContinuationFacts.squareScalar_eq (hc : ContinuationFacts D J J' N)
    (h : SquareFacts D J) (h' : SquareFacts D J')
    (hW : ∀ i, W i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hWw : ∀ m, ∃ i, W i = D.w m) (x : D.Generator) :
    squareScalar D J W x = squareScalar D J' W x := by
  classical
  have := D.finite_generator
  have := fun a b => @Fintype.ofFinite (Degeneration.Point N a b) (hc.finite a b)
  have := fun a b => @Fintype.ofFinite (Degeneration.Disc D.lower D.upper J a b) (h.finite a b)
  have := fun a b => @Fintype.ofFinite (Degeneration.Disc D.lower D.upper J' a b) (h'.finite a b)
  have := Fintype.ofFinite D.Generator
  set δ := minusDifferential (range ∘ D.lower) (range ∘ D.upper) W J with hδ
  set δ' := minusDifferential (range ∘ D.lower) (range ∘ D.upper) W J' with hδ'
  let ex : ∀ {a b : D.Generator}, Degeneration.Cls D.lower D.upper a b → Fin l →₀ ℕ :=
    fun φ => Degeneration.exponent D.lower D.upper W φ
  let F : (D.Generator →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (D.Generator →₀ MvPolynomial (Fin l) (ZMod 2)) :=
    Finsupp.linearCombination _ fun a => Finsupp.equivFunOnFinite.symm fun b =>
      ∑ t : Degeneration.Point N a b, MvPolynomial.monomial (ex t.1.1) 1
  have hF : ∀ a b, F (Finsupp.single a 1) b =
      ∑ t : Degeneration.Point N a b, MvPolynomial.monomial (ex t.1.1) 1 := fun a b => by
    simp [F]
  -- the exponents add along the broken pairs
  have hadd : ∀ {a b c : D.Generator} {φ : Degeneration.Cls D.lower D.upper a b}
      {ψ : Degeneration.Cls D.lower D.upper b c},
      (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (W i) φ n → 0 ≤ n) →
      (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (W i) ψ n → 0 ≤ n) →
      ex φ + ex ψ = ex (juxtapose φ ψ) := fun hφ hψ =>
    (Degeneration.exponent_juxtapose hW hφ hψ).symm
  have hcomm : F.comp δ = δ'.comp F := by
    refine MinusDual.ext_entries fun a v => ?_
    rw [← CharTwo.add_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply,
      comp_apply_single δ F, comp_apply_single F δ']
    simp only [hF, hδ, hδ', h.single_apply hW, h'.single_apply hW, Finset.sum_mul, Finset.mul_sum,
      MvPolynomial.monomial_mul, mul_one]
    rw [← Finset.sum_add_distrib]
    have key := MinusTriangle.sum_monomial_eq_zero
      (Sum.elim
        (fun t : Σ y : D.Generator, Degeneration.Disc D.lower D.upper J a y ×
            Degeneration.Point N y v => juxtapose t.2.1.1.1 t.2.2.1.1)
        fun t : Σ y : D.Generator, Degeneration.Point N a y ×
            Degeneration.Disc D.lower D.upper J' y v => juxtapose t.2.1.1.1 t.2.2.1.1)
      (fun χ => ex χ)
      (Sum.elim (fun t => ex t.2.1.1.1 + ex t.2.2.1.1) fun t => ex t.2.1.1.1 + ex t.2.2.1.1)
      ?_ ?_
    · simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, Sum.elim_inl,
        Sum.elim_inr] at key
      rw [← key, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun y _ => ?_ <;>
        first | rfl | exact Finset.sum_comm
    · rintro (t | t)
      · exact hadd (fun i n hn => h.nonneg _ _ _ ⟨_, t.2.1.2.2⟩ _ (hW i) n hn)
          fun i n hn => hc.nonneg _ _ _ ⟨_, t.2.2.2.2⟩ _ (hW i) n hn
      · exact hadd (fun i n hn => hc.nonneg _ _ _ ⟨_, t.2.1.2.2⟩ _ (hW i) n hn)
          fun i n hn => h'.nonneg _ _ _ ⟨_, t.2.2.2.2⟩ _ (hW i) n hn
    intro χ
    by_cases h1 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1
    · rw [← hc.even a v χ h1]
      refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeSum.trans (Equiv.sumCongr ?_ ?_)))
      · exact
          { toFun := fun t => ⟨t.1.1, t.1.2.1.1, ⟨t.1.2.2.1.1, t.1.2.2.1.2, t.2⟩, t.1.2.1.2,
              t.1.2.2.2⟩
            invFun := fun s => ⟨⟨s.1, ⟨s.2.1, s.2.2.2.1⟩, ⟨s.2.2.1.1, s.2.2.1.2.1⟩, s.2.2.2.2⟩,
              s.2.2.1.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      · exact
          { toFun := fun t => ⟨t.1.1, t.1.2.1.1, ⟨t.1.2.2.1.1, t.1.2.2.1.2, t.2⟩, t.1.2.1.2,
              t.1.2.2.2⟩
            invFun := fun s => ⟨⟨s.1, ⟨s.2.1, s.2.2.2.1⟩, ⟨s.2.2.1.1, s.2.2.1.2.1⟩, s.2.2.2.2⟩,
              s.2.2.1.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
    · refine Eq.trans (congrArg Nat.cast (Nat.card_eq_zero.2 (.inl ⟨?_⟩))) Nat.cast_zero
      rintro ⟨t | t, ht⟩
      · exact h1 (ht ▸ (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper
          D.crosses a.2 t.1.2 v.2 t.2.1.1.2 t.2.2.1.2 1).2 rfl)
      · exact h1 (ht ▸ (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper
          D.crosses a.2 t.1.2 v.2 t.2.1.1.2 t.2.2.1.2 1).2 rfl)
  refine scalar_eq_of_commute δ δ' F _ _ hcomm (h.sq_single hW) (h'.sq_single hW) ?_
  rw [hF]
  refine sum_monomial_ne_zero (fun t : Degeneration.Point N x x => ex t.1.1)
    (fun t => IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w t.1.1)
    (fun k => ∀ i, (∃ m, W i = D.w m) → k i = 0) (fun t => ⟨fun hfree i ⟨m, hm⟩ => ?_,
      fun hk m n => ?_⟩) (hc.self x)
  · show Degeneration.exponent D.lower D.upper W t.1.1 i = 0
    rw [Degeneration.exponent_apply hW (n := 0) (hm ▸ (hfree m 0).2 rfl)]
    rfl
  · obtain ⟨i, hi⟩ := hWw m
    rw [← hi]
    obtain ⟨r, hr, hu⟩ := Degeneration.existsUnique_mult t.1.1 (hW i)
    have h0 : r = 0 := by
      have h1 := hk i ⟨m, hi⟩
      change Degeneration.exponent D.lower D.upper W t.1.1 i = 0 at h1
      rw [Degeneration.exponent_apply hW hr] at h1
      have := hc.nonneg _ _ _ ⟨_, t.2.2⟩ _ (hW i) r hr
      omega
    subst h0
    exact ⟨fun hn => hu n hn, fun hn => hn ▸ hr⟩

end Continuation

end FloerAnalysis.Link
