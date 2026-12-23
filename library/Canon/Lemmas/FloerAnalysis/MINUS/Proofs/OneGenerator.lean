/-
The minus complex of a diagram with one generator.
-/
import Canon.Lemmas.FloerAnalysis.ALG.MinusEquivalence
import Canon.Lemmas.FloerAnalysis.Grid.BigradedSymmetry
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Canon.Lemmas.FloerAnalysis.MINUS.GradingTransfer

/-!
# Diagrams with one generator

On a diagram with at most one generator the gradings determine the minus complex: the differential
is zero and the generator has both gradings zero.  So any two such diagrams have equivalent minus
complexes.  This is the case of diagrams of genus zero.

## Main results

* `FloerAnalysis.MinusLaws.eq_zero_of_subsingleton`.
* `FloerAnalysis.MinusLaws.filteredHomotopyEquivalent_of_subsingleton`.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis.MinusLaws

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin 1 → ℚ}

/-- On a diagram with at most one generator the differential is zero, there is a generator, and
its gradings are zero. -/
theorem eq_zero_of_subsingleton [Subsingleton ↥(torus a ∩ torus b)]
    (h : IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A) :
    minusDifferential a b (fun _ : Fin 1 => w) J = 0 ∧ Nonempty ↥(torus a ∩ torus b) ∧
      (∀ x, M x = 0) ∧ ∀ x, A x = 0 := by
  classical
  change IsGrading.model SymmetricProductSpace.mk a b _ _ J id M A at h
  -- no class of index one has a multiplicity at `w`
  have hdisk : ∀ (x y : ↥(torus a ∩ torus b))
      (P : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y → Prop),
      (∀ φ, P φ → ∃ m, HasClassMultiplicity SymmetricProductSpace.mk a b w φ m) →
      diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y P = 0 := by
    intro x y P hP
    refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun ⟨h1, hφ⟩ => ?_
    obtain ⟨m, hm⟩ := hP φ hφ
    have h2 := h.1 x y φ 1 (fun _ => m) h1 fun _ => hm
    rw [Subsingleton.elim x y, sub_self] at h2
    simp only [maslovDifference, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
      one_smul] at h2
    omega
  have hminus : minusDifferential a b (fun _ : Fin 1 => w) J = 0 := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    refine (congrArg (Finsupp.single y) (finsum_eq_zero_of_forall_eq_zero fun k => ?_)).trans
      (Finsupp.single_zero y)
    exact (congrArg (MvPolynomial.monomial k)
      (hdisk x y _ fun φ hφ => ⟨k 0, (hφ.2 0 _).2 rfl⟩)).trans (map_zero _)
  have hhat : hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => w)
      (fun _ : Fin 1 => z) J = 0 := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    exact (congrArg (Finsupp.single y)
      (hdisk x y _ fun φ hφ => ⟨0, ((hφ.2 0).1 0).2 rfl⟩)).trans (Finsupp.single_zero y)
  obtain ⟨-, -, ⟨c, hc0, -, hc⟩, htop, hsym⟩ := h
  replace hc : c ≠ 0 := fun h => hc (h ▸ Submodule.zero_mem _)
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 hc
  have : Unique ↥(torus a ∩ torus b) := uniqueOfSubsingleton x
  have hMx : M x = 0 := by
    obtain ⟨m, hm⟩ : (c x).support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 =>
      hx (MvPolynomial.support_eq_empty.1 h0)
    have h1 := mem_maslovPiece_iff.1 hc0 x m hm
    have hm0 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
    by_contra hne
    have h2 := htop (M x) (by omega) (Finsupp.single x 1) (single_mem_maslovPiece x)
      (by rw [show minusDifferential.model SymmetricProductSpace.mk a b _ J = 0 from hminus]; rfl)
    rw [show minusDifferential.model SymmetricProductSpace.mk a b _ J = 0 from hminus,
      LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero] at h2
    exact one_ne_zero h2
  have hAx : A x = 0 := by
    by_contra hne
    rw [hhat] at hsym
    have hzero : ∀ s, s ≠ A x → ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology
        (0 : (↥(torus a ∩ torus b) →₀ ZMod 2) →ₗ[ZMod 2] (↥(torus a ∩ torus b) →₀ ZMod 2))
        M A e s) = 0 := fun s hs => by
      by_contra h0
      obtain ⟨y, hy⟩ := mem_range_of_finsum_finrank_ne_zero h0
      exact hs (hy.symm.trans (by rw [Subsingleton.elim y x]))
    -- the totals at the levels `A x` and `-A x` agree, so all homology vanishes
    have hall : ∀ s, ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology
        (0 : (↥(torus a ∩ torus b) →₀ ZMod 2) →ₗ[ZMod 2] (↥(torus a ∩ torus b) →₀ ZMod 2))
        M A e s) = 0 := fun s => by
      by_cases hs : s = A x
      · refine (hsym s).trans (hzero _ fun h => hne ?_)
        rw [Grid.alexanderReflection_id, hs] at h
        funext j
        have h3 := congrFun h j
        rw [Subsingleton.elim j 0] at h3 ⊢
        change A x 0 = 0
        linarith
      · exact hzero s hs
    have h1 := ker_le_range_of_finsum_finrank_eq_zero
      (fun y z h => absurd (by simp) h) hall (x := Finsupp.single x 1) (by simp)
    rw [LinearMap.range_zero, Submodule.mem_bot] at h1
    exact Finsupp.single_ne_zero.2 one_ne_zero h1
  exact ⟨hminus, ⟨x⟩, fun y => by rw [Subsingleton.elim y x]; exact hMx,
    fun y => by rw [Subsingleton.elim y x]; exact hAx⟩

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d' : ℕ} {a' b' : Fin d' → Set S'} {w' z' : S'}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' d',
    TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x}
  {M' : ↥(torus a' ∩ torus b') → ℤ} {A' : ↥(torus a' ∩ torus b') → Fin 1 → ℚ}

/-- Two diagrams with at most one generator have equivalent minus complexes. -/
theorem filteredHomotopyEquivalent_of_subsingleton [Subsingleton ↥(torus a ∩ torus b)]
    [Subsingleton ↥(torus a' ∩ torus b')]
    (h : IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A)
    (h' : IsGrading a' b' (fun _ : Fin 1 => w') (fun _ : Fin 1 => z') J' (id : Fin 1 → Fin 1)
      M' A') :
    FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) (minusDifferential a b (fun _ : Fin 1 => w) J) (maslovPiece M')
      (alexanderLevel id A') (minusDifferential a' b' (fun _ : Fin 1 => w') J') := by
  obtain ⟨hd, ⟨x⟩, hM, hA⟩ := eq_zero_of_subsingleton h
  obtain ⟨hd', ⟨x'⟩, hM', hA'⟩ := eq_zero_of_subsingleton h'
  have := Fintype.ofSubsingleton x
  have := Fintype.ofSubsingleton x'
  rw [hd, hd']
  refine .of_generatorEquiv
    (isFilteredComplex M id A 0 (by simp) (by simp) (LinearMap.comp_zero 0))
    (isFilteredComplex M' id A' 0 (by simp) (by simp) (LinearMap.comp_zero 0))
    ⟨fun _ => x', fun _ => x, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    (fun y => by rw [hM', hM])
    (fun y => by rw [hA', hA]) fun y => by simp

end FloerAnalysis.MinusLaws
