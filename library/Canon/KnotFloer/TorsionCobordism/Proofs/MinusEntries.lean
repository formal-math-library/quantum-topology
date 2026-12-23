/-
The complex of minus knot Floer homology inside the complex of the three-sphere.
-/
import Canon.KnotFloer.TorsionCobordism.Statements.MinusHomology
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries

/-!
# The entries of the differential of `CFK⁻`

Let `CF⁻` be the complex over `F₂[v]` of the three-sphere that counts the disks with the power
`v^{n_z}`, filtered by `w`.  A disk keeps the filtration level exactly when it avoids `w`.  So the
differential of `CFK⁻` is the part of the differential of `CF⁻` that keeps the levels.

## Main results

* `MixedLemmas.KnotFloer.coeff_differential`: the entries.
-/

open HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace MixedLemmas.KnotFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  [Finite ↥(torus a ∩ torus b)]
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin 1 → ℚ}

omit [Finite ↥(torus a ∩ torus b)] in
/-- An entry of the differential of `CFK⁻` is that of the full complex with `U = 0`. -/
theorem differential_single_apply (x y : ↥(torus a ∩ torus b)) :
    IsMinusHomology.differential a b w z J (Finsupp.single x 1) y =
      MvPolynomial.aeval ![0, MvPolynomial.X 0]
        (minusDifferential a b ![w, z] J (Finsupp.single x 1) y) := by
  rw [IsMinusHomology.differential, Finsupp.linearCombination_single, one_smul,
    Finsupp.mapRange_apply]

/-- **The entries of the differential of `CFK⁻`** are the entries of the differential that counts
all disks with the power of `z`, as far as they keep the level. -/
theorem coeff_differential
    (h : IsGrading a b (fun _ : Fin 1 => z) (fun _ : Fin 1 => w) J id M A)
    (hw : w ∈ offCurves a b) (x y : ↥(torus a ∩ torus b)) (m : Fin 1 →₀ ℕ) :
    MvPolynomial.coeff m (IsMinusHomology.differential a b w z J (Finsupp.single x 1) y) =
      if A y 0 - m 0 = A x 0 then
        MvPolynomial.coeff m (minusDifferential a b (fun _ : Fin 1 => z) J (Finsupp.single x 1) y)
      else 0 := by
  classical
  have : Finite
      ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  obtain ⟨hM, hA, -⟩ := h
  set c : (Fin 2 →₀ ℕ) → ZMod 2 := fun k =>
    diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
        ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b ((![w, z] : Fin 2 → S) i) φ n ↔
          n = k i
  -- the gradings fix both exponents
  have hlevel : ∀ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y)
      (i j : ℤ), HasClassMultiplicity SymmetricProductSpace.mk a b w φ i →
      HasClassMultiplicity SymmetricProductSpace.mk a b z φ j → A x 0 - A y 0 = i - j :=
    fun φ i j hi hj => by
      have h1 := hA x y φ 0 (fun _ => j) (fun _ => i) (fun _ _ => hj) fun _ _ => hi
      simpa [alexanderDifference, Finset.filter_true_of_mem, Fin.eq_zero] using h1
  have hsub : {k | c k ≠ 0}.Subsingleton := fun k hk k' hk' => by
    obtain ⟨φ, h1, ⟨-, h2⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hk
    obtain ⟨φ', h1', ⟨-, h2'⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hk'
    have e1 := hM x y φ 1 (fun _ => k 1) h1 fun _ => (h2 1 _).2 rfl
    have e1' := hM x y φ' 1 (fun _ => k' 1) h1' fun _ => (h2' 1 _).2 rfl
    have e2 := hlevel φ _ _ ((h2 0 _).2 rfl) ((h2 1 _).2 rfl)
    have e2' := hlevel φ' _ _ ((h2' 0 _).2 rfl) ((h2' 1 _).2 rfl)
    simp only [maslovDifference, Fin.sum_univ_one] at e1 e1'
    have e3 : (k 0 : ℤ) - k 1 = k' 0 - k' 1 := by exact_mod_cast e2.symm.trans e2'
    refine Finsupp.ext fun i => ?_
    fin_cases i
    · show k 0 = k' 0
      omega
    · show k 1 = k' 1
      omega
  have hfin : (Function.support fun k => MvPolynomial.monomial k (c k)).Finite :=
    hsub.finite.subset fun k hk h0 => hk (by simp [h0])
  -- only the disks that avoid `w` are left
  have hcoeff : MvPolynomial.coeff m
      (IsMinusHomology.differential a b w z J (Finsupp.single x 1) y) =
        c (Finsupp.equivFunOnFinite.symm ![0, m 0]) := by
    rw [differential_single_apply]
    have h1 : minusDifferential a b ![w, z] J (Finsupp.single x 1) y =
        ∑ᶠ k, MvPolynomial.monomial k (c k) :=
      MinusDifferential.single_apply (q := SymmetricProductSpace.mk) (w := ![w, z]) x y
    have h2 := ((MvPolynomial.coeffAddMonoidHom m).comp
      (MvPolynomial.aeval (R := ZMod 2) (![0, MvPolynomial.X 0] :
        Fin 2 → MvPolynomial (Fin 1) (ZMod 2))).toRingHom.toAddMonoidHom).map_finsum hfin
    have h3 : ∀ k : Fin 2 →₀ ℕ, MvPolynomial.coeff m (MvPolynomial.aeval
        (![0, MvPolynomial.X 0] : Fin 2 → MvPolynomial (Fin 1) (ZMod 2))
          (MvPolynomial.monomial k (c k))) = if k 0 = 0 ∧ k 1 = m 0 then c k else 0 := fun k => by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
        Fin.prod_univ_two, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
      by_cases h0 : k 0 = 0
      · have h4 : Finsupp.single (0 : Fin 1) (k 1) = m ↔ k 1 = m 0 :=
          ⟨fun h => by rw [← h, Finsupp.single_eq_same], fun h => Finsupp.ext fun i => by
            rw [Subsingleton.elim i 0, Finsupp.single_eq_same, h]⟩
        simp [h0, MvPolynomial.coeff_X_pow, h4]
      · simp [h0]
    rw [h1]
    refine h2.trans ((finsum_eq_single _ (Finsupp.equivFunOnFinite.symm ![0, m 0])
      fun k hk => (h3 k).trans (if_neg fun h => hk ?_)).trans ((h3 _).trans (if_pos ⟨rfl, rfl⟩)))
    refine Finsupp.ext fun i => ?_
    fin_cases i
    exacts [h.1, h.2]
  rw [hcoeff]
  split_ifs with hm
  · rw [Grid.coeff_minusDifferential hM]
    refine HatDifferential.diskCount_congr fun φ _ => and_congr_right fun _ =>
      ⟨fun hφ i n => ?_, fun hφ i n => ?_⟩
    · rw [Subsingleton.elim i 0]
      exact hφ 1 n
    · fin_cases i
      · obtain ⟨f, hf⟩ := exists_isDomain φ
        have h1 := hlevel φ _ _ ((hf w hw _).2 rfl) ((hφ 0 _).2 rfl)
        have h2 : f w = 0 := by
          have : (f w : ℚ) = 0 := by
            rw [← hm] at h1
            push_cast at h1
            linarith
          exact_mod_cast this
        exact (hf w hw n).trans (by rw [h2]; rfl)
      · exact hφ 0 n
  · by_contra h0
    obtain ⟨φ, -, ⟨-, hφ⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h0
    have h1 := hlevel φ _ _ ((hφ 0 _).2 rfl) ((hφ 1 _).2 rfl)
    refine hm ?_
    simp at h1
    linarith

end MixedLemmas.KnotFloer
