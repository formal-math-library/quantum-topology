/-
The product rule for the linearised flow of observables.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Closure
import Canon.Lemmas.FieldTheory.BV.Quantum.Interpolation
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Identities
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.SecondOrder
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder

/-!
# The product rule for the linearised flow

The right hand side of the linearised flow is an operator of second order: on the product of two
series of observables it is a derivation up to the cross contraction of the two factors, and an
interaction enters through its product with cut-off functions.  Along two paths of the flow the
product of series moves by the two derivatives, as the paths are polynomials in the time.

## Main results

* `BVTheory.flowOperator_seriesObservableMul`: the Leibniz rule where the cross terms vanish.
* `BVTheory.hasDerivAt_seriesObservableMul`: the product rule along two paths.
-/

open scoped Manifold ContDiff
open Set Finset Polynomial

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {P : Kernel E 2} {p q : ℤ}

/-! ### Bilinearity -/

/-- **The product of series is bilinear** on combinations of series of observables. -/
theorem seriesObservableMul_sum_smul {ι κ : Type*} (t : Finset ι) (u : Finset κ) (c : ι → ℝ)
    (e : κ → ℝ) {As : ι → Series E} {Bs : κ → Series E}
    (hAs : ∀ a ∈ t, ∀ j, As a j ∈ observableJets E p)
    (hBs : ∀ b ∈ u, ∀ j, Bs b j ∈ observableJets E q) (i : ℕ) :
    seriesObservableMul (∑ a ∈ t, c a • As a) (∑ b ∈ u, e b • Bs b) i =
      ∑ a ∈ t, ∑ b ∈ u, (c a * e b) • seriesObservableMul (As a) (Bs b) i := by
  simp only [seriesObservableMul, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.sum_apply, Pi.smul_apply, observableMul_sum_left, observableMul_smul_left]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [observableMul_sum_right u (isClassicalObservable_of_mem (hAs a ha r.1))
      fun b hb => isClassicalObservable_of_mem (Submodule.smul_mem _ (e b) (hBs b hb r.2)),
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun b hb => by
    rw [observableMul_smul_right (isClassicalObservable_of_mem (hAs a ha r.1)) (e b)
      (isClassicalObservable_of_mem (hBs b hb r.2)), smul_smul]

/-! ### The Leibniz rule -/

/-- The linearised flow along series of observables of degree zero is a derivation up to the
cross contraction of the factors. -/
theorem flowOperator_seriesObservableMul_of_compact (hP : IsContractionKernel P)
    {G A B : Series E} (hG : ∀ j, G j ∈ observableJets E 0) (hA : ∀ j, A j ∈ observableJets E p)
    (hB : ∀ j, B j ∈ observableJets E q) (i : ℕ) :
    flowOperator P G (seriesObservableMul A B) i =
      seriesObservableMul (flowOperator P G A) B i + seriesObservableMul A (flowOperator P G B) i +
        shiftSeq id (fun k => ∑ r ∈ antidiagonal k, observableCross P (A r.1) (B r.2)) i := by
  rw [flowOperator_seriesObservableMul_signed (e := 0) hP.isSmoothKernel hP.apply_eq_zero
    (fun j => isClassicalObservable_of_mem (hG j)) (fun j => isClassicalObservable_of_mem (hA j))
    (fun j => isClassicalObservable_of_mem (hB j)), zero_mul, zpow_zero, one_smul]

/-- **The Leibniz rule for the linearised flow**, at a coefficient that sees no cross terms of
the factors. -/
theorem flowOperator_seriesObservableMul (hP : IsContractionKernel P) {G A B : Series E}
    (hG : IsInteraction G) (hA : ∀ j, A j ∈ observableJets E p)
    (hB : ∀ j, B j ∈ observableJets E q) {i m : ℕ}
    (hX : ∀ r s, r + s < i → observableCross P (A r) (B s) m = 0) :
    flowOperator P G (seriesObservableMul A B) i m =
      seriesObservableMul (flowOperator P G A) B i m +
        seriesObservableMul A (flowOperator P G B) i m := by
  classical
  have hd : ∀ {d : ℤ} {O : Series E}, (∀ j, O j ∈ observableJets E d) → ∀ j l,
      IsDistribution (O j l) ∧ IsCompact (distSupport (O j l)) := fun hO j l =>
    ⟨(mem_observableJets.1 (hO j) l).1,
      (mem_observableJets.1 (hO j) l).2.1.isCompact_distSupport⟩
  have hAB : ∀ j, seriesObservableMul A B j ∈ observableJets E (p + q) := fun j =>
    mem_observableJets.2 (seriesObservableMul_mem (fun j => isClassicalObservable_of_mem (hA j))
      (fun j => isClassicalObservable_of_mem (hB j)) j).coeff
  obtain ⟨D₁, hD₁, h₁⟩ := exists_box_flowOperator hP.isSmoothKernel hP.isProper hG (hd hAB) i m
  choose DA hDA hA₁ using fun j l =>
    exists_box_flowOperator hP.isSmoothKernel hP.isProper hG (hd hA) j l
  choose DB hDB hB₁ using fun j l =>
    exists_box_flowOperator hP.isSmoothKernel hP.isProper hG (hd hB) j l
  set D := D₁ ∪ ⋃ x ∈ range (i + 1) ×ˢ range (m + 1), (DA x.1 x.2 ∪ DB x.1 x.2)
  have hD : IsCompact D := hD₁.union
    ((range (i + 1) ×ˢ range (m + 1)).isCompact_biUnion fun x _ =>
      (hDA x.1 x.2).union (hDB x.1 x.2))
  choose χ hχ hχc hχs hχ1 using fun l => exists_symmetric_cutoff (n := n) l hD
  have hfam : IsCutoffFamily (n := n) D χ := ⟨hχ, hχc, hχ1⟩
  have hG' : ∀ j, (fun l => mulFunctional (χ l) (G j l)) ∈ observableJets E 0 := fun j =>
    mem_observableJets.2 fun l => hG.mulFunctional_mem j (hχ l) (hχc l) (hχs l)
  have key := congrFun (flowOperator_seriesObservableMul_of_compact hP hG' hA hB i) m
  rw [h₁ χ (hfam.mono subset_union_left), Pi.add_apply, Pi.add_apply] at key
  have hz : shiftSeq id (fun k => ∑ r ∈ antidiagonal k, observableCross P (A r.1) (B r.2)) i m =
      0 := by
    rcases i with _ | k
    · rfl
    · simp only [shiftSeq, id, Finset.sum_apply]
      exact Finset.sum_eq_zero fun r hr => hX r.1 r.2 (by
        have := Finset.mem_antidiagonal.1 hr
        omega)
  have hsub : ∀ j ≤ i, ∀ l ≤ m, DA j l ∪ DB j l ⊆ D := fun j hj l hl =>
    (subset_biUnion_of_mem (u := fun x : ℕ × ℕ => DA x.1 x.2 ∪ DB x.1 x.2)
      (show (j, l) ∈ range (i + 1) ×ˢ range (m + 1) from Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)).trans subset_union_right
  rw [key, hz, add_zero]
  refine congrArg₂ (· + ·) (seriesObservableMul_congr (fun j hj l hl => ?_) fun _ _ _ _ => rfl)
    (seriesObservableMul_congr (fun _ _ _ _ => rfl) fun j hj l hl => ?_)
  · exact hA₁ j l χ (hfam.mono (subset_union_left.trans (hsub j hj l hl)))
  · exact hB₁ j l χ (hfam.mono (subset_union_right.trans (hsub j hj l hl)))

/-! ### The product rule along two paths -/

variable (E) in
/-- Along a path of the linearised flow finitely many coefficients are interpolated at integer
times, and so are their derivatives. -/
theorem exists_observablePath_eq_sum (i m : ℕ) :
    ∃ N, ∀ (P : Kernel E 2) (γ η : ℝ → Series E) (d : ℤ), IsContractionKernel P →
      (∀ t, IsInteraction (γ t)) →
      (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
      (∀ t j l, η t j l ∈ observableTerms E l Set.univ d) →
      (∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
        (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) →
      ∀ t : ℝ, ∀ j ≤ i, ∀ l ≤ m,
        η t j l = ∑ r ∈ range (N + 1),
            (Lagrange.basis (range (N + 1)) (fun r : ℕ => (r : ℝ)) r).eval t • η r j l ∧
          flowOperator P (γ t) (η t) j l = ∑ r ∈ range (N + 1),
            (derivative (Lagrange.basis (range (N + 1)) (fun r : ℕ => (r : ℝ)) r)).eval t •
              η r j l := by
  choose N hN using exists_natDegree_observablePath (E := E)
  refine ⟨(range (i + 1) ×ˢ range (m + 1)).sup N, fun P γ η d hP hγ hdγ hη hdη t j hj l hl => ?_⟩
  set N₀ := (range (i + 1) ×ˢ range (m + 1)).sup N
  have hle : N (j, l) ≤ N₀ := Finset.le_sup
    (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)
  have hη' : ∀ t i k, IsDistribution (η t i k) ∧ HasCompactSupportIn (η t i k) Set.univ :=
    fun t i k => ⟨(hη t i k).1, (hη t i k).2.1⟩
  have hsum : ∀ c : ℕ → ℝ, ∑ r ∈ range (N₀ + 1), c r • η r j l ∈ observableTerms E l Set.univ d :=
    fun c => Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hη r j l)
  have key : ∀ (s : Kernel E l), IsTestKernel s → ∀ t : ℝ, η t j l s = ∑ r ∈ range (N₀ + 1),
      (Lagrange.basis (range (N₀ + 1)) (fun r : ℕ => (r : ℝ)) r).eval t * η r j l s :=
    fun s hs t => by
      obtain ⟨Q, hQ, hQe⟩ := hN (j, l) P γ η hP hγ hdγ hη' hdη s hs
      simp only [show ∀ t, η t j l s = Q.eval t from hQe]
      exact eval_eq_sum_basis (hQ.trans hle) t
  refine ⟨(hη t j l).1.ext_testKernel (hsum _).1 (hη t j l).2.1.isCompact_distSupport
    (hsum _).2.1.isCompact_distSupport fun s hs => ?_, ?_⟩
  · rw [key s hs t]
    simp [Finset.sum_apply]
  · have hm := flowOperator_mem hP (hγ t) (hη t) j l
    refine hm.1.ext_testKernel (hsum _).1 hm.2.1.isCompact_distSupport
      (hsum _).2.1.isCompact_distSupport fun s hs => ?_
    rw [flowOperator, onSmooth_apply _ hs.1, Pi.add_apply]
    refine (hdη j l s hs t).unique (HasDerivAt.congr_of_eventuallyEq ?_
      (Filter.Eventually.of_forall (key s hs)))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact HasDerivAt.fun_sum fun r _ => ((Lagrange.basis (range (N₀ + 1))
      (fun r : ℕ => (r : ℝ)) r).hasDerivAt t).mul_const _

/-- **The product rule along two paths of the linearised flow.** -/
theorem hasDerivAt_seriesObservableMul (hP : IsContractionKernel P) {γ η η' : ℝ → Series E}
    (hγ : ∀ t, IsInteraction (γ t))
    (hdγ : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    (hη : ∀ t j l, η t j l ∈ observableTerms E l Set.univ p)
    (hdη : ∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
      (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t)
    (hη' : ∀ t j l, η' t j l ∈ observableTerms E l Set.univ q)
    (hdη' : ∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η' t i m w)
      (hbarShift (fun _ => contract P) (η' t) i m w + seriesCross P (γ t) (η' t) i m w) t)
    (i m : ℕ) (w : Kernel E m) (t : ℝ) :
    HasDerivAt (fun t => seriesObservableMul (η t) (η' t) i m w)
      (seriesObservableMul (flowOperator P (γ t) (η t)) (η' t) i m w +
        seriesObservableMul (η t) (flowOperator P (γ t) (η' t)) i m w) t := by
  obtain ⟨N, hN⟩ := exists_observablePath_eq_sum E i m
  let L : ℕ → ℝ[X] := Lagrange.basis (range (N + 1)) fun r : ℕ => (r : ℝ)
  let v : ℕ → ℕ → ℝ := fun r r' => seriesObservableMul (η r) (η' r') i m w
  have h := hN P γ η p hP hγ hdγ hη hdη
  have h' := hN P γ η' q hP hγ hdγ hη' hdη'
  have hb : ∀ (c e : ℕ → ℝ) (X Y : Series E),
      (∀ j ≤ i, ∀ l ≤ m, X j l = ∑ r ∈ range (N + 1), c r • η r j l) →
      (∀ j ≤ i, ∀ l ≤ m, Y j l = ∑ r ∈ range (N + 1), e r • η' r j l) →
      seriesObservableMul X Y i m w =
        ∑ r ∈ range (N + 1), ∑ r' ∈ range (N + 1), c r * e r' * v r r' := by
    intro c e X Y hX hY
    rw [seriesObservableMul_congr (A' := ∑ r ∈ range (N + 1), c r • η r)
        (B' := ∑ r ∈ range (N + 1), e r • η' r)
        (fun j hj l hl => by rw [hX j hj l hl]; simp [Finset.sum_apply])
        (fun j hj l hl => by rw [hY j hj l hl]; simp [Finset.sum_apply]),
      seriesObservableMul_sum_smul _ _ c e (As := fun r : ℕ => η r) (Bs := fun r : ℕ => η' r)
        (fun r _ j => mem_observableJets.2 (hη r j)) (fun r _ j => mem_observableJets.2 (hη' r j))]
    simp [Finset.sum_apply, v]
  rw [hb _ _ _ _ (fun j hj l hl => (h t j hj l hl).2) (fun j hj l hl => (h' t j hj l hl).1),
    hb _ _ _ _ (fun j hj l hl => (h t j hj l hl).1) (fun j hj l hl => (h' t j hj l hl).2),
    funext fun s => hb _ _ _ _ (fun j hj l hl => (h s j hj l hl).1)
      (fun j hj l hl => (h' s j hj l hl).1)]
  simp only [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun r' _ =>
    ((((L r).hasDerivAt t).mul ((L r').hasDerivAt t)).mul_const (v r r')).congr_deriv (by ring)

end BVTheory
