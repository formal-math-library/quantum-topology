import Canon.Lemmas.ComplementaryLemmas.KhovanovRozansky.HomotopicDifferential
import Canon.Topology.Knot.KhovanovRozansky.Polynomial

/-!
# The free integers in the maps of a crossing do not matter

The maps `χ₀` and `χ₁` of Khovanov and Rozansky contain an integer that they leave open, and other
values give homotopic maps. So the homology of a marked diagram, its reduced homology and their
polynomials are the same for all crossing data.

## Main results

* `ComplementaryLemmas.MarkedDiagram.homotopicD_krComplex`: the complexes of a marked diagram for two
  crossing data have the same terms and homotopic differentials.
* `ComplementaryLemmas.MarkedDiagram.nonempty_krHomology_equiv`,
  `ComplementaryLemmas.MarkedDiagram.nonempty_reducedKRHomology_equiv`: so they have the same homology.
* `ComplementaryLemmas.MarkedDiagram.krPolynomial_eq`: the polynomial is one of the diagram.
-/

universe u

open CategoryTheory MvPolynomial

namespace ComplementaryLemmas.FactorizationComplex

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} {δ : ℤ} {w : R} [SetLike.GradedMonoid 𝒜]

/-- Two homotopic homomorphisms of factorizations give complexes with homotopic differentials. -/
theorem HomotopicD.ofMap (a : ℤ) {X₀ X₁ : GradedFactorization 𝒜 δ w} (f f' : X₀ ⟶ X₁)
    (h : Matrix X₁.ι X₀.ι R)
    (hh : ∀ i j, (X₁.parity i ≠ X₀.parity j + 1 → h i j = 0) ∧
      h i j ∈ 𝒜 (X₀.deg j - X₁.deg i - δ))
    (e : f'.1 = f.1 + (X₁.d * h + h * X₀.d)) :
    HomotopicD (FactorizationComplex.ofMap a f) (FactorizationComplex.ofMap a f') := by
  refine .mk (M := FactorizationComplex.ofMap a f) (FactorizationComplex.ofMap a f').D
    (FactorizationComplex.ofMap a f').D_eq_zero (FactorizationComplex.ofMap a f').D_mem
    (FactorizationComplex.ofMap a f').D_mul_D (FactorizationComplex.ofMap a f').D_mul_d
    (Matrix.fromBlocks 0 0 h 0) ?_ ?_
  · rintro (i | i) (j | j)
    · exact ⟨fun _ => rfl, zero_mem _⟩
    · exact ⟨fun _ => rfl, zero_mem _⟩
    · exact ⟨fun h' => (hh i j).1 (h'.resolve_left (not_not.2 rfl)), (hh i j).2⟩
    · exact ⟨fun _ => rfl, zero_mem _⟩
  · have key : (Matrix.fromBlocks 0 0 f'.1 0 : Matrix (X₀.ι ⊕ X₁.ι) (X₀.ι ⊕ X₁.ι) R) =
        Matrix.fromBlocks 0 0 f.1 0 +
          (Matrix.fromBlocks X₀.d 0 0 X₁.d * Matrix.fromBlocks 0 0 h 0 +
            Matrix.fromBlocks 0 0 h 0 * Matrix.fromBlocks X₀.d 0 0 X₁.d) := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        Matrix.fromBlocks_add, e]
      simp
    exact key

end ComplementaryLemmas.FactorizationComplex

namespace ComplementaryLemmas.MarkedDiagram

open _root_.KhovanovRozansky

/-- A block diagonal matrix differs from another one by `d' h + h d`, for block antidiagonal
matrices `d`, `d'`, `h`, as soon as this holds for the blocks. -/
theorem fromBlocks_eq_add {R : Type*} [CommRing R]
    {A₀ A₁ B₀ B₁ H₀ H₁ P Q P' Q' : Matrix (Fin 2) (Fin 2) R}
    (h₀ : A₀ = B₀ + (Q' * H₀ + H₁ * P)) (h₁ : A₁ = B₁ + (P' * H₁ + H₀ * Q)) :
    Matrix.fromBlocks A₀ 0 0 A₁ = Matrix.fromBlocks B₀ 0 0 B₁ +
      (Matrix.fromBlocks 0 Q' P' 0 * Matrix.fromBlocks 0 H₁ H₀ 0 +
        Matrix.fromBlocks 0 H₁ H₀ 0 * Matrix.fromBlocks 0 Q P 0) := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.fromBlocks_add, h₀, h₁]
  simp

variable (D : MarkedDiagram) (k : Type u)

section

variable [CommRing k] (n : ℕ)

/-- Other values of the integer `μ` give homotopic maps `χ₀`. -/
theorem homotopicD_chiZero (c : D.C) (μ μ' : ℤ) :
    FactorizationComplex.HomotopicD (.ofMap 0 (chiZero D k n c μ))
      (.ofMap 0 (chiZero D k n c μ')) := by
  refine FactorizationComplex.HomotopicD.ofMap 0 _ _
    (Matrix.fromBlocks 0 0 !![((μ' - μ : ℤ) : MvPolynomial D.M k), 0; 0, 0] 0) ?_ ?_
  · have hc : ((μ' - μ : ℤ) : MvPolynomial D.M k) ∈ D.grading k 0 := by
      rw [← map_intCast (C : k →+* MvPolynomial D.M k)]
      exact isWeightedHomogeneous_C _ _
    rintro (i | i) (j | j)
    · exact ⟨fun _ => rfl, zero_mem _⟩
    · exact ⟨fun _ => rfl, zero_mem _⟩
    · refine ⟨fun h => absurd (by rfl) h, ?_⟩
      fin_cases i <;> fin_cases j
      · change ((μ' - μ : ℤ) : MvPolynomial D.M k) ∈
          D.grading k (0 + (1 - n : ℤ) - (-n + -n) - (n + 1))
        convert hc using 2
        ring
      · exact zero_mem _
      · exact zero_mem _
      · exact zero_mem _
    · exact ⟨fun _ => rfl, zero_mem _⟩
  · refine fromBlocks_eq_add (H₁ := 0) ?_ ?_ <;> refine Matrix.ext fun i j => ?_ <;>
      fin_cases i <;> fin_cases j <;>
      simp [chiZeroMatrices, resolutionOneMatrices, resolutionZeroMatrices]
    all_goals ring

/-- Other values of the integer `λ` give homotopic maps `χ₁`. -/
theorem homotopicD_chiOne (c : D.C) (l l' : ℤ) :
    FactorizationComplex.HomotopicD (.ofMap (-1) (chiOne D k n c l))
      (.ofMap (-1) (chiOne D k n c l')) := by
  refine FactorizationComplex.HomotopicD.ofMap (-1) _ _
    (Matrix.fromBlocks 0 !![0, 0; 0, ((l' - l : ℤ) : MvPolynomial D.M k)] 0 0) ?_ ?_
  · have hc : ((l' - l : ℤ) : MvPolynomial D.M k) ∈ D.grading k 0 := by
      rw [← map_intCast (C : k →+* MvPolynomial D.M k)]
      exact isWeightedHomogeneous_C _ _
    rintro (i | i) (j | j)
    · exact ⟨fun _ => rfl, zero_mem _⟩
    · refine ⟨fun h => absurd (show (0 : ZMod 2) + 0 = 1 + 0 + 1 by decide) h, ?_⟩
      fin_cases i <;> fin_cases j
      · exact zero_mem _
      · exact zero_mem _
      · exact zero_mem _
      · change ((l' - l : ℤ) : MvPolynomial D.M k) ∈
          D.grading k (2 - n + (n : ℤ) - (2 - 2 * n + (n - 1)) - (n + 1))
        convert hc using 2
        ring
    · exact ⟨fun _ => rfl, zero_mem _⟩
    · exact ⟨fun _ => rfl, zero_mem _⟩
  · refine fromBlocks_eq_add (H₀ := 0) ?_ ?_ <;> refine Matrix.ext fun i j => ?_ <;>
      fin_cases i <;> fin_cases j <;>
      simp [chiOneMatrices, resolutionOneMatrices, resolutionZeroMatrices]
    all_goals ring

/-- The complexes of a marked diagram for two crossing data have the same terms and homotopic
differentials. -/
theorem homotopicD_krComplex (E E' : D.CrossingData k n) :
    FactorizationComplex.HomotopicD (D.krComplex k n E) (D.krComplex k n E') := by
  refine FactorizationComplex.HomotopicD.tensorList _ (fun p => ?_) _
  match p with
  | .inl c =>
    obtain ⟨μ, hμ⟩ := E.exists_chiZero c
    obtain ⟨μ', hμ'⟩ := E'.exists_chiZero c
    obtain ⟨l, hl⟩ := E.exists_chiOne c
    obtain ⟨l', hl'⟩ := E'.exists_chiOne c
    simp only [crossingComplex, hμ, hμ', hl, hl']
    cases D.positive c
    · exact homotopicD_chiOne D k n c l l'
    · exact homotopicD_chiZero D k n c μ μ'
  | .inr (.inl a) => exact .refl _
  | .inr (.inr _) => exact .refl _

end

variable [Field k] [CharZero k] (n : ℕ) [NeZero n]

/-- The homology of a marked diagram is the same for all crossing data. -/
theorem nonempty_krHomology_equiv (E E' : D.CrossingData k n) (i j : ℤ) :
    Nonempty (D.krHomology k n E i j ≃ₗ[k] D.krHomology k n E' i j) :=
  (homotopicD_krComplex D k n E E').homologyPieces i j

/-- The reduced homology of a marked diagram is the same for all crossing data. -/
theorem nonempty_reducedKRHomology_equiv (E E' : D.CrossingData k n) (m : D.M) (i j : ℤ) :
    Nonempty (D.reducedKRHomology k n E m i j ≃ₗ[k] D.reducedKRHomology k n E' m i j) :=
  (homotopicD_krComplex D k n E E').reducedHomologies (X m) 2
    ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_X k _ m)) i (j + 1 - n)

/-- The polynomial of a marked diagram is the same for all crossing data. -/
theorem krPolynomial_eq (E E' : D.CrossingData k n) :
    D.krPolynomial k n E = D.krPolynomial k n E' :=
  congrArg poincarePolynomial (funext fun i => funext fun j =>
    (nonempty_krHomology_equiv D k n E E' i j).elim LinearEquiv.finrank_eq)

/-- The Euler characteristic of a marked diagram is the same for all crossing data. -/
theorem krEulerCharacteristic_eq (E E' : D.CrossingData k n) :
    D.krEulerCharacteristic k n E = D.krEulerCharacteristic k n E' :=
  congrArg eulerCharacteristic (funext fun i => funext fun j =>
    (nonempty_krHomology_equiv D k n E E' i j).elim LinearEquiv.finrank_eq)

/-- The reduced polynomial of a marked diagram is the same for all crossing data. -/
theorem reducedKRPolynomial_eq (E E' : D.CrossingData k n) (m : D.M) :
    D.reducedKRPolynomial k n E m = D.reducedKRPolynomial k n E' m :=
  congrArg poincarePolynomial (funext fun i => funext fun j =>
    (nonempty_reducedKRHomology_equiv D k n E E' m i j).elim LinearEquiv.finrank_eq)

end ComplementaryLemmas.MarkedDiagram
