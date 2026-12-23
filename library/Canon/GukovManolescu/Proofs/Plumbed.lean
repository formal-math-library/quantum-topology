/-
The series of negative definite plumbed knots.
-/
import Canon.GukovManolescu.Proofs.Homogeneous
import Canon.GukovManolescu.Statements
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Torus
import Canon.Lemmas.GukovManolescu.PlumbedUnimodular
import Canon.Lemmas.GukovManolescu.SurgeryFormula
import Canon.Lemmas.GukovManolescu.TorusExpansion
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Main
import Canon.Lemmas.GukovManolescu.TorusStar

/-!
# The series of a negative definite plumbed knot

The proof of `GukovManolescu.exists_series_of_isPlumbedKnot`.
-/

open scoped Manifold LaurentPolynomial

open LaurentPolynomial

namespace GukovManolescu

/-- A proof of `GukovManolescu.exists_series_of_isPlumbedKnot`.

Route: in the source the series of the knot is a sum over the labels of its graph, which converges
because the matrix without the distinguished vertex is negative definite, and the surgery formula
follows from the gluing formula and the series of the solid tori.  Here the series is
`Plumbing.Graph.exists_plumbingSeries`, its form is `Plumbing.Graph.isTwoPowerIntegral_two_smul` and
its antisymmetry `Plumbing.Graph.antisymmetrization_two_smul`.  Departures: (1) the gluing formula
and the solid tori are one step, the elimination of the chain that is attached to the tree, which
gives the Laplace transform and the correspondence of the labels, `Plumbing.Graph.surgery_formula`
(the sign is part of the correspondence, so the conjugation symmetry of the source is not used); the
linking matrix is invertible over the integers because the plumbing of the tree is the 3-sphere,
`Plumbing.IsPlumbedKnot.isUnit_det_linkingMatrix`, and the coefficient from the graph framing
becomes that from the Seifert framing by
`FurtherTheory.IsPlumbedKnotComplement.eq_seifertCoefficient`; (2) the source gives the graph of a
torus knot without proof, while here the star is realised by slam dunks on two fibres of the Hopf
fibration and its graph framing is computed,
`FurtherTheory.exists_isPlumbedKnotComplement_torusKnot`; (3) the source finds the series of a torus
knot from those of the Brieskorn spheres, because its Laplace transforms determine it, while here it
is summed over the labels of the star and is the periodic sign times one monomial,
`GukovManolescu.exists_torusCoeff_surgery`; (4) the expansion at `q = e ^ h` and the annihilation,
which the source only conjectures, are read from the coloured Jones function of the torus braid,
`GukovManolescu.torusCoeff_isSeries`, and the Alexander polynomial, the coloured Jones function, its
recurrence polynomial and its expansion come from the homogeneous braid,
`GukovManolescu.exists_series_of_isHomogeneous_proved`. -/
theorem exists_series_of_isPlumbedKnot_proved (t : ℚ[T;T⁻¹]ˣ) (ht : (t : ℚ[T;T⁻¹]) = T 1) :
    (∀ (s : ℕ) (Γ : Plumbing.Graph s) (v : Fin s)
      (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (U : Knot.Tube K.toLink), Γ.IsNegativeDefinite → K.IsFramedBy U →
      FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![0]) (Fin.last s)
        (Manifold.sphereOrientation 3) U →
      ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ),
        (∀ m : ℤ, Odd m → 0 < m → IsTwoPowerIntegral c d (f m)) ∧
        ∀ (p : ℤ) (r : ℕ), p ≠ 0 → 0 < r → IsCoprime p (r : ℤ) →
          ∀ (n : ℕ) (w : Fin (n + 1) → ℤ), (Γ.attachChain v w).IsNegativeDefinite →
            ChernSimons.IsSurgeryChain (p - r * K.framing 0) r (List.ofFn w) →
            ∃ (β : (Fin (s + (n + 1)) → ℤ) → ℚ) (ε : ℤˣ) (e₀ : ℚ),
              (∀ a, (Γ.attachChain v w).IsSpinCLabel a →
                ∃ i : ℤ, β a = i + ((r : ℚ) - 1) / 2) ∧
              (∀ a a', (Γ.attachChain v w).IsSpinCLabel a →
                (Γ.attachChain v w).IsSpinCLabel a' →
                ((∃ i : ℤ, β a - β a' = p * i) ↔ (Γ.attachChain v w).SameSpinCLabel a a')) ∧
              (∀ i : ℤ, ∃ a, (Γ.attachChain v w).IsSpinCLabel a ∧
                ∃ j : ℤ, β a = i + ((r : ℚ) - 1) / 2 + p * j) ∧
              ∀ a, (Γ.attachChain v w).IsSpinCLabel a →
                IsLaplaceDefined p r (β a) (surgerySeries r (antisymmetrization f)) ∧
                ∀ e : ℚ, (Γ.attachChain v w).zhatCoeff a e = ((ε : ℤ) : ℚ) *
                  laplaceCoeff p r (β a) (surgerySeries r (antisymmetrization f)) (e - e₀)) ∧
    ∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → ∀ hab : Int.gcd (a : ℤ) (b : ℤ) = 1,
      ∃ (l₁ l₂ : ℕ) (k₁ : Fin (l₁ + 1) → ℤ) (k₂ : Fin (l₂ + 1) → ℤ)
        (Γ : Plumbing.Graph (1 + (l₁ + 1) + (l₂ + 1))) (v : Fin (1 + (l₁ + 1) + (l₂ + 1))),
        (∃ hlegs : Plumbing.IsTorusKnotLegs a b k₁ k₂,
          Γ.attachChain v ![-((a : ℤ) * b)] = Plumbing.twoLegGraph hlegs) ∧
        v = Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1)) ∧
        Γ.IsNegativeDefinite ∧
        (∃ U : Knot.Tube (Knot.torusKnot a b hab),
          Knot.IntFramedLink.IsFramedBy ⟨Knot.torusKnot a b hab, fun _ => a * b⟩ U ∧
          FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![0])
            (Fin.last (1 + (l₁ + 1) + (l₂ + 1))) (Manifold.sphereOrientation 3) U) ∧
        (∃! Δ : ℤ[T;T⁻¹],
          Alexander.IsNormalizedAlexanderPolynomial (Knot.torusKnot a b hab).complement Δ) ∧
        (∃ J : ℤ → ℚ[T;T⁻¹], ColoredJones.IsJonesFunction (Knot.torusKnot a b hab)
          (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n))) ∧
        (∀ J : ℤ → ℚ[T;T⁻¹], ColoredJones.IsJonesFunction (Knot.torusKnot a b hab)
            (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
          ∃ α : Polynomial (Polynomial ℚ[T;T⁻¹]), QHolonomic.IsRecurrencePolynomial t J α) ∧
        ∀ Δ : ℤ[T;T⁻¹],
          Alexander.IsNormalizedAlexanderPolynomial (Knot.torusKnot a b hab).complement Δ →
          (∃! P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion (Knot.torusKnot a b hab) Δ P) ∧
          ∀ P : ℕ → ℚ[T;T⁻¹],
            MelvinMorton.IsRozanskyExpansion (Knot.torusKnot a b hab) Δ P →
            ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ),
              (∀ m : ℤ, Odd m → 0 < m → IsTwoPowerIntegral c d (f m)) ∧
              (∀ (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
                ColoredJones.IsJonesFunction (Knot.torusKnot a b hab)
                  (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
                QHolonomic.IsRecurrencePolynomial t J α →
                  ∀ k : ℤ, operatorAction α (antisymmetrization f) k = 0) ∧
              (∀ k : ℤ,
                HasExpExpansion (antisymmetrization f k) (fun j => boundaryCoeff Δ P j k)) ∧
              ∀ (p : ℤ) (r : ℕ), p ≠ 0 → 0 < r → IsCoprime p (r : ℤ) →
                ∀ (n : ℕ) (w : Fin (n + 1) → ℤ), (Γ.attachChain v w).IsNegativeDefinite →
                  ChernSimons.IsSurgeryChain (p - r * (a * b)) r (List.ofFn w) →
                  ∃ (β : (Fin ((1 + (l₁ + 1) + (l₂ + 1)) + (n + 1)) → ℤ) → ℚ) (ε : ℤˣ) (e₀ : ℚ),
                    (∀ a, (Γ.attachChain v w).IsSpinCLabel a →
                      ∃ i : ℤ, β a = i + ((r : ℚ) - 1) / 2) ∧
                    (∀ a a', (Γ.attachChain v w).IsSpinCLabel a →
                      (Γ.attachChain v w).IsSpinCLabel a' →
                      ((∃ i : ℤ, β a - β a' = p * i) ↔
                        (Γ.attachChain v w).SameSpinCLabel a a')) ∧
                    (∀ i : ℤ, ∃ a, (Γ.attachChain v w).IsSpinCLabel a ∧
                      ∃ j : ℤ, β a = i + ((r : ℚ) - 1) / 2 + p * j) ∧
                    ∀ a, (Γ.attachChain v w).IsSpinCLabel a →
                      IsLaplaceDefined p r (β a) (surgerySeries r (antisymmetrization f)) ∧
                      ∀ e : ℚ, (Γ.attachChain v w).zhatCoeff a e = ((ε : ℤ) : ℚ) *
                        laplaceCoeff p r (β a) (surgerySeries r (antisymmetrization f))
                          (e - e₀) := by
  refine ⟨fun s Γ v K U hneg hKU hU => ?_, fun a b ha hb hab => ?_⟩
  · have hdet := hU.isPlumbedKnot.isUnit_det_linkingMatrix
    obtain ⟨φ, hφ⟩ := Plumbing.Graph.exists_plumbingSeries Γ v hneg hdet 1 0
    have hf := Plumbing.Graph.antisymmetrization_two_smul hdet hφ
    refine ⟨s, _, fun m => (2 : ℚ) • φ m, fun m _ _ =>
      Plumbing.Graph.isTwoPowerIntegral_two_smul hneg hdet (Or.inl rfl) hφ m,
      fun p r hp hr hpr n w hneg' hcoef => ?_⟩
    rw [hf]
    rw [← hKU 0] at hcoef
    exact Plumbing.Graph.surgery_formula hneg hdet (Or.inl rfl) hφ hp hr hpr w hneg'
      (hU.eq_seifertCoefficient hdet.ne_zero hr hcoef)
  obtain ⟨l₁, l₂, k₁, k₂, hlegs, hneg, U, hfr, hU⟩ :=
    FurtherTheory.exists_isPlumbedKnotComplement_torusKnot ha hb hab
  obtain ⟨K₀, hK₀, hsph⟩ := Braid.exists_isClosure_torusBraid b a hb (by omega) hab
  have hiso : K₀.toSphere.IsotopicB (Knot.torusKnot a b hab) := by
    rw [hsph]
    exact Knot.Link.IsotopicB.refl _
  set w : List (Fin (b - 1) × Bool) :=
    ((List.replicate a (List.finRange (b - 1))).flatten).map fun i => (i, true) with hwdef
  have hw : Braid.BraidGroup.mk b (FreeGroup.mk w) = Braid.torusBraid b a := by
    rw [hwdef, Braid.mk_map_true_eq_prod, Braid.torusBraid_natCast, List.map_flatten,
      List.map_replicate, List.prod_flatten, List.map_replicate, List.prod_replicate]
  have hhom : Braid.IsHomogeneous w := fun i => ⟨⟨true, List.mem_map.2 ⟨i, List.mem_flatten.2
    ⟨List.finRange (b - 1), List.mem_replicate.2 ⟨by omega, rfl⟩, List.mem_finRange _⟩, rfl⟩⟩,
    by simp [hwdef]⟩
  obtain ⟨hΔ!, hJ, hrec, hP⟩ := exists_series_of_isHomogeneous_proved
    (Knot.torusKnot a b hab) b w K₀ hhom (hw ▸ hK₀) hiso t ht
  refine ⟨l₁, l₂, k₁, k₂, Plumbing.twoLegStar k₁ k₂,
    Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1)),
    ⟨hlegs, (Plumbing.twoLegGraph_eq hlegs).symm⟩, rfl, hneg,
    ⟨U, fun i => Fin.fin_one_eq_zero i ▸ hfr, hU⟩, hΔ!, hJ, hrec, fun Δ hΔ =>
    ⟨(hP Δ hΔ).1, fun P hP' => ?_⟩⟩
  have hdet := hU.isPlumbedKnot.isUnit_det_linkingMatrix
  obtain ⟨σ, d₀, φ, hσ, hφ, hf⟩ := exists_torusCoeff_surgery ha hb hab hlegs hneg hdet
  obtain ⟨hint, hexp, hann⟩ := torusCoeff_isSeries hb ha (Nat.Coprime.symm (by
    simpa [Int.gcd_natCast_natCast] using hab)) (Knot.torusKnot a b hab) K₀ hK₀ hiso t ht Δ hΔ P hP'
  refine ⟨0, 0, torusCoeff b a, hint, hann, hexp, fun p r hp hr hpr n w hneg' hcoef => ?_⟩
  rw [hf]
  rw [← hfr] at hcoef
  exact Plumbing.Graph.surgery_formula hneg hdet hσ hφ hp hr hpr w hneg'
    (hU.eq_seifertCoefficient hdet.ne_zero hr hcoef)

end GukovManolescu
