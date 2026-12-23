import Canon.Homfly.Polynomial.Sanity
import Canon.Homfly.SymmetricColoured.Sanity
import Canon.Knot.Standard
import Canon.KnotsQuivers.ColouredHomology
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.FurtherTheory.ColouredEulerOne
import Canon.Lemmas.FurtherTheory.ColouredTrefoilTwo
import Canon.Lemmas.FurtherTheory.ColouredTwo.Factorisation
import Canon.Lemmas.FurtherTheory.ColouredTwo.TrefoilRow
import Canon.Lemmas.FurtherTheory.KRSSEuler.Main
import Canon.Lemmas.FurtherTheory.KRSSInvariance.Uniqueness
import Canon.Lemmas.FoamCategories.KRSS.BlockConjugation
import Canon.Lemmas.FoamCategories.KRSS.CableBraid
import Canon.Lemmas.FoamCategories.KRSS.CableStabilisation
import Canon.Lemmas.FoamCategories.KRSS.ColourOne
import Canon.Lemmas.FoamCategories.KRSS.ColouredValues
import Canon.Lemmas.FoamCategories.KRSS.Curl
import Canon.Lemmas.FoamCategories.KRSS.Positivity
import Canon.Lemmas.FoamCategories.KRSS.Superpolynomial
import Canon.Lemmas.FoamCategories.KRSS.SymmetrizerFamily
import Canon.Lemmas.FoamCategories.KRSS.TrefoilTwo
import Canon.Lemmas.FoamCategories.KRSS.TrefoilTwoValue
import Canon.Lemmas.FoamCategories.KRSS.Unknot

/-!
# Tests for reduced coloured homology

In every colour, and for every family of symmetrizers, the reduced homology of the unknot is one
copy of `ℚ` in normalised degree zero. So the constant function `1` is a reduced symmetric
superpolynomial of the unknot. A function that is not `1` at colour zero is none. Every knot has
such polynomials; the right-handed trefoil has in the colour one the three monomials of its
reduced superpolynomial, negative in `a`, and in the colour two among others `a⁻⁴ q⁻⁸` and
`a⁻⁴ q⁻² t⁻²`, which tell the symmetric colouring from the exterior one, and its row of Hochschild
degree zero is its unreduced one with the base variable killed. In the colour one the homology is
the reduced homology of the braid word. At `t = -1` the polynomials are, for every knot and colour,
the reduced HOMFLY-PT invariants coloured by symmetric powers. In every colour the polynomials are
invariants of the knot: both stabilisations and every conjugation keep them, so a knot has exactly
one sequence of them, given by each braid that closes to it.
-/

noncomputable section

namespace KnotsQuivers.ColouredHomologySanity

open Soergel
open scoped Manifold

variable {S : (l : ℕ) → BimoduleComplex ℚ l}

/-- The symmetrizer alone is of rank one: the unknot in colour `r` lives in the single tridegree
`(-r (r - 1), 0, r (r - 1))`. -/
theorem finrank_unknot (hS : IsSymmetrizerFamily S) {r : ℕ} (hr : 1 ≤ r) (a j b : ℤ) :
    Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r
        ([] : List (Fin (1 - 1) × Bool))) r a j b) =
      if a = -((r : ℤ) * (r - 1)) ∧ j = 0 ∧ b = (r : ℤ) * (r - 1) then 1 else 0 :=
  (FoamCat.finrank_reducedBlockHomology_unknot hS hr a j b).2

/-- The degree of the class of the unknot is zero in the normalised gradings, in every colour. -/
theorem colouredMonomial_unknot (r : ℕ) :
    colouredMonomial 1 0 r (-((r : ℤ) * (r - 1))) 0 ((r : ℤ) * (r - 1)) = 1 := by
  simp [colouredMonomial]

/-- The class of the unknot in colour two has degrees `(-2, 0, 2)` before normalisation and zero
after it. -/
theorem colouredMonomial_unknot_two : colouredMonomial 1 0 2 (-2) 0 2 = 1 := by
  simp [colouredMonomial]

/-- The three classes of the trefoil in the colour one have the monomials `a⁻² q² t⁻²`,
`a⁻² q⁻²` and `a⁻⁴ t⁻³`: the right-handed trefoil is negative in `a`. -/
theorem colouredMonomial_trefoil :
    colouredMonomial 2 3 1 (-3) 0 3 = AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (2 : ℤ) *
        AQTField.t ^ (-2 : ℤ) ∧
      colouredMonomial 2 3 1 1 0 1 = AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (-2 : ℤ) *
        AQTField.t ^ (0 : ℤ) ∧
      colouredMonomial 2 3 1 (-3) 1 1 = AQTField.a ^ (-4 : ℤ) * AQTField.q ^ (0 : ℤ) *
        AQTField.t ^ (-3 : ℤ) := by
  simp [colouredMonomial]

/-- The Poincaré polynomial of the unknot in every colour is `1`. -/
theorem poincare_unknot (hS : IsSymmetrizerFamily S) {r : ℕ} (hr : 1 ≤ r) :
    (∑ᶠ x : ℤ × ℤ × ℤ,
      Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r
        ([] : List (Fin (1 - 1) × Bool))) r x.1 x.2.1 x.2.2) •
          colouredMonomial 1 0 r x.1 x.2.1 x.2.2) = 1 := by
  rw [finsum_eq_single _ (-((r : ℤ) * (r - 1)), (0 : ℤ), (r : ℤ) * (r - 1))]
  · rw [finrank_unknot hS hr, if_pos ⟨rfl, rfl, rfl⟩, one_smul, colouredMonomial_unknot]
  · rintro ⟨a, j, b⟩ hx
    rw [finrank_unknot hS hr, if_neg, zero_smul]
    rintro ⟨h₁, h₂, h₃⟩
    exact hx (Prod.ext h₁ (Prod.ext h₂ h₃))

/-- Only one tridegree carries the homology of the unknot. -/
theorem nontrivial_unknot_iff (hS : IsSymmetrizerFamily S) {r : ℕ} (hr : 1 ≤ r) (a j b : ℤ) :
    Nontrivial (ReducedBlockHomology (colouredComplex S r
        ([] : List (Fin (1 - 1) × Bool))) r a j b) ↔
      a = -((r : ℤ) * (r - 1)) ∧ j = 0 ∧ b = (r : ℤ) * (r - 1) := by
  have := (FoamCat.finrank_reducedBlockHomology_unknot hS hr a j b).1
  rw [← Module.finrank_pos_iff (R := ℚ), finrank_unknot hS hr]
  split_ifs with h <;> simp [h]

/-- Real example: the constant function `1` is a reduced symmetric superpolynomial of the
unknot. -/
theorem isReducedSymmetricSuperpolynomial_unknot :
    IsReducedSymmetricSuperpolynomial Knot.unknot fun _ => 1 := by
  obtain ⟨S₀, hS₀, -⟩ := FoamCat.exists_isSymmetrizerFamily ℚ
  refine ⟨rfl, ⟨S₀, hS₀⟩, 1, [], ?_, fun r hr S hS => ⟨fun a j b =>
    (FoamCat.finrank_reducedBlockHomology_unknot hS hr a j b).1, ?_, ?_⟩⟩
  · rw [← FreeGroup.one_eq_mk, map_one]
    exact Braid.ClosedBraid.isClosure_one_unknot
  · exact Set.Finite.subset (Set.finite_singleton
      (-((r : ℤ) * (r - 1)), (0 : ℤ), (r : ℤ) * (r - 1))) fun x hx => by
        obtain ⟨h₁, h₂, h₃⟩ := (nontrivial_unknot_iff hS hr x.1 x.2.1 x.2.2).1 hx
        simp [Prod.ext_iff, h₁, h₂, h₃]
  · rw [← FreeGroup.one_eq_mk, map_one, map_one, toAdd_one]
    exact (poincare_unknot hS hr).symm

/-- Real example: every knot has Poincaré polynomials of its reduced coloured homology. -/
theorem exists_isReducedSymmetricSuperpolynomial
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ P, IsReducedSymmetricSuperpolynomial L P :=
  FoamCat.exists_isReducedSymmetricSuperpolynomial L

/-- The right-handed trefoil, the closure of `σ ^ 3`, has in the colour one
`a⁻² q² t⁻² + a⁻² q⁻² + a⁻⁴ t⁻³`. -/
theorem trefoil_homology {S : (l : ℕ) → BimoduleComplex ℚ l} (hS : IsSymmetrizerFamily S) :
    (∑ᶠ x : ℤ × ℤ × ℤ, Module.finrank ℚ (ReducedBlockHomology (colouredComplex S 1
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) 1 x.1 x.2.1 x.2.2) •
          colouredMonomial 2 3 1 x.1 x.2.1 x.2.2) =
      AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (2 : ℤ) * AQTField.t ^ (-2 : ℤ) +
        AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (-2 : ℤ) +
          AQTField.a ^ (-4 : ℤ) * AQTField.t ^ (-3 : ℤ) :=
  FoamCat.finsum_colouredMonomial_trefoil hS

/-- The right-handed trefoil has such polynomials. -/
theorem trefoil_value : ∃ P, IsReducedSymmetricSuperpolynomial Knot.rightTrefoil P ∧
    P 1 = AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (2 : ℤ) * AQTField.t ^ (-2 : ℤ) +
        AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (-2 : ℤ) +
          AQTField.a ^ (-4 : ℤ) * AQTField.t ^ (-3 : ℤ) := by
  obtain ⟨S, hS, -⟩ := FoamCat.exists_isSymmetrizerFamily ℚ
  have hL : Braid.IsClosure (Braid.BraidGroup.mk 2
      (FreeGroup.mk (List.replicate 3 ((0 : Fin (2 - 1)), true)))) Knot.rightTrefoil := by
    rw [show FreeGroup.mk (List.replicate 3 ((0 : Fin (2 - 1)), true)) = FreeGroup.of 0 ^ 3 from
      rfl, map_pow, Braid.BraidGroup.mk_of]
    exact Braid.ClosedBraid.isClosure_rightTrefoil
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk (List.replicate 3 ((0 : Fin (2 - 1)), true))))) = 3 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    rfl
  refine ⟨fun r => if r = 0 then 1 else ∑ᶠ x : ℤ × ℤ × ℤ,
    Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r
      (List.replicate 3 ((0 : Fin (2 - 1)), true))) r x.1 x.2.1 x.2.2) •
      colouredMonomial 2 3 r x.1 x.2.1 x.2.2,
    FoamCat.isReducedSymmetricSuperpolynomial_of_isClosure hS _ hL (if_pos rfl)
      fun r hr => (if_neg (by omega)).trans (by rw [he]),
    (if_neg one_ne_zero).trans (trefoil_homology hS)⟩

/-- The unknot has the value `1` alone in the colour one, whatever braid presents it. -/
theorem unknot_value_one : ∀ P, IsReducedSymmetricSuperpolynomial Knot.unknot P → P 1 = 1 :=
  fun _ h => FoamCat.superpolynomial_one_unique h isReducedSymmetricSuperpolynomial_unknot

/-- In the colour one every braid closing to a knot gives the same value, and for the
right-handed trefoil it is the superpolynomial of the source's trefoil with `a` and `t` inverted. -/
theorem trefoil_value_one {P : ℕ → AQTField}
    (h : IsReducedSymmetricSuperpolynomial Knot.rightTrefoil P) :
    P 1 = AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (2 : ℤ) * AQTField.t ^ (-2 : ℤ) +
        AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (-2 : ℤ) +
          AQTField.a ^ (-4 : ℤ) * AQTField.t ^ (-3 : ℤ) := by
  obtain ⟨Q, hQ, e⟩ := trefoil_value
  exact (FoamCat.superpolynomial_one_unique h hQ).trans e

/-- The source's grading at the right-handed trefoil: once the degree in `q` is added to that in
`t`, the three degrees are `(-a, -q, -t)` for the monomials `a² q⁻²`, `a² q² t²` and `a⁴ t³` of
p.9, whose trefoil is the mirror image. -/
theorem trefoil_value_one_source_grading {P : ℕ → AQTField}
    (h : IsReducedSymmetricSuperpolynomial Knot.rightTrefoil P) :
    P 1 = ∑ d ∈ ({((2 : ℤ), (-2 : ℤ), (0 : ℤ)), (2, 2, 2), (4, 0, 3)} : Finset (ℤ × ℤ × ℤ)),
      AQTField.a ^ (-d.1) * AQTField.q ^ (-d.2.1) * AQTField.t ^ (-d.2.2 - (-d.2.1)) := by
  rw [trefoil_value_one h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num
  ring

/-- Elias–Hogancamp's gradings: with their `q`, `a` and `t` at `t² / q²`, `a⁻² / t` and `q²`, the
right-handed trefoil has in the colour one their reduced superpolynomial
`a (t q)^(-1/2) (q + t + a)`, the factor `(t q)^(1/2)` being `t`. -/
theorem trefoil_value_one_geometric {P : ℕ → AQTField}
    (h : IsReducedSymmetricSuperpolynomial Knot.rightTrefoil P) :
    P 1 = (AQTField.a ^ (-2 : ℤ) / AQTField.t) * AQTField.t⁻¹ *
      (AQTField.t ^ 2 / AQTField.q ^ 2 + AQTField.q ^ 2 + AQTField.a ^ (-2 : ℤ) / AQTField.t) := by
  rw [trefoil_value_one h]
  have ht : (AQTField.t : AQTField) ≠ 0 := RatFunc.X_ne_zero
  have ha : (AQTField.a : AQTField) ≠ 0 :=
    (map_ne_zero AQTField.ofAQ).2 (Units.ne_zero _)
  have hq : (AQTField.q : AQTField) ≠ 0 :=
    (map_ne_zero AQTField.ofAQ).2 (Units.ne_zero _)
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- The source's grading for every knot in the colour one: once the degree in `q` is added to that
in `t`, the degrees are minus those of the reduced homology of a word closing to it. -/
theorem colour_one_source_grading {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hS : IsSymmetrizerFamily S) {P : ℕ → AQTField} (h : IsReducedSymmetricSuperpolynomial L P) :
    ∃ (n : ℕ) (hn : 0 < n) (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L ∧
      P 1 = ∑ᶠ d : ℤ × ℤ × ℤ, Module.finrank ℚ ↥(reducedPiece ℚ n w ⟨0, hn⟩ d.1 d.2.1 d.2.2) •
        (AQTField.a ^ (-d.1) * AQTField.q ^ (-d.2.1) *
          AQTField.t ^ (-d.2.2 - (-d.2.1))) := by
  obtain ⟨-, -, n, w, hL, hw⟩ := h
  have hn : 0 < n := by
    obtain ⟨-, -, -, ⟨f, -⟩, -⟩ := hL
    exact (f 0).pos
  refine ⟨n, hn, w, hL, ?_⟩
  rw [(hw 1 le_rfl S hS).2.2, FoamCat.finsum_colouredMonomial_one hS hn w rfl]
  exact finsum_congr fun d => by rw [show -d.2.2 - -d.2.1 = d.2.1 - d.2.2 by ring]

/-- At `t = -1` the value of the right-handed trefoil in the colour one is its reduced HOMFLY-PT
invariant. -/
theorem trefoil_at_minus_one {P : ℕ → Homfly.AQField}
    (hP : Homfly.IsReducedSymmetricColouredHomfly Knot.rightTrefoil P) :
    AQTField.ofAQ (P 1) =
      AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (2 : ℤ) * (-1) ^ (-2 : ℤ) +
        AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (-2 : ℤ) +
          AQTField.a ^ (-4 : ℤ) * (-1) ^ (-3 : ℤ) := by
  rw [Homfly.SymmetricColouredSanity.rightTrefoil_reduced_colour_one hP]
  simp only [AQTField.a, AQTField.q, zpow_neg, zpow_ofNat, map_sub, map_add, map_div₀,
    map_pow, map_one, map_inv₀]
  ring

/-- Real value in the colour two: the word `σ ^ 3` of the right-handed trefoil has, for every
family, classes with the monomials `a⁻⁴ q⁻⁸` and `a⁻⁴ q⁻² t⁻²`; with exterior powers in place of
symmetric ones the exponents of `q` of these terms would be `8` and `2`. -/
theorem trefoil_colour_two (hS : IsSymmetrizerFamily S) :
    (Nontrivial (ReducedBlockHomology (colouredComplex S 2
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) 2 (-2) 0 6) ∧
      colouredMonomial 2 3 2 (-2) 0 6 = AQTField.a ^ (-4 : ℤ) * AQTField.q ^ (-8 : ℤ)) ∧
    (Nontrivial (ReducedBlockHomology (colouredComplex S 2
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) 2 (-8) 0 10) ∧
      colouredMonomial 2 3 2 (-8) 0 10 =
        AQTField.a ^ (-4 : ℤ) * AQTField.q ^ (-2 : ℤ) * AQTField.t ^ (-2 : ℤ)) := by
  obtain ⟨-, h₁, -, h₂⟩ := FoamCat.colouredMonomial_trefoilTwo
  exact ⟨⟨FoamCat.nontrivial_trefoilTwo hS (x := (-2, 6)) (by simp), by simpa using h₂⟩,
    FoamCat.nontrivial_trefoilTwo hS (x := (-8, 10)) (by simp), h₁⟩

/-- Real value of the notion in the colour two: the superpolynomial of the right-handed trefoil
has the term `a⁻⁴ q⁻⁸`, so `P 2` is neither `1`, nor the square of `P 1`, nor a polynomial with
only the exponents of `q` of the exterior colouring. -/
theorem trefoil_value_two {P : ℕ → AQTField}
    (hP : IsReducedSymmetricSuperpolynomial Knot.rightTrefoil P) :
    ∀ (s : Finset (ℤ × ℤ × ℤ)) (d : ℤ × ℤ × ℤ → ℤ), ((-4 : ℤ), (-8 : ℤ), (0 : ℤ)) ∉ s →
      P 2 ≠ ∑ y ∈ s, d y • FoamCat.laurentMonomial y := by
  obtain ⟨Q, hQ, h⟩ := FoamCat.exists_superpolynomial_rightTrefoil_two
  rwa [(FurtherTheory.existsUnique_isReducedSymmetricSuperpolynomial _).unique hP hQ]

/-- **Invariance.** Every knot has exactly one superpolynomial sequence. -/
theorem existsUnique_superpolynomial (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃! P, IsReducedSymmetricSuperpolynomial L P :=
  FurtherTheory.existsUnique_isReducedSymmetricSuperpolynomial L

/-- **Invariance.** The one braid of the definition stands for all: whichever braid closing to the
knot and whichever family of symmetrizers are taken, the graded dimensions of their reduced
homology in the framing zero gradings are the superpolynomials, and they determine them. -/
theorem iff_every_word {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hS : IsSymmetrizerFamily S) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) (P : ℕ → AQTField) :
    IsReducedSymmetricSuperpolynomial L P ↔ P 0 = 1 ∧ ∀ r : ℕ, 1 ≤ r →
      P r = ∑ᶠ x : ℤ × ℤ × ℤ,
        Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r w) r x.1 x.2.1 x.2.2) •
          colouredMonomial n (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
            (Braid.BraidGroup.mk n (FreeGroup.mk w)))) r x.1 x.2.1 x.2.2 :=
  FurtherTheory.isReducedSymmetricSuperpolynomial_iff_of_isClosure hS hL P

/-- **Stabilisation.** For words `u`, `v` with `u v` closing to a knot the homology of `u σ v` on
one strand more, `σ` the last crossing, is in every colour and tridegree that of `u v` moved by
`(r², 0, -r²)`, and for `σ⁻¹` by `(4r - r², -r, r² - r)`; the monomials agree. -/
theorem stabilisation_every_degree (hS : IsSymmetrizerFamily S) {r n : ℕ} (hr : 1 ≤ r)
    (hn : 1 ≤ n) (u v : List (Fin (n - 1) × Bool))
    (huv : ∀ i j : Fin n, (Braid.strandPerm (u ++ v)).SameCycle i j) (x a j b : ℤ) :
    (Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r (FoamCat.addStrand u ++
          ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), true) :: FoamCat.addStrand v)) r a j b) =
        Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r (u ++ v)) r (a + r ^ 2) j
          (b - r ^ 2)) ∧
      colouredMonomial (n + 1) (x + 1) r a j b =
        colouredMonomial n x r (a + r ^ 2) j (b - r ^ 2)) ∧
    (Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r (FoamCat.addStrand u ++
          ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), false) :: FoamCat.addStrand v)) r a j b) =
        Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r (u ++ v)) r
          (a + (4 * (r : ℤ) - r ^ 2)) (j - r) (b + ((r : ℤ) ^ 2 - r))) ∧
      colouredMonomial (n + 1) (x - 1) r a j b =
        colouredMonomial n x r (a + (4 * (r : ℤ) - r ^ 2)) (j - r) (b + ((r : ℤ) ^ 2 - r))) := by
  have h := fun e => (FurtherTheory.reducedBlockHomology_middleStabilisation hS hr hn u v huv e
    a j b).some.finrank_eq
  have h' := fun e => FurtherTheory.colouredMonomial_middleStabilisation n x r e a j b
  have ht : FurtherTheory.stabilisationShift r true = ((r : ℤ) ^ 2, 0, -(r : ℤ) ^ 2) := rfl
  have hf : FurtherTheory.stabilisationShift r false =
      (4 * (r : ℤ) - (r : ℤ) ^ 2, -(r : ℤ), (r : ℤ) ^ 2 - (r : ℤ)) := rfl
  have h₂ := h' true
  have h₄ := h' false
  simp only [ht, hf, if_true, Bool.false_eq_true, if_false, add_zero, ← sub_eq_add_neg] at h₂ h₄
  refine ⟨⟨?_, h₂⟩, ?_, h₄⟩
  · rw [show b - (r : ℤ) ^ 2 = b + -(r : ℤ) ^ 2 from sub_eq_add_neg _ _]
    have h₁ := h true
    rw [ht, add_zero] at h₁
    exact h₁
  · rw [show j - (r : ℤ) = j + -(r : ℤ) from sub_eq_add_neg _ _]
    have h₃ := h false
    rw [hf] at h₃
    exact h₃

/-- **Conjugation.** In every colour a braid whose closure is a knot and all its conjugates,
also those moving the base strand, have the same graded dimension. -/
theorem conjugation_every_braid (hS : IsSymmetrizerFamily S) {r n : ℕ} (hr : 1 ≤ r)
    (g w : List (Fin (n - 1) × Bool))
    (hw : ∀ i j : Fin n, (Braid.strandPerm w).SameCycle i j) :
    FurtherTheory.colouredValue S r (g ++ w ++ FreeGroup.invRev g) =
      FurtherTheory.colouredValue S r w := by
  rw [← FurtherTheory.braidValue_mk, ← FurtherTheory.braidValue_mk, ← FreeGroup.mul_mk,
    ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_mul, map_inv]
  exact FurtherTheory.braidValue_conj hS hr ((FurtherTheory.isCyclicBraid_mk_iff w).2 hw) _

/-- The unknot has the value `1` in every colour, whatever braid presents it. -/
theorem unknot_value {P : ℕ → AQTField} (h : IsReducedSymmetricSuperpolynomial Knot.unknot P) :
    P = fun _ => 1 :=
  (existsUnique_superpolynomial _).unique h isReducedSymmetricSuperpolynomial_unknot

/-- **Reduced HOMFLY-PT at `t = -1`.** For every knot the colour one is its HOMFLY-PT polynomial
at `l = a⁻¹`, `m = q - q⁻¹`, normalised at the unknot to `1`. -/
theorem colour_one_at_minus_one {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {P : ℕ → AQTField} (h : IsReducedSymmetricSuperpolynomial L P) :
    RatFunc.eval (RingHom.id Homfly.AQField) (-1) (P 1) =
      FurtherTheory.ColouredEulerOne.polynomialValue (Homfly.polynomial (n := 0) L.toSphere) :=
  FurtherTheory.ColouredEulerOne.eval_neg_one_superpolynomial_one h

/-- The source's `3₁` is the left-handed trefoil: at `t = -1` its value in the colour one is
`a² q⁻² + a² q² - a⁴`, the source's superpolynomial of `3₁` there. -/
theorem leftTrefoil_at_minus_one {P : ℕ → AQTField}
    (h : IsReducedSymmetricSuperpolynomial Knot.leftTrefoil P) :
    RatFunc.eval (RingHom.id Homfly.AQField) (-1) (P 1) =
      (Homfly.AQField.a : Homfly.AQField) ^ 2 / (Homfly.AQField.q : Homfly.AQField) ^ 2 +
        (Homfly.AQField.a : Homfly.AQField) ^ 2 * (Homfly.AQField.q : Homfly.AQField) ^ 2 -
          (Homfly.AQField.a : Homfly.AQField) ^ 4 := by
  rw [colour_one_at_minus_one h, Homfly.PolynomialSanity.polynomial_leftTrefoil,
    FurtherTheory.ColouredEulerOne.polynomialValue]
  have hq : (Homfly.AQField.q : Homfly.AQField) ≠ 0 := Units.ne_zero _
  have ha : (Homfly.AQField.a : Homfly.AQField) ≠ 0 := Units.ne_zero _
  simp only [map_add, map_sub, map_mul, map_ofNat, LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- **Decategorification.** For every knot and every colour `r` the value at `t = -1` is its
reduced HOMFLY-PT invariant coloured by the `r`-th symmetric power, in framing zero. -/
theorem colour_at_minus_one {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {P : ℕ → AQTField} {PH : ℕ → Homfly.AQField} (h : IsReducedSymmetricSuperpolynomial L P)
    (hPH : Homfly.IsReducedSymmetricColouredHomfly L PH) (r : ℕ) :
    RatFunc.eval (RingHom.id Homfly.AQField) (-1) (P r) = PH r :=
  FurtherTheory.KRSSEuler.eval_neg_one_eq_reducedHomfly h hPH r

/-- The source's `3₁` in the colour two: at `t = -1` the value of the right-handed trefoil is
KRSS's formula for the left-handed one at `r = 2` with `a` and `q` inverted, all three rows. -/
theorem rightTrefoil_colour_two_at_minus_one {P : ℕ → AQTField}
    (h : IsReducedSymmetricSuperpolynomial Knot.rightTrefoil P) :
    RatFunc.eval (RingHom.id Homfly.AQField) (-1) (P 2) =
      ((Homfly.AQField.q : Homfly.AQField) ^ 4 + (Homfly.AQField.q : Homfly.AQField)⁻¹ ^ 2 +
          (Homfly.AQField.q : Homfly.AQField)⁻¹ ^ 4 + (Homfly.AQField.q : Homfly.AQField)⁻¹ ^ 8) /
            (Homfly.AQField.a : Homfly.AQField) ^ 4 -
        (1 + (Homfly.AQField.q : Homfly.AQField)⁻¹ ^ 2 + (Homfly.AQField.q : Homfly.AQField)⁻¹ ^ 6 +
          (Homfly.AQField.q : Homfly.AQField)⁻¹ ^ 8) / (Homfly.AQField.a : Homfly.AQField) ^ 6 +
        (Homfly.AQField.q : Homfly.AQField)⁻¹ ^ 6 / (Homfly.AQField.a : Homfly.AQField) ^ 8 := by
  obtain ⟨PH, hPH⟩ :=
    QuiverSeries.SkeinModel.exists_isReducedSymmetricColouredHomfly Knot.rightTrefoil
  rw [colour_at_minus_one h hPH, FurtherTheory.rightTrefoil_reduced_colour_two hPH]

/-- **Reduced is unreduced divided by the unknot**, for the trefoil in the colour two and
Hochschild degree zero: the triply graded homology of the coloured trefoil has the ranks of four
copies of the coloured unknot's, moved to the four classes of the reduced homology, which at
`t = -1` are exactly the row in `a⁻⁴` of its reduced `S²` HOMFLY-PT invariant. -/
theorem trefoil_colour_two_reduction (hS : IsSymmetrizerFamily S) (a b : ℤ) :
    (Module.finrank ℚ (HHH (colouredComplex S 2
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) a 0 b) =
      ∑ x ∈ ({(-14, 14), (-8, 10), (-6, 8), (-2, 6)} : Finset (ℤ × ℤ)),
        Module.finrank ℚ (HHH (colouredComplex S 2 ([] : List (Fin (1 - 1) × Bool)))
          (a - (x.1 + 2)) 0 (b - (x.2 - 2)))) ∧
    RatFunc.eval (RingHom.id Homfly.AQField) (-1)
        (∑ x ∈ ({(-14, 14), (-8, 10), (-6, 8), (-2, 6)} : Finset (ℤ × ℤ)),
          colouredMonomial 2 3 2 x.1 0 x.2) =
      ((Homfly.AQField.q : Homfly.AQField) ^ 4 + (Homfly.AQField.q : Homfly.AQField)⁻¹ ^ 2 +
        (Homfly.AQField.q : Homfly.AQField)⁻¹ ^ 4 + (Homfly.AQField.q : Homfly.AQField)⁻¹ ^ 8) /
          (Homfly.AQField.a : Homfly.AQField) ^ 4 :=
  ⟨(FurtherTheory.finrank_HHH_trefoilTwo_eq_sum_unknot hS a b).trans
      (Finset.sum_congr (by decide) fun _ _ => rfl),
    FurtherTheory.eval_neg_one_trefoilTwo_row⟩

/-- **The reduced row.** In Hochschild degree zero the reduced homology of the trefoil in the colour
two is its unreduced one with the base variable killed: at every even homological degree its rank
less that one degree lower is one at the four classes of `trefoil_colour_two_reduction` and zero
elsewhere. -/
theorem trefoil_colour_two_row (hS : IsSymmetrizerFamily S) (a b : ℤ) (hb : Even b) :
    (Module.finrank ℚ (ReducedBlockHomology (colouredComplex S 2
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) 2 a 0 b) : ℤ) -
      Module.finrank ℚ (ReducedBlockHomology (colouredComplex S 2
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) 2 a 0 (b - 1)) =
      if (a, b) ∈ ({(-14, 14), (-8, 10), (-6, 8), (-2, 6)} : Finset (ℤ × ℤ)) then 1 else 0 :=
  FurtherTheory.finrank_trefoilTwo_reduced_sub hS a b hb

/-- **Reduced from unreduced.** In every colour and for every word the reduced homology of
Hochschild degree zero lies in a long exact sequence with two copies of the unreduced homology,
the second moved by the degree of the base variable that is killed and one homological degree. -/
theorem reduced_exact_sequence (hS : IsSymmetrizerFamily S) {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) (a : ℤ) :
    ∃ (α : ∀ b, HHH (colouredComplex S r w) a 0 b →ₗ[ℚ]
        ReducedBlockHomology (colouredComplex S r w) r a 0 b)
      (β : ∀ b, ReducedBlockHomology (colouredComplex S r w) r a 0 b →ₗ[ℚ]
        HHH (colouredComplex S r w) (a - 2) 0 (b + 1))
      (δ : ∀ b, HHH (colouredComplex S r w) (a - 2) 0 (b + 1) →ₗ[ℚ]
        HHH (colouredComplex S r w) a 0 (b + 1)),
      (∀ b, Function.Exact (α b) (β b)) ∧ (∀ b, Function.Exact (β b) (δ b)) ∧
        ∀ b, Function.Exact (δ b) (α (b + 1)) := by
  obtain ⟨K, hK, hfree⟩ := FoamCat.exists_isSymmetrizerFamily ℚ
  have h : BimoduleComplex.HtpyEquiv (colouredComplex S r w) (colouredComplex K r w) :=
    (BimoduleComplex.HtpyEquiv.refl (rouquierEH ℚ (n * r) (cableWord r w))).tensor
      ((FoamCat.htpyEquiv_of_isSymmetrizerFamily hS hK r hr).extendTo
        (Nat.le_mul_of_pos_left r hn))
  obtain ⟨e⟩ := id h
  let eR := fun b => FoamCat.reducedBlockHomologyEquiv r e a 0 b
  let eH := fun b => (BimoduleComplex.HtpyEquiv.sim h a 0 b).some
  let eS := fun b => ((HHH.nonempty_linearEquiv_shift (colouredComplex K r w) 2 (-1) a 0 b _ _ rfl
    (sub_neg_eq_add b 1).symm).some).trans
      (BimoduleComplex.HtpyEquiv.sim h (a - 2) 0 (b + 1)).some.symm
  have hX : (colouredComplex K r w).RightFree :=
    (rightFree_rouquierEH _).tensor ((hfree r).extendTo (Nat.le_mul_of_pos_left r hn))
  obtain ⟨α, β, δ, h1, h2, h3⟩ := FurtherTheory.exists_reduced_exact (Nat.mul_pos hn hr) hX r a
  refine ⟨fun b => (eR b).symm.toLinearMap ∘ₗ α b ∘ₗ (eH b).toLinearMap,
    fun b => (eS b).toLinearMap ∘ₗ β b ∘ₗ (eR b).toLinearMap,
    fun b => (eH (b + 1)).symm.toLinearMap ∘ₗ δ b ∘ₗ (eS b).symm.toLinearMap,
    fun b => ?_, fun b => ?_, fun b => ?_⟩
  · refine (Function.Exact.iff_of_ladder_linearEquiv (e₁ := (eH b).symm) (e₂ := (eR b).symm)
      (e₃ := eS b) ?_ ?_).mpr (h1 b) <;> ext x <;> simp
  · refine (Function.Exact.iff_of_ladder_linearEquiv (e₁ := (eR b).symm) (e₂ := eS b)
      (e₃ := (eH (b + 1)).symm) ?_ ?_).mpr (h2 b) <;> ext x <;> simp
  · refine (Function.Exact.iff_of_ladder_linearEquiv (e₁ := eS b) (e₂ := (eH (b + 1)).symm)
      (e₃ := (eR (b + 1)).symm) ?_ ?_).mpr (h3 b) <;> ext x <;> simp

/-- In the colour one this is the reduced homology of the braid word at the first strand, in the
degrees `a = 2 j - n + e + 1`, `q = a' + 2 j + n - 1` and `t = j - b + e`. -/
theorem colour_one {S : (l : ℕ) → BimoduleComplex ℚ l} (hS : IsSymmetrizerFamily S) {n : ℕ}
    (hn : 0 < n) (w : List (Fin (n - 1) × Bool)) (a' j b : ℤ) :
    Nonempty (ReducedBlockHomology (colouredComplex S 1 w) 1 a' j b ≃ₗ[ℚ]
      ↥(reducedPiece ℚ n w ⟨0, hn⟩
        (2 * j - n + Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
          (Braid.BraidGroup.mk n (FreeGroup.mk w))) + 1) (a' + 2 * j + n - 1)
        (j - b + Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
          (Braid.BraidGroup.mk n (FreeGroup.mk w)))))) :=
  FoamCat.nonempty_colouredOne_equiv_reducedPiece hS hn w rfl rfl rfl rfl

/-- The choice of the family is harmless. -/
theorem family_independent {S S' : (l : ℕ) → BimoduleComplex ℚ l} (hS : IsSymmetrizerFamily S)
    (hS' : IsSymmetrizerFamily S') {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (colouredComplex S r w) r a j b ≃ₗ[ℚ]
      ReducedBlockHomology (colouredComplex S' r w) r a j b) :=
  FoamCat.reducedBlockHomology_equiv_of_isSymmetrizerFamily hS hS' hr hn w a j b

/-- The choice of the word of a braid is harmless. -/
theorem word_independent (S : (l : ℕ) → BimoduleComplex ℚ l) {r n : ℕ}
    {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (colouredComplex S r w) r a j b ≃ₗ[ℚ]
      ReducedBlockHomology (colouredComplex S r w') r a j b) :=
  FoamCat.reducedBlockHomology_equiv_of_mk_eq S h a j b

/-- In every colour the value does not change when the braid is conjugated by a braid that fixes
the base strand: the homology of `v w v⁻¹` is that of `w` in each tridegree. -/
theorem conjugation_independent (hS : IsSymmetrizerFamily S) {r n : ℕ} (hr : 1 ≤ r)
    (v w : List (Fin (n - 1) × Bool)) (hv : ∀ x ∈ v, 1 ≤ x.1.val) (a j b : ℤ) :
    Module.finrank ℚ
        (ReducedBlockHomology (colouredComplex S r (v ++ w ++ FreeGroup.invRev v)) r a j b) =
      Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r w) r a j b) :=
  (FoamCat.reducedBlockHomology_equiv_of_conj hr hS v w hv a j b).some.finrank_eq

/-- In every colour the part of Hochschild degree zero of the value does not change under a
positive stabilisation of a braid that closes to a knot: the graded dimensions agree after the
shift by `(-r², r²)`, and so do the monomials. -/
theorem stabilisation_independent (hS : IsSymmetrizerFamily S) {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) (hw : ∀ i j : Fin n, (Braid.strandPerm w).SameCycle i j)
    (e a b : ℤ) :
    Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r
          (FoamCat.addStrand w ++ [((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), true)])) r a 0 b) =
        Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r w) r (a + r ^ 2) 0
          (b - r ^ 2)) ∧
      colouredMonomial (n + 1) (e + 1) r a 0 b =
        colouredMonomial n e r (a + r ^ 2) 0 (b - r ^ 2) :=
  ⟨(FoamCat.reducedBlockHomology_stabilisation_equiv hS hr hn w hw a b).some.finrank_eq,
    FoamCat.colouredMonomial_stabilisation e r a b⟩

/-- The choice of the family is harmless in the definition: for any one family and any braid word
closing to a knot, the Poincaré polynomials computed with them in every colour form a reduced
symmetric superpolynomial. -/
theorem of_one_family {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hS : IsSymmetrizerFamily S) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    IsReducedSymmetricSuperpolynomial L fun r => if r = 0 then 1 else ∑ᶠ x : ℤ × ℤ × ℤ,
      Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r w) r x.1 x.2.1 x.2.2) •
        colouredMonomial n (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
          (Braid.BraidGroup.mk n (FreeGroup.mk w)))) r x.1 x.2.1 x.2.2 :=
  FoamCat.isReducedSymmetricSuperpolynomial_of_isClosure hS w hL (if_pos rfl)
    fun r hr => if_neg (by omega)

/-- The unknot drawn as the closure of one positive crossing of two strands has in Hochschild
degree zero one class in every colour, and its monomial is `1`: the curl costs nothing in the
framing zero. -/
theorem curl_value (hS : IsSymmetrizerFamily S) {r : ℕ} (hr : 1 ≤ r) (a b : ℤ) :
    Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r
        ([(0, true)] : List (Fin (2 - 1) × Bool))) r a 0 b) =
        (if a = -((r : ℤ) * (2 * r - 1)) ∧ b = (r : ℤ) * (2 * r - 1) then 1 else 0) ∧
      colouredMonomial 2 1 r (-((r : ℤ) * (2 * r - 1))) 0 ((r : ℤ) * (2 * r - 1)) = 1 :=
  ⟨FoamCat.finrank_reducedBlockHomology_curl hS hr a b, FoamCat.colouredMonomial_curl r⟩

/-- In the colour two this class has the degrees `(-6, 0, 6)` before normalisation. -/
theorem colouredMonomial_curl_two : colouredMonomial 2 1 2 (-6) 0 6 = 1 := by
  simp [colouredMonomial]

/-- The regular bimodule in one variable, reduced at it, is one copy of `ℚ` in tridegree zero. -/
theorem nontrivial_regular_iff (a j b : ℤ) :
    Nontrivial (ReducedBlockHomology (regular ℚ 1) 1 a j b) ↔ a = 0 ∧ j = 0 ∧ b = 0 := by
  obtain ⟨e⟩ := FoamCat.nonempty_regularBlock_equiv (k := ℚ) a j b
  rw [e.toEquiv.nontrivial_congr]
  split_ifs with h
  · exact iff_of_true (Submodule.topEquiv.toEquiv.nontrivial_congr.2 inferInstance) h
  · exact iff_of_false (not_nontrivial _) h

/-- The negative curl: the class of raw degrees `(-6, 2, 0)` in the colour two has the monomial
`1`. -/
theorem colouredMonomial_negative_curl_two : colouredMonomial 2 (-1) 2 (-6) 2 0 = 1 := by
  simp [colouredMonomial]

/-- Non-example: negative values are no Poincaré polynomials. -/
theorem not_isReducedSymmetricSuperpolynomial_neg_one
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsReducedSymmetricSuperpolynomial L fun r => if r = 0 then 1 else -1 :=
  FoamCat.not_isReducedSymmetricSuperpolynomial_neg_one L

open scoped TensorProduct

/-- The product of the left polynomial and the swapped right one. -/
def swapMul : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ →+
    MvPolynomial (Fin 2) ℚ :=
  TensorProduct.liftAddHom (AddMonoidHom.mul.compr₂ (AddMonoidHom.id _) |>.compl₂
      (swapVar ℚ 2 0).toLinearMap.toAddMonoidHom) fun s f g => by
    change s.1 * f * swapVar ℚ 2 0 g = f * swapVar ℚ 2 0 (s.1 * g)
    rw [map_mul, show swapVar ℚ 2 0 s.1 = s.1 from s.2]
    ring

/-- The two actions of a variable differ on `1 ⊗ 1`, and so does the square of the difference. -/
theorem swapMul_theta (t : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ) :
    swapMul ((MvPolynomial.X 0 ⊗ₜ[invariants ℚ 2 0] 1) * t -
        (1 ⊗ₜ[invariants ℚ 2 0] MvPolynomial.X 0) * t) =
      (MvPolynomial.X 0 - MvPolynomial.X 1) * swapMul t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [map_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp [swapMul, swapVar, lo, hi]
    ring
  | add x y hx hy =>
    rw [mul_add, mul_add, add_sub_add_comm, map_add, hx, hy, map_add, mul_add]

/-- The difference of the variables is not zero. -/
theorem x_sub_ne_zero : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
  sub_ne_zero.2 fun h => by simpa using MvPolynomial.X_injective h

/-- On the bimodule of a crossing the two actions differ on `1 ⊗ 1`: with both strands in the
block nothing survives in its lowest degree. -/
theorem subsingleton_soergel :
    Subsingleton (ReducedBlockHomology (soergel ℚ 2 0) 2 (-1) 0 0) := by
  have hconst : ∀ p : ℤ, ∀ f ∈ polyPiece ℚ 2 p, f ≠ 0 → 0 ≤ p ∧
      (p = 0 → f = MvPolynomial.C (MvPolynomial.constantCoeff f)) := by
    intro p f hf hf0
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hf0
    have hp := hf hd
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at hp
    refine ⟨by omega, fun h => MvPolynomial.ext _ _ fun d' => ?_⟩
    rw [MvPolynomial.coeff_C]
    split_ifs with hd'
    · rw [← hd']
      rfl
    · by_contra hne
      have hp' := hf hne
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at hp'
      exact hd' (Finsupp.ext fun i => by fin_cases i <;> simp <;> omega)
  have hspan : soergelPiece ℚ 2 0 0 ≤ Submodule.span ℚ {1 ⊗ₜ[invariants ℚ 2 0] 1} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, f, g, hf, hg, rfl⟩
    rcases eq_or_ne f 0 with rfl | hf0
    · simp
    rcases eq_or_ne g 0 with rfl | hg0
    · simp
    obtain ⟨h1, h1'⟩ := hconst p f hf hf0
    obtain ⟨h2, h2'⟩ := hconst _ g hg hg0
    rw [h1' (by omega), h2' (by omega), ← MvPolynomial.algebraMap_eq,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hpiece : (soergel ℚ 2 0).piece (-1) 0 = soergelPiece ℚ 2 0 0 := by
    show (if (0 : ℤ) = 0 then soergelPiece ℚ 2 0 (-1 + 1) else ⊥) = _
    rw [if_pos rfl]
    norm_num
  have hz : ∀ z ∈ blockCycles (soergel ℚ 2 0) 2 (-1) 0 0, z = 0 := by
    intro z hz
    have hp := (FoamCat.mem_hochschildPiece_iff_of_block _ 2 le_rfl (-1) 0 0 z).1 hz.1.1
    rw [if_pos rfl, hpiece] at hp
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan hp)
    let t : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ :=
      FoamCat.blockTotalEquiv (soergel ℚ 2 0) 2 le_rfl z
    have ht : (soergel ℚ 2 0).theta 0 t = 0 :=
      (FoamCat.mem_blockInvariants_iff_of_block _ 2 le_rfl z).1 hz.1.2 0
    have h1 := ((swapMul_theta t).symm.trans (congrArg swapMul ht)).trans (map_zero swapMul)
    have hb : swapMul t = c • (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [show t = c • (1 ⊗ₜ 1) from hc.symm, TensorProduct.smul_tmul']
      simp [swapMul]
    rw [hb] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h x_sub_ne_zero
    · have hc0 : c = 0 := (smul_eq_zero.1 h).resolve_right one_ne_zero
      apply (FoamCat.blockTotalEquiv (soergel ℚ 2 0) 2 le_rfl).injective
      refine (show t = _ from ?_).trans (map_zero _).symm
      rw [← hc.trans (rfl : _ = t), hc0, zero_smul]
  refine ⟨fun x y => ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ y
  exact congrArg _ (Subtype.ext ((hz x hx).trans (hz y hy).symm))

/-- The variables outside a block of one among three are the last two. -/
theorem outsideBlock_three_one : outsideBlock 3 1 = {1, 2} := by
  decide

/-- The Laurent polynomials in `t` over `ℚ(a, q)`. -/
def IsLaurentInT (x : AQTField) : Prop :=
  ∃ (m : ℕ) (p : Polynomial Homfly.AQField),
    AQTField.t ^ m * x = algebraMap (Polynomial Homfly.AQField) AQTField p

/-- A superpolynomial is in every colour a Laurent polynomial in `t`. -/
theorem isLaurentInT_of_isReduced
    (K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) 1) (P : ℕ → AQTField)
    (h : IsReducedSymmetricSuperpolynomial K P) (r : ℕ) (hr : 1 ≤ r) : IsLaurentInT (P r) := by
  obtain ⟨⟨S, hfam⟩, n, w, -, hS⟩ := h.2
  obtain ⟨-, -, hP⟩ := hS r hr S hfam
  rw [hP]
  refine finsum_induction IsLaurentInT ⟨0, 0, by simp⟩ ?_ fun x => ?_
  · rintro u v ⟨m, p, hu⟩ ⟨l, p', hv⟩
    refine ⟨m + l, Polynomial.X ^ l * p + Polynomial.X ^ m * p', ?_⟩
    rw [map_add, map_mul, map_mul, ← hu, ← hv, map_pow, map_pow, RatFunc.algebraMap_X, AQTField.t]
    ring
  · generalize Module.finrank ℚ (ReducedBlockHomology (colouredComplex S r w) r x.1 x.2.1 x.2.2) = N
    rw [colouredMonomial]
    generalize (r : ℤ) * (n - 1) - r * _ - 2 * _ = A, -(_ : ℤ) = Q, x.1 + x.2.1 + x.2.2 + _ = T
    refine ⟨(-T).toNat, N • (Polynomial.C ((Homfly.AQField.a : Homfly.AQField) ^ A *
      (Homfly.AQField.q : Homfly.AQField) ^ Q) * Polynomial.X ^ T.toNat), ?_⟩
    have ht : AQTField.t ≠ 0 := RatFunc.X_ne_zero
    have hT : AQTField.t ^ (-T).toNat * AQTField.t ^ T = AQTField.t ^ T.toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ht]
      congr 1
      omega
    rw [map_nsmul, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul,
      map_zpow₀, map_zpow₀, ← AQTField.t, ← hT]
    simp only [AQTField.a, AQTField.q, AQTField.ofAQ, nsmul_eq_mul]
    ring

/-- Non-example: no knot has a superpolynomial that is `2` in colour zero. -/
theorem not_isReducedSymmetricSuperpolynomial_two
    (K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsReducedSymmetricSuperpolynomial K fun r => if r = 0 then 2 else 1 := fun h => by
  have : (2 : AQTField) = 1 := by simpa using h.1
  norm_num at this

end KnotsQuivers.ColouredHomologySanity

end
