/-
The square of a minus differential with extra exponents, and its splitting along a translate.
-/
import Canon.Lemmas.FloerAnalysis.LINK.ScalarSquare
import Canon.Lemmas.FloerAnalysis.MINUS.SquareZero
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap

/-!
# The square with extra exponents

Let the discs of index one of a path be finitely many and non-negative at the points off the
circles, and let the pairs over classes of index two between different generators be even.  With
exponents at any finite family `W` of such points the square of the differential is then diagonal,
and each monomial of a diagonal entry gives the multiplicities at `W` of a loop of index two.
Where triangles through a generator `θ` of a translate have an odd count of some exponent, the
entry of the diagram is the one of `θ` plus that of the translated diagram.

## Main definitions

* `FloerAnalysis.Link.SquareFacts`: finiteness, positivity and evenness.
* `FloerAnalysis.Link.squareScalar`: the diagonal entries of the square.

## Main results

* `FloerAnalysis.Link.SquareFacts.sq_single`: the square is diagonal.
* `FloerAnalysis.Link.SquareFacts.exists_class`: the monomials are loops of index two.
* `FloerAnalysis.Link.splitsAlong_of_triangles`: the splitting along a translate.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {D : PointedDiagram}
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {l : ℕ} {W : Fin l → D.Surface}

variable (D J) in
/-- Finitely many discs of index one, non-negative off the circles, and evenly many pairs over
every class of index two between different generators. -/
structure SquareFacts : Prop where
  /-- The discs of index one are finitely many. -/
  finite : ∀ x y : D.Generator, Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1)
  /-- The discs are non-negative off the circles. -/
  nonneg : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty →
    ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n → 0 ≤ n
  /-- The pairs between different generators are even. -/
  even : ∀ (x z : D.Generator), x ≠ z →
    ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
        (Nat.card (MinusDifferential.BrokenPair D J φ) : ZMod 2) = 0

variable (D J W) in
/-- The diagonal entries of the square of the differential with exponents at `W`. -/
def squareScalar (x : D.Generator) : MvPolynomial (Fin l) (ZMod 2) :=
  minusDifferential (range ∘ D.lower) (range ∘ D.upper) W J
    (minusDifferential (range ∘ D.lower) (range ∘ D.upper) W J (Finsupp.single x 1)) x

/-- **The square is diagonal.** -/
theorem SquareFacts.sq_single (h : SquareFacts D J)
    (hW : ∀ i, W i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (x : D.Generator) :
    minusDifferential (range ∘ D.lower) (range ∘ D.upper) W J
        (minusDifferential (range ∘ D.lower) (range ∘ D.upper) W J (Finsupp.single x 1)) =
      Finsupp.single x (squareScalar D J W x) := by
  classical
  refine Finsupp.ext fun z => ?_
  by_cases hxz : x = z
  · subst hxz
    rw [Finsupp.single_eq_same]
    rfl
  rw [Finsupp.single_eq_of_ne (Ne.symm hxz)]
  refine MvPolynomial.ext _ _ fun k => ?_
  rw [MvPolynomial.coeff_zero]
  exact MinusDifferential.coeff_comp_self_eq_zero_of_brokenPairs hW h.finite
    (fun a b φ hne i n hn => h.nonneg a b φ hne _ (hW i) n hn) x z k
    fun φ h2 _ => h.even x z hxz φ h2

/-- **The monomials are loops of index two.** -/
theorem SquareFacts.exists_class (h : SquareFacts D J)
    (hW : ∀ i, W i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (x : D.Generator)
    {e : Fin l →₀ ℕ} (he : e ∈ (squareScalar D J W x).support) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 ∧
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (W i) φ (e i) := by
  by_contra hno
  exact MvPolynomial.mem_support_iff.1 he
    (MinusDifferential.coeff_comp_self_eq_zero_of_brokenPairs hW h.finite
      (fun a b φ hne i n hn => h.nonneg a b φ hne _ (hW i) n hn) x x e
      fun φ h2 hm => absurd ⟨φ, h2, hm⟩ hno)

/-- A monomial gives the values at `W` of a function with one value on every region. -/
theorem SquareFacts.exists_regionwise (h : SquareFacts D J)
    (hW : ∀ i, W i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (x : D.Generator)
    {e : Fin l →₀ ℕ} (he : e ∈ (squareScalar D J W x).support) :
    ∃ g : D.Surface → ℤ,
      IsRegionwise (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) g ∧
        ∀ i, g (W i) = (e i : ℤ) := by
  obtain ⟨φ, -, hφ⟩ := h.exists_class hW x he
  obtain ⟨f, hf⟩ := exists_isDomain φ
  exact ⟨f, isRegionwise_of_isDomain D hf, fun i => ((hf _ (hW i) _).1 (hφ i)).symm⟩

section Triangle

variable {n : ℕ} (M : MultiDiagram n) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
  {Jij Jjk Jik : ℝ → ∀ p : SymmetricProductSpace M.Surface M.d,
    TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p}
  {K : ℂ → ∀ p : SymmetricProductSpace M.Surface M.d,
    TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p}
  {W : Fin l → M.Surface}

include hij hjk hik in
/-- **The splitting along a translate.**  Where triangles through `θ` join every generator of the
pair `(i, j)` to one of `(i, k)` with a non-zero entry, the diagonal of the square of the first
pair is that at `θ` plus that of the last pair. -/
theorem splitsAlong_of_triangles (hW : ∀ a c, W a ∉ range (M.curve i c) ∧
      W a ∉ range (M.curve j c) ∧ W a ∉ range (M.curve k c))
    (hE : MinusTriangle.Ends (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k)
      Jij Jjk Jik K W)
    (hSij : SquareFacts (M.pair i j hij) Jij) (hSjk : SquareFacts (M.pair j k hjk) Jjk)
    (hSik : SquareFacts (M.pair i k hik) Jik) (θ : M.Generator j k)
    (t : M.Generator i j → M.Generator i k)
    (hne : ∀ x, MinusTriangle.map (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k) W K
      (Finsupp.single x 1) (Finsupp.single θ 1) (t x) ≠ 0) :
    SplitsAlong (Manifold3.circleSet (M.curve i)) (Manifold3.circleSet (M.curve k)) W
      (squareScalar (M.pair i j hij) Jij W) := by
  have hoff : ∀ {a c : Fin n}, (a = i ∨ a = j ∨ a = k) → (c = i ∨ c = j ∨ c = k) → ∀ p,
      W p ∈ offCurves (range ∘ M.curve a) (range ∘ M.curve c) := by
    intro a c ha hc p h
    have key : ∀ b : Fin n, (b = i ∨ b = j ∨ b = k) → W p ∉ ⋃ s, range (M.curve b s) := by
      intro b hb hm
      obtain ⟨s, hs⟩ := mem_iUnion.1 hm
      obtain ⟨h1, h2, h3⟩ := hW p s
      rcases hb with rfl | rfl | rfl
      exacts [h1 hs, h2 hs, h3 hs]
    exact h.elim (key a ha) (key c hc)
  refine ⟨squareScalar (M.pair j k hjk) Jjk W θ,
    fun x => squareScalar (M.pair i k hik) Jik W (t x), fun x => ?_, fun x e he => ?_⟩
  · have h := add_eq_of_bilinear
      (MinusTriangle.map (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k) W K)
      (MinusTriangle.differential_map (M.isCurveFamily_curve i) (M.isCurveFamily_curve j)
        (M.isCurveFamily_curve k) (M.pair i j hij).crosses (M.pair j k hjk).crosses
        (M.pair i k hik).crosses hW hE)
      (hSij.sq_single (fun p => hoff (.inl rfl) (.inr (.inl rfl)) p) x)
      (hSjk.sq_single (fun p => hoff (.inr (.inl rfl)) (.inr (.inr rfl)) p) θ)
      (hSik.sq_single fun p => hoff (.inl rfl) (.inr (.inr rfl)) p) (hne x)
    dsimp only
    rw [← h, add_comm (squareScalar (M.pair j k hjk) Jjk W θ), add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  · exact hSik.exists_regionwise (fun p => hoff (.inl rfl) (.inr (.inr rfl)) p) (t x) he

end Triangle

end FloerAnalysis.Link
