/-
The product of the two tops vanishes in every multiplicity.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.CyclicOperators
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LabelledMatrices
import Mathlib.RingTheory.OrzechProperty
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedValues
import Canon.Lemmas.FloerAnalysis.SURG.Plus.ProductZero.Basic

/-!
# The product of the tops

In the surgery triangle with an auxiliary family `η` the quadruple `(η, β, γ, δ)` cuts the
rectangles at the tops in two ways.  The loop operators generate the complexes of the standard
pairs from their tops and pass through the triangle sums at fixed labels.  So the weighted sum of
the triangles of `(β, γ, δ)` at the two tops is symmetric in its label, once the labels next to
the base one are the top and nothing else, and in characteristic two it is zero.

## Main definitions

* `FloerAnalysis.Surgery.Plus.Generates`: operators generate generators from others.
* `FloerAnalysis.Surgery.Plus.IsAuxiliaryProduct`: what is used of the auxiliary family.

## Main results

* `FloerAnalysis.Surgery.Plus.IsAuxiliaryProduct.triangleSum_eq_zero`: the product vanishes.
-/

open scoped Manifold ContDiff Matrix
open Function HeegaardFloer HeegaardFloer.CurveFamily Set
open FloerAnalysis.Degeneration (Gen Disc)
open FloerAnalysis.Weighted

noncomputable section

namespace FloerAnalysis.Surgery.Plus

section Generates

variable {R : Type*} [CommRing R] {G : Type*} [Fintype G] [DecidableEq G] {ι : Type*}

end Generates

variable {Λ : Type*} [CommRing Λ] [Algebra (ZMod 2) Λ] {l : ℕ} (u : Fin l → Λ)
  (m : Fin l → ℤ × ℤ) {ι : Type*} (a a' : ι → Fin l → Λ)
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  (η β γ δ : Fin d → Circle → S) (w : Fin l → S)
  (Jηβ Jβγ Jγδ Jηγ Jβδ Jηδ : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  [Fintype (Gen η β)] [Fintype (Gen β γ)] [Fintype (Gen γ δ)] [Fintype (Gen η γ)]
  [Fintype (Gen β δ)] [Fintype (Gen η δ)]
  (θη : Gen η β) (θ : Gen β γ) (θ' : Gen γ δ) (θN : Gen β δ) (θW : Gen η δ) (xe xo : Gen η γ)
  (D₁ D₂ : Gen η γ → ℤ) (k₀ l₀ : ℤ)

/-- The label of a class with the multiplicities `e`. -/
abbrev labelOf (m : Fin l → ℤ × ℤ) (e : Fin l →₀ ℕ) : ℤ × ℤ := ∑ i, e i • m i

open scoped Classical in
/-- What is used of the auxiliary family `η`: weighted ends, discs of label zero, tops that are
cycles and generate under the loop operators, the lines of the labels of the four kinds of
triangles with the parities of the two sectors of `(η, γ)`, and the labels next to the base. -/
structure IsAuxiliaryProduct : Prop where
  /-- The first family is one of curves. -/
  curves_η : IsCurveFamily η
  /-- The second family is one of curves. -/
  curves_β : IsCurveFamily β
  /-- The third family is one of curves. -/
  curves_γ : IsCurveFamily γ
  /-- The fourth family is one of curves. -/
  curves_δ : IsCurveFamily δ
  /-- The first two cross. -/
  crosses_ηβ : Crosses η β
  /-- The middle two cross. -/
  crosses_βγ : Crosses β γ
  /-- The last two cross. -/
  crosses_γδ : Crosses γ δ
  /-- The first and third cross. -/
  crosses_ηγ : Crosses η γ
  /-- The second and fourth cross. -/
  crosses_βδ : Crosses β δ
  /-- The first and fourth cross. -/
  crosses_ηδ : Crosses η δ
  /-- The ends of the discs of `(β, δ)`. -/
  ends_βδ : DiscEnds u β δ w Jβδ
  /-- The ends of the discs of `(η, δ)`. -/
  ends_ηδ : DiscEnds u η δ w Jηδ
  /-- The ends of the discs of `(η, γ)`. -/
  ends_ηγ : DiscEnds u η γ w Jηγ
  /-- The ends of the triangles of `(η, β, δ)`. -/
  ends_ηβδ : TriangleEnds u η β δ w Jηβ Jβδ Jηδ K₄
  /-- The ends of the triangles of `(η, γ, δ)`. -/
  ends_ηγδ : TriangleEnds u η γ δ w Jηγ Jγδ Jηδ K₂
  /-- The ends of the rectangles. -/
  ends : RectangleEnds u η β γ δ w Jηβ Jβγ Jγδ Jηδ K₁ K₂ K₃ K₄ Jr
  /-- The discs of `(η, β)` have label zero. -/
  label_ηβ : ∀ x y (t : Disc η β Jηβ x y),
    labelOf m (Degeneration.exponent η β w t.1.1) = 0
  /-- The discs of `(β, γ)` have label zero. -/
  label_βγ : ∀ x y (t : Disc β γ Jβγ x y),
    labelOf m (Degeneration.exponent β γ w t.1.1) = 0
  /-- The discs of `(γ, δ)` have label zero. -/
  label_γδ : ∀ x y (t : Disc γ δ Jγδ x y),
    labelOf m (Degeneration.exponent γ δ w t.1.1) = 0
  /-- The discs of `(η, γ)` have label zero. -/
  label_ηγ : ∀ x y (t : Disc η γ Jηγ x y),
    labelOf m (Degeneration.exponent η γ w t.1.1) = 0
  /-- The discs of `(β, δ)` have label zero. -/
  label_βδ : ∀ x y (t : Disc β δ Jβδ x y),
    labelOf m (Degeneration.exponent β δ w t.1.1) = 0
  /-- The discs of `(η, δ)` have label zero. -/
  label_ηδ : ∀ x y (t : Disc η δ Jηδ x y),
    labelOf m (Degeneration.exponent η δ w t.1.1) = 0
  /-- The top of `(η, β)` is a cycle. -/
  cycle_ηβ : ∀ y, discSum u η β w Jηβ θη y = 0
  /-- The top of `(β, γ)` is a cycle. -/
  cycle_βγ : ∀ y, discSum u β γ w Jβγ θ y = 0
  /-- The top of `(γ, δ)` is a cycle. -/
  cycle_γδ : ∀ y, discSum u γ δ w Jγδ θ' y = 0
  /-- The top of `(β, δ)` is a cycle. -/
  cycle_βδ : ∀ y, discSum u β δ w Jβδ θN y = 0
  /-- The top of `(η, δ)` is a cycle. -/
  cycle_ηδ : ∀ y, discSum u η δ w Jηδ θW y = 0
  /-- The tops of `(η, γ)` are cycles. -/
  cycle_ηγ : ∀ x, x = xe ∨ x = xo → ∀ y, discSum u η γ w Jηγ x y = 0
  /-- The loops at `δ` do not see the top of `(η, β)`. -/
  loop_ηβ : ∀ i y, loopOperator u η β w Jηβ (a' i) θη y = 0
  /-- The loops at `η` do not see the top of `(γ, δ)`. -/
  loop_γδ : ∀ i y, loopOperator u γ δ w Jγδ (a i) θ' y = 0
  /-- The two kinds of loops act alike on `(η, δ)`. -/
  loop_ηδ : ∀ i, loopOperator u η δ w Jηδ (a' i) = loopOperator u η δ w Jηδ (a i)
  /-- The top generates `(β, δ)`. -/
  generates_βδ : Generates (fun i => loopOperator u β δ w Jβδ (a' i)) {θN} univ
  /-- The top generates `(η, δ)`. -/
  generates_ηδ : Generates (fun i => loopOperator u η δ w Jηδ (a i)) {θW} univ
  /-- The even top generates the even sector. -/
  generates_even : Generates (fun i => loopOperator u η γ w Jηγ (a i)) {xe}
    {p | Even (D₁ p + D₂ p)}
  /-- The odd top generates the odd sector. -/
  generates_odd : Generates (fun i => loopOperator u η γ w Jηγ (a i)) {xo}
    {p | ¬ Even (D₁ p + D₂ p)}
  /-- The line of the labels of `(η, β, γ)`. -/
  line₁ : ∀ p (t : Triangle η β γ K₁ θη θ p), triangleWeight u η β γ w K₁ t ≠ 0 →
    (labelOf m (triangleExponent η β γ w t.1.1)).1 -
      (labelOf m (triangleExponent η β γ w t.1.1)).2 = D₁ p
  /-- The line of the labels of `(η, γ, δ)`. -/
  line₂ : ∀ p v (t : Triangle η γ δ K₂ p θ' v), triangleWeight u η γ δ w K₂ t ≠ 0 →
    (labelOf m (triangleExponent η γ δ w t.1.1)).1 +
      (labelOf m (triangleExponent η γ δ w t.1.1)).2 = D₂ p
  /-- The triangles of `(β, γ, δ)` have no second label. -/
  line₃ : ∀ q (t : Triangle β γ δ K₃ θ θ' q), triangleWeight u β γ δ w K₃ t ≠ 0 →
    (labelOf m (triangleExponent β γ δ w t.1.1)).2 = 0
  /-- The triangles of `(η, β, δ)` have no first label. -/
  line₄ : ∀ q v (t : Triangle η β δ K₄ θη q v), triangleWeight u η β δ w K₄ t ≠ 0 →
    (labelOf m (triangleExponent η β δ w t.1.1)).1 = 0
  /-- At the two labels next to the base the product is the top. -/
  product_base : ∀ k, k = k₀ ∨ k = k₀ + 1 → ∀ q,
    (labelledTriangles u β γ δ w K₃ m θ θ' q).coeff (k, 0) = if q = θN then 1 else 0
  /-- At the two labels next to the base the auxiliary map leads to a generating vector. -/
  map_base : ∀ j, j = l₀ ∨ j = l₀ + 1 → ∀ p : Submodule Λ (Gen η δ → Λ),
    (fun v => (labelledTriangles u η β δ w K₄ m θη θN v).coeff (0, j)) ∈ p →
    (∀ i, ∀ v ∈ p, v ᵥ* loopOperator u η δ w Jηδ (a i) ∈ p) → p = ⊤
  /-- The two standard pairs have equally many generators. -/
  card_eq : Nat.card (Gen β δ) = Nat.card (Gen η δ)

variable {u m a a' η β γ δ w Jηβ Jβγ Jγδ Jηγ Jβδ Jηδ K₁ K₂ K₃ K₄ Jr θη θ θ' θN θW xe xo D₁ D₂ k₀
  l₀}

section Single

variable {α₁ α₂ : Fin d → Circle → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [Algebra (ZMod 2) Λ] in
/-- Discs of label zero have labelled sums in label zero, and so have their derivatives. -/
theorem discSum_of_label_zero {x y : Gen α₁ α₂}
    (h : (support (discWeight u α₁ α₂ w J (x := x) (y := y))).Finite)
    (hlab : ∀ t : Disc α₁ α₂ J x y, labelOf m (Degeneration.exponent α₁ α₂ w t.1.1) = 0)
    (b : Fin l → Λ) :
    discSum (labelledValue u m) α₁ α₂ w J x y =
        AddMonoidAlgebra.single 0 (discSum u α₁ α₂ w J x y) ∧
      loopOperator (labelledValue u m) α₁ α₂ w J (fun i => AddMonoidAlgebra.single 0 (b i)) x y =
        AddMonoidAlgebra.single 0 (loopOperator u α₁ α₂ w J b x y) := by
  have key : ∀ e : Fin l →₀ ℕ, labelOf m e = 0 →
      weight (labelledValue u m) e = AddMonoidAlgebra.single 0 (weight u e) ∧
        derivedWeight (labelledValue u m) (fun i => AddMonoidAlgebra.single 0 (b i)) e =
          AddMonoidAlgebra.single 0 (derivedWeight u b e) := fun e he => by
    rw [labelOf] at he
    refine ⟨by rw [weight_labelledValue, he], ?_⟩
    rw [derivedWeight, weight_labelledValue, he, derivedWeight, Finset.mul_sum, Finset.mul_sum]
    refine Eq.trans ?_ (map_sum (AddMonoidAlgebra.singleAddHom (0 : ℤ × ℤ)) _ _).symm
    simp [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.single_mul_single]
  constructor
  · refine Eq.trans ?_ ((AddMonoidAlgebra.singleAddHom (0 : ℤ × ℤ)).map_finsum h).symm
    exact finsum_congr fun t => (key _ (hlab t)).1
  · have hb : (support fun t : Disc α₁ α₂ J x y =>
        derivedWeight u b (Degeneration.exponent α₁ α₂ w t.1.1)).Finite :=
      h.subset fun t ht h0 => ht (by simp only [derivedWeight]; rw [show
        weight u (Degeneration.exponent α₁ α₂ w t.1.1) = 0 from h0, zero_mul])
    refine Eq.trans ?_ ((AddMonoidAlgebra.singleAddHom (0 : ℤ × ℤ)).map_finsum hb).symm
    exact finsum_congr fun t => (key _ (hlab t)).2

end Single

namespace IsAuxiliaryProduct

open scoped Classical

omit [Fintype (Gen η β)] [Fintype (Gen β γ)] [Fintype (Gen γ δ)] in
/-- The differentials of the three pairs with the loop operators vanish, and the operators
commute. -/
theorem operators (h : IsAuxiliaryProduct u m a a' η β γ δ w Jηβ Jβγ Jγδ Jηγ Jβδ Jηδ K₁ K₂ K₃ K₄
      Jr θη θ θ' θN θW xe xo D₁ D₂ k₀ l₀) :
    ((∀ x y, discSum u β δ w Jβδ x y = 0) ∧ (∀ x y, discSum u η δ w Jηδ x y = 0) ∧
      ∀ x y, discSum u η γ w Jηγ x y = 0) ∧
    ∀ i j,
      loopOperator u β δ w Jβδ (a' i) * loopOperator u β δ w Jβδ (a' j) =
        loopOperator u β δ w Jβδ (a' j) * loopOperator u β δ w Jβδ (a' i) ∧
      loopOperator u η δ w Jηδ (a i) * loopOperator u η δ w Jηδ (a j) =
        loopOperator u η δ w Jηδ (a j) * loopOperator u η δ w Jηδ (a i) ∧
      loopOperator u η γ w Jηγ (a i) * loopOperator u η γ w Jηγ (a j) =
        loopOperator u η γ w Jηγ (a j) * loopOperator u η γ w Jηγ (a i) := by
  have hN : ∀ x y, discSum u β δ w Jβδ x y = 0 :=
    h.generates_βδ.eq_zero (D := Matrix.of (discSum u β δ w Jβδ))
      (fun i => loopOperator_comm_discSum h.curves_β h.curves_δ h.crosses_βδ h.ends_βδ _)
      (by simpa using h.cycle_βδ)
  have hW : ∀ x y, discSum u η δ w Jηδ x y = 0 :=
    h.generates_ηδ.eq_zero (D := Matrix.of (discSum u η δ w Jηδ))
      (fun i => loopOperator_comm_discSum h.curves_η h.curves_δ h.crosses_ηδ h.ends_ηδ _)
      (by simpa using h.cycle_ηδ)
  have hX : ∀ x y, discSum u η γ w Jηγ x y = 0 := by
    refine Generates.eq_zero (s := {xe, xo}) (E := fun i => loopOperator u η γ w Jηγ (a i))
      (D := Matrix.of (discSum u η γ w Jηγ)) (fun p hp hinv y _ => ?_)
      (fun i => loopOperator_comm_discSum h.curves_η h.curves_γ h.crosses_ηγ h.ends_ηγ _)
      (fun x hx y => h.cycle_ηγ x (by simpa using hx) y)
    by_cases he : Even (D₁ y + D₂ y)
    · exact h.generates_even p (fun x hx => hp x (Or.inl hx)) hinv y he
    · exact h.generates_odd p (fun x hx => hp x (Or.inr hx)) hinv y he
  exact ⟨⟨hN, hW, hX⟩, fun i j =>
    ⟨loopOperator_comm h.curves_β h.curves_δ h.crosses_βδ h.ends_βδ hN _ _,
      loopOperator_comm h.curves_η h.curves_δ h.crosses_ηδ h.ends_ηδ hW _ _,
      loopOperator_comm h.curves_η h.curves_γ h.crosses_ηγ h.ends_ηγ hX _ _⟩⟩

omit [Fintype (Gen β γ)] [Fintype (Gen γ δ)] in
/-- The map of a label of the triangles of `(η, β, δ)` at the top of `(η, β)`. -/
theorem labelledTriangles_comm₄ (h : IsAuxiliaryProduct u m a a' η β γ δ w Jηβ Jβγ Jγδ Jηγ Jβδ Jηδ
      K₁ K₂ K₃ K₄ Jr θη θ θ' θN θW xe xo D₁ D₂ k₀ l₀) (i : ι) (lab : ℤ × ℤ) :
    Matrix.of (fun q v => (labelledTriangles u η β δ w K₄ m θη q v).coeff lab) *
        loopOperator u η δ w Jηδ (a i) =
      loopOperator u β δ w Jβδ (a' i) *
        Matrix.of (fun q v => (labelledTriangles u η β δ w K₄ m θη q v).coeff lab) := by
  obtain ⟨⟨hN, hW, -⟩, -⟩ := h.operators
  have e₁ := fun x' => discSum_of_label_zero (h.ends_ηβδ.finite_ab θη x') (h.label_ηβ θη x') (a' i)
  have e₂ := fun q q' => discSum_of_label_zero (h.ends_ηβδ.finite_bc q q') (h.label_βδ q q') (a' i)
  have e₃ := fun v v' => discSum_of_label_zero (h.ends_ηβδ.finite_ac v v') (h.label_ηδ v v') (a' i)
  ext q v
  have key := congrArg (fun z => AddMonoidAlgebra.coeff z lab)
    (derived_leibniz h.curves_η h.curves_β h.curves_δ h.crosses_ηβ h.crosses_βδ h.crosses_ηδ
      (h.ends_ηβδ.of_values fun _ => weight_labelledValue_eq_zero u m)
      (fun j => AddMonoidAlgebra.single 0 (a' i j)) θη q v)
  simp only [e₁, e₂, e₃, h.cycle_ηβ, h.loop_ηβ, hN, hW, h.loop_ηδ, AddMonoidAlgebra.single_zero,
    mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero] at key
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    mul_comm (AddMonoidAlgebra.single (0 : ℤ × ℤ) _), coeff_mul_single_zero] at key
  simpa [Matrix.mul_apply, labelledTriangles, mul_comm] using key

omit [Fintype (Gen η β)] [Fintype (Gen β γ)] in
/-- The map of a label of the triangles of `(η, γ, δ)` at the top of `(γ, δ)`. -/
theorem labelledTriangles_comm₂ (h : IsAuxiliaryProduct u m a a' η β γ δ w Jηβ Jβγ Jγδ Jηγ Jβδ Jηδ
      K₁ K₂ K₃ K₄ Jr θη θ θ' θN θW xe xo D₁ D₂ k₀ l₀) (i : ι) (lab : Gen η γ → ℤ × ℤ)
    (hlab : ∀ p p', loopOperator u η γ w Jηγ (a i) p p' ≠ 0 → lab p' = lab p) :
    Matrix.of (fun p v => (labelledTriangles u η γ δ w K₂ m p θ' v).coeff (lab p)) *
        loopOperator u η δ w Jηδ (a i) =
      loopOperator u η γ w Jηγ (a i) *
        Matrix.of (fun p v => (labelledTriangles u η γ δ w K₂ m p θ' v).coeff (lab p)) := by
  obtain ⟨⟨-, hW, hX⟩, -⟩ := h.operators
  have e₁ := fun p p' => discSum_of_label_zero (h.ends_ηγδ.finite_ab p p') (h.label_ηγ p p') (a i)
  have e₂ := fun y => discSum_of_label_zero (h.ends_ηγδ.finite_bc θ' y) (h.label_γδ θ' y) (a i)
  have e₃ := fun v v' => discSum_of_label_zero (h.ends_ηγδ.finite_ac v v') (h.label_ηδ v v') (a i)
  ext p v
  have key := congrArg (fun z => AddMonoidAlgebra.coeff z (lab p))
    (derived_leibniz h.curves_η h.curves_γ h.curves_δ h.crosses_ηγ h.crosses_γδ h.crosses_ηδ
      (h.ends_ηγδ.of_values fun _ => weight_labelledValue_eq_zero u m)
      (fun j => AddMonoidAlgebra.single 0 (a i j)) p θ' v)
  simp only [e₁, e₂, e₃, h.cycle_γδ, h.loop_γδ, hX, hW, AddMonoidAlgebra.single_zero,
    mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero] at key
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    mul_comm (AddMonoidAlgebra.single (0 : ℤ × ℤ) _), coeff_mul_single_zero] at key
  simp only [Matrix.mul_apply, Matrix.of_apply]
  refine Eq.trans key (Finset.sum_congr rfl fun p' _ => ?_)
  by_cases h0 : loopOperator u η γ w Jηγ (a i) p p' = 0
  · simp [h0]
  · rw [hlab p p' h0, mul_comm]
    rfl

/-- **The product of the tops vanishes.** -/
theorem triangleSum_eq_zero (h : IsAuxiliaryProduct u m a a' η β γ δ w Jηβ Jβγ Jγδ Jηγ Jβδ Jηδ
      K₁ K₂ K₃ K₄ Jr θη θ θ' θN θW xe xo D₁ D₂ k₀ l₀)
    (hD : ∀ i p p', loopOperator u η γ w Jηγ (a i) p p' ≠ 0 → D₁ p' = D₁ p ∧ D₂ p' = D₂ p)
    (q : Gen β δ) : triangleSum u β γ δ w K₃ θ θ' q = 0 := by
  obtain ⟨⟨hN, hW, hX⟩, hcomm⟩ := h.operators
  set T₁ := fun p => labelledTriangles u η β γ w K₁ m θη θ p
  set T₂ := fun p v => labelledTriangles u η γ δ w K₂ m p θ' v
  set T₃ := fun q => labelledTriangles u β γ δ w K₃ m θ θ' q
  set T₄ := fun q v => labelledTriangles u η β δ w K₄ m θη q v
  set s := k₀ + l₀ with hs
  set t := k₀ - l₀ with ht
  -- the two sides of a rectangle
  let c : ℤ → Gen β δ → Λ := fun k q => (T₃ q).coeff (k₀ + k, 0)
  let G : ℤ → (Gen β δ → Λ) →ₗ[Λ] Gen η δ → Λ := fun j =>
    (Matrix.of fun q v => (T₄ q v).coeff (0, l₀ + j)).vecMulLinear
  let A : ℤ → Gen η γ → Λ := fun n p => if Even (n + s - D₁ p - D₂ p) then
    (T₁ p).coeff ((n + s + D₁ p - D₂ p) / 2, (n + s - D₁ p - D₂ p) / 2) else 0
  let P : ℤ → (Gen η γ → Λ) →ₗ[Λ] Gen η δ → Λ := fun j => (Matrix.of fun p v =>
    (T₂ p v).coeff ((j + t - D₁ p + D₂ p) / 2, (-(j + t) + D₁ p + D₂ p) / 2)).vecMulLinear
  have hassoc : ∀ k j, G j (c k) = P (k - j) (A (k + j)) := fun k j => funext fun v => by
    have e₁ := fun x' => discSum_of_label_zero ((h.ends.discs_ab θη x').1) (h.label_ηβ θη x') 0
    have e₂ := fun x' => discSum_of_label_zero ((h.ends.discs_bc θ x').1) (h.label_βγ θ x') 0
    have e₃ := fun x' => discSum_of_label_zero ((h.ends.discs_cd θ' x').1) (h.label_γδ θ' x') 0
    have e₄ := fun v' => discSum_of_label_zero ((h.ends.discs_ad v' v).1) (h.label_ηδ v' v) 0
    have key := congrArg (fun z => AddMonoidAlgebra.coeff z (k₀ + k, l₀ + j))
      (triangleSum_assoc h.curves_η h.curves_β h.curves_γ h.curves_δ h.crosses_ηβ h.crosses_βγ
        h.crosses_γδ h.crosses_ηγ h.crosses_βδ h.crosses_ηδ
        (h.ends.of_values fun _ => weight_labelledValue_eq_zero u m) θη θ θ' v)
    simp only [(e₁ _).1, (e₂ _).1, (e₃ _).1, (e₄ _).1, h.cycle_ηβ, h.cycle_βγ, h.cycle_γδ, hW,
      AddMonoidAlgebra.single_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero] at key
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at key
    have hΛ : ∀ z : Λ, z + z = 0 := fun z => ZModModule.add_self z
    refine Eq.trans ?_ ((eq_neg_of_add_eq_zero_left key).trans
      (neg_eq_of_add_eq_zero_left (hΛ _))).symm |>.trans ?_
    · simp only [G, c, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      exact (coeff_mul_of_axes
        (fun e he => labelledTriangles_support m ((h.ends.triangles₃ θ θ' q).1)
          (P := fun e => e.2 = 0) (h.line₃ q) he)
        (fun e he => labelledTriangles_support m ((h.ends.triangles₄ θη q v).1)
          (P := fun e => e.1 = 0) (h.line₄ q v) he) _ _).symm
    · simp only [P, A, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine (coeff_mul_of_lines (fun e he => labelledTriangles_support m
          ((h.ends.triangles₁ θη θ p).1) (P := fun e => e.1 - e.2 = D₁ p) (h.line₁ p) he)
        (fun e he => labelledTriangles_support m ((h.ends.triangles₂ p θ' v).1)
          (P := fun e => e.1 + e.2 = D₂ p) (h.line₂ p v) he) _ _).trans ?_
      simp only [hs, ht, show k₀ + k + (l₀ + j) = k + j + (k₀ + l₀) by ring,
        show k₀ + k - (l₀ + j) = k - j + (k₀ - l₀) by ring,
        show l₀ + j - (k₀ + k) = -(k - j + (k₀ - l₀)) by ring, ite_mul, zero_mul]
      rfl
  -- the operators
  set EN := fun i => (loopOperator u β δ w Jβδ (a' i)).vecMulLinear
  set EW := fun i => (loopOperator u η δ w Jηδ (a i)).vecMulLinear
  set EX := fun i => (loopOperator u η γ w Jηγ (a i)).vecMulLinear
  have hGcomm : ∀ j i v, G j (EN i v) = EW i (G j v) := fun j i v => by
    simp only [G, EN, EW, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    rw [← h.labelledTriangles_comm₄ i (0, l₀ + j)]
  have hPcomm : ∀ j i v, P j (EX i v) = EW i (P j v) := fun j i v => by
    simp only [P, EX, EW, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    rw [← h.labelledTriangles_comm₂ i _ fun p p' hne => by simp [hD i p p' hne]]
  have hbij : ∀ j, j = 0 ∨ j = 1 → Bijective (G j) := fun j hj => by
    have hsurj : Surjective (G j) := by
      refine LinearMap.range_eq_top.1 (h.map_base (l₀ + j) (by omega) _
        ⟨Pi.single θN 1, ?_⟩ ?_)
      · simp only [G, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
        rfl
      · rintro i _ ⟨z, rfl⟩
        exact ⟨EN i z, hGcomm j i z⟩
    obtain ⟨e⟩ := Finite.card_eq.1 h.card_eq
    set F := G j ∘ₗ LinearMap.funLeft Λ Λ e
    have hF : Bijective F := OrzechProperty.bijective_of_surjective_endomorphism F
      (hsurj.comp (LinearMap.funLeft_surjective_of_injective _ _ _ e.injective))
    refine ⟨fun x y hxy => ?_, hsurj⟩
    obtain ⟨x', rfl⟩ := LinearMap.funLeft_surjective_of_injective Λ Λ _ e.injective x
    obtain ⟨y', rfl⟩ := LinearMap.funLeft_surjective_of_injective Λ Λ _ e.injective y
    rw [hF.1 hxy]
  -- the symmetry
  have hc : ∀ k, k = 0 ∨ k = 1 → c k = Pi.single θN 1 := fun k hk => funext fun q => by
    simp only [c, Pi.single_apply]
    exact h.product_base (k₀ + k) (by omega) q
  have hsymm : ∀ k, c k = c (1 - k) := by
    refine eq_reflect_of_operators EN EW EX
      (fun i j => LinearMap.ext fun v => by
        simp [EN, Matrix.vecMul_vecMul, (hcomm i j).1])
      (fun i j => LinearMap.ext fun v => by
        simp [EW, Matrix.vecMul_vecMul, (hcomm i j).2.1])
      (fun i j => LinearMap.ext fun v => by
        simp [EX, Matrix.vecMul_vecMul, (hcomm i j).2.2])
      (θ := Pi.single θN 1) (w := Pi.single θW 1)
      (if Even s then Pi.single xe 1 else Pi.single xo 1)
      (if Even s then Pi.single xo 1 else Pi.single xe 1)
      (fun p hp hinv => eq_top_of_single_mem fun y =>
        h.generates_βδ p (fun x hx => by rwa [mem_singleton_iff.1 hx]) hinv y (mem_univ y))
      (fun p hp hinv => eq_top_of_single_mem fun y =>
        h.generates_ηδ p (fun x hx => by rwa [mem_singleton_iff.1 hx]) hinv y (mem_univ y))
      c G hGcomm A P hPcomm (fun n p hp hinv => ?_) hassoc (hc 0 (.inl rfl)) (hc 1 (.inr rfl))
      (hbij 0 (.inl rfl)) (hbij 1 (.inr rfl))
    rw [show A n = ∑ y, A n y • Pi.single (M := fun _ => Λ) y 1 by
      ext z; simp [Finset.sum_apply, Pi.single_apply]]
    refine p.sum_mem fun y _ => ?_
    by_cases hy : Even (n + s - D₁ y - D₂ y)
    · refine p.smul_mem _ ?_
      have hpar : Even (D₁ y + D₂ y) ↔ (Even n ↔ Even s) := by
        rw [show n + s - D₁ y - D₂ y = n + s - (D₁ y + D₂ y) by ring, Int.even_sub,
          Int.even_add] at hy
        exact hy.symm
      by_cases hd : Even (D₁ y + D₂ y)
      · refine h.generates_even p (fun x hx => mem_singleton_iff.1 hx ▸ ?_) hinv y hd
        by_cases hs' : Even s
        · rwa [if_pos (hpar.1 hd |>.2 hs'), if_pos hs'] at hp
        · rwa [if_neg (fun hn => hs' (hpar.1 hd |>.1 hn)), if_neg hs'] at hp
      · refine h.generates_odd p (fun x hx => mem_singleton_iff.1 hx ▸ ?_) hinv y hd
        by_cases hs' : Even s
        · rwa [if_neg (fun hn => hd (hpar.2 ⟨fun _ => hs', fun _ => hn⟩)), if_pos hs'] at hp
        · by_cases hn : Even n
          · rwa [if_pos hn, if_neg hs'] at hp
          · exact absurd (hpar.2 (iff_of_false hn hs')) hd
    · simp [A, hy]
  -- add up the labels
  rw [← sum_coeff_labelledTriangles m ((h.ends.triangles₃ θ θ' q).1)]
  set f := (labelledTriangles u β γ δ w K₃ m θ θ' q).coeff with hf
  have hsupp : ∀ e, f e ≠ 0 → e.2 = 0 := fun e he =>
    labelledTriangles_support m ((h.ends.triangles₃ θ θ' q).1) (P := fun e => e.2 = 0)
      (h.line₃ q) he
  refine Eq.trans (Eq.symm ?_) (sum_eq_zero_of_reflect (c := fun k => c k q)
    (fun k => congrFun (hsymm k) q) (f.support.image fun e => e.1 - k₀) fun k hk =>
      Finset.mem_image.2 ⟨(k₀ + k, 0), Finsupp.mem_support_iff.2 hk, by ring⟩)
  rw [Finsupp.sum, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e he => ?_
    simp only [c, T₃, add_sub_cancel]
    exact congrArg f (Prod.ext rfl (hsupp e (Finsupp.mem_support_iff.1 he)).symm)
  · intro e he e' he' hee
    exact Prod.ext (by simpa using hee) ((hsupp e (Finsupp.mem_support_iff.1 he)).trans
      (hsupp e' (Finsupp.mem_support_iff.1 he')).symm)

end IsAuxiliaryProduct

end FloerAnalysis.Surgery.Plus
