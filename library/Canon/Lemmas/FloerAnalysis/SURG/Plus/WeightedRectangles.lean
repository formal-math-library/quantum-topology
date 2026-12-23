/-
Associativity of the sums of weights of triangles.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedSums
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDiscIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairIndex

/-!
# Associativity of weighted sums

For four families the two kinds of pairs of rigid triangles and the discs of index one at the
vertices of rectangles of index minus one splice to classes of rectangles of index zero, and the
multiplicities add.  When those of non-zero weight are finitely many and evenly many over each
class, the two composites of the triangle sums differ by the boundary of the rectangle sums, with
every multiplicity counted.

## Main definitions

* `FloerAnalysis.Weighted.rectangleSum`: the sum of the weights of the rigid rectangles.
* `FloerAnalysis.Weighted.RectangleEnds`: what the ends of the spaces of rectangles give.

## Main results

* `FloerAnalysis.Weighted.triangleSum_assoc`: associativity.
-/

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.Weighted

open Degeneration (Gen Disc exponentOf exponentOf_add)

variable {Λ : Type*} [CommRing Λ] {l : ℕ} (u : Fin l → Λ)
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  (α β γ δ : Fin d → Circle → S) (w : Fin l → S)
  (Jab Jbc Jcd Jad : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The classes of rectangles between four generators. -/
abbrev RectClass (x : Gen α β) (y : Gen β γ) (z : Gen γ δ) (v : Gen α δ) : Type _ :=
  RectangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) (torus (range ∘ δ))
    x.1 y.1 z.1 v.1

/-- The exponent of a class of rectangles at the points. -/
def rectangleExponent {x : Gen α β} {y : Gen β γ} {z : Gen γ δ} {v : Gen α δ}
    (R : RectClass α β γ δ x y z v) : Fin l →₀ ℕ :=
  exponentOf fun i => HasRectangleWinding (w i) R

/-- The rectangles of index minus one between four generators. -/
abbrev Rectangle (x : Gen α β) (y : Gen β γ) (z : Gen γ δ) (v : Gen α δ) : Type _ :=
  Σ R : {R : RectClass α β γ δ x y z v // Polygon.IsRectangleClassIndex α β γ δ R (-1)},
    ↥(rectangleModuli Jr R.1)

/-- The weight of a rigid rectangle. -/
def rectangleWeight {x : Gen α β} {y : Gen β γ} {z : Gen γ δ} {v : Gen α δ}
    (t : Rectangle α β γ δ Jr x y z v) : Λ :=
  weight u (rectangleExponent α β γ δ w t.1.1)

/-- The sum of the weights of the rectangles of index minus one. -/
def rectangleSum (x : Gen α β) (y : Gen β γ) (z : Gen γ δ) (v : Gen α δ) : Λ :=
  ∑ᶠ t : Rectangle α β γ δ Jr x y z v, rectangleWeight u α β γ δ w Jr t

/-- The configurations that bound the spaces of rectangles of index zero: two kinds of pairs of
rigid triangles and a disc of index one at each vertex of a rigid rectangle. -/
abbrev RectangleConfigurations (x : Gen α β) (y : Gen β γ) (z : Gen γ δ) (v : Gen α δ) : Type _ :=
  ((((( Σ p : Gen α γ, Triangle α β γ K₁ x y p × Triangle α γ δ K₂ p z v) ⊕
      (Σ q : Gen β δ, Triangle β γ δ K₃ y z q × Triangle α β δ K₄ x q v)) ⊕
      (Σ x' : Gen α β, Disc α β Jab x x' × Rectangle α β γ δ Jr x' y z v)) ⊕
      (Σ y' : Gen β γ, Disc β γ Jbc y y' × Rectangle α β γ δ Jr x y' z v)) ⊕
      (Σ z' : Gen γ δ, Disc γ δ Jcd z z' × Rectangle α β γ δ Jr x y z' v)) ⊕
    (Σ v' : Gen α δ, Rectangle α β γ δ Jr x y z v' × Disc α δ Jad v' v)

/-- The class to which a configuration splices. -/
def rectangleGlue {x : Gen α β} {y : Gen β γ} {z : Gen γ δ} {v : Gen α δ} :
    RectangleConfigurations α β γ δ Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr x y z v →
      RectClass α β γ δ x y z v
  | .inl (.inl (.inl (.inl (.inl t)))) => spliceFirstPair t.2.1.1.1 t.2.2.1.1
  | .inl (.inl (.inl (.inl (.inr t)))) => spliceSecondPair t.2.1.1.1 t.2.2.1.1
  | .inl (.inl (.inl (.inr t))) => spliceRectangleFirst t.2.1.1.1 t.2.2.1.1
  | .inl (.inl (.inr t)) => spliceRectangleSecond t.2.1.1.1 t.2.2.1.1
  | .inl (.inr t) => spliceRectangleThird t.2.1.1.1 t.2.2.1.1
  | .inr t => spliceRectangleLast t.2.1.1.1 t.2.2.1.1

/-- Finitely many discs, triangles and rectangles of non-zero weight, all non-negative at the
points, and evenly many configurations over each class of index zero and non-zero weight. -/
structure RectangleEnds : Prop where
  /-- The points lie off the circles. -/
  off : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k) ∧ w i ∉ range (δ k)
  /-- The discs of the first pair. -/
  discs_ab : ∀ x x' : Gen α β, (support (discWeight u α β w Jab (x := x) (y := x'))).Finite ∧
    ∀ (t : Disc α β Jab x x') i n,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1 n → 0 ≤ n
  /-- The discs of the second pair. -/
  discs_bc : ∀ y y' : Gen β γ, (support (discWeight u β γ w Jbc (x := y) (y := y'))).Finite ∧
    ∀ (t : Disc β γ Jbc y y') i n,
      IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i) t.1.1 n → 0 ≤ n
  /-- The discs of the third pair. -/
  discs_cd : ∀ z z' : Gen γ δ, (support (discWeight u γ δ w Jcd (x := z) (y := z'))).Finite ∧
    ∀ (t : Disc γ δ Jcd z z') i n,
      IsClassMultiplicity (range ∘ γ) (range ∘ δ) (w i) t.1.1 n → 0 ≤ n
  /-- The discs of the last pair. -/
  discs_ad : ∀ v v' : Gen α δ, (support (discWeight u α δ w Jad (x := v) (y := v'))).Finite ∧
    ∀ (t : Disc α δ Jad v v') i n,
      IsClassMultiplicity (range ∘ α) (range ∘ δ) (w i) t.1.1 n → 0 ≤ n
  /-- The triangles of the first kind. -/
  triangles₁ : ∀ x y p, (support (triangleWeight u α β γ w K₁ (x := x) (y := y) (v := p))).Finite ∧
    ∀ (t : Triangle α β γ K₁ x y p) i n, IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n
  /-- The triangles of the second kind. -/
  triangles₂ : ∀ x y p, (support (triangleWeight u α γ δ w K₂ (x := x) (y := y) (v := p))).Finite ∧
    ∀ (t : Triangle α γ δ K₂ x y p) i n, IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n
  /-- The triangles of the third kind. -/
  triangles₃ : ∀ x y p, (support (triangleWeight u β γ δ w K₃ (x := x) (y := y) (v := p))).Finite ∧
    ∀ (t : Triangle β γ δ K₃ x y p) i n, IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n
  /-- The triangles of the fourth kind. -/
  triangles₄ : ∀ x y p, (support (triangleWeight u α β δ w K₄ (x := x) (y := y) (v := p))).Finite ∧
    ∀ (t : Triangle α β δ K₄ x y p) i n, IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n
  /-- The rectangles. -/
  rectangles : ∀ x y z v,
    (support (rectangleWeight u α β γ δ w Jr (x := x) (y := y) (z := z) (v := v))).Finite ∧
    ∀ (t : Rectangle α β γ δ Jr x y z v) i n, HasRectangleWinding (w i) t.1.1 n → 0 ≤ n
  /-- The configurations over a class of index zero and non-zero weight are evenly many. -/
  even : ∀ x y z v (k : RectClass α β γ δ x y z v), Polygon.IsRectangleClassIndex α β γ δ k 0 →
    weight u (rectangleExponent α β γ δ w k) ≠ 0 →
    (Nat.card {t // rectangleGlue α β γ δ Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z)
      (v := v) t = k} : ZMod 2) = 0

variable {u α β γ δ w Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr} [Algebra (ZMod 2) Λ]

/-- **Associativity of the triangle sums**, up to the boundary of the rectangle sums. -/
theorem triangleSum_assoc (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (hδ : IsCurveFamily δ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hγδ : Crosses γ δ)
    (hαγ : Crosses α γ) (hβδ : Crosses β δ) (hαδ : Crosses α δ) [Fintype (Gen α β)]
    [Fintype (Gen β γ)] [Fintype (Gen γ δ)] [Fintype (Gen α γ)] [Fintype (Gen β δ)]
    [Fintype (Gen α δ)] (h : RectangleEnds u α β γ δ w Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr)
    (x : Gen α β) (y : Gen β γ) (z : Gen γ δ) (v : Gen α δ) :
    ∑ p, triangleSum u α β γ w K₁ x y p * triangleSum u α γ δ w K₂ p z v +
        ∑ q, triangleSum u β γ δ w K₃ y z q * triangleSum u α β δ w K₄ x q v =
      ∑ x', discSum u α β w Jab x x' * rectangleSum u α β γ δ w Jr x' y z v +
        ∑ y', discSum u β γ w Jbc y y' * rectangleSum u α β γ δ w Jr x y' z v +
        ∑ z', discSum u γ δ w Jcd z z' * rectangleSum u α β γ δ w Jr x y z' v +
        ∑ v', rectangleSum u α β γ δ w Jr x y z v' * discSum u α δ w Jad v' v := by
  obtain hΛ | hΛ : CharP Λ 2 ∨ Subsingleton Λ := by
    rcases subsingleton_or_nontrivial Λ with hΛ | hΛ
    · exact Or.inr hΛ
    · exact Or.inl (charP_of_injective_algebraMap (algebraMap (ZMod 2) Λ).injective 2)
  swap
  · exact Subsingleton.elim _ _
  obtain ⟨f₁, e₁⟩ := sum_finsum_mul_finsum (Λ := Λ) (fun p => (h.triangles₁ x y p).1)
    fun p => (h.triangles₂ p z v).1
  obtain ⟨f₂, e₂⟩ := sum_finsum_mul_finsum (Λ := Λ) (fun q => (h.triangles₃ y z q).1)
    fun q => (h.triangles₄ x q v).1
  obtain ⟨f₃, e₃⟩ := sum_finsum_mul_finsum (Λ := Λ) (fun x' => (h.discs_ab x x').1)
    fun x' => (h.rectangles x' y z v).1
  obtain ⟨f₄, e₄⟩ := sum_finsum_mul_finsum (Λ := Λ) (fun y' => (h.discs_bc y y').1)
    fun y' => (h.rectangles x y' z v).1
  obtain ⟨f₅, e₅⟩ := sum_finsum_mul_finsum (Λ := Λ) (fun z' => (h.discs_cd z z').1)
    fun z' => (h.rectangles x y z' v).1
  obtain ⟨f₆, e₆⟩ := sum_finsum_mul_finsum (Λ := Λ) (fun v' => (h.rectangles x y z v').1)
    fun v' => (h.discs_ad v' v).1
  refine CharTwo.add_eq_zero.1 ?_
  obtain ⟨g₂, c₂⟩ := finsum_sumElim f₁ f₂
  obtain ⟨g₃, c₃⟩ := finsum_sumElim g₂ f₃
  obtain ⟨g₄, c₄⟩ := finsum_sumElim g₃ f₄
  obtain ⟨g₅, c₅⟩ := finsum_sumElim g₄ f₅
  obtain ⟨f, c₆⟩ := finsum_sumElim g₅ f₆
  simp only [discSum, triangleSum, rectangleSum]
  rw [e₁, e₂, e₃, e₄, e₅, e₆, ← add_assoc, ← add_assoc, ← add_assoc, ← c₂, ← c₃, ← c₄, ← c₅, ← c₆]
  have ha : ∀ i k, w i ∉ (range ∘ α) k := fun i k => (h.off i k).1
  have hb : ∀ i k, w i ∉ (range ∘ β) k := fun i k => (h.off i k).2.1
  have hc : ∀ i k, w i ∉ (range ∘ γ) k := fun i k => (h.off i k).2.2.1
  have he : ∀ i k, w i ∉ (range ∘ δ) k := fun i k => (h.off i k).2.2.2
  have hR : ∀ {x y z v} (R : RectClass α β γ δ x y z v) (i : Fin l),
      ∃! n, HasRectangleWinding (w i) R n := fun R i =>
    existsUnique_hasRectangleWinding (ha i) (hb i) (hc i) (he i) R
  set glue := rectangleGlue α β γ δ Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z)
    (v := v)
  have hval : ∀ t, weight u (rectangleExponent α β γ δ w (glue t)) = Sum.elim (Sum.elim (Sum.elim
      (Sum.elim (Sum.elim
        (fun p : Σ r : Gen α γ, Triangle α β γ K₁ x y r × Triangle α γ δ K₂ r z v =>
          triangleWeight u α β γ w K₁ p.2.1 * triangleWeight u α γ δ w K₂ p.2.2)
        fun p : Σ r : Gen β δ, Triangle β γ δ K₃ y z r × Triangle α β δ K₄ x r v =>
          triangleWeight u β γ δ w K₃ p.2.1 * triangleWeight u α β δ w K₄ p.2.2)
        fun p : Σ r : Gen α β, Disc α β Jab x r × Rectangle α β γ δ Jr r y z v =>
          discWeight u α β w Jab p.2.1 * rectangleWeight u α β γ δ w Jr p.2.2)
        fun p : Σ r : Gen β γ, Disc β γ Jbc y r × Rectangle α β γ δ Jr x r z v =>
          discWeight u β γ w Jbc p.2.1 * rectangleWeight u α β γ δ w Jr p.2.2)
        fun p : Σ r : Gen γ δ, Disc γ δ Jcd z r × Rectangle α β γ δ Jr x y r v =>
          discWeight u γ δ w Jcd p.2.1 * rectangleWeight u α β γ δ w Jr p.2.2)
      (fun p : Σ r : Gen α δ, Rectangle α β γ δ Jr x y z r × Disc α δ Jad r v =>
        rectangleWeight u α β γ δ w Jr p.2.1 * discWeight u α δ w Jad p.2.2) t := by
    rintro (((((p | p) | p) | p) | p) | p) <;>
      simp only [Sum.elim_inl, Sum.elim_inr, discWeight, triangleWeight, rectangleWeight,
        ← weight_add] <;>
      refine congrArg (weight u) ?_
    · exact exponentOf_add (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) _)
        (fun i => existsUnique_isTriangleMultiplicity (ha i) (hc i) (he i) _) (hR _)
        ((h.triangles₁ _ _ _).2 p.2.1) ((h.triangles₂ _ _ _).2 p.2.2)
        fun i _ _ hn hk => hasRectangleWinding_spliceFirstPair (ha i) (hb i) (hc i) (he i) hn hk
    · exact exponentOf_add (fun i => existsUnique_isTriangleMultiplicity (hb i) (hc i) (he i) _)
        (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (he i) _) (hR _)
        ((h.triangles₃ _ _ _).2 p.2.1) ((h.triangles₄ _ _ _).2 p.2.2)
        fun i _ _ hn hk => hasRectangleWinding_spliceSecondPair (ha i) (hb i) (hc i) (he i) hn hk
    · exact exponentOf_add (fun i => CLS.existsUnique_hasClassMultiplicity (ha i) (hb i) _) (hR _)
        (hR _) ((h.discs_ab _ _).2 p.2.1) ((h.rectangles _ _ _ _).2 p.2.2)
        fun i _ _ hn hk => hasRectangleWinding_spliceRectangleFirst (ha i) (hb i) (hc i) (he i) hn hk
    · exact exponentOf_add (fun i => CLS.existsUnique_hasClassMultiplicity (hb i) (hc i) _) (hR _)
        (hR _) ((h.discs_bc _ _).2 p.2.1) ((h.rectangles _ _ _ _).2 p.2.2)
        fun i _ _ hn hk => hasRectangleWinding_spliceRectangleSecond (ha i) (hb i) (hc i) (he i) hn hk
    · exact exponentOf_add (fun i => CLS.existsUnique_hasClassMultiplicity (hc i) (he i) _) (hR _)
        (hR _) ((h.discs_cd _ _).2 p.2.1) ((h.rectangles _ _ _ _).2 p.2.2)
        fun i _ _ hn hk => hasRectangleWinding_spliceRectangleThird (ha i) (hb i) (hc i) (he i) hn hk
    · exact exponentOf_add (hR _) (fun i => CLS.existsUnique_hasClassMultiplicity (ha i) (he i) _)
        (hR _) ((h.rectangles _ _ _ _).2 p.2.1) ((h.discs_ad _ _).2 p.2.2)
        fun i _ _ hn hk => hasRectangleWinding_spliceRectangleLast (ha i) (hb i) (hc i) (he i) hn hk
  rw [← funext hval] at f ⊢
  refine finsum_eq_zero_of_even_fibres glue
    (fun k => weight u (rectangleExponent α β γ δ w k)) f fun k hk => ?_
  by_cases h0 : Polygon.IsRectangleClassIndex α β γ δ k 0
  · exact h.even x y z v k h0 hk
  · have : IsEmpty {t // glue t = k} := by
      refine ⟨fun ⟨t, ht⟩ => h0 ?_⟩
      subst ht
      rcases t with ((((p | p) | p) | p) | p) | p
      · exact Polygon.isRectangleClassIndex_spliceFirstPair hα hβ hγ hδ hαβ hβγ hαγ hγδ hαδ
          p.2.1.1.2 p.2.2.1.2
      · exact Polygon.isRectangleClassIndex_spliceSecondPair hα hβ hγ hδ hαβ hβγ hβδ hγδ hαδ
          p.2.1.1.2 p.2.2.1.2
      · exact (add_neg_cancel (1 : ℤ)) ▸
          Polygon.isRectangleClassIndex_spliceRectangleFirst hα hβ hαβ p.2.1.1.2 p.2.2.1.2
      · exact (add_neg_cancel (1 : ℤ)) ▸
          Polygon.isRectangleClassIndex_spliceRectangleSecond hβ hγ hβγ p.2.1.1.2 p.2.2.1.2
      · exact (add_neg_cancel (1 : ℤ)) ▸
          Polygon.isRectangleClassIndex_spliceRectangleThird hγ hδ hγδ p.2.1.1.2 p.2.2.1.2
      · exact (neg_add_cancel (1 : ℤ)) ▸
          Polygon.isRectangleClassIndex_spliceRectangleLast hα hδ hαδ p.2.1.1.2 p.2.2.1.2
    simp

end FloerAnalysis.Weighted
