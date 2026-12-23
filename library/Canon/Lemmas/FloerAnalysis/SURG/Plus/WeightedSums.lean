/-
Sums of weights of discs and triangles, with values in any algebra of characteristic two.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap

/-!
# Weighted sums of discs and triangles

Each of finitely many points has a value `u i` in a commutative algebra over the field with two
elements, and a disc or triangle of multiplicities `n i` has the weight `∏ i, u i ^ n i`.  When
only finitely many have non-zero weight and the configurations over each class of non-zero weight
are evenly many, the sums of the weights satisfy the identities of the complexes.  With a
nilpotent value at the basepoint, Laurent variables at pairs of points and dual numbers, one
identity bounds the multiplicity at the basepoint, records jumps across curves and differentiates
along loops at once.

## Main definitions

* `FloerAnalysis.Weighted.weight`: the value of an exponent.
* `FloerAnalysis.Weighted.discSum`, `FloerAnalysis.Weighted.triangleSum`: the sums.

## Main results

* `FloerAnalysis.Weighted.finsum_eq_zero_of_even_fibres`: even fibres add up to zero.
* `FloerAnalysis.Weighted.sum_discSum_mul_discSum`: the square of the disc sums is zero.
* `FloerAnalysis.Weighted.triangleSum_leibniz`: the chain map identity of the triangle sums.
-/

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.Weighted

/-! ### Sums of finite support -/

section Sums

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

/-- A function of the fibres that is non-zero only on fibres of even size adds up to zero. -/
theorem finsum_eq_zero_of_even_fibres {T C : Type*} (g : T → C) (v : C → M)
    (hfin : (support fun t => v (g t)).Finite)
    (h : ∀ c, v c ≠ 0 → (Nat.card {t // g t = c} : ZMod 2) = 0) : ∑ᶠ t, v (g t) = 0 := by
  classical
  rw [finsum_eq_sum _ hfin, ← Finset.sum_fiberwise_of_maps_to (t := hfin.toFinset.image g)
    (fun t ht => Finset.mem_image_of_mem g ht)]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2], Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul (ZMod 2)]
  by_cases hv : v c = 0
  · rw [hv, smul_zero]
  · suffices hcard : (hfin.toFinset.filter fun t => g t = c).card = Nat.card {t // g t = c} by
      rw [hcard, h c hv, zero_smul]
    refine (Nat.subtype_card _ fun t => ?_).symm
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_support, and_iff_right_iff_imp]
    exact fun e => e ▸ hv

omit [Module (ZMod 2) M] in
/-- A sum over a disjoint union is the sum of the two sums. -/
theorem finsum_sumElim {T T' : Type*} {f : T → M} {f' : T' → M} (hf : (support f).Finite)
    (hf' : (support f').Finite) :
    (support (Sum.elim f f')).Finite ∧ ∑ᶠ t, Sum.elim f f' t = ∑ᶠ t, f t + ∑ᶠ t, f' t := by
  classical
  have hs : support (Sum.elim f f') ⊆ ↑(hf.toFinset.disjSum hf'.toFinset) := by
    rintro (t | t) ht <;> simpa using ht
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_disjSum, finsum_eq_sum _ hf,
    finsum_eq_sum _ hf']
  rfl

end Sums

variable {Λ : Type*} [CommRing Λ]

/-- **A sum of products of sums** is a sum over the composable pairs. -/
theorem sum_finsum_mul_finsum {ι : Type*} [Fintype ι] {T T' : ι → Type*} {a : ∀ i, T i → Λ}
    {b : ∀ i, T' i → Λ} (ha : ∀ i, (support (a i)).Finite) (hb : ∀ i, (support (b i)).Finite) :
    (support fun p : Σ i, T i × T' i => a p.1 p.2.1 * b p.1 p.2.2).Finite ∧
      ∑ i, (∑ᶠ t, a i t) * ∑ᶠ t, b i t =
        ∑ᶠ p : Σ i, T i × T' i, a p.1 p.2.1 * b p.1 p.2.2 := by
  classical
  set s : Finset (Σ i, T i × T' i) :=
    Finset.univ.sigma fun i => (ha i).toFinset ×ˢ (hb i).toFinset with hs_def
  have hs : (support fun p : Σ i, T i × T' i => a p.1 p.2.1 * b p.1 p.2.2) ⊆ ↑s := fun p hp => by
    simp only [hs_def, Finset.coe_sigma, mem_sigma_iff, Finset.coe_univ, Set.mem_univ, true_and,
      Finset.mem_coe, Finset.mem_product, Set.Finite.mem_toFinset, mem_support]
    exact ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩
  refine ⟨s.finite_toSet.subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs, hs_def, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_eq_sum _ (ha i), finsum_eq_sum _ (hb i), Finset.sum_mul_sum, Finset.sum_product]

/-! ### Weights -/

variable {l : ℕ} (u : Fin l → Λ)

/-- The value of an exponent at the values `u` of the points. -/
def weight (e : Fin l →₀ ℕ) : Λ := ∏ i, u i ^ e i

/-- The weights multiply. -/
theorem weight_add (e e' : Fin l →₀ ℕ) : weight u (e + e') = weight u e * weight u e' := by
  simp [weight, pow_add, Finset.prod_mul_distrib]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-! ### Discs -/

section Discs

variable (α β : Fin d → Circle → S) (w : Fin l → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The weight of a disc of index one. -/
def discWeight {x y : Degeneration.Gen α β} (t : Degeneration.Disc α β J x y) : Λ :=
  weight u (Degeneration.exponent α β w t.1.1)

/-- The sum of the weights of the discs of index one between two generators. -/
def discSum (x y : Degeneration.Gen α β) : Λ :=
  ∑ᶠ t : Degeneration.Disc α β J x y, discWeight u α β w J t

/-- Finitely many discs of non-zero weight, non-negative at the points, evenly many pairs over
each class of index two and non-zero weight that is no full loop, and vanishing degeneration
parities unless the weight of a full loop is zero. -/
structure DiscEnds : Prop where
  /-- The points lie off the circles. -/
  off : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β)
  /-- Finitely many discs have a non-zero weight. -/
  finite : ∀ x y, (support (discWeight u α β w J (x := x) (y := y))).Finite
  /-- The discs are non-negative at the points. -/
  nonneg : ∀ (x y : Degeneration.Gen α β) (t : Degeneration.Disc α β J x y) i n,
    IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1 n → 0 ≤ n
  /-- The pairs are even over the classes of index two of non-zero weight but the full loops. -/
  even : ∀ (x z : Degeneration.Gen α β) (χ : Degeneration.Cls α β x z),
    IsMaslovIndex (range ∘ α) (range ∘ β) χ 2 → weight u (Degeneration.exponent α β w χ) ≠ 0 →
    ¬ (x = z ∧ Degeneration.IsFull α β χ) →
      (Nat.card {t : Degeneration.Composable α β J x z // Degeneration.glue t = χ} : ZMod 2) = 0
  /-- The pairs over all full loops at a generator are even if their weight is not zero. -/
  parity : ∀ x : Degeneration.Gen α β, weight u (Degeneration.ones l) ≠ 0 →
    Degeneration.parity α β J x = 0

variable {u α β w J} [Algebra (ZMod 2) Λ]

/-- **The square of the disc sums is zero.** -/
theorem sum_discSum_mul_discSum (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hαβ : Crosses α β) [Fintype (Degeneration.Gen α β)] (h : DiscEnds u α β w J)
    (x z : Degeneration.Gen α β) :
    ∑ y, discSum u α β w J x y * discSum u α β w J y z = 0 := by
  obtain ⟨hfin, e⟩ := sum_finsum_mul_finsum (Λ := Λ) (fun y => h.finite x y) fun y => h.finite y z
  simp only [discSum]
  rw [e]
  have hw : ∀ t : Degeneration.Composable α β J x z,
      discWeight u α β w J t.2.1 * discWeight u α β w J t.2.2 =
        weight u (Degeneration.exponent α β w (Degeneration.glue t)) := fun t => by
    rw [discWeight, discWeight, ← weight_add,
      Degeneration.exponent_juxtapose h.off (h.nonneg _ _ t.2.1) (h.nonneg _ _ t.2.2)]
  simp only [hw] at hfin ⊢
  classical
  -- the full loops at one generator are taken together
  let key : Degeneration.Composable α β J x z → Option (Degeneration.Cls α β x z) := fun t =>
    if x = z ∧ Degeneration.IsFull α β (Degeneration.glue t) then none
    else some (Degeneration.glue t)
  let val : Option (Degeneration.Cls α β x z) → Λ := fun c =>
    c.elim (weight u (Degeneration.ones l)) fun χ => weight u (Degeneration.exponent α β w χ)
  have hv : (fun t : Degeneration.Composable α β J x z =>
      weight u (Degeneration.exponent α β w (Degeneration.glue t))) = fun t => val (key t) := by
    funext t
    by_cases ht : x = z ∧ Degeneration.IsFull α β (Degeneration.glue t)
    · simp [key, val, ht, Degeneration.exponent_of_isFull h.off ht.2]
    · simp [key, val, ht]
  rw [hv] at hfin ⊢
  refine finsum_eq_zero_of_even_fibres key val hfin fun c hc => ?_
  cases c with
  | none =>
    by_cases hxz : x = z
    · subst hxz
      rw [← h.parity x hc, Degeneration.parity,
        ← Nat.card_congr (Degeneration.fullPairsEquiv x)]
      exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun t => by simp [key]))
    · have : IsEmpty {t // key t = none} := ⟨fun t => hxz <| by
        by_contra hne
        simpa [key, hne] using t.2⟩
      simp
  | some χ =>
    by_cases h2 : IsMaslovIndex (range ∘ α) (range ∘ β) χ 2 ∧
        ¬ (x = z ∧ Degeneration.IsFull α β χ)
    · refine Eq.trans (congrArg Nat.cast (Nat.card_congr
        (Equiv.subtypeEquivRight fun t => ?_))) (h.even x z χ h2.1 hc h2.2)
      by_cases ht : x = z ∧ Degeneration.IsFull α β (Degeneration.glue t)
      · simp only [key, if_pos ht, reduceCtorEq, false_iff]
        exact fun e => h2.2 (e ▸ ht)
      · simp [key, ht]
    · have : IsEmpty {t // key t = some χ} := ⟨fun t => h2 <| by
        obtain ⟨t, ht⟩ := t
        by_cases hfull : x = z ∧ Degeneration.IsFull α β (Degeneration.glue t)
        · simp [key, hfull] at ht
        · obtain rfl : Degeneration.glue t = χ := by simpa [key, hfull] using ht
          exact ⟨(isMaslovIndex_juxtapose hα hβ hαβ x.2 t.1.2 z.2 t.2.1.1.2 t.2.2.1.2 2).2 rfl,
            hfull⟩⟩
      simp

end Discs

/-! ### Triangles -/

section Triangles

variable (α β γ : Fin d → Circle → S) (w : Fin l → S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The exponent of a class of triangles at the points. -/
def triangleExponent {x : Degeneration.Gen α β} {y : Degeneration.Gen β γ}
    {v : Degeneration.Gen α γ}
    (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x.1 y.1 v.1) :
    Fin l →₀ ℕ :=
  Degeneration.exponentOf fun i => IsTriangleMultiplicity (w i) ψ

/-- The rigid triangles between three generators. -/
abbrev Triangle (x : Degeneration.Gen α β) (y : Degeneration.Gen β γ) (v : Degeneration.Gen α γ) :
    Type _ :=
  MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
    (x : SymmetricProductSpace S d) y v

/-- The weight of a rigid triangle. -/
def triangleWeight {x : Degeneration.Gen α β} {y : Degeneration.Gen β γ}
    {v : Degeneration.Gen α γ} (t : Triangle α β γ K x y v) : Λ :=
  weight u (triangleExponent α β γ w t.1.1)

/-- The sum of the weights of the rigid triangles between three generators. -/
def triangleSum (x : Degeneration.Gen α β) (y : Degeneration.Gen β γ)
    (v : Degeneration.Gen α γ) : Λ :=
  ∑ᶠ t : Triangle α β γ K x y v, triangleWeight u α β γ w K t

/-- Finitely many triangles of non-zero weight, non-negative at the points, and evenly many
configurations over each class of index one and non-zero weight, beside the discs of the three
pairs. -/
structure TriangleEnds : Prop where
  /-- The points lie off the circles. -/
  off : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k)
  /-- Finitely many discs of the first pair have a non-zero weight. -/
  finite_ab : ∀ x x', (support (discWeight u α β w Jab (x := x) (y := x'))).Finite
  /-- Finitely many discs of the second pair have a non-zero weight. -/
  finite_bc : ∀ y y', (support (discWeight u β γ w Jbc (x := y) (y := y'))).Finite
  /-- Finitely many discs of the third pair have a non-zero weight. -/
  finite_ac : ∀ v v', (support (discWeight u α γ w Jac (x := v) (y := v'))).Finite
  /-- Finitely many triangles have a non-zero weight. -/
  finite : ∀ x y v,
    (support (triangleWeight u α β γ w K (x := x) (y := y) (v := v))).Finite
  /-- The discs of the first pair are non-negative at the points. -/
  nonneg_ab : ∀ (x x' : Degeneration.Gen α β) (t : Degeneration.Disc α β Jab x x') i n,
    IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1 n → 0 ≤ n
  /-- The discs of the second pair are non-negative at the points. -/
  nonneg_bc : ∀ (y y' : Degeneration.Gen β γ) (t : Degeneration.Disc β γ Jbc y y') i n,
    IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i) t.1.1 n → 0 ≤ n
  /-- The discs of the third pair are non-negative at the points. -/
  nonneg_ac : ∀ (v v' : Degeneration.Gen α γ) (t : Degeneration.Disc α γ Jac v v') i n,
    IsClassMultiplicity (range ∘ α) (range ∘ γ) (w i) t.1.1 n → 0 ≤ n
  /-- The triangles are non-negative at the points. -/
  nonneg : ∀ x y v (t : Triangle α β γ K x y v) i n,
    IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n
  /-- The configurations over a class of index one and non-zero weight are evenly many. -/
  even : ∀ x y v (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (x : Degeneration.Gen α β).1 (y : Degeneration.Gen β γ).1 (v : Degeneration.Gen α γ).1),
    IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 →
    weight u (triangleExponent α β γ w ψ) ≠ 0 →
    (Nat.card {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t =
      ψ} : ZMod 2) = 0

variable {u α β γ w Jab Jbc Jac K} [Algebra (ZMod 2) Λ]

/-- **The chain map identity of the triangle sums.** -/
theorem triangleSum_leibniz (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    [Fintype (Degeneration.Gen α β)] [Fintype (Degeneration.Gen β γ)]
    [Fintype (Degeneration.Gen α γ)] (h : TriangleEnds u α β γ w Jab Jbc Jac K)
    (x : Degeneration.Gen α β) (y : Degeneration.Gen β γ) (v : Degeneration.Gen α γ) :
    ∑ v', triangleSum u α β γ w K x y v' * discSum u α γ w Jac v' v =
      ∑ x', discSum u α β w Jab x x' * triangleSum u α β γ w K x' y v +
        ∑ y', discSum u β γ w Jbc y y' * triangleSum u α β γ w K x y' v := by
  obtain ⟨f₁, e₁⟩ := sum_finsum_mul_finsum (Λ := Λ) (fun x' => h.finite_ab x x')
    fun x' => h.finite x' y v
  obtain ⟨f₂, e₂⟩ := sum_finsum_mul_finsum (Λ := Λ) (fun y' => h.finite_bc y y')
    fun y' => h.finite x y' v
  obtain ⟨f₃, e₃⟩ := sum_finsum_mul_finsum (Λ := Λ) (fun v' => h.finite x y v')
    fun v' => h.finite_ac v' v
  have : CharP Λ 2 ∨ Subsingleton Λ := by
    rcases subsingleton_or_nontrivial Λ with hΛ | hΛ
    · exact Or.inr hΛ
    · exact Or.inl (charP_of_injective_algebraMap (algebraMap (ZMod 2) Λ).injective 2)
  rcases this with hΛ | hΛ
  swap
  · exact Subsingleton.elim _ _
  refine (CharTwo.add_eq_zero.1 ?_).symm
  obtain ⟨f₁₂, e₁₂⟩ := finsum_sumElim f₁ f₂
  obtain ⟨f, e⟩ := finsum_sumElim f₁₂ f₃
  simp only [discSum, triangleSum]
  rw [e₁, e₂, e₃, ← e₁₂, ← e]
  have ha : ∀ i, ∀ k, w i ∉ (range ∘ α) k := fun i k => (h.off i k).1
  have hb : ∀ i, ∀ k, w i ∉ (range ∘ β) k := fun i k => (h.off i k).2.1
  have hc : ∀ i, ∀ k, w i ∉ (range ∘ γ) k := fun i k => (h.off i k).2.2
  set glue := MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v
  have hval : (Sum.elim (Sum.elim
      (fun p : Σ x', Degeneration.Disc α β Jab x x' × Triangle α β γ K x' y v =>
        discWeight u α β w Jab p.2.1 * triangleWeight u α β γ w K p.2.2)
      fun p : Σ y', Degeneration.Disc β γ Jbc y y' × Triangle α β γ K x y' v =>
        discWeight u β γ w Jbc p.2.1 * triangleWeight u α β γ w K p.2.2)
      fun p : Σ v', Triangle α β γ K x y v' × Degeneration.Disc α γ Jac v' v =>
        triangleWeight u α β γ w K p.2.1 * discWeight u α γ w Jac p.2.2) =
      fun t => weight u (triangleExponent α β γ w (glue t)) := by
    funext t
    rcases t with (p | p) | p
    · refine (weight_add u _ _).symm.trans (congrArg (weight u) (Eq.symm ?_))
      exact Degeneration.exponentOf_add
        (fun i => CLS.existsUnique_hasClassMultiplicity (ha i) (hb i) p.2.1.1.1)
        (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) p.2.2.1.1)
        (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) _)
        (h.nonneg_ab _ _ p.2.1) (h.nonneg _ _ _ p.2.2)
        fun i _ _ hn hm => isTriangleMultiplicity_spliceFirst (ha i) (hb i) (hc i) hn hm
    · refine (weight_add u _ _).symm.trans (congrArg (weight u) (Eq.symm ?_))
      exact Degeneration.exponentOf_add
        (fun i => CLS.existsUnique_hasClassMultiplicity (hb i) (hc i) p.2.1.1.1)
        (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) p.2.2.1.1)
        (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) _)
        (h.nonneg_bc _ _ p.2.1) (h.nonneg _ _ _ p.2.2)
        fun i _ _ hn hm => isTriangleMultiplicity_spliceSecond (ha i) (hb i) (hc i) hn hm
    · refine (weight_add u _ _).symm.trans (congrArg (weight u) (Eq.symm ?_))
      exact Degeneration.exponentOf_add
        (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) p.2.1.1.1)
        (fun i => CLS.existsUnique_hasClassMultiplicity (ha i) (hc i) p.2.2.1.1)
        (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) _)
        (h.nonneg _ _ _ p.2.1) (h.nonneg_ac _ _ p.2.2)
        fun i _ _ hn hm => isTriangleMultiplicity_spliceThird (ha i) (hb i) (hc i) hn hm
  rw [hval] at f ⊢
  refine finsum_eq_zero_of_even_fibres glue (fun ψ => weight u (triangleExponent α β γ w ψ)) f
    fun ψ hψ => ?_
  by_cases h1 : IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1
  · exact h.even x y v ψ h1 hψ
  · have : IsEmpty {t // glue t = ψ} := by
      refine ⟨fun ⟨t, ht⟩ => h1 ?_⟩
      subst ht
      rcases t with ((t | t) | t)
      · exact Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
      · exact Polygon.isTriangleIndex_spliceSecond hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
      · exact Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
    simp

end Triangles

end FloerAnalysis.Weighted
