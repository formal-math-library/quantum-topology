/-
The parity of the broken pairs whose juxtaposition covers the surface once.
-/
import Canon.FloerAnalysis.Juxtaposition
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Series
import Canon.Lemmas.FloerAnalysis.MINUS.Differential

/-!
# The degeneration parity of a generator

For two families of circles and a path, the parity of a generator `x` is the number modulo two of
the pairs of discs of index one from `x` to a generator and back whose juxtaposition has
multiplicity one at every point off the circles.  It needs neither basepoints nor admissibility.
When the pairs over the other classes of index two are even, the square of the matrix of counting
series is diagonal with these parities, so points of index zero that commute with the discs show
that two paths have one parity.

## Main definitions

* `FloerAnalysis.Degeneration.parity α β J x`: the parity.
* `FloerAnalysis.Degeneration.exponentOf`: non-negative multiplicities as an exponent.
* `FloerAnalysis.Degeneration.SquareInputs`: finiteness, positivity and even pairs.

## Main results

* `FloerAnalysis.Degeneration.matrix_mul_self`: the square of the matrix of series.
* `FloerAnalysis.Degeneration.parity_eq_of_points`: continuation keeps the parity.
* `FloerAnalysis.Degeneration.parity_eq_zero_of_even`: a zero hat differential kills it.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.Degeneration

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ}

/-! ### Exponents -/

/-- Multiplicities at finitely many points as an exponent, negative ones counting zero. -/
def exponentOf (P : Fin l → ℤ → Prop) : Fin l →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (Classical.epsilon (P i)).toNat

/-- The exponent of unique non-negative multiplicities. -/
theorem exponentOf_eq {P : Fin l → ℤ → Prop} {n : Fin l → ℤ}
    (h : ∀ i m, P i m ↔ m = n i) (i : Fin l) : exponentOf P i = (n i).toNat := by
  have : Classical.epsilon (P i) = n i := (h i _).1 (Classical.epsilon_spec ⟨n i, (h i _).2 rfl⟩)
  simp [exponentOf, this]

/-- The exponents of non-negative multiplicities add. -/
theorem exponentOf_add {P Q R : Fin l → ℤ → Prop}
    (hP : ∀ i, ∃! n, P i n) (hQ : ∀ i, ∃! n, Q i n) (hR : ∀ i, ∃! n, R i n)
    (hP0 : ∀ i n, P i n → 0 ≤ n) (hQ0 : ∀ i n, Q i n → 0 ≤ n)
    (hadd : ∀ i n m, P i n → Q i m → R i (n + m)) :
    exponentOf R = exponentOf P + exponentOf Q := by
  choose n hn hnu using hP
  choose m hm hmu using hQ
  have hr : ∀ i r, R i r ↔ r = n i + m i := fun i r =>
    ⟨fun h => (hR i).unique h (hadd i _ _ (hn i) (hm i)),
      fun h => h ▸ hadd i _ _ (hn i) (hm i)⟩
  refine Finsupp.ext fun i => ?_
  rw [Finsupp.add_apply, exponentOf_eq hr,
    exponentOf_eq (n := n) fun i r => ⟨hnu i r, fun h => h ▸ hn i⟩,
    exponentOf_eq (n := m) fun i r => ⟨hmu i r, fun h => h ▸ hm i⟩]
  exact Int.toNat_add (hP0 i _ (hn i)) (hQ0 i _ (hm i))

/-- The exponent with all entries one. -/
def ones (l : ℕ) : Fin l →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

variable (α β : Fin d → Circle → S) (w : Fin l → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The common points of the two tori. -/
abbrev Gen : Type _ := ↥(torus (range ∘ α) ∩ torus (range ∘ β))

/-- The classes between two generators. -/
abbrev Cls (x y : Gen α β) : Type _ :=
  WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) (x : SymmetricProductSpace S d) y

/-- The discs of a class up to translation. -/
abbrev Orbits {x y : Gen α β} (φ : Cls α β x y) :=
  unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ α)) (torus (range ∘ β))
    (x : SymmetricProductSpace S d) y φ

/-- The discs of index one between two generators. -/
abbrev Disc (x y : Gen α β) : Type _ :=
  MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ α) (range ∘ β) J
    (x : SymmetricProductSpace S d) y

/-- The class has multiplicity one at every point off the circles. -/
def IsFull {x y : Gen α β} (φ : Cls α β x y) : Prop :=
  ∀ p ∈ offCurves (range ∘ α) (range ∘ β), IsClassMultiplicity (range ∘ α) (range ∘ β) p φ 1

/-- The exponent of a class at the points `w`. -/
def exponent {x y : Gen α β} (φ : Cls α β x y) : Fin l →₀ ℕ :=
  exponentOf fun i => IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ

/-- The pairs of discs of index one over a class. -/
abbrev PairsOver {x z : Gen α β} (χ : Cls α β x z) : Type _ :=
  Σ (y : Gen α β) (φ : {φ : Cls α β x y // IsMaslovIndex (range ∘ α) (range ∘ β) φ 1})
    (ψ : {ψ : Cls α β y z // IsMaslovIndex (range ∘ α) (range ∘ β) ψ 1 ∧
      juxtapose φ.1 ψ = χ}), ↥(Orbits α β J φ.1) × ↥(Orbits α β J ψ.1)

/-- The pairs of discs of index one from `x` to itself that cover the surface once. -/
abbrev FullPairs (x : Gen α β) : Type _ :=
  Σ χ : {χ : Cls α β x x // IsFull α β χ}, PairsOver α β J χ.1

/-- **The degeneration parity**: the number modulo two of the pairs that cover the surface
once. -/
def parity (x : Gen α β) : ZMod 2 :=
  (Nat.card (FullPairs α β J x) : ZMod 2)

/-- The matrix of the series of the discs of index one. -/
def matrix : Matrix (Gen α β) (Gen α β) (MvPowerSeries (Fin l) (ZMod 2)) :=
  Matrix.of fun x y => series fun t : Disc α β J x y => exponent α β w t.1.1

/-- Finitely many discs of each exponent, non-negative, and evenly many pairs over the classes
of index two other than those that cover the surface once from a generator to itself. -/
structure SquareInputs : Prop where
  /-- The points lie off the circles. -/
  off : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β)
  /-- Each exponent has finitely many discs. -/
  finite : ∀ (x y : Gen α β) (k : Fin l →₀ ℕ),
    Finite {t : Disc α β J x y // exponent α β w t.1.1 = k}
  /-- The discs are non-negative at the points. -/
  nonneg : ∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J φ).Nonempty →
    ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n → 0 ≤ n
  /-- The pairs are even over every other class of index two. -/
  even : ∀ (x z : Gen α β) (χ : Cls α β x z),
    IsMaslovIndex (range ∘ α) (range ∘ β) χ 2 → ¬ (x = z ∧ IsFull α β χ) →
      (Nat.card (PairsOver α β J χ) : ZMod 2) = 0

variable {α β w J}

/-- A class has one multiplicity at a point off the circles. -/
theorem existsUnique_mult {x y : Gen α β} (φ : Cls α β x y) {p : S}
    (hp : p ∈ offCurves (range ∘ α) (range ∘ β)) :
    ∃! n, IsClassMultiplicity (range ∘ α) (range ∘ β) p φ n :=
  CLS.existsUnique_hasClassMultiplicity (notMem_of_mem_offCurves hp).1
    (notMem_of_mem_offCurves hp).2 φ

/-- The exponent of a juxtaposition of non-negative classes. -/
theorem exponent_juxtapose (hoff : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β))
    {x y z : Gen α β} {φ : Cls α β x y} {ψ : Cls α β y z}
    (hφ : ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n → 0 ≤ n)
    (hψ : ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) ψ n → 0 ≤ n) :
    exponent α β w (juxtapose φ ψ) = exponent α β w φ + exponent α β w ψ :=
  exponentOf_add (fun i => existsUnique_mult φ (hoff i)) (fun i => existsUnique_mult ψ (hoff i))
    (fun i => existsUnique_mult (juxtapose φ ψ) (hoff i)) hφ hψ
    fun i _ _ hn hm => isClassMultiplicity_juxtapose (hoff i) x.2 y.2 z.2 hn hm

/-- The exponent at a point is the multiplicity there. -/
theorem exponent_apply (hoff : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β)) {x y : Gen α β}
    {φ : Cls α β x y} {i : Fin l} {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n) :
    exponent α β w φ i = n.toNat := by
  choose m hm hu using fun j => existsUnique_mult φ (hoff j)
  rw [exponent, exponentOf_eq (n := m) fun j r => ⟨hu j r, fun h => h ▸ hm j⟩, hu i n hn]

/-- A full class has exponent one at each point. -/
theorem exponent_of_isFull (hoff : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β))
    {x y : Gen α β} {φ : Cls α β x y} (h : IsFull α β φ) : exponent α β w φ = ones l := by
  refine Finsupp.ext fun i => ?_
  rw [exponent, exponentOf_eq (n := fun _ => 1) (fun i m =>
    ⟨fun hm => (existsUnique_mult φ (hoff i)).unique hm (h _ (hoff i)),
      fun hm => hm ▸ h _ (hoff i)⟩)]
  simp [ones]

variable [Finite (Gen α β)] (hα : CurveFamily.IsCurveFamily α)
  (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)

/-- The composable pairs of discs of index one. -/
abbrev Composable (α β : Fin d → Circle → S) (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (x z : Gen α β) :
    Type _ :=
  Σ y : Gen α β, Disc α β J x y × Disc α β J y z

/-- The class of a composable pair. -/
abbrev glue {x z : Gen α β} (t : Composable α β J x z) : Cls α β x z :=
  juxtapose t.2.1.1.1 t.2.2.1.1

omit [Finite (Gen α β)] in
/-- The composable pairs over a class. -/
def pairsOverEquiv {x z : Gen α β} (χ : Cls α β x z) :
    {t : Composable α β J x z // glue t = χ} ≃ PairsOver α β J χ where
  toFun t := ⟨t.1.1, t.1.2.1.1, ⟨t.1.2.2.1.1, t.1.2.2.1.2, t.2⟩, t.1.2.1.2, t.1.2.2.2⟩
  invFun s := ⟨⟨s.1, ⟨s.2.1, s.2.2.2.1⟩, ⟨s.2.2.1.1, s.2.2.1.2.1⟩, s.2.2.2.2⟩, s.2.2.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Finite (Gen α β)] in
/-- The composable pairs that cover the surface once. -/
def fullPairsEquiv (x : Gen α β) :
    {t : Composable α β J x x // IsFull α β (glue t)} ≃ FullPairs α β J x :=
  ((Equiv.sigmaSubtypeFiberEquivSubtype (fun t : Composable α β J x x => glue t)
    (q := fun χ : Cls α β x x => IsFull α β χ) (p := fun t => IsFull α β (glue t))
    fun _ => Iff.rfl).symm).trans (Equiv.sigmaCongrRight fun c => pairsOverEquiv c.1)

include hα hβ hαβ in
omit [Finite (Gen α β)] in
/-- The pairs over a class other than those that cover the surface once are even. -/
theorem natCard_glue_eq_zero (h : SquareInputs α β w J) {x z : Gen α β} {χ : Cls α β x z}
    (hχ : ¬ (x = z ∧ IsFull α β χ)) :
    (Nat.card {t : Composable α β J x z // glue t = χ} : ZMod 2) = 0 := by
  by_cases h2 : IsMaslovIndex (range ∘ α) (range ∘ β) χ 2
  · rw [Nat.card_congr (pairsOverEquiv χ)]
    exact h.even x z χ h2 hχ
  · have : IsEmpty {t : Composable α β J x z // glue t = χ} := ⟨fun ⟨t, ht⟩ => h2 (ht ▸
      (isMaslovIndex_juxtapose hα hβ hαβ x.2 t.1.2 z.2 t.2.1.1.2 t.2.2.1.2 2).2 rfl)⟩
    simp

omit [Finite (Gen α β)] in
/-- The exponent of a composable pair is that of its class. -/
theorem exponent_glue (h : SquareInputs α β w J) {x z : Gen α β} (t : Composable α β J x z) :
    exponent α β w t.2.1.1.1 + exponent α β w t.2.2.1.1 = exponent α β w (glue t) :=
  (exponent_juxtapose h.off (h.nonneg _ _ _ ⟨_, t.2.1.2.2⟩)
    (h.nonneg _ _ _ ⟨_, t.2.2.2.2⟩)).symm

include hα hβ hαβ in
omit [Finite (Gen α β)] in
/-- **The square of the matrix of series is diagonal with the parities.** -/
theorem matrix_mul_self [Fintype (Gen α β)] [DecidableEq (Gen α β)]
    (h : SquareInputs α β w J) :
    matrix α β w J * matrix α β w J = Matrix.diagonal fun x =>
      MvPowerSeries.monomial (ones l) (parity α β J x) := by
  classical
  refine Matrix.ext fun x z => ?_
  have hfin := finite_composite (fun y => h.finite x y) fun y => h.finite y z
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [matrix, Matrix.of_apply]
  rw [sum_series_mul_series (fun y => h.finite x y) fun y => h.finite y z]
  by_cases hxz : x = z
  · subst hxz
    rw [if_pos rfl, series_eq_monomial_of_fibres glue (exponent α β w) (IsFull α β)
      (exponent_glue h) (fun c hc => exponent_of_isFull h.off hc) hfin fun c hc =>
        natCard_glue_eq_zero hα hβ hαβ h fun hh => hc hh.2, Nat.card_congr (fullPairsEquiv x)]
    rfl
  · rw [if_neg hxz]
    exact series_eq_zero_of_fibres glue (exponent α β w) (exponent_glue h) hfin fun c =>
      natCard_glue_eq_zero hα hβ hαβ h fun hc => hxz hc.1

include hα hβ hαβ in
/-- **A zero hat differential kills the parity.**  When there is one point `w` and the discs of
exponent zero from and to `x` are even in number, the parity of `x` is zero. -/
theorem parity_eq_zero_of_even {v : Fin 1 → S} (h : SquareInputs α β v J) {x : Gen α β}
    (hto : ∀ y, (Nat.card {t : Disc α β J x y // exponent α β v t.1.1 = 0} : ZMod 2) = 0)
    (hfrom : ∀ y, (Nat.card {t : Disc α β J y x // exponent α β v t.1.1 = 0} : ZMod 2) = 0) :
    parity α β J x = 0 := by
  classical
  have := Fintype.ofFinite (Gen α β)
  have key := congrArg (MvPowerSeries.coeff (ones 1))
    (congrFun₂ (matrix_mul_self hα hβ hαβ h) x x)
  rw [Matrix.diagonal_apply_eq, MvPowerSeries.coeff_monomial, if_pos rfl, Matrix.mul_apply,
    map_sum] at key
  rw [← key]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp0 : p.1 = 0 ∨ p.2 = 0 := by
    have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.1 hp) 0
    simp only [Finsupp.add_apply, ones, Finsupp.coe_equivFunOnFinite_symm] at h1
    rcases Nat.eq_zero_or_pos (p.1 0) with h0 | h0
    · exact .inl (Finsupp.ext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
    · exact .inr (Finsupp.ext fun i => by
        rw [Subsingleton.elim i 0]
        show p.2 0 = 0
        omega)
  rcases hp0 with hp0 | hp0
  · rw [hp0]
    simp [matrix, coeff_series, hto y]
  · rw [hp0]
    simp [matrix, coeff_series, hfrom y]

variable {T : Type*} {J' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The points over the classes of index zero. -/
abbrev Point (N : ∀ x y : Gen α β, Cls α β x y → Set T) (x y : Gen α β) : Type _ :=
  Σ φ : {φ : Cls α β x y // IsMaslovIndex (range ∘ α) (range ∘ β) φ 0}, ↥(N x y φ.1)

include hα hβ hαβ in
/-- **Continuation keeps the parity.**  Let points be given over the classes of index zero,
finitely many of each exponent and non-negative, such that the broken pairs over every class of
index one are even in number.  Then two generators joined by an entry with a non-zero series have
one parity; in particular `x` keeps its parity when it has an odd number of points of exponent
zero to itself. -/
theorem parity_eq_of_points (hJ : SquareInputs α β w J) (hJ' : SquareInputs α β w J')
    {N : ∀ x y : Gen α β, Cls α β x y → Set T}
    (hfin : ∀ x y k, Finite {p : Point N x y // exponent α β w p.1.1 = k})
    (hN : ∀ x y (φ : Cls α β x y), (N x y φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n → 0 ≤ n)
    (hends : ∀ (x v : Gen α β) (χ : Cls α β x v),
      IsMaslovIndex (range ∘ α) (range ∘ β) χ 1 →
      (Nat.card ((Σ (y : Gen α β) (φ : {φ : Cls α β x y //
            IsMaslovIndex (range ∘ α) (range ∘ β) φ 1})
          (ψ : {ψ : Cls α β y v // IsMaslovIndex (range ∘ α) (range ∘ β) ψ 0 ∧
            juxtapose φ.1 ψ = χ}), ↥(Orbits α β J φ.1) × ↥(N y v ψ.1)) ⊕
        (Σ (y : Gen α β) (φ : {φ : Cls α β x y //
            IsMaslovIndex (range ∘ α) (range ∘ β) φ 0})
          (ψ : {ψ : Cls α β y v // IsMaslovIndex (range ∘ α) (range ∘ β) ψ 1 ∧
            juxtapose φ.1 ψ = χ}), ↥(N x y φ.1) × ↥(Orbits α β J' ψ.1))) : ZMod 2) = 0)
    {x y : Gen α β} (k : Fin l →₀ ℕ)
    (hk : (Nat.card {p : Point N x y // exponent α β w p.1.1 = k} : ZMod 2) ≠ 0) :
    parity α β J x = parity α β J' y := by
  classical
  have := Fintype.ofFinite (Gen α β)
  set F : Matrix (Gen α β) (Gen α β) (MvPowerSeries (Fin l) (ZMod 2)) :=
    Matrix.of fun x y => series fun p : Point N x y => exponent α β w p.1.1 with hF
  have hne : F x y ≠ 0 := fun h0 => hk <| by
    rw [← coeff_series (fun p : Point N x y => exponent α β w p.1.1) k]
    rw [hF, Matrix.of_apply] at h0
    rw [h0, map_zero]
  have hinj : Function.Injective fun r : ZMod 2 => MvPowerSeries.monomial (ones l) r :=
    fun r r' hr => by
      simpa using congrArg (MvPowerSeries.coeff (ones l)) hr
  refine hinj (eq_of_intertwine (matrix_mul_self hα hβ hαβ hJ) (matrix_mul_self hα hβ hαβ hJ') ?_
    hne)
  refine Matrix.ext fun a v => ?_
  simp only [Matrix.mul_apply, hF, matrix, Matrix.of_apply]
  refine CharTwo.add_eq_zero.1 ?_
  rw [sum_series_mul_series (fun y => hJ.finite a y) fun y => hfin y v,
    sum_series_mul_series (fun y => hfin a y) fun y => hJ'.finite y v,
    series_add (finite_composite (fun y => hJ.finite a y) fun y => hfin y v)
      (finite_composite (fun y => hfin a y) fun y => hJ'.finite y v)]
  refine series_eq_zero_of_fibres (C := Cls α β a v)
    (Sum.elim (fun t => juxtapose t.2.1.1.1 t.2.2.1.1) fun t => juxtapose t.2.1.1.1 t.2.2.1.1)
    (exponent α β w) ?_ (finite_elim (finite_composite (fun y => hJ.finite a y) fun y => hfin y v)
      (finite_composite (fun y => hfin a y) fun y => hJ'.finite y v)) fun χ => ?_
  · rintro (t | t)
    · exact (exponent_juxtapose hJ.off (hJ.nonneg _ _ _ ⟨_, t.2.1.2.2⟩)
        (hN _ _ _ ⟨_, t.2.2.2.2⟩)).symm
    · exact (exponent_juxtapose hJ.off (hN _ _ _ ⟨_, t.2.1.2.2⟩)
        (hJ'.nonneg _ _ _ ⟨_, t.2.2.2.2⟩)).symm
  by_cases h1 : IsMaslovIndex (range ∘ α) (range ∘ β) χ 1
  · rw [← hends a v χ h1]
    refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeSum.trans (Equiv.sumCongr ?_ ?_)))
    · exact
        { toFun := fun t => ⟨t.1.1, t.1.2.1.1, ⟨t.1.2.2.1.1, t.1.2.2.1.2, t.2⟩, t.1.2.1.2,
            t.1.2.2.2⟩
          invFun := fun s => ⟨⟨s.1, ⟨s.2.1, s.2.2.2.1⟩, ⟨s.2.2.1.1, s.2.2.1.2.1⟩, s.2.2.2.2⟩,
            s.2.2.1.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · exact
        { toFun := fun t => ⟨t.1.1, t.1.2.1.1, ⟨t.1.2.2.1.1, t.1.2.2.1.2, t.2⟩, t.1.2.1.2,
            t.1.2.2.2⟩
          invFun := fun s => ⟨⟨s.1, ⟨s.2.1, s.2.2.2.1⟩, ⟨s.2.2.1.1, s.2.2.1.2.1⟩, s.2.2.2.2⟩,
            s.2.2.1.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  · refine Eq.trans (congrArg Nat.cast (Nat.card_eq_zero.2 (.inl ⟨?_⟩))) Nat.cast_zero
    rintro ⟨t | t, ht⟩
    · exact h1 (ht ▸ (isMaslovIndex_juxtapose hα hβ hαβ a.2 t.1.2 v.2 t.2.1.1.2 t.2.2.1.2 1).2 rfl)
    · exact h1 (ht ▸ (isMaslovIndex_juxtapose hα hβ hαβ a.2 t.1.2 v.2 t.2.1.1.2 t.2.2.1.2 1).2 rfl)

end FloerAnalysis.Degeneration
