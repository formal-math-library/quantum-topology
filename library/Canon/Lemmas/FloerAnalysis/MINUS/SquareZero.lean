/-
The square of the minus differential of a diagram from the ends of the classes of index two.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.HAT.OneManifoldParity
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.FloerAnalysis.MINUS.SquareZero.Core

/-!
# The square of the minus differential

The coefficient of `U^k z` in `∂⁻ (∂⁻ x)` counts the pairs of discs of index one from `x` through
a generator to `z`, and they are sorted by the classes of index two that they juxtapose to, of any
multiplicities at the basepoints.  Over a class from `x` to another generator the sequences of
discs have chain subsequences, so with charts and gluing the pairs are the boundary of a compact
one-manifold and even in number.  Over the classes from a generator to itself, where boundary
degenerations occur, evenness of all the pairs together is the vanishing of the degeneration
parity.

## Main definitions

* `FloerAnalysis.MinusDifferential.BrokenPair`: the pairs of discs of index one over a class.

## Main results

* `FloerAnalysis.MinusDifferential.coeff_comp_self_eq_zero_of_brokenPairs`: even pairs over the
  classes of a coefficient of `∂⁻ ∂⁻` make it zero.
* `FloerAnalysis.MinusDifferential.coeff_comp_self_eq_zero_of_sum`: so does an even number of all
  these pairs together.
* `FloerAnalysis.MinusDifferential.natCard_brokenPair_eq_zero_of_finite`,
  `natCard_brokenPair_eq_zero_of_chains`: chain subsequences, charts and gluing give even pairs.
* `FloerAnalysis.MinusDifferential.comp_self_eq_zero_of_ends`: the square from these inputs and
  the parity of the pairs over the classes from a generator to itself.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.MinusDifferential

variable {D : PointedDiagram}
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- With finitely many discs of index one between any two generators there are finitely many
pairs over each class. -/
theorem finite_brokenPair
    (hfin : ∀ x y : D.Generator, Finite (IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1)) {x z : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1) :
    Finite (BrokenPair D J φ) := by
  have := D.finite_generator
  exact GLUA.finite_sigma_pairs
    (Q := fun (y : D.Generator) φ₁ φ₂ => IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1 ∧
      juxtapose φ₁ φ₂ = φ)
    (Q' := fun (y : D.Generator) φ₂ => IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1)
    (M := fun y φ => unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (N := fun y φ => unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) y.1 z.1 φ)
    (hfin x) (fun y => hfin y z) fun y a b ha hb O₁ O₂ => ⟨ha, hb.1⟩

/-- The classes in whose moduli spaces a disc to `z` lies are one class. -/
theorem sigma_eq_of_mem_moduliSpace_left {y y' : D.Generator}
    {z : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z}
    {φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y'.1 z}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ y.1 z φ)
    (h' : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ y'.1 z φ') :
    (⟨y, φ⟩ : Σ a : D.Generator, WhitneyClass _ _ a.1 z) = ⟨y', φ'⟩ := by
  obtain ⟨-, hu, rfl, -⟩ := h
  obtain ⟨-, hu', rfl, -⟩ := h'
  obtain rfl : y = y' :=
    Subtype.ext ((hu.1 StripPath.bottomPoint rfl).symm.trans (hu'.1 StripPath.bottomPoint rfl))
  rfl

/-- Two pairs are equal when their classes and their members are. Stated for abstract types, where
the nested pairs are cheap to check. -/
theorem sigma_pairs_ext {ι X Y : Type*} {A B : ι → Type*} {P : ∀ i, A i → Prop}
    {Q : ∀ i, {a // P i a} → B i → Prop} {M : ∀ i, {a // P i a} → Set X}
    {N : ∀ i (a : {a // P i a}), {b // Q i a b} → Set Y}
    {s t : Σ (i : ι) (a : {a // P i a}) (b : {b // Q i a b}), M i a × N i a b}
    (hA : (⟨s.1, s.2.1.1⟩ : Σ i, A i) = ⟨t.1, t.2.1.1⟩)
    (hB : (⟨s.1, s.2.2.1.1⟩ : Σ i, B i) = ⟨t.1, t.2.2.1.1⟩) (hM : s.2.2.2.1.1 = t.2.2.2.1.1)
    (hN : s.2.2.2.2.1 = t.2.2.2.2.1) : s = t := by
  obtain ⟨i, ⟨a, ha⟩, ⟨b, hb⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ := s
  obtain ⟨i', ⟨a', ha'⟩, ⟨b', hb'⟩, ⟨u', hu'⟩, ⟨v', hv'⟩⟩ := t
  cases hA
  cases hB
  cases hM
  cases hN
  rfl

variable {l : ℕ} {w : Fin l → D.Surface}

/-- The class of a pair of discs of a coefficient of the square has index two and the multiplicities
of the coefficient. -/
theorem index_and_multiplicity_of_pair
    (hw : ∀ i, w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {x z : D.Generator}
    {k : Fin l →₀ ℕ}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1}
    (hne : Nonempty {t : Σ y : D.Generator, Σ q : ↥(Finset.HasAntidiagonal.antidiagonal k),
        Discs SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) w J q.1.1 x.1 y.1 ×
          Discs SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) w J q.1.2 y.1 z.1 //
      juxtapose t.2.2.1.1.1 t.2.2.2.1.1 = φ}) :
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 ∧
      ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ (k i) := by
  obtain ⟨⟨t, rfl⟩⟩ := hne
  have ha := t.2.2.1.1.2
  have hb := t.2.2.2.1.2
  refine ⟨(isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 t.1.2
    z.2 ha.1 hb.1 2).2 rfl, fun i => ?_⟩
  have hsum : (k i : ℤ) = t.2.1.1.1 i + t.2.1.1.2 i := by
    exact_mod_cast (DFunLike.congr_fun (Finset.HasAntidiagonal.mem_antidiagonal.1 t.2.1.2) i).symm
  rw [hsum]
  exact isClassMultiplicity_juxtapose (hw i) x.2 t.1.2 z.2 ((ha.2.2 i _).2 rfl)
    ((hb.2.2 i _).2 rfl)

/-- Pairs that carry labels are the pairs without labels when every pair determines its labels.
Stated for abstract types, where the nested pairs are cheap to check. -/
theorem nonempty_labelled_pairs_equiv {ι K F : Type*} {A B : ι → Type*} {P : ∀ i, A i → Prop}
    {P' : K → ∀ i, A i → Prop} {Q : ∀ i, B i → Prop} {Q' : K → ∀ i, B i → Prop}
    {M : ∀ i, A i → Type*} {N : ∀ i, B i → Type*} {j : ∀ i, A i → B i → F} {f : F}
    {S : Finset (K × K)} (hP : ∀ k i a, P' k i a → P i a) (hQ : ∀ k i b, Q' k i b → Q i b)
    (uP : ∀ k k' i a, P' k i a → P' k' i a → k = k')
    (uQ : ∀ k k' i b, Q' k i b → Q' k' i b → k = k')
    (h : ∀ i a b, P i a → Q i b → j i a b = f → M i a → N i b →
      ∃ q ∈ S, P' q.1 i a ∧ Q' q.2 i b) :
    Nonempty ({t : Σ i, Σ q : S, (Σ a : {a // P' q.1.1 i a}, M i a.1) ×
        (Σ b : {b // Q' q.1.2 i b}, N i b.1) // j t.1 t.2.2.1.1.1 t.2.2.2.1.1 = f} ≃
      Σ (i : ι) (a : {a // P i a}) (b : {b // Q i b ∧ j i a.1 b = f}), M i a.1 × N i b.1) := by
  have key : ∀ {i} {a : A i} {b : B i} (u : M i a) (v : N i b) (p q : K × K) (hp : p ∈ S)
      (hq : q ∈ S) (ha : P' p.1 i a) (ha' : P' q.1 i a) (hb : Q' p.2 i b) (hb' : Q' q.2 i b),
      (⟨⟨p, hp⟩, ⟨⟨a, ha⟩, u⟩, ⟨b, hb⟩, v⟩ : Σ q : S, (Σ a : {a // P' q.1.1 i a}, M i a.1) ×
        (Σ b : {b // Q' q.1.2 i b}, N i b.1)) = ⟨⟨q, hq⟩, ⟨⟨a, ha'⟩, u⟩, ⟨b, hb'⟩, v⟩ := by
    intro i a b u v p q hp hq ha ha' hb hb'
    have e : p = q := Prod.ext (uP _ _ _ _ ha ha') (uQ _ _ _ _ hb hb')
    subst e
    rfl
  choose q hq hqa hqb using h
  exact ⟨⟨fun t => ⟨t.1.1, ⟨t.1.2.2.1.1.1, hP _ _ _ t.1.2.2.1.1.2⟩,
      ⟨t.1.2.2.2.1.1, hQ _ _ _ t.1.2.2.2.1.2, t.2⟩, t.1.2.2.1.2, t.1.2.2.2.2⟩,
    fun t => ⟨⟨t.1, ⟨q _ _ _ t.2.1.2 t.2.2.1.2.1 t.2.2.1.2.2 t.2.2.2.1 t.2.2.2.2,
        hq _ _ _ _ _ _ _ _⟩, ⟨⟨t.2.1.1, hqa _ _ _ _ _ _ _ _⟩, t.2.2.2.1⟩,
      ⟨t.2.2.1.1, hqb _ _ _ _ _ _ _ _⟩, t.2.2.2.2⟩, t.2.2.1.2.2⟩,
    fun t => Subtype.ext (Sigma.ext rfl (heq_of_eq (key _ _ _ _ _ _ _ _ _ _))), fun t => rfl⟩⟩

/-- The pairs of discs of a coefficient of the square over a class of index two with its
multiplicities are the broken pairs over the class. -/
theorem nonempty_fibre_equiv
    (hw : ∀ i, w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hpos : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n)
    {x z : D.Generator} {k : Fin l →₀ ℕ}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1)
    (hk : ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ (k i)) :
    Nonempty ({t : Σ y : D.Generator, Σ q : ↥(Finset.HasAntidiagonal.antidiagonal k),
        Discs SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) w J q.1.1 x.1 y.1 ×
          Discs SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) w J q.1.2 y.1 z.1 //
      juxtapose t.2.2.1.1.1 t.2.2.2.1.1 = φ} ≃ BrokenPair D J φ) := by
  have hmult : ∀ i,
      (∀ j, w i ∉ (range ∘ D.lower) j) ∧ ∀ j, w i ∉ (range ∘ D.upper) j := fun i =>
    notMem_of_mem_offCurves (hw i)
  have huniq : ∀ {u v : D.Generator}
      {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) u.1 v.1},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → μ = 1 :=
    fun {_ _ ψ} hψ μ hμ =>
    (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses ψ).unique hμ hψ
  refine nonempty_labelled_pairs_equiv
    (j := fun (y : D.Generator) φ₁ φ₂ => juxtapose φ₁ φ₂)
    (P' := fun (q : Fin l →₀ ℕ) (y : D.Generator) φ =>
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          φ μ → μ = 1) ∧
        ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          (w i) φ n ↔ n = q i)
    (Q' := fun (q : Fin l →₀ ℕ) (y : D.Generator) φ =>
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          φ μ → μ = 1) ∧
        ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          (w i) φ n ↔ n = q i)
    (P := fun (y : D.Generator) φ => IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (Q := fun (y : D.Generator) φ => IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (M := fun y φ => unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (N := fun y φ => unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) y.1 z.1 φ)
    (fun _ _ _ h => h.1) (fun _ _ _ h => h.1)
    (fun _ _ _ _ h h' => Finsupp.ext fun i => by
      exact_mod_cast (h'.2.2 i _).1 ((h.2.2 i _).2 rfl))
    (fun _ _ _ _ h h' => Finsupp.ext fun i => by
      exact_mod_cast (h'.2.2 i _).1 ((h.2.2 i _).2 rfl))
    fun y φ₁ φ₂ h₁ h₂ hj O₁ O₂ => ?_
  choose n₁ hn₁ hu₁ using fun i =>
    CLS.existsUnique_hasClassMultiplicity (hmult i).1 (hmult i).2 φ₁
  choose n₂ hn₂ hu₂ using fun i =>
    CLS.existsUnique_hasClassMultiplicity (hmult i).1 (hmult i).2 φ₂
  let q₁ : Fin l →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (n₁ i).toNat
  let q₂ : Fin l →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (n₂ i).toNat
  have hq₁ : ∀ i, (q₁ i : ℤ) = n₁ i := fun i =>
    Int.toNat_of_nonneg (hpos x y φ₁ ⟨_, O₁.2⟩ i _ (hn₁ i))
  have hq₂ : ∀ i, (q₂ i : ℤ) = n₂ i := fun i =>
    Int.toNat_of_nonneg (hpos y z φ₂ ⟨_, O₂.2⟩ i _ (hn₂ i))
  refine ⟨(q₁, q₂), Finset.HasAntidiagonal.mem_antidiagonal.2 (Finsupp.ext fun i => ?_),
    ⟨h₁, huniq h₁, fun i n => ⟨fun h => (hu₁ i n h).trans (hq₁ i).symm,
      fun h => by rw [h, hq₁]; exact hn₁ i⟩⟩,
    ⟨h₂, huniq h₂, fun i n => ⟨fun h => (hu₂ i n h).trans (hq₂ i).symm,
      fun h => by rw [h, hq₂]; exact hn₂ i⟩⟩⟩
  have := DiagramClasses.hasClassMultiplicity_unique (hmult i).1 (hmult i).2
    (isClassMultiplicity_juxtapose (hw i) x.2 y.2 z.2 (hn₁ i) (hn₂ i)) (hj ▸ hk i)
  show q₁ i + q₂ i = k i
  have := hq₁ i
  have := hq₂ i
  omega

/-- **A coefficient of the square vanishes when its pairs are even.**  With finitely many discs of
index one, non-negative at the basepoints, the coefficient of `U^k z` in `∂⁻ (∂⁻ x)` vanishes when
the pairs over every class of index two from `x` to `z` with multiplicities `k` are even. -/
theorem coeff_comp_self_eq_zero_of_brokenPairs
    (hw : ∀ i, w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hfin : ∀ x y : D.Generator, Finite (IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1))
    (hpos : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n)
    (x z : D.Generator) (k : Fin l →₀ ℕ)
    (heven : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ (k i)) →
        (Nat.card (BrokenPair D J φ) : ZMod 2) = 0) :
    MvPolynomial.coeff k (minusDifferential (range ∘ D.lower) (range ∘ D.upper) w J
      (minusDifferential (range ∘ D.lower) (range ∘ D.upper) w J (Finsupp.single x 1)) z) = 0 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  refine coeff_comp_self_eq_zero_of_fibers hfin x z k
    (fun t => juxtapose t.2.2.1.1.1 t.2.2.2.1.1) fun φ => ?_
  obtain hempty | hne := isEmpty_or_nonempty
    {t : Σ y : D.Generator, Σ q : ↥(Finset.HasAntidiagonal.antidiagonal k),
        Discs SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) w J q.1.1 x.1 y.1 ×
          Discs SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) w J q.1.2 y.1 z.1 //
      juxtapose t.2.2.1.1.1 t.2.2.2.1.1 = φ}
  · exact (congrArg Nat.cast (@Nat.card_of_isEmpty _ hempty)).trans Nat.cast_zero
  obtain ⟨h2, hk⟩ := index_and_multiplicity_of_pair hw hne
  obtain ⟨e⟩ := nonempty_fibre_equiv hw hpos φ hk
  rw [← heven φ h2 hk]
  exact congrArg Nat.cast (Nat.card_congr e)

/-- **A coefficient of the square vanishes when all its pairs together are even.**  So it is
enough that the pairs over all classes of index two from `x` to `z` with multiplicities `k`
together are even in number. -/
theorem coeff_comp_self_eq_zero_of_sum
    (hw : ∀ i, w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hfin : ∀ x y : D.Generator, Finite (IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1))
    (hpos : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n)
    (x z : D.Generator) (k : Fin l →₀ ℕ)
    (heven : (Nat.card (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 z.1 //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 ∧
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ (k i)},
      BrokenPair D J φ.1) : ZMod 2) = 0) :
    MvPolynomial.coeff k (minusDifferential (range ∘ D.lower) (range ∘ D.upper) w J
      (minusDifferential (range ∘ D.lower) (range ∘ D.upper) w J (Finsupp.single x 1)) z) = 0 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  rw [← heven]
  refine (coeff_comp_self hfin x z k).trans (congrArg Nat.cast (Nat.card_congr
    ((Equiv.sigmaSubtypeFiberEquiv (fun t => juxtapose t.2.2.1.1.1 t.2.2.2.1.1) _
      fun t => index_and_multiplicity_of_pair hw ⟨⟨t, rfl⟩⟩).symm.trans
    (Equiv.sigmaCongrRight fun φ =>
      (nonempty_fibre_equiv hw hpos φ.1 φ.2.2).some))))

/-- The same, with finitely many discs of index one between any two generators. -/
theorem natCard_brokenPair_eq_zero_of_chains
    (hfin : ∀ x y : D.Generator, Finite (IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1))
    (h1 : ∀ p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q,
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ,
        (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsEmbedding e) {x z : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1}
    (h2 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2)
    (hchain : ∀ u : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 z.1 φ,
      HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J fun n => (u n).1)
    (hline : ∀ p : UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 z.1 φ,
      ∃ Φ : OpenPartialHomeomorph _ ℝ, p ∈ Φ.source)
    (hglue : ∀ (y : D.Generator)
      (φ₁ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (φ₂ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₁ 1 →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1 → juxtapose φ₁ φ₂ = φ →
      ∀ u₁ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ x.1 y.1 φ₁,
      ∀ u₂ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ y.1 z.1 φ₂,
        GLUB.IsGluable 𝓘(ℝ, Fin D.d → ℂ) J φ e u₁ u₂) :
    (Nat.card (BrokenPair D J φ) : ZMod 2) = 0 :=
  have := finite_brokenPair hfin φ
  natCard_brokenPair_eq_zero_of_finite h1 he h2 hchain hline hglue

/-- **The square of the minus differential is zero.**  Inputs: finitely many discs of index one,
non-constant discs have index at least one, classes of index two between distinct generators have
chain subsequences, charts and gluing, and the pairs over every class of index two from a
generator to itself are even. -/
theorem comp_self_eq_zero_of_ends (A : NearlySymmetricData D) (hJ : A.IsPath J)
    (hw : ∀ i, w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hfin : ∀ x y : D.Generator, Finite (IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1))
    (h1 : ∀ p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q,
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ,
        (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsEmbedding e)
    (hchain : ∀ (x z : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1),
      x ≠ z → IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
      ∀ u : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 z.1 φ,
        HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J fun n => (u n).1)
    (hline : ∀ (x z : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1),
      x ≠ z → IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
      ∀ p : UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 z.1 φ,
        ∃ Φ : OpenPartialHomeomorph _ ℝ, p ∈ Φ.source)
    (hglue : ∀ (x y z : D.Generator)
      (φ₁ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (φ₂ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1),
      x ≠ z → IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₁ 1 →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1 →
      ∀ u₁ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ x.1 y.1 φ₁,
      ∀ u₂ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ y.1 z.1 φ₂,
        GLUB.IsGluable 𝓘(ℝ, Fin D.d → ℂ) J (juxtapose φ₁ φ₂) e u₁ u₂)
    (hloop : ∀ (x : D.Generator) (k : Fin l →₀ ℕ),
      (Nat.card (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 x.1 //
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 ∧
          ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ (k i)},
        BrokenPair D J φ.1) : ZMod 2) = 0) :
    minusDifferential (range ∘ D.lower) (range ∘ D.upper) w J ∘ₗ
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) w J = 0 := by
  have hpos : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n := by
    rintro x y φ ⟨-, u, hu, rfl⟩ i n hn
    exact GLUA.isClassMultiplicity_nonneg A hJ hu (hw i) hn
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z =>
    MvPolynomial.ext _ _ fun k => ?_)
  rw [LinearMap.zero_comp, LinearMap.zero_apply, Finsupp.zero_apply, MvPolynomial.coeff_zero]
  by_cases hxz : x = z
  · subst hxz
    exact coeff_comp_self_eq_zero_of_sum hw hfin hpos x x k (hloop x k)
  exact coeff_comp_self_eq_zero_of_brokenPairs hw hfin hpos x z k fun φ h2 _ =>
    natCard_brokenPair_eq_zero_of_chains hfin h1 he h2 (hchain x z φ hxz h2)
      (hline x z φ hxz h2) fun y φ₁ φ₂ hφ₁ hφ₂ hj => hj ▸ hglue x y z φ₁ φ₂ hxz hφ₁ hφ₂

end FloerAnalysis.MinusDifferential
