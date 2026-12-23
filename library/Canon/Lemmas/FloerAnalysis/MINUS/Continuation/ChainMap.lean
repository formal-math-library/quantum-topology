/-
The chain map between the minus complexes of two paths given by points of index zero.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.HAT.Conclusion
import Canon.Lemmas.FloerAnalysis.MINUS.CountedMap
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain

/-!
# The continuation map of the minus complex

Let points be given over the classes of index zero between the generators of a doubly pointed
diagram, such as the solutions of the continuation equation of a family joining two paths.  The
map that sends `x` to the sum of `U^n y` over the points of classes with multiplicity `n` at the
basepoint commutes with the minus differentials of the two paths, as soon as the broken pairs
over every class of index one are even in number: all multiplicities enter, and the juxtaposed
class has the sum of the multiplicities (Ozsváth and Szabó, p.48).

## Main definitions

* `FloerAnalysis.MinusContinuation.Points N k x y`: the points counted by `U^k y`.
* `FloerAnalysis.MinusContinuation.map N`: the map.

## Main results

* `FloerAnalysis.MinusContinuation.coeff_map`: its coefficients.
* `FloerAnalysis.MinusContinuation.map_comp_differential`: it is a chain map.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.MinusContinuation

variable {P : DoublyPointed}

/-- The classes of Whitney discs between two generators. -/
abbrev Cls (x y : P.D.Generator) : Type :=
  WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper))
    (x : SymmetricProductSpace P.D.Surface P.D.d) (y : SymmetricProductSpace P.D.Surface P.D.d)

/-- The classes of index `μ`. -/
abbrev Idx {x y : P.D.Generator} (φ : Cls x y) (μ : ℤ) : Prop :=
  IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ

/-- The multiplicity at the basepoint. -/
abbrev Mult {x y : P.D.Generator} (φ : Cls x y) (n : ℤ) : Prop :=
  IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.D.w P.m) φ n

/-- The discs of a class up to translation. -/
abbrev Orbits (J : P.Path) {x y : P.D.Generator} (φ : Cls x y) :=
  unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
    (torus (range ∘ P.D.upper)) x.1 y.1 φ

/-- Every class has exactly one multiplicity at the basepoint. -/
theorem existsUnique_mult {x y : P.D.Generator} (φ : Cls x y) : ∃! n, Mult φ n := by
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves
    (a := range ∘ P.D.lower) (b := range ∘ P.D.upper) (p := P.D.w P.m) (P.D.w_notMem P.m)
  exact CLS.existsUnique_hasClassMultiplicity hpa hpb φ

/-- Multiplicities at the basepoint add under juxtaposition. -/
theorem mult_juxtapose {x y z : P.D.Generator} {φ : Cls x y} {ψ : Cls y z} {n m : ℤ}
    (hn : Mult φ n) (hm : Mult ψ m) : Mult (juxtapose φ ψ) (n + m) :=
  isClassMultiplicity_juxtapose (a := range ∘ P.D.lower) (b := range ∘ P.D.upper)
    (p := P.D.w P.m) (P.D.w_notMem P.m) (x := x.1) (y := y.1) (z := z.1) x.2 y.2 z.2
    (φ := φ) (ψ := ψ) hn hm

variable {T : Type*}

/-- The points that the monomial `U^k y` in the image of `x` counts: a point of a class of index
zero whose only multiplicity at the basepoint is `k`. -/
abbrev Points (N : ∀ x y : P.D.Generator, Cls x y → Set T) (k : Fin 1 →₀ ℕ)
    (x y : P.D.Generator) :=
  Σ φ : {φ : Cls x y // Idx φ 0 ∧ ∀ n, Mult φ n ↔ n = k 0}, N x y φ.1

/-- The map that counts the points with their multiplicities at the basepoint. -/
def map (N : ∀ x y : P.D.Generator, Cls x y → Set T) :
    (P.D.Generator →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (P.D.Generator →₀ MvPolynomial (Fin 1) (ZMod 2)) :=
  CountedMap.map (Points N)

variable {N : ∀ x y : P.D.Generator, Cls x y → Set T}

/-- The points of one monomial are finitely many. -/
theorem finite_points (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (k : Fin 1 →₀ ℕ) (x y : P.D.Generator) : Finite (Points N k x y) := by
  have := hfin x y
  refine Finite.of_injective
    (fun p => (⟨⟨p.1.1, p.1.2.1⟩, p.2⟩ : Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1)) ?_
  rintro ⟨⟨φ, hφ⟩, O⟩ ⟨⟨φ', hφ'⟩, O'⟩ h
  cases h
  rfl

/-- Only finitely many exponents have points. -/
theorem finite_exponents (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (x y : P.D.Generator) : {k | Nonempty (Points N k x y)}.Finite := by
  classical
  have := hfin x y
  let f : (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1) → (Fin 1 →₀ ℕ) := fun p =>
    Finsupp.single 0 (existsUnique_mult p.1.1).exists.choose.toNat
  refine (Set.finite_range f).subset ?_
  rintro k ⟨⟨φ, h0, hk⟩, u⟩
  refine ⟨⟨⟨φ, h0⟩, u⟩, Finsupp.ext fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [f, Finsupp.single_eq_same]
  rw [(hk _).1 (existsUnique_mult φ).exists.choose_spec]
  exact Int.toNat_natCast _

/-- The coefficient of `U^k y` in the image of `x` is the number of its points. -/
theorem coeff_map (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (x y : P.D.Generator) (k : Fin 1 →₀ ℕ) :
    MvPolynomial.coeff k (map N (Finsupp.single x 1) y) =
      (Nat.card (Points N k x y) : ZMod 2) :=
  have := P.D.finite_generator
  CountedMap.coeff_map (finite_exponents hfin) x y k

/-- The exponent of a non-negative multiplicity. -/
private theorem mult_iff_of_nonneg {x y : P.D.Generator} {φ : Cls x y} {n : ℤ} (h : Mult φ n)
    (hn : 0 ≤ n) (r : ℤ) :
    Mult φ r ↔ r = ((Finsupp.single 0 n.toNat : Fin 1 →₀ ℕ) 0 : ℤ) := by
  rw [Finsupp.single_eq_same, Int.toNat_of_nonneg hn]
  exact ⟨fun hr => (existsUnique_mult φ).unique hr h, fun hr => hr ▸ h⟩

/-- Two classes with non-negative multiplicities at the basepoint split the exponent of their
juxtaposition. -/
private theorem exists_antidiagonal {x y v : P.D.Generator} {φ : Cls x y} {ψ : Cls y v}
    {χ : Cls x v} {k : Fin 1 →₀ ℕ} (hk : Mult χ (k 0)) (hj : juxtapose φ ψ = χ)
    (hφ : ∃ n, 0 ≤ n ∧ Mult φ n) (hψ : ∃ n, 0 ≤ n ∧ Mult ψ n) :
    ∃ p : ↥(Finset.HasAntidiagonal.antidiagonal k),
      (∀ n, Mult φ n ↔ n = p.1.1 0) ∧ ∀ n, Mult ψ n ↔ n = p.1.2 0 := by
  obtain ⟨n, hn, hnφ⟩ := hφ
  obtain ⟨m, hm, hmψ⟩ := hψ
  have hsum : (k 0 : ℤ) = n + m :=
    (existsUnique_mult χ).unique hk (hj ▸ mult_juxtapose hnφ hmψ)
  refine ⟨⟨(Finsupp.single 0 n.toNat, Finsupp.single 0 m.toNat),
    Finset.mem_antidiagonal.2 (Finsupp.ext fun i => ?_)⟩,
    mult_iff_of_nonneg hnφ hn, mult_iff_of_nonneg hmψ hm⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  omega

/-- The composable pairs of two families of points, counted by exponents, with a given
juxtaposition are the pairs over the classes. -/
private theorem natCard_pairs_fibre
    {A B : ∀ x y : P.D.Generator, Cls x y → Type*} {μ ν : ℤ}
    {SA SB : (Fin 1 →₀ ℕ) → ∀ x y : P.D.Generator, Cls x y → Prop}
    (hSA : ∀ k x y φ, SA k x y φ ↔ Idx φ μ ∧ ∀ n, Mult φ n ↔ n = k 0)
    (hSB : ∀ k x y φ, SB k x y φ ↔ Idx φ ν ∧ ∀ n, Mult φ n ↔ n = k 0)
    (hA : ∀ x y φ, Nonempty (A x y φ) → ∃ n, 0 ≤ n ∧ Mult φ n)
    (hB : ∀ x y φ, Nonempty (B x y φ) → ∃ n, 0 ≤ n ∧ Mult φ n)
    {x v : P.D.Generator} {χ : Cls x v} {k : Fin 1 →₀ ℕ} (hk : Mult χ (k 0)) :
    Nat.card {t : CountedMap.Pairs (fun k x y => Σ φ : {φ // SA k x y φ}, A x y φ.1)
        (fun k x y => Σ φ : {φ // SB k x y φ}, B x y φ.1) k x v //
          juxtapose t.2.2.1.1.1 t.2.2.2.1.1 = χ} =
      Nat.card (Σ (y : P.D.Generator) (φ : {φ : Cls x y // Idx φ μ})
        (ψ : {ψ : Cls y v // Idx ψ ν ∧ juxtapose φ.1 ψ = χ}), A x y φ.1 × B y v ψ.1) := by
  refine CountedMap.natCard_pairs (S := SA) (S' := SB) (fun _ φ ψ => juxtapose φ ψ = χ)
    (fun _ _ _ h => ((hSA _ _ _ _).1 h).1) (fun _ _ _ h => ((hSB _ _ _ _).1 h).1)
    (fun c c' _ _ h h' => Finsupp.ext fun i => ?_) fun y φ ψ hφ hψ hj a b => ?_
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact_mod_cast (((hSA _ _ _ _).1 h').2 _).1 ((((hSA _ _ _ _).1 h).2 _).2 rfl)
  · obtain ⟨p, hp⟩ := exists_antidiagonal hk hj (hA x y φ ⟨a⟩) (hB y v ψ ⟨b⟩)
    exact ⟨p, (hSA _ _ _ _).2 ⟨hφ, hp.1⟩, (hSB _ _ _ _).2 ⟨hψ, hp.2⟩⟩

/-- The classes counted by the differential are those of index one with the multiplicity. -/
private theorem disc_iff (k : Fin 1 →₀ ℕ) {x y : P.D.Generator} (φ : Cls x y) :
    (HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1 ∧
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper)
        φ μ → μ = 1) ∧
      ∀ (i : Fin 1) (n : ℤ), HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) (P.D.w P.m) φ n ↔ n = k i) ↔
      Idx φ 1 ∧ ∀ n, Mult φ n ↔ n = k 0 := by
  refine ⟨fun h => ⟨h.1, fun n => h.2.2 0 n⟩, fun h => ⟨h.1, fun μ hμ => ?_, fun i n => ?_⟩⟩
  · exact isMaslovIndex_unique hμ h.1
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h.2 n

/-- **The chain map.**  If the points are finite in number and have non-negative multiplicity at
the basepoint, and the broken pairs over every class of index one are even in number, then the
map that counts the points commutes with the two minus differentials. -/
theorem map_comp_differential {J J' : P.Path}
    (hfinJ : ∀ x y : P.D.Generator, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) J x.1 y.1))
    (hfinJ' : ∀ x y : P.D.Generator, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) J' x.1 y.1))
    (hJ : ∀ (x y : P.D.Generator) (φ : Cls x y), (Orbits J φ).Nonempty → ∃ n, 0 ≤ n ∧ Mult φ n)
    (hJ' : ∀ (x y : P.D.Generator) (φ : Cls x y), (Orbits J' φ).Nonempty → ∃ n, 0 ≤ n ∧ Mult φ n)
    (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (hN : ∀ (x y : P.D.Generator) (φ : Cls x y), (N x y φ).Nonempty → ∃ n, 0 ≤ n ∧ Mult φ n)
    (hends : ∀ (x v : P.D.Generator) (χ : Cls x v), Idx χ 1 →
      (Nat.card ((Σ (y : P.D.Generator) (φ : {φ : Cls x y // Idx φ 0})
          (ψ : {ψ : Cls y v // Idx ψ 1 ∧ juxtapose φ.1 ψ = χ}), N x y φ.1 × Orbits J' ψ.1) ⊕
        (Σ (y : P.D.Generator) (φ : {φ : Cls x y // Idx φ 1})
          (ψ : {ψ : Cls y v // Idx ψ 0 ∧ juxtapose φ.1 ψ = χ}),
            Orbits J φ.1 × N y v ψ.1)) : ZMod 2) = 0) :
    P.differential J' ∘ₗ map N = map N ∘ₗ P.differential J := by
  classical
  have := P.D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  have hfP := finite_points hfin
  let F := fun (J : P.Path) (k : Fin 1 →₀ ℕ) (x y : P.D.Generator) =>
    Σ φ : {φ : Cls x y // HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) φ 1 ∧
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper)
        φ μ → μ = 1) ∧
      ∀ (i : Fin 1) (n : ℤ), HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) (P.D.w P.m) φ n ↔ n = k i}, Orbits J φ.1
  have hfF : ∀ k x y, Finite (F J k x y) := fun k x y =>
    MinusDifferential.finite_discs (w := fun _ : Fin 1 => P.D.w P.m) (hfinJ x y) k
  have hfF' : ∀ k x y, Finite (F J' k x y) := fun k x y =>
    MinusDifferential.finite_discs (w := fun _ : Fin 1 => P.D.w P.m) (hfinJ' x y) k
  refine CountedMap.comp_eq_comp_of_fibers (F := Points N) (F' := F J') (E := F J)
    (E' := Points N) (coeff_map hfin)
    (fun y z k => MinusDifferential.coeff_single_apply (w := fun _ : Fin 1 => P.D.w P.m)
      (hfinJ' y z) k)
    (fun x y k => MinusDifferential.coeff_single_apply (w := fun _ : Fin 1 => P.D.w P.m)
      (hfinJ x y) k)
    (coeff_map hfin) (C := fun _ x v => Cls x v)
    (fun k x v => Sum.elim (fun t => juxtapose t.2.2.1.1.1 t.2.2.2.1.1)
      (fun t => juxtapose t.2.2.1.1.1 t.2.2.2.1.1)) fun k x v χ => ?_
  by_cases h : Idx χ 1 ∧ Mult χ (k 0)
  · have key := hends x v χ h.1
    have hfA : Finite (Σ (y : P.D.Generator) (φ : {φ : Cls x y // Idx φ 0})
        (ψ : {ψ : Cls y v // Idx ψ 1 ∧ juxtapose φ.1 ψ = χ}), N x y φ.1 × Orbits J' ψ.1) :=
      CountedMap.finite_pairs (A := fun y φ => N x y φ) (B := fun y ψ => Orbits J' ψ)
        (fun y => hfin x y) (fun y => hfinJ' y v) fun _ φ ψ => juxtapose φ ψ = χ
    have hfB : Finite (Σ (y : P.D.Generator) (φ : {φ : Cls x y // Idx φ 1})
        (ψ : {ψ : Cls y v // Idx ψ 0 ∧ juxtapose φ.1 ψ = χ}), Orbits J φ.1 × N y v ψ.1) :=
      CountedMap.finite_pairs (A := fun y φ => Orbits J φ) (B := fun y ψ => N y v ψ)
        (fun y => hfinJ x y) (fun y => hfin y v) fun _ φ ψ => juxtapose φ ψ = χ
    rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.cast_add]
    rw [Nat.card_sum, Nat.cast_add] at key
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [natCard_pairs_fibre (A := fun x y φ => ↥(N x y φ)) (B := fun x y φ => ↥(Orbits J' φ))
        (fun _ _ _ _ => Iff.rfl) (fun k _ _ φ => disc_iff k φ)
        (fun x y φ ⟨u⟩ => hN x y φ ⟨_, u.2⟩) (fun x y φ ⟨u⟩ => hJ' x y φ ⟨_, u.2⟩) h.2,
      natCard_pairs_fibre (A := fun x y φ => ↥(Orbits J φ)) (B := fun x y φ => ↥(N x y φ))
        (fun k _ _ φ => disc_iff k φ) (fun _ _ _ _ => Iff.rfl)
        (fun x y φ ⟨u⟩ => hJ x y φ ⟨_, u.2⟩) (fun x y φ ⟨u⟩ => hN x y φ ⟨_, u.2⟩) h.2]
    exact key
  · have hne : ∀ {y : P.D.Generator} {φ : Cls x y} {ψ : Cls y v} {k₁ k₂ : Fin 1 →₀ ℕ} {μ ν : ℤ},
        μ + ν = 1 → k₁ + k₂ = k → Idx φ μ → Idx ψ ν → Mult φ (k₁ 0) → Mult ψ (k₂ 0) →
        juxtapose φ ψ ≠ χ := by
      intro y φ ψ k₁ k₂ μ ν hμ hsum hφ hψ hφk hψk e
      refine h ⟨e ▸ (isMaslovIndex_juxtapose P.D.isCurveFamily_lower P.D.isCurveFamily_upper
        P.D.crosses x.2 y.2 v.2 hφ hψ _).2 hμ.symm, ?_⟩
      rw [← hsum, Finsupp.add_apply, Nat.cast_add, ← e]
      exact mult_juxtapose hφk hψk
    have : IsEmpty {t // Sum.elim
        (fun t : CountedMap.Pairs (Points N) (F J') k x v =>
          juxtapose t.2.2.1.1.1 t.2.2.2.1.1)
        (fun t : CountedMap.Pairs (F J) (Points N) k x v =>
          juxtapose t.2.2.1.1.1 t.2.2.2.1.1) t = χ} := by
      refine ⟨?_⟩
      rintro ⟨⟨y, ⟨p, hp⟩, ⟨⟨φ, hφ⟩, a⟩, ⟨ψ, hψ⟩, b⟩ | ⟨y, ⟨p, hp⟩, ⟨⟨φ, hφ⟩, a⟩, ⟨ψ, hψ⟩, b⟩, e⟩
      · exact hne (by norm_num) (Finset.mem_antidiagonal.1 hp) hφ.1 hψ.1 ((hφ.2 _).2 rfl)
          ((((disc_iff _ ψ).1 hψ).2 _).2 rfl) e
      · exact hne (by norm_num) (Finset.mem_antidiagonal.1 hp) hφ.1 hψ.1
          ((((disc_iff _ φ).1 hφ).2 _).2 rfl) ((hψ.2 _).2 rfl) e
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

end FloerAnalysis.MinusContinuation

end
