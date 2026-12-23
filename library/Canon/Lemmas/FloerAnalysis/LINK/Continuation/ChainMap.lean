/-
The chain map between link minus complexes of two paths given by points of index zero.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.HAT.Conclusion
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Lemmas.FloerAnalysis.MINUS.CountedMap
import Canon.Lemmas.FloerAnalysis.MINUS.Differential

/-!
# Continuation maps for any number of basepoints

Let points be given over the classes of index zero between the generators of a diagram with
numbered pairs of basepoints.  The map that sends `x` to the sum of `U^c y` over the points of
classes with multiplicities `c` at the numbered basepoints commutes with the minus differentials
of two paths as soon as the broken pairs over every class of index one are even in number, the
multiplicities adding up under juxtaposition.

## Main definitions

* `FloerAnalysis.Link.Continuation.map N`: the map.

## Main results

* `FloerAnalysis.Link.Continuation.coeff_map`: its coefficients.
* `FloerAnalysis.Link.Continuation.map_comp_differential`: it is a chain map.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.Link.Continuation

variable {k : ℕ} {P : LinkPointed k}

/-- The classes of Whitney discs between two generators. -/
abbrev Cls (x y : P.D.Generator) : Type :=
  WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper))
    (x : SymmetricProductSpace P.D.Surface P.D.d) (y : SymmetricProductSpace P.D.Surface P.D.d)

/-- The classes of index `μ`. -/
abbrev Idx {x y : P.D.Generator} (φ : Cls x y) (μ : ℤ) : Prop :=
  IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ

/-- The multiplicity at a numbered basepoint. -/
abbrev Mult (i : Fin k) {x y : P.D.Generator} (φ : Cls x y) (n : ℤ) : Prop :=
  IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.w i) φ n

/-- The classes whose only multiplicities at the numbered basepoints are the exponent `c`. -/
abbrev HasExponent {x y : P.D.Generator} (φ : Cls x y) (c : Fin k →₀ ℕ) : Prop :=
  ∀ i n, Mult i φ n ↔ n = c i

/-- The discs of a class up to translation. -/
abbrev Orbits (J : P.Path) {x y : P.D.Generator} (φ : Cls x y) :=
  unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
    (torus (range ∘ P.D.upper)) x.1 y.1 φ

/-- Every class has exactly one multiplicity at a numbered basepoint. -/
theorem existsUnique_mult (i : Fin k) {x y : P.D.Generator} (φ : Cls x y) :
    ∃! n, Mult i φ n := by
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves (P.w_mem_offCurves i)
  exact CLS.existsUnique_hasClassMultiplicity hpa hpb φ

/-- Multiplicities add under juxtaposition. -/
theorem mult_juxtapose (i : Fin k) {x y z : P.D.Generator} {φ : Cls x y} {ψ : Cls y z} {n m : ℤ}
    (hn : Mult i φ n) (hm : Mult i ψ m) : Mult i (juxtapose φ ψ) (n + m) :=
  isClassMultiplicity_juxtapose (P.w_mem_offCurves i) (x := x.1) (y := y.1) (z := z.1) x.2 y.2 z.2
    (φ := φ) (ψ := ψ) hn hm

variable {T : Type*}

/-- The points that the monomial `U^c y` in the image of `x` counts. -/
abbrev Points (N : ∀ x y : P.D.Generator, Cls x y → Set T) (c : Fin k →₀ ℕ)
    (x y : P.D.Generator) :=
  Σ φ : {φ : Cls x y // Idx φ 0 ∧ HasExponent φ c}, N x y φ.1

/-- The map that counts the points with their multiplicities at the numbered basepoints. -/
def map (N : ∀ x y : P.D.Generator, Cls x y → Set T) :
    (P.D.Generator →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (P.D.Generator →₀ MvPolynomial (Fin k) (ZMod 2)) :=
  CountedMap.map (Points N)

variable {N : ∀ x y : P.D.Generator, Cls x y → Set T}

/-- The points of one monomial are finitely many. -/
theorem finite_points (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (c : Fin k →₀ ℕ) (x y : P.D.Generator) : Finite (Points N c x y) := by
  have := hfin x y
  refine Finite.of_injective
    (fun p => (⟨⟨p.1.1, p.1.2.1⟩, p.2⟩ : Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1)) ?_
  rintro ⟨⟨φ, hφ⟩, O⟩ ⟨⟨φ', hφ'⟩, O'⟩ h
  cases h
  rfl

/-- Only finitely many exponents have points. -/
theorem finite_exponents (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (x y : P.D.Generator) : {c | Nonempty (Points N c x y)}.Finite := by
  classical
  have := hfin x y
  let f : (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1) → (Fin k →₀ ℕ) := fun p =>
    Finsupp.equivFunOnFinite.symm fun i =>
      (existsUnique_mult i p.1.1).exists.choose.toNat
  refine (Set.finite_range f).subset ?_
  rintro c ⟨⟨φ, h0, hc⟩, u⟩
  refine ⟨⟨⟨φ, h0⟩, u⟩, Finsupp.ext fun i => ?_⟩
  simp only [f, Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [(hc i _).1 (existsUnique_mult i φ).exists.choose_spec]
  exact Int.toNat_natCast _

/-- The coefficient of `U^c y` in the image of `x` is the number of its points. -/
theorem coeff_map (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (x y : P.D.Generator) (c : Fin k →₀ ℕ) :
    MvPolynomial.coeff c (map N (Finsupp.single x 1) y) =
      (Nat.card (Points N c x y) : ZMod 2) :=
  have := P.D.finite_generator
  CountedMap.coeff_map (finite_exponents hfin) x y c

/-- Two classes with non-negative multiplicities split the exponent of their juxtaposition. -/
private theorem exists_antidiagonal {x y v : P.D.Generator} {φ : Cls x y} {ψ : Cls y v}
    {χ : Cls x v} {c : Fin k →₀ ℕ} (hc : ∀ i, Mult i χ (c i)) (hj : juxtapose φ ψ = χ)
    (hφ : ∀ i, ∃ n, 0 ≤ n ∧ Mult i φ n) (hψ : ∀ i, ∃ n, 0 ≤ n ∧ Mult i ψ n) :
    ∃ p : ↥(Finset.HasAntidiagonal.antidiagonal c),
      HasExponent φ p.1.1 ∧ HasExponent ψ p.1.2 := by
  choose n hn hnφ using hφ
  choose m hm hmψ using hψ
  refine ⟨⟨(Finsupp.equivFunOnFinite.symm fun i => (n i).toNat,
    Finsupp.equivFunOnFinite.symm fun i => (m i).toNat),
    Finset.HasAntidiagonal.mem_antidiagonal.2 (Finsupp.ext fun i => ?_)⟩, fun i r => ?_,
    fun i r => ?_⟩
  · have hsum : (c i : ℤ) = n i + m i :=
      (existsUnique_mult i χ).unique (hc i) (hj ▸ mult_juxtapose i (hnφ i) (hmψ i))
    simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    have := hn i
    have := hm i
    omega
  all_goals simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  · rw [Int.toNat_of_nonneg (hn i)]
    exact ⟨fun hr => (existsUnique_mult i φ).unique hr (hnφ i), fun hr => hr ▸ hnφ i⟩
  · rw [Int.toNat_of_nonneg (hm i)]
    exact ⟨fun hr => (existsUnique_mult i ψ).unique hr (hmψ i), fun hr => hr ▸ hmψ i⟩

/-- The composable pairs of two families of points, counted by exponents, with a given
juxtaposition are the pairs over the classes. -/
private theorem natCard_pairs_fibre
    {A B : ∀ x y : P.D.Generator, Cls x y → Type*} {μ ν : ℤ}
    {SA SB : (Fin k →₀ ℕ) → ∀ x y : P.D.Generator, Cls x y → Prop}
    (hSA : ∀ c x y φ, SA c x y φ ↔ Idx φ μ ∧ HasExponent φ c)
    (hSB : ∀ c x y φ, SB c x y φ ↔ Idx φ ν ∧ HasExponent φ c)
    (hA : ∀ x y φ, Nonempty (A x y φ) → ∀ i, ∃ n, 0 ≤ n ∧ Mult i φ n)
    (hB : ∀ x y φ, Nonempty (B x y φ) → ∀ i, ∃ n, 0 ≤ n ∧ Mult i φ n)
    {x v : P.D.Generator} {χ : Cls x v} {c : Fin k →₀ ℕ} (hc : ∀ i, Mult i χ (c i)) :
    Nat.card {t : CountedMap.Pairs (fun c x y => Σ φ : {φ // SA c x y φ}, A x y φ.1)
        (fun c x y => Σ φ : {φ // SB c x y φ}, B x y φ.1) c x v //
          juxtapose t.2.2.1.1.1 t.2.2.2.1.1 = χ} =
      Nat.card (Σ (y : P.D.Generator) (φ : {φ : Cls x y // Idx φ μ})
        (ψ : {ψ : Cls y v // Idx ψ ν ∧ juxtapose φ.1 ψ = χ}), A x y φ.1 × B y v ψ.1) := by
  refine CountedMap.natCard_pairs (S := SA) (S' := SB) (fun _ φ ψ => juxtapose φ ψ = χ)
    (fun _ _ _ h => ((hSA _ _ _ _).1 h).1) (fun _ _ _ h => ((hSB _ _ _ _).1 h).1)
    (fun d d' _ _ h h' => Finsupp.ext fun i => ?_) fun y φ ψ hφ hψ hj a b => ?_
  · exact_mod_cast (((hSA _ _ _ _).1 h').2 i _).1 ((((hSA _ _ _ _).1 h).2 i _).2 rfl)
  · obtain ⟨p, hp⟩ := exists_antidiagonal hc hj (hA x y φ ⟨a⟩) (hB y v ψ ⟨b⟩)
    exact ⟨p, (hSA _ _ _ _).2 ⟨hφ, hp.1⟩, (hSB _ _ _ _).2 ⟨hψ, hp.2⟩⟩

/-- The classes counted by the differential are those of index one with the multiplicities. -/
private theorem disc_iff (c : Fin k →₀ ℕ) {x y : P.D.Generator} (φ : Cls x y) :
    (HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1 ∧
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper)
        φ μ → μ = 1) ∧
      ∀ (i : Fin k) (n : ℤ), HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) (P.w i) φ n ↔ n = c i) ↔
      Idx φ 1 ∧ HasExponent φ c :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ hμ => isMaslovIndex_unique hμ h.1, h.2⟩⟩

/-- **The chain map.**  If the points are finite in number and have non-negative multiplicities
at the numbered basepoints, and the broken pairs over every class of index one are even in
number, then the map that counts the points commutes with the two minus differentials. -/
theorem map_comp_differential {J J' : P.Path}
    (hfinJ : ∀ x y : P.D.Generator, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) J x.1 y.1))
    (hfinJ' : ∀ x y : P.D.Generator, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) J' x.1 y.1))
    (hJ : ∀ (x y : P.D.Generator) (φ : Cls x y), (Orbits J φ).Nonempty →
      ∀ i, ∃ n, 0 ≤ n ∧ Mult i φ n)
    (hJ' : ∀ (x y : P.D.Generator) (φ : Cls x y), (Orbits J' φ).Nonempty →
      ∀ i, ∃ n, 0 ≤ n ∧ Mult i φ n)
    (hfin : ∀ x y, Finite (Σ φ : {φ : Cls x y // Idx φ 0}, N x y φ.1))
    (hN : ∀ (x y : P.D.Generator) (φ : Cls x y), (N x y φ).Nonempty →
      ∀ i, ∃ n, 0 ≤ n ∧ Mult i φ n)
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
  let F := fun (J : P.Path) (c : Fin k →₀ ℕ) (x y : P.D.Generator) =>
    Σ φ : {φ : Cls x y // HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) φ 1 ∧
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper)
        φ μ → μ = 1) ∧
      ∀ (i : Fin k) (n : ℤ), HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) (P.w i) φ n ↔ n = c i}, Orbits J φ.1
  have hfF : ∀ c x y, Finite (F J c x y) := fun c x y =>
    MinusDifferential.finite_discs (w := P.w) (hfinJ x y) c
  have hfF' : ∀ c x y, Finite (F J' c x y) := fun c x y =>
    MinusDifferential.finite_discs (w := P.w) (hfinJ' x y) c
  refine CountedMap.comp_eq_comp_of_fibers (F := Points N) (F' := F J') (E := F J)
    (E' := Points N) (coeff_map hfin)
    (fun y z c => MinusDifferential.coeff_single_apply (w := P.w) (hfinJ' y z) c)
    (fun x y c => MinusDifferential.coeff_single_apply (w := P.w) (hfinJ x y) c)
    (coeff_map hfin) (C := fun _ x v => Cls x v)
    (fun c x v => Sum.elim (fun t => juxtapose t.2.2.1.1.1 t.2.2.2.1.1)
      (fun t => juxtapose t.2.2.1.1.1 t.2.2.2.1.1)) fun c x v χ => ?_
  by_cases h : Idx χ 1 ∧ ∀ i, Mult i χ (c i)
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
        (fun _ _ _ _ => Iff.rfl) (fun c _ _ φ => disc_iff c φ)
        (fun x y φ ⟨u⟩ => hN x y φ ⟨_, u.2⟩) (fun x y φ ⟨u⟩ => hJ' x y φ ⟨_, u.2⟩) h.2,
      natCard_pairs_fibre (A := fun x y φ => ↥(Orbits J φ)) (B := fun x y φ => ↥(N x y φ))
        (fun c _ _ φ => disc_iff c φ) (fun _ _ _ _ => Iff.rfl)
        (fun x y φ ⟨u⟩ => hJ x y φ ⟨_, u.2⟩) (fun x y φ ⟨u⟩ => hN x y φ ⟨_, u.2⟩) h.2]
    exact key
  · have hne : ∀ {y : P.D.Generator} {φ : Cls x y} {ψ : Cls y v} {c₁ c₂ : Fin k →₀ ℕ} {μ ν : ℤ},
        μ + ν = 1 → c₁ + c₂ = c → Idx φ μ → Idx ψ ν → HasExponent φ c₁ → HasExponent ψ c₂ →
        juxtapose φ ψ ≠ χ := by
      intro y φ ψ c₁ c₂ μ ν hμ hsum hφ hψ hφc hψc e
      refine h ⟨e ▸ (isMaslovIndex_juxtapose P.D.isCurveFamily_lower P.D.isCurveFamily_upper
        P.D.crosses x.2 y.2 v.2 hφ hψ _).2 hμ.symm, fun i => ?_⟩
      rw [← hsum, Finsupp.add_apply, Nat.cast_add, ← e]
      exact mult_juxtapose i ((hφc i _).2 rfl) ((hψc i _).2 rfl)
    have : IsEmpty {t // Sum.elim
        (fun t : CountedMap.Pairs (Points N) (F J') c x v =>
          juxtapose t.2.2.1.1.1 t.2.2.2.1.1)
        (fun t : CountedMap.Pairs (F J) (Points N) c x v =>
          juxtapose t.2.2.1.1.1 t.2.2.2.1.1) t = χ} := by
      refine ⟨?_⟩
      rintro ⟨⟨y, ⟨p, hp⟩, ⟨⟨φ, hφ⟩, a⟩, ⟨ψ, hψ⟩, b⟩ | ⟨y, ⟨p, hp⟩, ⟨⟨φ, hφ⟩, a⟩, ⟨ψ, hψ⟩, b⟩, e⟩
      · exact hne (by norm_num) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp) hφ.1 hψ.1 hφ.2
          ((disc_iff _ ψ).1 hψ).2 e
      · exact hne (by norm_num) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp) hφ.1 hψ.1
          ((disc_iff _ φ).1 hφ).2 hψ.2 e
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

end FloerAnalysis.Link.Continuation

end
