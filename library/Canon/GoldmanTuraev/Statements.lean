/-
Homomorphic expansions of planar surfaces: statements.
-/
import Canon.GoldmanTuraev.Homomorphic
import Canon.GoldmanTuraev.KashiwaraVergne
import Canon.KashiwaraVergne.AlekseevTorossian

/-!
# Homomorphic expansions of planar surfaces: statements

* Homomorphic special expansions exist.
* They correspond to the solutions of the Kashiwara–Vergne problem.
* Drinfeld associators give them.

The surface is a closed disc with round holes; every compact connected oriented surface of genus
zero with boundary is one, up to an orientation preserving diffeomorphism.
-/

open scoped TensorProduct

noncomputable section

-- Quotients of tensor products of `Finsupp` modules need this depth, Mathlib's own default.
set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

/-- **Homomorphic expansions exist.**  For a genus zero surface with `n + 1` boundary circles and
loops `γ₁, …, γₙ` as in the source, Goldman's bracket and Turaev's unframed cobracket are well
defined and of filtration degree `-1`, and for some special expansion `θ` the map `|θ|` is an
isomorphism of the completion with `|A|`, matching the filtrations, under which their continuous
extensions are their associated graded operations.  So the completed Lie bialgebra is isomorphic to
its associated graded one.  Goldman's bracket being `-{ , }`, that it goes to its graded bracket
says that `{ , }` goes to `gradedBracket`.

Catalogue: qt-thm-w-existence-of-homomorphic-expansions-for-the-genu

First proved or stated (we believe): Massuyeau (2015), Formal descriptions of Turaev's loop operations; Alekseev, Kawazumi, Kuno, Naef (2017), The Goldman-Turaev Lie bialgebra in genus zero and the Kashiwara-Vergne problem.
See more: akkn-goldman-turaev-lie p.32 -/
theorem exists_homomorphicExpansion (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (P : PlanarSurface n) (γ : Fin n → P.Pi) (hγ : P.IsStandardSystem γ) :
    (∃! br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P, IsGoldmanBracket K br) ∧
    IsGoldmanBracket K (goldmanBracket K P) ∧
    (∃! δ : LoopModule K P →ₗ[K] (LoopModule K P ⊗[K] LoopModule K P) ⧸ trivialPairs K P,
      IsTuraevCobracket K δ ∧ δ (trivialLoop K P) = 0) ∧
    IsTuraevCobracket K (turaevCobracket K P) ∧ turaevCobracket K P (trivialLoop K P) = 0 ∧
    (∀ p q x y, x ∈ loopFiltration K P p → y ∈ loopFiltration K P q →
      goldmanBracket K P x y ∈ loopFiltration K P (p + q - 1)) ∧
    (∀ m x, x ∈ loopFiltration K P m →
      turaevCobracket K P x ∈ (pairFiltration K P (m - 1)).map (trivialPairs K P).mkQ) ∧
    ∃ (θ : P.Pi →* Ass K (Fin n))
      (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
      (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f),
      IsLinearMap K (completedLoops f) ∧ Function.Bijective (completedLoops f) ∧
      (∀ s m, s ∈ filtrationCompletion.filtration (loopFiltration K P) m ↔
        ∀ c : Cycle (Fin n), c.length < m → completedLoops f s c = 0) ∧
      CarriesBracket γ θ f (gradedBracket hθ hf) ∧
      CarriesTuraevCobracket γ θ f (gradedCobracket hθ hf) :=
  sorry

/-- **Genus zero homomorphic expansions are Kashiwara–Vergne solutions.**  The elements `F = exp u`
of `TAut` are given by the tangential derivations `u`, all tuples of Lie series; those that act
trivially are those with every `uᵢ` a multiple of `xᵢ`.  The framed cobracket kills the trivial
loop, so it is given on the loops modulo this one.  Every special expansion `θ` carries the bracket
of loops to the necklace bracket.  There are `F = exp u` with `F⁻¹(xᵢ) = log θ(γᵢ)`; two of them
differ by such a tuple, all satisfy `F(x₁ + ⋯ + xₙ) = log (e^{x₁} ⋯ e^{xₙ})`, and `θ` is
homomorphic exactly when one of them has a Duflo function, which is then the only one.  This is a
bijection between homomorphic special expansions and solutions of the Kashiwara–Vergne problem,
with inverse `γᵢ ↦ F⁻¹(e^{xᵢ})`.  Under the first equation the condition on `j(F⁻¹)` is equivalent
to `j(F) = |∑ h(xᵢ) - h(log (e^{x₁} ⋯ e^{xₙ}))|`, also for the cocycle of the divergence that takes
off first letters, the value `-S(j(F))`, where `S` reverses a cyclic word with the sign of its
length.

Catalogue: qt-thm-w-genus-zero-homomorphic-expansions-are-kashiwarav

First proved or stated (we believe): Alekseev, Kawazumi, Kuno, Naef (2017), The Goldman-Turaev Lie bialgebra in genus zero and the Kashiwara-Vergne problem.
See more: akkn-goldman-turaev-lie p.36
Convention: the trivial loop is divided out in the domain only (the framed cobracket kills it, which is stated); values keep all pairs, as `δ^alg` has terms `|x| ∧ 1` and the source's proof reads the `|A| ⊗ 1` component to make `j(F⁻¹)` central. The source takes `n ≥ 2`; the claim holds for every `n`. -/
theorem homomorphicExpansion_iff_kvSolution (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (P : PlanarSurface n) (γ : Fin n → P.Pi) (hγ : P.IsStandardSystem γ) :
    IsGoldmanBracket K (goldmanBracket K P) ∧
    (∀ br, IsGoldmanBracket K br → br = goldmanBracket K P) ∧
    IsFramedTuraevCobracket K (framedTuraevCobracket K P) ∧
    (∀ δ, IsFramedTuraevCobracket K δ → δ = framedTuraevCobracket K P) ∧
    framedTuraevCobracket K P (trivialLoop K P) = 0 ∧
    let Tuple := ↥(tangentialDerivations K n)
    let Fits := fun (θ : P.Pi →* Ass K (Fin n)) (u : Tuple) =>
      ∀ i, tanExp (-u.1) (Ass.gen i) = log (θ (γ i))
    (∀ u : Tuple, (∀ i, Ass.gen i * u.1 i = u.1 i * Ass.gen i) ↔
      ∀ i, ∃ c : K, u.1 i = c • Ass.gen i) ∧
    (∀ u : Tuple, tanExp u.1 (∑ i, Ass.gen i) = bchList n →
      ((HasDufloFunction u.1 ↔ ∃ h : PowerSeries K, jacobian u.1 = dufloSeries h (bchList n)) ∧
        (HasDufloFunction u.1 ↔ ∃ h : PowerSeries K,
          (fun c : Cycle (Fin n) => -((-1 : K) ^ c.length * jacobian u.1 c.reverse)) =
            dufloSeries h (bchList n)))) ∧
    (∀ θ, IsSpecialExpansion γ θ →
      (∀ f, IsInducedMap θ f → CarriesBracket γ θ f necklaceBracket) ∧
      (∃ u, Fits θ u) ∧
      (∀ u u', Fits θ u → Fits θ u' → ∀ i, ∃ c : K, u'.1 i = u.1 i + c • Ass.gen i) ∧
      (∀ u, Fits θ u → tanExp u.1 (∑ i, Ass.gen i) = bchList n) ∧
      (IsHomomorphicExpansion γ θ ↔ ∃ u, Fits θ u ∧ HasDufloFunction u.1) ∧
      ∀ u u', Fits θ u → Fits θ u' → HasDufloFunction u.1 → HasDufloFunction u'.1 → u = u') ∧
    (∀ θ, IsHomomorphicExpansion γ θ → ∃! u : Tuple, Fits θ u ∧ IsKVSolution u.1) ∧
    ∀ u : Tuple, IsKVSolution u.1 → ∃! θ : P.Pi →* Ass K (Fin n),
      (IsHomomorphicExpansion γ θ ∧ Fits θ u) ∧
        ∀ i, θ (γ i) = tanExp (-u.1) (exp (Ass.gen i)) := sorry

/-- **Drinfeld associators give homomorphic expansions.**  To every Drinfeld associator `Φ` belongs
a homomorphic special expansion `θ` of the blackboard framed disc with `n` holes: the linear
isomorphism `|θ|` carries the completed bracket and framed Turaev cobracket to their associated
graded operations; Goldman's bracket is minus that bracket, and so then goes to its associated
graded one.  The rule is the composite of two maps.  The construction of Alekseev and Torossian
takes `Φ` to a solution `F = exp (-u)` of the Kashiwara–Vergne problem in two letters, which gives
the solution `F^{(n)} = exp v` in `n` letters.  The correspondence between solutions and homomorphic
expansions takes this to the expansion `γᵢ ↦ (F^{(n)})⁻¹(e^{xᵢ})`.

Catalogue: qt-thm-w-drinfeld-associators-give-homomorphic-expansions

First proved or stated (we believe): Massuyeau (2015), Formal descriptions of Turaev's loop operations; Alekseev, Enriquez, Torossian (2009), Drinfeld associators, braid groups and explicit solutions of the Kashiwara-Vergne equations; Alekseev, Kawazumi, Kuno, Naef (2017), The Goldman-Turaev Lie bialgebra in genus zero and the Kashiwara-Vergne problem.
See more: massuyeau-formal-descriptions-turaev p.4
See more: akkn-goldman-turaev-lie p.31 -/
theorem associator_homomorphicExpansion (K : Type*) [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n)
    (P : PlanarSurface n) (γ : Fin n → P.Pi) (hγ : P.IsStandardSystem γ) :
    IsGoldmanBracket K (goldmanBracket K P) ∧
    IsFramedTuraevCobracket K (framedTuraevCobracket K P) ∧
    (∀ br, IsGoldmanBracket K br → br = goldmanBracket K P) ∧
    (∀ δ, IsFramedTuraevCobracket K δ → δ = framedTuraevCobracket K P) ∧
    ∀ Φ : Ass K (Fin 2), Associator.IsDrinfeldSeries Φ →
      ∃ (θ : P.Pi →* Ass K (Fin n))
        (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
        (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f),
        IsLinearMap K (completedLoops f) ∧ Function.Bijective (completedLoops f) ∧
        CarriesBracket γ θ f (gradedBracket hθ hf) ∧
        CarriesFramedCobracket γ θ f (gradedFramedCobracket hθ hf) ∧
        (∃ u a, IsAlekseevTorossianPair Φ u a) ∧
        ∀ (u : tder K 2) (a : PowerSeries K), IsAlekseevTorossianPair Φ u a →
          IsKVSolution (-(u : Fin 2 → Ass K (Fin 2))) ∧
          ∃ v : Fin n → Ass K (Fin n), IsKVSolution v ∧
            tanExp (-v) = iteratedInverse n (-(u : Fin 2 → Ass K (Fin 2))) ∧
            ∀ i, θ (γ i) = tanExp (-v) (exp (Ass.gen i)) := sorry

end GoldmanTuraev

end
