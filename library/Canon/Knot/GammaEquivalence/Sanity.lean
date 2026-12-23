/-
Tests of `Knot.IsGammaEquivalent`: the relation spelled out in the group `P_∞`; it is symmetric,
gets finer as `n` grows and only depends on the isotopy classes; γ_1-equivalence only asks that
both knots be closures; the closure of a commutator of full twists is γ_2-equivalent and not
γ_3-equivalent to the unknot; the trefoils; Vassiliev invariants. The last section has the
theorems of the source: γ_{n+1}-equivalent knots are those that the Vassiliev invariants of
order at most `n` do not tell apart, the relation is an equivalence relation, and the connected
sum makes the set of classes a commutative group.
-/
import Canon.Knot.GammaEquivalence
import Canon.Braid.ShortCircuit.Sanity
import Canon.Lemmas.Braid.GammaGroup.Goussarov

namespace Knot.GammaEquivalenceSanity

open scoped Manifold commutatorElement

open Braid Braid.InfinitePureBraidGroup

/-! ### The relation in the group `P_∞` -/

/-- The relation spelled out: the two knots are closures of elements `x₁`, `x₂` of `P_∞` such
that `x₁ * x₂⁻¹` is in the term of index `n - 1` of Mathlib's lower central series of `P_∞`,
which is numbered from `0`. -/
theorem isGammaEquivalent_iff (n : ℕ)
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsGammaEquivalent n K₁ K₂ ↔ ∃ x₁ x₂ : InfinitePureBraidGroup,
      IsShortCircuitClosure x₁ K₁ ∧ IsShortCircuitClosure x₂ K₂ ∧
        x₁ * x₂⁻¹ ∈ (⊤ : Subgroup InfinitePureBraidGroup).lowerCentralSeries (n - 1) :=
  Iff.rfl

/-- The closures of two elements of `P_∞` that differ by a commutator are γ_2-equivalent. -/
theorem isGammaEquivalent_two_of_commutator {x a b : InfinitePureBraidGroup}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsShortCircuitClosure (⁅a, b⁆ * x) K₁) (h₂ : IsShortCircuitClosure x K₂) :
    IsGammaEquivalent 2 K₁ K₂ :=
  ShortCircuitSanity.gammaEquivalent_two_of_commutator h₁ h₂

/-- Two closures of one element of `P_∞` are γ_n-equivalent for every `n`. -/
theorem isGammaEquivalent_of_isShortCircuitClosure {x : InfinitePureBraidGroup}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsShortCircuitClosure x K₁) (h₂ : IsShortCircuitClosure x K₂) (n : ℕ) :
    IsGammaEquivalent n K₁ K₂ :=
  ⟨x, x, h₁, h₂, by rw [mul_inv_cancel]; exact (gamma n).one_mem⟩

/-! ### First properties -/

/-- γ_n-equivalence is symmetric. -/
theorem isGammaEquivalent_symm {n : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGammaEquivalent n K₁ K₂) : IsGammaEquivalent n K₂ K₁ :=
  ShortCircuitSanity.gammaEquivalent_symm h

/-- The relations get finer as `n` grows: γ_m-equivalent knots are γ_n-equivalent for
`n ≤ m`. -/
theorem isGammaEquivalent_of_le {m n : ℕ} (hnm : n ≤ m)
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGammaEquivalent m K₁ K₂) : IsGammaEquivalent n K₁ K₂ :=
  ShortCircuitSanity.gammaEquivalent_of_le hnm h

/-- γ_1-equivalence asks nothing of the two braids: two knots are γ_1-equivalent as soon as both
are short-circuit closures. -/
theorem isGammaEquivalent_one_iff
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsGammaEquivalent 1 K₁ K₂ ↔
      (∃ x, IsShortCircuitClosure x K₁) ∧ ∃ x, IsShortCircuitClosure x K₂ :=
  ShortCircuitSanity.gammaEquivalent_one_iff

/-- Outside the source's range, for `n = 0`, the relation is γ_1-equivalence. -/
theorem isGammaEquivalent_zero_iff
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsGammaEquivalent 0 K₁ K₂ ↔ IsGammaEquivalent 1 K₁ K₂ :=
  Iff.rfl

/-- γ_n-equivalence is a relation between isotopy classes of knots. -/
theorem isGammaEquivalent_of_isotopic {n : ℕ}
    {K₁ K₂ K₁' K₂' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGammaEquivalent n K₁ K₂) (h₁ : K₁.IsotopicB K₁') (h₂ : K₂.IsotopicB K₂') :
    IsGammaEquivalent n K₁' K₂' :=
  ShortCircuitSanity.gammaEquivalent_of_isotopic h h₁ h₂

/-! ### Examples -/

/-- The unknot, the closure of the unit of `P_∞`, is γ_n-equivalent to itself for every `n`. -/
theorem isGammaEquivalent_unknot (n : ℕ) : IsGammaEquivalent n unknot unknot :=
  ShortCircuitSanity.gammaEquivalent_unknot n

/-- **A real instance.**  Some knot is γ_2-equivalent to the unknot, is not isotopic to it and is
not γ_3-equivalent to it: the closure of the commutator of two full twists on three strands. -/
theorem exists_isGammaEquivalent_two_unknot :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsGammaEquivalent 2 K unknot ∧ ¬ K.IsotopicB unknot ∧ ¬ IsGammaEquivalent 3 K unknot :=
  ⟨_, ShortCircuitSanity.gammaEquivalent_two_and_not_isotopic.1,
    ShortCircuitSanity.gammaEquivalent_two_and_not_isotopic.2,
    ShortCircuitSanity.gammaEquivalent_two_and_not_gammaEquivalent_three.2⟩

/-- **Knots that are not equivalent.**  The unknot and the left-handed trefoil are not
γ_n-equivalent for `n ≥ 3`. -/
theorem not_isGammaEquivalent_unknot_leftTrefoil {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsGammaEquivalent n unknot leftTrefoil :=
  ShortCircuitSanity.not_gammaEquivalent_unknot_leftTrefoil hn

/-- The two trefoils are not γ_n-equivalent for `n ≥ 4`. -/
theorem not_isGammaEquivalent_leftTrefoil_rightTrefoil {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsGammaEquivalent n leftTrefoil rightTrefoil :=
  ShortCircuitSanity.not_gammaEquivalent_leftTrefoil_rightTrefoil hn

/-! ### Vassiliev invariants -/

/-- γ_{d+1}-equivalent knots have the same coefficient of `h ^ d` in the Jones polynomial at
`t = e ^ h`, a Vassiliev invariant of order at most `d`. -/
theorem coeff_jones_eq_of_isGammaEquivalent {d : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGammaEquivalent (d + 1) K₁ K₂)
    {D₁ D₂ : Diagram.PD} {o₁ : D₁.Orientation} {o₂ : D₂.Orientation}
    (hD₁ : D₁.IsDiagramOf o₁ K₁) (hD₂ : D₂.IsDiagramOf o₂ K₂) :
    PowerSeries.coeff d (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D₁ o₁)) =
      PowerSeries.coeff d (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D₂ o₂)) :=
  ShortCircuitSanity.coeff_jones_eq_of_gammaEquivalent h hD₁ hD₂

end Knot.GammaEquivalenceSanity

/-! ### The theorems of the source

The tests below rest on `Canon.Lemmas.Braid.GammaGroup.Goussarov`, that is, on the proof of the
theorem of Goussarov and Habiro; the tests above do not. -/

namespace Knot.GammaEquivalenceSanity

open scoped Manifold

open Braid

/-- **The theorem of the source on Vassiliev invariants.**  Two knots are γ_{n+1}-equivalent
exactly when every Vassiliev invariant of order at most `n` with values in an abelian group takes
the same value on both. -/
theorem isGammaEquivalent_succ_iff_forall_isVassilievOfOrderLE {n : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsGammaEquivalent (n + 1) K₁ K₂ ↔ ∀ (A : Type) [AddCommGroup A]
      (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A),
      Link.IsVassilievOfOrderLE n v → v K₁ = v K₂ :=
  gammaEquivalent_succ_iff_forall_isVassilievOfOrderLE

/-- γ_{n+1}-equivalence of two knots is the `n`-equivalence of their knot types. -/
theorem isGammaEquivalent_succ_iff_nEquivalent {n : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsGammaEquivalent (n + 1) K₁ K₂ ↔ Vassiliev.NEquivalent n K₁.knotType K₂.knotType :=
  gammaEquivalent_succ_iff_nEquivalent

/-- Any two knots are γ_2-equivalent: a Vassiliev invariant of knots of order at most `1` is
constant. -/
theorem isGammaEquivalent_two
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsGammaEquivalent 2 K₁ K₂ :=
  isGammaEquivalent_succ_iff_nEquivalent.2
    (Vassiliev.nEquivalent_iff_sub_mem.2 (Vassiliev.of_sub_of_mem_singularKnotFiltration_two _ _))

/-- Every knot is γ_n-equivalent to itself: every knot is a short-circuit closure. -/
theorem isGammaEquivalent_refl (n : ℕ)
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsGammaEquivalent n K K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (GammaEquivalent.equivalence Nat.one_pos).refl K
  · exact (GammaEquivalent.equivalence hn).refl K

/-- **γ_n-equivalence is an equivalence relation**, for `n` positive. -/
theorem equivalence_isGammaEquivalent {n : ℕ} (hn : 0 < n) :
    Equivalence (IsGammaEquivalent n) :=
  GammaEquivalent.equivalence hn

/-- **The exercise of the source.**  The connected sum of knots descends to the γ_n-equivalence
classes: connected sums of γ_n-equivalent knots are γ_n-equivalent. -/
theorem isGammaEquivalent_of_isConnectedSum {n : ℕ} (hn : 0 < n)
    {K₁ K₂ K K₁' K₂' K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsGammaEquivalent n K₁ K₁') (h₂ : IsGammaEquivalent n K₂ K₂')
    (h : IsConnectedSum K₁ K₂ K) (h' : IsConnectedSum K₁' K₂' K') :
    IsGammaEquivalent n K K' :=
  GammaEquivalent.isConnectedSum hn h₁ h₂ h h'

/-- **The theorem of Goussarov and Habiro.**  For `n` positive the connected sum makes the set
of the classes of knots up to γ_n-equivalence a commutative group: that set carries a group
structure, with a commutative product, in which the product of the classes of two knots is the
class of a connected sum of the two knots. -/
theorem exists_commGroup_quot_isGammaEquivalent {n : ℕ} (hn : 0 < n) :
    ∃ G : CommGroup (Quot (IsGammaEquivalent n)),
      ∀ K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          IsConnectedSum K₁ K₂ K ∧
            G.mul (Quot.mk (IsGammaEquivalent n) K₁) (Quot.mk (IsGammaEquivalent n) K₂) =
              Quot.mk (IsGammaEquivalent n) K := by
  have e : IsGammaEquivalent n = ClosureGammaRel n := by
    funext K₁ K₂
    exact congrFun (congrFun (gammaEquivalent_eq_closureGammaRel hn) K₁) K₂
  rw [e]
  exact ClosureGammaRel.exists_commGroup n

end Knot.GammaEquivalenceSanity
