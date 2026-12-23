/-
Tests for the double bracket and the self-intersection map.
-/
import Canon.GoldmanTuraev.Expansion.BasedOperations
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedOperations

/-!
# Tests for the operations of based loops

Every planar surface has exactly one double bracket `κ` and exactly one self-intersection map `μ`.

* The map `κ` has two product rules and, on a standard system of loops, the values
  `κ(γᵢ, γᵢ) = 1 ⊗ γᵢ² - γᵢ ⊗ γᵢ`, `κ(γᵢ, γⱼ) = 0` for `i < j` and four terms for `j < i`; these
  properties characterise it.  Exchanging or inverting the arguments changes it as in the source,
  and it induces the bracket of free loops.
* Neither zero nor `-κ` nor `κ` with the factors exchanged is a double bracket.
* The map `μ` has the product rule with `κ` and vanishes on a standard system, which characterises
  it.  On a path with another rotation number the trivial loop enters.  It gives the framed
  cobracket of free loops, and `μ(γᵢ²) = 1 ⊗ γᵢ² - |γᵢ| ⊗ γᵢ`.
* Neither zero nor `-μ` is a self-intersection map.
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.BasedOperationsSanity

open _root_.GoldmanTuraev _root_.GoldmanTuraev.PlanarSurface Filter Topology
open scoped TensorProduct

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)}
  {μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)}

/-! ### The double bracket -/

omit [CharZero K] in
/-- The sum over the crossings in the definition is `GoldmanTuraev.crossingSum`. -/
theorem doubleBracket_crossingSum : IsDoubleBracket K κ ↔
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (α : Path (P.sidePoint δ) (P.sidePoint δ))
      (β : Path P.basePoint P.basePoint),
      IsImmersedPath α → IsImmersedPath β → MeetTransversally α β →
        κ (element ((P.sideArc δ).symm.trans (α.trans (P.sideArc δ)))) (element β) =
          -crossingSum K α β :=
  Iff.rfl

variable (K P) in
/-- **Every surface has exactly one double bracket.** -/
theorem existsUnique_doubleBracket :
    ∃! κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K), IsDoubleBracket K κ :=
  existsUnique_isDoubleBracket K P

/-- **The two product rules**: `κ(xy, z) = κ(x, z)(y ⊗ 1) + (1 ⊗ x)κ(y, z)` and
`κ(x, yz) = κ(x, y)(1 ⊗ z) + (y ⊗ 1)κ(x, z)`. -/
theorem doubleBracket_mul (h : IsDoubleBracket K κ) (x y z : P.Pi) :
    κ (x * y) z = (κ x z).mapDomain (fun q => (q.1 * y, q.2)) +
        (κ y z).mapDomain (fun q => (q.1, x * q.2)) ∧
      κ x (y * z) = (κ x y).mapDomain (fun q => (q.1, q.2 * z)) +
        (κ x z).mapDomain (fun q => (y * q.1, q.2)) := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨hl, hr, -⟩ := (isDoubleBracket_iff hγ).1 h
  exact ⟨hl x y z, hr x y z⟩

/-- **The values on a standard system of loops**: `κ(γᵢ, γᵢ) = 1 ⊗ γᵢ² - γᵢ ⊗ γᵢ`. -/
theorem doubleBracket_self (h : IsDoubleBracket K κ) (hγ : P.IsStandardSystem γ) (i : Fin n) :
    κ (γ i) (γ i) = Finsupp.single (1, γ i ^ 2) 1 - Finsupp.single (γ i, γ i) 1 := by
  rw [((isDoubleBracket_iff hγ).1 h).2.2, if_pos rfl, pow_two]

/-- For `i < j` the loops `γᵢ` at `•` and `γⱼ` at `*` can be drawn disjoint. -/
theorem doubleBracket_of_lt (h : IsDoubleBracket K κ) (hγ : P.IsStandardSystem γ) {i j : Fin n}
    (hij : i < j) : κ (γ i) (γ j) = 0 := by
  rw [((isDoubleBracket_iff hγ).1 h).2.2, if_neg hij.ne, if_neg hij.not_gt]

/-- For `j < i` there are four crossings. -/
theorem doubleBracket_of_gt (h : IsDoubleBracket K κ) (hγ : P.IsStandardSystem γ) {i j : Fin n}
    (hij : j < i) : κ (γ i) (γ j) =
      Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
        Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1 := by
  rw [((isDoubleBracket_iff hγ).1 h).2.2, if_neg hij.ne', if_pos hij]

/-- **These properties characterise the double bracket.** -/
theorem doubleBracket_of_rules (hγ : P.IsStandardSystem γ)
    (hl : ∀ x y z, κ (x * y) z = (κ x z).mapDomain (fun q => (q.1 * y, q.2)) +
      (κ y z).mapDomain (fun q => (q.1, x * q.2)))
    (hr : ∀ x y z, κ x (y * z) = (κ x y).mapDomain (fun q => (q.1, q.2 * z)) +
      (κ x z).mapDomain (fun q => (y * q.1, q.2)))
    (h : ∀ i j, κ (γ i) (γ j) =
      if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
      else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
        Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
      else 0) : IsDoubleBracket K κ :=
  (isDoubleBracket_iff hγ).2 ⟨hl, hr, h⟩

/-- **Exchanging the arguments**: `κ(y, x) = -κ(x, y)° + xy ⊗ 1 + 1 ⊗ yx - x ⊗ y - y ⊗ x`. -/
theorem doubleBracket_swap (h : IsDoubleBracket K κ) (x y : P.Pi) :
    κ y x = -(κ x y).mapDomain Prod.swap + Finsupp.single (x * y, 1) 1 +
      Finsupp.single (1, y * x) 1 - Finsupp.single (x, y) 1 - Finsupp.single (y, x) 1 := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨hl, hr, hof⟩ := (isDoubleBracket_iff hγ).1 h
  exact kappa_swap hγ hl hr hof x y

/-- **Inverting the arguments**: `κ(x⁻¹, y⁻¹)` has the inverses of the factors of `κ(x, y)°`. -/
theorem doubleBracket_inv (h : IsDoubleBracket K κ) (x y : P.Pi) :
    κ x⁻¹ y⁻¹ = (κ x y).mapDomain fun q => (q.2⁻¹, q.1⁻¹) := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨hl, hr, hof⟩ := (isDoubleBracket_iff hγ).1 h
  exact kappa_inv hγ hl hr hof x y

/-- **The double bracket induces the bracket of free loops**: `{|x|, |y|}` is `κ(x, y)` with the
two factors multiplied and made a free loop. -/
theorem doubleBracket_freeLoops (h : IsDoubleBracket K κ) (x y : P.Pi) :
    curveBracket K P (Finsupp.single (P.classOf x) 1) (Finsupp.single (P.classOf y) 1) =
      (κ x y).mapDomain fun q => P.classOf (q.1 * q.2) := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨hl, hr, hof⟩ := (isDoubleBracket_iff hγ).1 h
  exact curveBracket_kappa hγ hl hr hof x y

/-- The positive powers of a loop of a standard system are not trivial. -/
theorem pow_ne_one (hγ : P.IsStandardSystem γ) (i : Fin n) {k : ℕ} (hk : k ≠ 0) :
    γ i ^ k ≠ 1 := fun e => by
  have e' : FreeGroup.of i ^ k = 1 := hγ.1.1 (by rw [map_pow, FreeGroup.lift_apply_of, e, map_one])
  have h := congrArg (fun g => (FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ)) g).toAdd) e'
  exact hk (by simpa using h)

/-- The coefficients of `κ(γᵢ, γᵢ)` at `1 ⊗ γᵢ²` and at `γᵢ² ⊗ 1`. -/
theorem doubleBracket_coeff (h : IsDoubleBracket K κ) (hγ : P.IsStandardSystem γ) (i : Fin n) :
    κ (γ i) (γ i) (1, γ i ^ 2) = 1 ∧ κ (γ i) (γ i) (γ i ^ 2, 1) = 0 := by
  have h1 : γ i ≠ 1 := by simpa using pow_ne_one hγ i one_ne_zero
  have h2 := pow_ne_one hγ i two_ne_zero
  rw [doubleBracket_self h hγ, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne fun e => h1 (congrArg Prod.fst e).symm,
    Finsupp.single_eq_of_ne fun e => h2 (congrArg Prod.fst e),
    Finsupp.single_eq_of_ne fun e => h1 (congrArg Prod.snd e).symm]
  exact ⟨sub_zero _, sub_zero _⟩

/-- If the surface has a hole, neither zero nor `-κ` nor `κ` with the factors exchanged is a double
bracket. -/
theorem not_doubleBracket (h : IsDoubleBracket K κ) (i : Fin n) :
    ¬IsDoubleBracket K (0 : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)) ∧ ¬IsDoubleBracket K (-κ) ∧
      ¬IsDoubleBracket K fun x y => (κ x y).mapDomain Prod.swap := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨h1, h2⟩ := doubleBracket_coeff h hγ i
  refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
  · simpa using (doubleBracket_coeff h' hγ i).1
  · have e := (doubleBracket_coeff h' hγ i).1
    rw [Pi.neg_apply, Pi.neg_apply, Finsupp.neg_apply, h1] at e
    norm_num at e
  · have e := (doubleBracket_coeff h' hγ i).1
    rw [show ((1 : P.Pi), γ i ^ 2) = Prod.swap (γ i ^ 2, 1) from rfl,
      Finsupp.mapDomain_apply Prod.swap_injective, h2] at e
    exact zero_ne_one e

/-! ### The self-intersection map -/

variable (K P) in
/-- **Every surface has exactly one self-intersection map.** -/
theorem existsUnique_selfIntersectionMap :
    ∃! μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K), IsSelfIntersectionMap K μ :=
  existsUnique_isSelfIntersectionMap K P

/-- **The product rule**: `μ(xy) = μ(x)(1 ⊗ y) + (1 ⊗ x)μ(y) + (|·| ⊗ 1)κ(x, y)`. -/
theorem selfIntersectionMap_mul (hκ : IsDoubleBracket K κ) (hμ : IsSelfIntersectionMap K μ)
    (x y : P.Pi) : μ (x * y) = (μ x).mapDomain (fun q => (q.1, q.2 * y)) +
      (μ y).mapDomain (fun q => (q.1, x * q.2)) +
        (κ x y).mapDomain fun q => (P.classOf q.1, q.2) := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  exact ((isSelfIntersectionMap_iff hγ hκ).1 hμ).1 x y

/-- **The loops of a standard system have no self-crossings.** -/
theorem selfIntersectionMap_gen (h : IsSelfIntersectionMap K μ) (hγ : P.IsStandardSystem γ)
    (i : Fin n) : μ (γ i) = 0 := by
  obtain ⟨κ, hκ, -⟩ := existsUnique_isDoubleBracket K P
  exact ((isSelfIntersectionMap_iff hγ hκ).1 h).2 i

/-- **These properties characterise the self-intersection map.** -/
theorem selfIntersectionMap_of_rules (hγ : P.IsStandardSystem γ) (hκ : IsDoubleBracket K κ)
    (hμ : ∀ x y, μ (x * y) = (μ x).mapDomain (fun q => (q.1, q.2 * y)) +
      (μ y).mapDomain (fun q => (q.1, x * q.2)) +
        (κ x y).mapDomain fun q => (P.classOf q.1, q.2)) (h : ∀ i, μ (γ i) = 0) :
    IsSelfIntersectionMap K μ :=
  (isSelfIntersectionMap_iff hγ hκ).2 ⟨hμ, h⟩

/-- **The square of a loop of a standard system** has one self-crossing of rotation number `-1/2`:
`μ(γᵢ²) = 1 ⊗ γᵢ² - |γᵢ| ⊗ γᵢ`. -/
theorem selfIntersectionMap_sq (h : IsSelfIntersectionMap K μ) (hγ : P.IsStandardSystem γ)
    (i : Fin n) : μ (γ i ^ 2) =
      Finsupp.single (P.classOf 1, γ i ^ 2) 1 - Finsupp.single (P.classOf (γ i), γ i) 1 := by
  obtain ⟨κ, hκ, -⟩ := existsUnique_isDoubleBracket K P
  rw [pow_two, selfIntersectionMap_mul hκ h, selfIntersectionMap_gen h hγ,
    doubleBracket_self hκ hγ, Finsupp.mapDomain_sub, pow_two]
  simp

/-- If the surface has a hole, neither zero nor `-μ` is a self-intersection map. -/
theorem not_selfIntersectionMap (h : IsSelfIntersectionMap K μ) (i : Fin n) :
    ¬IsSelfIntersectionMap K (0 : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)) ∧
      ¬IsSelfIntersectionMap K (-μ) := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  have key : ∀ {μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)},
      IsSelfIntersectionMap K μ → μ (γ i ^ 2) (P.classOf 1, γ i ^ 2) = 1 := fun h => by
    have hne : γ i ≠ γ i ^ 2 := fun e => pow_ne_one hγ i one_ne_zero (by
      rw [pow_one]
      exact mul_eq_left.1 ((pow_two (γ i)).symm.trans e.symm))
    rw [selfIntersectionMap_sq h hγ, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne fun e => hne (congrArg Prod.snd e).symm, sub_zero]
  refine ⟨fun h' => zero_ne_one (key h'), fun h' => ?_⟩
  have e := key h'
  rw [Pi.neg_apply, Finsupp.neg_apply, key h] at e
  norm_num at e

/-- **Other rotation numbers**: on a path `c` from `•` to `*` with rotation number `q - 1/2` the
map `μ` has the extra term `-q |1| ⊗ ν̄ c`. -/
theorem selfIntersectionMap_turns (h : IsSelfIntersectionMap K μ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (c : Path (P.sidePoint δ) P.basePoint) (q : ℤ), IsImmersedPath c →
      (∃ r : ℝ, 0 < r ∧ velocity c 0 = r • (P.centre - P.basePoint)) →
      (∃ r : ℝ, 0 < r ∧ velocity c 1 = -(r • (P.centre - P.basePoint))) →
      rotationNumber (velocity c) 0 1 = q - 1 / 2 → IsSelfTransverse c →
        μ (element ((P.sideArc δ).symm.trans c)) = -selfCrossingSum K c -
          (q : K) • Finsupp.single (P.classOf 1, element ((P.sideArc δ).symm.trans c)) 1 := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨κ, hκ, -⟩ := existsUnique_isDoubleBracket K P
  obtain ⟨h1, h2, h3⟩ := (isDoubleBracket_iff hγ).1 hκ
  obtain ⟨h4, h5⟩ := (isSelfIntersectionMap_iff hγ hκ).1 h
  exact GoldmanTuraev.eventually_mu_eq_neg_selfCrossingSum_sub hγ h1 h2 h3 h4 h5

/-- **The self-intersection map gives the framed cobracket of free loops**: `δ⁺|x|` is `|x| ∧ 1`
minus the alternating part of `μ(x)`, whose second factor is made a free loop. -/
theorem selfIntersectionMap_cobracket (h : IsSelfIntersectionMap K μ) (x : P.Pi) :
    framedTuraevCobracket K P (loopGen K P (P.classOf x)) =
      -(classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x)) -
        TensorProduct.comm K _ _
          (classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x)))) +
        (loopGen K P (P.classOf x) ⊗ₜ[K] trivialLoop K P -
          trivialLoop K P ⊗ₜ[K] loopGen K P (P.classOf x)) :=
  framedTuraevCobracket_eq_of_isSelfIntersectionMap h x

end FurtherTheory.BasedOperationsSanity

end
