import Canon.GroupCohomology.AbelianCocycle
import Canon.Lemmas.AbelianCocycle.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for abelian 3-cocycles

General properties, after Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, Section 8.4:

* with trivial associator an abelian 3-cocycle is a bicharacter (Exercise 8.4.4);
* the twist scalar `q(g) = c(g,g)` is a quadratic function whose polarisation
  `b(g,h) = c(g,h) c(h,g)` is a symmetric bicharacter (Lemma 8.4.2, Exercise 8.4.5);
* abelian 3-cocycles pull back along homomorphisms, and pulling back is a homomorphism of
  the groups of abelian 3-cocycles;
* the abelian coboundary of a 2-cochain is an abelian 3-cocycle with trivial twist scalars.

Examples on the group with two elements:

* the semion with complex coefficients: non-trivial associator, braiding scalar the imaginary
  unit, so that the twist scalars are `q(n) = i^(n²)`;
* with values in the units of `ZMod 5` (where `2` is a square root of `-1`): the semion, of
  order `4` in the group of abelian 3-cocycles, and its square the fermion, with trivial
  associator and braiding scalar `-1`;
* pairs that are not abelian 3-cocycles.
-/

namespace groupCohomology

namespace AbelianCocycleSanity

section General

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- With trivial `ω`, an abelian 3-cocycle is the same as a bicharacter. -/
theorem one_left_iff_bicharacter (c : G → G → A) :
    IsAbelianMulCocycle₃ (1 : G → G → G → A) c ↔
      (∀ a b d : G, c (a * b) d = c a d * c b d) ∧ ∀ a b d : G, c a (b * d) = c a b * c a d :=
  isAbelianMulCocycle₃_one_left_iff c

/-- The first component of an abelian 3-cocycle is a 3-cocycle. -/
theorem isMulCocycle₃_of_isAbelianMulCocycle₃ {ω : G → G → G → A} {c : G → G → A}
    (h : IsAbelianMulCocycle₃ ω c) (g₁ g₂ g₃ g₄ : G) :
    ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄ :=
  h.1 g₁ g₂ g₃ g₄

/-- The twist scalar `q(g) = c(g,g)` of an abelian 3-cocycle is a quadratic function:
`q(gh) = q(g) q(h) b(g,h)` with `b(g,h) = c(g,h) c(h,g)`. -/
theorem quad_mul {ω : G → G → G → A} {c : G → G → A} (h : IsAbelianMulCocycle₃ ω c)
    (a b : G) : c (a * b) (a * b) = c a a * c b b * (c a b * c b a) := by
  rw [h.quad_mul a b]
  simp only [mul_comm, mul_left_comm]

/-- The double braiding scalar `b(g,h) = c(g,h) c(h,g)` of an abelian 3-cocycle is a
bicharacter. -/
theorem pairing_bicharacter {ω : G → G → G → A} {c : G → G → A}
    (h : IsAbelianMulCocycle₃ ω c) :
    (∀ a b d : G, c (a * b) d * c d (a * b) = (c a d * c d a) * (c b d * c d b)) ∧
      ∀ a b d : G, c a (b * d) * c (b * d) a = (c a b * c b a) * (c a d * c d a) :=
  ⟨h.pairing_mul_left, h.pairing_mul_right⟩

/-- The twist scalar is trivial at the identity and takes the same value on an element and on
its inverse. -/
theorem quad_one_inv {ω : G → G → G → A} {c : G → G → A} (h : IsAbelianMulCocycle₃ ω c)
    (a : G) : c 1 1 = 1 ∧ c a⁻¹ a⁻¹ = c a a :=
  ⟨h.quad_one, h.quad_inv a⟩

/-- The abelian coboundary of a 2-cochain `κ`, with
`ω(g₁,g₂,g₃) = κ(g₂,g₃)⁻¹ κ(g₁g₂,g₃) κ(g₁,g₂g₃)⁻¹ κ(g₁,g₂)` and
`c(g₁,g₂) = κ(g₁,g₂) κ(g₂,g₁)⁻¹`, is an abelian 3-cocycle.  The first component is the inverse
of the expression printed in (8.12) of the source: it is the one for which `κ` is a tensor
structure on the identity functor, and with the printed one the pair need not be an abelian
3-cocycle (`not_isAbelianMulCocycle₃_printed_coboundary`). -/
theorem coboundary (κ : G → G → A) :
    IsAbelianMulCocycle₃
      (fun g₁ g₂ g₃ => (κ g₂ g₃)⁻¹ * κ (g₁ * g₂) g₃ * (κ g₁ (g₂ * g₃))⁻¹ * κ g₁ g₂)
      (fun g₁ g₂ => κ g₁ g₂ * (κ g₂ g₁)⁻¹) := by
  refine ⟨fun g₁ g₂ g₃ g₄ => ?_, fun g₁ g₂ g₃ => ?_, fun g₁ g₂ g₃ => ?_⟩
  · simp only [mul_assoc]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · simp only [mul_comm g₂ g₃, mul_comm g₂ g₁, mul_comm g₃ g₁, mul_assoc]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · simp only [mul_comm g₂ g₃, mul_comm g₃ g₁, mul_assoc]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

/-- Abelian coboundaries lie in the group of abelian 3-cocycles. -/
theorem coboundary_mem (κ : G → G → A) :
    ((fun g₁ g₂ g₃ => (κ g₂ g₃)⁻¹ * κ (g₁ * g₂) g₃ * (κ g₁ (g₂ * g₃))⁻¹ * κ g₁ g₂,
      fun g₁ g₂ => κ g₁ g₂ * (κ g₂ g₁)⁻¹) : (G → G → G → A) × (G → G → A)) ∈
      mulAbelianCocycles₃ G A :=
  coboundary κ

/-- A pair with trivial first component lies in the group of abelian 3-cocycles exactly when
its second component is a bicharacter. -/
theorem one_mem_iff_bicharacter (c : G → G → A) :
    ((1, c) : (G → G → G → A) × (G → G → A)) ∈ mulAbelianCocycles₃ G A ↔
      (∀ a b d : G, c (a * b) d = c a d * c b d) ∧ ∀ a b d : G, c a (b * d) = c a b * c a d :=
  isAbelianMulCocycle₃_one_left_iff c

/-- Membership in the group of abelian 3-cocycles is the abelian 3-cocycle condition on the
two components. -/
theorem mem_mulAbelianCocycles₃_iff (ω : G → G → G → A) (c : G → G → A) :
    (ω, c) ∈ mulAbelianCocycles₃ G A ↔ IsAbelianMulCocycle₃ ω c :=
  Iff.rfl

/-- The product in the group of abelian 3-cocycles is pointwise, in both components. -/
theorem mulAbelianCocycles₃_mul_apply (x y : mulAbelianCocycles₃ G A) (g₁ g₂ g₃ : G) :
    (x * y).1.1 g₁ g₂ g₃ = x.1.1 g₁ g₂ g₃ * y.1.1 g₁ g₂ g₃ ∧
      (x * y).1.2 g₁ g₂ = x.1.2 g₁ g₂ * y.1.2 g₁ g₂ :=
  ⟨rfl, rfl⟩

/-- The pullback of abelian 3-cocycles along a homomorphism `f : H →* G`, as a homomorphism
of the groups of abelian 3-cocycles. -/
def pullback {H : Type*} [CommGroup H] (f : H →* G) :
    mulAbelianCocycles₃ G A →* mulAbelianCocycles₃ H A where
  toFun x := ⟨(fun a b d => x.1.1 (f a) (f b) (f d), fun a b => x.1.2 (f a) (f b)),
    IsAbelianMulCocycle₃.comp x.2 f⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The pullback along `f` composes both components with `f`. -/
theorem pullback_apply {H : Type*} [CommGroup H] (f : H →* G) (x : mulAbelianCocycles₃ G A)
    (a b d : H) :
    (pullback f x).1.1 a b d = x.1.1 (f a) (f b) (f d) ∧
      (pullback f x).1.2 a b = x.1.2 (f a) (f b) :=
  ⟨rfl, rfl⟩

/-- The twist scalars, as a homomorphism from the group of abelian 3-cocycles to the group
of functions on `G`. -/
def quadHom : mulAbelianCocycles₃ G A →* (G → A) where
  toFun x g := x.1.2 g g
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The abelian coboundary of a 2-cochain, as an element of the group of abelian
3-cocycles. -/
def coboundaryCocycle (κ : G → G → A) : mulAbelianCocycles₃ G A :=
  ⟨(fun g₁ g₂ g₃ => (κ g₂ g₃)⁻¹ * κ (g₁ * g₂) g₃ * (κ g₁ (g₂ * g₃))⁻¹ * κ g₁ g₂,
    fun g₁ g₂ => κ g₁ g₂ * (κ g₂ g₁)⁻¹), coboundary κ⟩

/-- The twist scalars of an abelian coboundary are trivial. -/
theorem quadHom_coboundaryCocycle (κ : G → G → A) :
    quadHom (coboundaryCocycle κ) = (1 : G → A) := by
  funext g
  exact mul_inv_cancel (κ g g)

/-- The abelian coboundary is multiplicative in the 2-cochain. -/
theorem coboundaryCocycle_mul (κ κ' : G → G → A) :
    coboundaryCocycle (κ * κ') = coboundaryCocycle κ * coboundaryCocycle κ' := by
  apply Subtype.ext
  refine Prod.ext (funext fun a => funext fun b => funext fun d => ?_)
    (funext fun a => funext fun b => ?_)
  · change (κ b d * κ' b d)⁻¹ * (κ (a * b) d * κ' (a * b) d) * (κ a (b * d) * κ' a (b * d))⁻¹ *
        (κ a b * κ' a b) =
      (κ b d)⁻¹ * κ (a * b) d * (κ a (b * d))⁻¹ * κ a b *
        ((κ' b d)⁻¹ * κ' (a * b) d * (κ' a (b * d))⁻¹ * κ' a b)
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · change κ a b * κ' a b * (κ b a * κ' b a)⁻¹ = κ a b * (κ b a)⁻¹ * (κ' a b * (κ' b a)⁻¹)
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

/-- The twist scalars `q` of any element of the group of abelian 3-cocycles form a quadratic
form: `q(g⁻¹) = q(g)` and `b(g,h) = q(gh) / (q(g) q(h))` is multiplicative in `g`. -/
theorem quadHom_quadratic (x : mulAbelianCocycles₃ G A) :
    (∀ g : G, quadHom x g⁻¹ = quadHom x g) ∧
      ∀ g₁ g₂ h : G,
        quadHom x (g₁ * g₂ * h) / (quadHom x (g₁ * g₂) * quadHom x h) =
          quadHom x (g₁ * h) / (quadHom x g₁ * quadHom x h) *
            (quadHom x (g₂ * h) / (quadHom x g₂ * quadHom x h)) := by
  have h : IsAbelianMulCocycle₃ x.1.1 x.1.2 := x.2
  refine ⟨fun g => h.quad_inv g, fun a b d => ?_⟩
  have h₁ := h.quad_mul (a * b) d
  have h₂ := h.quad_mul a d
  have h₃ := h.quad_mul b d
  have h₄ := h.pairing_mul_left a b d
  change x.1.2 (a * b * d) (a * b * d) / (x.1.2 (a * b) (a * b) * x.1.2 d d) =
    x.1.2 (a * d) (a * d) / (x.1.2 a a * x.1.2 d d) *
      (x.1.2 (b * d) (b * d) / (x.1.2 b b * x.1.2 d d))
  apply Additive.ofMul.injective
  have h₁ := congrArg Additive.ofMul h₁
  have h₂ := congrArg Additive.ofMul h₂
  have h₃ := congrArg Additive.ofMul h₃
  have h₄ := congrArg Additive.ofMul h₄
  simp only [ofMul_mul, ofMul_div] at h₁ h₂ h₃ h₄ ⊢
  linear_combination (norm := abel) h₁ - h₂ - h₃ + h₄

end General

section Semion

/-- The generator of the group with two elements. -/
def gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The square root `2` of `-1` in the units of `ZMod 5`. -/
def imag : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The non-trivial 3-cocycle on the group with two elements: `-1` on the triple of
generators and `1` elsewhere. -/
def semionAssoc (a b c : Multiplicative (ZMod 2)) : (ZMod 5)ˣ :=
  if a = gen ∧ b = gen ∧ c = gen then -1 else 1

/-- The braiding scalars of the semion: a square root of `-1` on the pair of generators and
`1` elsewhere. -/
def semionBraid (a b : Multiplicative (ZMod 2)) : (ZMod 5)ˣ :=
  if a = gen ∧ b = gen then imag else 1

/-- The braiding scalars of the fermion: `-1` on the pair of generators and `1` elsewhere. -/
def fermionBraid (a b : Multiplicative (ZMod 2)) : (ZMod 5)ˣ :=
  if a = gen ∧ b = gen then -1 else 1

/-- The semion pair is an abelian 3-cocycle with non-trivial associator. -/
theorem semion_isAbelianMulCocycle₃ : IsAbelianMulCocycle₃ semionAssoc semionBraid := by
  unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
  decide

/-- With the other square root of `-1` the semion associator still gives an abelian
3-cocycle. -/
theorem semion_inv_isAbelianMulCocycle₃ :
    IsAbelianMulCocycle₃ semionAssoc (fun a b => (semionBraid a b)⁻¹) := by
  unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
  decide

/-- The non-trivial 3-cocycle on two elements is not part of an abelian 3-cocycle with
trivial braiding scalars. -/
theorem not_isAbelianMulCocycle₃_semionAssoc_one :
    ¬ IsAbelianMulCocycle₃ semionAssoc
      (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → (ZMod 5)ˣ) := by
  unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
  decide

/-- The semion associator with the braiding scalars of the fermion is not an abelian
3-cocycle. -/
theorem not_isAbelianMulCocycle₃_semionAssoc_fermionBraid :
    ¬ IsAbelianMulCocycle₃ semionAssoc fermionBraid := by
  unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
  decide

/-- The fermion, with trivial associator and braiding scalar `-1` on the generators, is an
abelian 3-cocycle. -/
theorem fermion_isAbelianMulCocycle₃ :
    IsAbelianMulCocycle₃
      (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
        (ZMod 5)ˣ) fermionBraid := by
  unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
  decide

/-- The trivial associator with the braiding scalars of the semion, which are not
bimultiplicative, is not an abelian 3-cocycle. -/
theorem not_isAbelianMulCocycle₃_one_semionBraid :
    ¬ IsAbelianMulCocycle₃
      (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
        (ZMod 5)ˣ) semionBraid := by
  unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
  decide

/-- A function of three variables that is not a 3-cocycle is not the first component of an
abelian 3-cocycle, whatever the second component.  The function here satisfies the two
hexagon equations together with the trivial second component. -/
theorem not_isAbelianMulCocycle₃_of_not_cocycle
    (c : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → (ZMod 5)ˣ) :
    ¬ IsAbelianMulCocycle₃
      (fun a b d : Multiplicative (ZMod 2) =>
        if a = 1 ∧ b = gen ∧ d = gen then imag else if a = gen ∧ b = gen ∧ d = 1 then imag⁻¹
        else 1) c := by
  intro h
  have h₁ := h.1 1 1 gen gen
  revert h₁
  decide

/-- A 2-cochain on the group with two elements that is neither symmetric nor normalised. -/
def kappa (a b : Multiplicative (ZMod 2)) : (ZMod 5)ˣ :=
  if a = gen ∧ b = 1 then imag else 1

/-- With the first component as we read it in (8.12) of the source, the inverse of the coboundary
of `kappa`, and the second component `κ(g₁,g₂) κ(g₂,g₁)⁻¹`, our formal reading of the pair fails
in Lean to be an abelian 3-cocycle. -/
theorem not_isAbelianMulCocycle₃_printed_coboundary :
    ¬ IsAbelianMulCocycle₃
      (fun g₁ g₂ g₃ => kappa g₂ g₃ * (kappa (g₁ * g₂) g₃)⁻¹ * kappa g₁ (g₂ * g₃) * (kappa g₁ g₂)⁻¹)
      (fun g₁ g₂ => kappa g₁ g₂ * (kappa g₂ g₁)⁻¹) := by
  unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
  decide

/-- The twist scalar of the semion on the generator is a square root of `-1`, and that of the
fermion is `-1`. -/
theorem semionBraid_gen :
    semionBraid gen gen * semionBraid gen gen = -1 ∧ fermionBraid gen gen = -1 := by
  decide

/-- The semion as an element of the group of abelian 3-cocycles. -/
def semion : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  ⟨(semionAssoc, semionBraid), semion_isAbelianMulCocycle₃⟩

/-- The fermion as an element of the group of abelian 3-cocycles. -/
def fermion : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  ⟨(1, fermionBraid), fermion_isAbelianMulCocycle₃⟩

/-- In the group of abelian 3-cocycles the square of the semion is the fermion. -/
theorem semion_sq : semion ^ 2 = fermion := by
  apply Subtype.ext
  refine Prod.ext (funext fun a => funext fun b => funext fun c => ?_)
    (funext fun a => funext fun b => ?_)
  · revert a b c
    decide
  · revert a b
    decide

/-- The fermion is not the identity of the group of abelian 3-cocycles. -/
theorem fermion_ne_one : fermion ≠ 1 := by
  intro h
  have h₁ : fermionBraid gen gen = 1 := congrFun (congrFun (congrArg (fun x => x.1.2) h) gen) gen
  revert h₁
  decide

/-- The fermion squares to the identity of the group of abelian 3-cocycles. -/
theorem fermion_sq : fermion ^ 2 = 1 := by
  apply Subtype.ext
  refine Prod.ext (funext fun a => funext fun b => funext fun c => ?_)
    (funext fun a => funext fun b => ?_)
  · revert a b c
    decide
  · revert a b
    decide

/-- The semion has order `4` in the group of abelian 3-cocycles. -/
theorem orderOf_semion : orderOf semion = 4 := by
  have h4 : semion ^ 4 = 1 := by
    have h : semion ^ 4 = (semion ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h, semion_sq, fermion_sq]
  have h2 : semion ^ 2 ≠ 1 := by
    rw [semion_sq]
    exact fermion_ne_one
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)

/-- The semion is not an abelian coboundary: its twist scalar on the generator is not
trivial. -/
theorem semion_ne_coboundaryCocycle
    (κ : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → (ZMod 5)ˣ) :
    semion ≠ coboundaryCocycle κ := by
  intro h
  have h₁ := congrFun (congrArg quadHom h) gen
  rw [quadHom_coboundaryCocycle] at h₁
  revert h₁
  decide

end Semion

section ComplexSemion

/-- On the group with two elements, an element `i` of the coefficient group whose square `s`
is an involution gives an abelian 3-cocycle: the associator scalar is `s` on the triple of
generators and the braiding scalar is `i` on the pair of generators. -/
theorem semion_of_sq {A : Type*} [CommGroup A] (i s : A) (hi : i * i = s) (hs : s * s = 1) :
    IsAbelianMulCocycle₃
      (fun a b c : Multiplicative (ZMod 2) => if a = gen ∧ b = gen ∧ c = gen then s else 1)
      (fun a b : Multiplicative (ZMod 2) => if a = gen ∧ b = gen then i else 1) := by
  have hc : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = gen := by decide
  have hg : gen * gen = 1 := by decide
  have hne : (1 : Multiplicative (ZMod 2)) ≠ gen := by decide
  subst hi
  refine ⟨fun g₁ g₂ g₃ g₄ => ?_, fun g₁ g₂ g₃ => ?_, fun g₁ g₂ g₃ => ?_⟩
  · rcases hc g₁ with rfl | rfl <;> rcases hc g₂ with rfl | rfl <;>
      rcases hc g₃ with rfl | rfl <;> rcases hc g₄ with rfl | rfl <;>
      simp [hg, hne, hs]
  · rcases hc g₁ with rfl | rfl <;> rcases hc g₂ with rfl | rfl <;>
      rcases hc g₃ with rfl | rfl <;>
      simp [hg, hne]
    simp only [mul_assoc]
  · rcases hc g₁ with rfl | rfl <;> rcases hc g₂ with rfl | rfl <;>
      rcases hc g₃ with rfl | rfl <;>
      simp [hg, hne]
    rw [← mul_inv, ← mul_inv, hs, inv_one]

/-- The imaginary unit as a unit of the complex numbers. -/
noncomputable def complexI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- The semion with complex coefficients: the associator scalar is `-1` on the triple of
generators and the braiding scalar is the imaginary unit on the pair of generators. -/
theorem complex_semion_isAbelianMulCocycle₃ :
    IsAbelianMulCocycle₃
      (fun a b c : Multiplicative (ZMod 2) => if a = gen ∧ b = gen ∧ c = gen then (-1 : ℂˣ) else 1)
      (fun a b : Multiplicative (ZMod 2) => if a = gen ∧ b = gen then complexI else 1) := by
  refine semion_of_sq complexI (-1) ?_ (by simp)
  apply Units.ext
  simp [complexI]

/-- The complex semion as an element of the group of abelian 3-cocycles. -/
noncomputable def _root_.ComplementaryLemmas.complexSemion :
    mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  ⟨(fun a b c => if a = gen ∧ b = gen ∧ c = gen then -1 else 1,
    fun a b => if a = gen ∧ b = gen then complexI else 1), complex_semion_isAbelianMulCocycle₃⟩

/-- The twist scalars of the complex semion are `1` on the identity and the imaginary unit on
the generator. -/
theorem complex_semion_twist :
    quadHom ComplementaryLemmas.complexSemion 1 = 1 ∧
      quadHom ComplementaryLemmas.complexSemion gen = complexI := by
  have hne : (1 : Multiplicative (ZMod 2)) ≠ gen := by decide
  constructor
  · change (if (1 : Multiplicative (ZMod 2)) = gen ∧ (1 : Multiplicative (ZMod 2)) = gen then
      complexI else 1) = 1
    exact if_neg fun h => hne h.1
  · change (if gen = gen ∧ gen = gen then complexI else 1) = complexI
    exact if_pos ⟨rfl, rfl⟩

/-- The complex semion is not an abelian coboundary. -/
theorem _root_.ComplementaryLemmas.complexSemion_ne_coboundaryCocycle
    (κ : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ) :
    ComplementaryLemmas.complexSemion ≠ coboundaryCocycle κ := fun h => by
  have h₁ := complex_semion_twist.2
  rw [h, quadHom_coboundaryCocycle] at h₁
  have h₂ := congrArg Units.val h₁
  simp [complexI, Complex.ext_iff] at h₂

end ComplexSemion

end AbelianCocycleSanity

end groupCohomology

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
