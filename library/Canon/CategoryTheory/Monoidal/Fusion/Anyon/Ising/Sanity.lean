import Canon.Anyon.Basic
import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Ising
import Canon.TensorCat.FusionRules
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace CategoryTheory.FusionAnyonIsingSanity

open MonoidalCategory IsingAnyonLabel

section Model

variable {M : Type} [Group M] {ω : M → M → M → Circle}

/-- The dagger on `Vec_M^ω` is complex conjugation of scalars. -/
instance dagger : DaggerCategory (TwistedGroupCategory M ω) where
  dagger f := ⟨starRingEnd ℂ (Subtype.val f), fun h =>
    (Subtype.property f fun h0 => h (by rw [h0, map_zero])).symm⟩
  dagger_id _ := Subtype.ext (map_one _)
  dagger_comp f g := Subtype.ext (by
    show starRingEnd ℂ (Subtype.val f * Subtype.val g) =
      starRingEnd ℂ (Subtype.val g) * starRingEnd ℂ (Subtype.val f)
    rw [map_mul, mul_comm])
  dagger_dagger f := Subtype.ext (Complex.conj_conj (Subtype.val f))

/-- Every object of `Vec_M^ω` is absolutely simple. -/
instance absSimple (X : TwistedGroupCategory M ω) : IsAbsolutelySimple ℂ X where
  mono_isIso_iff_nonzero f _ := by
    constructor
    · intro _ h0
      have h1 : Subtype.val f * Subtype.val (inv f) = 1 := congrArg Subtype.val (IsIso.hom_inv_id f)
      have h2 : Subtype.val f = 0 := by rw [h0]; rfl
      rw [h2, zero_mul] at h1
      exact zero_ne_one h1
    · intro h0
      have hv : Subtype.val f ≠ 0 := fun h => h0 (Subtype.ext h)
      exact ⟨⟨⟨(Subtype.val f)⁻¹, fun _ => (Subtype.property f hv).symm⟩,
        Subtype.ext (mul_inv_cancel₀ hv), Subtype.ext (inv_mul_cancel₀ hv)⟩⟩
  surjective_algebraMap f := ⟨Subtype.val f, Subtype.ext (mul_one (Subtype.val f))⟩

omit [Group M] in
theorem val_comp {X Y Z : TwistedGroupCategory M ω} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Subtype.val (f ≫ g) = Subtype.val f * Subtype.val g := rfl

omit [Group M] in
theorem val_smul {X Y : TwistedGroupCategory M ω} (c : ℂ) (f : X ⟶ Y) :
    Subtype.val (c • f) = c * Subtype.val f := rfl

omit [Group M] in
theorem val_eq_zero {X Y : TwistedGroupCategory M ω} (f : X ⟶ Y) (h : X.label ≠ Y.label) :
    Subtype.val f = 0 :=
  Classical.byContradiction fun h0 => h (Subtype.property f h0)

omit [Group M] in
theorem label_eq_of_iso {X Y : TwistedGroupCategory M ω} (e : X ≅ Y) : X.label = Y.label := by
  have h : Subtype.val e.hom * Subtype.val e.inv = 1 := congrArg Subtype.val e.hom_inv_id
  exact Subtype.property e.hom (left_ne_zero_of_mul_eq_one h)

/-- The isomorphism with scalar `1` between objects with the same label. -/
def isoOfEq {X Y : TwistedGroupCategory M ω} (h : X.label = Y.label) : X ≅ Y :=
  ⟨⟨1, fun _ => h⟩, ⟨1, fun _ => h.symm⟩, Subtype.ext (mul_one 1), Subtype.ext (mul_one 1)⟩

omit [Group M] in
theorem scalar_eq {X : TwistedGroupCategory M ω} (f : X ⟶ X) :
    IsAbsolutelySimple.scalar ℂ f = Subtype.val f := by
  unfold IsAbsolutelySimple.scalar
  have h := congrArg Subtype.val (Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := X) f))
  exact (mul_one _).symm.trans h

end Model

/-- The nontrivial `U(1)`-valued 3-cocycle on `ℤ/2`, `-1` exactly on `(g, g, g)`. -/
def zmodTwoCocycle (x y z : Multiplicative (ZMod 2)) : Circle :=
  if x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 then -1 else 1

/-- `zmodTwoCocycle` satisfies the cocycle equation. -/
instance zmodTwoCocycle_fact : Fact (∀ x y z w : Multiplicative (ZMod 2),
    zmodTwoCocycle (x * y) z w * zmodTwoCocycle x y (z * w) =
      zmodTwoCocycle x y z * zmodTwoCocycle x (y * z) w * zmodTwoCocycle y z w) := by
  have h : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  refine ⟨fun x y z w => ?_⟩
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> rcases h z with rfl | rfl <;>
    rcases h w with rfl | rfl <;> apply Circle.ext <;>
    simp (config := { decide := true }) only [zmodTwoCocycle, ↓reduceIte, mul_neg, mul_one,
      Circle.coe_neg, Circle.coe_one, neg_neg]

/-- The semion model `Vec_{ℤ/2}^ω`. -/
abbrev T2 : Type := TwistedGroupCategory (Multiplicative (ZMod 2)) zmodTwoCocycle

/-- The generator of `ℤ/2`. -/
abbrev g2 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

theorem val_whiskerLeft (X : T2) {Y Z : T2} (f : Y ⟶ Z) :
    Subtype.val (X ◁ f) = Subtype.val f := rfl

theorem val_whiskerRight {X Y : T2} (f : X ⟶ Y) (Z : T2) :
    Subtype.val (f ▷ Z) = Subtype.val f := rfl

/-- The Ising labels in the semion model, `1, ε ↦ 1`, `σ ↦ g`. -/
def isingObj : IsingAnyonLabel → T2
  | .sigma => ⟨g2⟩
  | _ => ⟨1⟩

theorem assoc_sss : Subtype.val (α_ (isingObj sigma) (isingObj sigma) (isingObj sigma)).inv =
    -1 := by
  show (((zmodTwoCocycle g2 g2 g2)⁻¹ : Circle) : ℂ) = -1
  rw [Circle.coe_inv, show zmodTwoCocycle g2 g2 g2 = -1 by
      unfold zmodTwoCocycle; exact if_pos (by decide), Circle.coe_neg,
    Circle.coe_one, inv_neg_one]

/-- The morphism with scalar `z` when the labels agree, and `0` otherwise. -/
def sc {X Y : T2} (z : ℂ) : X ⟶ Y :=
  ⟨if X.label = Y.label then z else 0, fun h => Classical.byContradiction fun e => h (if_neg e)⟩

/-- The scalars of the test splitting vectors. -/
def testVal : IsingAnyonLabel → IsingAnyonLabel → IsingAnyonLabel → ℂ
  | .sigma, .one, .sigma => Complex.I
  | .one, .sigma, .sigma => -1
  | _, _, _ => 1

/-- The channel `1` of `σ × σ`. -/
def c1 : Channel := ⟨one, by decide⟩

/-- The channel `ε` of `σ × σ`. -/
def cε : Channel := ⟨eps, by decide⟩

/-- `ε × ε = 1` and `σ × σ = 1 + ε` (so `σ × σ` contains the vacuum).
Catalogue: qt-def-ising-fusion-rules. -/
theorem fusionMult_test :
    (fusionMult eps eps one = 1 ∧ fusionMult eps eps eps = 0 ∧ fusionMult eps eps sigma = 0) ∧
      (fusionMult sigma sigma one = 1 ∧ fusionMult sigma sigma eps = 1 ∧
        fusionMult sigma sigma sigma = 0) := by
  decide

/-- Characterisation: the multiplicities define an associative, commutative fusion ring:
`Σ_e N_{ab}^e N_{ec}^d = Σ_f N_{bc}^f N_{af}^d` and `N_{ab}^c = N_{ba}^c`.
Catalogue: qt-def-ising-fusion-rules. -/
theorem fusionMult_assoc_comm :
    (∀ a b c d, ∑ e, fusionMult a b e * fusionMult e c d = ∑ f, fusionMult b c f * fusionMult a f d)
      ∧ ∀ a b c, fusionMult a b c = fusionMult b a c := by
  decide

theorem assoc_s1s : Subtype.val (α_ (isingObj sigma) (isingObj one) (isingObj sigma)).inv =
    1 := by
  show (((zmodTwoCocycle g2 1 g2)⁻¹ : Circle) : ℂ) = 1
  rw [show zmodTwoCocycle g2 1 g2 = 1 by
      unfold zmodTwoCocycle; exact if_neg (by decide), inv_one, Circle.coe_one]

/-- `i` as an element of `U(1)`. -/
def iC : Circle := Circle.exp (Real.pi / 2)

theorem coe_iC : (iC : ℂ) = Complex.I := by
  show ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I
  rw [Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- The gauge `u_1^{σσ} = i`, all other `u = 1`. -/
def uI : IsingAnyonLabel → IsingAnyonLabel → IsingAnyonLabel → Circle
  | .sigma, .sigma, .one => iC
  | _, _, _ => 1

/-- On an absolutely simple object the scalar of `c • f` is `c` times that of `f`. -/
theorem absScalar_smul {D : Type*} [Category D] [Preadditive D] [Linear ℂ D] {X : D}
    [IsAbsolutelySimple ℂ X] (c : ℂ) (f : X ⟶ X) :
    IsAbsolutelySimple.scalar ℂ (c • f) = c * IsAbsolutelySimple.scalar ℂ f := by
  have hf := Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := X) f)
  have hcf := Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := X) (c • f))
  rw [Algebra.algebraMap_eq_smul_one] at hf hcf
  change IsAbsolutelySimple.scalar ℂ f • (1 : End X) = f at hf
  change IsAbsolutelySimple.scalar ℂ (c • f) • (1 : End X) = c • f at hcf
  by_contra hne
  apply id_nonzero X
  have h0 : (IsAbsolutelySimple.scalar ℂ (c • f) - c * IsAbsolutelySimple.scalar ℂ f) •
      (1 : End X) = 0 := by
    rw [sub_smul, hcf, mul_smul, hf, sub_self]
  rw [← one_smul ℂ (𝟙 X), ← inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_smul]
  exact (congrArg _ h0).trans (smul_zero _)

/-- A morphism of `Vec_M^ω` between objects of different labels is `0`, so the hom space
is a subsingleton. -/
theorem subsingleton_hom_T2 {X Y : T2} (h : X.label ≠ Y.label) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => Subtype.ext ((val_eq_zero f h).trans (val_eq_zero g h).symm)⟩

/-- The braiding scalars `χ(g, g) = i`, `χ = 1` otherwise. -/
def chi (x y : Multiplicative (ZMod 2)) : ℂ := if x = g2 ∧ y = g2 then Complex.I else 1

/-- The sign character `ℤ/2 → U(1)`. -/
def sgn (t : ZMod 2) : Circle := if t = 1 then -1 else 1

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with rfl | rfl <;>
    simp (config := { decide := true }) only [sgn, ↓reduceIte, mul_neg, mul_one, neg_neg]

/-- Characterisation (pentagon): for both `κ = ±1` the sixteenfold associator satisfies the
cocycle equation, so `SixteenfoldCategory κ` is a monoidal category.
Catalogue: qt-con-sixteenfold-way-trivial-vs-nontrivial-associator-on-the-0-mo. -/
instance sixteenfoldCocycle_fact (κ : ℤˣ) : Fact (∀ x y z w : Multiplicative (ZMod 2 × ZMod 2),
    sixteenfoldCocycle κ (x * y) z w * sixteenfoldCocycle κ x y (z * w) =
      sixteenfoldCocycle κ x y z * sixteenfoldCocycle κ x (y * z) w *
        sixteenfoldCocycle κ y z w) := by
  refine ⟨fun x y z w => ?_⟩
  by_cases hκ : κ = -1
  · have key : ∀ p q r : Multiplicative (ZMod 2 × ZMod 2), sixteenfoldCocycle κ p q r =
        sgn ((Multiplicative.toAdd p).1 * (Multiplicative.toAdd q).1 *
            (Multiplicative.toAdd r).1 +
          (Multiplicative.toAdd p).2 * (Multiplicative.toAdd q).2 *
            (Multiplicative.toAdd r).2) := by
      intro p q r
      simp only [sixteenfoldCocycle, sgn, hκ, true_and]
    simp only [key, ← sgn_add]
    congr 1
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    ring
  · simp only [sixteenfoldCocycle, hκ, false_and, if_false, mul_one]

/-- The label `e = (1, 0)`. -/
abbrev eL : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)

/-- The label `ε = (1, 1)`. -/
abbrev εL : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 1)

/-- Test (Kitaev's Case 2, `κ = -1`): in `SixteenfoldCategory (-1)` reassociating `eee` and
`εee` gives `-1`, while `εεε` is trivial (the fermion alone has trivial associativity, Eq. (72)).
Catalogue: qt-con-sixteenfold-way-trivial-vs-nontrivial-associator-on-the-0-mo. -/
theorem sixteenfold_case_two :
    Subtype.val (α_ (⟨eL⟩ : SixteenfoldCategory (-1)) ⟨eL⟩ ⟨eL⟩).hom = -1 ∧
      Subtype.val (α_ (⟨εL⟩ : SixteenfoldCategory (-1)) ⟨eL⟩ ⟨eL⟩).hom = -1 ∧
      Subtype.val (α_ (⟨εL⟩ : SixteenfoldCategory (-1)) ⟨εL⟩ ⟨εL⟩).hom = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · show ((sixteenfoldCocycle (-1) eL eL eL : Circle) : ℂ) = -1
    rw [show sixteenfoldCocycle (-1) eL eL eL = -1 by
        unfold sixteenfoldCocycle; exact if_pos (by decide), Circle.coe_neg,
      Circle.coe_one]
  · show ((sixteenfoldCocycle (-1) εL eL eL : Circle) : ℂ) = -1
    rw [show sixteenfoldCocycle (-1) εL eL eL = -1 by
        unfold sixteenfoldCocycle; exact if_pos (by decide), Circle.coe_neg,
      Circle.coe_one]
  · show ((sixteenfoldCocycle (-1) εL εL εL : Circle) : ℂ) = 1
    rw [show sixteenfoldCocycle (-1) εL εL εL = 1 by
        unfold sixteenfoldCocycle; exact if_neg (by decide),
      Circle.coe_one]

/-- Test (Kitaev's Case 1, `κ = 1`): in `SixteenfoldCategory 1` reassociating `eee` is trivial.
Catalogue: qt-con-sixteenfold-way-trivial-vs-nontrivial-associator-on-the-0-mo. -/
theorem sixteenfold_case_one :
    Subtype.val (α_ (⟨eL⟩ : SixteenfoldCategory 1) ⟨eL⟩ ⟨eL⟩).hom = 1 := by
  show ((sixteenfoldCocycle 1 eL eL eL : Circle) : ℂ) = 1
  rw [show sixteenfoldCocycle 1 eL eL eL = 1 by unfold sixteenfoldCocycle; exact if_neg (by decide),
    Circle.coe_one]

namespace IsingModel

/-- `ℤ[√2]`, `(a, b) ↦ a + b √2`. -/
abbrev Z2 := ℤ × ℤ

/-- Multiplication in `ℤ[√2]`. -/
def mul2 (x y : Z2) : Z2 := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- `√2 ∈ ℂ`. -/
abbrev s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

theorem s2_mul_self : s2 * s2 = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem s2_ne_zero : s2 ≠ 0 := fun h => by
  have := s2_mul_self
  rw [h, zero_mul] at this
  norm_num at this

/-- `ℤ[√2] → ℂ`. -/
def φ (x : Z2) : ℂ := (x.1 : ℂ) + x.2 * s2

theorem φ_add (x y : Z2) : φ (x + y) = φ x + φ y := by
  simp only [φ, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem φ_zero : φ 0 = 0 := by simp [φ]

theorem φ_mul (x y : Z2) : φ (mul2 x y) = φ x * φ y := by
  simp only [φ, mul2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination (-(x.2 : ℂ) * y.2) * s2_mul_self

/-- `c` occurs in `a × b` (Kitaev, Eq. (64)). -/
def adm (a b c : IsingAnyonLabel) : Bool := fusionMult a b c == 1

/-- `√2 · F^{abc}_d[e, f]`, in `ℤ[√2]`. -/
def G : IsingAnyonLabel → IsingAnyonLabel → IsingAnyonLabel → IsingAnyonLabel →
    IsingAnyonLabel → IsingAnyonLabel → Z2
  | sigma, sigma, sigma, sigma, e, f =>
    if e = sigma ∨ f = sigma then (0, 0) else if e = eps ∧ f = eps then (-1, 0) else (1, 0)
  | sigma, eps, sigma, eps, sigma, sigma => (0, -1)
  | eps, sigma, eps, sigma, sigma, sigma => (0, -1)
  | a, b, c, d, e, f => if adm a b e && adm e c d && adm b c f && adm a f d then (0, 1) else (0, 0)

theorem pentagon_code : ∀ a b c d t p q r s : IsingAnyonLabel,
    (List.map (fun g => mul2 (mul2 (G a b c q p g) (G a g d t q s)) (G b c d s g r))
      [one, eps, sigma]).sum = mul2 (0, 1) (mul2 (G p c d t q r) (G a b r t p s)) := by
  decide +kernel

theorem orth_row_code : ∀ a b c d e e' : IsingAnyonLabel,
    (List.map (fun f => mul2 (G a b c d e f) (G a b c d e' f)) [one, eps, sigma]).sum =
      if e = e' ∧ adm a b e ∧ adm e c d then (2, 0) else (0, 0) := by
  decide +kernel

theorem orth_col_code : ∀ a b c d f f' : IsingAnyonLabel,
    (List.map (fun e => mul2 (G a b c d e f) (G a b c d e f')) [one, eps, sigma]).sum =
      if f = f' ∧ adm b c f ∧ adm a f d then (2, 0) else (0, 0) := by
  decide +kernel

theorem support_code : ∀ a b c d e f : IsingAnyonLabel, G a b c d e f ≠ (0, 0) →
    adm a b e ∧ adm e c d ∧ adm b c f ∧ adm a f d := by
  decide +kernel

theorem unit_code : ∀ a c d e f : IsingAnyonLabel,
    G a one c d e f = if e = a ∧ f = c ∧ adm a c d then (0, 1) else (0, 0) := by
  decide +kernel

/-- Kitaev's `F`-symbol `F^{abc}_d[e, f]` of the Ising model: the coefficient, on the
`d`-isotypic part, from the channel `e ⊂ a × b` of `(a b) c` to the channel `f ⊂ b × c` of
`a (b c)`. It vanishes off admissible labels. -/
def F (a b c d e f : IsingAnyonLabel) : ℂ := φ (G a b c d e f) / s2

theorem φ_G (a b c d e f : IsingAnyonLabel) : φ (G a b c d e f) = s2 * F a b c d e f := by
  unfold F
  field_simp

theorem sum_L {M : Type*} [AddCommMonoid M] (f : IsingAnyonLabel → M) :
    ∑ q, f q = f one + f eps + f sigma := by
  have h : (Finset.univ : Finset IsingAnyonLabel) = {one, eps, sigma} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-- The pentagon identity of the Ising `F`-symbols, at every labelling. -/
theorem F_pent (a b c d t p q r s : IsingAnyonLabel) :
    ∑ g, F a b c q p g * (F a g d t q s * F b c d s g r) = F p c d t q r * F a b r t p s := by
  have key := congrArg φ (pentagon_code a b c d t p q r s)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, φ_add, φ_zero, φ_mul,
    φ_G] at key
  have h01 : φ (0, 1) = s2 := by simp [φ]
  rw [h01] at key
  rw [sum_L]
  apply mul_left_cancel₀ (pow_ne_zero 3 s2_ne_zero)
  linear_combination key

theorem F_orth_row (a b c d e e' : IsingAnyonLabel) :
    ∑ f, F a b c d e f * F a b c d e' f =
      if e = e' ∧ adm a b e = true ∧ adm e c d = true then 1 else 0 := by
  have key := congrArg φ (orth_row_code a b c d e e')
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, φ_add, φ_zero, φ_mul,
    φ_G] at key
  rw [sum_L]
  apply mul_left_cancel₀ (pow_ne_zero 2 s2_ne_zero)
  split_ifs at key ⊢
  · have h2 : φ (2, 0) = 2 := by simp [φ]
    rw [h2] at key
    linear_combination key - s2_mul_self
  · have h0 : φ (0, 0) = 0 := by simp [φ]
    rw [h0] at key
    linear_combination key

theorem F_orth_col (a b c d f f' : IsingAnyonLabel) :
    ∑ e, F a b c d e f * F a b c d e f' =
      if f = f' ∧ adm b c f = true ∧ adm a f d = true then 1 else 0 := by
  have key := congrArg φ (orth_col_code a b c d f f')
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, φ_add, φ_zero, φ_mul,
    φ_G] at key
  rw [sum_L]
  apply mul_left_cancel₀ (pow_ne_zero 2 s2_ne_zero)
  split_ifs at key ⊢
  · have h2 : φ (2, 0) = 2 := by simp [φ]
    rw [h2] at key
    linear_combination key - s2_mul_self
  · have h0 : φ (0, 0) = 0 := by simp [φ]
    rw [h0] at key
    linear_combination key

theorem F_supp {a b c d e f : IsingAnyonLabel} (h : F a b c d e f ≠ 0) :
    adm a b e = true ∧ adm e c d = true ∧ adm b c f = true ∧ adm a f d = true :=
  support_code a b c d e f fun hG => h (by rw [F, hG]; simp [φ])

theorem F_unit (a c d e f : IsingAnyonLabel) :
    F a one c d e f = if e = a ∧ f = c ∧ adm a c d = true then 1 else 0 := by
  rw [F, unit_code]
  split_ifs
  · simp [φ, s2_ne_zero]
  · simp [φ]

theorem F_z1 {a b c d e f : IsingAnyonLabel} (h : adm a b e = false) : F a b c d e f = 0 :=
  by_contra fun h' => by simp [(F_supp h').1] at h
theorem F_z2 {a b c d e f : IsingAnyonLabel} (h : adm e c d = false) : F a b c d e f = 0 :=
  by_contra fun h' => by simp [(F_supp h').2.1] at h
theorem F_z3 {a b c d e f : IsingAnyonLabel} (h : adm b c f = false) : F a b c d e f = 0 :=
  by_contra fun h' => by simp [(F_supp h').2.2.1] at h
theorem F_z4 {a b c d e f : IsingAnyonLabel} (h : adm a f d = false) : F a b c d e f = 0 :=
  by_contra fun h' => by simp [(F_supp h').2.2.2] at h

theorem adm_one_left (a c : IsingAnyonLabel) : adm one a c = decide (a = c) := by
  revert a c; decide
theorem adm_one_right (a c : IsingAnyonLabel) : adm a one c = decide (a = c) := by
  revert a c; decide

/-- An object, a finite basis whose vectors carry a charge and a flag ⸤genuine⸥. -/
structure Obj : Type 1 where
  /-- The basis. -/
  B : Type
  [fin : Fintype B]
  [dec : DecidableEq B]
  /-- The charge of each basis vector. -/
  ch : B → IsingAnyonLabel
  /-- Whether a basis vector is genuine. -/
  ok : B → Bool

attribute [instance] Obj.fin Obj.dec

/-- A matrix is charge-preserving and supported on genuine vectors. -/
def Supp {X Y : Obj} (M : Matrix X.B Y.B ℂ) : Prop :=
  ∀ x y, M x y ≠ 0 → X.ok x = true ∧ Y.ok y = true ∧ X.ch x = Y.ch y

/-- The morphisms `X ⟶ Y`. -/
def homSub (X Y : Obj) : Submodule ℂ (Matrix X.B Y.B ℂ) where
  carrier := {M | Supp M}
  add_mem' {M N} hM hN x y h := by
    by_cases h1 : M x y = 0
    · exact hN x y fun h2 => h (by simp [h1, h2])
    · exact hM x y h1
  zero_mem' _ _ h := absurd rfl h
  smul_mem' c M hM x y h := hM x y fun h0 => h (by simp [h0])

/-- The projector onto the genuine vectors. -/
def idM (X : Obj) : Matrix X.B X.B ℂ := Matrix.diagonal fun x => if X.ok x then 1 else 0

theorem idM_apply (X : Obj) (x x' : X.B) :
    idM X x x' = if x = x' ∧ X.ok x = true then 1 else 0 := by
  rw [idM, Matrix.diagonal_apply]
  by_cases h : x = x' <;> simp [h]

theorem idM_supp (X : Obj) : Supp (idM X) := fun x y h => by
  rw [idM_apply] at h
  split_ifs at h with hc
  · obtain ⟨rfl, h1⟩ := hc
    exact ⟨h1, h1, rfl⟩
  · exact absurd rfl h

theorem mul_supp {X Y Z : Obj} {M : Matrix X.B Y.B ℂ} {N : Matrix Y.B Z.B ℂ} (hM : Supp M)
    (hN : Supp N) : Supp (M * N) := fun x z h => by
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, -, h3⟩ := hM x y (left_ne_zero_of_mul hy)
  obtain ⟨-, h5, h6⟩ := hN y z (right_ne_zero_of_mul hy)
  exact ⟨h1, h5, h3.trans h6⟩

theorem idM_mul {X Y : Obj} {M : Matrix X.B Y.B ℂ} (hM : Supp M) : idM X * M = M := by
  ext x y
  rw [idM, Matrix.diagonal_mul]
  by_cases h : M x y = 0
  · rw [h, mul_zero]
  · rw [(hM x y h).1, if_pos rfl, one_mul]

theorem mul_idM {X Y : Obj} {M : Matrix X.B Y.B ℂ} (hM : Supp M) : M * idM Y = M := by
  ext x y
  rw [idM, Matrix.mul_diagonal]
  by_cases h : M x y = 0
  · rw [h, zero_mul]
  · rw [(hM x y h).2.1, if_pos rfl, mul_one]

/-- The category of charged matrices. -/
instance : Category.{0} Obj where
  Hom X Y := homSub X Y
  id X := ⟨idM X, idM_supp X⟩
  comp f g := ⟨f.1 * g.1, mul_supp f.2 g.2⟩
  id_comp f := Subtype.ext (idM_mul f.2)
  comp_id f := Subtype.ext (mul_idM f.2)
  assoc f g h := Subtype.ext (Matrix.mul_assoc _ _ _)

theorem comp_val {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 * g.1 := rfl
theorem id_val (X : Obj) : (𝟙 X : X ⟶ X).1 = idM X := rfl

/-- The category is preadditive. -/
instance : Preadditive Obj where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X Y))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.mul_add f.1 g.1 g'.1)

/-- The simple object of charge `a`, one genuine basis vector. -/
abbrev sObj (a : IsingAnyonLabel) : Obj := ⟨Unit, fun _ => a, fun _ => true⟩

/-- The tensor product of objects. -/
abbrev tObj (X Y : Obj) : Obj where
  B := X.B × Y.B × IsingAnyonLabel
  ch p := p.2.2
  ok p := X.ok p.1 && Y.ok p.2.1 && adm (X.ch p.1) (Y.ch p.2.1) p.2.2

/-- The tensor product of matrices. -/
def tM {X X' Y Y' : Obj} (M : Matrix X.B X'.B ℂ) (N : Matrix Y.B Y'.B ℂ) :
    Matrix (tObj X Y).B (tObj X' Y').B ℂ := fun p p' =>
  if p.2.2 = p'.2.2 ∧ adm (X.ch p.1) (Y.ch p.2.1) p.2.2 = true then M p.1 p'.1 * N p.2.1 p'.2.1
  else 0

theorem tM_apply {X X' Y Y' : Obj} (M : Matrix X.B X'.B ℂ) (N : Matrix Y.B Y'.B ℂ) (x : X.B)
    (y : Y.B) (c : IsingAnyonLabel) (x' : X'.B) (y' : Y'.B) (c' : IsingAnyonLabel) :
    tM M N (x, y, c) (x', y', c') =
      if c = c' ∧ adm (X.ch x) (Y.ch y) c = true then M x x' * N y y' else 0 := rfl

theorem tM_supp {X X' Y Y' : Obj} {M : Matrix X.B X'.B ℂ} {N : Matrix Y.B Y'.B ℂ}
    (hM : Supp M) (hN : Supp N) : Supp (tM M N) := by
  rintro ⟨x, y, c⟩ ⟨x', y', c'⟩ h
  rw [tM_apply] at h
  split_ifs at h with hc
  · obtain ⟨h1, h2, h3⟩ := hM x x' (left_ne_zero_of_mul h)
    obtain ⟨h4, h5, h6⟩ := hN y y' (right_ne_zero_of_mul h)
    obtain ⟨rfl, h7⟩ := hc
    refine ⟨?_, ?_, rfl⟩
    · simp [h1, h4, h7]
    · simp [h2, h5, ← h3, ← h6, h7]
  · exact absurd rfl h

/-- The associator matrix, Kitaev's `F`-move on the fusion channel. -/
def aM (X Y Z : Obj) : Matrix (tObj (tObj X Y) Z).B (tObj X (tObj Y Z)).B ℂ := fun s t =>
  if s.1.1 = t.1 ∧ s.1.2.1 = t.2.1.1 ∧ s.2.1 = t.2.1.2.1 ∧ s.2.2 = t.2.2 ∧
      (X.ok s.1.1 && Y.ok s.1.2.1 && Z.ok s.2.1) = true then
    F (X.ch s.1.1) (Y.ch s.1.2.1) (Z.ch s.2.1) s.2.2 s.1.2.2 t.2.1.2.2
  else 0

theorem aM_apply (X Y Z : Obj) (x : X.B) (y : Y.B) (e : IsingAnyonLabel) (z : Z.B)
    (d : IsingAnyonLabel) (x' : X.B) (y' : Y.B) (z' : Z.B) (f d' : IsingAnyonLabel) :
    aM X Y Z ((x, y, e), z, d) (x', (y', z', f), d') =
      if x = x' ∧ y = y' ∧ z = z' ∧ d = d' ∧ (X.ok x && Y.ok y && Z.ok z) = true then
        F (X.ch x) (Y.ch y) (Z.ch z) d e f
      else 0 := rfl

theorem aM_supp (X Y Z : Obj) : Supp (aM X Y Z) := by
  rintro ⟨⟨x, y, e⟩, z, d⟩ ⟨x', ⟨y', z', f⟩, d'⟩ h
  rw [aM_apply] at h
  split_ifs at h with hc
  · obtain ⟨rfl, rfl, rfl, rfl, hok⟩ := hc
    obtain ⟨h1, h2, h3, h4⟩ := F_supp h
    simp only [Bool.and_eq_true] at hok
    refine ⟨?_, ?_, rfl⟩ <;> simp [hok, h1, h2, h3, h4]
  · exact absurd rfl h

theorem aMt_supp (X Y Z : Obj) : Supp (aM X Y Z).transpose := fun x y h => by
  obtain ⟨h1, h2, h3⟩ := aM_supp X Y Z y x h
  exact ⟨h2, h1, h3.symm⟩

/-- The unit object. -/
abbrev uObj : Obj := sObj one

/-- The left unitor matrix. -/
def lM (X : Obj) : Matrix (tObj uObj X).B X.B ℂ := fun p x =>
  if p.2.1 = x ∧ p.2.2 = X.ch x ∧ X.ok x = true then 1 else 0

/-- The right unitor matrix. -/
def rM (X : Obj) : Matrix (tObj X uObj).B X.B ℂ := fun p x =>
  if p.1 = x ∧ p.2.2 = X.ch x ∧ X.ok x = true then 1 else 0

theorem lM_supp (X : Obj) : Supp (lM X) := by
  rintro ⟨u, x, c⟩ x' h
  unfold lM at h
  split_ifs at h with hc
  · obtain ⟨h0, h2, h1⟩ := hc
    dsimp only at h0 h2 h1 ⊢
    subst h0
    exact ⟨by simp [sObj, h1, h2, adm_one_left], h1, h2⟩
  · exact absurd rfl h

theorem rM_supp (X : Obj) : Supp (rM X) := by
  rintro ⟨x, u, c⟩ x' h
  unfold rM at h
  split_ifs at h with hc
  · obtain ⟨h0, h2, h1⟩ := hc
    dsimp only at h0 h2 h1 ⊢
    subst h0
    exact ⟨by simp [sObj, h1, h2, adm_one_right], h1, h2⟩
  · exact absurd rfl h

theorem transpose_supp {X Y : Obj} {M : Matrix X.B Y.B ℂ} (hM : Supp M) :
    Supp M.transpose := fun x y h => by
  obtain ⟨h1, h2, h3⟩ := hM y x h
  exact ⟨h2, h1, h3.symm⟩

section Actions

variable {X X' Y Y' Z : Obj}

theorem sum_tM_row (M : Matrix X.B X'.B ℂ) (N : Matrix Y.B Y'.B ℂ) (x : X.B) (y : Y.B)
    (c : IsingAnyonLabel) (v : (tObj X' Y').B → ℂ) :
    ∑ u, tM M N (x, y, c) u * v u =
      if adm (X.ch x) (Y.ch y) c = true then ∑ x', ∑ y', M x x' * N y y' * v (x', y', c)
      else 0 := by
  simp only [Fintype.sum_prod_type]
  split_ifs with h
  · refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [Fintype.sum_eq_single c]
    · rw [tM_apply, if_pos ⟨rfl, h⟩]
    · intro c' hc'
      rw [tM_apply, if_neg fun h' => hc' h'.1.symm, zero_mul]
  · refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ =>
      Finset.sum_eq_zero fun c' _ => ?_
    rw [tM_apply, if_neg fun h' => h h'.2, zero_mul]

theorem sum_tM_col (M : Matrix X.B X'.B ℂ) (N : Matrix Y.B Y'.B ℂ) (x' : X'.B) (y' : Y'.B)
    (c : IsingAnyonLabel) (v : (tObj X Y).B → ℂ) :
    ∑ u, v u * tM M N u (x', y', c) =
      ∑ x, ∑ y, v (x, y, c) *
        (if adm (X.ch x) (Y.ch y) c = true then M x x' * N y y' else 0) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single c]
  · rw [tM_apply]
    simp
  · intro c' hc'
    rw [tM_apply, if_neg fun h' => hc' h'.1, mul_zero]

theorem sum_aM_row (x : X.B) (y : Y.B) (e : IsingAnyonLabel) (z : Z.B) (d : IsingAnyonLabel)
    (v : (tObj X (tObj Y Z)).B → ℂ) :
    ∑ u, aM X Y Z ((x, y, e), z, d) u * v u =
      if (X.ok x && Y.ok y && Z.ok z) = true then
        ∑ f, F (X.ch x) (Y.ch y) (Z.ch z) d e f * v (x, (y, z, f), d)
      else 0 := by
  simp only [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x, Fintype.sum_eq_single y, Fintype.sum_eq_single z]
  · split_ifs with h
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fintype.sum_eq_single d]
      · rw [aM_apply, if_pos ⟨rfl, rfl, rfl, rfl, h⟩]
      · intro d' hd'
        rw [aM_apply, if_neg fun h' => hd' h'.2.2.2.1.symm, zero_mul]
    · refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun d' _ => ?_
      rw [aM_apply, if_neg fun h' => h h'.2.2.2.2, zero_mul]
  all_goals
    intro w hw
    refine Finset.sum_eq_zero fun _ _ => ?_
    try refine Finset.sum_eq_zero fun _ _ => ?_
    try refine Finset.sum_eq_zero fun _ _ => ?_
    try refine Finset.sum_eq_zero fun _ _ => ?_
    rw [aM_apply, if_neg (by tauto), zero_mul]

theorem sum_aM_col (x : X.B) (y : Y.B) (z : Z.B) (f d : IsingAnyonLabel)
    (v : (tObj (tObj X Y) Z).B → ℂ) :
    ∑ u, v u * aM X Y Z u (x, (y, z, f), d) =
      if (X.ok x && Y.ok y && Z.ok z) = true then
        ∑ e, v ((x, y, e), z, d) * F (X.ch x) (Y.ch y) (Z.ch z) d e f
      else 0 := by
  simp only [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x]
  · rw [Fintype.sum_eq_single y]
    · split_ifs with h
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_eq_single z]
        · rw [Fintype.sum_eq_single d]
          · rw [aM_apply, if_pos ⟨rfl, rfl, rfl, rfl, h⟩]
          · intro d' hd'
            rw [aM_apply, if_neg fun h' => hd' h'.2.2.2.1, mul_zero]
        · intro z' hz'
          refine Finset.sum_eq_zero fun _ _ => ?_
          rw [aM_apply, if_neg fun h' => hz' h'.2.2.1, mul_zero]
      · refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun z' _ =>
          Finset.sum_eq_zero fun d' _ => ?_
        rw [aM_apply, if_neg _, mul_zero]
        rintro ⟨-, -, rfl, -, h'⟩
        exact h h'
    · intro y' hy'
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => ?_
      rw [aM_apply, if_neg fun h' => hy' h'.2.1, mul_zero]
  · intro x' hx'
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    rw [aM_apply, if_neg fun h' => hx' h'.1, mul_zero]

end Actions

theorem tM_idM (X Y : Obj) : tM (idM X) (idM Y) = idM (tObj X Y) := by
  ext ⟨x, y, c⟩ ⟨x', y', c'⟩
  rw [tM_apply, idM_apply, idM_apply, idM_apply]
  by_cases hx : x = x'; swap; · simp [hx]
  subst hx
  by_cases hy : y = y'; swap; · simp [hy]
  subst hy
  by_cases hc : c = c'; swap; · simp [hc]
  subst hc
  rcases h1 : X.ok x <;> rcases h2 : Y.ok y <;> rcases h3 : adm (X.ch x) (Y.ch y) c <;>
    simp [h1, h2, h3]

theorem tM_mul {X X' X'' Y Y' Y'' : Obj} {M : Matrix X.B X'.B ℂ} {N : Matrix Y.B Y'.B ℂ}
    {M' : Matrix X'.B X''.B ℂ} {N' : Matrix Y'.B Y''.B ℂ} (hM : Supp M) (hN : Supp N) :
    tM M N * tM M' N' = tM (M * M') (N * N') := by
  ext ⟨x, y, c⟩ ⟨x'', y'', c''⟩
  rw [Matrix.mul_apply, sum_tM_row, tM_apply]
  by_cases ha : adm (X.ch x) (Y.ch y) c = true
  · rw [if_pos ha]
    by_cases hc : c = c''
    · rw [if_pos ⟨hc, ha⟩, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
      rw [tM_apply]
      by_cases h1 : M x x' = 0
      · simp [h1]
      by_cases h2 : N y y' = 0
      · simp [h2]
      rw [← (hM x x' h1).2.2, ← (hN y y' h2).2.2, if_pos ⟨hc, ha⟩]
      ring
    · rw [if_neg fun h => hc h.1]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
      rw [tM_apply, if_neg fun h => hc h.1, mul_zero]
  · rw [if_neg ha, if_neg fun h => ha h.2]

theorem aM_mul_aMt (X Y Z : Obj) : aM X Y Z * (aM X Y Z).transpose = idM _ := by
  ext ⟨⟨x, y, e⟩, z, d⟩ ⟨⟨x', y', e'⟩, z', d'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_aM_row]
  by_cases h : x' = x ∧ y' = y ∧ z' = z ∧ d' = d
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    by_cases hok : (X.ok x' && Y.ok y' && Z.ok z') = true
    · rw [if_pos hok]
      rw [Finset.sum_congr rfl fun f _ => by rw [aM_apply, if_pos ⟨rfl, rfl, rfl, rfl, hok⟩],
        F_orth_row, idM_apply]
      simp only [Bool.and_eq_true] at hok
      simp [hok]
    · rw [if_neg hok, idM_apply, if_neg]
      simp only [Bool.and_eq_true] at hok ⊢
      tauto
  · conv_rhs => rw [idM_apply, if_neg (by simp only [Prod.mk.injEq]; tauto)]
    split_ifs
    · refine Finset.sum_eq_zero fun f _ => ?_
      rw [aM_apply, if_neg (by tauto), mul_zero]
    · rfl

theorem aMt_mul_aM (X Y Z : Obj) : (aM X Y Z).transpose * aM X Y Z = idM _ := by
  ext ⟨x, ⟨y, z, f⟩, d⟩ ⟨x', ⟨y', z', f'⟩, d'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_aM_col]
  by_cases h : x' = x ∧ y' = y ∧ z' = z ∧ d' = d
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    by_cases hok : (X.ok x' && Y.ok y' && Z.ok z') = true
    · rw [if_pos hok]
      rw [Finset.sum_congr rfl fun e _ => by rw [aM_apply, if_pos ⟨rfl, rfl, rfl, rfl, hok⟩],
        F_orth_col, idM_apply]
      simp only [Bool.and_eq_true] at hok
      simp [hok]
    · rw [if_neg hok, idM_apply, if_neg]
      simp only [Bool.and_eq_true] at hok ⊢
      tauto
  · conv_rhs => rw [idM_apply, if_neg (by simp only [Prod.mk.injEq]; tauto)]
    split_ifs
    · refine Finset.sum_eq_zero fun e _ => ?_
      rw [aM_apply, if_neg (by tauto), zero_mul]
    · rfl

theorem lMt_mul_lM (X : Obj) : (lM X).transpose * lM X = idM X := by
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((), x, X.ch x)]
  · simp only [Matrix.transpose_apply, lM, idM_apply]
    by_cases h : x = x'
    · subst h
      by_cases hok : X.ok x = true <;> simp [hok]
    · simp [h]
  · rintro ⟨u, y, c⟩ hp
    simp only [Matrix.transpose_apply, lM]
    rw [if_neg, zero_mul]
    rintro ⟨rfl, rfl, -⟩
    exact hp rfl

theorem lM_mul_lMt (X : Obj) : lM X * (lM X).transpose = idM _ := by
  ext ⟨u, x, c⟩ ⟨u', x', c'⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single x]
  · simp only [Matrix.transpose_apply, lM, idM_apply, Prod.mk.injEq, tObj, adm_one_left]
    by_cases h : x' = x
    · subst h
      by_cases hc : c = X.ch x'
      · subst hc
        by_cases hc' : c' = X.ch x'
        · subst hc'
          by_cases hok : X.ok x' = true <;> simp [hok]
        · simp [hc', Ne.symm hc']
      · simp [hc, Ne.symm hc]
    · simp [h, Ne.symm h]
  · intro y hy
    simp only [lM]
    rw [if_neg (fun h => hy h.1.symm), zero_mul]

theorem rMt_mul_rM (X : Obj) : (rM X).transpose * rM X = idM X := by
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_eq_single (x, (), X.ch x)]
  · simp only [Matrix.transpose_apply, rM, idM_apply]
    by_cases h : x = x'
    · subst h
      by_cases hok : X.ok x = true <;> simp [hok]
    · simp [h]
  · rintro ⟨y, u, c⟩ hp
    simp only [Matrix.transpose_apply, rM]
    rw [if_neg, zero_mul]
    rintro ⟨rfl, rfl, -⟩
    exact hp rfl

theorem rM_mul_rMt (X : Obj) : rM X * (rM X).transpose = idM _ := by
  ext ⟨x, u, c⟩ ⟨x', u', c'⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single x]
  · simp only [Matrix.transpose_apply, rM, idM_apply, Prod.mk.injEq, tObj, adm_one_right]
    by_cases h : x' = x
    · subst h
      by_cases hc : c = X.ch x'
      · subst hc
        by_cases hc' : c' = X.ch x'
        · subst hc'
          by_cases hok : X.ok x' = true <;> simp [hok]
        · simp [hc', Ne.symm hc']
      · simp [hc, Ne.symm hc]
    · simp [h, Ne.symm h]
  · intro y hy
    simp only [rM]
    rw [if_neg (fun h => hy h.1.symm), zero_mul]

theorem aM_nat {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Obj} {f₁ : Matrix X₁.B Y₁.B ℂ} {f₂ : Matrix X₂.B Y₂.B ℂ}
    {f₃ : Matrix X₃.B Y₃.B ℂ} (h₁ : Supp f₁) (h₂ : Supp f₂) (h₃ : Supp f₃) :
    tM (tM f₁ f₂) f₃ * aM Y₁ Y₂ Y₃ = aM X₁ X₂ X₃ * tM f₁ (tM f₂ f₃) := by
  ext ⟨⟨x, y, e⟩, z, d⟩ ⟨x', ⟨y', z', g⟩, d'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_aM_col, sum_aM_row]
  rw [Fintype.sum_eq_single e (fun e' he' => by simp [tM, Ne.symm he']),
    Fintype.sum_eq_single g (fun f hf => by simp [tM, hf])]
  by_cases hf1 : f₁ x x' = 0
  · simp [tM, hf1]
  by_cases hf2 : f₂ y y' = 0
  · simp [tM, hf2]
  by_cases hf3 : f₃ z z' = 0
  · simp [tM, hf3]
  obtain ⟨ox, ox', cx⟩ := h₁ x x' hf1
  obtain ⟨oy, oy', cy⟩ := h₂ y y' hf2
  obtain ⟨oz, oz', cz⟩ := h₃ z z' hf3
  by_cases hd : d = d'
  swap
  · simp [tM, hd]
  subst hd
  simp only [tM, ← cx, ← cy, ← cz, ox, oy, oz, ox', oy', oz', Bool.and_self,
    if_true, true_and]
  by_cases hF : F (X₁.ch x) (X₂.ch y) (X₃.ch z) d e g = 0
  · simp [hF]
  obtain ⟨a1, a2, a3, a4⟩ := F_supp hF
  simp only [a1, a2, a3, a4, if_true]
  ring

theorem lM_nat {X Y : Obj} {f : Matrix X.B Y.B ℂ} (hf : Supp f) :
    tM (idM uObj) f * lM Y = lM X * f := by
  ext ⟨u, x, c⟩ y
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_tM_row]
  rw [Fintype.sum_eq_single x (fun x' hx' => by simp [lM, Ne.symm hx'])]
  simp only [Fintype.sum_unique, idM_apply]
  rw [Fintype.sum_eq_single y (fun y' hy' => by simp [lM, hy'])]
  by_cases h : f x y = 0
  · simp [h]
  obtain ⟨o, o', cc⟩ := hf x y h
  simp only [lM, adm_one_left, o, o', ← cc]
  by_cases hc : c = X.ch x
  · subst hc
    simp
  · simp [hc, Ne.symm hc]

theorem rM_nat {X Y : Obj} {f : Matrix X.B Y.B ℂ} (hf : Supp f) :
    tM f (idM uObj) * rM Y = rM X * f := by
  ext ⟨x, u, c⟩ y
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_tM_row]
  rw [Fintype.sum_eq_single x (fun x' hx' => by simp [rM, Ne.symm hx'])]
  simp only [Fintype.sum_unique, idM_apply]
  rw [Fintype.sum_eq_single y (fun y' hy' => by simp [rM, hy'])]
  by_cases h : f x y = 0
  · simp [h]
  obtain ⟨o, o', cc⟩ := hf x y h
  simp only [rM, adm_one_right, o, o', ← cc]
  by_cases hc : c = X.ch x
  · subst hc
    simp
  · simp [hc, Ne.symm hc]

theorem triangle_M (X Y : Obj) : aM X uObj Y * tM (idM X) (lM Y) = tM (rM X) (idM Y) := by
  ext ⟨⟨x, u, e⟩, y, d⟩ ⟨x', y', d'⟩
  rw [Matrix.mul_apply, sum_aM_row]
  simp only [F_unit]
  rw [Fintype.sum_eq_single (Y.ch y) (fun f hf => by simp [hf])]
  by_cases hx : x = x'
  swap
  · simp [tM, idM_apply, rM, hx]
  subst hx
  by_cases hy : y = y'
  swap
  · simp [tM, idM_apply, lM, hy]
  subst hy
  by_cases hd : d = d'
  swap
  · simp [tM, hd]
  subst hd
  by_cases he : e = X.ch x
  swap
  · simp [tM, rM, he]
  subst he
  rcases h1 : X.ok x <;> rcases h2 : Y.ok y <;> rcases h3 : adm (X.ch x) (Y.ch y) d <;>
    simp [tM, idM_apply, lM, rM, h1, h2, h3]

theorem sum_tM_id_row {X X' Z : Obj} (M : Matrix X.B X'.B ℂ) (x : X.B) (z : Z.B)
    (c : IsingAnyonLabel) (v : (tObj X' Z).B → ℂ) :
    ∑ u, tM M (idM Z) (x, z, c) u * v u =
      if adm (X.ch x) (Z.ch z) c = true ∧ Z.ok z = true then ∑ x', M x x' * v (x', z, c)
      else 0 := by
  rw [sum_tM_row]
  by_cases ha : adm (X.ch x) (Z.ch z) c = true
  · rw [if_pos ha]
    by_cases hz : Z.ok z = true
    · rw [if_pos ⟨ha, hz⟩]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Fintype.sum_eq_single z (fun z' hz' => by simp [idM_apply, Ne.symm hz'])]
      simp [idM_apply, hz]
    · rw [if_neg fun h => hz h.2]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun z' _ => ?_
      simp only [idM_apply]
      rw [if_neg (by rintro ⟨rfl, h⟩; exact hz h)]
      simp
  · rw [if_neg ha, if_neg fun h => ha h.1]

theorem tM_id_apply {W U U' : Obj} (N : Matrix U.B U'.B ℂ) (w : W.B) (u : U.B)
    (t : IsingAnyonLabel) (w' : W.B) (u' : U'.B) (t' : IsingAnyonLabel) :
    tM (idM W) N (w, u, t) (w', u', t') =
      if t = t' ∧ adm (W.ch w) (U.ch u) t = true ∧ w = w' ∧ W.ok w = true then N u u' else 0 := by
  rw [tM_apply, idM_apply]
  by_cases h1 : t = t'
  swap
  · simp [h1]
  subst h1
  by_cases h2 : w = w'
  swap
  · simp [h2]
  subst h2
  by_cases h3 : adm (W.ch w) (U.ch u) t = true <;> by_cases h4 : W.ok w = true <;> simp [h3, h4]

theorem pentagon_M (W X Y Z : Obj) :
    tM (aM W X Y) (idM Z) * aM W (tObj X Y) Z * tM (idM W) (aM X Y Z) =
      aM (tObj W X) Y Z * aM W X (tObj Y Z) := by
  ext ⟨⟨⟨w, x, p⟩, y, q⟩, z, t⟩ ⟨w', ⟨x', ⟨y', z', r⟩, s⟩, t'⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_tM_id_row, Matrix.mul_apply, sum_aM_row]
  rw [Finset.sum_congr rfl fun g _ => by rw [Matrix.mul_apply, sum_aM_row]]
  conv_rhs => rw [sum_aM_row]
  simp only [tM, idM_apply, aM]
  by_cases hw : w = w'
  swap
  · simp [hw]
  subst hw
  by_cases hx : x = x'
  swap
  · simp [hx]
  subst hx
  by_cases hy : y = y'
  swap
  · simp [hy]
  subst hy
  by_cases hz : z = z'
  swap
  · simp [hz]
  subst hz
  by_cases ht : t = t'
  swap
  · simp [ht]
  subst ht
  rcases h1 : W.ok w <;> rcases h2 : X.ok x <;> rcases h3 : Y.ok y <;> rcases h4 : Z.ok z <;>
    simp only [h1, h2, h3, h4, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
      Bool.false_eq_true, and_false, false_and, if_false, and_true, true_and]
  all_goals try simp
  calc _ = ∑ g, F (W.ch w) (X.ch x) (Y.ch y) q p g *
        (F (W.ch w) g (Z.ch z) t q s * F (X.ch x) (Y.ch y) (Z.ch z) s g r) := by
        split_ifs with hq
        · refine Finset.sum_congr rfl fun g _ => ?_
          rw [Fintype.sum_eq_single s (fun s' hs' => by simp [hs'])]
          simp only [if_true]
          split_ifs with hg ha
          · rfl
          · rw [F_z4 (b := g) (c := Z.ch z) (e := q) (by simpa using ha)]
            simp
          · rw [F_z3 (by simpa using hg)]
            simp
        · symm
          refine Finset.sum_eq_zero fun g _ => ?_
          rw [F_z2 (a := W.ch w) (b := g) (f := s) (by simpa using hq)]
          simp
    _ = F p (Y.ch y) (Z.ch z) t q r * F (W.ch w) (X.ch x) r t p s := F_pent _ _ _ _ _ _ _ _ _
    _ = _ := by
        rw [Fintype.sum_eq_single r (fun f hf => by simp [hf])]
        simp only [true_and]
        split_ifs with hp hr
        · rfl
        · rw [F_z3 (by simpa using hr)]
          simp
        · rw [F_z1 (a := W.ch w) (by simpa using hp)]
          simp

/-- The tensor product of morphisms. -/
def tH {X X' Y Y' : Obj} (f : X ⟶ X') (g : Y ⟶ Y') : tObj X Y ⟶ tObj X' Y' :=
  ⟨tM f.1 g.1, tM_supp f.2 g.2⟩

/-- The associator, Kitaev's `F`-move. -/
def assocIso (X Y Z : Obj) : tObj (tObj X Y) Z ≅ tObj X (tObj Y Z) where
  hom := ⟨aM X Y Z, aM_supp X Y Z⟩
  inv := ⟨(aM X Y Z).transpose, aMt_supp X Y Z⟩
  hom_inv_id := Subtype.ext (aM_mul_aMt X Y Z)
  inv_hom_id := Subtype.ext (aMt_mul_aM X Y Z)

/-- The left unitor. -/
def lIso (X : Obj) : tObj uObj X ≅ X where
  hom := ⟨lM X, lM_supp X⟩
  inv := ⟨(lM X).transpose, transpose_supp (lM_supp X)⟩
  hom_inv_id := Subtype.ext (lM_mul_lMt X)
  inv_hom_id := Subtype.ext (lMt_mul_lM X)

/-- The right unitor. -/
def rIso (X : Obj) : tObj X uObj ≅ X where
  hom := ⟨rM X, rM_supp X⟩
  inv := ⟨(rM X).transpose, transpose_supp (rM_supp X)⟩
  hom_inv_id := Subtype.ext (rM_mul_rMt X)
  inv_hom_id := Subtype.ext (rMt_mul_rM X)

/-- The monoidal data of the skeletal Ising category. -/
instance : MonoidalCategoryStruct Obj where
  tensorObj := tObj
  whiskerLeft X _ _ g := tH (𝟙 X) g
  whiskerRight f Y := tH f (𝟙 Y)
  tensorHom := tH
  tensorUnit := uObj
  associator := assocIso
  leftUnitor := lIso
  rightUnitor := rIso

/-- The skeletal Ising category is monoidal (pentagon from Kitaev's `F`-symbols). -/
instance : MonoidalCategory Obj :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => Subtype.ext (tM_idM X Y))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ _ _ => Subtype.ext (tM_mul f₁.2 f₂.2))
    (associator_naturality := fun f₁ f₂ f₃ => Subtype.ext (aM_nat f₁.2 f₂.2 f₃.2))
    (leftUnitor_naturality := fun f => Subtype.ext (lM_nat f.2))
    (rightUnitor_naturality := fun f => Subtype.ext (rM_nat f.2))
    (pentagon := fun W X Y Z =>
      Subtype.ext ((Matrix.mul_assoc _ _ _).symm.trans (pentagon_M W X Y Z)))
    (triangle := fun X Y => Subtype.ext (triangle_M X Y))

theorem zero_val {X Y : Obj} : (0 : X ⟶ Y).1 = 0 := rfl

theorem hom_ext' {X Y : Obj} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- The charge object `sObj a` is simple. -/
instance simple_sObj (a : IsingAnyonLabel) : Simple (sObj a) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ hf
      subst hf
      have h2 := IsIso.inv_hom_id (0 : Y ⟶ sObj a)
      rw [Limits.comp_zero] at h2
      have := congrArg (fun k : sObj a ⟶ sObj a => k.1 () ()) h2
      simp [zero_val, id_val, idM_apply] at this
    · intro hf
      obtain ⟨y0, hy0⟩ : ∃ y0, f.1 y0 () ≠ 0 := by
        by_contra hc
        simp only [ne_eq, not_exists, not_not] at hc
        exact hf (hom_ext' (Matrix.ext fun y u => by rw [hc y]; rfl))
      obtain ⟨ok0, -, ch0⟩ := f.2 y0 () hy0
      let g : sObj a ⟶ Y := ⟨fun _ y => if y = y0 then (f.1 y0 ())⁻¹ else 0, fun u y h => by
        by_cases hy : y = y0
        · subst hy
          exact ⟨rfl, ok0, ch0.symm⟩
        · simp [hy] at h⟩
      have hgf : g ≫ f = 𝟙 _ := hom_ext' (Matrix.ext fun u u' => by
        rw [comp_val, Matrix.mul_apply, Fintype.sum_eq_single y0 (fun y hy => by simp [g, hy]),
          id_val, idM_apply]
        simp [g, hy0])
      have hfg : f ≫ g = 𝟙 _ := by
        rw [← cancel_mono f, Category.assoc, hgf, Category.comp_id, Category.id_comp]
      exact ⟨g, hfg, hgf⟩

/-- The inclusion of a genuine basis vector `x` of `X`. -/
def incl {X : Obj} (x : X.B) (hx : X.ok x = true) : sObj (X.ch x) ⟶ X :=
  ⟨fun _ x' => if x' = x then 1 else 0, fun _ x' h => by
    by_cases h' : x' = x
    · subst h'
      exact ⟨rfl, hx, rfl⟩
    · simp [h'] at h⟩

instance {X : Obj} (x : X.B) (hx : X.ok x = true) : Mono (incl x hx) :=
  ⟨fun {Z} h₁ h₂ he => hom_ext' (Matrix.ext fun z u => by
    have := congrArg (fun k : Z ⟶ X => k.1 z x) he
    simp only [comp_val, Matrix.mul_apply, Fintype.sum_unique] at this
    simpa [incl] using this)⟩

theorem exists_iso_sObj (X : Obj) [Simple X] : ∃ a, Nonempty (X ≅ sObj a) := by
  obtain ⟨x, hx⟩ : ∃ x, X.ok x = true := by
    by_contra hc
    simp only [not_exists, Bool.not_eq_true] at hc
    exact id_nonzero X
      (hom_ext' (Matrix.ext fun x x' => by simp [id_val, idM_apply, hc, zero_val]))
  have : IsIso (incl x hx) := (Simple.mono_isIso_iff_nonzero (incl x hx)).2 fun h0 => by
    have := congrArg (fun k : sObj (X.ch x) ⟶ X => k.1 () x) h0
    simp [incl, zero_val] at this
  exact ⟨X.ch x, ⟨(asIso (incl x hx)).symm⟩⟩

theorem eq_of_iso_sObj {a b : IsingAnyonLabel} (e : sObj a ≅ sObj b) : a = b := by
  by_contra hab
  have h0 : e.hom = 0 := hom_ext' (Matrix.ext fun u u' => by
    by_contra h
    exact hab (e.hom.2 u u' h).2.2)
  have := e.hom_inv_id
  rw [h0, Limits.zero_comp] at this
  have := congrArg (fun k : sObj a ⟶ sObj a => k.1 () ()) this
  simp [zero_val, id_val, idM_apply] at this

/-- The skeletal Ising category is `ℂ`-linear. -/
instance : Linear ℂ Obj where
  homModule X Y := inferInstanceAs (Module ℂ (homSub X Y))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.smul_mul r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.mul_smul f.1 r g.1)

theorem fusionMult_eq (a b c : IsingAnyonLabel) :
    fusionMult a b c = if adm a b c = true then 1 else 0 := by
  revert a b c
  decide

/-- A splitting vector of `V_c^{ab}`, `N_{ab}^c = 1`, is its single coefficient. -/
def coeffEquiv (a b c : IsingAnyonLabel) (h : adm a b c = true) :
    (sObj c ⟶ tObj (sObj a) (sObj b)) ≃ₗ[ℂ] ℂ where
  toFun f := f.1 () ((), (), c)
  invFun z := ⟨fun _ p => if p = ((), (), c) then z else 0, fun _ p hp => by
    by_cases hp' : p = ((), (), c)
    · subst hp'
      exact ⟨rfl, by simp [h], rfl⟩
    · simp [hp'] at hp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := hom_ext' (Matrix.ext fun u p => by
    obtain ⟨⟨⟩, ⟨⟩, c'⟩ := p
    by_cases hc : c' = c
    · subst hc
      simp
    · show (if ((), (), c') = ((), (), c) then f.1 () ((), (), c) else 0) = f.1 u ((), (), c')
      rw [if_neg (by simp [hc])]
      by_contra h0
      exact hc (f.2 _ _ (Ne.symm h0)).2.2.symm)
  right_inv z := by simp

theorem finrank_hom (a b c : IsingAnyonLabel) :
    Module.finrank ℂ (sObj c ⟶ tObj (sObj a) (sObj b)) = fusionMult a b c := by
  rw [fusionMult_eq]
  split_ifs with h
  · rw [(coeffEquiv a b c h).finrank_eq, Module.finrank_self]
  · have : Subsingleton (sObj c ⟶ tObj (sObj a) (sObj b)) := by
      refine subsingleton_of_forall_eq 0 fun f => hom_ext' (Matrix.ext fun u p => ?_)
      by_contra h0
      obtain ⟨-, h1, rfl⟩ := f.2 u p h0
      simp only [Bool.and_eq_true] at h1
      exact h h1.2
    exact Module.finrank_zero_of_subsingleton

end IsingModel

/-- The fusion rules of the Ising model are those of a monoidal category: the skeletal Ising
category, whose associators are given by the `F`-symbols of Kitaev, Eq. (74)-(81). -/
theorem realisesFusionRules_sObj :
    TensorCat.RealisesFusionRules ℂ fusionMult IsingModel.sObj :=
  ⟨⟨Iso.refl _⟩, IsingModel.simple_sObj, fun _ _ ⟨e⟩ => IsingModel.eq_of_iso_sObj e,
    fun X _ => IsingModel.exists_iso_sObj X, IsingModel.finrank_hom⟩

/-- The label `m = (0, 1)`. -/
abbrev mL : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)

/-- The sign character is injective. -/
theorem sgn_eq_sgn_iff (a b : ZMod 2) : sgn a = sgn b ↔ a = b := by
  have hne : (1 : Circle) ≠ -1 := fun h => by
    have h1 := congrArg ((↑) : Circle → ℂ) h
    rw [Circle.coe_neg, Circle.coe_one] at h1
    norm_num at h1
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with rfl | rfl <;>
    simp (config := { decide := true }) only [sgn, ↓reduceIte, hne, hne.symm]

/-- Test (the category, declared difference from the print): in `SixteenfoldCategory (-1)`
reassociating `e e ε` gives `-1`, a relation that Table 2 does not list.
Catalogue: qt-con-sixteenfold-way-trivial-vs-nontrivial-associator-on-the-0-mo. -/
theorem sixteenfold_assoc_e_e_eps :
    Subtype.val (α_ (⟨eL⟩ : SixteenfoldCategory (-1)) ⟨eL⟩ ⟨εL⟩).hom = -1 := by
  show ((sixteenfoldCocycle (-1) eL eL εL : Circle) : ℂ) = -1
  rw [show sixteenfoldCocycle (-1) eL eL εL = -1 by
      unfold sixteenfoldCocycle; exact if_pos (by decide), Circle.coe_neg, Circle.coe_one]

end CategoryTheory.FusionAnyonIsingSanity

namespace ComplementaryLemmas.IsingFusion

open CategoryTheory MonoidalCategory IsingAnyonLabel FusionAnyonIsingSanity

/-- The labels with their fusion rules are the Ising anyons of `Anyon.Ising`. -/
theorem exists_equiv_ising : ∃ e : IsingAnyonLabel ≃ Anyon.Ising, ∀ a b c,
    fusionMult a b c = if Anyon.Ising.fusion (e a) (e b) (e c) then 1 else 0 :=
  ⟨⟨fun a => a.rec .one .ε .σ, fun a => a.rec one eps sigma, by decide, by decide⟩, by decide⟩

/-- No category of a group has the fusion rules of the Ising model, such as that of `ℤ/3`, which
has three simple objects: there the product of two simple objects is simple, while
`σ × σ = 1 + ε`. -/
theorem not_realisesFusionRules_twistedGroupCategory {M : Type} [Group M] {ω : M → M → M → Circle}
    [Fact (∀ x y z w : M,
      ω (x * y) z w * ω x y (z * w) = ω x y z * ω x (y * z) w * ω y z w)]
    (X : IsingAnyonLabel → TwistedGroupCategory M ω) :
    ¬ TensorCat.RealisesFusionRules ℂ fusionMult X := by
  rintro ⟨_, _, hX, _, h⟩
  have key (c : IsingAnyonLabel) (hc : fusionMult sigma sigma c = 1) :
      (X c).label = (X sigma ⊗ X sigma).label := by
    have := Module.nontrivial_of_finrank_pos (R := ℂ) (M := X c ⟶ X sigma ⊗ X sigma)
      (one_pos.trans_eq ((h sigma sigma c).trans hc).symm)
    obtain ⟨f, hf⟩ := exists_ne (0 : X c ⟶ X sigma ⊗ X sigma)
    exact f.2 fun h => hf (Subtype.ext h)
  cases hX one eps ⟨isoOfEq ((key one rfl).trans (key eps rfl).symm)⟩

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [Linear ℂ C]

/-- A relabelling of the Ising particles that respects the fusion rules is trivial. -/
theorem eq_of_fusionMult_eq : ∀ x y z : IsingAnyonLabel,
    (∀ a b c, fusionMult (a.rec x y z) (b.rec x y z) (c.rec x y z) = fusionMult a b c) →
      x = one ∧ y = eps ∧ z = sigma := by
  decide

/-- The fusion rules tell the three particles apart: a category determines, up to isomorphism,
which object is the vacuum, which the fermion and which the vortex. -/
theorem nonempty_iso {X Y : IsingAnyonLabel → C}
    (hX : TensorCat.RealisesFusionRules ℂ fusionMult X)
    (hY : TensorCat.RealisesFusionRules ℂ fusionMult Y) (a : IsingAnyonLabel) :
    Nonempty (X a ≅ Y a) := by
  obtain ⟨_, hX, _, _, h₁⟩ := hX
  obtain ⟨_, _, _, hY, h₂⟩ := hY
  choose f hf using fun a => hY (X a) (hX a)
  have h := eq_of_fusionMult_eq (f one) (f eps) (f sigma) fun a b c => by
    have e (a : IsingAnyonLabel) : a.rec (f one) (f eps) (f sigma) = f a := by cases a <;> rfl
    rw [e, e, e, ← h₂, ← h₁]
    exact (Linear.homCongr ℂ (hf c).some ((hf a).some ⊗ᵢ (hf b).some)).symm.finrank_eq
  have e : f a = a := by cases a; exacts [h.1, h.2.1, h.2.2]
  simpa only [e] using hf a

end ComplementaryLemmas.IsingFusion
