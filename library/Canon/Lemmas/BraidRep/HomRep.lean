import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum.IsSquare
import Canon.BraidRep.HomRep
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.FSymbol.Fibonacci
import Canon.Lemmas.FSymbol.Multiplicity
import Canon.Lemmas.FSymbol.Realization

/-!
# Lemmas on the braid group representations on morphism spaces

The action on `Hom(A, X^{⊗m})` is composition with the action on `X^{⊗m}`; it is natural in `A`
and in `X`, and its image is finite as soon as the image in the automorphisms of `X^{⊗m}` is
finite, with equivalence for `A = X^{⊗m}`; finiteness of the images passes to retracts of `X`.

The image of a representation is infinite as soon as one group element satisfies a quadratic
equation `g² = t g - 1` on a vector that is not an eigenvector, with `t` such that no power of
`g` is a scalar (`not_finite_range_of_quadratic`); for `t = a²` with `a² + a = 1` in
characteristic zero this holds because `a` is irrational (`quadSeq_golden_ne_zero`). On three
strands the two generators act on `Hom(A, (X ⊗ X) ⊗ X)` by the braiding of the first two and of
the last two factors (`homRep_three_σ_zero`, `homRep_three_σ_one`).

For Fibonacci anyons, an object `τ` of a linear braided category over a field with
`τ ⊗ τ = 1 ⊕ τ` and the F-matrix `[[a, b], [b, -a]]`, the space `Hom(τ, τ^{⊗3})` has the basis
of the two fusion trees (`Fibonacci.linearIndependent_leftTree`, `Fibonacci.span_leftTree`), in
which the first generator of `B_3` is diagonal, with the two scalars of the braiding of `τ ⊗ τ`,
and the second is its conjugate by the F-matrix (`Fibonacci.homRep_σ_zero_leftTree`,
`Fibonacci.homRep_σ_one_leftTree_zero`, `Fibonacci.homRep_σ_one_leftTree_one`). The hexagon
axiom determines the two scalars as `q²` and `q` for a root `q` of `x² + a x + 1`
(`Fibonacci.braiding_scalars_of_isUnital`), and in characteristic zero the braid group on three
strands has infinite image on `Hom(τ, τ^{⊗3})` (`Fibonacci.not_finite_range_homRep`).
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe w v u

section Composition

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- A braid acts on a morphism into `X^{⊗m}` by composition with its action on `X^{⊗m}`. -/
theorem homRep_apply (A X : C) (m : ℕ) (b : Braid.BraidGroup m) (f : A ⟶ tensorPow X m) :
    homRep k A X m b f = f ≫ (rep X m b).hom := rfl

/-- The action on morphism spaces is natural in the source object. -/
theorem homRep_comp {A A' : C} (X : C) (m : ℕ) (b : Braid.BraidGroup m) (g : A ⟶ A')
    (f : A' ⟶ tensorPow X m) : homRep k A X m b (g ≫ f) = g ≫ homRep k A' X m b f :=
  Category.assoc g f _

/-- On the identity of `X^{⊗m}` a braid gives its action on `X^{⊗m}`. -/
theorem homRep_id (X : C) (m : ℕ) (b : Braid.BraidGroup m) :
    homRep k (tensorPow X m) X m b (𝟙 _) = (rep X m b).hom :=
  Category.id_comp _

/-- The image of the braid group on a morphism space `Hom(A, X^{⊗m})` is the image of its image
in the automorphisms of `X^{⊗m}` under composition. -/
theorem range_homRep_subset (A X : C) (m : ℕ) :
    Set.range (homRep k A X m) ⊆
      (fun g : Aut (tensorPow X m) => Linear.rightComp k A g.hom) '' Set.range (rep X m) := by
  rintro _ ⟨b, rfl⟩
  exact ⟨rep X m b, ⟨b, rfl⟩, rfl⟩

/-- The braid group has finite image on a morphism space `Hom(A, X^{⊗m})` as soon as it has
finite image in the automorphisms of `X^{⊗m}`. -/
theorem finite_range_homRep (A X : C) (m : ℕ) (h : (Set.range (rep X m)).Finite) :
    (Set.range (homRep k A X m)).Finite :=
  (h.image _).subset (range_homRep_subset k A X m)

/-- The braid group has finite image in the automorphisms of `X^{⊗m}` if and only if it has
finite image on the endomorphism space `Hom(X^{⊗m}, X^{⊗m})`. -/
theorem finite_range_rep_iff_homRep_self (X : C) (m : ℕ) :
    (Set.range (rep X m)).Finite ↔ (Set.range (homRep k (tensorPow X m) X m)).Finite := by
  refine ⟨finite_range_homRep k _ X m, fun h => ?_⟩
  have h1 := h.image (fun ρ : Module.End k (tensorPow X m ⟶ tensorPow X m) =>
    ρ (𝟙 (tensorPow X m)))
  refine Set.Finite.of_finite_image (f := fun g : Aut (tensorPow X m) => g.hom)
    (h1.subset ?_) (fun g _ g' _ hgg' => Iso.ext hgg')
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  exact ⟨homRep k _ X m b, ⟨b, rfl⟩, Category.id_comp _⟩

/-- The action on morphism spaces is natural in the object `X`: the tensor powers of a morphism
`X ⟶ Y` intertwine the actions on `Hom(A, X^{⊗m})` and `Hom(A, Y^{⊗m})`. -/
theorem homRep_comp_tensorPowMap (A : C) {X Y : C} (f : X ⟶ Y) (m : ℕ) (b : Braid.BraidGroup m)
    (g : A ⟶ tensorPow X m) :
    homRep k A Y m b (g ≫ tensorPowMap f m) = homRep k A X m b g ≫ tensorPowMap f m := by
  rw [homRep_apply, homRep_apply, Category.assoc, Category.assoc, rep_hom_comp_tensorPowMap]

/-- If the braid group has finite image on the endomorphism space of `X^{⊗m}`, it has finite
image on every morphism space `Hom(A, Y^{⊗m})` for every retract `Y` of `X`. -/
theorem finite_range_homRep_of_retract {X Y : C} (i : Y ⟶ X) (p : X ⟶ Y) (h : i ≫ p = 𝟙 Y)
    (m : ℕ) (hX : (Set.range (homRep k (tensorPow X m) X m)).Finite) (A : C) :
    (Set.range (homRep k A Y m)).Finite :=
  finite_range_homRep k A Y m
    (finite_range_rep_of_retract i p h m ((finite_range_rep_iff_homRep_self k X m).2 hX))

end Composition

section Quadratic

variable {k : Type*} [Field k]

/-- The sequence `0, 1, t, t ^ 2 - 1, …` with `s (n + 2) = t * s (n + 1) - s n`: for an
endomorphism `g` with `g ^ 2 = t • g - 1` one has `g ^ (n + 1) = s (n + 1) • g - s n • 1`. -/
def quadSeq (t : k) : ℕ → k
  | 0 => 0
  | 1 => 1
  | n + 2 => t * quadSeq t (n + 1) - quadSeq t n

/-- Powers of an endomorphism that satisfies `g (g v) = t • g v - v` on a vector `v`. -/
theorem pow_apply_of_quadratic {V : Type*} [AddCommGroup V] [Module k V] (g : Module.End k V)
    (v : V) (t : k) (h : g (g v) = t • g v - v) (n : ℕ) :
    (g ^ (n + 1)) v = quadSeq t (n + 1) • g v - quadSeq t n • v := by
  induction n with
  | zero => simp [quadSeq]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sub, map_smul, map_smul, h]
    simp only [quadSeq]
    module

/-- A representation has infinite image as soon as some group element `g` satisfies
`g (g v) = t • g v - v` on a vector `v` that is not an eigenvector of `g`, and no term of the
sequence `quadSeq t` after the first vanishes. -/
theorem not_finite_range_of_quadratic {G : Type*} [Group G] {V : Type*} [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (g : G) (v : V) (t : k)
    (hquad : ρ g (ρ g v) = t • ρ g v - v) (hv : ∀ c : k, ρ g v ≠ c • v)
    (ht : ∀ n : ℕ, quadSeq t (n + 1) ≠ 0) : ¬ (Set.range ρ).Finite := by
  have key : ∀ d : ℕ, ρ (g ^ (d + 1)) ≠ 1 := by
    intro d h1
    have h2 := pow_apply_of_quadratic (ρ g) v t hquad d
    rw [← map_pow, h1, Module.End.one_apply] at h2
    refine hv ((quadSeq t (d + 1))⁻¹ * (1 + quadSeq t d)) ?_
    have h3 : quadSeq t (d + 1) • ρ g v = (1 + quadSeq t d) • v := by
      rw [add_smul, one_smul]
      nth_rewrite 2 [h2]
      abel
    rw [mul_smul, ← h3, smul_smul, inv_mul_cancel₀ (ht d), one_smul]
  have hne : ∀ n d : ℕ, ρ (g ^ n) ≠ ρ (g ^ (n + (d + 1))) := by
    intro n d h
    apply key d
    have h1 : ρ (g ^ (d + 1)) = ρ ((g ^ n)⁻¹) * ρ (g ^ (n + (d + 1))) := by
      rw [← map_mul, pow_add g n (d + 1), inv_mul_cancel_left]
    rw [h1, ← h, ← map_mul, inv_mul_cancel, map_one]
  have hinj : Function.Injective (fun n : ℕ => ρ (g ^ n)) := by
    intro n m h
    rcases Nat.lt_trichotomy n m with hlt | heq | hgt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      exact absurd h (hne n d)
    · exact heq
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      exact absurd h.symm (hne m d)
  exact Set.infinite_of_injective_forall_mem hinj (fun n => Set.mem_range_self _)

/-- There are no integers `u`, `w`, not both zero, with `u ^ 2 + u * w = w ^ 2`: the golden
ratio is irrational. -/
theorem eq_zero_of_sq_add_mul_eq_sq {u w : ℤ} (h : u * u + u * w = w * w) : u = 0 := by
  by_cases hw : w = 0
  · subst hw
    simpa using h
  · exfalso
    have h5 : ¬ IsSquare (5 : ℚ) := by norm_num
    apply h5
    refine ⟨(2 * u + w) / w, ?_⟩
    have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw
    have h' : (u : ℚ) * u + u * w = w * w := by exact_mod_cast h
    field_simp
    linear_combination (-4 : ℚ) * h'

/-- Over a field of characteristic zero, for `a` with `a ^ 2 + a = 1` no term of the sequence
`quadSeq (a ^ 2)` after the first vanishes: the terms are `u - w * a` with integers `u ≥ 1`,
`w ≥ 0`, and `a` is irrational. -/
theorem quadSeq_golden_ne_zero [CharZero k] {a : k} (ha : a * a + a = 1) (n : ℕ) :
    quadSeq (a * a) (n + 1) ≠ 0 := by
  have key : ∀ n : ℕ, ∃ u w u' w' : ℤ, quadSeq (a * a) n = u - w * a ∧
      quadSeq (a * a) (n + 1) = u' - w' * a ∧ 0 ≤ u ∧ u ≤ u' ∧ 0 ≤ w ∧ w ≤ w' ∧ u ≤ w' ∧
        1 ≤ u' := by
    intro n
    induction n with
    | zero => exact ⟨0, 0, 1, 0, by simp [quadSeq], by simp [quadSeq], le_rfl, by norm_num,
        le_rfl, le_rfl, le_rfl, le_rfl⟩
    | succ n ih =>
      obtain ⟨u, w, u', w', h0, h1, hu, huu, hw, hww, huw, hu1⟩ := ih
      refine ⟨u', w', u' + w' - u, 2 * w' + u' - w, h1, ?_, by omega, by omega, by omega,
        by omega, by omega, by omega⟩
      rw [quadSeq, h0, h1]
      push_cast
      linear_combination ((u' : k) - w' * (a - 1)) * ha
  obtain ⟨_, _, u, w, _, h1, _, _, _, _, _, hu⟩ := key n
  intro h0
  rw [h1, sub_eq_zero] at h0
  have h2 : ((u * u + u * w : ℤ) : k) = ((w * w : ℤ) : k) := by
    push_cast
    rw [h0]
    linear_combination (w : k) * w * ha
  have h3 := eq_zero_of_sq_add_mul_eq_sq (Int.cast_injective h2)
  omega

end Quadratic

section ThreeStrands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The canonical isomorphism from `(X ⊗ X) ⊗ X` to the third tensor power of `X`. -/
def tensorPowThreeIso (X : C) : (X ⊗ X) ⊗ X ≅ tensorPow X 3 :=
  α_ X X X ≪≫ whiskerLeftIso X (whiskerLeftIso X (ρ_ X).symm)

/-- Read on `(X ⊗ X) ⊗ X`, the first generator of `B_3` braids the first two factors. -/
theorem tensorPowThreeIso_hom_rep_σ_zero (X : C) :
    (tensorPowThreeIso X).hom ≫ (rep X 3 (Braid.BraidGroup.σ (n := 3) (0 : Fin 2))).hom =
      (β_ X X).hom ▷ X ≫ (tensorPowThreeIso X).hom := by
  have h : ((α_ X X X).hom ≫ X ◁ X ◁ (ρ_ X).inv) ≫ ((α_ X X (X ⊗ 𝟙_ C)).inv ≫
      (β_ X X).hom ▷ (X ⊗ 𝟙_ C) ≫ (α_ X X (X ⊗ 𝟙_ C)).hom) =
      (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ X ◁ (ρ_ X).inv := by
    monoidal
  rw [rep_σ_zero_hom X 1]
  exact h

/-- Read on `(X ⊗ X) ⊗ X`, the second generator of `B_3` braids the last two factors. -/
theorem tensorPowThreeIso_hom_rep_σ_one (X : C) :
    (tensorPowThreeIso X).hom ≫ (rep X 3 (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))).hom =
      ((α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv) ≫ (tensorPowThreeIso X).hom := by
  have h : ((α_ X X X).hom ≫ X ◁ X ◁ (ρ_ X).inv) ≫ X ◁ ((α_ X X (𝟙_ C)).inv ≫
      (β_ X X).hom ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom) =
      ((α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv) ≫ (α_ X X X).hom ≫
        X ◁ X ◁ (ρ_ X).inv := by
    monoidal
  have h1 := rep_σ_succ_hom X 1 (0 : Fin 1)
  rw [rep_σ_zero_hom X 0] at h1
  exact (congrArg (fun f => (tensorPowThreeIso X).hom ≫ f) h1).trans h

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C]

/-- The first generator of `B_3` acts on `Hom(A, X^{⊗3})`, read as `Hom(A, (X ⊗ X) ⊗ X)`, by
the braiding of the first two factors. -/
theorem homRep_three_σ_zero (A X : C) (f : A ⟶ (X ⊗ X) ⊗ X) :
    homRep k A X 3 (Braid.BraidGroup.σ (n := 3) (0 : Fin 2)) (f ≫ (tensorPowThreeIso X).hom) =
      (f ≫ (β_ X X).hom ▷ X) ≫ (tensorPowThreeIso X).hom := by
  rw [homRep_apply, Category.assoc, tensorPowThreeIso_hom_rep_σ_zero, Category.assoc]

/-- The second generator of `B_3` acts on `Hom(A, X^{⊗3})`, read as `Hom(A, (X ⊗ X) ⊗ X)`, by
the braiding of the last two factors. -/
theorem homRep_three_σ_one (A X : C) (f : A ⟶ (X ⊗ X) ⊗ X) :
    homRep k A X 3 (Braid.BraidGroup.σ (n := 3) (1 : Fin 2)) (f ≫ (tensorPowThreeIso X).hom) =
      (f ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv) ≫ (tensorPowThreeIso X).hom := by
  rw [homRep_apply, Category.assoc, tensorPowThreeIso_hom_rep_σ_one]
  simp only [Category.assoc]

/-- The inverse of the second generator of `B_3` acts on `Hom(A, X^{⊗3})`, read as
`Hom(A, (X ⊗ X) ⊗ X)`, by the inverse braiding of the last two factors. -/
theorem homRep_three_σ_one_inv (A X : C) (f : A ⟶ (X ⊗ X) ⊗ X) :
    homRep k A X 3 (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))⁻¹
        (f ≫ (tensorPowThreeIso X).hom) =
      (f ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).inv ≫ (α_ X X X).inv) ≫ (tensorPowThreeIso X).hom := by
  have h := homRep_three_σ_one k A X (f ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).inv ≫ (α_ X X X).inv)
  have h' : (f ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).inv ≫ (α_ X X X).inv) ≫ (α_ X X X).hom ≫
      X ◁ (β_ X X).hom ≫ (α_ X X X).inv = f := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  rw [h'] at h
  rw [← h, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end ThreeStrands

end BraidRep

namespace BraidRep.Fibonacci

open CategoryTheory MonoidalCategory FSymbol FSymbol.Fibonacci

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (R : Realization k C fusion) {a b : k}

/-- The vector of `Hom(τ, (τ ⊗ τ) ⊗ τ)` that fuses the first two factors in the channel `x`,
for a realisation of the Fibonacci fusion rules. -/
def leftTree (x : Fin 2) : R.X 1 ⟶ (R.X 1 ⊗ R.X 1) ⊗ R.X 1 :=
  R.v x 1 1 ≫ R.v 1 1 x ▷ R.X 1

/-- The vector of `Hom(τ, τ ⊗ (τ ⊗ τ))` that fuses the last two factors in the channel `y`,
for a realisation of the Fibonacci fusion rules. -/
def rightTree (y : Fin 2) : R.X 1 ⟶ R.X 1 ⊗ (R.X 1 ⊗ R.X 1) :=
  R.v 1 y 1 ≫ R.X 1 ◁ R.v 1 1 y

omit [MonoidalLinear k C] in
/-- The F-move on the left tree of the unit channel. -/
theorem leftTree_zero_assoc (hF : R.fSymbol = fSymbol a b) :
    leftTree R 0 ≫ (α_ (R.X 1) (R.X 1) (R.X 1)).hom = a • rightTree R 0 + b • rightTree R 1 := by
  have h := R.assoc_hom 1 1 1 1 0
  rw [Fin.sum_univ_two, hF] at h
  have h0 : fSymbol a b 1 1 1 1 0 0 = a := by simp [fSymbol, fusion]
  have h1 : fSymbol a b 1 1 1 1 0 1 = b := by simp [fSymbol, fusion]
  rw [h0, h1] at h
  simpa only [leftTree, rightTree, Category.assoc] using h

omit [MonoidalLinear k C] in
/-- The F-move on the left tree of the channel `τ`. -/
theorem leftTree_one_assoc (hF : R.fSymbol = fSymbol a b) :
    leftTree R 1 ≫ (α_ (R.X 1) (R.X 1) (R.X 1)).hom = b • rightTree R 0 - a • rightTree R 1 := by
  have h := R.assoc_hom 1 1 1 1 1
  rw [Fin.sum_univ_two, hF] at h
  have h0 : fSymbol a b 1 1 1 1 1 0 = b := by simp [fSymbol, fusion]
  have h1 : fSymbol a b 1 1 1 1 1 1 = -a := by simp [fSymbol, fusion]
  rw [h0, h1, neg_smul, ← sub_eq_add_neg] at h
  simpa only [leftTree, rightTree, Category.assoc] using h

omit [MonoidalLinear k C] in
/-- The inverse F-move on the right tree of the unit channel. -/
theorem rightTree_zero_assoc_inv (ha : a * a + a = 1) (hb : b * b = a)
    (hF : R.fSymbol = fSymbol a b) :
    rightTree R 0 ≫ (α_ (R.X 1) (R.X 1) (R.X 1)).inv = a • leftTree R 0 + b • leftTree R 1 := by
  rw [Iso.comp_inv_eq, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp,
    leftTree_zero_assoc R hF, leftTree_one_assoc R hF]
  have h : a * a + b * b = 1 := by rw [hb]; exact ha
  match_scalars <;> first | ring1 | linear_combination -h

omit [MonoidalLinear k C] in
/-- The inverse F-move on the right tree of the channel `τ`. -/
theorem rightTree_one_assoc_inv (ha : a * a + a = 1) (hb : b * b = a)
    (hF : R.fSymbol = fSymbol a b) :
    rightTree R 1 ≫ (α_ (R.X 1) (R.X 1) (R.X 1)).inv = b • leftTree R 0 - a • leftTree R 1 := by
  rw [Iso.comp_inv_eq, Preadditive.sub_comp, Linear.smul_comp, Linear.smul_comp,
    leftTree_zero_assoc R hF, leftTree_one_assoc R hF]
  have h : a * a + b * b = 1 := by rw [hb]; exact ha
  match_scalars <;> first | ring1 | linear_combination -h

/-- An endomorphism of `τ ⊗ τ` that is a scalar on a fusion channel, applied to the first two
factors, multiplies the left tree of that channel by this scalar. -/
theorem leftTree_whiskerRight (c : R.X 1 ⊗ R.X 1 ⟶ R.X 1 ⊗ R.X 1) (x : Fin 2) (s : k)
    (hc : R.v 1 1 x ≫ c = s • R.v 1 1 x) : leftTree R x ≫ c ▷ R.X 1 = s • leftTree R x := by
  rw [leftTree, Category.assoc, ← comp_whiskerRight, hc, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul]

/-- An endomorphism of `τ ⊗ τ` that is a scalar on a fusion channel, applied to the last two
factors, multiplies the right tree of that channel by this scalar. -/
theorem rightTree_whiskerLeft (c : R.X 1 ⊗ R.X 1 ⟶ R.X 1 ⊗ R.X 1) (y : Fin 2) (s : k)
    (hc : R.v 1 1 y ≫ c = s • R.v 1 1 y) : rightTree R y ≫ R.X 1 ◁ c = s • rightTree R y := by
  rw [rightTree, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hc,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- An endomorphism of `τ ⊗ τ` that is the scalar `s₀` on the unit channel and `s₁` on the
channel `τ`, applied to the last two factors, acts on the left tree of the unit channel through
the F-matrix. -/
theorem leftTree_zero_conj (ha : a * a + a = 1) (hb : b * b = a) (hF : R.fSymbol = fSymbol a b)
    (c : R.X 1 ⊗ R.X 1 ⟶ R.X 1 ⊗ R.X 1) (s₀ s₁ : k) (h₀ : R.v 1 1 0 ≫ c = s₀ • R.v 1 1 0)
    (h₁ : R.v 1 1 1 ≫ c = s₁ • R.v 1 1 1) :
    leftTree R 0 ≫ (α_ (R.X 1) (R.X 1) (R.X 1)).hom ≫ R.X 1 ◁ c ≫
        (α_ (R.X 1) (R.X 1) (R.X 1)).inv =
      (a * a * s₀ + a * s₁) • leftTree R 0 + (a * b * (s₀ - s₁)) • leftTree R 1 := by
  rw [← Category.assoc, leftTree_zero_assoc R hF, Preadditive.add_comp, Linear.smul_comp,
    Linear.smul_comp, ← Category.assoc, ← Category.assoc, rightTree_whiskerLeft R c 0 s₀ h₀,
    rightTree_whiskerLeft R c 1 s₁ h₁, Linear.smul_comp, Linear.smul_comp,
    rightTree_zero_assoc_inv R ha hb hF, rightTree_one_assoc_inv R ha hb hF]
  match_scalars <;> first | ring1 | linear_combination s₁ * hb

/-- An endomorphism of `τ ⊗ τ` that is the scalar `s₀` on the unit channel and `s₁` on the
channel `τ`, applied to the last two factors, acts on the left tree of the channel `τ` through
the F-matrix. -/
theorem leftTree_one_conj (ha : a * a + a = 1) (hb : b * b = a) (hF : R.fSymbol = fSymbol a b)
    (c : R.X 1 ⊗ R.X 1 ⟶ R.X 1 ⊗ R.X 1) (s₀ s₁ : k) (h₀ : R.v 1 1 0 ≫ c = s₀ • R.v 1 1 0)
    (h₁ : R.v 1 1 1 ≫ c = s₁ • R.v 1 1 1) :
    leftTree R 1 ≫ (α_ (R.X 1) (R.X 1) (R.X 1)).hom ≫ R.X 1 ◁ c ≫
        (α_ (R.X 1) (R.X 1) (R.X 1)).inv =
      (a * b * (s₀ - s₁)) • leftTree R 0 + (a * s₀ + a * a * s₁) • leftTree R 1 := by
  rw [← Category.assoc, leftTree_one_assoc R hF, Preadditive.sub_comp, Linear.smul_comp,
    Linear.smul_comp, ← Category.assoc, ← Category.assoc, rightTree_whiskerLeft R c 0 s₀ h₀,
    rightTree_whiskerLeft R c 1 s₁ h₁, Linear.smul_comp, Linear.smul_comp,
    rightTree_zero_assoc_inv R ha hb hF, rightTree_one_assoc_inv R ha hb hF]
  match_scalars <;> first | ring1 | linear_combination s₀ * hb

omit [MonoidalLinear k C] in
/-- The functional dual to the left tree of the channel `y` is one on it and vanishes on the
left tree of the other channel. -/
theorem leftTree_comp_w (y y' : Fin 2) :
    leftTree R y' ≫ R.w 1 1 y ▷ R.X 1 ≫ R.w y 1 1 = if y' = y then 𝟙 (R.X 1) else 0 := by
  rw [leftTree, Category.assoc, ← comp_whiskerRight_assoc]
  split_ifs with h
  · subst h
    have h1 : fusion 1 1 y' := by fin_cases y' <;> decide
    have h2 : fusion y' 1 1 := by fin_cases y' <;> decide
    rw [R.v_w 1 1 y' h1, id_whiskerRight, Category.id_comp, R.v_w y' 1 1 h2]
  · rw [R.v_w_of_ne h]
    simp

omit [MonoidalLinear k C] in
/-- Every vector of `Hom(τ, (τ ⊗ τ) ⊗ τ)` is a combination of the two left trees. -/
theorem eq_leftTree_add_leftTree (f : R.X 1 ⟶ (R.X 1 ⊗ R.X 1) ⊗ R.X 1) :
    f = R.coeff 1 (f ≫ R.w 1 1 0 ▷ R.X 1 ≫ R.w 0 1 1) • leftTree R 0 +
      R.coeff 1 (f ≫ R.w 1 1 1 ▷ R.X 1 ≫ R.w 1 1 1) • leftTree R 1 := by
  have h := R.eq_sum_left f
  rwa [Fin.sum_univ_two] at h

omit [MonoidalLinear k C] in
/-- The two left trees, read in `Hom(τ, τ^{⊗3})`, are linearly independent. -/
theorem linearIndependent_leftTree :
    LinearIndependent k ![leftTree R 0 ≫ (tensorPowThreeIso (R.X 1)).hom,
      leftTree R 1 ≫ (tensorPowThreeIso (R.X 1)).hom] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrArg (fun f => R.coeff 1
    (f ≫ (tensorPowThreeIso (R.X 1)).inv ≫ R.w 1 1 0 ▷ R.X 1 ≫ R.w 0 1 1)) hst
  have h1 := congrArg (fun f => R.coeff 1
    (f ≫ (tensorPowThreeIso (R.X 1)).inv ≫ R.w 1 1 1 ▷ R.X 1 ≫ R.w 1 1 1)) hst
  simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc, Iso.hom_inv_id_assoc,
    leftTree_comp_w, R.coeff_add, R.coeff_smul, R.coeff_zero, R.coeff_id, if_true,
    Fin.isValue, one_ne_zero, zero_ne_one, if_false, mul_one, mul_zero, add_zero, zero_add,
    Limits.zero_comp] at h0 h1
  exact ⟨h0, h1⟩

omit [MonoidalLinear k C] in
/-- The two left trees span `Hom(τ, τ^{⊗3})`, which is therefore two-dimensional. -/
theorem span_leftTree :
    Submodule.span k (Set.range ![leftTree R 0 ≫ (tensorPowThreeIso (R.X 1)).hom,
      leftTree R 1 ≫ (tensorPowThreeIso (R.X 1)).hom]) = ⊤ := by
  refine top_unique fun f _ => ?_
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair]
  have h := congrArg (fun g => g ≫ (tensorPowThreeIso (R.X 1)).hom)
    (eq_leftTree_add_leftTree R (f ≫ (tensorPowThreeIso (R.X 1)).inv))
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Preadditive.add_comp,
    Linear.smul_comp] at h
  exact ⟨_, _, h.symm⟩

omit [MonoidalLinear k C] in
/-- The functional dual to the right tree of the channel `y` is one on it and vanishes on the
right tree of the other channel. -/
theorem rightTree_comp_w (y y' : Fin 2) :
    rightTree R y' ≫ R.X 1 ◁ R.w 1 1 y ≫ R.w 1 y 1 = if y' = y then 𝟙 (R.X 1) else 0 := by
  rw [rightTree, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  split_ifs with h
  · subst h
    have h1 : fusion 1 1 y' := by fin_cases y' <;> decide
    have h2 : fusion 1 y' 1 := by fin_cases y' <;> decide
    rw [R.v_w 1 1 y' h1, MonoidalCategory.whiskerLeft_id, Category.id_comp, R.v_w 1 y' 1 h2]
  · rw [R.v_w_of_ne h]
    simp

variable [BraidedCategory C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The braiding multiplies every basis vector of a realisation by a scalar. -/
theorem v_braiding (s t u : Fin 2) :
    R.v s t u ≫ (β_ (R.X s) (R.X t)).hom =
      R.coeff u (R.v s t u ≫ (β_ (R.X s) (R.X t)).hom ≫ R.w t s u) • R.v t s u := by
  have h := R.eq_coeff_smul_v (R.v s t u ≫ (β_ (R.X s) (R.X t)).hom)
  simpa only [Category.assoc] using h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The scalar by which the braiding acts on an admissible channel is not zero. -/
theorem braiding_scalar_ne_zero {s t u : Fin 2} (h : fusion s t u) {p : k}
    (hp : R.v s t u ≫ (β_ (R.X s) (R.X t)).hom = p • R.v t s u) : p ≠ 0 := by
  rintro rfl
  rw [zero_smul, ← cancel_mono (β_ (R.X s) (R.X t)).inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Limits.zero_comp] at hp
  exact R.v_ne_zero h hp

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The braiding of `τ` past `τ ⊗ τ` turns the right tree of a channel into a multiple of the
left tree of that channel, by naturality. -/
theorem rightTree_braiding (y : Fin 2) (e : k)
    (he : R.v 1 y 1 ≫ (β_ (R.X 1) (R.X y)).hom = e • R.v y 1 1) :
    rightTree R y ≫ (β_ (R.X 1) (R.X 1 ⊗ R.X 1)).hom = e • leftTree R y := by
  rw [rightTree, Category.assoc, BraidedCategory.braiding_naturality_right, ← Category.assoc, he,
    Linear.smul_comp, leftTree]

/-- **The hexagon equations for Fibonacci anyons.** If the braiding of `τ ⊗ τ` acts by `p` on
the unit channel and by `q` on the channel `τ`, and the braiding of `τ` with the unit label acts
by `e`, then `p² = a e + q`, `p q = a (e - q)` and `e + a q = -q²`, where `[[a, b], [b, -a]]` is
the F-matrix: this is the hexagon axiom read in the bases of fusion trees of
`Hom(τ, τ ⊗ (τ ⊗ τ))`. -/
theorem hexagon_scalars (ha : a * a + a = 1) (hb : b * b = a) (hF : R.fSymbol = fSymbol a b)
    {p q e : k} (hp : R.v 1 1 0 ≫ (β_ (R.X 1) (R.X 1)).hom = p • R.v 1 1 0)
    (hq : R.v 1 1 1 ≫ (β_ (R.X 1) (R.X 1)).hom = q • R.v 1 1 1)
    (he : R.v 1 0 1 ≫ (β_ (R.X 1) (R.X 0)).hom = e • R.v 0 1 1) :
    p * p = a * e + q ∧ p * q = a * (e - q) ∧ e + a * q = -(q * q) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact ha0 (by simpa using hb.symm)
  have hex := BraidedCategory.hexagon_forward (R.X 1) (R.X 1) (R.X 1)
  have H0 : (a * (e * a) + b * (q * b)) • rightTree R 0 +
      (a * (e * b) - b * (q * a)) • rightTree R 1 =
        (p * (a * p)) • rightTree R 0 + (p * (b * q)) • rightTree R 1 := by
    have h := congrArg (fun f => leftTree R 0 ≫ f) hex
    beta_reduce at h
    rw [← Category.assoc, leftTree_zero_assoc R hF, Preadditive.add_comp, Linear.smul_comp,
      Linear.smul_comp, ← Category.assoc (rightTree R 0), rightTree_braiding R 0 e he,
      ← Category.assoc (rightTree R 1), rightTree_braiding R 1 q hq, Linear.smul_comp,
      Linear.smul_comp, leftTree_zero_assoc R hF, leftTree_one_assoc R hF,
      ← Category.assoc (leftTree R 0), leftTree_whiskerRight R _ 0 p hp, Linear.smul_comp,
      ← Category.assoc (leftTree R 0), leftTree_zero_assoc R hF, Preadditive.add_comp,
      Linear.smul_comp, Linear.smul_comp, rightTree_whiskerLeft R _ 0 p hp,
      rightTree_whiskerLeft R _ 1 q hq] at h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    match_scalars <;> ring
  have H1 : (b * (e * a) - a * (q * b)) • rightTree R 0 +
      (b * (e * b) + a * (q * a)) • rightTree R 1 =
        (q * (b * p)) • rightTree R 0 + (-(q * (a * q))) • rightTree R 1 := by
    have h := congrArg (fun f => leftTree R 1 ≫ f) hex
    beta_reduce at h
    rw [← Category.assoc, leftTree_one_assoc R hF, Preadditive.sub_comp, Linear.smul_comp,
      Linear.smul_comp, ← Category.assoc (rightTree R 0), rightTree_braiding R 0 e he,
      ← Category.assoc (rightTree R 1), rightTree_braiding R 1 q hq, Linear.smul_comp,
      Linear.smul_comp, leftTree_zero_assoc R hF, leftTree_one_assoc R hF,
      ← Category.assoc (leftTree R 1), leftTree_whiskerRight R _ 1 q hq, Linear.smul_comp,
      ← Category.assoc (leftTree R 1), leftTree_one_assoc R hF, Preadditive.sub_comp,
      Linear.smul_comp, Linear.smul_comp, rightTree_whiskerLeft R _ 0 p hp,
      rightTree_whiskerLeft R _ 1 q hq] at h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    match_scalars <;> ring
  have c00 := congrArg (fun f => R.coeff 1 (f ≫ R.X 1 ◁ R.w 1 1 0 ≫ R.w 1 0 1)) H0
  have c01 := congrArg (fun f => R.coeff 1 (f ≫ R.X 1 ◁ R.w 1 1 1 ≫ R.w 1 1 1)) H0
  have c11 := congrArg (fun f => R.coeff 1 (f ≫ R.X 1 ◁ R.w 1 1 1 ≫ R.w 1 1 1)) H1
  simp only [Preadditive.add_comp, Linear.smul_comp, rightTree_comp_w, R.coeff_add,
    R.coeff_smul, R.coeff_zero, R.coeff_id, if_true, Fin.isValue, one_ne_zero, zero_ne_one,
    if_false, mul_one, mul_zero, add_zero, zero_add] at c00 c01 c11
  have hA : p * p = a * e + q := by
    refine mul_left_cancel₀ ha0 ?_
    linear_combination -c00 + q * hb
  have hB : p * q = a * (e - q) := by
    refine mul_left_cancel₀ hb0 ?_
    linear_combination -c01
  have hC : e + a * q = -(q * q) := by
    refine mul_left_cancel₀ ha0 ?_
    linear_combination c11 - e * hb
  exact ⟨hA, hB, hC⟩

/-- Whatever the braiding, its scalars `p` and `q` on the two channels of `τ ⊗ τ` satisfy
`p² + q² = -a p q`. -/
theorem braiding_sq_add_sq (ha : a * a + a = 1) (hb : b * b = a) (hF : R.fSymbol = fSymbol a b)
    {p q : k} (hp : R.v 1 1 0 ≫ (β_ (R.X 1) (R.X 1)).hom = p • R.v 1 1 0)
    (hq : R.v 1 1 1 ≫ (β_ (R.X 1) (R.X 1)).hom = q • R.v 1 1 1) :
    p * p + q * q = -(a * p * q) := by
  have he := v_braiding R 1 0 1
  generalize R.coeff 1 (R.v 1 0 1 ≫ (β_ (R.X 1) (R.X 0)).hom ≫ R.w 0 1 1) = e at he
  obtain ⟨hA, hB, hC⟩ := hexagon_scalars R ha hb hF hp hq he
  linear_combination hA + a * hB + hC + (e - q) * ha

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- When the label `0` is the unit object, the braiding of `τ` with it exchanges the two unit
channels. -/
theorem v_braiding_unit {ε : 𝟙_ C ≅ R.X 0} (hu : R.IsUnital 0 ε) :
    R.v 1 0 1 ≫ (β_ (R.X 1) (R.X 0)).hom = R.v 0 1 1 := by
  rw [hu.v_right, hu.v_left, Category.assoc, BraidedCategory.braiding_naturality_right,
    ← Category.assoc, rightUnitor_inv_braiding]

/-- **The braidings of Fibonacci anyons.** When the label `0` is the unit object, the scalar `q`
of the braiding on the channel `τ` of `τ ⊗ τ` is a root of `x² + a x + 1`, and the scalar on the
unit channel is `q²`. Over the complex numbers, with `a` the inverse of the golden ratio, these
are `q = e^{± 3πi/5}` and `q² = e^{∓ 4πi/5}`. -/
theorem braiding_scalars_of_isUnital {ε : 𝟙_ C ≅ R.X 0} (hu : R.IsUnital 0 ε)
    (ha : a * a + a = 1) (hb : b * b = a) (hF : R.fSymbol = fSymbol a b) {p q : k}
    (hp : R.v 1 1 0 ≫ (β_ (R.X 1) (R.X 1)).hom = p • R.v 1 1 0)
    (hq : R.v 1 1 1 ≫ (β_ (R.X 1) (R.X 1)).hom = q • R.v 1 1 1) :
    q * q + a * q + 1 = 0 ∧ p = q * q := by
  have he : R.v 1 0 1 ≫ (β_ (R.X 1) (R.X 0)).hom = (1 : k) • R.v 0 1 1 := by
    rw [one_smul]
    exact v_braiding_unit R hu
  obtain ⟨-, hB, hC⟩ := hexagon_scalars R ha hb hF hp hq he
  refine ⟨by linear_combination hC, ?_⟩
  refine mul_right_cancel₀ (braiding_scalar_ne_zero R (by decide) hq) ?_
  linear_combination hB + (a - q) * hC - q * ha

/-- The first generator of `B_3` multiplies the left tree of a channel by the scalar of the
braiding on this channel. -/
theorem homRep_σ_zero_leftTree (x : Fin 2) {p : k}
    (hp : R.v 1 1 x ≫ (β_ (R.X 1) (R.X 1)).hom = p • R.v 1 1 x) :
    homRep k (R.X 1) (R.X 1) 3 (Braid.BraidGroup.σ (n := 3) (0 : Fin 2))
        (leftTree R x ≫ (tensorPowThreeIso (R.X 1)).hom) =
      p • (leftTree R x ≫ (tensorPowThreeIso (R.X 1)).hom) := by
  rw [homRep_three_σ_zero, leftTree_whiskerRight R _ x p hp, Linear.smul_comp]

/-- The second generator of `B_3` acts on the left tree of the unit channel through the
conjugate of the braiding scalars `p`, `q` by the F-matrix `[[a, b], [b, -a]]`. -/
theorem homRep_σ_one_leftTree_zero (ha : a * a + a = 1) (hb : b * b = a)
    (hF : R.fSymbol = fSymbol a b) {p q : k}
    (hp : R.v 1 1 0 ≫ (β_ (R.X 1) (R.X 1)).hom = p • R.v 1 1 0)
    (hq : R.v 1 1 1 ≫ (β_ (R.X 1) (R.X 1)).hom = q • R.v 1 1 1) :
    homRep k (R.X 1) (R.X 1) 3 (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))
        (leftTree R 0 ≫ (tensorPowThreeIso (R.X 1)).hom) =
      (a * a * p + a * q) • (leftTree R 0 ≫ (tensorPowThreeIso (R.X 1)).hom) +
        (a * b * (p - q)) • (leftTree R 1 ≫ (tensorPowThreeIso (R.X 1)).hom) := by
  rw [homRep_three_σ_one, leftTree_zero_conj R ha hb hF _ p q hp hq, Preadditive.add_comp,
    Linear.smul_comp, Linear.smul_comp]

/-- The second generator of `B_3` acts on the left tree of the channel `τ` through the
conjugate of the braiding scalars `p`, `q` by the F-matrix `[[a, b], [b, -a]]`. -/
theorem homRep_σ_one_leftTree_one (ha : a * a + a = 1) (hb : b * b = a)
    (hF : R.fSymbol = fSymbol a b) {p q : k}
    (hp : R.v 1 1 0 ≫ (β_ (R.X 1) (R.X 1)).hom = p • R.v 1 1 0)
    (hq : R.v 1 1 1 ≫ (β_ (R.X 1) (R.X 1)).hom = q • R.v 1 1 1) :
    homRep k (R.X 1) (R.X 1) 3 (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))
        (leftTree R 1 ≫ (tensorPowThreeIso (R.X 1)).hom) =
      (a * b * (p - q)) • (leftTree R 0 ≫ (tensorPowThreeIso (R.X 1)).hom) +
        (a * p + a * a * q) • (leftTree R 1 ≫ (tensorPowThreeIso (R.X 1)).hom) := by
  rw [homRep_three_σ_one, leftTree_one_conj R ha hb hF _ p q hp hq, Preadditive.add_comp,
    Linear.smul_comp, Linear.smul_comp]

/-- In a linear braided monoidal category over a field of characteristic zero, let `τ` realise
the Fibonacci fusion rules `τ ⊗ τ = 1 ⊕ τ` with the F-matrix `[[a, b], [b, -a]]` (`a² + a = 1`,
`b² = a`) and let the braiding of `τ ⊗ τ` act by `r₁` on the unit channel and by `r₂` on the
channel `τ`, with `r₁² + r₂² = -a r₁ r₂`. Then the braid group `B_3` has infinite image on
`Hom(τ, τ^{⊗3})`: the braid `σ₂⁻¹ σ₁` acts on the two-dimensional space of fusion trees with
trace `a²` and determinant `1`, and has infinite order because `a` is irrational. -/
theorem not_finite_range_homRep_of_scalars [CharZero k] {r₁ r₂ : k} (ha : a * a + a = 1)
    (hb : b * b = a) (hF : R.fSymbol = fSymbol a b)
    (h₁ : R.v 1 1 0 ≫ (β_ (R.X 1) (R.X 1)).hom = r₁ • R.v 1 1 0)
    (h₂ : R.v 1 1 1 ≫ (β_ (R.X 1) (R.X 1)).hom = r₂ • R.v 1 1 1)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr : r₁ * r₁ + r₂ * r₂ = -(a * r₁ * r₂)) :
    ¬ (Set.range (homRep k (R.X 1) (R.X 1) 3)).Finite := by
  have h₁' : R.v 1 1 0 ≫ (β_ (R.X 1) (R.X 1)).inv = r₁⁻¹ • R.v 1 1 0 := by
    rw [Iso.comp_inv_eq, Linear.smul_comp, h₁, smul_smul, inv_mul_cancel₀ hr₁, one_smul]
  have h₂' : R.v 1 1 1 ≫ (β_ (R.X 1) (R.X 1)).inv = r₂⁻¹ • R.v 1 1 1 := by
    rw [Iso.comp_inv_eq, Linear.smul_comp, h₂, smul_smul, inv_mul_cancel₀ hr₂, one_smul]
  have e₁ : r₁ * r₁⁻¹ = 1 := mul_inv_cancel₀ hr₁
  have e₂ : r₂ * r₂⁻¹ = 1 := mul_inv_cancel₀ hr₂
  have hP : r₁ * r₂⁻¹ * (r₂ * r₁⁻¹) = 1 := by linear_combination r₂ * r₂⁻¹ * e₁ + e₂
  have hS : r₁ * r₂⁻¹ + r₂ * r₁⁻¹ = -a := by
    linear_combination r₁⁻¹ * r₂⁻¹ * hr - (r₁ * r₂⁻¹ + a * r₂ * r₂⁻¹) * e₁ -
      (r₂ * r₁⁻¹ + a) * e₂
  let ρ := homRep k (R.X 1) (R.X 1) 3
  let g : Braid.BraidGroup 3 := (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))⁻¹ *
    Braid.BraidGroup.σ (n := 3) (0 : Fin 2)
  let φ := tensorPowThreeIso (R.X 1)
  have hg₀ : ρ g (leftTree R 0 ≫ φ.hom) = (a * a + a * (r₁ * r₂⁻¹)) • (leftTree R 0 ≫ φ.hom) +
      (a * b * (1 - r₁ * r₂⁻¹)) • (leftTree R 1 ≫ φ.hom) := by
    change homRep k (R.X 1) (R.X 1) 3 (_ * _) _ = _
    rw [map_mul, Module.End.mul_apply, homRep_three_σ_zero,
      leftTree_whiskerRight R _ 0 r₁ h₁, Linear.smul_comp, map_smul, homRep_three_σ_one_inv,
      leftTree_zero_conj R ha hb hF _ r₁⁻¹ r₂⁻¹ h₁' h₂', Preadditive.add_comp, Linear.smul_comp,
      Linear.smul_comp]
    match_scalars <;> first | linear_combination a * a * e₁ | linear_combination a * b * e₁
  have hg₁ : ρ g (leftTree R 1 ≫ φ.hom) = (a * b * (r₂ * r₁⁻¹ - 1)) • (leftTree R 0 ≫ φ.hom) +
      (a * (r₂ * r₁⁻¹) + a * a) • (leftTree R 1 ≫ φ.hom) := by
    change homRep k (R.X 1) (R.X 1) 3 (_ * _) _ = _
    rw [map_mul, Module.End.mul_apply, homRep_three_σ_zero,
      leftTree_whiskerRight R _ 1 r₂ h₂, Linear.smul_comp, map_smul, homRep_three_σ_one_inv,
      leftTree_one_conj R ha hb hF _ r₁⁻¹ r₂⁻¹ h₁' h₂', Preadditive.add_comp, Linear.smul_comp,
      Linear.smul_comp]
    match_scalars <;> first | linear_combination a * a * e₂ | linear_combination -(a * b) * e₂
  refine not_finite_range_of_quadratic ρ g (leftTree R 0 ≫ φ.hom) (a * a) ?_ ?_
    (quadSeq_golden_ne_zero ha)
  · rw [hg₀, map_add, map_smul, map_smul, hg₀, hg₁]
    match_scalars
    · linear_combination (a * a + a * (r₁ * r₂⁻¹)) * a * hS -
        ((a * a * (1 + r₁ * r₂⁻¹ * (r₂ * r₁⁻¹) - (r₁ * r₂⁻¹ + r₂ * r₁⁻¹))) * hb +
          (a * a + a * a * a) * hP + (a * a + a + 1) * ha)
    · linear_combination (a * b * (1 - r₁ * r₂⁻¹)) * a * hS
  · intro c hc
    rw [hg₀] at hc
    have h := congrArg (fun f => R.coeff 1 (f ≫ φ.inv ≫ R.w 1 1 1 ▷ R.X 1 ≫ R.w 1 1 1)) hc
    simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc, Iso.hom_inv_id_assoc,
      leftTree_comp_w, Fin.isValue, zero_ne_one, if_false, if_true, smul_zero, zero_add,
      R.coeff_smul_id, R.coeff_zero] at h
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at ha
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact ha0 (by simpa using hb.symm)
    have hq : (1 : k) - r₁ * r₂⁻¹ ≠ 0 := by
      intro hq
      have hq1 : r₁ * r₂⁻¹ = 1 := by linear_combination -hq
      rw [hq1, one_mul] at hP
      rw [hq1, hP] at hS
      have h10 : (1 : k) = 0 := by linear_combination ha - (a - 1) * hS
      exact one_ne_zero h10
    exact mul_ne_zero (mul_ne_zero ha0 hb0) hq h

/-- **The Fibonacci braid group representation on three strands is infinite.** In a linear
braided monoidal category over a field of characteristic zero, let `τ` realise the Fibonacci
fusion rules `τ ⊗ τ = 1 ⊕ τ` with the F-matrix `[[a, b], [b, -a]]` (`a² + a = 1`, `b² = a`).
Then the braid group `B_3` has infinite image on `Hom(τ, τ^{⊗3})`, whatever the braiding. -/
theorem not_finite_range_homRep [CharZero k] (ha : a * a + a = 1) (hb : b * b = a)
    (hF : R.fSymbol = fSymbol a b) :
    ¬ (Set.range (homRep k (R.X 1) (R.X 1) 3)).Finite := by
  have h₁ := v_braiding R 1 1 0
  have h₂ := v_braiding R 1 1 1
  exact not_finite_range_homRep_of_scalars R ha hb hF h₁ h₂
    (braiding_scalar_ne_zero R (by decide) h₁) (braiding_scalar_ne_zero R (by decide) h₂)
    (braiding_sq_add_sq R ha hb hF h₁ h₂)

end BraidRep.Fibonacci
