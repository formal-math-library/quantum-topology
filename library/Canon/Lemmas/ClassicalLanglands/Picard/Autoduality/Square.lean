import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Tactic.Abel

/-!
# The theorem of the square for a class with known translates

Let `f : X ⟶ J` be a pointed curve in a commutative group scheme whose rational points are sums of
values of `f`, `u` a class on `X × J` additive in the second variable, and `Λ` a class on `J` whose
translate by `f y` is `Λ ⊗ u(y, -)`. The bundle `Λ(a + c) - Λ(a) - Λ(c)` on pairs is then additive
when one argument is rational, hence always, and along `f` it is `u`.

## Main results

* `AlgebraicGeometry.Autoduality.pairing_mul_left`: the pairing is additive.
* `AlgebraicGeometry.Autoduality.pairing_curve`: along the curve it is `u`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.Autoduality

open Scheme Scheme.LineClass

variable {k : Type u} [Field k] {X J : Over (Spec (CommRingCat.of k))}

/-- A class pulled back from a rational point is trivial. -/
theorem along_toUnit_comp {S P : Over (Spec (CommRingCat.of k))} (b : 𝟙_ _ ⟶ P)
    (c : P.left.LineClass) : along (toUnit S ≫ b) c = 1 := by
  have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  rw [← along_along, eq_one_of_subsingleton (along b c), along_one]

variable [GrpObj J] [IsCommMonObj J]

/-- The value at a pair of points of the symmetric pairing of a class. -/
abbrev pairing (Λ : J.left.LineClass) {S : Over (Spec (CommRingCat.of k))} (a c : S ⟶ J) :
    S.left.LineClass :=
  along (a * c) Λ / (along a Λ * along c Λ)

theorem pairing_comm (Λ : J.left.LineClass) {S : Over (Spec (CommRingCat.of k))} (a c : S ⟶ J) :
    pairing Λ a c = pairing Λ c a := by
  rw [pairing, pairing, mul_comm a c, mul_comm (along a Λ)]

omit [IsCommMonObj J] in
theorem along_pairing (Λ : J.left.LineClass) {R S : Over (Spec (CommRingCat.of k))} (g : R ⟶ S)
    (a c : S ⟶ J) : along g (pairing Λ a c) = pairing Λ (g ≫ a) (g ≫ c) := by
  simp only [pairing, along_div, along_mul, along_along, comp_mul]

/-- The failure of the pairing to be additive is symmetric in the three arguments. -/
theorem defect_comm (Λ : J.left.LineClass) {S : Over (Spec (CommRingCat.of k))}
    (a b c : S ⟶ J) : pairing Λ (a * b) c / (pairing Λ a c * pairing Λ b c) =
      pairing Λ (c * b) a / (pairing Λ c a * pairing Λ b a) := by
  simp only [pairing]
  rw [mul_comm c b, mul_comm c a, mul_comm b a, show b * c * a = a * b * c by
    rw [mul_comm (b * c) a, _root_.mul_assoc]]
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul]
  abel

variable {f : X ⟶ J} {u : (X ⊗ J).left.LineClass} {Λ : J.left.LineClass}
  (hadd : ∀ {S : Over (Spec (CommRingCat.of k))} (y : S ⟶ X) (a b : S ⟶ J),
    along (lift y (a * b)) u = along (lift y a) u * along (lift y b) u)
  (hgen : ∀ b : 𝟙_ _ ⟶ J, ∃ l : List (𝟙_ _ ⟶ X), (l.map (· ≫ f)).prod = b)
  (hΛ : ∀ {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ J) (y : 𝟙_ _ ⟶ X),
    along (a * (toUnit S ≫ y ≫ f)) Λ = along a Λ * along (lift (toUnit S ≫ y) a) u)

include hadd in
theorem along_lift_one {S : Over (Spec (CommRingCat.of k))} (y : S ⟶ X) :
    along (lift y (1 : S ⟶ J)) u = 1 :=
  left_eq_mul.1 (Eq.trans (by rw [_root_.one_mul]) (hadd y 1 1))

include hadd hΛ in
/-- The translate by a sum of values of `f`. -/
theorem along_mul_prod {S : Over (Spec (CommRingCat.of k))} (l : List (𝟙_ _ ⟶ X)) (a : S ⟶ J) :
    along (a * (toUnit S ≫ (l.map (· ≫ f)).prod)) Λ =
      along a Λ * (l.map fun y ↦ along (lift (toUnit S ≫ y) a) u).prod := by
  induction l generalizing a with
  | nil => simp [comp_one]
  | cons y l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, comp_mul,
      mul_left_comm a, ← _root_.mul_assoc, mul_comm (toUnit S ≫ y ≫ f) a, ih, hΛ]
    have : ∀ z : 𝟙_ _ ⟶ X, along (lift (toUnit S ≫ z) (a * (toUnit S ≫ y ≫ f))) u =
        along (lift (toUnit S ≫ z) a) u := fun z ↦ by
      rw [hadd, ← comp_lift, along_toUnit_comp, _root_.mul_one]
    simp only [this, _root_.mul_assoc]

include hadd hgen hΛ in
/-- With a rational argument the pairing is a product of values of `u`. -/
theorem exists_pairing_eq_prod (b : 𝟙_ _ ⟶ J) : ∃ l : List (𝟙_ _ ⟶ X),
    (l.map (· ≫ f)).prod = b ∧ ∀ {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ J),
      pairing Λ a (toUnit S ≫ b) = (l.map fun y ↦ along (lift (toUnit S ≫ y) a) u).prod := by
  obtain ⟨l, rfl⟩ := hgen b
  refine ⟨l, rfl, fun {S} a ↦ ?_⟩
  rw [pairing, along_mul_prod hadd hΛ, along_toUnit_comp, _root_.mul_one, mul_div_cancel_left]

include hadd hgen hΛ in
theorem pairing_mul_left_const {S : Over (Spec (CommRingCat.of k))} (a a' : S ⟶ J)
    (b : 𝟙_ _ ⟶ J) : pairing Λ (a * a') (toUnit S ≫ b) =
      pairing Λ a (toUnit S ≫ b) * pairing Λ a' (toUnit S ≫ b) := by
  obtain ⟨l, -, hl⟩ := exists_pairing_eq_prod hadd hgen hΛ b
  rw [hl, hl, hl, ← List.prod_map_mul]
  simp only [hadd]

variable (hcrit : ∀ (T : Over (Spec (CommRingCat.of k))) (L : (J ⊗ T).left.LineClass),
    along (lift (toUnit T ≫ η[J]) (𝟙 T)) L = 1 →
      along (lift ((fst X (J ⊗ T) ≫ f) * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)) L =
        along (snd X (J ⊗ T)) L → L = 1)
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
  (htriv : ∀ (S : Over (Spec (CommRingCat.of k))) [IsReduced S.left] [LocallyOfFiniteType S.hom]
    (d : (X ⊗ S).left.LineClass), along (lift (toUnit S ≫ x) (𝟙 S)) d = 1 →
      (∀ s : 𝟙_ _ ⟶ S, along (X ◁ s) d = 1) → d = 1)
  (hfx : x ≫ f = η[J])

include hadd hgen hΛ hcrit htriv hfx in
/-- **Theorem of the cube**: the pairing is additive in its first argument. -/
theorem pairing_mul_left [LocallyOfFiniteType (J ⊗ (J ⊗ J)).hom]
    [IsReduced (J ⊗ (J ⊗ J)).left] {S : Over (Spec (CommRingCat.of k))}
    (a b c : S ⟶ J) : pairing Λ (a * b) c = pairing Λ a c * pairing Λ b c := by
  rw [← div_eq_one]
  let C : ∀ {S : Over (Spec (CommRingCat.of k))} (a b c : S ⟶ J), S.left.LineClass :=
    fun a b c ↦ pairing Λ (a * b) c / (pairing Λ a c * pairing Λ b c)
  have hC : ∀ {R S : Over (Spec (CommRingCat.of k))} (g : R ⟶ S) (a b c : S ⟶ J),
      along g (C a b c) = C (g ≫ a) (g ≫ b) (g ≫ c) := fun g a b c ↦ by
    simp only [C, along_div, along_mul, along_along,
      comp_mul]
  have hconst : ∀ {S : Over (Spec (CommRingCat.of k))} (a b : S ⟶ J) (c : 𝟙_ _ ⟶ J),
      C a b (toUnit S ≫ c) = 1 := fun a b c ↦
    div_eq_one.2 (pairing_mul_left_const hadd hgen hΛ a b c)
  have hone : ∀ {S : Over (Spec (CommRingCat.of k))} (b c : S ⟶ J), C 1 b c = 1 := fun b c ↦ by
    have : C 1 b c = C c b 1 := defect_comm Λ 1 b c
    rw [this, show (1 : _ ⟶ J) = toUnit _ ≫ η from rfl]
    exact hconst _ _ _
  suffices h : C (fst J (J ⊗ J)) (snd J (J ⊗ J) ≫ fst J J) (snd J (J ⊗ J) ≫ snd J J) = 1 by
    change C a b c = 1
    have := congrArg (along (lift a (lift b c))) h
    rw [hC, along_one, lift_fst, lift_snd_assoc, lift_snd_assoc, lift_fst, lift_snd] at this
    exact this
  refine hcrit (J ⊗ J) _ ?_ ?_
  · rw [hC, lift_fst, lift_snd_assoc, lift_snd_assoc]
    exact hone _ _
  rw [hC, hC, lift_fst, lift_snd_assoc, lift_snd_assoc]
  refine div_eq_one.1 (htriv (J ⊗ (J ⊗ J)) _ ?_ fun s ↦ ?_)
  · rw [along_div, hC, hC, div_eq_one]
    simp only [comp_mul, lift_fst_assoc, lift_snd_assoc, Category.assoc, hfx, Category.id_comp]
    rw [show toUnit (J ⊗ (J ⊗ J)) ≫ η = (1 : _ ⟶ J) from rfl, _root_.one_mul]
  · rw [along_div, hC, hC, div_eq_one]
    simp only [whiskerLeft_fst_assoc, whiskerLeft_snd_assoc, comp_mul, Category.assoc]
    rw [toUnit_unique (snd X (𝟙_ _)) (toUnit _), hconst, hconst]

include hadd hgen hΛ htriv hfx in
/-- Along the curve the pairing is `u`. -/
theorem pairing_curve [LocallyOfFiniteType J.hom] [IsReduced J.left]
    (hux : ∀ {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ J),
      along (lift (toUnit S ≫ x) a) u = 1)
    (hsym : ∀ y : 𝟙_ _ ⟶ X, along (lift (toUnit X ≫ y) f) u =
      along (lift (𝟙 X) (toUnit X ≫ y ≫ f)) u)
    {S : Over (Spec (CommRingCat.of k))} (y : S ⟶ X) (c : S ⟶ J) :
    pairing Λ (y ≫ f) c = along (lift y c) u := by
  suffices h : pairing Λ (fst X J ≫ f) (snd X J) = u by
    have := congrArg (along (lift y c)) h
    rwa [along_pairing, lift_fst_assoc, lift_snd] at this
  refine div_eq_one.1 (htriv J _ ?_ fun s ↦ ?_)
  · rw [along_div, along_pairing, hux, div_one, lift_fst_assoc, lift_snd, Category.assoc, hfx]
    rw [pairing, show toUnit J ≫ η = (1 : J ⟶ J) from rfl, _root_.one_mul, Hom.one_def,
      along_toUnit_comp, _root_.one_mul, div_self']
  rw [along_div, along_pairing, div_eq_one, whiskerLeft_fst_assoc, whiskerLeft_snd,
    toUnit_unique (snd X (𝟙_ _)) (toUnit _)]
  obtain ⟨l, hl, hpair⟩ := exists_pairing_eq_prod hadd hgen hΛ s
  rw [hpair, ← hl]
  clear hl hpair
  have hy : ∀ y : 𝟙_ _ ⟶ X,
      along (lift (toUnit (X ⊗ 𝟙_ _) ≫ y) (fst X (𝟙_ _) ≫ f)) u =
        along (lift (fst X (𝟙_ _)) (toUnit _ ≫ y ≫ f)) u := fun y ↦ by
    have := congrArg (along (fst X (𝟙_ _))) (hsym y)
    simpa only [along_along, comp_lift, ← Category.assoc, comp_toUnit, Category.comp_id] using this
  simp only [hy]
  have hhead : ∀ b : 𝟙_ _ ⟶ J, along (X ◁ b) u =
      along (lift (fst X (𝟙_ _)) (toUnit _ ≫ b)) u := fun b ↦ by
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [toUnit_unique (snd X (𝟙_ _)) (toUnit _)]
  rw [hhead]
  induction l with
  | nil => simp [comp_one, along_lift_one hadd]
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, comp_mul, hadd, ih]

end AlgebraicGeometry.Autoduality
