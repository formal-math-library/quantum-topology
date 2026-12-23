import Canon.Lemmas.ComplementaryLemmas.WeilPairing.ClassFactor
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommMon_

/-!
# The Weil pairing of a commutative group scheme with line bundles

Let `A` be a commutative group scheme over `B` and `S` a scheme over `B` such that all global
functions of `A × S` come from `S`. Let `x` be an `S`-point of `A` with `x^n = 1` and `c` a class of
line bundles on `A × S` whose inverse image under multiplication by `n` is trivial. Translation by
`x` is a symmetry of this covering, so it carries a trivialisation `g` to another one, and the
invertible function `g/(g ∘ t_x)` on `S` is the value `e_n(x, c)` of the Weil pairing.

## Main definitions and results

* `ComplementaryLemmas.WeilPairing.translate`, `ComplementaryLemmas.WeilPairing.power`: translation by a point
  and multiplication by an integer on `A × S`.
* `ComplementaryLemmas.WeilPairing.value`: the value `e_n(x, c)`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {B : Scheme.{u}} {A A' S S' : Over B} [GrpObj A] [GrpObj A']

/-- Translation by an `S`-point of `A` on `A × S`. -/
def translate (x : S ⟶ A) : A ⊗ S ⟶ A ⊗ S :=
  lift (fst A S * (snd A S ≫ x)) (snd A S)

variable (A S) in
/-- The power map on the first factor of `A × S`. -/
def power (n : ℕ) : A ⊗ S ⟶ A ⊗ S :=
  (𝟙 A ^ n) ▷ S

@[reassoc (attr := simp)]
theorem translate_fst (x : S ⟶ A) : translate x ≫ fst A S = fst A S * (snd A S ≫ x) :=
  lift_fst _ _

@[reassoc (attr := simp)]
theorem translate_snd (x : S ⟶ A) : translate x ≫ snd A S = snd A S :=
  lift_snd _ _

@[reassoc (attr := simp)]
theorem power_fst (n : ℕ) : power A S n ≫ fst A S = fst A S ^ n := by
  rw [power, whiskerRight_fst, MonObj.comp_pow, Category.comp_id]

@[reassoc (attr := simp)]
theorem power_snd (n : ℕ) : power A S n ≫ snd A S = snd A S :=
  whiskerRight_snd _ _

theorem translate_one : translate (1 : S ⟶ A) = 𝟙 _ := by
  ext <;> simp

theorem translate_mul (x y : S ⟶ A) : translate (x * y) = translate x ≫ translate y := by
  ext1 <;> simp [MonObj.comp_mul, _root_.mul_assoc]

theorem power_mul (m n : ℕ) : power A S (m * n) = power A S m ≫ power A S n := by
  ext1 <;> simp [MonObj.comp_pow, pow_mul]

/-- Translation by a point followed by a power. -/
theorem translate_power [IsCommMonObj A] (x : S ⟶ A) (n : ℕ) :
    translate x ≫ power A S n = power A S n ≫ translate (x ^ n) := by
  ext1 <;> simp [MonObj.comp_pow, MonObj.comp_mul, mul_pow]

/-- Translation by a point of order dividing `n` is a symmetry of multiplication by `n`. -/
theorem translate_comp_power [IsCommMonObj A] {x : S ⟶ A} {n : ℕ} (hx : x ^ n = 1) :
    translate x ≫ power A S n = power A S n := by
  rw [translate_power, hx, translate_one, Category.comp_id]

theorem translate_left_comp_power [IsCommMonObj A] {x : S ⟶ A} {n : ℕ} (hx : x ^ n = 1) :
    (translate x).left ≫ (power A S n).left = (power A S n).left := by
  rw [← Over.comp_left, translate_comp_power hx]

variable (A S) in
/-- The zero section of `A × S` over `S`. -/
def zeroSection : S ⟶ A ⊗ S :=
  lift 1 (𝟙 S)

@[reassoc (attr := simp)]
theorem zeroSection_fst : zeroSection A S ≫ fst A S = 1 :=
  lift_fst _ _

@[reassoc (attr := simp)]
theorem zeroSection_snd : zeroSection A S ≫ snd A S = 𝟙 S :=
  lift_snd _ _

variable (A S) in
/-- All global functions of `A × S` come from `S`. -/
def HasBaseFunctions : Prop :=
  Function.Surjective (snd A S).left.appTop

omit [GrpObj A] in
/-- A morphism over `S` fixes the global functions of `A × S`. -/
theorem HasBaseFunctions.appTop_eq (h : HasBaseFunctions A S) {t : A ⊗ S ⟶ A ⊗ S}
    (ht : t ≫ snd A S = snd A S) (a : Γ((A ⊗ S).left, ⊤)) : t.left.appTop a = a := by
  obtain ⟨b, rfl⟩ := h a
  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, ht]

variable [IsCommMonObj A] [IsCommMonObj A']

/-- **The Weil pairing** `e_n(x, c)` of a point `x` of `A` with `x^n = 1` and a class `c` of line
bundles on `A × S` with trivial inverse image under multiplication by `n`. -/
def value {x : S ⟶ A} {n : ℕ} (hx : x ^ n = 1) {c : (A ⊗ S).left.LineClass}
    (hc : LineClass.along (power A S n) c = 1) : Γ(S.left, ⊤)ˣ :=
  Units.map (zeroSection A S).left.appTop.hom.toMonoidHom
    (classFactor (translate_left_comp_power hx) hc)⁻¹

omit [IsCommMonObj A] in
theorem HasBaseFunctions.translate_appTop (h : HasBaseFunctions A S) (x : S ⟶ A)
    (a : Γ((A ⊗ S).left, ⊤)) : (translate x).left.appTop a = a :=
  h.appTop_eq (translate_snd x) a

/-- The pairing is multiplicative in the line bundle. -/
theorem value_mul_right (h : HasBaseFunctions A S) {x : S ⟶ A} {n : ℕ} (hx : x ^ n = 1)
    {c d : (A ⊗ S).left.LineClass} (hc : LineClass.along (power A S n) c = 1)
    (hd : LineClass.along (power A S n) d = 1)
    (hcd : LineClass.along (power A S n) (c * d) = 1) :
    value hx hcd = value hx hc * value hx hd := by
  rw [value, classFactor_mul _ (h.translate_appTop x) hc hd hcd, mul_inv, map_mul]
  rfl

/-- The pairing is multiplicative in the point. -/
theorem value_mul_left (h : HasBaseFunctions A S) {x y : S ⟶ A} {n : ℕ} (hx : x ^ n = 1)
    (hy : y ^ n = 1) (hxy : (x * y) ^ n = 1) {c : (A ⊗ S).left.LineClass}
    (hc : LineClass.along (power A S n) c = 1) :
    value hxy hc = value hx hc * value hy hc := by
  have hcomp : ((translate x).left ≫ (translate y).left) ≫ (power A S n).left =
      (power A S n).left := by
    rw [Category.assoc, translate_left_comp_power hy, translate_left_comp_power hx]
  have key : classFactor (translate_left_comp_power hxy) hc = classFactor hcomp hc := by
    have : ∀ {t t' : (A ⊗ S).left ⟶ (A ⊗ S).left} (ht : t ≫ (power A S n).left = (power A S n).left)
        (ht' : t' ≫ (power A S n).left = (power A S n).left), t = t' →
          classFactor ht hc = classFactor ht' hc := fun ht ht' h => by subst h; rfl
    exact this _ _ (by rw [translate_mul, Over.comp_left])
  rw [value, key, classFactor_comp (translate_left_comp_power hx) (h.translate_appTop x)
    (translate_left_comp_power hy) (h.translate_appTop y), mul_inv, map_mul]
  rfl

/-- The pairing under a map of coverings that carries translation by `x'` to translation by `x`. -/
theorem value_of_square (h : HasBaseFunctions A S) (h' : HasBaseFunctions A' S') {x : S ⟶ A}
    {x' : S' ⟶ A'} {n n' : ℕ} (hx : x ^ n = 1) (hx' : x' ^ n' = 1) (φ ψ : A' ⊗ S' ⟶ A ⊗ S)
    (g : S' ⟶ S) (hφ : φ ≫ power A S n = power A' S' n' ≫ ψ)
    (hφx : translate x' ≫ φ = φ ≫ translate x)
    (hφ₀ : zeroSection A' S' ≫ φ = g ≫ zeroSection A S) {c : (A ⊗ S).left.LineClass}
    (hc : LineClass.along (power A S n) c = 1)
    (hc' : LineClass.along (power A' S' n') (LineClass.along ψ c) = 1) :
    value hx' hc' = Units.map g.left.appTop.hom.toMonoidHom (value hx hc) := by
  have h₀ : (zeroSection A' S').left ≫ φ.left = g.left ≫ (zeroSection A S).left := by
    rw [← Over.comp_left, hφ₀, Over.comp_left]
  have hb := classFactor_base (g := φ.left) (h := ψ.left)
    (by rw [← Over.comp_left, hφ, Over.comp_left]) (translate_left_comp_power hx)
    (h.translate_appTop x) (translate_left_comp_power hx') (h'.translate_appTop x')
    (by rw [← Over.comp_left, hφx, Over.comp_left]) hc hc'
  rw [value, hb, value, ← map_inv]
  refine Units.ext ?_
  change (φ.left.appTop ≫ (zeroSection A' S').left.appTop) _ =
    ((zeroSection A S).left.appTop ≫ g.left.appTop) _
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h₀]

theorem value_congr {x y : S ⟶ A} {m n : ℕ} (hxy : x = y) (hmn : m = n) (hx : x ^ m = 1)
    (hy : y ^ n = 1) {c d : (A ⊗ S).left.LineClass} (hcd : c = d)
    (hc : LineClass.along (power A S m) c = 1) (hd : LineClass.along (power A S n) d = 1) :
    value hx hc = value hy hd := by
  subst hxy hmn hcd
  rfl

/-- **Change of the base**: `e_n(g^*x, g^*c) = g^* e_n(x, c)`. -/
theorem value_comp (h : HasBaseFunctions A S) (h' : HasBaseFunctions A S') (g : S' ⟶ S) {x : S ⟶ A}
    {n : ℕ} (hx : x ^ n = 1) (hgx : (g ≫ x) ^ n = 1) {c : (A ⊗ S).left.LineClass}
    (hc : LineClass.along (power A S n) c = 1)
    (hgc : LineClass.along (power A S' n) (LineClass.along (A ◁ g) c) = 1) :
    value hgx hgc = Units.map g.left.appTop.hom.toMonoidHom (value hx hc) := by
  refine value_of_square h h' hx hgx (A ◁ g) (A ◁ g) g ?_ ?_ ?_ hc hgc
  · ext1 <;> simp [MonObj.comp_pow]
  · ext1 <;> simp [MonObj.comp_mul]
  · ext1 <;> simp

/-- **Functoriality**: `e_n(f(x), c) = e_n(x, f^*c)` for a homomorphism `f`. -/
theorem value_hom (h : HasBaseFunctions A S) (h' : HasBaseFunctions A' S) (f : A' ⟶ A) [IsMonHom f]
    {x : S ⟶ A'} {n : ℕ} (hx : x ^ n = 1) (hfx : (x ≫ f) ^ n = 1) {c : (A ⊗ S).left.LineClass}
    (hc : LineClass.along (power A S n) c = 1)
    (hfc : LineClass.along (power A' S n) (LineClass.along (f ▷ S) c) = 1) :
    value hx hfc = value hfx hc := by
  refine (value_of_square h h' hfx hx (f ▷ S) (f ▷ S) (𝟙 S) ?_ ?_ ?_ hc hfc).trans ?_
  · ext1 <;> simp [MonObj.comp_pow, MonObj.pow_comp]
  · ext1 <;> simp [MonObj.comp_mul, MonObj.mul_comp]
  · ext1 <;> simp [MonObj.one_comp]
  · refine Units.ext ?_
    change (𝟙 S : S ⟶ S).left.appTop _ = _
    rw [Over.id_left, Scheme.Hom.id_appTop]
    rfl

/-- **Compatibility of the levels**: `e_{mn}(x, c) = e_m(x^n, c)` for a class with trivial inverse
image under multiplication by `m`. -/
theorem value_mul_level (h : HasBaseFunctions A S) {x : S ⟶ A} {m n : ℕ} (hx : x ^ (n * m) = 1)
    (hxn : (x ^ n) ^ m = 1) {c : (A ⊗ S).left.LineClass}
    (hc : LineClass.along (power A S m) c = 1)
    (hc' : LineClass.along (power A S (n * m)) c = 1) : value hx hc' = value hxn hc := by
  have hc'' : LineClass.along (power A S (n * m)) (LineClass.along (𝟙 (A ⊗ S)) c) = 1 := by
    rw [LineClass.along_along, Category.comp_id, hc']
  rw [← value_congr rfl rfl hx hx (LineClass.pullback_id c) hc'' hc']
  refine (value_of_square h h hxn hx (power A S n) (𝟙 _) (𝟙 S) ?_ ?_ ?_ hc hc'').trans ?_
  · rw [Category.comp_id, power_mul]
  · exact translate_power x n
  · ext1 <;> simp [MonObj.comp_pow]
  · refine Units.ext ?_
    change (𝟙 S : S ⟶ S).left.appTop _ = _
    rw [Over.id_left, Scheme.Hom.id_appTop]
    rfl

end ComplementaryLemmas.WeilPairing
