import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension
import Canon.TensorCat.IsingModular

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

/-- Labels of the simple objects of the explicit Ising category: `δ a` for `a ∈ ℤ/2`, and `X`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Remark B.6(ii).
Catalogue: qt-con-explicit-construction-of-an-ising-category-with-prescribed. -/
inductive IsingLabel
  /-- The invertible simple object `δ_a`. -/
  | δ (a : ZMod 2)
  /-- The non-invertible simple object `X`. -/
  | X

/-- The Ising fusion rule: `c` occurs in `a ⊗ b`, where `δ_a ⊗ δ_b = δ_{a+b}`,
`δ_a ⊗ X = X = X ⊗ δ_a`, and `X ⊗ X = δ_0 ⊕ δ_1`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Remark B.6(ii).
Catalogue: qt-con-explicit-construction-of-an-ising-category-with-prescribed. -/
def IsingLabel.fuses : IsingLabel → IsingLabel → IsingLabel → Bool
  | .δ a, .δ b, .δ c => decide (a + b = c)
  | .δ _, .X, .X => true
  | .X, .δ _, .X => true
  | .X, .X, .δ _ => true
  | _, _, _ => false

/-- The F-symbol `F^{abc}_d[n, m]` of the explicit Ising category `I_λ`: the entry of the
associator `(a ⊗ b) ⊗ c → a ⊗ (b ⊗ c)` from the summand through `n ⊂ a ⊗ b` to the summand
through `m ⊂ b ⊗ c`, on the `d`-isotypic part. It is `(−1)^{st}` on `(δ_s X) δ_t → X` and on
`(X δ_s) X → δ_t`, and `(−1)^{st} λ⁻¹` on `(X X) X → X` with `n = δ_s`, `m = δ_t`. It is `1` on
the other admissible labels and `0` off them.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Remark B.6(ii).
Catalogue: qt-con-explicit-construction-of-an-ising-category-with-prescribed. -/
def isingFSymbol {k : Type w} [Field k] (l : k) :
    IsingLabel → IsingLabel → IsingLabel → IsingLabel → IsingLabel → IsingLabel → k
  | .X, .X, .X, .X, .δ s, .δ t => (if s * t = 1 then -1 else 1) * l⁻¹
  | .X, .δ s, .X, .δ t, .X, .X => if s * t = 1 then -1 else 1
  | .δ s, .X, .δ t, .X, .X, .X => if s * t = 1 then -1 else 1
  | a, b, c, d, n, m =>
    if a.fuses b n && n.fuses c d && b.fuses c m && a.fuses m d then 1 else 0

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- The explicit Ising category `I_λ` with prescribed `λ`, as a structure on `C`: `C` is an
Ising category with simple objects `δ_a` (`a ∈ ℤ/2`) and `X`, `δ_a ⊗ δ_b ≅ δ_{a+b}`,
`δ_a ⊗ X ≅ X ≅ X ⊗ δ_a`, and `X ⊗ X = δ_0 ⊕ δ_1`. In these coordinates its associator is
`(−1)^{ab}` on `(δ_a X) δ_b` and on `(X δ_a) X`, and `(−1)^{ab} λ⁻¹` on `(X X) X`
(`isingFSymbol`). On the remaining five shapes it is the identity.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Remark B.6(ii).
Catalogue: qt-con-explicit-construction-of-an-ising-category-with-prescribed. -/
structure ExplicitIsingStructure (l : k) where
  /-- `C` is an Ising category. -/
  isIsing : IsIsingFusion k C
  /-- The invertible simple objects `δ_a`. -/
  δ : ZMod 2 → C
  /-- The non-invertible simple object `X`. -/
  X : C
  /-- Each `δ_a` is simple. -/
  simple_δ : ∀ a, Simple (δ a)
  /-- `X` is simple. -/
  simple_X : Simple X
  /-- `δ_a ⊗ δ_b ≅ δ_{a+b}`. -/
  mulIso : ∀ a b, δ a ⊗ δ b ≅ δ (a + b)
  /-- `δ_a ⊗ X ≅ X`. -/
  leftIso : ∀ a, δ a ⊗ X ≅ X
  /-- `X ⊗ δ_a ≅ X`. -/
  rightIso : ∀ a, X ⊗ δ a ≅ X
  /-- The injections `δ_a → X ⊗ X`. -/
  ι : ∀ a, δ a ⟶ X ⊗ X
  /-- The projections `X ⊗ X → δ_a`. -/
  π : ∀ a, X ⊗ X ⟶ δ a
  /-- `π_a ∘ ι_a = id`. -/
  ι_π_self : ∀ a, ι a ≫ π a = 𝟙 (δ a)
  /-- `π_b ∘ ι_a = 0` for `a ≠ b`. -/
  ι_π_ne : ∀ a b, a ≠ b → ι a ≫ π b = 0
  /-- `Σ_a ι_a ∘ π_a = id_{X ⊗ X}`. -/
  sum_π_ι : ∑ a, π a ≫ ι a = 𝟙 (X ⊗ X)
  /-- The associator on `(δ_a δ_b) δ_c` is the identity. -/
  assoc_δδδ : ∀ a b c, (α_ (δ a) (δ b) (δ c)).hom ≫ δ a ◁ (mulIso b c).hom ≫
      (mulIso a (b + c)).hom =
    (mulIso a b).hom ▷ δ c ≫ (mulIso (a + b) c).hom ≫ eqToHom (congrArg δ (add_assoc a b c))
  /-- The associator on `(δ_a δ_b) X` is the identity. -/
  assoc_δδX : ∀ a b, (α_ (δ a) (δ b) X).hom ≫ δ a ◁ (leftIso b).hom ≫ (leftIso a).hom =
    (mulIso a b).hom ▷ X ≫ (leftIso (a + b)).hom
  /-- The associator on `(δ_a X) δ_b` is `(−1)^{ab}`. -/
  assoc_δXδ : ∀ a b, (α_ (δ a) X (δ b)).hom ≫ δ a ◁ (rightIso b).hom ≫ (leftIso a).hom =
    isingFSymbol l (.δ a) .X (.δ b) .X .X .X • ((leftIso a).hom ▷ δ b ≫ (rightIso b).hom)
  /-- The associator on `(X δ_a) δ_b` is the identity. -/
  assoc_Xδδ : ∀ a b, (α_ X (δ a) (δ b)).hom ≫ X ◁ (mulIso a b).hom ≫ (rightIso (a + b)).hom =
    (rightIso a).hom ▷ δ b ≫ (rightIso b).hom
  /-- The associator on `(δ_a X) X` is the identity. -/
  assoc_δXX : ∀ a b, ι (a + b) ≫ (leftIso a).inv ▷ X ≫ (α_ (δ a) X X).hom =
    (mulIso a b).inv ≫ δ a ◁ ι b
  /-- The associator on `(X X) δ_a` is the identity. -/
  assoc_XXδ : ∀ a b, ι b ▷ δ a ≫ (α_ X X (δ a)).hom ≫ X ◁ (rightIso a).hom =
    (mulIso b a).hom ≫ ι (b + a)
  /-- The associator on `(X δ_a) X` is `(−1)^{ab}` on `δ_b`. -/
  assoc_XδX : ∀ a, (rightIso a).inv ▷ X ≫ (α_ X (δ a) X).hom ≫ X ◁ (leftIso a).hom =
    ∑ b, isingFSymbol l .X (.δ a) .X (.δ b) .X .X • (π b ≫ ι b)
  /-- The associator on `(X X) X` has entries `(−1)^{ab} λ⁻¹`. -/
  assoc_XXX : ∀ a b, ι a ▷ X ≫ (α_ X X X).hom ≫ X ◁ π b =
    isingFSymbol l .X .X .X .X (.δ a) (.δ b) • ((leftIso a).hom ≫ (rightIso b).inv)

variable {C} in
/-- The invariant `λ(I)` of a self-dual object: for `φ : X ≅ X*`, the composite
`𝟙 → X ⊗ X* → X* ⊗ X → 𝟙` of `coev_X`, `φ ⊗ φ⁻¹` and `ev_X`, in `End(𝟙)`. For the
non-invertible simple object `X` of an Ising category it is `λ(I) ∈ End(𝟙) = k`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, p. 81, formula (141).
Catalogue: qt-con-the-invariant-i-of-an-ising-category. -/
def selfDualInvariant {X : C} [HasRightDual X] (φ : X ≅ Xᘁ) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Xᘁ ≫ (φ.hom ⊗ₘ φ.inv) ≫ ε_ X Xᘁ

end MonoidalCategory

end CategoryTheory
