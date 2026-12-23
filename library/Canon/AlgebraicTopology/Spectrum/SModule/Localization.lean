import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe v u
open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace CategoryTheory.Pretriangulated

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The `R`-module sphere `S^n_R = R⟦n⟧`, `R = 𝟙_ C`, for `n ∈ ℤ`; `R_n = (S^n_R ⟶ R)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §10, eqs.
(10)–(11); §6 eq. (5); Blumberg, Mandell, Localization for THH(ku), arXiv:1111.4003.
Catalogue: ht-con-suspension-of-a-module-spectrum-and-multiplication-by-a-homo. -/
abbrev unitSphere (n : ℤ) : C := (𝟙_ C)⟦n⟧

variable {C}

/-- The `R`-module suspension `Σⁿ M = S^n_R ∧_R M`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §10, eqs.
(10)–(11); §6 eq. (5); Blumberg, Mandell, Localization for THH(ku), arXiv:1111.4003.
Catalogue: ht-con-suspension-of-a-module-spectrum-and-multiplication-by-a-homo. -/
abbrev sphereSuspension (n : ℤ) (M : C) : C := unitSphere C n ⊗ M

/-- Multiplication by `x ∈ R_n`, the map `x ∧_R id : Σⁿ M = S^n_R ∧_R M → R ∧_R M ≅ M`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §10, eqs.
(10)–(11); §6 eq. (5); Blumberg, Mandell, Localization for THH(ku), arXiv:1111.4003.
Catalogue: ht-con-suspension-of-a-module-spectrum-and-multiplication-by-a-homo. -/
def homotopyAct {n : ℤ} (x : unitSphere C n ⟶ 𝟙_ C) (M : C) : sphereSuspension n M ⟶ M :=
  x ▷ M ≫ (λ_ M).hom

/-- The cofibre `Cf` of `f : X → Y`: the third vertex of a chosen distinguished triangle on `f`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.4.
See more: Groth, A short course on ∞-categories, arXiv:1007.2925; Lurie, Higher Algebra, Lemma
1.1.2.13; Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.3.
Catalogue: ht-def-cofiber-of-multiplication-by-an-element-on-a-module-spectrum. -/
def cofiber {X Y : C} (f : X ⟶ Y) : C := (distinguished_cocone_triangle f).choose

/-- The map `Y → Cf` of the chosen distinguished triangle `X → Y → Cf → X⟦1⟧` on `f`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.4.
See more: Groth, A short course on ∞-categories, arXiv:1007.2925; Lurie, Higher Algebra, Lemma
1.1.2.13; Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.3.
Catalogue: ht-def-cofiber-of-multiplication-by-an-element-on-a-module-spectrum. -/
def cofiberπ {X Y : C} (f : X ⟶ Y) : Y ⟶ cofiber f :=
  (distinguished_cocone_triangle f).choose_spec.choose

/-- `M/xM`, the cofibre of `x : Σⁿ M → M`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.3.
Catalogue: ht-def-cofiber-of-multiplication-by-an-element-on-a-module-spectrum. -/
def quotientBy {n : ℤ} (x : unitSphere C n ⟶ 𝟙_ C) (M : C) : C := cofiber (homotopyAct x M)

/-- The canonical map `p : M → M/xM`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.3.
Catalogue: ht-def-cofiber-of-multiplication-by-an-element-on-a-module-spectrum. -/
def quotientByMap {n : ℤ} (x : unitSphere C n ⟶ 𝟙_ C) (M : C) : M ⟶ quotientBy x M :=
  cofiberπ (homotopyAct x M)

/-- `M/(x₁, …, xₖ)M = N/xₖN`, `N = M/(x₁, …, xₖ₋₁)M`: quotient by `x₁` first.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.3.
Catalogue: ht-def-cofiber-of-multiplication-by-an-element-on-a-module-spectrum. -/
def quotientByList (M : C) (xs : List (Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C)) : C :=
  xs.foldl (fun N x => quotientBy x.2 N) M

/-- The shift `∐ Xᵢ → ∐ Xᵢ` of `X₀ → X₁ → ⋯`: `fᵢ` from the `i`-th to the `(i+1)`-st summand.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.4.
See more: Groth, A short course on ∞-categories, arXiv:1007.2925; Lurie, Higher Algebra, Lemma
1.1.2.13; Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.3.
Catalogue: ht-def-cofiber-of-multiplication-by-an-element-on-a-module-spectrum. -/
def telescopeShift [HasCoproductsOfShape ℕ C] (X : ℕ → C) (f : ∀ i, X i ⟶ X (i + 1)) : ∐ X ⟶ ∐ X :=
  Sigma.desc fun i => f i ≫ Sigma.ι X (i + 1)

/-- The telescope of `X₀ → X₁ → ⋯`: the cofibre of `1 − shift : ∐ Xᵢ → ∐ Xᵢ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.4.
See more: Groth, A short course on ∞-categories, arXiv:1007.2925; Lurie, Higher Algebra, Lemma
1.1.2.13; Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.3.
Catalogue: ht-def-cofiber-of-multiplication-by-an-element-on-a-module-spectrum. -/
def telescope [HasCoproductsOfShape ℕ C] (X : ℕ → C) (f : ∀ i, X i ⟶ X (i + 1)) : C :=
  cofiber (𝟙 (∐ X) - telescopeShift X f)

/-- The inclusion `Xᵢ → Tel(X, f)` of the `i`-th stage.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.4.
See more: Groth, A short course on ∞-categories, arXiv:1007.2925; Lurie, Higher Algebra, Lemma
1.1.2.13; Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.3.
Catalogue: ht-def-cofiber-of-multiplication-by-an-element-on-a-module-spectrum. -/
def telescopeι [HasCoproductsOfShape ℕ C] (X : ℕ → C) (f : ∀ i, X i ⟶ X (i + 1)) (i : ℕ) :
    X i ⟶ telescope X f :=
  Sigma.ι X i ≫ cofiberπ (𝟙 (∐ X) - telescopeShift X f)

/-- The stages `M/(x₁, …, xₖ)M` of `X = (xᵢ)`, stage `0` being `M`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.3.
Catalogue: ht-def-cofiber-of-multiplication-by-an-element-on-a-module-spectrum. -/
def quotientByStage (X : ℕ → Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C) (M : C) : ℕ → C
  | 0 => M
  | k + 1 => quotientBy (X k).2 (quotientByStage X M k)

/-- `M/XM` for a countable sequence `X`: the telescope of the `M/(x₁, …, xₖ)M` along the maps `p`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.3.
Catalogue: ht-def-cofiber-of-multiplication-by-an-element-on-a-module-spectrum. -/
def quotientBySeq [HasCoproductsOfShape ℕ C] (X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C) (M : C) : C :=
  telescope (quotientByStage X M) fun k => quotientByMap (X k).2 (quotientByStage X M k)

/-- `x ∈ R_n` is not a zero divisor on `π_*(N)`: `x : π_k(Σⁿ N) → π_k(N)` is injective for all `k`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §10, eqs.
(13)–(15); Darmon, Diamond, Taylor, Fermat's Last Theorem.
Catalogue: ht-def-quotient-m-im-by-an-ideal-generated-by-a-regular-sequence. -/
def IsNonZeroDivisorOn {n : ℤ} (x : unitSphere C n ⟶ 𝟙_ C) (N : C) : Prop :=
  ∀ k : ℤ, Function.Injective fun f : unitSphere C k ⟶ sphereSuspension n N => f ≫ homotopyAct x N

/-- `(x₁, …, xₖ)` is regular on `π_*(M)`: `xᵢ` is not a zero divisor on `π_*(M/(x₁, …, xᵢ₋₁)M)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §10, eqs.
(13)–(15); Darmon, Diamond, Taylor, Fermat's Last Theorem.
Catalogue: ht-def-quotient-m-im-by-an-ideal-generated-by-a-regular-sequence. -/
def IsRegularOn : C → List (Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C) → Prop
  | _, [] => True
  | M, x :: xs => IsNonZeroDivisorOn x.2 M ∧ IsRegularOn (quotientBy x.2 M) xs

/-- The product `x·y = x ∘ Σᵃ y : S^{a+b}_R → R` of `x ∈ R_a`, `y ∈ R_b` in `π_*(R)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §10, eqs.
(13)–(15).
Catalogue: ht-def-quotient-m-im-by-an-ideal-generated-by-a-regular-sequence. -/
def homotopyMul {a b : ℤ} (x : unitSphere C a ⟶ 𝟙_ C) (y : unitSphere C b ⟶ 𝟙_ C) :
    unitSphere C (a + b) ⟶ 𝟙_ C :=
  (shiftFunctorAdd' C b a (a + b) (add_comm b a)).hom.app (𝟙_ C) ≫ y⟦a⟧' ≫ x

/-- The homogeneous ideal of `π_*(R)` generated by `X`, as a predicate on elements of each degree.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §10, eqs.
(13)–(15).
Catalogue: ht-def-quotient-m-im-by-an-ideal-generated-by-a-regular-sequence. -/
inductive HomotopyIdealSpan (X : List (Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C)) :
    ∀ n : ℤ, (unitSphere C n ⟶ 𝟙_ C) → Prop
  | of (x : Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C) : x ∈ X → HomotopyIdealSpan X x.1 x.2
  | zero (n : ℤ) : HomotopyIdealSpan X n 0
  | add {n : ℤ} {a b : unitSphere C n ⟶ 𝟙_ C} :
      HomotopyIdealSpan X n a → HomotopyIdealSpan X n b → HomotopyIdealSpan X n (a + b)
  | mul {m n : ℤ} (r : unitSphere C m ⟶ 𝟙_ C) {a : unitSphere C n ⟶ 𝟙_ C} :
      HomotopyIdealSpan X n a → HomotopyIdealSpan X (m + n) (homotopyMul r a)

/-- `M/IM := M/XM`, `X` a regular sequence on `π_*(M)` generating `I` (independent of `X`: V.2.10).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §10, eqs.
(13)–(15).
Catalogue: ht-def-quotient-m-im-by-an-ideal-generated-by-a-regular-sequence. -/
def quotientByIdeal (M : C) (I : ∀ n : ℤ, Set (unitSphere C n ⟶ 𝟙_ C))
    (X : List (Σ n, unitSphere C n ⟶ 𝟙_ C))
    (_hX : IsRegularOn M X ∧ ∀ n a, a ∈ I n ↔ HomotopyIdealSpan X n a) : C :=
  quotientByList M X

/-- A countable sequence `X = (xᵢ)` is regular on `π_*(M)`: every finite prefix `(x₁, …, xₖ)` is.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §10, eqs.
(13)–(15); Darmon, Diamond, Taylor, Fermat's Last Theorem.
Catalogue: ht-def-quotient-m-im-by-an-ideal-generated-by-a-regular-sequence. -/
def IsRegularSeqOn (M : C) (X : ℕ → Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C) : Prop :=
  ∀ k : ℕ, IsRegularOn M ((List.range k).map X)

/-- `M/IM := M/XM`, `X` a countable regular sequence on `π_*(M)` whose range generates `I`: `I`
is the union of the ideals generated by the prefixes `(x₁, …, xₖ)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §10, eqs.
(13)–(15); Darmon, Diamond, Taylor, Fermat's Last Theorem.
Catalogue: ht-def-quotient-m-im-by-an-ideal-generated-by-a-regular-sequence. -/
def quotientByIdealSeq [HasCoproductsOfShape ℕ C] (M : C) (I : ∀ n : ℤ, Set (unitSphere C n ⟶ 𝟙_ C))
    (X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C)
    (_hX : IsRegularSeqOn M X ∧
      ∀ n a, a ∈ I n ↔ ∃ k : ℕ, HomotopyIdealSpan ((List.range k).map X) n a) : C :=
  quotientBySeq X M

/-- The degrees `-qᵢ` of the stages `S^{-qᵢ}_R ∧_R M` of `M[X⁻¹]`: `q₀ = 0`, `qᵢ₊₁ = qᵢ + nᵢ₊₁`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.12.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.5 and eq. (16).
Catalogue: ht-def-telescope-localization-of-a-module-spectrum. -/
def localizationDegree (y : ℕ → Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C) : ℕ → ℤ
  | 0 => 0
  | i + 1 => localizationDegree y i - (y i).1

/-- `yᵢ₊₁ ∈ R_n` as the map of spheres `S^{-qᵢ}_R ≅ Σⁿ S^{-qᵢ₊₁}_R → S^{-qᵢ₊₁}_R`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.12.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.5 and eq. (16).
Catalogue: ht-def-telescope-localization-of-a-module-spectrum. -/
def localizationStageMap (y : ℕ → Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C) (i : ℕ) :
    unitSphere C (localizationDegree y i) ⟶ unitSphere C (localizationDegree y (i + 1)) :=
  (shiftFunctorAdd' C (y i).1 _ _ (by simp only [localizationDegree]; omega)).hom.app (𝟙_ C) ≫
    (y i).2⟦localizationDegree y (i + 1)⟧'

/-- The telescope of `S^{-qᵢ}_R ∧_R M → S^{-qᵢ₊₁}_R ∧_R M` along any sequence `(yᵢ)` in `R_*`
(EKMM (1.11)). No cofinality is assumed here; the localization is `homotopyLocalization`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.12.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.5.
Catalogue: ht-def-telescope-localization-of-a-module-spectrum. -/
def telescopeLocalization [HasCoproductsOfShape ℕ C] (y : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C) (M : C) :
    C :=
  telescope (fun i => sphereSuspension (localizationDegree y i) M)
    fun i => localizationStageMap y i ▷ M

/-- The map `λ : M ≅ S⁰_R ∧_R M → telescopeLocalization y M`, inclusion of the initial stage.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.12.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.5 and eq. (16).
Catalogue: ht-def-telescope-localization-of-a-module-spectrum. -/
def telescopeLocalizationMap [HasCoproductsOfShape ℕ C]
    (y : ℕ → Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C) (M : C) : M ⟶ telescopeLocalization y M :=
  (λ_ M).inv ≫ (shiftFunctorZero C ℤ).inv.app (𝟙_ C) ▷ M ≫
    telescopeι (fun i => sphereSuspension (localizationDegree y i) M)
      (fun i => localizationStageMap y i ▷ M) 0

/-- The product `x₁⋯xₖ ∈ R_*` of the first `k` terms of `X = (xᵢ)`; the empty product is `1 ∈ R₀`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.12.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.5.
Catalogue: ht-def-telescope-localization-of-a-module-spectrum. -/
def homotopyPrefixProd (X : ℕ → Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C) : ℕ → Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C
  | 0 => ⟨0, (shiftFunctorZero C ℤ).hom.app (𝟙_ C)⟩
  | k + 1 => ⟨_, homotopyMul (homotopyPrefixProd X k).2 (X k).2⟩

/-- EKMM's cofinal sequence of products of `X = (xᵢ)`: `y₁ = x₁`, `yᵢ = x₁⋯xᵢ·yᵢ₋₁` (from `0` here).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.12.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.5.
Catalogue: ht-def-telescope-localization-of-a-module-spectrum. -/
def localizationSeq (X : ℕ → Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C) : ℕ → Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C
  | 0 => X 0
  | i + 1 => ⟨_, homotopyMul (homotopyPrefixProd X (i + 2)).2 (localizationSeq X i).2⟩

/-- `M[X⁻¹]` for a countable `X = (xᵢ) ⊆ R_*`: the telescope along the cofinal `localizationSeq X`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.12.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.5 and eq. (16).
Catalogue: ht-def-telescope-localization-of-a-module-spectrum. -/
def homotopyLocalization [HasCoproductsOfShape ℕ C] (X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C) (M : C) :
    C :=
  telescopeLocalization (localizationSeq X) M

/-- The natural map `λ : M → M[X⁻¹]`, inclusion of the initial stage `M ≅ S⁰_R ∧_R M`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.1.12.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.5 and eq. (16).
Catalogue: ht-def-telescope-localization-of-a-module-spectrum. -/
def homotopyLocalizationMap [HasCoproductsOfShape ℕ C]
    (X : ℕ → Σ n : ℤ, unitSphere C n ⟶ 𝟙_ C) (M : C) : M ⟶ homotopyLocalization X M :=
  telescopeLocalizationMap (localizationSeq X) M

/-- A product `m` on `A/xA` is *canonical*: for an `A/xA ≅ (R/x) ∧_R A` carrying `p` to `p ∧ 1`, it
is `(R/x ∧ A) ∧ (R/x ∧ A) → (R/x ∧ R/x) ∧ (A ∧ A) → R/x ∧ A` via `φ ∧ μ`, `μ` the product on `A`,
`φ` a product on `R/x` with two-sided unit `p` (a product of EKMM V.2.6).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.3.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §11, before
Theorem 11.5.
Catalogue: ht-def-canonical-product-on-a-xa. -/
def IsCanonicalProduct [BraidedCategory C] {n : ℤ} (x : unitSphere C n ⟶ 𝟙_ C) (A : C)
    (μ : A ⊗ A ⟶ A) (m : quotientBy x A ⊗ quotientBy x A ⟶ quotientBy x A) : Prop :=
  ∃ (φ : quotientBy x (𝟙_ C) ⊗ quotientBy x (𝟙_ C) ⟶ quotientBy x (𝟙_ C))
    (e : quotientBy x A ≅ quotientBy x (𝟙_ C) ⊗ A),
    quotientByMap x (𝟙_ C) ▷ _ ≫ φ = (λ_ _).hom ∧ _ ◁ quotientByMap x (𝟙_ C) ≫ φ = (ρ_ _).hom ∧
    quotientByMap x A ≫ e.hom = (λ_ A).inv ≫ quotientByMap x (𝟙_ C) ▷ A ∧
    m = (e.hom ⊗ₘ e.hom) ≫ tensorμ _ A _ A ≫ (φ ⊗ₘ μ) ≫ e.inv

end CategoryTheory.Pretriangulated
