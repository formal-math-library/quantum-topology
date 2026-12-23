/-
The classification of Tuba and Wenzl of braided tensor categories of orthogonal and
symplectic type.
-/
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.KazhdanWenzl.FusionParameters
import Canon.KazhdanWenzl.SelfDualityScalar
import Canon.RepresentationTheory.PolynomialRep.Monoidal
import Canon.TensorCat.BraidedEquivalence
import Canon.TensorCat.Functor
import Canon.TensorCat.RSymbol
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Braided tensor categories of orthogonal and symplectic type

The statement of the classification of Tuba and Wenzl: a braided semisimple tensor category
over the complex numbers whose Grothendieck ring is that of an orthogonal or a symplectic
group, or one of the fusion rings that go with them, is determined by the eigenvalues of the
braiding of the object `X` of the vector representation on the three summands of `X ⊗ X`, and the
eigenvalues that occur are described.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

/-- **Classification of braided categories of orthogonal and symplectic type** (Tuba and
Wenzl). All categories are braided categorifications over `ℂ` of a ring with a distinguished
set. The ring has three marked elements. In a categorification, `X`, `X₂`, `X₁₁` are objects
whose classes match the marked elements; they play the roles of the vector representation and
of the summands of `X ⊗ X` labelled by the diagrams `[2]` and `[1, 1]`. The braiding of `X`
with itself has the eigenvalues `a`, `b`, `c` when it acts by these scalars on `X₂`, on `X₁₁`
and on the unit object: for each of these objects `Y` the morphisms from `Y` to `X ⊗ X` are not
all zero and the R-symbol of `X`, `X`, `Y`, their composition with the braiding, is the scalar.

A ring with marked elements is classified by a set of allowed triples `q`, `r`, `γ` when

1. every braided categorification of it has the eigenvalues `γ * q`, `-γ * q⁻¹`, `γ * r⁻¹`
   for an allowed triple;
2. every allowed triple occurs in this way;
3. two categorifications with the same three eigenvalues that meet the side condition of the
   part are equivalent by a braided tensor equivalence that takes the object matching the first
   marked element in one to the object matching it in the other.

Part (a). Let `G` be the orthogonal group of `N × N` complex matrices with `3 ≤ N`, or the
symplectic group of `2N × 2N` complex matrices with `2 ≤ N`. Its representation ring is the
Grothendieck ring of the polynomial representations, with the classes of the simple objects as
distinguished set; with `x` the class of the vector representation `V` and `e` the class of the
exterior square of `V`, the marked elements are `x`, `x * x - e - 1`, `e` for the orthogonal
group and `x`, `x * x - e`, `e - 1` for the symplectic group. This ring is classified by the
triples of non-zero `q`, `r` and `γ = 1` or `γ = i` in which `q` is `1`, `-1` or not a root of
unity and `r = q ^ (N - 1)`, or `r = -q ^ (N - 1)` with `N` odd, for the orthogonal group,
`r = -q ^ (2 * N + 1)` for the symplectic group. The side condition in 3 is that, if two of
the three eigenvalues are equal, the two objects `X` have the same self-duality scalar `d(X)`.
Moreover, if the eigenvalues `a`, `b`, `c` of one categorification are pairwise distinct, a
second one is tensor equivalent to it exactly when its eigenvalues are, in the same order,
`a`, `b`, `c`, their inverses, their negatives or their negative inverses.

Part (b). Let `P` be one of the three sets of Young diagrams `orthogonalLabels N M`,
`orthoSymplecticLabels N M`, `symplecticLabels N M`, containing every diagram with three boxes, that
is `[3]`, `[2, 1]` and `[1, 1, 1]`; so `N` and `M` are at least `3`. In the last two cases the
distinguished set of the ring is labelled by `P`. In the first case there is one more label `κ`, a
diagram outside `P` that the one-box rule joins to `[M - 1, 1, ..., 1]` of `N - 1` rows and to no
other diagram of `P`. It belongs to the invertible object `[M] ⊗ det`, which the restrictions on
columns and rows leave out. Its name does not matter, and the statement is made for every such
diagram: for `N > 3` the hook `[M, 1, ..., 1]` of `N - 1` rows is one, and `[M - 1, 2, 1, ..., 1]`
of `N - 1` rows is one also for `N = 3`, where `[M, 1]` is one box away from `[M]` as well.

The ring of every braided categorification whose simple objects have these labels and obey the
one-box rule, with the classes of the objects labelled `[1]`, `[2]`, `[1, 1]` marked, is classified
by the triples in which `γ` is `1` or `i`, `q` is a root of unity other than `1` and `-1`, `r` is
`q ^ n` or `-q ^ n` for an integer `n`, and `(q, r)` or `(-q, -r)` is a parameter pair of the fusion
category of `P`. These triples are finite in number, and each of them occurs for some braided
categorification with these labels. The side condition in 3 is that the first two eigenvalues are
different, that is `q` is neither `i` nor `-i`, and no self-duality scalar enters. If the eigenvalues
`a`, `b`, `c` of one categorification are pairwise distinct, a second one is tensor equivalent to it
exactly when its eigenvalues are, in this order, `a`, `b`, `c` or `b`, `a`, `c`, or all their
inverses, all their negatives or all their negative inverses. The exchange of `a` and `b` is the
other labelling, in which the rows and columns of all diagrams change places.

Part (c). For the formal group `O(∞)` every Young diagram is a label and the one-box rule has no
exception. The ring of every braided categorification with these labels, marked as in part (b), is
classified by the triples of non-zero `q`, `r` and `γ = 1` or `γ = i` in which `q` is not a root of
unity and `r` is not `q ^ n` or `-q ^ n` for any integer `n`, or both `q` and `r` are `1` or `-1`;
each of them occurs for some braided categorification with these labels. The side condition in 3 is
that of part (a), and tensor equivalence is decided as in part (b).

First proved or stated (we believe): Tuba, Wenzl (2005), On braided tensor categories of type BCD.
See more: tuba-wenzl-braided p.28
See more: tuba-wenzl-braided p.15
See more: tuba-wenzl-braided p.1

Convention: (b)(i) is read with one more label (N=M=3: no ring on the 7 listed diagrams alone): the missing label [M]⊗det is any diagram the one-box rule joins only to [M-1,1^(N-2)], like [M,1^(N-2)] if N>3. Fusion rings, O(∞): one-box rule; tensor equivalence as in Theorem 9.3 (p.28), q=±1 too. Rep ring: polynomial reps.

Catalogue: qt-thm-tuba-wenzl-classification-of-braided-categorifications-for-o -/
theorem TubaWenzl.classification :
    let eig : ∀ {A : Type 1} [Ring A] {B : Set A} {𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B},
        𝒞.C → 𝒞.C → 𝒞.C → ℂ → ℂ → ℂ → Prop :=
      fun {A} _ B 𝒞 X X₂ X₁₁ a b c =>
        (Nontrivial (X₂ ⟶ X ⊗ X) ∧ rSymbol ℂ X X X₂ = a • LinearMap.id) ∧
        (Nontrivial (X₁₁ ⟶ X ⊗ X) ∧ rSymbol ℂ X X X₁₁ = b • LinearMap.id) ∧
          Nontrivial (𝟙_ 𝒞.C ⟶ X ⊗ X) ∧ rSymbol ℂ X X (𝟙_ 𝒞.C) = c • LinearMap.id
    let marks : ∀ {A : Type 1} [Ring A] {B : Set A}
        (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B), A × A × A → 𝒞.C → 𝒞.C → 𝒞.C → Prop :=
      fun 𝒞 x X X₂ X₁₁ => 𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧
        𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧ 𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁
    let classified : ∀ {A : Type 1} [Ring A], Set A → A × A × A → (ℂ → ℂ → ℂ → Prop) →
        (ℂ → ℂ → ℂ → Prop → Prop) → Prop :=
      fun {A} _ B x ok exc =>
        (∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
          marks 𝒞 x X X₂ X₁₁ →
          ∃ q r γ : ℂ, ok q r γ ∧ eig X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
        (∀ q r γ : ℂ, ok q r γ →
          ∃ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
            marks 𝒞 x X X₂ X₁₁ ∧ eig X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
        ∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
          (𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C) (a b c : ℂ),
          marks 𝒞 x X X₂ X₁₁ → marks 𝒞' x X' X₂' X₁₁' →
          eig X X₂ X₁₁ a b c → eig X' X₂' X₁₁' a b c →
          exc a b c (∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ IsSelfDualityScalar ℂ X' d) →
          ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
            IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X')
    let orbit : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → Prop := fun a b c a' b' c' =>
      a' = a ∧ b' = b ∧ c' = c ∨ a' = a⁻¹ ∧ b' = b⁻¹ ∧ c' = c⁻¹ ∨
        a' = -a ∧ b' = -b ∧ c' = -c ∨ a' = -a⁻¹ ∧ b' = -b⁻¹ ∧ c' = -c⁻¹
    let monoidal : ∀ {A : Type 1} [Ring A], Set A → A × A × A →
        (ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → Prop) → Prop :=
      fun {A} _ B x related =>
        ∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
          (𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C)
          (a b c a' b' c' : ℂ), marks 𝒞 x X X₂ X₁₁ → marks 𝒞' x X' X₂' X₁₁' →
          eig X X₂ X₁₁ a b c → eig X' X₂' X₁₁' a' b' c' →
          a ≠ b → a ≠ c → b ≠ c → (IsTensorEquivalent ℂ 𝒞.C 𝒞'.C ↔ related a b c a' b' c')
    let allow : (ℂ → ℂ → Prop) → ℂ → ℂ → ℂ → Prop := fun R q r γ =>
      q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ (q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder q) ∧ R q r
    let coincide : ℂ → ℂ → ℂ → Prop → Prop := fun a b c h => a = b ∨ a = c ∨ b = c → h
    let d₁ : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
    let d₂ : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)
    let d₁₁ : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)
    let labelled : Set YoungDiagram → (∀ {A : Type 1} [Ring A], Set A → A × A × A → Prop) →
        Prop :=
      fun S claim =>
        ∀ (A : Type 1) [Ring A] (B : Set A) (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B)
          (X : YoungDiagram → 𝒞.C) (x : A × A × A), IsBoxRuleLabelling S X →
          marks 𝒞 x (X d₁) (X d₂) (X d₁₁) → claim B x
    let realised : Set YoungDiagram → (ℂ → ℂ → ℂ → Prop) → Prop := fun S ok =>
      ∀ q r γ : ℂ, ok q r γ →
        ∃ (A : Type 1) (_ : Ring A) (B : Set A) (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B)
          (X : YoungDiagram → 𝒞.C), IsBoxRuleLabelling S X ∧
            eig (X d₁) (X d₂) (X d₁₁) (γ * q) (-γ * q⁻¹) (γ * r⁻¹)
    let fusion : Set YoungDiagram → ℂ → ℂ → ℂ → Prop := fun S q r γ =>
      (γ = 1 ∨ γ = Complex.I) ∧ IsOfFinOrder q ∧ q ≠ 1 ∧ q ≠ -1 ∧
        (∃ n : ℤ, r = q ^ n ∨ r = -q ^ n) ∧
          (IsFusionParameter S q r ∨ IsFusionParameter S (-q) (-r))
    let formal : ℂ → ℂ → ℂ → Prop := allow fun q r =>
      IsOfFinOrder q ∧ (r = 1 ∨ r = -1) ∨ ¬IsOfFinOrder q ∧ ∀ n : ℤ, r ≠ q ^ n ∧ r ≠ -q ^ n
    let relabelled : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → Prop := fun a b c a' b' c' =>
      orbit a b c a' b' c' ∨ orbit b a c a' b' c'
    let differ : ℂ → ℂ → ℂ → Prop → Prop := fun a b _ _ => a ≠ b
    let threeBoxes : Set YoungDiagram → Prop := fun P =>
      ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ P
    let fused : Set YoungDiagram → Set YoungDiagram → Prop := fun P S =>
      {t : ℂ × ℂ × ℂ | fusion P t.1 t.2.1 t.2.2}.Finite ∧
        labelled S (fun B x => classified B x (fusion P) differ ∧ monoidal B x relabelled) ∧
        realised S (fusion P)
    (∀ N : ℕ, 3 ≤ N →
      let ι := (Matrix.orthogonalGroup (Fin N) ℂ).subtype
      let V : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
      let E : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
      let B := GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory
      let x := (GrothendieckRing.mk V,
        GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E - 1,
        GrothendieckRing.mk E)
      classified B x (allow fun q r => r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1)) coincide ∧
        monoidal B x orbit) ∧
    (∀ N : ℕ, 2 ≤ N →
      let ι := (Matrix.symplecticGroup (Fin N) ℂ).subtype
      let V : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
      let E : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
      let B := GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory
      let x := (GrothendieckRing.mk V,
        GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E,
        GrothendieckRing.mk E - 1)
      classified B x (allow fun q r => r = -q ^ (2 * N + 1)) coincide ∧ monoidal B x orbit) ∧
    (∀ N M : ℕ,
      (let P := orthogonalLabels N M
       let K : Set YoungDiagram := {κ | κ ∉ P ∧ ∀ μ ∈ P, μ ⋖ κ ∨ κ ⋖ μ ↔
         μ.rowLen 0 = M - 1 ∧ μ.rowLen 1 = 1 ∧ μ.colLen 0 = N - 1}
       threeBoxes P → K.Nonempty ∧ ∀ κ ∈ K, fused P (P ∪ {κ})) ∧
      (let P := orthoSymplecticLabels N M
       threeBoxes P → fused P P) ∧
      (let P := symplecticLabels N M
       threeBoxes P → fused P P)) ∧
    labelled Set.univ (fun B x => classified B x formal coincide ∧ monoidal B x relabelled) ∧
    realised Set.univ formal :=
  sorry
