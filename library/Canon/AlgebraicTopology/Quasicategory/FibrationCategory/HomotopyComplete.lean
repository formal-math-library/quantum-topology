import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.DerivedFunctor
import Mathlib.CategoryTheory.EssentiallySmall
/-!
# Homotopy complete fibration categories

Fibration categories in which small products of fibrations between fibrant objects exist and are
fibrations, the functors that preserve such products, and the hereditary ones among these fibration
categories.
-/

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet

/-- The leg `apex c ⟶ p(k)` of a cone `c` over `p : K ⟶ X` at a vertex `k`, as an edge of `X`:
the naturality square of `c` along the degenerate edge at `k`, restricted to its first factor.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.7.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 1.2.13.4.
Catalogue: ht-def-homotopy-complete-category-with-weak-equivalences-and-fibrat. -/
noncomputable def coneLeg.{u} {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌)
    (k : K _⦋0⦌) : X _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ coneSquare c (const k))

/-- `g : apex c ⟶ apex d` is *induced* by the maps `f_k : p k ⟶ q k`: for every `k`,
`d_k ∘ g = f_k ∘ c_k` in `ho(X)`, i.e. 2-simplices `σ`, `τ` exhibit one edge as a composite of
`g` and the leg `d_k` and as a composite of the leg `c_k` and `f_k`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.7.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 1.2.13.4.
Catalogue: ht-def-homotopy-complete-category-with-weak-equivalences-and-fibrat. -/
def IsInducedMap.{u} {K X : SSet.{u}} {p q : K ⟶ X} (f : ∀ k, Edge (p.app _ k) (q.app _ k))
    (c : (coneSpace p) _⦋0⦌) (d : (coneSpace q) _⦋0⦌) (g : X _⦋1⦌) : Prop :=
  ∀ k, ∃ σ τ : X _⦋2⦌, X.δ 2 σ = g ∧ X.δ 0 σ = coneLeg d k ∧ X.δ 2 τ = coneLeg c k ∧
    X.δ 0 τ = (f k).edge ∧ X.δ 1 σ = X.δ 1 τ

namespace FibrationData

/-- `S` is *homotopy `w`-complete*: (a) every `w`-small family of fibrant objects has a product
with fibrant apex; (b) for `w`-small families of fibrations (resp. trivial fibrations)
`f_k : p k ⟶ q k` between fibrant objects and products `c`, `d` of the `p k`, `q k`, every induced
map `g : ∏ p k ⟶ ∏ q k` is a fibration (resp. a trivial fibration).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.7.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 1.2.13.4.
Catalogue: ht-def-homotopy-complete-category-with-weak-equivalences-and-fibrat. -/
structure IsHomotopyComplete.{w, u} {X : SSet.{u}} (S : FibrationData X) : Prop where
  /-- (a) `w`-small products of fibrant objects exist and are fibrant -/
  exists_isLimitCone (I : Type u) [Small.{w} I] (p : nerve (Discrete I) ⟶ X) :
    (∀ k, S.IsFibrant (p.app _ k)) →
      ∃ c : (coneSpace p) _⦋0⦌, IsLimitCone c ∧ S.IsFibrant (coneApex c)
  /-- (b) `w`-small products of fibrations between fibrant objects are fibrations -/
  mem_fibrations (I : Type u) [Small.{w} I] (p q : nerve (Discrete I) ⟶ X)
    (f : ∀ k, Edge (p.app _ k) (q.app _ k)) (c : (coneSpace p) _⦋0⦌) (d : (coneSpace q) _⦋0⦌)
    (g : Edge (coneApex c) (coneApex d)) : (∀ k, S.IsFibrant (p.app _ k)) →
    (∀ k, S.IsFibrant (q.app _ k)) → (∀ k, (f k).edge ∈ S.fibrations) → IsLimitCone c →
    IsLimitCone d → IsInducedMap f c d g.edge → g.edge ∈ S.fibrations
  /-- (b) `w`-small products of trivial fibrations between fibrant objects are weak
  equivalences -/
  mem_weakEquivalences (I : Type u) [Small.{w} I] (p q : nerve (Discrete I) ⟶ X)
    (f : ∀ k, Edge (p.app _ k) (q.app _ k)) (c : (coneSpace p) _⦋0⦌) (d : (coneSpace q) _⦋0⦌)
    (g : Edge (coneApex c) (coneApex d)) : (∀ k, S.IsFibrant (p.app _ k)) →
    (∀ k, S.IsFibrant (q.app _ k)) → (∀ k, (f k).edge ∈ S.fibrations) →
    (∀ k, (f k).edge ∈ S.weakEquivalences) → IsLimitCone c → IsLimitCone d →
    IsInducedMap f c d g.edge → g.edge ∈ S.weakEquivalences

/-- Weak equivalences and cofibrations on `X`, given as fibration data `S` on `X.op`, are
*homotopy `w`-cocomplete*: `S` is homotopy `w`-complete on `X.op`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.7.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 1.2.13.4.
Catalogue: ht-def-homotopy-cocomplete-category-with-weak-equivalences-and-cofi. -/
abbrev IsHomotopyCocomplete.{w, u} {X : SSet.{u}} (S : FibrationData X.op) : Prop :=
  IsHomotopyComplete.{w} S

/-- `F : X ⟶ Y` is *homotopy `w`-continuous*: it is left exact and sends every product cone of a
`w`-small family of fibrant objects to a product cone (apex `F(apex)`, legs `F ∘ legs`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.7.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 1.2.13.4.
Catalogue: ht-def-homotopy-continuous-functor. -/
def IsHomotopyContinuous.{w, u} {X Y : SSet.{u}} (S : FibrationData X) (T : FibrationData Y)
    (F : X ⟶ Y) : Prop :=
  S.IsLeftExact T F ∧ ∀ (I : Type u) [Small.{w} I] (p : nerve (Discrete I) ⟶ X)
    (c : (coneSpace p) _⦋0⦌), (∀ k, S.IsFibrant (p.app _ k)) → IsLimitCone c →
      ∃ c' : (coneSpace (p ≫ F)) _⦋0⦌, coneApex c' = F.app _ (coneApex c) ∧
        coneLegs c' = ((ihom (nerve (Discrete I))).map ((ihom Δ[1]).map F)).app _ (coneLegs c) ∧
        IsLimitCone c'

/-- `F : X ⟶ Y` is *homotopy `w`-cocontinuous* for weak equivalences and cofibrations given as
fibration data `S`, `T` on `X.op`, `Y.op`: `F^op` is homotopy `w`-continuous (right exact, and
`F` preserves `w`-small coproducts of cofibrant objects).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.7.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 1.2.13.4.
Catalogue: ht-def-homotopy-cocontinuous-functor. -/
def IsHomotopyCocontinuous.{w, u} {X Y : SSet.{u}} (S : FibrationData X.op)
    (T : FibrationData Y.op) (F : X ⟶ Y) : Prop :=
  IsHomotopyContinuous.{w} S T (opFunctor.map F)

/-- `Hom_h*(C, D)`: the full simplicial subset of `Fun(C, D)` on the homotopy `w`-continuous
functors.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.7.6.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-not-category-of-homotopy-continuous-functors-hom-c-d. -/
def homotopyContinuousFunctors.{w, u} {X Y : SSet.{u}} (S : FibrationData X)
    (T : FibrationData Y) : ((ihom X).obj Y).Subcomplex :=
  fullSubcomplex _ fun v => ∃ G : X ⟶ Y, diagramVertex G = v ∧ IsHomotopyContinuous.{w} S T G

/-- `Hom_h!(C, D)`: the full simplicial subset of `Fun(C, D)` on the homotopy `w`-cocontinuous
functors, for weak equivalences and cofibrations given as fibration data on `X.op`, `Y.op`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.7.8.
See more: Szumiło, Two Models for the Homotopy Theory of Cocomplete Homotopy Theories,
arXiv:1411.0303, §3.3, Definition 3.22.
Catalogue: ht-not-category-of-homotopy-cocontinuous-functors-hom-c-d. -/
def homotopyCocontinuousFunctors.{w, u} {X Y : SSet.{u}} (S : FibrationData X.op)
    (T : FibrationData Y.op) : ((ihom X).obj Y).Subcomplex :=
  fullSubcomplex _ fun v => ∃ G : X ⟶ Y, diagramVertex G = v ∧ IsHomotopyCocontinuous.{w} S T G

/-- `C_S`: for weak equivalences and cofibrations `T` on `X` (fibration data on `X.op`) and a set
`A` of maps of `X`, the same initial object and cofibrations, and as weak equivalences the
intersection of all `V` containing `W` and `A` such that `(X, V, Cof)` is an ∞-category with weak
equivalences and cofibrations which is homotopy `w`-cocomplete. `L_S(C)` is its localisation.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 7.7.10.
See more: Malkiewich, Spectra and stable homotopy theory, Definition 5.7.1; Lenz, G-global homotopy
theory and algebraic K-theory, arXiv:2012.12676.
Catalogue: ht-con-localization-c-s-inverting-a-set-s-of-maps-compatibly-with-c. -/
def cocontinuousLocalizeAt.{w, u} {X : SSet.{u}} (T : FibrationData X.op) (A : Set (X _⦋1⦌)) :
    FibrationData X.op where
  final := T.final
  weakEquivalences := ⋂₀ {V | T.weakEquivalences ⊆ V ∧ (∀ a ∈ A, opObjEquiv.symm a ∈ V) ∧
    (FibrationData.mk T.final V T.fibrations).IsFibrationCategory ∧
    IsHomotopyCocomplete.{w} (FibrationData.mk T.final V T.fibrations)}
  fibrations := T.fibrations

/-- `S` is *`w`-hereditary*: (i) homotopy `w`-complete; (ii) an edge is a weak equivalence iff
its image in `L(X)` is invertible, for every localisation `γ : X ⟶ L(X)` at `W`; (iii) for every
`w`-small category `I`, `Hom(N(I), X)` with the fibrewise weak equivalences and fibrations (final
object the constant diagram at `e`) has the structure of an ∞-category with weak equivalences and
fibrations. For cofibrations, `T.IsHereditary` with `T` on `X.op`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.9.4.
See more: Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676.
Catalogue: ht-def-u-hereditary-category-with-weak-equivalences-and-cofibration. -/
structure IsHereditary.{w, u} {X : SSet.{u}} [hX : X.Quasicategory] (S : FibrationData X) :
    Prop where
  /-- (i) `S` is homotopy `w`-complete -/
  isHomotopyComplete : IsHomotopyComplete.{w} S
  /-- (ii) the weak equivalences are the maps inverted by the localisation -/
  mem_weakEquivalences_iff (L : QCat.{u}) (γ : (⟨X, hX⟩ : QCat.{u}) ⟶ L) :
    QCat.IsLocalization γ S.weakEquivalences →
      ∀ e : X _⦋1⦌, e ∈ S.weakEquivalences ↔ QCat.Inverts (C := ⟨X, hX⟩) {e} γ
  /-- (iii) fibrewise weak equivalences and fibrations on `w`-small diagrams -/
  isFibrationCategory_fibrewise (I : Type u) [SmallCategory I] [Small.{w} I]
    [LocallySmall.{w} I] : (FibrationData.mk (diagramVertex (const S.final : nerve I ⟶ X))
      (S.fibrewiseWeakEquivalences (nerve I)) (S.fibrewiseFibrations (nerve I))).IsFibrationCategory

end FibrationData

end SSet
