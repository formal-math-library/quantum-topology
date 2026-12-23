import Canon.AlgebraicTopology.KTheory.Waldhausen.Fissile
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.Localization.Construction
/-!
# Theories on Waldhausen ∞-categories

Reduced functors on Waldhausen ∞-categories that preserve filtered colimits, the theories, with the
pre-additive ones among them, and the levels of their bar construction.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace SSet

/-- A functor `F : C ⟶ D` (`C` pointed) is reduced: it carries zero objects to final objects.
See more: Barwick, On the algebraic K-theory of higher categories, §7.1, unnumbered (recalled
within Definition 7.1).
Catalogue: ht-def-reduced-functor. -/
def IsReducedFunctor {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ z, IsZeroVertex C z → IsHomTerminal D (F.app _ z)

/-- `Fun_*(C, D) ⊆ Fun(C, D)`: the full part on the reduced functors.
See more: Barwick, On the algebraic K-theory of higher categories, §7.1, unnumbered (within
Definition 7.1).
Catalogue: ht-not-fun-c-d-the-full-subcategory-of-reduced-functors. -/
def reducedFunctors (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F => IsReducedFunctor (homOfVertex F)

/-- `Fun_*^A(C, D) ⊆ Fun(C, D)`: the reduced functors preserving `K`-shaped colimits, `K ∈ A`.
See more: Barwick, On the algebraic K-theory of higher categories, §7.1, unnumbered (within
Definition 7.1).
Catalogue: ht-not-fun-a-c-d-reduced-functors-preserving-a-shaped-colimits. -/
def reducedFunctorsPreserving (A : SSet.{u} → Prop) (C D : SSet.{u}) :
    ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F => IsReducedFunctor (homOfVertex F) ∧ ∀ K, A K → ∀ (p : K ⟶ C)
    (c : (coconeSpace p) _⦋0⦌), IsColimitCocone c → MapsToColimit (homOfVertex F) c

/-- A map of `E = Fun(J, Kan)` is an equivalence: a weak equivalence at every `j`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.1.
Catalogue: ht-def-e-valued-theory-thy-e. -/
def IsPointwiseWeakEquivalence {J : Type u} [SmallCategory J] {F G : J ⥤ SSet.{u}} (f : F ⟶ G) :
    Prop :=
  ∀ j, IsWeakEquivalence (f.app j)

/-- The underlying quasi-category `Wald∞ ⟶ SSet`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.1.
Catalogue: ht-def-e-valued-theory-thy-e. -/
def WaldhausenQCat.forget : WaldhausenQCat.{u} ⥤ SSet.{u} where
  obj C := C.carrier
  map F := F.1

/-- `c` is a strict filtered colimit cocone in `WaldhausenQCat`: `K` is filtered, the
underlying cocone is a colimit in `SSet` and every ingressive of `c.pt` comes from some `F k`.
Stated only for strict cocones over small filtered 1-categories `K` in `WaldhausenQCat`, the
underlying cocone a strict colimit in `SSet`; its user `SSet.theories` takes `E` only as
`J ⥤ SSet`. Not claimed: the filtered colimits of the ∞-category `Wald∞`, rectification to every
such colimit, or that `theories J` agrees with the printed `Thy(E)`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.1.
Catalogue: ht-def-e-valued-theory-thy-e. -/
def WaldhausenQCat.IsFilteredColimit {K : Type u} [SmallCategory K] {F : K ⥤ WaldhausenQCat.{u}}
    (c : Cocone F) : Prop :=
  IsFiltered K ∧ Nonempty (IsColimit (forget.mapCocone c)) ∧ ∀ e, c.pt.ingressive.mem e →
    ∃ k e', (F.obj k).ingressive.mem e' ∧ (c.ι.app k).1.app _ e' = e

/-- `Thy(E) ⊆ Fun(Wald∞, E)`: the theories, functors that are reduced (a zero Waldhausen
∞-category goes to a final object), invert exact equivalences, preserve filtered colimits.
Tested only on strict cocones over small filtered 1-categories `K` in `WaldhausenQCat`, the
underlying cocone a strict colimit in `SSet` (`WaldhausenQCat.IsFilteredColimit`); `E` is only
`J ⥤ SSet`. Not claimed: the filtered colimits of the ∞-category `Wald∞`, rectification to
every such colimit, or that `theories J` agrees with the printed `Thy(E)`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.1.
Catalogue: ht-def-e-valued-theory-thy-e. -/
def theories (J : Type u) [SmallCategory J] :
    ObjectProperty (WaldhausenQCat.{u} ⥤ J ⥤ SSet.{u}) :=
  fun φ => (∀ Z : WaldhausenQCat.{u}, (∀ z, IsZeroVertex Z.carrier z) →
      ∀ j, IsWeakEquivalence (stdSimplex.isTerminalObj₀.from ((φ.obj Z).obj j))) ∧
    (∀ ⦃C D⦄ (f : C ⟶ D), WaldhausenQCat.IsExactEquivalence f →
      IsPointwiseWeakEquivalence (φ.map f)) ∧
    ∀ (K : Type u) [SmallCategory K] (F : K ⥤ WaldhausenQCat.{u}) (c : Cocone F),
      WaldhausenQCat.IsFilteredColimit c →
        IsPointwiseWeakEquivalence (colimit.desc (F ⋙ φ) (φ.mapCocone c))

/-- `I_{m,k} : F_m(C) ⟶ F_0(C)`, `X ↦ X_k`, induced by `i_k : [0] ≅ {k} ⊆ [m]`.
See more: Barwick, On the algebraic K-theory of higher categories, Construction 7.3.
Catalogue: ht-con-the-functors-im-k-i-m-k-and-the-pushout-squares-7-3-1-7-3-2. -/
def filteredPiece (C : WaldhausenQCat.{u}) (m : ℕ) (k : Fin (m + 1)) :
    filteredLevel C m ⟶ filteredLevel C 0 :=
  (filteredObjects C.carrier C.ingressive.mem).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op

/-- `I'_{m,k} : S_m(C) ⟶ S_0(C) ≃ 0`, the trivial functor: `J_m`, `I_{m,k}`, then `F_0`.
See more: Barwick, On the algebraic K-theory of higher categories, Construction 7.3.
Catalogue: ht-con-the-functors-im-k-i-m-k-and-the-pushout-squares-7-3-1-7-3-2. -/
def totalPiece (C : WaldhausenQCat.{u}) (m : ℕ) (k : Fin (m + 1))
    [(filteredLevel C 0).Quasicategory] [(totallyFiltered C 0 : SSet.{u}).Quasicategory]
    (A : FilteredQuotientAdjunction C 0) :
    (totallyFiltered C m : SSet.{u}) ⟶ (totallyFiltered C 0 : SSet.{u}) :=
  Subcomplex.ι _ ≫ filteredPiece C m k ≫ A.quotient.hom

/-- Exact functors `F, G : C ⟶ D` are equivalent: isomorphic as 1-cells of the homotopy
2-category `QCat` (the commutation of a diagram in the ∞-category `Wald∞`).
See more: Barwick, On the algebraic K-theory of higher categories, Construction 7.3.
Catalogue: ht-con-the-functors-im-k-i-m-k-and-the-pushout-squares-7-3-1-7-3-2. -/
def WaldhausenQCat.HomEquivalent {C D : WaldhausenQCat.{u}} (F G : C ⟶ D) : Prop :=
  Nonempty (@Iso ((⟨C.carrier, C.quasicategory⟩ : QCat.{u}) ⟶ ⟨D.carrier, D.quasicategory⟩)
    (Bicategory.homCategory _ _) (ObjectProperty.homMk F.1) (ObjectProperty.homMk G.1))

/-- Edges `f : x ⟶ s`, `g : y ⟶ s` exhibit `s` as a coproduct `x ∨ y`: with edges from a
zero object `o` to `x` and `y` they form a pushout square (`IsCoproductVertex` with named
coprojections).
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.2.
Catalogue: ht-def-grouplike-theory. -/
def IsCoproductCocone {C : SSet.{u}} {x y s : C _⦋0⦌} (f : Edge x s) (g : Edge y s) : Prop :=
  ∃ (o : C _⦋0⦌) (f'' : Edge o y) (g'' : Edge o x) (h : Edge o s) (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h), IsZeroVertex C o ∧ IsPushoutSquare τ₁ τ₂

/-- Edges `ι₁ : F ⟶ H`, `ι₂ : G ⟶ H` of `Fun(P, C)` exhibit `H` as the pointwise coproduct
`F ∨ G`: at every vertex `p` of `P` their components exhibit `H(p)` as `F(p) ∨ G(p)`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.2.
Catalogue: ht-def-grouplike-theory. -/
def IsPointwiseCoproduct {P C : SSet.{u}} {F G H : ((ihom P).obj C) _⦋0⦌} (ι₁ : Edge F H)
    (ι₂ : Edge G H) : Prop :=
  ∀ p : P _⦋0⦌, IsCoproductCocone (ι₁.map (evalAt C p)) (ι₂.map (evalAt C p))

/-- The projections `C ⊕ D ⟶ C`, `C ⊕ D ⟶ D` of a direct-sum model, as exact functors.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.11.
Catalogue: ht-def-pre-additive-theory. -/
structure DirectSumModel.Projections {C D P : WaldhausenQCat.{u}}
    (M : DirectSumModel C D P) where
  /-- the projection `pr_C : C ⊕ D ⟶ C` -/
  projLeft : P ⟶ C
  projLeft_eq : projLeft.1 = M.iso.hom ≫ fst _ _
  /-- the projection `pr_D : C ⊕ D ⟶ D` -/
  projRight : P ⟶ D
  projRight_eq : projRight.1 = M.iso.hom ≫ snd _ _

/-- Auxiliary: the product clause of a pre-additive theory, for any functor `φ` (a theory or not):
`φ(C ⊕ D) ⟶ φ(C) × φ(D)` is a pointwise weak equivalence for every direct-sum model of `C ⊕ D`
given with projections (`DirectSumModel.Projections`).
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.11 (auxiliary; the
printed notion is `preAdditiveTheories`).
Catalogue: ht-def-pre-additive-theory. -/
def IsPreAdditive {J : Type u} [SmallCategory J]
    (φ : WaldhausenQCat.{u} ⥤ J ⥤ SSet.{u}) : Prop :=
  ∀ (C D P : WaldhausenQCat.{u}) (M : DirectSumModel C D P) (π : M.Projections) j,
    IsWeakEquivalence (lift ((φ.map π.projLeft).app j) ((φ.map π.projRight).app j))

/-- The pre-additive theories: a theory `φ ∈ Thy(E)` (`theories J`) that turns direct sums into
products in `E`: `φ(C ⊕ D) ⟶ φ(C) × φ(D)` is an equivalence. `E` is only `Fun(J, Kan)` for a small
1-category `J`, modelled by `J ⥤ SSet` with pointwise weak equivalences, not a general ∞-topos. Sums
are tested on the strict binary product models `DirectSumModel` (carrier `C × D`) with their
projections `DirectSumModel.Projections`, and products in `E` are strict pointwise products.
Not claimed: that every pair `C, D` has a direct-sum model, that every model has projections, or
that for a theory the condition passes to every direct sum of `Wald∞`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.11.
Catalogue: ht-def-pre-additive-theory. -/
def preAdditiveTheories (J : Type u) [SmallCategory J] :
    ObjectProperty (WaldhausenQCat.{u} ⥤ J ⥤ SSet.{u}) :=
  fun φ => theories J φ ∧ IsPreAdditive φ

/-- The pointwise equivalences of `Fun(Wald∞, E)`, inverted in its homotopy category.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.9.
Catalogue: ht-def-additivization. -/
def pointwiseWeakEquivalences (J : Type u) [SmallCategory J] :
    MorphismProperty (WaldhausenQCat.{u} ⥤ J ⥤ SSet.{u}) :=
  fun _ _ f => ∀ C, IsPointwiseWeakEquivalence (f.app C)

/-- The level `B_n = X' ⊕ X^{⊕n} ⊕ Y` of the two-sided bar construction, `⊕` the
pointwise product of presheaves.
See more: Barwick, On the algebraic K-theory of higher categories, p. 66, unnumbered (within the
proof of Theorem 7.4).
Catalogue: ht-con-two-sided-bar-construction. -/
abbrev barLevel {K : ObjectProperty WaldhausenQCat.{u}} (L M R : K.FullSubcategoryᵒᵖ ⥤ SSet.{u})
    (n : ℕ) : K.FullSubcategoryᵒᵖ ⥤ SSet.{u} :=
  (L ⨯ ∏ᶜ fun _ : Fin n => M) ⨯ R

/-- The face `d_0 : B_{n+1} ⟶ B_n`, `(x', x₀, …, x_n, y) ↦ (a(x', x₀), x₁, …, x_n, y)`.
See more: Barwick, On the algebraic K-theory of higher categories, p. 66, unnumbered (within the
proof of Theorem 7.4).
Catalogue: ht-con-two-sided-bar-construction. -/
def barFaceFirst {K : ObjectProperty WaldhausenQCat.{u}} {L M R : K.FullSubcategoryᵒᵖ ⥤ SSet.{u}}
    (a : L ⨯ M ⟶ L) (n : ℕ) : barLevel L M R (n + 1) ⟶ barLevel L M R n :=
  prod.map (prod.lift (prod.lift prod.fst (prod.snd ≫ Pi.π (fun _ : Fin (n + 1) => M) 0) ≫ a)
    (prod.snd ≫ Pi.lift fun j => Pi.π (fun _ : Fin (n + 1) => M) j.succ)) (𝟙 R)

/-- The face `d_{n+1} : B_{n+1} ⟶ B_n`, `(x', x₀, …, x_n, y) ↦ (x', x₀, …, a(x_n, y))`.
See more: Barwick, On the algebraic K-theory of higher categories, p. 66, unnumbered (within the
proof of Theorem 7.4).
Catalogue: ht-con-two-sided-bar-construction. -/
def barFaceLast {K : ObjectProperty WaldhausenQCat.{u}} {L M R : K.FullSubcategoryᵒᵖ ⥤ SSet.{u}}
    (a : M ⨯ R ⟶ R) (n : ℕ) : barLevel L M R (n + 1) ⟶ barLevel L M R n :=
  prod.lift (prod.fst ≫ prod.map (𝟙 L)
      (Pi.lift fun j => Pi.π (fun _ : Fin (n + 1) => M) j.castSucc))
    (prod.lift (prod.fst ≫ prod.snd ≫ Pi.π (fun _ : Fin (n + 1) => M) (Fin.last n))
      prod.snd ≫ a)

/-- The inner face `d_{k+1} : B_{n+1} ⟶ B_n`, summing `x_k` and `x_{k+1}` with `s`.
See more: Barwick, On the algebraic K-theory of higher categories, p. 66, unnumbered (within the
proof of Theorem 7.4).
Catalogue: ht-con-two-sided-bar-construction. -/
def barFaceInner {K : ObjectProperty WaldhausenQCat.{u}} {L M R : K.FullSubcategoryᵒᵖ ⥤ SSet.{u}}
    (s : M ⨯ M ⟶ M) (n : ℕ) (k : Fin n) : barLevel L M R (n + 1) ⟶ barLevel L M R n :=
  prod.map (prod.map (𝟙 L) (Pi.lift fun j =>
    if j < k then Pi.π (fun _ : Fin (n + 1) => M) j.castSucc
    else if j = k then prod.lift (Pi.π (fun _ : Fin (n + 1) => M) k.castSucc)
      (Pi.π (fun _ : Fin (n + 1) => M) k.succ) ≫ s
    else Pi.π (fun _ : Fin (n + 1) => M) j.succ)) (𝟙 R)

/-- The degeneracy `s_i : B_n ⟶ B_{n+1}`, inserting the zero section `z` of `X` at `i`.
See more: Barwick, On the algebraic K-theory of higher categories, p. 66, unnumbered (within the
proof of Theorem 7.4).
Catalogue: ht-con-two-sided-bar-construction. -/
def barDegeneracy {K : ObjectProperty WaldhausenQCat.{u}}
    {L M R : K.FullSubcategoryᵒᵖ ⥤ SSet.{u}} (z : ⊤_ (K.FullSubcategoryᵒᵖ ⥤ SSet.{u}) ⟶ M)
    (n : ℕ) (i : Fin (n + 1)) : barLevel L M R n ⟶ barLevel L M R (n + 1) :=
  prod.map (prod.map (𝟙 L) (Pi.lift (Fin.insertNth
    (α := fun _ => (∏ᶜ fun _ : Fin n => M) ⟶ M) i (terminal.from _ ≫ z)
    fun j => Pi.π (fun _ : Fin n => M) j))) (𝟙 R)

end SSet
