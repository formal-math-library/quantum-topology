import Canon.AlgebraicTopology.Quasicategory.Operad.Generalized
import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {C E O O' : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) (f : C ⟶ O)

/-- An edge `α` of `C` is *inert relative to* `f : C → O^⊗` (*`f`-inert*): `f(α)` is an inert
morphism of the ∞-operad `O^⊗`.
See more: Lurie, Higher Algebra, Definition 2.3.3.25.
See more: Lurie, Higher Algebra, Remark 2.3.3.8.
Catalogue: ht-def-inert-morphisms-of-c-relative-to-an-approximation-and-the-ma.
Catalogue: ht-def-f-active-and-f-inert-morphisms-the-induced-factorization-sys. -/
def IsRelativeInert (e : C _⦋1⦌) : Prop := IsInertOver p (f.app _ e)

/-- An edge `α` of `C` is *`f`-active*: it is `f`-Cartesian and `f(α)` is active in `O^⊗`.
See more: Lurie, Higher Algebra, Remark 2.3.3.8.
Catalogue: ht-def-f-active-and-f-inert-morphisms-the-induced-factorization-sys. -/
def IsRelativeActive (e : C _⦋1⦌) : Prop := IsCartesianEdge f e ∧ IsActiveOver p (f.app _ e)

/-- `C♮`: the ∞-preoperad `(C, M)` over `N(Fin∗)` via `p ∘ f`, `M` the edges inert relative to
`f` (and the degenerate ones).
See more: Lurie, Higher Algebra, Definition 2.3.3.25.
Catalogue: ht-def-inert-morphisms-of-c-relative-to-an-approximation-and-the-ma. -/
def approximationPreoperad : Preoperad.{u} where
  toSSet := C
  marked := {e | IsRelativeInert p f e} ∪ C.degenerate 1
  degenerate_subset := Set.subset_union_right
  toFin := f ≫ p
  marked_inert e := by
    rintro (⟨h, -⟩ | h)
    · exact h
    obtain ⟨m, hm, g, y, hy⟩ := degenerate_app_apply h (f ≫ p)
    obtain rfl : m = 0 := by omega
    rw [← hy]
    have key (a : ComposableArrows FinPointed 0) (i j : Fin 1) (φ : i ⟶ j) :
        FinPointed.inert (a.map φ) := by
      obtain rfl : i = j := Subsingleton.elim _ _
      rw [show φ = 𝟙 i from rfl, a.map_id]
      exact fun k => ⟨some k, rfl, fun _ h => h⟩
    exact key y.down _ _ _

/-- `q : E → C` is *fibrous* relative to `f : C → O^⊗`: (1) an inner fibration; (2) edges inert
relative to `f` out of `q(y)` have `q`-coCartesian lifts out of `y`; (3) for `y` over `⟨n⟩`,
`q`-coCartesian lifts `y → yᵢ` of inert edges over the `ρⁱ` exhibit `y` as a `q`-product; (4)
`E_X → ∏ᵢ E_{Xᵢ}` is essentially surjective (full faithfulness is (3)).
See more: Lurie, Higher Algebra, Definition 2.3.3.28.
Catalogue: ht-def-fibrous-map-of-simplicial-sets-relative-to-an-approximation. -/
def IsFibrous (q : E ⟶ C) : Prop :=
  innerFibrations q ∧
  (∀ (y : E _⦋0⦌) (α : C _⦋1⦌), C.δ 1 α = q.app _ y → IsRelativeInert p f α →
    ∃ e : E _⦋1⦌, E.δ 1 e = y ∧ q.app _ e = α ∧ IsCocartesianEdge q e) ∧
  (∀ (n : ℕ) (y : E _⦋0⦌) (e : Fin n → E _⦋1⦌), (q ≫ f ≫ p).app _ y = finStarVertex n →
    (∀ i, E.δ 1 (e i) = y ∧ (q ≫ f ≫ p).app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
      IsRelativeInert p f (q.app _ (e i)) ∧ IsCocartesianEdge q (e i)) →
    IsDiscreteRelativeLimit q y e) ∧
  ∀ (n : ℕ) (x : C _⦋0⦌) (α : Fin n → C _⦋1⦌) (z : Fin n → E _⦋0⦌),
    (f ≫ p).app _ x = finStarVertex n →
    (∀ i, C.δ 1 (α i) = x ∧ (f ≫ p).app _ (α i) = finStarEdge (FinPointed.proj n i) ∧
      IsRelativeInert p f (α i) ∧ q.app _ (z i) = C.δ 0 (α i)) →
    ∃ (y : E _⦋0⦌) (e : Fin n → E _⦋1⦌), q.app _ y = x ∧ ∀ i, E.δ 1 (e i) = y ∧
      E.δ 0 (e i) = z i ∧ q.app _ (e i) = α i ∧ IsCocartesianEdge q (e i)

/-- `Env_E(E)`: the full simplicial subset of `E ×_{Fun({0}, C)} Fun(Δ¹, C)` on the pairs
`(y, α : q(y) → x)` with `α` an `f`-active edge: it is `f`-Cartesian and `f(α)` is active in `O^⊗`.
The text of the construction asks only that `f(α)` is active, but the proofs of the lemmas on it that
follow take `α` to be `f`-active, and the lemmas fail otherwise.
See more: Lurie, Higher Algebra, Construction 2.3.3.31.
See more: Lurie, Higher Algebra, Lemma 2.3.3.32.
Catalogue: ht-con-relative-monoidal-envelope-env-e-e-of-a-fibrous-map. -/
def relativeEnvelope (q : E ⟶ C) :
    (pullback q (evalAt C (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌))).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => IsRelativeActive p f (edgeOfArrowVertex
    ((pullback.snd q (evalAt C (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌))).app _ v))

/-- The forgetful map `Env_E(E) → C`, `(y, α : q(y) → x) ↦ x`: evaluation at `{1} ⊆ Δ¹`.
See more: Lurie, Higher Algebra, Construction 2.3.3.31.
Catalogue: ht-con-relative-monoidal-envelope-env-e-e-of-a-fibrous-map. -/
def relativeEnvelope.forget (q : E ⟶ C) : (relativeEnvelope p f q : SSet.{u}) ⟶ C :=
  Subcomplex.ι _ ≫ pullback.snd q (evalAt C (stdSimplex.obj₀Equiv.symm 0)) ≫
    evalAt C (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)

/-- `A : C → O'^⊗` is a *`C`-algebra object* of `q : O'^⊗ → N(Fin∗)`: (a) `q ∘ A = p ∘ f`; (b)
`A` carries every locally `(p ∘ f)`-coCartesian edge over some `ρⁱ : ⟨n⟩ → ⟨1⟩` to an inert
morphism of `O'^⊗`.
See more: Lurie, Higher Algebra, Definition 2.3.3.20.
See more: Lurie, Higher Algebra, Definition 2.1.3.1.
Catalogue: ht-def-algebra-object-relative-ambient-form. -/
def IsRelativeAlgebra (q : O' ⟶ finPointedNerve.{u}) (A : C ⟶ O') : Prop :=
  A ≫ q = f ≫ p ∧ ∀ (n : ℕ) (i : Fin n) (e : C _⦋1⦌),
    (f ≫ p).app _ e = finStarEdge (FinPointed.proj n i) → IsLocallyCocartesianEdge (f ≫ p) e →
      IsInertOver q (A.app _ e)

/-- `Alg_C(O')`: the full simplicial subset of `Fun_{N(Fin∗)}(C, O'^⊗)` on the `C`-algebra
objects.
See more: Lurie, Higher Algebra, Definition 2.3.3.20.
See more: Lurie, Higher Algebra, Definition 2.1.3.1.
Catalogue: ht-def-algebra-object-relative-ambient-form. -/
def relativeAlgebraObjects (q : O' ⟶ finPointedNerve.{u}) :
    (relativeFunctorSpace (f ≫ p) q).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => IsRelativeAlgebra p f q (relativeFunctorSpace.toHom v)

/-- A `C`-algebra object `A` is *locally constant*: `A(α)` is an equivalence for every edge `α`
of `C` over `id_⟨1⟩`.
See more: Lurie, Higher Algebra, Definition 2.3.3.20, condition (c).
Catalogue: ht-def-locally-constant-algebra-object. -/
def IsLocallyConstantAlgebra (q : O' ⟶ finPointedNerve.{u}) (A : C ⟶ O') : Prop :=
  IsRelativeAlgebra p f q A ∧ ∀ e : C _⦋1⦌,
    (f ≫ p).app _ e = finStarEdge (𝟙 (FinPointed.of 1)) → O'.IsInvertibleEdge (A.app _ e)

/-- `Alg^loc_C(O')`: the full simplicial subset of `Alg_C(O')` on the locally constant ones.
See more: Lurie, Higher Algebra, Definition 2.3.3.20, condition (c).
Catalogue: ht-def-locally-constant-algebra-object. -/
def locallyConstantAlgebras (q : O' ⟶ finPointedNerve.{u}) :
    (relativeFunctorSpace (f ≫ p) q).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v =>
    IsLocallyConstantAlgebra p f q (relativeFunctorSpace.toHom v)

end SSet
