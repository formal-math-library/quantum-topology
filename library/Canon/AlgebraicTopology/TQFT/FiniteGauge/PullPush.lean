import Canon.AlgebraicTopology.TQFT.FiniteGauge.Correspondence
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Untwisted
import Canon.CategoryTheory.FintypeCat.Bimonoidal
import Mathlib.CategoryTheory.FintypeCat

open CategoryTheory Limits PrincipalBundle

universe u v w w₁ w₂

noncomputable section

namespace ClosedOrientedManifold.Cobordism

variable (G : Type v) [Group G] [TopologicalSpace G] [DiscreteTopology G] {n : ℕ}
  {Y₀ Y₁ : ClosedOrientedManifold.{u} n}

/-- The correspondence `F_{Y₀} ←s– F_W –t→ F_{Y₁}` of groupoids of principal `G`-bundles attached to
a bordism `W : Y₀ → Y₁`. The legs `s` and `t` restrict a bundle on `W` along the incoming and
outgoing boundary embeddings.
See more: Freed, The cobordism hypothesis, (4.19), p. 18.
Catalogue: qt-def-correspondence-span-of-groupoids. -/
def bunCorrespondence (W : Cobordism Y₀ Y₁) :
    Groupoid.Correspondence (Bun G Y₀) (Bun G Y₁) :=
  ⟨Bun G W.W, (restrictEmbedding W.isSmoothEmbedding_inclIn.isEmbedding).core,
    (restrictEmbedding W.isSmoothEmbedding_inclOut.isEmbedding).core⟩

end ClosedOrientedManifold.Cobordism

namespace CategoryTheory.Groupoid

variable {H : Type w₁} [Groupoid.{v} H] {K : Type w₂} [Groupoid.{v} K]

/-- The pushforward (integration over the groupoid fibre) `t_*` along `t : H ⥤ K`. At a class `y`,
it sums `φ(x)/#Aut(x)` over the isomorphism classes `x` of the homotopy fibre `t ↓ y` (pairs
`(h, t h ⟶ y)`), with automorphisms taken in the fibre. An infinite automorphism group contributes
`0`, and a non-summable sum is `0`.
See more: Freed, The cobordism hypothesis, (4.21)-(4.23), p. 19.
See more: Teleman, Five lectures on topological field theory, Remark 1.4.
Catalogue: qt-def-pull-push-pullback-pushforward-construction-on-groupoid-corr. -/
def pushforward (t : H ⥤ K) (φ : _root_.Quotient (isIsomorphicSetoid H) → ℂ)
    (y : _root_.Quotient (isIsomorphicSetoid K)) : ℂ :=
  ∑' c : _root_.Quotient (isIsomorphicSetoid (CostructuredArrow t y.out)),
    (Nat.card (c.out ⟶ c.out) : ℂ)⁻¹ * φ (_root_.Quotient.mk _ c.out.left)

namespace Correspondence

variable {Y : Type w₁} [Groupoid.{v} Y] {Z : Type w₂} [Groupoid.{v} Z]

/-- The pull-push `F(X) = t_* ∘ s^*` of a correspondence `Y ←s– X –t→ Z`. A function `f` on the
isomorphism classes of `Y` is pulled back along `s`, then pushed forward along `t`.
See more: Freed, The cobordism hypothesis, (4.21)-(4.23), p. 19.
See more: Teleman, Five lectures on topological field theory, Remark 1.4.
Catalogue: qt-def-pull-push-pullback-pushforward-construction-on-groupoid-corr. -/
def pullPush (X : Correspondence.{w} Y Z) (f : _root_.Quotient (isIsomorphicSetoid Y) → ℂ) :
    _root_.Quotient (isIsomorphicSetoid Z) → ℂ :=
  pushforward X.snd fun c => f (_root_.Quotient.lift (s := isIsomorphicSetoid X.apex)
    (fun x => _root_.Quotient.mk (isIsomorphicSetoid Y) (X.fst.obj x))
    (fun _ _ h => _root_.Quotient.sound ⟨X.fst.mapIso (Classical.choice h)⟩) c)

/-- The pull-multiply-push `t_*(k · s^* f)` of a correspondence `Y ←s– X –t→ Z` with an integral
kernel `k`, a function on the isomorphism classes of the apex `X`. A cocycle for a class in `H²(G; ℂ/ℤ)` gives a kernel of this
form only where its transgressed characters are trivial, for instance on a closed bordism; on a
bordism with boundary its kernel is in general a section of a line bundle.
See more: Freed, The cobordism hypothesis, Remark 4.28, p. 20.
Catalogue: qt-con-dijkgraaf-witten-theory-with-discrete-torsion. -/
def pullMultiplyPush (X : Correspondence.{w} Y Z)
    (k : _root_.Quotient (isIsomorphicSetoid X.apex) → ℂ)
    (f : _root_.Quotient (isIsomorphicSetoid Y) → ℂ) :
    _root_.Quotient (isIsomorphicSetoid Z) → ℂ :=
  pushforward X.snd fun c => k c * f (_root_.Quotient.lift (s := isIsomorphicSetoid X.apex)
    (fun x => _root_.Quotient.mk (isIsomorphicSetoid Y) (X.fst.obj x))
    (fun _ _ h => _root_.Quotient.sound ⟨X.fst.mapIso (Classical.choice h)⟩) c)

/-- The kernel on the composite `X ×^h_Z X'` (the fibre product (4.20)) of kernels `k` on `X` and
`k'` on `X'`: `(x, x', α) ↦ k(x) k'(x')`.
See more: Freed, The cobordism hypothesis, Remark 4.28, p. 20.
Catalogue: qt-con-dijkgraaf-witten-theory-with-discrete-torsion. -/
def compKernel {V : Type w₂} [Groupoid.{v} V] {X : Correspondence.{w} Y Z}
    {X' : Correspondence.{w} Z V} (k : _root_.Quotient (isIsomorphicSetoid X.apex) → ℂ)
    (k' : _root_.Quotient (isIsomorphicSetoid X'.apex) → ℂ) :
    _root_.Quotient (isIsomorphicSetoid (X.comp X').apex) → ℂ :=
  _root_.Quotient.lift (s := isIsomorphicSetoid (Comma X.snd X'.fst))
    (fun x => k (_root_.Quotient.mk _ x.left) * k' (_root_.Quotient.mk _ x.right))
    (fun _ _ h => congrArg₂ (· * ·)
      (congrArg k (_root_.Quotient.sound ⟨(Comma.fst _ _).mapIso (Classical.choice h)⟩))
      (congrArg k' (_root_.Quotient.sound ⟨(Comma.snd _ _).mapIso (Classical.choice h)⟩)))

end Correspondence

end CategoryTheory.Groupoid

namespace FintypeCat.Skeleton

/-- The cardinal product in `Φ`: the cardinal `m n` together with its projections to `m` and `n`.
The element `j + m i` of `m n` (`j < m`, `i < n`) goes to `(j, i)`. This is the bijection
`finBlockProdEquiv m n : Fin m × Fin n ≃ Fin (m n)` of the product bifunctor `prodFunctor`, so
`prodFunctor.map (f, g)` is the map of cardinal products induced by `f` and `g`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §3.2.7.
Catalogue: qt-def-cardinal-product-in. -/
def cardinalProdFan (m n : Skeleton.{u}) : BinaryFan m n :=
  BinaryFan.mk (P := mk (m.len * n.len))
    (fun i => ⟨((finBlockProdEquiv m.len n.len).symm i.down).1⟩)
    (fun i => ⟨((finBlockProdEquiv m.len n.len).symm i.down).2⟩)

end FintypeCat.Skeleton
