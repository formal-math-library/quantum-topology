import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Algebra.Lie.Bialgebra.Quantization.Hom
import Canon.Algebra.Lie.Bialgebra.Quantization.RMatrix
import Canon.Associator.Drinfeld
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra

/-!
# The Etingof–Kazhdan quantisation theorems

Quantisation of Lie bialgebras over a field of characteristic zero. A QUE algebra here is a
`QUEAlgebra k g`: a topological Hopf algebra structure on `U(g)⟦h⟧`, given by its coefficients,
whose reduction modulo `h` is `U(g)`; every topologically free deformation of `U(g)` is of this
form.

* `LieBialgebra.exists_isQuantization`: every Lie bialgebra has a quantisation.
* `LieBialgebra.exists_quantizationFunctor`: a Drinfeld associator gives a quantisation that is
  functorial and reduces to `U(f)` modulo `h` on a morphism `f`.
* `LieBialgebra.exists_isQuantization_isUniversalRMatrix`: a quasitriangular Lie bialgebra has a
  quasitriangular quantisation.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace LieBialgebra

variable (k : Type u) [Field k] [CharZero k]

/-- Etingof and Kazhdan: every Lie bialgebra over a field of characteristic zero, of any
dimension, has a quantisation: a QUE algebra with reduction `U(g)` in which `Δ - Δᵒᵖ` on `g` is,
in order one, the cobracket.

Catalogue: qt-thm-w-existence-of-quantisation-of-lie-bialgebras-etin

First proved or stated (we believe): Etingof, Kazhdan (1995), Quantization of Lie bialgebras, I.
See more: egno-tensor-categories p.134 -/
theorem exists_isQuantization (g : Type v) [LieRing g] [LieAlgebra k g] (B : LieBialgebra k g) :
    ∃ A : QUEAlgebra k g, A.IsQuantization B.cobracket :=
  sorry

/-- Functorial quantisation from a Drinfeld associator `Φ`. There are a quantisation `Q g B` of
every Lie bialgebra `(g, B)` and, for every morphism of Lie bialgebras `f`, a morphism of QUE
algebras `map f` whose reduction modulo `h` is `U(f)`, the algebra map extending `f`, with the
identity going to the identity and a composite to the composite. As `Q g B` lives on `U(g)⟦h⟧`,
the condition on reductions is the naturality of the identification of the semiclassical limit
with `(g, B)`.

Catalogue: qt-thm-w-functorial-quantisation-of-lie-bialgebras-from-a

First proved or stated (we believe): Etingof, Kazhdan (1995), Quantization of Lie bialgebras, I [published 1996].
See more: egno-tensor-categories p.134 -/
theorem exists_quantizationFunctor (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    (hΦ : Associator.IsDrinfeldAssociator 1 Φ) :
    ∃ (Q : ∀ (g : Type v) [LieRing g] [LieAlgebra k g], LieBialgebra k g → QUEAlgebra k g)
      (map : ∀ (g g' : Type v) [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g']
        (B : LieBialgebra k g) (B' : LieBialgebra k g') (f : g →ₗ⁅k⁆ g'),
        TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ B.cobracket =
          B'.cobracket ∘ₗ f.toLinearMap →
        ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g'),
      (∀ (g : Type v) [LieRing g] [LieAlgebra k g] (B : LieBialgebra k g),
        (Q g B).IsQuantization B.cobracket) ∧
      (∀ (g g' : Type v) [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g']
        (B : LieBialgebra k g) (B' : LieBialgebra k g') (f : g →ₗ⁅k⁆ g')
        (hf : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ B.cobracket =
          B'.cobracket ∘ₗ f.toLinearMap),
        (Q g B).IsHom (Q g' B') (map g g' B B' f hf) ∧
          ∃ φ : UniversalEnvelopingAlgebra k g →ₐ[k] UniversalEnvelopingAlgebra k g',
            (∀ x : g, φ (UniversalEnvelopingAlgebra.ι k x) =
              UniversalEnvelopingAlgebra.ι k (f x)) ∧
            map g g' B B' f hf 0 = φ.toLinearMap) ∧
      (∀ (g : Type v) [LieRing g] [LieAlgebra k g] (B : LieBialgebra k g)
        (hid : TensorProduct.map (LieHom.id : g →ₗ⁅k⁆ g).toLinearMap
          (LieHom.id : g →ₗ⁅k⁆ g).toLinearMap ∘ₗ B.cobracket =
            B.cobracket ∘ₗ (LieHom.id : g →ₗ⁅k⁆ g).toLinearMap),
        map g g B B LieHom.id hid = (Pi.single 0 LinearMap.id :
          ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g)) ∧
      ∀ (g g' g'' : Type v) [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g']
        [LieRing g''] [LieAlgebra k g''] (B : LieBialgebra k g) (B' : LieBialgebra k g')
        (B'' : LieBialgebra k g'') (f : g →ₗ⁅k⁆ g') (f' : g' →ₗ⁅k⁆ g'')
        (hf : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ B.cobracket =
          B'.cobracket ∘ₗ f.toLinearMap)
        (hf' : TensorProduct.map f'.toLinearMap f'.toLinearMap ∘ₗ B'.cobracket =
          B''.cobracket ∘ₗ f'.toLinearMap)
        (hff' : TensorProduct.map (f'.comp f).toLinearMap (f'.comp f).toLinearMap ∘ₗ B.cobracket =
          B''.cobracket ∘ₗ (f'.comp f).toLinearMap) (n : ℕ),
        map g g'' B B'' (f'.comp f) hff' n = ∑ p ∈ Finset.antidiagonal n,
          map g' g'' B' B'' f' hf' p.1 ∘ₗ map g g' B B' f hf p.2 :=
  sorry

/-- Etingof and Kazhdan: let `r` solve the classical Yang–Baxter equation with `r + r₂₁`
invariant. Then `x ↦ x · r` is the cobracket of a Lie bialgebra, and this quasitriangular Lie
bialgebra has a quantisation `A`, in which `Δ(x) - Δᵒᵖ(x)` is `h δ(x)` modulo `h²`, with a universal
R-matrix `R` that is `1 + h r` modulo `h²`.

Catalogue: qt-thm-w-quantisation-of-quasitriangular-lie-bialgebras-e

First proved or stated (we believe): Etingof, Kazhdan (1995), Quantization of Lie bialgebras, I.
See more: etingof-kazhdan-quantization-lie-bialgebras p.20 -/
theorem exists_isQuantization_isUniversalRMatrix (g : Type v) [LieRing g] [LieAlgebra k g]
    (r : g ⊗[k] g) (hr : LieAlgebra.IsClassicalYangBaxter k r)
    (hinv : ∀ x : g, ⁅x, r + TensorProduct.comm k g g r⁆ = 0) :
    ∃ B : LieBialgebra k g, (∀ x : g, B.cobracket x = ⁅x, r⁆) ∧
      ∃ (A : QUEAlgebra k g)
        (R : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g),
        A.IsQuantization B.cobracket ∧
          A.IsQuasitriangular R ∧
          ∃ j : g →ₗ[k] UniversalEnvelopingAlgebra k g,
            (∀ x : g, j x = UniversalEnvelopingAlgebra.ι k x) ∧ R 1 = TensorProduct.map j j r :=
  sorry

end LieBialgebra

end
