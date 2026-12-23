import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace VectorFourier

variable {S k R : Type*} [CommSemiring k] [CommSemiring R] {V W : S → Type*}
  [∀ s, AddCommMonoid (V s)] [∀ s, Module k (V s)] [∀ s, AddCommMonoid (W s)]
  [∀ s, Module k (W s)] [∀ s, Fintype (V s)]

/-- The finite Fourier transform on the fibres of `E(𝔽_q) → S(𝔽_q)`: for an additive character
`ψ` of `k` and pairings `⟨ , ⟩ = B s` of the fibres `V s` of `E` with the fibres `W s` of `E'`,
the `R`-linear map sending `f : E(𝔽_q) → R` to `f̂ : E'(𝔽_q) → R`,
`f̂(s, w) = Σ_{v ∈ V s} f(s, v) ψ(⟨v, w⟩)`.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, §1.2.1, unnumbered (prose between (1.2.1.1) and (1.2.1.2)).
Catalogue: rt-def-finite-fourier-transform. -/
def finiteFourierTransform (ψ : AddChar k R) (B : ∀ s, V s →ₗ[k] W s →ₗ[k] k) :
    ((Σ s, V s) → R) →ₗ[R] ((Σ s, W s) → R) where
  toFun f x := ∑ v : V x.1, f ⟨x.1, v⟩ * ψ (B x.1 v x.2)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- The finite Fourier transform unfolded: `f̂(s, w) = Σ_{v ∈ V s} f(s, v) ψ(⟨v, w⟩)`.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, §1.2.1, unnumbered (prose between (1.2.1.1) and (1.2.1.2)).
Catalogue: rt-def-finite-fourier-transform. -/
@[simp]
lemma finiteFourierTransform_apply (ψ : AddChar k R) (B : ∀ s, V s →ₗ[k] W s →ₗ[k] k)
    (f : (Σ s, V s) → R) (x : Σ s, W s) :
    finiteFourierTransform ψ B f x = ∑ v : V x.1, f ⟨x.1, v⟩ * ψ (B x.1 v x.2) := rfl

end VectorFourier

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- The compactified kernel `S(xx') = (a × a')_! L(xx')` on `D ×_k D'`: the sheaf
`⟨ , ⟩^*L_ψ` on `A ×_k A'` extended by zero along `a × a' : A ×_k A' → D ×_k D'`, for the
compactifications `a : A → D` and `a' : A' → D'` of the two vector lines, which are compactifiable
maps.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, §1.4.1.
Catalogue: rt-con-rank-1-fourier-deligne-transform-spec-projective-compactific. -/
def compactifiedKernel {A A' D D' G : C} [AddMonObj G] (a : A ⟶ D) (a' : A' ⟶ D')
    (pairing : A ⊗ A' ⟶ G) (L : F.NontrivialCharacterSheaf G) (_ha : F.compactifiable a)
    (_ha' : F.compactifiable a') : F.D (D ⊗ D') :=
  (F.pushShriek (a ⊗ₘ a')).obj ((F.pull pairing).obj L.obj)

/-- The rank-one Fourier–Deligne transform through the compactifications, the right side of
formula (1.4.1.1): `K ↦ R pr'_!(pr^*(a_!K) ⊗ S(xx'))[1]` from `D(A)` to `D(D')`, with `pr`,
`pr'` the projections of `D ×_k D'`, the second one compactifiable, and `S(xx')` the compactified
kernel. Formula (1.4.1.1) identifies it with `a'_! F(K)`, the Fourier–Deligne transform extended by
zero along `a'`.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, §1.4.1, (1.4.1.1).
Catalogue: rt-con-rank-1-fourier-deligne-transform-spec-projective-compactific. -/
def rankOneFourierDeligneCompactified {A A' D D' G : C} [AddMonObj G] (a : A ⟶ D)
    (a' : A' ⟶ D') (pairing : A ⊗ A' ⟶ G) (L : F.NontrivialCharacterSheaf G)
    (ha : F.compactifiable a) (ha' : F.compactifiable a') (_hD : F.compactifiable (snd D D')) :
    F.D A ⥤ F.D D' :=
  F.pushShriek a ⋙ F.pull (fst D D') ⋙
    tensorRight (F.compactifiedKernel a a' pairing L ha ha') ⋙
    F.pushShriek (snd D D') ⋙ shiftFunctor (F.D D') (1 : ℤ)

/-- The compactified rank-one transform unfolded on objects:
`K ↦ (pr'_!(pr^*(a_!K) ⊗ S(xx')))[1]`.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, §1.4.1.
Catalogue: rt-con-rank-1-fourier-deligne-transform-spec-projective-compactific. -/
@[simp]
lemma rankOneFourierDeligneCompactified_obj {A A' D D' G : C} [AddMonObj G] (a : A ⟶ D)
    (a' : A' ⟶ D') (pairing : A ⊗ A' ⟶ G) (L : F.NontrivialCharacterSheaf G)
    (ha : F.compactifiable a) (ha' : F.compactifiable a') (hD : F.compactifiable (snd D D'))
    (K : F.D A) : (F.rankOneFourierDeligneCompactified a a' pairing L ha ha' hD).obj K =
      ((F.pushShriek (snd D D')).obj ((F.pull (fst D D')).obj ((F.pushShriek a).obj K) ⊗
        F.compactifiedKernel a a' pairing L ha ha'))⟦(1 : ℤ)⟧ := rfl

end CategoryTheory.ShriekSheafFormalism
