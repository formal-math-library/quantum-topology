import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.BaseChange

/-!
# Horizontal sections over formal completions

Let `X = Spec R` and let `∇` lift the vector fields of `X` to an `R`-algebra `A`. A horizontal
section of `Spec A` over the formal completion of `X × Spec B` along a closed subset `V(I)` consists
of compatible maps of `R`-algebras from `A` to the functions on the closed subschemes whose points
lie in `V(I)`. It carries `∇_θ` to the vector field `θ` along `X`.

## Main definitions

* `ComplementaryLemmas.HorizontalSection`: horizontal sections over a formal completion.
* `ComplementaryLemmas.HorizontalSection.map`: their pullback along `Spec B' → Spec B`.
-/

universe u

open TensorProduct

namespace ComplementaryLemmas

variable {k R A : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra R A]

/-- The **horizontal sections** of `Spec A` over the formal completion of `X × Spec B` along the
closed subset `V(I)`, for `X = Spec R` and lifts `∇_θ` of the vector fields `θ` of `X` to `A`.
See more: GLC II (Kac–Moody localization and the FLE), §B.3.1 and §B.4.2. -/
@[ext]
structure HorizontalSection (nabla : Derivation k R R → A → A) (B : Type u) [CommRing B]
    [Algebra k B] (I : Ideal (R ⊗[k] B)) where
  /-- The section over the closed subscheme of an ideal `J` whose points lie in `V(I)`. -/
  toFun (J : Ideal (R ⊗[k] B)) (hJ : I ≤ J.radical) : A →ₐ[R] (R ⊗[k] B) ⧸ J
  /-- The sections restrict to each other. -/
  compatible {J J' : Ideal (R ⊗[k] B)} (hJ : I ≤ J.radical) (hJ' : I ≤ J'.radical) (h : J ≤ J')
    (a : A) : Ideal.Quotient.factor h (toFun J hJ a) = toFun J' hJ' a
  /-- The value of `∇_θ a` is the derivative of the value of `a` along `θ`, which is known modulo
  `J` if the value is known modulo `J²`. -/
  horizontal (θ : Derivation k R R) {J : Ideal (R ⊗[k] B)} (hJ : I ≤ J.radical)
    (hJ' : I ≤ (J ^ 2).radical) (a : A) (f : R ⊗[k] B)
    (hf : toFun (J ^ 2) hJ' a = Ideal.Quotient.mk (J ^ 2) f) :
    toFun J hJ (nabla θ a) = Ideal.Quotient.mk J ((θ : R →ₗ[k] R).rTensor B f)

namespace HorizontalSection

variable {nabla : Derivation k R R → A → A} {B B' : Type u} [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {I : Ideal (R ⊗[k] B)} {I' : Ideal (R ⊗[k] B')}

/-- The pullback of functions on `X × Spec B` along `Spec B' → Spec B`. -/
abbrev baseChange (φ : B →ₐ[k] B') : R ⊗[k] B →ₐ[R] R ⊗[k] B' :=
  Algebra.TensorProduct.map (AlgHom.id R R) φ

/-- The pullback of a horizontal section along `Spec B' → Spec B`, to the completion along a closed
subset that maps to `V(I)`. -/
def map (s : HorizontalSection nabla B I) (φ : B →ₐ[k] B')
    (h : I ≤ I'.comap (baseChange (R := R) φ)) : HorizontalSection nabla B' I' :=
  have hc {J : Ideal (R ⊗[k] B')} (hJ : I' ≤ J.radical) :
      I ≤ (J.comap (baseChange (R := R) φ)).radical :=
    h.trans ((Ideal.comap_mono hJ).trans (Ideal.comap_radical _ _).le)
  { toFun J hJ := (Ideal.quotientMapₐ J (baseChange φ) le_rfl).comp
      (s.toFun (J.comap (baseChange φ)) (hc hJ))
    compatible hJ hJ' := HorizontalFamily.compatible_pullback s.compatible φ (hc hJ) (hc hJ')
    horizontal θ _ hJ hJ' := HorizontalFamily.horizontal_pullback θ s.compatible (s.horizontal θ)
      φ (hc hJ) (hc hJ') }

end HorizontalSection

end ComplementaryLemmas
