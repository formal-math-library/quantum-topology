import Canon.AlgebraicGeometry.Curve.Pfaffian.Residue
import Canon.ClassicalLanglands.BunDeterminant
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.PointTranslate
import Canon.Lemmas.FurtherNotions.TwistedBundle.Orthogonal
import Canon.Lemmas.FurtherProofs.BundleProducts.TrivialPoint
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.Lemmas.StatementNotions.RankOne
import Canon.SatakeTheory.CanonicalSquareRoot

/-!
# Pfaffian line bundles on the stack of orthogonal bundles

Let `W` be a representation of an affine group `G` with a non-degenerate invariant symmetric form
and determinant one, such as the standard representation of `SO_n`, and let `L` be a square root of
the canonical bundle of a curve. The bundles `W_P ⊗ L` of `G`-bundles `P` have symmetric forms with
values in the differentials. Their Pfaffians form a line bundle on `Bun_G`, whose square is the
determinant of their cohomology.

## Main definitions

* `ComplementaryLemmas.SpecialOrthogonalRep`: the representation `W` with its form.
* `ComplementaryLemmas.orthogonalForm`: the form on `W_P ⊗ L`.
* `AlgebraicGeometry.Bun.PfaffianLineBundles`: the line bundles `P ↦ Pf(W_P ⊗ L)`.
* `AlgebraicGeometry.Bun.PfaffianLineBundles.normalised`: the line bundles `Pf_L`.
* `ComplementaryLemmas.pfaffianNu`: the line bundle `ν`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

open AlgebraicGeometry.DetCohomology ClassicalLanglands ComplementaryLemmas

/-- A representation `W` of an affine group `G = Spec H` of determinant one, with a non-degenerate
symmetric invariant form: a homomorphism from `G` to the special orthogonal group of `W`.
See more: beilinson-drinfeld-hitchin, 4.3.1, unnumbered (p.148).
Catalogue: rt-con-line-bundles-pf-l-nu-bunson. -/
structure _root_.ComplementaryLemmas.SpecialOrthogonalRep (k H : Type u) [Field k] [CommRing H]
    [HopfAlgebra k H] where
  /-- The representation `W`. -/
  rep : FDComod.{u, u} k H
  /-- The form on `W`. -/
  form : rep →ₗ[k] rep →ₗ[k] k
  symm (v w : rep) : form v w = form w v
  bijective : Function.Bijective form
  invariant (v w : rep) : SquareRoot.pairTensor form H
    (TensorProduct.comm k rep H (rep.coact v)) (TensorProduct.comm k rep H (rep.coact w)) =
      algebraMap k H (form v w)
  det_eq_one : ∃ (n : ℕ) (b : Module.Basis (Fin n) k rep),
    (Matrix.of (FDComod.coeff rep b)).det = 1

namespace Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}

/-- The inverse image of a section of a module on `Bun_G` along a map of families. -/
def _root_.ComplementaryLemmas.pullStackSection (M : StackModule (ClassicalLanglands.Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    {a b : ClassicalLanglands.Bun C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b)
    {V : a.base.left.Opens} {V' : b.base.left.Opens} (h : V ≤ φ.base.left ⁻¹ᵁ V') :
    Γ((show b.base.left.Modules from M.obj b), V') →+
      Γ((show a.base.left.Modules from M.obj a), V) :=
  ((M.map φ).app V).hom.comp (Scheme.Modules.pullbackSectionHom φ.base.left (M.obj b) h)

/-- The inverse image of a section of `W_P ⊗ L` along a map of families. -/
def _root_.ComplementaryLemmas.pullBundleSection (W : FDComod.{u, u} k H) (L : C.left.Modules)
    {a b : ClassicalLanglands.Bun C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b) {U : C.left.Opens}
    {V : a.base.left.Opens} {V' : b.base.left.Opens} (h : V ≤ φ.base.left ⁻¹ᵁ V') :
    Γ(Bun.twistedBundle W L b, box C.hom b.base U V') →+
      Γ(Bun.twistedBundle W L a, box C.hom a.base U V) :=
  pullbackMapHom φ.base (Bun.twistedBundleComparison W L φ) h

variable [IsSmoothProjectiveCurve C.hom]

/-- The symmetric form `(W_P ⊗ L) ⊗ (W_P ⊗ L) → ω` of a family `P` of `G`-bundles, for a square root
`L` of the canonical bundle `ω`: the form of `W` times the isomorphism `L ⊗ L ≅ ω`.
See more: beilinson-drinfeld-hitchin, 4.3.1, unnumbered (p.149).
Catalogue: rt-con-line-bundles-pf-l-nu-bunson. -/
def _root_.ComplementaryLemmas.orthogonalForm (W : SpecialOrthogonalRep k H)
    (L : SatakeTheory.CanonicalSquareRoot C.hom)
    (P : ClassicalLanglands.Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Scheme.Modules.tensorObj (Bun.twistedBundle W.rep L.lineBundle.obj P)
        (Bun.twistedBundle W.rep L.lineBundle.obj P) ⟶
      fromCurve C.hom P.base (Scheme.canonicalBundle C.hom) :=
  FurtherNotions.TwistedBundle.twistedForm (Bun.dualTwistIso W.form W.invariant L.iso
    (StatementNotions.isLocallyFreeOfRank_one L.lineBundle.property) W.bijective P).inv

variable (R : ResidueCover C.hom) (W : SpecialOrthogonalRep k H)

/-- The identifications of the sections of a module on `Bun_G` with the Pfaffians of the families
`W_P ⊗ L` are compatible with inverse images: the value of the inverse image of `s` at the product
of the inverse images of sections `x₁, …, xₙ` is that of `s` at `x₁ ⋯ xₙ`.
See more: beilinson-drinfeld-hitchin, 4.3.1, unnumbered (p.149).
Catalogue: rt-con-line-bundles-pf-l-nu-bunson. -/
def _root_.ComplementaryLemmas.IsPfaffianCompatible (L : SatakeTheory.CanonicalSquareRoot C.hom)
    (M : StackModule (ClassicalLanglands.Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    (value : ∀
      (P : ClassicalLanglands.Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (V : P.base.left.affineOpens),
      Γ((show P.base.left.Modules from M.obj P), V.1) ≃ₗ[Γ(P.base.left, V.1)]
        R.pfaffian V (orthogonalForm W L P)) : Prop :=
  ∀ {a b : ClassicalLanglands.Bun C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b)
    (V : a.base.left.affineOpens) (V' : b.base.left.affineOpens) (h : V.1 ≤ φ.base.left ⁻¹ᵁ V'.1)
    (s : Γ((show b.base.left.Modules from M.obj b), V'.1))
    (x : List Γ(Bun.twistedBundle W.rep L.lineBundle.obj b,
      box C.hom b.base (R.minus ⊓ R.plus) V'.1)),
    (value a V (pullStackSection M φ h s)).1 (R.product V (orthogonalForm W L a)
        (x.map (pullBundleSection W.rep L.lineBundle.obj φ h))) =
      φ.base.left.appLE V'.1 V.1 h ((value b V' s).1 (R.product V' (orthogonalForm W L b) x))

/-- The line bundles `P ↦ Pf(W_P ⊗ L)` on `Bun_G`, for the square roots `L` of the canonical bundle.
Here `G` is `SO_n` with its standard representation `W`, or any group with a homomorphism to the
special orthogonal group of `W`. The sections of such a line bundle over the affine opens of the
base of a family `P` are the elements of the Pfaffian of the family `W_P ⊗ L`. Its square is the
bundle `P ↦ det RΓ(W_P ⊗ L)`. The characteristic is not two; there the source uses quadratic forms.
See more: beilinson-drinfeld-hitchin, 4.3.1, unnumbered (p.149).
Catalogue: rt-con-line-bundles-pf-l-nu-bunson. -/
structure PfaffianLineBundles [Invertible (2 : k)] where
  /-- The line bundle `P ↦ Pf(W_P ⊗ L)`. -/
  pf (L : SatakeTheory.CanonicalSquareRoot C.hom) :
    StackModule (ClassicalLanglands.Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  isLineBundle_pf (L : SatakeTheory.CanonicalSquareRoot C.hom) : (pf L).IsLineBundle
  /-- The sections are those of the Pfaffians. -/
  value (L : SatakeTheory.CanonicalSquareRoot C.hom)
    (P : ClassicalLanglands.Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (V : P.base.left.affineOpens) :
    Γ((show P.base.left.Modules from (pf L).obj P), V.1) ≃ₗ[Γ(P.base.left, V.1)]
      R.pfaffian V (orthogonalForm W L P)
  isCompatible_value (L : SatakeTheory.CanonicalSquareRoot C.hom) :
    IsPfaffianCompatible R W L (pf L) (value L)
  nonempty_square (L : SatakeTheory.CanonicalSquareRoot C.hom) :
    Nonempty ((pf L).tensor (pf L) ≅ Bun.detCohomologyModule W.rep L.lineBundle.obj)

/-- The line bundle `ν` on `Bun_G`: the determinant of the cohomology of `W_P`, divided by that of
the trivial bundle with fibre `W`.
See more: beilinson-drinfeld-hitchin, 4.3.1, equation (186).
Catalogue: rt-con-line-bundles-pf-l-nu-bunson. -/
abbrev _root_.ComplementaryLemmas.pfaffianNu : StackModule (ClassicalLanglands.Bun.toBase (C := C)
    (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :=
  Bun.normalisedDet W.rep (Scheme.Modules.structureModule C.left)

namespace PfaffianLineBundles

variable {R W} [Invertible (2 : k)] (D : PfaffianLineBundles R W)
  (L : SatakeTheory.CanonicalSquareRoot C.hom) [Algebra.FiniteType k H]

attribute [local instance] StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- The line `Pf(W ⊗ L)` of the trivial bundle.
See more: beilinson-drinfeld-hitchin, 4.3.1, equation (185).
Catalogue: rt-con-line-bundles-pf-l-nu-bunson. -/
def trivialValue : (Spec (CommRingCat.of k)).Modules :=
  (D.pf L).obj (Bun.trivialPoint C _)

instance : (Scheme.Modules.dual (D.trivialValue L)).IsQuasicoherent :=
  ((D.isLineBundle_pf L).isLocallyFree _).isInvertible.dual.isQuasicoherent

/-- The line bundle `Pf_L` on `Bun_G`: the Pfaffian of `W_P ⊗ L`, divided by that of `W ⊗ L`.
See more: beilinson-drinfeld-hitchin, 4.3.1, equation (185).
Catalogue: rt-con-line-bundles-pf-l-nu-bunson. -/
def normalised : StackModule (ClassicalLanglands.Bun.toBase (C := C)
    (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :=
  (D.pf L).tensor (StackModule.const _ (Scheme.Modules.dual (D.trivialValue L)))

end PfaffianLineBundles

end Bun

end AlgebraicGeometry

end
