import Canon.AlgebraicTopology.Quasicategory.Presentable
import Canon.AlgebraicTopology.Quasicategory.Presentable.TensorProduct
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Quasicategory.Yoneda
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
/-!
# Spectra

For a simplicial set `C`, in practice an infinity-category: its pointed objects, the evaluations
`Ω^{∞-n}` of its spectrum objects and the adjunction `Σ^{∞-n} ⊣ Ω^{∞-n}`. For the infinity-category
of pointed spaces: the infinity-category of spectra, the sphere spectrum, and pairings that are
smash products of spectra.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

noncomputable section

namespace SSet

variable (C : SSet.{u})

/-- The ∞-category `C_*` of pointed objects: the full simplicial subset of `Fun(Δ¹, C)` on the
edges `* ⟶ x` of `C` out of a final object, the form that Lurie's Definition 7.2.2.1 gives to the
objects under a final object. For a final object `x` of an infinity-category `C` it is equivalent,
over `C`, to the undercategory `C_{x/}`:
`FurtherNotions.PointedObjects.exists_isEquivalence_sliceUnderVertex`.

See more: standard textbooks
See more: groth-short-course p.60
See more: Groth, A short course on ∞-categories, Examples 5.2(i).
See more: Lurie, HTT, Definition 7.2.2.1 (the model).
Catalogue: ht-con-pointed-objects. -/
def pointedObjectCategory : ((ihom Δ[1]).obj C).Subcomplex :=
  fullSubcomplex _ fun f ↦ IsHomTerminal C ((homOfVertex f).app _ (stdSimplex.obj₀Equiv.symm 0))

/-- The forgetful functor `− : C_* ⟶ C`, `(* ⟶ x) ↦ x`.
Not Groth's undercategory C_{∗/} at a chosen ∗; equivalent to it over C for a quasi-category
with a final object, by `FurtherNotions.PointedObjects.exists_isEquivalence_sliceUnderVertex`.
See more: Groth, A short course on ∞-categories, Examples 5.2(i).
See more: Lurie, HTT, Definition 7.2.2.1 (the model).
Catalogue: ht-con-pointed-objects. -/
def pointedObjectCategory.forget : (pointedObjectCategory C : SSet.{u}) ⟶ C :=
  (pointedObjectCategory C).ι ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
    (ihom.ev Δ[1]).app C

/-- The ∞-category `S_*` of pointed spaces: `C_*` for `C = S`, in the model of Lurie's HTT
7.2.2.1: the full sub-simplicial set of `Fun(Δ¹, S)` on the edges out of a final object, not
Groth's undercategory `S_{*/}`; the two are equivalent
(`FurtherNotions.PointedObjects.exists_isEquivalence_sliceUnderVertex`). Not claimed: that `Δ⁰` is final
in `S`, so that `S_*` is non-empty; that `S_*` is pointed.
See more: Groth, A short course on ∞-categories, Examples 5.2(i), special case.
See more: Lurie, Higher Topos Theory, Definition 7.2.2.1 (the model).
Catalogue: ht-def-category-of-pointed-spaces. -/
abbrev infinityCategoryOfPointedSpaces : SSet.{u + 1} :=
  (pointedObjectCategory infinityCategoryOfSpaces.{u} : SSet.{u + 1})

/-- The vertex `i` of the nerve of a preorder `I`.
See more: Groth, A short course on ∞-categories, §5.1, prose (unnumbered), p. 60.
Catalogue: ht-con-the-subcategories-c-and-c-of-triangles-vanishing-at-the-uppe. -/
abbrev gridVertex {I : Type} [Preorder I] (i : I) : (nerve (ULift.{u} I)) _⦋0⦌ :=
  nerveEquiv.symm ⟨i⟩

/-- The value `X(i)` of a diagram `X ∈ Fun(N(I), C)`.
See more: Groth, A short course on ∞-categories, §5.1, prose (unnumbered), p. 60.
Catalogue: ht-con-the-subcategories-c-and-c-of-triangles-vanishing-at-the-uppe. -/
abbrev gridValue {I : Type} [Preorder I] (X : ((ihom (nerve (ULift.{u} I))).obj C) _⦋0⦌)
    (i : I) : C _⦋0⦌ := (homOfVertex X).app _ (gridVertex i)

/-- The nerve `N(f) : N(I) ⟶ N(J)` of a monotone map.
See more: Groth, A short course on ∞-categories, §5.1, prose (unnumbered), p. 60.
Catalogue: ht-con-the-subcategories-c-and-c-of-triangles-vanishing-at-the-uppe. -/
def gridMap {I J : Type} [Preorder I] [Preorder J] {f : I → J} (hf : Monotone f) :
    nerve (ULift.{u} I) ⟶ nerve (ULift.{u} J) :=
  nerveMap (Monotone.functor (f := fun i : ULift.{u} I ↦ ULift.up (f i.down)) fun _ _ h ↦ hf h)

/-- `PSp(C) ⊆ Fun(N(ℤ × ℤ), C)`: the diagrams with `X(i, j)` a zero object for `i ≠ j`.
Definition 5.18 takes C a pointed, finitely complete and cocomplete quasi-category; here C is
any simplicial set, so statements using it must carry that regime.
See more: Groth, A short course on ∞-categories, Definition 5.18.
Catalogue: ht-def-prespectrum-object. -/
def prespectrumObjects : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C).Subcomplex :=
  fullSubcomplex _ fun X ↦ ∀ i j : ℤ, i ≠ j → IsZeroVertex C (gridValue C X (i, j))

/-- The inclusion `Q_n = {(i, j) | i ≠ j ∨ i = j ≥ n} ⊆ ℤ × ℤ`, on nerves.
See more: Groth, A short course on ∞-categories, p. 65, unnumbered (construction of L_n after
Proposition 5.23).
Catalogue: ht-con-construction-of-l-n-via-restriction-and-right-kan-extension. -/
abbrev belowInclusion (n : ℤ) :=
  gridMap.{u} (Subtype.mono_coe fun p : ℤ × ℤ ↦ p.1 ≠ p.2 ∨ n ≤ p.1)

/-- `Ω^{∞-n} : Sp(C) ⟶ C`, evaluation of a spectrum object of `Sp(C) = SSet.stabilization C`
at `(n, n)`.
See more: Groth, A short course on ∞-categories, p. 66, unnumbered (after Proposition 5.25).
Catalogue: ht-con-suspension-spectrum-functor-2. -/
def stabilizationEval (n : ℤ) : (stabilization C : SSet.{u}) ⟶ C :=
  (stabilization C).ι ≫ evalAt C (gridVertex (n, n))

/-- `Σ^{∞-n} ⊣ Ω^{∞-n} : C ⇄ Sp(C)` in `SSet.QCat`.
See more: Groth, A short course on ∞-categories, p. 66, unnumbered (after Proposition 5.25).
Catalogue: ht-con-suspension-spectrum-functor-2. -/
structure SuspensionSpectrumAdjunction (n : ℤ) [C.Quasicategory]
    [(stabilization C : SSet.{u}).Quasicategory] where
  /-- The suspension spectrum functor `Σ^{∞-n}`. -/
  sigma : (⟨C, ‹_›⟩ : QCat.{u}) ⟶ ⟨stabilization C, ‹_›⟩
  /-- `Σ^{∞-n} ⊣ Ω^{∞-n}`. -/
  adj : Bicategory.Adjunction sigma (ObjectProperty.homMk (stabilizationEval C n))

/-- The ∞-category of spectra `Sp = Sp(S_*)`.
See more: Groth, A short course on ∞-categories, p. 66, unnumbered (after Proposition 5.25).
Catalogue: ht-con-suspension-spectrum-functor-2. -/
abbrev infinityCategoryOfSpectra : SSet.{u + 1} :=
  (stabilization infinityCategoryOfPointedSpaces.{u} : SSet.{u + 1})

variable [infinityCategoryOfSpaces.{u}.Quasicategory]
  [infinityCategoryOfPointedSpaces.{u}.Quasicategory]
  [infinityCategoryOfSpectra.{u}.Quasicategory]
  {plus : (⟨infinityCategoryOfSpaces.{u}, ‹_›⟩ : QCat.{u + 1}) ⟶
    ⟨infinityCategoryOfPointedSpaces, ‹_›⟩}

/-- The sphere spectrum `Σ^∞ S⁰`, `S⁰ = Δ⁰_+` (`+` of a final object `pt` of `S`).
See more: Groth, A short course on ∞-categories, p. 66, unnumbered (before Corollary 5.27).
See more: Lurie, Higher Algebra, p. 157, prose (before Corollary 1.4.4.6).
See more: Nikolaus–Scholze, On topological cyclic homology, §II.2, following Definition II.2.1.
See more: Lurie, Survey of elliptic cohomology, §3.1, unnumbered (prose).
Catalogue: ht-def-sphere-spectrum-2. -/
def sphereSpectrum
    (_ : Bicategory.Adjunction plus
      (ObjectProperty.homMk (pointedObjectCategory.forget infinityCategoryOfSpaces.{u})))
    (Sig : SuspensionSpectrumAdjunction infinityCategoryOfPointedSpaces.{u} 0)
    {pt : infinityCategoryOfSpaces.{u} _⦋0⦌} (_ : IsHomTerminal _ pt) :
    infinityCategoryOfSpectra.{u} _⦋0⦌ := Sig.sigma.hom.app _ (plus.hom.app _ pt)

variable
  (P : Bicategory.Adjunction plus
    (ObjectProperty.homMk (pointedObjectCategory.forget infinityCategoryOfSpaces.{u})))
  (Sig : SuspensionSpectrumAdjunction infinityCategoryOfPointedSpaces.{u} 0)

/-- The smash product `⊗ : Sp × Sp ⟶ Sp`: it preserves small colimits in each variable, and it is
unital for `S`, associative and symmetric in `hSp`.
See more: Groth, A short course on ∞-categories, p. 69, unnumbered (after Proposition 5.35).
See more: Lurie, Higher Algebra, p. 13, prose (Notation and Terminology).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §3.3, unnumbered.
See more: Lurie, Higher Algebra, §4.8.2, p. 716, prose.
See more: Lurie, Higher Algebra, §Notation and Terminology, unnumbered.
Catalogue: ht-con-smash-product-of-spectra. -/
structure SmashProduct {pt : infinityCategoryOfSpaces.{u} _⦋0⦌} (hpt : IsHomTerminal _ pt) where
  /-- The pairing `E, F ↦ E ⊗ F`. -/
  tensor : infinityCategoryOfSpectra.{u} ⊗ infinityCategoryOfSpectra.{u} ⟶
    infinityCategoryOfSpectra.{u}
  /-- `⊗` preserves small colimits separately in each variable. -/
  preservesColimits : PreservesSmallColimitsSeparately.{u} tensor
  /-- The sphere spectrum is a left unit, up to isomorphism. -/
  unit_tensor (X : infinityCategoryOfSpectra.{u} _⦋0⦌) :
    VertexIso _ (tensor.app _ (sphereSpectrum P Sig hpt, X)) X
  /-- The sphere spectrum is a right unit, up to isomorphism. -/
  tensor_unit (X : infinityCategoryOfSpectra.{u} _⦋0⦌) :
    VertexIso _ (tensor.app _ (X, sphereSpectrum P Sig hpt)) X
  /-- The pairing is associative on objects, up to isomorphism. -/
  assoc (X Y Z : infinityCategoryOfSpectra.{u} _⦋0⦌) :
    VertexIso _ (tensor.app _ (tensor.app _ (X, Y), Z)) (tensor.app _ (X, tensor.app _ (Y, Z)))
  /-- The pairing is commutative on objects, up to isomorphism. -/
  comm (X Y : infinityCategoryOfSpectra.{u} _⦋0⦌) :
    VertexIso _ (tensor.app _ (X, Y)) (tensor.app _ (Y, X))

end SSet
