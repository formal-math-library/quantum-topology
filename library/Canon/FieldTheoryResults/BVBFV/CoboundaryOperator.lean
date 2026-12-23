/-
Coboundary operators on spaces of functionals.
-/
import Canon.FieldTheoryResults.BVBFV.VertexSum
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Monoidal

/-!
# Coboundary operators on functionals

The operators of BF-like theories are series in a variable that counts interaction vertices.  With
this variable set to one they act on functionals with formal Laurent series in `ħ` as values, and
there they are differentials.

## Main definitions

* `FieldTheoryResults.BVBFV.IsCoboundaryOperator`: a coboundary operator on functionals.
* `FieldTheoryResults.BVBFV.IsTensorProductDifferential`: the differential of a tensor product of two spaces.
-/

open BVBFV CategoryTheory HomologicalComplex

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {G : GradedSpace.{0}}

/-- The operator `T` is a **coboundary operator** on the space `H` of functionals with formal
Laurent series as values: it gives a linear map of `H` to itself over Laurent series that raises
the degree by one and squares to zero. It gives one exactly when every functional in `H` has an
image in `H`, which depends linearly on it, has the image zero and has the next degree
(`FieldTheoryResults.BVBFV.isCoboundaryOperator_iff`). The boundary operator `Ω` is one on the space of states
if all vertices have three or more half-edges and the hidden faces do not contribute, for a
unimodular theory with the master equation and words of bounded length:
`QuantisationTheory.BVBFV.isCoboundaryOperator_omega`.

See more: cmr-perturbative-quantum-gauge p.22
Convention: `T` is given on series in the vertex variable and acts on Laurent series order by order, so the existence of images is part of the claim. -/
def IsCoboundaryOperator (T : (List G.Point → StateRing) → List G.Point → StateRing)
    (H : Submodule (LaurentSeries ℂ) (List G.Point → LaurentSeries ℂ)) : Prop :=
  ∃ L : H →ₗ[LaurentSeries ℂ] H,
    (∀ F : H, IsFormalImage T F (L F)) ∧ L ∘ₗ L = 0 ∧
      ∀ (m : ℤ) (F : H), HasDegree m (F : List G.Point → LaurentSeries ℂ) →
        HasDegree (m + 1) (L F : List G.Point → LaurentSeries ℂ)

variable {H H₁ H₂ : Submodule (LaurentSeries ℂ) (List G.Point → LaurentSeries ℂ)}

variable (H) in
/-- The functionals in `H` that are homogeneous of degree `m`. -/
def homogeneousPart (m : ℤ) : Submodule (LaurentSeries ℂ) H where
  carrier := {F | HasDegree m (F : List G.Point → LaurentSeries ℂ)}
  add_mem' := fun hF hF' l hl => by simp [hF l hl, hF' l hl]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hF l hl => by simp [hF l hl]

/-- The cochain complex of homogeneous functionals in a space `H` with a linear map `d` to itself
that raises the degree by one and squares to zero. -/
def functionalComplex (d : H →ₗ[LaurentSeries ℂ] H) (hs : d ∘ₗ d = 0)
    (hd : ∀ (m : ℤ) (F : H), HasDegree m (F : List G.Point → LaurentSeries ℂ) →
      HasDegree (m + 1) (d F : List G.Point → LaurentSeries ℂ)) :
    CochainComplex (ModuleCat.{0} (LaurentSeries ℂ)) ℤ :=
  CochainComplex.of (fun m => ModuleCat.of (LaurentSeries ℂ) (homogeneousPart H m))
    (fun m => ModuleCat.ofHom (d.restrict (hd m))) fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun F => Subtype.ext (LinearMap.congr_fun hs F.1))

variable (H₁ H₂) in
/-- The product of homogeneous functionals, as a linear map on a tensor product. -/
def productMap (p q : ℤ) :
    TensorProduct (LaurentSeries ℂ) (homogeneousPart H₁ p) (homogeneousPart H₂ q) →ₗ[
      LaurentSeries ℂ] (List G.Point → LaurentSeries ℂ) :=
  TensorProduct.lift (LinearMap.mk₂ _ (fun f g => mul f.1.1 g.1.1)
    (fun f f' g => add_mul' f.1.1 f'.1.1 g.1.1) (fun c f g => smul_mul' c f.1.1 g.1.1)
    (fun f g g' => mul_add' f.1.1 g.1.1 g'.1.1) fun c f g => mul_smul' c f.1.1 g.1.1)

/-- The operator `T` is the **differential of the tensor product** of the complexes `(H₁, T₁)` and
`(H₂, T₂)` of functionals, of which products `f g` stand for `f ⊗ g`: it obeys the graded Leibniz
rule on products of homogeneous functionals (`FieldTheoryResults.BVBFV.isTensorProductDifferential_iff`).  The
linear maps `T₁` and `T₂` square to zero and raise the degree of homogeneous elements by one.  If
`F` is the product of an element `x` of the tensor product of the complexes of homogeneous
functionals, that is `∑ fₐ gₐ` for `x = ∑ fₐ ⊗ gₐ`, then `T F` is the product of `d x`, where
`d (f ⊗ g) = T₁ f ⊗ g + (-1)^|f| f ⊗ T₂ g`.  Such an operator obeys the Leibniz rule on products
(`FieldTheoryResults.BVBFV.IsTensorProductDifferential.isFormalImage_mul`), and an operator that does, and
acts linearly on a space with the products in it, is the differential
(`FieldTheoryResults.BVBFV.isTensorProductDifferential_of`).

See more: loday-vallette-algebraic-operads p.37
See more: standard textbooks
See more: cmr-perturbative-quantum-gauge p.56
Convention: the standard notion, for cohomological degrees; p.56 has the case in which `T` itself acts on both factors; `T` is given on series in the vertex variable and acts on Laurent series order by order. -/
def IsTensorProductDifferential (T : (List G.Point → StateRing) → List G.Point → StateRing)
    (T₁ : H₁ →ₗ[LaurentSeries ℂ] H₁) (T₂ : H₂ →ₗ[LaurentSeries ℂ] H₂) : Prop :=
  ∃ (hs₁ : T₁ ∘ₗ T₁ = 0) (hs₂ : T₂ ∘ₗ T₂ = 0)
    (hd₁ : ∀ (m : ℤ) (f : H₁), HasDegree m (f : List G.Point → LaurentSeries ℂ) →
      HasDegree (m + 1) (T₁ f : List G.Point → LaurentSeries ℂ))
    (hd₂ : ∀ (m : ℤ) (g : H₂), HasDegree m (g : List G.Point → LaurentSeries ℂ) →
      HasDegree (m + 1) (T₂ g : List G.Point → LaurentSeries ℂ)),
    let K := tensorObj (functionalComplex T₁ hs₁ hd₁) (functionalComplex T₂ hs₂ hd₂)
    let product (m : ℤ) : K.X m ⟶ ModuleCat.of (LaurentSeries ℂ) (List G.Point → LaurentSeries ℂ) :=
      mapBifunctorDesc fun p q _ => ModuleCat.ofHom (productMap H₁ H₂ p q)
    ∀ (m : ℤ) (x : K.X m), IsFormalImage T (product m x) (product (m + 1) (K.d m (m + 1) x))

end FieldTheoryResults.BVBFV
