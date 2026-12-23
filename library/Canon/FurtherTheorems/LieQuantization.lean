import Canon.Algebra.Lie.Bialgebra.Quantization.Hom
import Canon.Lemmas.Quantization.SeriesCalculus
import Mathlib.CategoryTheory.Functor.Basic

/-!
# Lie bialgebras over the power series ring and the category of QUE algebras

Let `k` be a field and `h` a formal variable.  A topologically free module over `k⟦h⟧` is, up to
isomorphism, a module `V⟦h⟧` of power series with coefficients in a `k`-vector space `V`, the
completed tensor product of `V⟦h⟧` and `W⟦h⟧` is `(V ⊗ W)⟦h⟧`, and a `k⟦h⟧`-linear map from `V⟦h⟧`
to `W⟦h⟧` is the sequence of its coefficients, linear maps from `V` to `W`.  In this form the file
gives the two categories between which quantisation is an equivalence.

## Main definitions

* `FurtherTheorems.LieQuantization.FormalLieBialgCat k`: the category of topologically free Lie
  bialgebras over `k⟦h⟧`.
* `FurtherTheorems.LieQuantization.QUEAlgCat k`: the category of quantized universal enveloping
  algebras over `k`.
* `FurtherTheorems.LieQuantization.IsQuantizationFunctor`: a functor to the category of QUE algebras
  quantises a family of Lie bialgebras over `k⟦h⟧`.
-/

noncomputable section

universe u v w w'

open CategoryTheory FormalLinearMap
open Finset (antidiagonal)
open scoped TensorProduct

namespace FurtherTheorems.LieQuantization

/-- A Lie bialgebra over `k⟦h⟧` that is topologically free as a module: a `k`-vector space `V` with
a Lie bracket on `V⟦h⟧` and a cobracket from `V⟦h⟧` to the completed tensor square `(V ⊗ V)⟦h⟧`,
both `k⟦h⟧`-linear and given by their coefficients `⁅x, y⁆ = ∑ bracket n x y hⁿ` and
`δ x = ∑ cobracket n x hⁿ` for `x`, `y` in `V`.  The laws are those of a Lie bialgebra: the bracket
is alternating and satisfies the Jacobi identity, the values of the cobracket are antisymmetric
tensors and it satisfies the co-Jacobi identity, and the cobracket is a cocycle,
`δ ⁅x, y⁆ = x · δ y - y · δ x` for the adjoint action `x · (a ⊗ b) = ⁅x, a⁆ ⊗ b + a ⊗ ⁅x, b⁆`.

See more: egno-tensor-categories p.134
See more: etingof-kazhdan-quantization-lie-bialgebras p.3
Convention: an object is given by its space `V` of constant terms and stands for a structure on the module `V⟦h⟧`; every topologically free module is isomorphic to one of these; by linearity the laws are stated for elements of `V`, one coefficient at a time. -/
structure FormalLieBialgCat (k : Type u) [Field k] where
  /-- The space `V` of constant terms. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  /-- The coefficients of the Lie bracket. -/
  bracket : ℕ → carrier →ₗ[k] carrier →ₗ[k] carrier
  /-- The coefficients of the cobracket. -/
  cobracket : ℕ → carrier →ₗ[k] carrier ⊗[k] carrier
  /-- `⁅x, x⁆ = 0`. -/
  bracket_self : ∀ (n : ℕ) (x : carrier), bracket n x x = 0
  /-- The Jacobi identity `⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆`. -/
  jacobi : ∀ (n : ℕ) (x y z : carrier),
    ∑ p ∈ antidiagonal n, bracket p.1 x (bracket p.2 y z) =
      ∑ p ∈ antidiagonal n, (bracket p.1 (bracket p.2 x y) z + bracket p.1 y (bracket p.2 x z))
  /-- The values of the cobracket are antisymmetric. -/
  cobracket_mem_span : ∀ (n : ℕ) (x : carrier),
    cobracket n x ∈ Submodule.span k {t | ∃ a b : carrier, t = a ⊗ₜ b - b ⊗ₜ a}
  /-- The co-Jacobi identity `(1 ⊗ δ) δ = (δ ⊗ 1) δ + τ₁₂ (1 ⊗ δ) δ`, `τ₁₂` the exchange of the
  first two factors. -/
  coJacobi : ∀ (n : ℕ) (x : carrier),
    ∑ p ∈ antidiagonal n, (cobracket p.1).lTensor carrier (cobracket p.2 x) =
      ∑ p ∈ antidiagonal n,
        (TensorProduct.assoc k carrier carrier carrier
            ((cobracket p.1).rTensor carrier (cobracket p.2 x)) +
          TensorProduct.leftComm k carrier carrier carrier
            ((cobracket p.1).lTensor carrier (cobracket p.2 x)))
  /-- The cobracket is a cocycle: `δ ⁅x, y⁆ = x · δ y - y · δ x`. -/
  cocycle : ∀ (n : ℕ) (x y : carrier),
    ∑ p ∈ antidiagonal n, cobracket p.1 (bracket p.2 x y) =
      ∑ p ∈ antidiagonal n,
        ((bracket p.1 x).rTensor carrier (cobracket p.2 y) +
            (bracket p.1 x).lTensor carrier (cobracket p.2 y) -
          ((bracket p.1 y).rTensor carrier (cobracket p.2 x) +
            (bracket p.1 y).lTensor carrier (cobracket p.2 x)))

namespace FormalLieBialgCat

variable {k : Type u} [Field k] {X Y Z : FormalLieBialgCat.{u, v} k}

instance : AddCommGroup X.carrier :=
  X.addCommGroup

instance : Module k X.carrier :=
  X.module

/-- The sequence `f` of linear maps, read as the `k⟦h⟧`-linear map from `V⟦h⟧` to `W⟦h⟧` that has
these coefficients, is a morphism of Lie bialgebras over `k⟦h⟧` from `X` to `Y`:
`f ⁅x, y⁆ = ⁅f x, f y⁆` and `(f ⊗ f) (δ x) = δ (f x)`. -/
def IsHom (X Y : FormalLieBialgCat.{u, v} k) (f : ℕ → X.carrier →ₗ[k] Y.carrier) : Prop :=
  seriesComp f (fun n => TensorProduct.lift (X.bracket n)) =
      seriesComp (fun n => TensorProduct.lift (Y.bracket n)) (seriesTensor f f) ∧
    seriesComp (seriesTensor f f) X.cobracket = seriesComp Y.cobracket f

theorem isHom_id : X.IsHom X (seriesConst LinearMap.id) := by
  constructor <;> rw [seriesTensor_seriesConst, TensorProduct.map_id, id_seriesComp, seriesComp_id]

theorem IsHom.comp {f : ℕ → X.carrier →ₗ[k] Y.carrier} {g : ℕ → Y.carrier →ₗ[k] Z.carrier}
    (hf : X.IsHom Y f) (hg : Y.IsHom Z g) : X.IsHom Z (seriesComp g f) := by
  constructor
  · rw [seriesComp_assoc, hf.1, ← seriesComp_assoc, hg.1, seriesComp_assoc,
      seriesTensor_comp_seriesTensor]
  · rw [← seriesTensor_comp_seriesTensor, seriesComp_assoc, hf.2, ← seriesComp_assoc, hg.2,
      seriesComp_assoc]

/-- The category of topologically free Lie bialgebras over `k⟦h⟧`. -/
instance category : Category (FormalLieBialgCat.{u, v} k) where
  Hom X Y := {f : ℕ → X.carrier →ₗ[k] Y.carrier // X.IsHom Y f}
  id _ := ⟨seriesConst LinearMap.id, isHom_id⟩
  comp f g := ⟨seriesComp g.1 f.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (seriesComp_id f.1)
  comp_id f := Subtype.ext (id_seriesComp f.1)
  assoc f g h := Subtype.ext (seriesComp_assoc h.1 g.1 f.1).symm

end FormalLieBialgCat

/-- A quantized universal enveloping algebra over `k`, as an object of the category of these: a Lie
algebra `g` over `k` with a Hopf algebra structure on `U(g)⟦h⟧` that reduces to that of `U(g)`
modulo `h`.

See more: egno-tensor-categories p.134
Convention: the Hopf algebra is given on the module `U(g)⟦h⟧` by coefficients, as in `QUEAlgebra`; every topologically free deformation of `U(g)` is isomorphic to one of these. -/
structure QUEAlgCat (k : Type u) [Field k] where
  /-- The Lie algebra `g`. -/
  lie : Type v
  [lieRing : LieRing lie]
  [lieAlgebra : LieAlgebra k lie]
  /-- The structure of QUE algebra on `U(g)⟦h⟧`. -/
  str : QUEAlgebra k lie

namespace QUEAlgCat

variable {k : Type u} [Field k] {A B C : QUEAlgCat.{u, v} k}

instance : LieRing A.lie :=
  A.lieRing

instance : LieAlgebra k A.lie :=
  A.lieAlgebra

theorem isHom_id : A.str.IsHom A.str (seriesConst LinearMap.id) := by
  constructor <;> simp only [seriesTensor_seriesConst, TensorProduct.map_id, id_seriesComp,
    seriesComp_id]

theorem isHom_comp
    {F : ℕ → UniversalEnvelopingAlgebra k A.lie →ₗ[k] UniversalEnvelopingAlgebra k B.lie}
    {G : ℕ → UniversalEnvelopingAlgebra k B.lie →ₗ[k] UniversalEnvelopingAlgebra k C.lie}
    (hF : A.str.IsHom B.str F) (hG : B.str.IsHom C.str G) :
    A.str.IsHom C.str (seriesComp G F) := by
  constructor
  · rw [seriesComp_assoc, hF.map_mul, ← seriesComp_assoc, hG.map_mul, seriesComp_assoc,
      seriesTensor_comp_seriesTensor]
  · rw [seriesComp_assoc, hF.map_unit, hG.map_unit]
  · rw [← seriesTensor_comp_seriesTensor, seriesComp_assoc, hF.map_comul, ← seriesComp_assoc,
      hG.map_comul, seriesComp_assoc]
  · rw [← seriesComp_assoc, hG.map_counit, hF.map_counit]

/-- The category of QUE algebras over `k`. -/
instance category : Category (QUEAlgCat.{u, v} k) where
  Hom A B := {F : ℕ → UniversalEnvelopingAlgebra k A.lie →ₗ[k]
    UniversalEnvelopingAlgebra k B.lie // A.str.IsHom B.str F}
  id _ := ⟨seriesConst LinearMap.id, isHom_id⟩
  comp F G := ⟨seriesComp G.1 F.1, isHom_comp F.2 G.2⟩
  id_comp F := Subtype.ext (seriesComp_id F.1)
  comp_id F := Subtype.ext (id_seriesComp F.1)
  assoc F G H := Subtype.ext (seriesComp_assoc H.1 G.1 F.1).symm

end QUEAlgCat

/-- The functor `Q` quantises the Lie bialgebras `J c` over `k⟦h⟧`, for `c` in a category `C`: the
QUE algebra `Q c` is a quantisation of `J c`, which means that its quasiclassical limit is the
reduction of `J c` modulo `h`, and this is natural in `c`.  So there is an isomorphism `e c` from
the Lie algebra `J c / h` to the Lie algebra of `Q c` such that `Q c` is a quantisation of the
cobracket of `J c / h`, carried over by `e c`, and for every morphism `f` of `C` the map `Q f`
modulo `h` agrees on these Lie algebras with the map `J f` modulo `h`.

See more: egno-tensor-categories p.134
Convention: the source quantises all Lie bialgebras over `k⟦h⟧`, which is the case that `J` is the identity functor of their category; any other `J` gives the same notion for a family or a subcategory of them. -/
def IsQuantizationFunctor {k : Type u} [Field k] {C : Type w} [Category.{w'} C]
    (J : C ⥤ FormalLieBialgCat.{u, v} k) (Q : C ⥤ QUEAlgCat.{u, v} k) : Prop :=
  ∃ e : ∀ c : C, (J.obj c).carrier ≃ₗ[k] (Q.obj c).lie,
    (∀ (c : C) (x y : (J.obj c).carrier), e c ((J.obj c).bracket 0 x y) = ⁅e c x, e c y⁆) ∧
    (∀ c : C, (Q.obj c).str.IsQuantization
      (TensorProduct.map (e c).toLinearMap (e c).toLinearMap ∘ₗ (J.obj c).cobracket 0 ∘ₗ
        (e c).symm.toLinearMap)) ∧
    ∀ (c d : C) (f : c ⟶ d) (x : (J.obj c).carrier),
      (Q.map f).1 0 (UniversalEnvelopingAlgebra.ι k (e c x)) =
        UniversalEnvelopingAlgebra.ι k (e d ((J.map f).1 0 x))

end FurtherTheorems.LieQuantization
