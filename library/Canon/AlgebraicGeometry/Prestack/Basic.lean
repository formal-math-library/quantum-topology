import Canon.AlgebraicGeometry.Prestack.AffineScheme
import Canon.DerivedGeometry.ClassicalStack
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

universe u v u'

open CategoryTheory Limits Opposite Simplicial

namespace AlgebraicGeometry

/-- A *derived commutative ring* over a commutative ring `k`, in the model of simplicial
commutative `k`-algebras (model (2) of the source; for `k` a `ℚ`-algebra equivalent to connective
cdgas and to connective `E∞`-algebras over `Hk`).
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.3, unnumbered (pp. 13–14, prose).
Catalogue: rt-def-derived-commutative-ring. -/
abbrev SimplicialCommAlgebra (k : Type u) [CommRing k] : Type (u + 1) :=
  SimplicialObject (CommAlgCat.{u} k)

/-- The `n`-th homotopy module `π_n A` of a simplicial commutative `k`-algebra: the `n`-th homology
of the Moore (alternating face map) complex of the underlying simplicial `k`-module.
The Moore (alternating face map) complex is the library's realisation of `π_n`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.3, unnumbered (pp. 13–14, prose).
Catalogue: rt-def-derived-commutative-ring. -/
noncomputable def SimplicialCommAlgebra.homotopyModule {k : Type u} [CommRing k]
    (A : SimplicialObject (CommAlgCat.{u} k)) (n : ℕ) : ModuleCat.{u} k :=
  ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} k)).obj
    (A ⋙ forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))).homology n

/-- A *prestack* on a category `C` of test affine schemes: a functor `Cᵒᵖ → Spc`, with spaces
presented by simplicial sets, i.e. a simplicial presheaf on `C`.
This type admits all functors; accessibility is not asked.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §0.9.6,
unnumbered.
Catalogue: rt-def-prestack. -/
abbrev Prestack (C : Type u') [Category.{v} C] : Type (max u' (v + 1)) :=
  Cᵒᵖ ⥤ SSet.{v}

/-- The prestack `Spec T` of a test affine `T`: `S ↦ Maps(S, T)`, a discrete space (Yoneda).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §0.9.6,
unnumbered.
Catalogue: rt-def-prestack. -/
def Prestack.yoneda (C : Type u') [Category.{v} C] : C ⥤ Prestack C :=
  CategoryTheory.yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (Functor.const _)

/-- A *categorical prestack*: a functor `Y : (Sch^aff)ᵒᵖ → ∞-Cat`, `S ↦ Maps(S, Y)`, with
`∞`-categories presented by quasicategories.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §C.1.1.
Catalogue: rt-def-categorical-prestack. -/
abbrev CategoricalPrestack (C : Type u') [Category.{v} C] : Type (max u' (v + 1)) :=
  Cᵒᵖ ⥤ ObjectProperty.FullSubcategory (fun X : SSet.{v} => SSet.Quasicategory X)

open SSet.modelCategoryQuillen in
/-- A prestack with Kan-complex values as a categorical prestack, along `∞-Grpd ⊆ ∞-Cat`
(every Kan complex is a quasicategory).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §C.1.1.
Catalogue: rt-def-categorical-prestack. -/
def Prestack.toCategoricalPrestack (C : Type u') [Category.{v} C] :
    (Cᵒᵖ ⥤ HomotopicalAlgebra.FibrantObject SSet.{v}) ⥤ CategoricalPrestack C :=
  (Functor.whiskeringRight _ _ _).obj
    (ObjectProperty.ιOfLE fun (X : SSet.{v}) (_ : HomotopicalAlgebra.IsFibrant X) => inferInstance)

namespace ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- `PreStk`: prestacks over `Sch^aff`, here ALL derived affine schemes over `k` (no finiteness
condition). Over the stand-in, `M.AffineScheme` is the homotopy category `h(Sch^aff)` of derived
affines, so this is functors `h(Sch^aff)ᵒᵖ ⥤ SSet`, whose representables `Spec T` are
`π_0`-truncated (discrete), not the source's `∞`-functors `(Sch^aff)ᵒᵖ → Spc`, in which
`Maps(S, T)` is not constant for derived `S, T`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §A.1.1, unnumbered.
Catalogue: rt-not-sch-aff-prestk-appendix. -/
abbrev PreStk : Type (u + 1) := Prestack M.AffineScheme

end ConnectiveCommAlgebraModel

end AlgebraicGeometry

namespace ComplementaryLemmas.ClassicalPrestack

open DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- The base change `X_R = X ⊗_k R = X ×_k Spec R` of a prestack `X` over `k` to a `k`-algebra `R`.
Prestacks are those of the page, with a groupoid of points over every commutative `k`-algebra; `k`
may be any commutative ring.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §0.3.1,
prose.
Catalogue: rt-not-fiber-product-base-change-notation-prestacks. -/
abbrev baseChange (X : DerivedGeometry.ClassicalPrestack k) (R : CommAlgCat.{u} k) :
    DerivedGeometry.ClassicalPrestack k :=
  X.prod (ofFunctor (coyoneda.obj (op R)))

/-- `X ⊗_A B = X ×_{Spec A} Spec B`, the 2-fibre product, for `f : X → Spec A` and `g : A → B`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §0.3.1,
prose.
Catalogue: rt-not-fiber-product-base-change-notation-prestacks. -/
abbrev tensorOver {X : DerivedGeometry.ClassicalPrestack k} {A B : CommAlgCat.{u} k}
    (f : X.toBasedCategory ⥤ᵇ (ofFunctor (coyoneda.obj (op A))).toBasedCategory) (g : A ⟶ B) :
    DerivedGeometry.ClassicalPrestack k :=
  fiberProduct f (ofFunctorMap (coyoneda.map g.op))

end ComplementaryLemmas.ClassicalPrestack
