import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.LanglandsSatake.ExternalProduct
import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.LanglandsSatake.SmoothProduct

/-!
# The twisted exterior product and convolution

On windows of levels `a ≤ b` a graph `Γ` of a loop `g` and the window of a lattice `h Λ₀` go by
`π = (q, act)` to the pair `(g Λ₀, g h Λ₀)`; on loops this is the quotient map of the twisted
product `Gr ×~ Gr`, with fibres the jets of order `2a`.  The twisted exterior product of modules
`A` on the window of level `b` and `B` on that of level `a` is the descent along `π` of the lift of
`A` times `B`: the lowest cohomology of its direct image.  Its direct image by the second
projection is the convolution `A ⋆ B`.

## Main definitions

* `LanglandsSatake.twistedProduct`: the functor `(A, B) ↦ A ⊠~ B`.
* `LanglandsSatake.convolution`: the functor `(A, B) ↦ A ⋆ B` to the derived category.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] smooth_prod

variable (ρ : MatrixRealisation k H) [CharZero k]

/-- The source of the twisted exterior product: a graph of levels `a`, `b` and a point of the
window of level `a`. -/
abbrev torsorProduct (a b : ℕ) : Over (Spec (CommRingCat.of k)) :=
  graphAmbient ρ a b ⨯ ρ.latticeAmbient a k

/-- The pairs of windows of level `b` in which the twisted product lies. -/
abbrev pairAmbient (b : ℕ) : Over (Spec (CommRingCat.of k)) :=
  ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k

/-- Descent along `π`: a module goes to the cohomology of its direct image in the degree
`-d(a)`, `d(a)` the dimension of the fibres. -/
def pairDescent (a b : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf (torsorProduct ρ a b)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (torsorProduct ρ a b)))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)))
  DerivedCategory.singleFunctor _ 0 ⋙ directImage (graphPair ρ a b) ⋙
    DerivedCategory.homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ))

/-- The **twisted exterior product** `A ⊠~ B` on the twisted product `Gr ×~ Gr = LG ×^{L⁺G} Gr`, for
D-modules `A` and `B` on the affine Grassmannian, `B` equivariant for the arcs. As in the source it
is formed at finite level. A D-module on the part `Gr^(N)`, which is closed in the smooth window of
each level `b ≥ N`, is one on the window supported there; here `A` lives on `Gr^(b-a)`, in the
window of level `b`, and `B` on `Gr^(a)`, in that of level `a`. The loops of level `b - a` modulo
the arcs congruent to `1` modulo `t^{2a}` are a torsor `p : E ⟶ Gr^(b-a)`, and `graphLift` is the
inverse image `p^* A`. The module `p^* A ⊠ B` on `E × Gr^(a)` descends along the quotient map
`π : E × Gr^(a) ⟶ Gr^(b-a) ×~ Gr^(a)`, and the value is the module on the twisted product, which
lies in pairs of lattices by `[g, h] ↦ (g Λ₀, g h Λ₀)`. As in the source the group is connected and
reductive and `k` is algebraically closed; for other groups, fields and modules the default is the
value of the same formula, which is zero for `b < a`.

See more: ginzburg-perverse-loop-group p.30, zhu-intro-affine-grassmannians p.58, zhu-intro-affine-grassmannians p.86, zhu-intro-affine-grassmannians p.88
Convention: a module on `Gr^(N)` is one on the smooth window supported there; `E`: loops of level `b-a` mod arcs; `Gr ×~ Gr` lies in pairs `(g, g h)`; descent inverts `π^*` shifted by `d = dim π`: its right adjoint `H^{-d} π_*`; for `a ≤ b`, `A` on `Gr^(b-a)`, `B` on `Gr^(a)`, both equivariant; else a default. -/
def twistedProduct (a b : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)) :=
  graphLift ρ a b ⋙ externalProduct (graphAmbient ρ a b) (ρ.latticeAmbient a k) ⋙
    (Functor.whiskeringRight _ _ _).obj (pairDescent ρ a b)

/-- The **convolution** `A ⋆ B = m_* (A ⊠~ B)` of D-modules on the affine Grassmannian: the de Rham
direct image of the twisted exterior product along the convolution map `m : Gr ×~ Gr ⟶ Gr`, the
second projection of the pairs `(g Λ₀, g h Λ₀)`. It is a complex on `Gr`, in the window of level
`b`, for `A` on the part `Gr^(b-a)` and `B`, equivariant for the arcs, on the part `Gr^(a)`. The
group is connected and reductive and `k` is algebraically closed; for other groups, fields and
modules the default is the value of the same formula, which is zero for `b < a`.

See more: ginzburg-perverse-loop-group p.30, ginzburg-perverse-loop-group p.24, zhu-intro-affine-grassmannians p.58
Convention: D-modules for perverse sheaves; levels `a ≤ b` stand for the ind-scheme: a module on `Gr^(N)` is one on the smooth window supported there, `A` is on `Gr^(b-a)`, `B` on `Gr^(a)`; `m`, on pairs `(g, g h)` the second projection, is proper on bounded parts, so `m_! = m_*`; elsewhere a stated default. -/
def convolution (a b : ℕ)
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))] :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)) ⥤
        DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)))
  twistedProduct ρ a b ⋙ (Functor.whiskeringRight _ _ _).obj
    (DerivedCategory.singleFunctor _ 0 ⋙
      directImage (prod.snd : pairAmbient ρ b ⟶ ρ.latticeAmbient b k))

/-- Descent along `π` is additive. -/
instance additive_pairDescent (a b : ℕ) : (pairDescent ρ a b).Additive := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (torsorProduct ρ a b)))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)))
  have : (directImage (graphPair ρ a b)).Additive := inferInstance
  unfold pairDescent
  infer_instance

/-- The twisted exterior product is additive in the second variable. -/
instance additive_twistedProduct_obj (a b : ℕ)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :
    ((twistedProduct ρ a b).obj A).Additive :=
  inferInstanceAs ((((externalProduct (graphAmbient ρ a b) (ρ.latticeAmbient a k)).obj
    ((graphLift ρ a b).obj A)) ⋙ pairDescent ρ a b).Additive)

/-- Convolution is additive in the second variable. -/
instance additive_convolution_obj (a b : ℕ)
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))]
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :
    ((convolution ρ a b).obj A).Additive := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)))
  exact inferInstanceAs (((twistedProduct ρ a b).obj A ⋙ DerivedCategory.singleFunctor _ 0 ⋙
      directImage (prod.snd : pairAmbient ρ b ⟶ ρ.latticeAmbient b k)).Additive)

end LanglandsSatake

end
