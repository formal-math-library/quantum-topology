import Canon.Lemmas.ComplementaryLemmas.LadicFunctions
import Canon.Lemmas.ComplementaryLemmas.PolynomialForms.Families
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Topology.Connected.TotallyDisconnected

universe u

open CategoryTheory Limits Opposite ComplementaryLemmas

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- A cofinal sequence of étale covers of a locally noetherian scheme `X`
(Weil II, 5.2.2, where `X` is the countable model `X₁`): a projective system `φ_a : X_a → X`
(`a ∈ ℕ`) of surjective étale morphisms, with transition maps over `X`, through some stage of which
every surjective étale morphism `U → X` factors. Over an uncountable field such a system of a
positive-dimensional `X` does not exist; see `Scheme.CountableModel`.
See more: Deligne, La conjecture de Weil II, (5.2.2), (5.2.2.1), (5.2.2.2).
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
structure EtaleCoverSystem (X : Scheme.{u}) [IsLocallyNoetherian X] where
  /-- The stages `φ_a : X_a → X` and the transition maps `X_{a+1} → X_a` over `X`. -/
  diagram : ℕᵒᵖ ⥤ Over X
  /-- Each `φ_a` is étale. -/
  etale (a : ℕᵒᵖ) : Etale (diagram.obj a).hom
  /-- Each `φ_a` is surjective. -/
  surjective (a : ℕᵒᵖ) : Surjective (diagram.obj a).hom
  /-- Every surjective étale `φ : U → X` is refined by some stage: `φ_a = g ≫ φ`. -/
  cofinal {U : Scheme.{u}} (φ : U ⟶ X) [Etale φ] [Surjective φ] :
    ∃ (a : ℕᵒᵖ) (g : (diagram.obj a).left ⟶ U), g ≫ φ = (diagram.obj a).hom

namespace EtaleCoverSystem

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The étale homotopy type `X̂(X)` (Artin–Mazur, in Deligne's Čech form): the pro-simplicial set
`a ↦ π₀ (X_a/X)^•`, the connected components of the Čech nerve of `φ_a`, whose `n`-simplices are
the components of the `(n+1)`-fold fibre product `X_a ×_X ⋯ ×_X X_a`.
See more: Deligne, La conjecture de Weil II, (5.2.2), (5.2.2.1), (5.2.2.2).
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
def homotopyType (E : EtaleCoverSystem X) : ℕᵒᵖ ⥤ SSet.{u} :=
  E.diagram ⋙
    ({ obj := fun Y => Arrow.mk Y.hom
       map := fun g => Arrow.homMk g.left (𝟙 X)
         ((Over.w g).trans (Category.comp_id _).symm) } :
      Over X ⥤ Arrow Scheme.{u}) ⋙
    SimplicialObject.cechNerve ⋙
    (SimplicialObject.whiskering Scheme.{u} (Type u)).obj
      { obj := fun Y => _root_.ConnectedComponents Y
        map := fun f => TypeCat.ofHom f.continuous.connectedComponentsMap
        map_id := fun Y => by
          ext x
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
          rfl
        map_comp := fun f g => by
          ext x
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
          rfl }

end EtaleCoverSystem

/-- Deligne's countable model of a scheme `X` over an algebraically closed field `k` (Weil II,
5.2.2; `k` algebraically closed is the source's hypothesis and is required): a countable
algebraically closed subfield `k₁ ⊆ k`, a scheme `X₁` locally of finite type over `k₁` (hence
locally noetherian), an isomorphism `X ≅ X₁ ×_{Spec k₁} Spec k` over `Spec k`, and a cofinal
sequence of étale covers of `X₁`. The étale homotopy type of `X` is that of the system over `X₁`.
See more: Deligne, La conjecture de Weil II, (5.2.2), (5.2.2.1), (5.2.2.2).
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
structure CountableModel {k : Type u} [Field k] [IsAlgClosed k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) where
  /-- The countable algebraically closed subfield `k₁` of `k`. -/
  k₁ : Subfield k
  /-- `k₁` is countable. -/
  countable : Countable k₁
  /-- `k₁` is algebraically closed. -/
  isAlgClosed : IsAlgClosed k₁
  /-- The model `X₁` of `X` over `k₁`. -/
  X₁ : Scheme.{u}
  /-- The structure morphism `X₁ → Spec k₁`. -/
  f₁ : X₁ ⟶ Spec (.of k₁)
  /-- `X₁` is locally of finite type over `k₁`. -/
  locallyOfFiniteType : LocallyOfFiniteType f₁
  /-- The identification `X ≅ X₁ ×_{Spec k₁} Spec k`. -/
  iso : X ≅ pullback f₁ (Spec.map (CommRingCat.ofHom k₁.subtype))
  /-- The identification is over `Spec k`. -/
  iso_hom_snd : iso.hom ≫ pullback.snd _ _ = f
  /-- A cofinal sequence of étale covers of `X₁`. -/
  covers : letI := LocallyOfFiniteType.isLocallyNoetherian f₁; EtaleCoverSystem X₁

namespace CountableModel

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- The model `X₁` of a countable model is locally noetherian, as it is locally of finite type over
the field `k₁` (Mathlib's `LocallyOfFiniteType.isLocallyNoetherian`); this lets the cover system of
`X₁` be used without restating the hypothesis.
See more: Deligne, La conjecture de Weil II, (5.2.2), (5.2.2.1), (5.2.2.2).
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
instance isLocallyNoetherian_X₁ (M : CountableModel X f) : IsLocallyNoetherian M.X₁ :=
  have := M.locallyOfFiniteType
  LocallyOfFiniteType.isLocallyNoetherian M.f₁

/-- The étale homotopy type `X̂(X)` of `X` over the algebraically closed field `k`: the
pro-simplicial set `a ↦ π₀ (X_a/X₁)^•` of the cover system over the countable model `X₁`.
See more: Deligne, La conjecture de Weil II, (5.2.2), (5.2.2.1), (5.2.2.2).
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
def homotopyType (M : CountableModel X f) : ℕᵒᵖ ⥤ SSet.{u} :=
  M.covers.homotopyType

end CountableModel

end AlgebraicGeometry.Scheme

namespace SSet

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℓ`-adic cochains of a simplicial set `S`: the alternating cochain complex of
`[k] ↦ (n ↦ Hom(ℤ_ℓ[S_k], ℤ_ℓ/ℓⁿ))`, valued in projective systems of `ℤ_ℓ`-modules, with the
reductions `ℤ_ℓ/ℓⁿ⁺¹ → ℤ_ℓ/ℓⁿ` as transition maps; contravariant in `S`.
See more: Deligne, La conjecture de Weil II, (5.2.1.5)–(5.2.1.7).
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
def ladicCochains : SSet.{0}ᵒᵖ ⥤ CochainComplex (ℕᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ]) ℕ :=
  let M : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ] :=
    Functor.ofOpSequence (X := fun n => ModuleCat.of ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n}))
      fun n => ModuleCat.ofHom (Submodule.factor
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ n.le_succ)))
  let G : (Type)ᵒᵖ ⥤ (ℕᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ]) :=
    (M ⋙ linearYoneda ℤ_[ℓ] (ModuleCat.{0} ℤ_[ℓ]) ⋙
      (Functor.whiskeringLeft _ _ _).obj (ModuleCat.free ℤ_[ℓ]).op).flip
  ((SimplicialObject.whiskering (Type) _).obj G.rightOp ⋙
    (Functor.opUnopEquiv SimplexCategory (ℕᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ])).inverse).leftOp ⋙
    AlgebraicTopology.alternatingCofaceMapComplex _

/-- The `ℓ`-adic functions on a pro-simplicial set `P = (P_a)_a`, a cosimplicial commutative
`ℚ_ℓ`-algebra: in degree `k` the ring `ℚ_ℓ ⊗_{ℤ_ℓ} lim_n colim_a Maps(P_{a,k}, ℤ_ℓ/ℓⁿ)`, inductive
limit over the system first, then projective limit over `n`.
See more: Deligne, La conjecture de Weil II, (5.2.1.5)–(5.2.1.7).
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
def ladicFunctions : (ℕᵒᵖ ⥤ SSet.{0})ᵒᵖ ⥤ SimplexCategory ⥤ CommAlgCat.{0} ℚ_[ℓ] where
  obj P := P.unop.flip.rightOp ⋙ LadicFunctions.onProSet ℓ
  map f := Functor.whiskerRight (NatTrans.rightOp ((flipFunctor _ _ _).map f.unop)) _

/-- The `ℚ_ℓ`-rationalisation `A` of pro-simplicial sets (Weil II, 5.2.1.6), as a contravariant
functor to the commutative dg algebras: `A(P)` consists of the polynomial differential forms on `P`,
the compatible families of forms of bounded total degree on the simplices of `P`, with coefficients
in the `ℓ`-adic functions on `P`.

Deligne takes the forms of every total degree with coefficients in `ℤ_ℓ/ℓⁿ` and passes to the limits
afterwards. As the forms of total degree at most `p` on a simplex are a free module of finite rank,
this is the same algebra. The grading is homological: a form of exterior degree `i` has degree `-i`.
See more: Deligne, La conjecture de Weil II, (5.2.1.5)–(5.2.1.7).
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
def ladicRationalModelFunctor : (ℕᵒᵖ ⥤ SSet.{0})ᵒᵖ ⥤ CommDGAlgCat.{0} ℚ_[ℓ] :=
  ladicFunctions ℓ ⋙ PolynomialForms.cosimplicialForms

/-- The `ℚ_ℓ`-rationalisation `A(P)` of a pro-simplicial set `P = (P_a)_a` (Weil II, 5.2.1.6), a
commutative dg algebra over `ℚ_ℓ`: the object map of `ladicRationalModelFunctor`. For a scheme with
countable model `M`, `A(X)` is `ladicRationalModel ℓ M.homotopyType`.
See more: Deligne, La conjecture de Weil II, (5.2.1.5)–(5.2.1.7).
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
def ladicRationalModel (P : ℕᵒᵖ ⥤ SSet.{0}) : CommDGAlgCat.{0} ℚ_[ℓ] :=
  (ladicRationalModelFunctor ℓ).obj (op P)

end SSet
