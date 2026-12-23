import Canon.AlgebraicGeometry.Surface.Classification
import Canon.AlgebraicTopology.Chromatic.Landweber
import Canon.RingTheory.ReducedQuotient
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.RightDerived

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

open TopCat in
/-- An elliptic cohomology theory is *Landweber-exact* when its formal group `Ê ≅ Spf A⁰(ℂP^∞)` is:
the map `Spec A⁰(∗) → M_FG` is flat.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, §0.1,
unnumbered (prose).
Catalogue: ht-def-elliptic-cohomology-theory-2. -/
def EllipticCohomologyTheory.IsLandweberExact
    {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
      infiniteComplexProjectiveSpace.{u}} (E : EllipticCohomologyTheory μ) : Prop :=
  ComplementaryLemmas.IsLandweberExactGroup (R := .of (E.A.coeff 0)) E.formalGroup.toFunctor

open TopCat in
/-- An elliptic cohomology theory in Bruner–Rognes's sense: a Landweber-exact cohomology theory
attached to the formal group of an elliptic curve, i.e. an elliptic cohomology theory whose formal
group is Landweber-exact.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, §0.1,
unnumbered (prose).
Catalogue: ht-def-elliptic-cohomology-theory-2. -/
abbrev LandweberEllipticCohomologyTheory
    (μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
      infiniteComplexProjectiveSpace.{u}) : Type (u + 1) :=
  {E : EllipticCohomologyTheory μ // E.IsLandweberExact}

namespace ComplementaryLemmas

/-- Sheaves of abelian groups on the category of schemes, for the étale topology, have injective
resolutions. -/
instance hasInjectiveResolutions_etale :
    HasInjectiveResolutions (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u + 1}) := by
  have : EssentiallySmall.{u + 1} Scheme.{u} := inferInstance
  have := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u + 1}
    Scheme.etaleTopology.{u} AddCommGrpCat.{u + 1}
  infer_instance

/-- The sheaf `𝔾_m` for the étale topology on schemes: it is associated with `X ↦ 𝒪(X)ˣ`. -/
def unitsSheaf : Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u + 1} :=
  (presheafToSheaf _ _).obj (Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
    CommGrpCat.toAddCommGrp ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})

/-- The étale cohomology groups `Hⁿ(X, 𝔾_m)` with their pullback maps: the `n`-th right derived
functor of the sections over `X`, at the sheaf `𝔾_m` on all schemes. -/
def unitsCohomology (n : ℕ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj X := ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj X).rightDerived n).obj unitsSheaf
  map f := (NatTrans.rightDerived
    (Functor.whiskerLeft (sheafToPresheaf _ _) ((evaluation _ _).map f)) n).app unitsSheaf
  map_id X := by
    rw [CategoryTheory.Functor.map_id]
    exact congrArg (fun t => NatTrans.app t unitsSheaf) (NatTrans.rightDerived_id _ n)
  map_comp f g := by
    rw [CategoryTheory.Functor.map_comp]
    exact congrArg (fun t => NatTrans.app t unitsSheaf) (NatTrans.rightDerived_comp
      (Functor.whiskerLeft (sheafToPresheaf _ _) ((evaluation _ _).map f))
      (Functor.whiskerLeft (sheafToPresheaf _ _) ((evaluation _ _).map g)) n)

/-- The augmented algebra `R ⊕ nil(B)` of an `R`-algebra `B` with nilradical `nil(B)`: the pairs
`(r, b)` of `R × B` with `b - r` in `nil(B)`. -/
def nilExtension (R : CommRingCat.{u}) : CommAlgCat.{u} R ⥤ CommAlgCat.{u} R where
  obj B := .of R (AlgHom.equalizer
    ((Algebra.ofId R (B ⧸ nilradical B)).comp (AlgHom.fst R R B))
    ((Ideal.Quotient.mkₐ R (nilradical B)).comp (AlgHom.snd R R B)))
  map f := CommAlgCat.ofHom (AlgHom.codRestrict
    (((AlgHom.id R R).prodMap f.hom).comp (Subalgebra.val _)) _ fun x =>
      ((((CommAlgCat.nilradicalReduction R).map f).hom.commutes x.1.1).symm.trans
        (congrArg ((CommAlgCat.nilradicalReduction R).map f).hom x.2) :))

/-- The augmentation `R ⊕ nil(B) → R`. -/
def augmentation (R : CommRingCat.{u}) :
    nilExtension R ⟶ (Functor.const (CommAlgCat.{u} R)).obj (.of R R) where
  app B := CommAlgCat.ofHom ((AlgHom.fst R R B).comp (Subalgebra.val _))

/-- The *formal Brauer group* `Br̂_X` of a scheme `X` over `R`, a functor on `R`-algebras `B`: the
kernel of `H²(X ×_R Spec (R ⊕ nil(B)), 𝔾_m) → H²(X, 𝔾_m)`, the pullback along the augmentation. It
depends on the nilpotent elements of `B` alone, like every formal group. -/
def formalBrauerGroup {R : CommRingCat.{u}} (X : Over (Spec R)) :
    CommAlgCat.{u} R ⥤ AddCommGrpCat.{u + 1} :=
  Limits.kernel (Functor.whiskerRight (augmentation R)
    ((commAlgCatEquivUnder R).functor ⋙
      ((Over.opEquivOpUnder R).inverse ⋙ Over.post Scheme.Spec).rightOp ⋙
      (Over.pullback X.hom ⋙ Over.forget X.left).op ⋙ unitsCohomology 2))

end ComplementaryLemmas

open TopCat in
/-- A *K3 spectrum*, a cohomology theory attached to a K3 surface: an even and weakly periodic
multiplicative theory `A`, a K3 surface `X` over `A⁰(∗)` (a proper smooth scheme whose fibres over
fields are K3 surfaces) and an isomorphism `Br̂_X ≅ Spf A⁰(ℂP^∞)` of formal groups from the formal
Brauer group of `X`, where `μ` is the product of `ℂP^∞`. A coordinate of the formal group is not
part of the data, so `A²(∗)` need not be a free module over `A⁰(∗)`.
See more: Behrens, Topological modular and automorphic forms, §1.8, prose (Further reading:
K3 cohomology).
Catalogue: ht-con-cohomology-theory-associated-to-k3-surfaces. -/
structure K3Spectrum
    (μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
      infiniteComplexProjectiveSpace.{u}) where
  /-- The multiplicative cohomology theory `A`. -/
  A : MultiplicativeCohomologyTheory.{u}
  /-- `A` is even: `Aⁱ(∗) = 0` for odd `i`. -/
  isEven : A.IsEven
  /-- `A` is weakly periodic. -/
  weaklyPeriodic : A.IsWeaklyTwoPeriodic
  /-- The surface `X → Spec A⁰(∗)`. -/
  X : Over (Spec (.of (A.coeff 0)))
  /-- `X → Spec A⁰(∗)` is proper. -/
  isProper : IsProper X.hom
  /-- `X → Spec A⁰(∗)` is smooth of relative dimension `2`. -/
  smooth : SmoothOfRelativeDimension 2 X.hom
  /-- The fibres of `X → Spec A⁰(∗)` over fields are K3 surfaces. -/
  isK3Surface (K : Type u) [Field K] (y : Spec (.of K) ⟶ Spec (.of (A.coeff 0))) :
    IsK3Surface (Limits.pullback.snd X.hom y)
  /-- The formal group `Spf A⁰(ℂP^∞)` over `A⁰(∗)`, a functor on `A⁰(∗)`-algebras. -/
  formalGroup : A.ClassicalQuillenFormalGroup μ
  /-- The isomorphism `Br̂_X ≅ Spf A⁰(ℂP^∞)` of formal groups over `A⁰(∗)`. -/
  formalIso : ComplementaryLemmas.formalBrauerGroup X ≅
    formalGroup.toFunctor ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}
