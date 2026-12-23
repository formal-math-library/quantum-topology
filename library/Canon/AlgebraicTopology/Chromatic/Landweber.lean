import Canon.AlgebraicTopology.Chromatic.CoordinateLaw
import Canon.AlgebraicTopology.GeneralizedCohomology.Basic
import Canon.AlgebraicTopology.ComplexOriented.Cobordism
import Canon.AlgebraicTopology.ComplexOriented.FormalGroupLaw
import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack
import Canon.AlgebraicGeometry.Stack.FormalGroups
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Topology.CWComplex.Classical.Finite

noncomputable section

universe u

open CategoryTheory Opposite TopPair TensorProduct

set_option quotPrecheck false in
/-- The map `X → ∗`. -/
local notation "c[" X "]" => TopCat.ofHom (ContinuousMap.const X (PUnit.unit : PUnit.{_ + 1}))

namespace MultiplicativeCohomologyTheory

variable (T : MultiplicativeCohomologyTheory.{u})

/-- The group `Aⁿ(X) = Aⁿ(X, ∅)` of a multiplicative theory `A`.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-cohomology-theory-a-g-associated-to-a-ring-and-formal-group. -/
abbrev H (n : ℤ) (X : TopCat.{u}) : Type u := (incl.op ⋙ T.A n).obj (op X)

/-- `A⁰(X)` is a commutative ring under the product of degree `0` (`(-1)^{0·0} = 1`).
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-cohomology-theory-a-g-associated-to-a-ring-and-formal-group. -/
instance ring (X : TopCat.{u}) : CommRing (T.H 0 X) where
  __ := (inferInstance : AddCommGroup (T.H 0 X))
  mul a b := T.mul X (add_zero 0) a b
  one := T.one X
  mul_assoc a b c := T.mul_assoc X (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0) a b c
  one_mul := T.one_mul X (add_zero 0)
  mul_one := T.mul_one X (add_zero 0)
  left_distrib a b c := map_add (T.mul X (add_zero 0) a) b c
  right_distrib a b c := by
    change T.mul X _ (a + b) c = T.mul X _ a c + T.mul X _ b c
    rw [map_add, AddMonoidHom.add_apply]
  zero_mul a := by
    change T.mul X _ 0 a = 0
    rw [map_zero, AddMonoidHom.zero_apply]
  mul_zero a := map_zero (T.mul X (add_zero 0) a)
  mul_comm a b := by
    change T.mul X _ a b = T.mul X _ b a
    rw [T.mul_comm X (add_zero 0) (add_zero 0), mul_zero, Int.negOnePow_zero, Units.val_one,
      one_smul]

/-- The ring map `f^* : A⁰(Y) → A⁰(X)` of `f : X ⟶ Y`.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-cohomology-theory-a-g-associated-to-a-ring-and-formal-group. -/
def pullback {X Y : TopCat.{u}} (f : X ⟶ Y) : T.H 0 Y →+* T.H 0 X where
  toFun := ((incl.op ⋙ T.A 0).map f.op).hom
  map_one' := T.map_one f
  map_mul' := T.map_mul f (add_zero 0)
  map_zero' := map_zero _
  map_add' := map_add _

/-- `Aⁿ(X)` is an `A⁰(∗)`-module: `a • x = c^*(a) · x` for `c : X → ∗`. Not a global instance: at
`n = 0`, `X = ∗` it is only propositionally equal to `Semiring.toModule` (`c^* = 𝟙^*` by
`Functor.map_id`), so it is installed locally (`attribute [local instance]`) where it is used.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-cohomology-theory-a-g-associated-to-a-ring-and-formal-group. -/
abbrev coeffModule (n : ℤ) (X : TopCat.{u}) : Module (T.H 0 (TopCat.of PUnit)) (T.H n X) where
  smul a x := T.mul X (zero_add n) (T.pullback c[X] a) x
  one_smul x := (congrArg (T.mul X (zero_add n) · x) (_root_.map_one (T.pullback c[X]))).trans
    (T.one_mul X _ x)
  mul_smul a b x :=
    (congrArg (T.mul X (zero_add n) · x) (_root_.map_mul (T.pullback c[X]) a b)).trans
      (T.mul_assoc X (add_zero 0) (zero_add n) (zero_add n) (zero_add n) _ _ x)
  smul_zero a := map_zero (T.mul X (zero_add n) (T.pullback c[X] a))
  smul_add a x y := map_add (T.mul X (zero_add n) (T.pullback c[X] a)) x y
  add_smul a b x := by
    change T.mul X _ (T.pullback c[X] (a + b)) x =
      T.mul X _ (T.pullback c[X] a) x + T.mul X _ (T.pullback c[X] b) x
    rw [map_add, map_add, AddMonoidHom.add_apply]
  zero_smul x := by
    change T.mul X _ (T.pullback c[X] 0) x = 0
    rw [map_zero, map_zero, AddMonoidHom.zero_apply]

attribute [local instance] coeffModule

/-- `f^* : Aⁿ(Y) → Aⁿ(X)` as an `A⁰(∗)`-linear map.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-cohomology-theory-a-g-associated-to-a-ring-and-formal-group. -/
def pullbackLinear (n : ℤ) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    T.H n Y →ₗ[T.H 0 (TopCat.of PUnit)] T.H n X where
  toFun := ((incl.op ⋙ T.A n).map f.op).hom
  map_add' := map_add _
  map_smul' a y := by
    have hc : ((incl.op ⋙ T.A 0).map f.op).hom (T.pullback c[Y] a) = T.pullback c[X] a := by
      change _ = ((incl.op ⋙ T.A 0).map (f ≫ c[Y]).op).hom a
      rw [op_comp, Functor.map_comp]
      rfl
    exact (T.map_mul f (zero_add n) _ y).trans (congrArg (T.mul X (zero_add n) · _) hc)

/-- `X ↦ R ⊗_{A⁰(∗)} Aⁿ(X)`, an `R`-module natural in `X`, for a ring map `φ : A⁰(∗) → R`.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-cohomology-theory-a-g-associated-to-a-ring-and-formal-group. -/
def baseChange {R : Type u} [CommRing R] (φ : T.H 0 (TopCat.of PUnit) →+* R) (n : ℤ) :
    TopCat.{u}ᵒᵖ ⥤ ModuleCat.{u} R :=
  letI := φ.toAlgebra
  { obj X := ModuleCat.of R (R ⊗[T.H 0 (TopCat.of PUnit)] T.H n X.unop)
    map f := ModuleCat.ofHom ((T.pullbackLinear n f.unop).baseChange R)
    map_id X := by
      ext1
      refine (congrArg (LinearMap.baseChange R) ?_).trans LinearMap.baseChange_id
      ext y
      change ((incl.op ⋙ T.A n).map (𝟙 X)).hom y = y
      rw [CategoryTheory.Functor.map_id]
      rfl
    map_comp f g := by
      ext1
      refine (congrArg (LinearMap.baseChange R) ?_).trans (LinearMap.baseChange_comp _ _)
      ext y
      change ((incl.op ⋙ T.A n).map (g.unop ≫ f.unop).op).hom y =
        ((incl.op ⋙ T.A n).map g.unop.op).hom (((incl.op ⋙ T.A n).map f.unop.op).hom y)
      rw [op_comp, Functor.map_comp]
      rfl }

end MultiplicativeCohomologyTheory

open TopCat in
/-- The theory `T` is periodic complex bordism `MP` and `F` is its formal group law: `T` is even and
periodic, `F` is the law of the formal group `Spf T⁰(ℂP^∞)` in a coordinate, and `F` is universal,
i.e. every formal group law over a ring `S` comes from `F` by exactly one map `T⁰(∗) → S`. That `MP`
has such a law is Quillen's theorem. Another coordinate may give another universal law; it is
isomorphic to `F`.
See more: Lurie, A survey of elliptic cohomology, §1.2, p. 5. -/
structure ComplementaryLemmas.IsBordismLaw {T : MultiplicativeCohomologyTheory.{u}}
    {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
      infiniteComplexProjectiveSpace.{u}} (Q : T.ClassicalQuillenFormalGroup μ)
    (F : FormalGroup.FGL (T.H 0 (TopCat.of PUnit))) : Prop where
  /-- `T` is even and periodic. -/
  isEvenPeriodic : T.IsEvenPeriodic
  /-- `F` is the law of `Spf T⁰(ℂP^∞)` in a coordinate. -/
  hasCoordinateLaw : HasCoordinateLaw (𝟙 (.of (T.coeff 0))) Q.toFunctor F
  /-- `F` is universal. -/
  existsUnique (S : Type u) [CommRing S] (G : FormalGroup.FGL S) :
    ∃! φ, (FormalGroup.FGL.baseChange φ).obj F = G

open TopCat in
/-- The theory `A_G`, `A_G^n(X) = MPⁿ(X) ⊗_{MP(∗)} R`, of a formal group law `G` over `R`, where
`T = MP` and `F` is its universal law over `T⁰(∗)`: base change along the map classifying `G`.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-cohomology-theory-a-g-associated-to-a-ring-and-formal-group. -/
def MultiplicativeCohomologyTheory.formalGroupTheory {T : MultiplicativeCohomologyTheory.{u}}
    {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
      infiniteComplexProjectiveSpace.{u}} {Q : T.ClassicalQuillenFormalGroup μ}
    {F : FormalGroup.FGL (T.H 0 (TopCat.of PUnit))} (hF : ComplementaryLemmas.IsBordismLaw Q F)
    {R : Type u} [CommRing R] (G : FormalGroup.FGL R) (n : ℤ) : TopCat.{u}ᵒᵖ ⥤ ModuleCat.{u} R :=
  T.baseChange (hF.existsUnique R G).exists.choose n

namespace FormalGroup.FGL

variable (R : Type u) [CommRing R]

/-- The ring `R[b₀^{±1}, b₁, b₂, …]` of `Spec R ×_{M_FG} Spec L`: coordinate changes of `G`.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-landweber-exact-formal-group. -/
abbrev CoordinateChangeRing : Type u := Localization.Away (MvPolynomial.X 0 : MvPolynomial ℕ R)

variable {R}

/-- The generic coordinate change `b(x) = Σ_{i ≥ 0} bᵢ x^{i+1}`.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-landweber-exact-formal-group. -/
def genericCoordinate : PowerSeries (CoordinateChangeRing R) :=
  PowerSeries.mk fun i =>
    if i = 0 then 0 else algebraMap (MvPolynomial ℕ R) _ (MvPolynomial.X (i - 1))

/-- `G` transported along the generic coordinate change `b`, a law over `R[b₀^{±1}, b₁, …]`.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-landweber-exact-formal-group. -/
def genericTransport (G : FGL R) : FGL (CoordinateChangeRing R) :=
  ((baseChange (algebraMap R _)).obj G).transport genericCoordinate
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, genericCoordinate,
      PowerSeries.coeff_mk, if_pos rfl])
    (by
      rw [genericCoordinate, PowerSeries.coeff_mk, if_neg one_ne_zero]
      exact IsLocalization.map_units _
        (⟨MvPolynomial.X 0, 1, pow_one _⟩ : Submonoid.powers (MvPolynomial.X 0)))

/-- `G` is Landweber-exact: `Spec R → M_FG` is flat, i.e. for the universal law `F` over `L`,
the map `L → R[b₀^{±1}, b₁, …]` classifying the generic transport of `G` is flat.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-landweber-exact-formal-group. -/
def IsLandweberFlat (G : FGL R) : Prop :=
  ∀ (L : Type u) [CommRing L] (F : FGL L),
    (∀ (S : Type u) [CommRing S] (H : FGL S), ∃! φ : L →+* S, (baseChange φ).obj F = H) →
      ∀ φ : L →+* CoordinateChangeRing R, (baseChange φ).obj F = G.genericTransport → φ.Flat

end FormalGroup.FGL

namespace ComplementaryLemmas

/-- The formal group `G` over `R` is *Landweber-exact*: the map `Spec R → M_FG` that classifies it
is flat. A coordinate of `G` exists only Zariski-locally on `Spec R`, so flatness is asked for on a
cover: over the localizations `R[f⁻¹]` at some elements `f` that generate the unit ideal, `G` has a
coordinate with a Landweber-exact formal group law.
See more: Lurie, A survey of elliptic cohomology, §1.2, p. 6, and Remark 1.8. -/
def IsLandweberExactGroup {R : CommRingCat.{u}} (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) : Prop :=
  ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s, ∃ F : FormalGroup.FGL (Localization.Away f),
    HasCoordinateLaw (CommRingCat.ofHom (algebraMap R (Localization.Away f))) G F ∧
      F.IsLandweberFlat

end ComplementaryLemmas

open TopCat in
/-- The cohomology theory of a Landweber-exact formal group law `G` over `R` (`T = MP` with its
universal law `F`): a cohomology theory `A` with `Aⁿ(X) ≅ MPⁿ(X) ⊗_{MP(∗)} R`, natural in finite
CW `X`.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-cohomology-theory-associated-to-a-landweber-exact-formal-gro. -/
structure LandweberExactTheory {T : MultiplicativeCohomologyTheory.{u}}
    {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
      infiniteComplexProjectiveSpace.{u}} {Q : T.ClassicalQuillenFormalGroup μ}
    {F : FormalGroup.FGL (T.H 0 (TopCat.of PUnit))} (hF : ComplementaryLemmas.IsBordismLaw Q F)
    {R : Type u} [CommRing R] (G : FormalGroup.FGL R) (hG : G.IsLandweberFlat)
    extends CohomologyTheory.{u} where
  /-- `Aⁿ(X) ≅ R ⊗_{T⁰(∗)} Tⁿ(X)`, naturally in finite CW complexes `X`. -/
  iso (n : ℤ) : let ι := (ObjectProperty.ι fun X : TopCat.{u} => ∃ _ :
      Topology.CWComplex (Set.univ : Set X), Topology.RelCWComplex.Finite (Set.univ : Set X)).op
    ι ⋙ incl.op ⋙ A n ≅
      ι ⋙ MultiplicativeCohomologyTheory.formalGroupTheory hF G n ⋙
        forget₂ (ModuleCat R) AddCommGrpCat

open TopCat AlgebraicGeometry in
/-- An *elliptic cohomology theory*: a commutative ring `R`, an elliptic curve `E` over `R`, an even
and weakly periodic multiplicative cohomology theory `A`, and isomorphisms `A⁰(∗) ≅ R` of rings and
`Ê ≅ Spf A⁰(ℂP^∞)` of formal groups over `R ≅ A⁰(∗)`, where `Ê` is the formal completion of `E`
along its zero section and `μ` the product of `ℂP^∞`. Neither a Weierstrass equation of `E` nor a
coordinate of its formal group is part of the data, and `A²(∗)` need not be a free module over
`A⁰(∗)`.
See more: Lurie, A survey of elliptic cohomology, Definition 1.2.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, Definition 1.7.
See more: Lurie, Elliptic Cohomology I, Definition 0.0.1.
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §1, unnumbered.
See more: Gepner–Meier, On equivariant topological modular forms, §1.1, unnumbered (p. 2, prose).
Catalogue: ht-def-elliptic-cohomology-theory-3. -/
structure EllipticCohomologyTheory
    (μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
      infiniteComplexProjectiveSpace.{u}) where
  /-- The commutative ring `R`. -/
  R : CommRingCat.{u}
  /-- The elliptic curve `E` over `R`. -/
  E : EllipticCurve R
  /-- The multiplicative cohomology theory `A`. -/
  A : MultiplicativeCohomologyTheory.{u}
  /-- `A` is even: `Aⁱ(∗) = 0` for odd `i`. -/
  isEven : A.IsEven
  /-- `A` is weakly periodic. -/
  weaklyPeriodic : A.IsWeaklyTwoPeriodic
  /-- The isomorphism `A⁰(∗) ≅ R`. -/
  coeffIso : CommRingCat.of (A.coeff 0) ≅ R
  /-- The formal group `Spf A⁰(ℂP^∞)` over `A⁰(∗)`, a functor on `A⁰(∗)`-algebras. -/
  formalGroup : A.ClassicalQuillenFormalGroup μ
  /-- The isomorphism `Ê ≅ Spf A⁰(ℂP^∞)` of formal groups: `Ê(Spec B) ≅ Spf A⁰(ℂP^∞)(B)`, natural in
  `A⁰(∗)`-algebras `B`, which are `R`-algebras by `A⁰(∗) ≅ R`. -/
  formalIso : (commAlgCatEquivUnder (.of (A.coeff 0))).functor ⋙ Under.map coeffIso.inv ⋙
    ((Over.opEquivOpUnder R).inverse ⋙ Over.post Scheme.Spec).rightOp ⋙ E.formalGroup ≅
      formalGroup.toFunctor ⋙ AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat
