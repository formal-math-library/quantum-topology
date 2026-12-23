/-
The composition and identity operations on nets, defects and sectors.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.Supplements.ConformalNets.CompositeGeneration
import Canon.FieldTheoryResults.ConformalNets.Fused
import Canon.FieldTheoryResults.ConformalNets.Units

/-!
# The operations of the 3-category of conformal nets

The operations on defects and sectors are fusions and vacuum sectors, each known up to an
isomorphism. A choice of them, with the identifications that come with it, fixes their values on
morphisms.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations`: chosen fusions, vacuum sectors, whiskers and identity
  sectors.
* `FieldTheoryResults.ConformalNets.IsVacuumMap`: the value of the vacuum sector on an isomorphism.
* `FieldTheoryResults.ConformalNets.IsConnesFusionMap`: the value of a Connes fusion on morphisms.
-/

open ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The composition and identity operations on objects: for defects their fusion over the middle
net, again a defect, the von Neumann algebra that the two generate on the fusion of their vacuum
sectors; for a defect its vacuum sector, on the standard form of the upper half; for sectors the
vertical and the horizontal fusion; for a defect the left and right identity sectors. The standard
forms and identifications used come along.

See more: bdh-conformal-nets-iv p.11
See more: bdh-conformal-nets-iv p.12
See more: bdh-conformal-nets-iv p.15
See more: bdh-conformal-nets-iv p.13
See more: bdh-conformal-nets-iv p.14
Convention: given on objects: identity sectors without the diffeomorphism common to all defects, which makes them functors (`IsLeftUnitFunctor`), the others with identifications that fix them on morphisms; one choice among isomorphic ones; one exists, as is proved, fusions being defects for middle nets of finite index; whiskers are horizontal fusions with vacuum sectors. In full: they are given on objects, with the identifications that determine their values on morphisms, for identity sectors once the collapse is given; these are one choice among isomorphic ones; that some choice exists, fusions of defects being defects because the middle nets have finite index, is a theorem. -/
structure Operations where
  /-- The standard form over which horizontal fusions are taken. -/
  middle (N : FiniteNet) : StandardForm (N.net.alg gluingInterval).alg
  /-- The standard form of the upper half of a defect. -/
  standard {A B : FiniteNet} (D : Defect A B) : StandardForm (D.net.alg BiInterval.standard).alg
  /-- Horizontal composition of defects. -/
  comp {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) : Defect A C
  /-- It is fusion over the middle net. -/
  fusion {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) :
    BicolouredNet.Fusion D.net E.net (comp D E).net
  /-- The vertical identity. -/
  vacuum {A B : FiniteNet} (D : Defect A B) : DefectSector D D
  /-- Its space is that of the standard form. -/
  vacuumIso {A B : FiniteNet} (D : Defect A B) :
    (standard D).space ≃ₗᵢ[ℂ] (vacuum D).sector.space
  /-- It is the vacuum sector. -/
  isBimoduleUnitary_vacuumIso {A B : FiniteNet} (D : Defect A B) :
    IsBimoduleUnitary (standard D).toBimodule (vacuum D).sector.toBimodule (vacuumIso D)
  /-- Vertical composition of sectors. -/
  vertical {A B : FiniteNet} {D E F : Defect A B} (H : DefectSector D E) (K : DefectSector E F) :
    DefectSector D F
  /-- It is Connes fusion over the middle half circle. -/
  verticalFusion {A B : FiniteNet} {D E F : Defect A B} (H : DefectSector D E)
    (K : DefectSector E F) :
    VerticalFusion (standard E) H.sector K.sector (vertical H K).sector
  /-- Horizontal composition of sectors. -/
  horizontal {A B C : FiniteNet} {D D' : Defect A B} {E E' : Defect B C} (H : DefectSector D D')
    (K : DefectSector E E') : DefectSector (comp D E) (comp D' E')
  /-- It is Connes fusion over the middle net. -/
  horizontalFusion {A B C : FiniteNet} {D D' : Defect A B} {E E' : Defect B C}
    (H : DefectSector D D') (K : DefectSector E E') :
    HorizontalFusion (middle B) (fusion D E) (fusion D' E') H.sector K.sector
      (horizontal H K).sector
  /-- The left identity sector. -/
  leftUnit {A B : FiniteNet} (D : Defect A B) : DefectSector (comp (Defect.identity A) D) D
  /-- It is a vacuum sector twisted by a collapse of the gap on the white side. -/
  isLeftIdentity_leftUnit {A B : FiniteNet} (D : Defect A B) :
    (leftUnit D).sector.IsLeftIdentity (fusion (Defect.identity A) D)
  /-- The right identity sector. -/
  rightUnit {A B : FiniteNet} (D : Defect A B) : DefectSector (comp D (Defect.identity B)) D
  /-- It is a vacuum sector twisted by a collapse of the gap on the black side. -/
  isRightIdentity_rightUnit {A B : FiniteNet} (D : Defect A B) :
    (rightUnit D).sector.IsRightIdentity (fusion D (Defect.identity B))
  /-- On every Connes fusion of vacuum sectors of two defects their composite is the von Neumann
  algebra that they generate. -/
  isGenerated_comp {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) {H : Sector D.net D.net}
    {K : Sector E.net E.net} (hH : H.IsVacuum) (hK : K.IsVacuum) (G : Sector.Gluing H K)
    {I : BiInterval} (hI : I.IsUpper)
    (hs : I.toInterval.carrier ⊆ BiInterval.standard.toInterval.carrier) :
    ∃ (M : VonNeumannAlgebra G.space)
      (π : ((comp D E).net.alg I).Elements ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      (∀ x, G.ActsOnFirst (H.upper _ hI.leftPart x) (π ((fusion D E).left I x)).1) ∧
      (∀ y, G.ActsOnSecond (K.upper _ hI.rightPart y) (π ((fusion D E).right I y)).1) ∧
      M.IsGeneratedBy (Set.range (fun x => (π ((fusion D E).left I x)).1) ∪
        Set.range fun y => (π ((fusion D E).right I y)).1) :=
    Supplements.CompositeGeneration.exists_isGeneratedBy (fusion D E) B.isConformal D.isDefect
      E.isDefect hH hK G hI hs

namespace Operations

variable (O : Operations) {A B C : FiniteNet}

/-- The right whisker of a sector with a defect: its horizontal fusion with the vacuum sector. -/
abbrev whiskerRight {D D' : Defect A B} (H : DefectSector D D') (E : Defect B C) :
    DefectSector (O.comp D E) (O.comp D' E) :=
  O.horizontal H (O.vacuum E)

/-- The identifications of a right whisker. -/
abbrev rightFusion {D D' : Defect A B} (H : DefectSector D D') (E : Defect B C) :=
  O.horizontalFusion H (O.vacuum E)

/-- The left whisker of a sector with a defect: the horizontal fusion of its vacuum sector with the
sector. -/
abbrev whiskerLeft (D : Defect A B) {E E' : Defect B C} (K : DefectSector E E') :
    DefectSector (O.comp D E) (O.comp D E') :=
  O.horizontal (O.vacuum D) K

/-- The identifications of a left whisker. -/
abbrev leftFusion (D : Defect A B) {E E' : Defect B C} (K : DefectSector E E') :=
  O.horizontalFusion (O.vacuum D) K

end Operations

variable {M M' N N' P P' : VonNeumannAlgCat.{0}}

/-- `T` is the map of vacuum sectors induced by the isomorphism `σ` of their algebras: under the
unitaries of bimodules `u` and `u'` from the standard forms it is the canonical unitary over `σ`.

See more: bdh-conformal-nets-iv p.12
See more: bdh-conformal-nets-iv p.19
Convention: the value `H_0(δ)` of the vacuum functor on an isomorphism `δ` of defects, read on the algebra of the upper half circle, where the component of `δ` is `σ`. -/
structure IsVacuumMap {X : Bimodule M.alg M.alg} {X' : Bimodule M'.alg M'.alg}
    {S : StandardForm M.alg} {S' : StandardForm M'.alg} (σ : NormalStarAlgHom M.alg M'.alg)
    (u : S.space ≃ₗᵢ[ℂ] X.space) (u' : S'.space ≃ₗᵢ[ℂ] X'.space)
    (T : X.space →L[ℂ] X'.space) : Prop where
  /-- `σ` is an isomorphism. -/
  bijective : Function.Bijective σ.toStarAlgHom
  /-- `X` is the standard bimodule by `u`. -/
  source_isBimoduleUnitary : IsBimoduleUnitary S.toBimodule X u
  /-- `X'` is the standard bimodule by `u'`. -/
  target_isBimoduleUnitary : IsBimoduleUnitary S'.toBimodule X' u'
  /-- `T` is the canonical unitary. -/
  exists_isCanonicalUnitary : ∃ W, IsCanonicalUnitary S S' σ W ∧ ∀ v, T (u v) = u' (W v)

/-- `T` is the map of Connes fusions induced by the morphisms `f` and `g` over the isomorphism `σ`
of the middle algebras: under the identifications `U` and `U'` it is their fused operator `f ⊠ g`
over `σ`.

See more: bdh-conformal-nets-iv p.12
See more: bdh-conformal-nets-iv p.13
See more: bdh-conformal-nets-iv p.19
Convention: the value of Connes fusion on morphisms, also on those that are not linear over the outer algebras; its value on objects is the given relative tensor product. -/
def IsConnesFusionMap {S : StandardForm N.alg} {S' : StandardForm N'.alg}
    {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg} {X' : Bimodule M'.alg N'.alg}
    {Y' : Bimodule N'.alg P'.alg} {L L' : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] (σ : NormalStarAlgHom N.alg N'.alg)
    (R : RelativeTensorProduct S X Y) (U : R.toBimodule.space ≃ₗᵢ[ℂ] L)
    (R' : RelativeTensorProduct S' X' Y') (U' : R'.toBimodule.space ≃ₗᵢ[ℂ] L')
    (f : X.space →L[ℂ] X'.space) (g : Y.space →L[ℂ] Y'.space) (T : L →L[ℂ] L') : Prop :=
  ∃ W, IsFusedOperator σ R R' W f g
    ((U'.symm.toContinuousLinearEquiv : L' →L[ℂ] R'.toBimodule.space) ∘L T ∘L
      (U.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L))

end FieldTheoryResults.ConformalNets
