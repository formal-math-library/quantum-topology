/-
Relaxed morphisms of sectors, the dewhiskers, the switch and the whisker associators.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VacuumFusionExists
import Canon.FieldTheoryResults.ConformalNets.CanonicalMaps

/-!
# The interchange cells of conformal nets

The dewhiskers and the switch are built from the unitors and the `1 ⊠ 1` isomorphism on vacuum
sectors and extended to all sectors by naturality in linear maps that need not be linear around one
of the two defect points. The whisker associators are composites of the `1 ⊠ 1` isomorphism and the
associator of Connes fusion. Here we say when given morphisms of sectors are these maps. There is
exactly one `1 ⊠ 1` isomorphism.

In the coordinates of the circle of `ConformalNet.Sector`, where the hexagon of the source is
scaled by `2/3`, the intervals `[-1, 4]` and `[2, 7]` of the source are `[-5/3, 5/3]` in the
coordinates of the upper and of the lower defect point.

## Main definitions

* `Supplements.ConformalNets.vacuumFusion`: the `1 ⊠ 1` isomorphism.
* `FurtherTheory.ConformalNets.IsUpperRelaxedMap`,
  `FurtherTheory.ConformalNets.IsLowerRelaxedMap`: the morphisms of `CN^∼` and of `CN_∼`.
* `FurtherTheory.ConformalNets.IsRightDewhiskerMap`,
  `FurtherTheory.ConformalNets.IsLeftDewhiskerMap`: the dewhiskers.
* `FurtherTheory.ConformalNets.IsFirstHalfSwitch`,
  `FurtherTheory.ConformalNets.IsSecondHalfSwitch`: the half switches.
* `FurtherTheory.ConformalNets.IsSwitchMap`: the switch.
* `FurtherTheory.ConformalNets.IsRightWhiskerAssociatorMap`,
  `FurtherTheory.ConformalNets.IsLeftWhiskerAssociatorMap`,
  `FurtherTheory.ConformalNets.IsMiddleWhiskerAssociatorMap`: the whisker associators.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets

noncomputable section

/-- The `1 ⊠ 1` isomorphism for the vacuum sectors and fusions chosen in `O`. It exists, and it is
the only one. -/
def Supplements.ConformalNets.vacuumFusion (O : Operations) : VacuumFusion O :=
  (nonempty_vacuumFusion O).some

open Supplements.ConformalNets

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The interval `[-5/3, 5/3]` in the coordinate of a defect point: the closed complement of the
middle third of the half circle around the other defect point. It is the interval `[-1, 4]` of the
source around the upper point and, reversed, `[2, 7]` around the lower one. -/
def awayFromDefect : BiInterval :=
  ⟨⟨-(5 / 3), 5 / 3, by norm_num⟩, by norm_num, by norm_num, true⟩

/-- It is an interval around the upper defect point. -/
theorem isUpper_awayFromDefect : awayFromDefect.IsUpper :=
  ⟨rfl, show (-2 : ℝ) < -(5 / 3) by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩

/-- Reversed, it is an interval around the lower defect point. -/
theorem isLower_awayFromDefect_reverse : awayFromDefect.reverse.IsLower :=
  ⟨rfl, show (-2 : ℝ) < -(5 / 3) by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩

section Relaxed

variable {A A' B B' : Net} {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'}
  {α : NetIso A A'} {β : NetIso B B'}

/-- `T`, with the isomorphism `ε` of the lower defects, is a morphism of `CN^∼`, the category of
sectors with linearity relaxed around the upper defect point: `T` is linear over `ε` for the algebra
of the closed complement of `[1, 2]` in the hexagon, which contains the lower defect point. Between
vacuum sectors these are the maps `b ∘ H₀(ε)` with `b` in the algebra of `[1, 2]`, as the source
says (`FurtherTheory.ConformalNets.InterchangeTests.isUpperRelaxedMap_vacuum_iff`).

See more: bdh-conformal-nets-iv p.19 -/
def IsUpperRelaxedMap (ε : DefectIsoOver α β E E') (H : Sector D E) (H' : Sector D' E')
    (T : H.space →L[ℂ] H'.space) : Prop :=
  ∀ x, T ∘L H.lower _ isLower_awayFromDefect_reverse x =
    H'.lower _ isLower_awayFromDefect_reverse (ε.hom _ x) ∘L T

/-- `T`, with the isomorphism `δ` of the upper defects, is a morphism of `CN_∼`, the category of
sectors with linearity relaxed around the lower defect point: `T` is linear over `δ` for the algebra
of the closed complement of `[4, 5]` in the hexagon, which contains the upper defect point. Between
vacuum sectors these are the maps `b ∘ H₀(δ)` with `b` in the algebra of `[4, 5]`
(`FurtherTheory.ConformalNets.InterchangeTests.isLowerRelaxedMap_vacuum_iff`).

See more: bdh-conformal-nets-iv p.19 -/
def IsLowerRelaxedMap (δ : DefectIsoOver α β D D') (H : Sector D E) (H' : Sector D' E')
    (T : H.space →L[ℂ] H'.space) : Prop :=
  ∀ x, T ∘L H.upper _ isUpper_awayFromDefect x =
    H'.upper _ isUpper_awayFromDefect (δ.hom _ x) ∘L T

end Relaxed

section Induced

/-- `h` is the map of horizontal fusions induced by the linear maps `f` and `g`: it carries
`ξ ⊠ η` to `f ξ ⊠ g η`. -/
def IsFusedMap {A B C : Net} {D₁ E₁ D₁' E₁' : BicolouredNet A B}
    {D₂ E₂ D₂' E₂' : BicolouredNet B C} {F₁ F₂ F₁' F₂' : BicolouredNet A C}
    {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {φ' : BicolouredNet.Fusion D₁' D₂' F₁'}
    {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'} {H : Sector D₁ E₁} {K : Sector D₂ E₂}
    {L : Sector F₁ F₂} {H' : Sector D₁' E₁'} {K' : Sector D₂' E₂'} {L' : Sector F₁' F₂'}
    (c : HorizontalFusion S φ ψ H K L) (c' : HorizontalFusion S φ' ψ' H' K' L')
    (f : H.space →L[ℂ] H'.space) (g : K.space →L[ℂ] K'.space) (h : L.space →L[ℂ] L'.space) :
    Prop :=
  IsFusedOperator (NormalStarAlgHom.id _) c.product c'.product (LinearIsometryEquiv.refl ℂ S.space)
    f g
    ((c'.iso.symm : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L h ∘L
      (c.iso : c.product.toBimodule.space →L[ℂ] L.space))

/-- `V` is the map of vertical fusions induced by the linear maps `a` and `b`: it carries `ξ ⊠ η`
to `a ξ ⊠ b η`. -/
def IsVerticalMap {A B : Net} {D D' E G G' : BicolouredNet A B}
    {S : StandardForm (E.alg BiInterval.standard).alg} {H : Sector D E} {K : Sector E G}
    {L : Sector D G} {H' : Sector D' E} {K' : Sector E G'} {L' : Sector D' G'}
    (c : VerticalFusion S H K L) (c' : VerticalFusion S H' K' L')
    (a : H.space →L[ℂ] H'.space) (b : K.space →L[ℂ] K'.space) (V : L.space →L[ℂ] L'.space) :
    Prop :=
  IsFusedOperator (NormalStarAlgHom.id _) c.product c'.product (LinearIsometryEquiv.refl ℂ S.space)
    a b ((c'.iso.symm : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L V ∘L
      (c.iso : c.product.toBimodule.space →L[ℂ] L.space))

/-- `V` is the map induced by the maps `a` and `b` of two vertically composed sectors into the
vacuum sector `H₀` of the defect between them: the map `a ⊠ b` into `H₀ ⊠ H₀` followed by the
unitor of `H₀`, so that `ξ ⊠ η` goes to `(a ξ) (b η)`, the standard space being read in `H₀`
through `u`. -/
def IsVacuumPairing {A B : Net} {D E G : BicolouredNet A B}
    {S : StandardForm (E.alg BiInterval.standard).alg} {H : Sector D E} {K : Sector E G}
    {L : Sector D G} {H₀ : Sector E E} (c : VerticalFusion S H K L)
    (u : S.space ≃ₗᵢ[ℂ] H₀.space) (a : H.space →L[ℂ] H₀.space) (b : K.space →L[ℂ] H₀.space)
    (V : L.space →L[ℂ] H₀.space) : Prop :=
  ∀ (ξ : S.boundedVectors H.toBimodule) η,
    V (c.iso (c.product.tmul ξ η)) = a (ξ.1 (u.symm (b η)))

end Induced

variable (O : FieldTheoryResults.ConformalNets.Operations) (Ω : VacuumFusion O) {A B C N : FiniteNet}

/-- `t` is the isomorphism from a sector `W` to its vertical fusion with itself that an isomorphism
`r` of `W` with the vacuum sector of `F` gives: `r`, then the inverse of the top identity [2-1],
then the inverse of `r` in both rows. -/
def IsVacuumDoubling {F : Defect A C} {W : DefectSector F F}
    (r : (⟨A, C, F, F, W⟩ : SectorObj) ⟶ ⟨A, C, F, F, O.vacuum F⟩)
    (t : W.sector.space →L[ℂ] (O.vertical W W).sector.space) : Prop :=
  ∃ (j : (⟨A, C, F, F, O.vertical (O.vacuum F) (O.vacuum F)⟩ : SectorObj) ≅
      ⟨A, C, F, F, O.vacuum F⟩)
    (q : (O.vertical W W).sector.space ≃L[ℂ]
      (O.vertical (O.vacuum F) (O.vacuum F)).sector.space),
    IsTopUnitMap O (O.vacuum F) j.hom ∧
      IsVerticalMap (O.verticalFusion W W) (O.verticalFusion (O.vacuum F) (O.vacuum F)) r.toCLM
        r.toCLM q ∧
        t = q.symm ∘L j.inv.toCLM ∘L r.toCLM

/-- `f` is the right dewhisker [2-6] at the vertically composed sectors `H` and `K` and the defect
`E`. It lies over identities. On vacuum sectors it is `τ₀`, the composite of the top identity [2-1]
beside the vacuum sector of `E`, the `1 ⊠ 1` isomorphism, the inverse of [2-1] and the inverse of
the `1 ⊠ 1` isomorphism in both rows: here `p` followed by `t`. And it is natural in morphisms `a`
of `CN^∼` from `H` and `b` of `CN_∼` from `K`: the map `(a ⊠ b) ⊠ 1` followed by `τ₀` is `f`
followed by `(a ⊠ 1) ⊠ (b ⊠ 1)`.

There is exactly one right dewhisker (`existsUnique_isRightDewhiskerMap`), and the right dewhiskers
of all sectors are the extension of `τ₀` by naturality, as the source constructs it
(`forall_isRightDewhiskerMap_iff`).

See more: bdh-conformal-nets-iv p.21
See more: bdh-conformal-nets-iv p.22
Convention: the extension of `τ₀` by naturality in the relaxed morphisms is stated for morphisms into vacuum sectors over identities of defects, which separate the vectors, so that it determines the map; naturality in isomorphisms of defects is asked of dicategory objects. -/
def IsRightDewhiskerMap {D₁ D₂ D₃ : Defect A B} (H : DefectSector D₁ D₂)
    (K : DefectSector D₂ D₃) (E : Defect B C)
    (f : (⟨A, C, _, _, O.whiskerRight (O.vertical H K) E⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerRight K E)⟩) : Prop :=
  (SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D₁ E⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D₃ E⟩ : DefectObj)) ∧
    ∃ i p t, IsTopUnitMap O (O.vacuum D₂) i ∧
      IsFusedMap (O.rightFusion (O.vertical (O.vacuum D₂) (O.vacuum D₂)) E)
        (O.rightFusion (O.vacuum D₂) E) i.toCLM (ContinuousLinearMap.id ℂ _) p ∧
      IsVacuumDoubling O (Ω.hom D₂ E) t ∧ ∀ a b V X P Q Z,
        IsUpperRelaxedMap (DefectIsoOver.id D₂.net) H.sector (O.vacuum D₂).sector a →
        IsLowerRelaxedMap (DefectIsoOver.id D₂.net) K.sector (O.vacuum D₂).sector b →
        IsVerticalMap (O.verticalFusion H K) (O.verticalFusion _ _) a b V →
        IsFusedMap (O.rightFusion _ E) (O.rightFusion _ E) V (ContinuousLinearMap.id ℂ _) X →
        IsFusedMap (O.rightFusion H E) (O.rightFusion _ E) a (ContinuousLinearMap.id ℂ _) P →
        IsFusedMap (O.rightFusion K E) (O.rightFusion _ E) b (ContinuousLinearMap.id ℂ _) Q →
        IsVerticalMap (O.verticalFusion _ _) (O.verticalFusion _ _) P Q Z →
          Z ∘L f.toCLM = t ∘L p ∘L X

/-- `f` is the left dewhisker [2-7] at the defect `D` and the vertically composed sectors `H` and
`K`, the mirror image of the right one. It lies over identities, on vacuum sectors it is the
composite of [2-1], the `1 ⊠ 1` isomorphism `l` on the left whisker and their inverses, and it is
natural in morphisms `a` of `CN^∼` from `H` and `b` of `CN_∼` from `K`.

There is exactly one left dewhisker (`existsUnique_isLeftDewhiskerMap`), and the left dewhiskers of
all sectors are the extension of that composite by naturality (`forall_isLeftDewhiskerMap_iff`).

See more: bdh-conformal-nets-iv p.23
Convention: the extension by naturality in the relaxed morphisms is stated for morphisms into vacuum sectors over identities of defects, as for the right dewhisker. -/
def IsLeftDewhiskerMap (D : Defect A B) {E₁ E₂ E₃ : Defect B C} (H : DefectSector E₁ E₂)
    (K : DefectSector E₂ E₃)
    (f : (⟨A, C, _, _, O.whiskerLeft D (O.vertical H K)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vertical (O.whiskerLeft D H) (O.whiskerLeft D K)⟩) : Prop :=
  (SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E₁⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E₃⟩ : DefectObj)) ∧
    ∃ i p l t, IsTopUnitMap O (O.vacuum E₂) i ∧
      IsFusedMap (O.leftFusion D (O.vertical (O.vacuum E₂) (O.vacuum E₂)))
        (O.leftFusion D (O.vacuum E₂)) (ContinuousLinearMap.id ℂ _) i.toCLM p ∧
      IsVacuumExpansion O Ω D E₂ (Ω.hom D E₂) l ∧ IsVacuumDoubling O l t ∧ ∀ a b V X P Q Z,
        IsUpperRelaxedMap (DefectIsoOver.id E₂.net) H.sector (O.vacuum E₂).sector a →
        IsLowerRelaxedMap (DefectIsoOver.id E₂.net) K.sector (O.vacuum E₂).sector b →
        IsVerticalMap (O.verticalFusion H K) (O.verticalFusion _ _) a b V →
        IsFusedMap (O.leftFusion D _) (O.leftFusion D _) (ContinuousLinearMap.id ℂ _) V X →
        IsFusedMap (O.leftFusion D H) (O.leftFusion D _) (ContinuousLinearMap.id ℂ _) a P →
        IsFusedMap (O.leftFusion D K) (O.leftFusion D _) (ContinuousLinearMap.id ℂ _) b Q →
        IsVerticalMap (O.verticalFusion _ _) (O.verticalFusion _ _) P Q Z →
          Z ∘L f.toCLM = t ∘L p ∘L X

section Switch

variable {D D' : Defect A B} {E E' : Defect B C} (H : DefectSector D D') (K : DefectSector E E')

/-- The isomorphism `σ` is the first half switch, from the vertical composite of two whiskers to the
horizontal fusion `c` of `H` and `K`, and `r` and `l` are the `1 ⊠ 1` isomorphism of the defects
between them. It lies over identities; on vacuum sectors it is `1 ⊠ 1` twice, the unitor and
`1 ⊠ 1` backwards; and it is natural in morphisms `a` of `CN^∼` from `H` and `b` of `CN_∼` from `K`.

There is exactly one first half switch (`existsUnique_isFirstHalfSwitch`). On vacuum sectors it is
the composite that the source gives (`isFirstHalfSwitch_vacuum_iff`), and the first half switches of
all sectors are the extension of that composite by naturality, as the source constructs it
(`forall_isFirstHalfSwitch_iff`).

See more: bdh-conformal-nets-iv p.23
See more: bdh-conformal-nets-iv p.24
Convention: naturality is stated for morphisms into vacuum sectors over identities of defects, which separate the vectors, as for the dewhiskers. -/
def IsFirstHalfSwitch
    (r : (⟨A, C, _, _, O.whiskerRight (O.vacuum D') E⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vacuum (O.comp D' E)⟩)
    (l : (⟨A, C, _, _, O.whiskerLeft D' (O.vacuum E)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vacuum (O.comp D' E)⟩)
    {Y : DefectSector (O.comp D E) (O.comp D' E')}
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector)
    (σ : (⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerLeft D' K)⟩ : SectorObj) ≅
      ⟨A, C, _, _, Y⟩) : Prop :=
  IsVacuumExpansion O (vacuumFusion O) D' E r l ∧
    (SectorObj.upperFunctor.map σ.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map σ.hom = 𝟙 (⟨A, C, O.comp D' E'⟩ : DefectObj)) ∧
    ∀ a b P Q M Z,
      IsUpperRelaxedMap (DefectIsoOver.id D'.net) H.sector (O.vacuum D').sector a →
      IsLowerRelaxedMap (DefectIsoOver.id E.net) K.sector (O.vacuum E).sector b →
      IsFusedMap (O.rightFusion H E) (O.rightFusion (O.vacuum D') E)
        a (ContinuousLinearMap.id ℂ _) P →
      IsFusedMap (O.leftFusion D' K) (O.leftFusion D' (O.vacuum E))
        (ContinuousLinearMap.id ℂ _) b Q →
      IsFusedMap c (O.rightFusion (O.vacuum D') E) a b M →
      IsVacuumPairing (O.verticalFusion (O.whiskerRight H E) (O.whiskerLeft D' K))
        (O.vacuumIso (O.comp D' E)) (r.toCLM ∘L P) (l.toCLM ∘L Q) Z →
        r.toCLM ∘L M ∘L σ.hom.toCLM = Z

/-- The isomorphism `σ` is the second half switch, from the horizontal fusion `c` of `H` and `K` to
the other vertical composite of two whiskers, and `r` and `l` are the `1 ⊠ 1` isomorphism of the
defects between them. It is defined as the inverse of the first one with the two rows exchanged:
here `a` is a morphism of `CN_∼` from `H` and `b` one of `CN^∼` from `K`.

There is exactly one second half switch (`existsUnique_isSecondHalfSwitch`). On vacuum sectors it is
`1 ⊠ 1`, the unitor backwards and `1 ⊠ 1` backwards in both rows (`isSecondHalfSwitch_vacuum_iff`),
and the second half switches of all sectors are the extension of that composite by naturality
(`forall_isSecondHalfSwitch_iff`).

See more: bdh-conformal-nets-iv p.23
See more: bdh-conformal-nets-iv p.24
Convention: naturality is stated for morphisms into vacuum sectors over identities of defects, which separate the vectors, as for the dewhiskers. -/
def IsSecondHalfSwitch
    (r : (⟨A, C, _, _, O.whiskerRight (O.vacuum D) E'⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vacuum (O.comp D E')⟩)
    (l : (⟨A, C, _, _, O.whiskerLeft D (O.vacuum E')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vacuum (O.comp D E')⟩)
    {Y : DefectSector (O.comp D E) (O.comp D' E')}
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector)
    (σ : (⟨A, C, _, _, Y⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.vertical (O.whiskerLeft D K) (O.whiskerRight H E')⟩) : Prop :=
  IsVacuumExpansion O Ω D E' r l ∧
    (SectorObj.upperFunctor.map σ.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map σ.hom = 𝟙 (⟨A, C, O.comp D' E'⟩ : DefectObj)) ∧
    ∀ a b P Q M Z,
      IsLowerRelaxedMap (DefectIsoOver.id D.net) H.sector (O.vacuum D).sector a →
      IsUpperRelaxedMap (DefectIsoOver.id E'.net) K.sector (O.vacuum E').sector b →
      IsFusedMap (O.leftFusion D K) (O.leftFusion D (O.vacuum E'))
        (ContinuousLinearMap.id ℂ _) b P →
      IsFusedMap (O.rightFusion H E') (O.rightFusion (O.vacuum D) E')
        a (ContinuousLinearMap.id ℂ _) Q →
      IsFusedMap c (O.rightFusion (O.vacuum D) E') a b M →
      IsVacuumPairing (O.verticalFusion (O.whiskerLeft D K) (O.whiskerRight H E'))
        (O.vacuumIso (O.comp D E')) (l.toCLM ∘L P) (r.toCLM ∘L Q) Z →
        r.toCLM ∘L M = Z ∘L σ.hom.toCLM

/-- `f` is the switch [2-8] of the sectors `H` and `K`: the composite of the first half switch to a
horizontal fusion of `H` and `K` and of the second one from it. The half switches are built from the
`1 ⊠ 1` isomorphism at the defects `D'`, `E` and at the defects `D`, `E'`. There is exactly one
switch: `FurtherTheory.ConformalNets.existsUnique_isSwitchMap`.

See more: bdh-conformal-nets-iv p.23
See more: bdh-conformal-nets-iv p.24
Convention: the half switches are fixed on vacuum sectors and by naturality in the relaxed morphisms into them over identities of defects, as for the dewhiskers; any horizontal fusion of the two sectors may stand in the middle. -/
def IsSwitchMap
    (f : (⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerLeft D' K)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vertical (O.whiskerLeft D K) (O.whiskerRight H E')⟩) : Prop :=
  ∃ (Y : DefectSector (O.comp D E) (O.comp D' E'))
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector)
    (σ₁ : (⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerLeft D' K)⟩ : SectorObj) ≅
      ⟨A, C, _, _, Y⟩)
    (σ₂ : (⟨A, C, _, _, Y⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.vertical (O.whiskerLeft D K) (O.whiskerRight H E')⟩),
    IsFirstHalfSwitch O H K ((vacuumFusion O).hom D' E) ((vacuumFusion O).hom D' E) c σ₁ ∧
      IsSecondHalfSwitch O (vacuumFusion O) H K ((vacuumFusion O).hom D E')
        ((vacuumFusion O).hom D E') c σ₂ ∧
        f = σ₁.hom ≫ σ₂.hom

end Switch

/-- `g` is the associator [2-12] of the defects `D`, `E` and `G`: it lies over the identities of the
outer nets and matches the maps of the three defects into the two composites. -/
def IsDefectAssociatorMap (D : Defect A B) (E : Defect B C) (G : Defect C N)
    (g : (⟨A, N, O.comp (O.comp D E) G⟩ : DefectObj) ⟶ ⟨A, N, O.comp D (O.comp E G)⟩) : Prop :=
  (DefectObj.srcFunctor.map g = 𝟙 A ∧ DefectObj.tgtFunctor.map g = 𝟙 N) ∧
    ∃ α : DefectIsoOver (NetIso.id A.net) (NetIso.id N.net) (O.comp (O.comp D E) G).net
        (O.comp D (O.comp E G)).net,
      (∀ I y, g.iso.hom I y = α.hom I y) ∧
        BicolouredNet.IsAssociator (O.fusion D E) (O.fusion (O.comp D E) G) (O.fusion E G)
          (O.fusion D (O.comp E G)) α

/-- `f` is the associator [2-9] of two right whiskers of the sector `H`: the associator `a` of
Connes fusion, to a fusion `Y` of `H` with the fusion of the vacuum sectors of `E` and `G`, followed
by the `1 ⊠ 1` isomorphism of `E` and `G` beside `H`. Here `a` lies over the associators of defects
and carries `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`. There is exactly one:
`FurtherTheory.ConformalNets.existsUnique_isRightWhiskerAssociatorMap`.

See more: bdh-conformal-nets-iv p.24
Convention: any horizontal fusion may stand in the middle. -/
def IsRightWhiskerAssociatorMap {D D' : Defect A B} (H : DefectSector D D') (E : Defect B C)
    (G : Defect C N)
    (f : (⟨A, N, _, _, O.whiskerRight (O.whiskerRight H E) G⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.whiskerRight H (O.comp E G)⟩) : Prop :=
  ∃ (Y : DefectSector (O.comp D (O.comp E G)) (O.comp D' (O.comp E G)))
    (c : HorizontalFusion (O.middle B) (O.fusion D _) (O.fusion D' _) H.sector
      (O.whiskerRight (O.vacuum E) G).sector Y.sector)
    (a : (⟨A, N, _, _, O.whiskerRight (O.whiskerRight H E) G⟩ : SectorObj) ≅ ⟨A, N, _, _, Y⟩)
    (m : (⟨A, N, _, _, Y⟩ : SectorObj) ≅ ⟨A, N, _, _, O.whiskerRight H (O.comp E G)⟩),
    ((IsDefectAssociatorMap O D E G (SectorObj.upperFunctor.map a.hom) ∧
          IsDefectAssociatorMap O D' E G (SectorObj.lowerFunctor.map a.hom)) ∧
        ∀ (ξ : (O.middle B).boundedVectors H.sector.firstBimodule)
          (η : (O.middle C).boundedVectors (O.vacuum E).sector.firstBimodule)
          (θ : (O.middle C).boundedVectors (O.whiskerRight H E).sector.firstBimodule) ζ,
          (∀ v, θ.1 v = (O.rightFusion H E).iso ((O.rightFusion H E).product.tmul ξ (η.1 v))) →
            a.hom.toCLM ((O.rightFusion (O.whiskerRight H E) G).iso
                ((O.rightFusion (O.whiskerRight H E) G).product.tmul θ ζ)) =
              c.iso (c.product.tmul ξ ((O.rightFusion (O.vacuum E) G).iso
                ((O.rightFusion (O.vacuum E) G).product.tmul η ζ)))) ∧
      ((SectorObj.upperFunctor.map m.hom = 𝟙 (⟨A, N, O.comp D (O.comp E G)⟩ : DefectObj) ∧
          SectorObj.lowerFunctor.map m.hom = 𝟙 (⟨A, N, O.comp D' (O.comp E G)⟩ : DefectObj)) ∧
        IsFusedMap c (O.rightFusion H (O.comp E G)) (ContinuousLinearMap.id ℂ _)
          (Ω.hom E G).toCLM m.hom.toCLM) ∧
        f = a.hom ≫ m.hom

/-- `f` is the associator [2-10] of two left whiskers of the sector `K`: the inverse of the `1 ⊠ 1`
isomorphism of `D` and `E` beside `K`, to a fusion `X` of the fusion of their vacuum sectors with
`K`, followed by the associator `a` of Connes fusion. Here `a` lies over the associators of defects
and carries `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`. There is exactly one:
`FurtherTheory.ConformalNets.existsUnique_isLeftWhiskerAssociatorMap`.

See more: bdh-conformal-nets-iv p.24
Convention: any horizontal fusion may stand in the middle. -/
def IsLeftWhiskerAssociatorMap (D : Defect A B) (E : Defect B C) {G G' : Defect C N}
    (K : DefectSector G G')
    (f : (⟨A, N, _, _, O.whiskerLeft (O.comp D E) K⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.whiskerLeft D (O.whiskerLeft E K)⟩) : Prop :=
  ∃ (X : DefectSector (O.comp (O.comp D E) G) (O.comp (O.comp D E) G'))
    (c : HorizontalFusion (O.middle C) (O.fusion _ G) (O.fusion _ G')
      (O.whiskerRight (O.vacuum D) E).sector K.sector X.sector)
    (m : (⟨A, N, _, _, X⟩ : SectorObj) ≅ ⟨A, N, _, _, O.whiskerLeft (O.comp D E) K⟩)
    (a : (⟨A, N, _, _, X⟩ : SectorObj) ≅ ⟨A, N, _, _, O.whiskerLeft D (O.whiskerLeft E K)⟩),
    ((SectorObj.upperFunctor.map m.hom = 𝟙 (⟨A, N, O.comp (O.comp D E) G⟩ : DefectObj) ∧
          SectorObj.lowerFunctor.map m.hom = 𝟙 (⟨A, N, O.comp (O.comp D E) G'⟩ : DefectObj)) ∧
        IsFusedMap c (O.leftFusion (O.comp D E) K) (Ω.hom D E).toCLM (ContinuousLinearMap.id ℂ _)
          m.hom.toCLM) ∧
      ((IsDefectAssociatorMap O D E G (SectorObj.upperFunctor.map a.hom) ∧
          IsDefectAssociatorMap O D E G' (SectorObj.lowerFunctor.map a.hom)) ∧
        ∀ (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
          (η : (O.middle C).boundedVectors (O.vacuum E).sector.firstBimodule)
          (θ : (O.middle C).boundedVectors (O.whiskerRight (O.vacuum D) E).sector.firstBimodule) ζ,
          (∀ v, θ.1 v = (O.rightFusion (O.vacuum D) E).iso
              ((O.rightFusion (O.vacuum D) E).product.tmul ξ (η.1 v))) →
            a.hom.toCLM (c.iso (c.product.tmul θ ζ)) =
              (O.leftFusion D (O.whiskerLeft E K)).iso
                ((O.leftFusion D (O.whiskerLeft E K)).product.tmul ξ
                  ((O.leftFusion E K).iso ((O.leftFusion E K).product.tmul η ζ)))) ∧
        f = m.inv ≫ a.hom

/-- `f` is the associator [2-11] of a left and a right whisker of the sector `K`, the associator of
Connes fusion: it lies over the associators of defects and carries `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`.
There is exactly one: `FurtherTheory.ConformalNets.existsUnique_isMiddleWhiskerAssociatorMap`.

See more: bdh-conformal-nets-iv p.24 -/
def IsMiddleWhiskerAssociatorMap (D : Defect A B) {E E' : Defect B C} (K : DefectSector E E')
    (G : Defect C N)
    (f : (⟨A, N, _, _, O.whiskerRight (O.whiskerLeft D K) G⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.whiskerLeft D (O.whiskerRight K G)⟩) : Prop :=
  (IsDefectAssociatorMap O D E G (SectorObj.upperFunctor.map f) ∧
    IsDefectAssociatorMap O D E' G (SectorObj.lowerFunctor.map f)) ∧
    ∀ (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
      (η : (O.middle C).boundedVectors K.sector.firstBimodule)
      (θ : (O.middle C).boundedVectors (O.whiskerLeft D K).sector.firstBimodule) ζ,
      (∀ v, θ.1 v = (O.leftFusion D K).iso ((O.leftFusion D K).product.tmul ξ (η.1 v))) →
        f.toCLM ((O.rightFusion (O.whiskerLeft D K) G).iso
            ((O.rightFusion (O.whiskerLeft D K) G).product.tmul θ ζ)) =
          (O.leftFusion D (O.whiskerRight K G)).iso
            ((O.leftFusion D (O.whiskerRight K G)).product.tmul ξ
              ((O.rightFusion K G).iso ((O.rightFusion K G).product.tmul η ζ)))

end FurtherTheory.ConformalNets

end
