/-
The cells of the 3-category of conformal nets that are made of identity sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CommutatorImplementer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionTriangleMiddle
import Canon.FieldTheoryResults.ConformalNets.Functors
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.Interchange
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# The cells of conformal nets made of identity sectors

The left identity sector of a defect `D` is its vacuum sector `H₀(D)`, on which the composite of an
identity defect with `D` acts from above along a diffeomorphism `Φ` that closes the gap between the
two defect points. Here we say when given maps are the quasi-identities, the passes, the identity
expansions, the flip and the swap. They are made for a `1 ⊠ 1` isomorphism `Ω`, functors `S` and `T`
of left and of right identity sectors, along `Φ` and along its mirror image, and the identifications
`u` and `v` of the vacuum sectors with these.

## Main definitions

* `Supplements.ConformalNets.IsLeftQuasiIdentity`,
  `Supplements.ConformalNets.IsRightQuasiIdentity`: the quasi-identities.
* `Supplements.ConformalNets.IsIdentityPass`: the passes through identity sectors.
* `Supplements.ConformalNets.IsIdentityExpansion`: the identity expansions.
* `Supplements.ConformalNets.IsIdentityFlip`: the flip.
* `Supplements.ConformalNets.IsIdentitySwap`: the swap.
* `Supplements.ConformalNets.HasIdentityCells`: the cells of a dicategory object made of identity
  sectors.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults FieldTheoryResults.ConformalNets FurtherTheory.ConformalNets

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard isUpper_standard)
open SectorObj (upperFunctor lowerFunctor)
open scoped commutatorElement

variable (O : FieldTheoryResults.ConformalNets.Operations) (Ω : VacuumFusion O) (Φ : ℝ → ℝ)
  (u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space)
  (v : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space)
  (S T : DefectObj ⥤ SectorObj) {A B C : FiniteNet} {D E F G : Defect A B}

/-- `σ` is the isomorphism, on the upper half circle, of the composite of an identity defect and `D`
with `D` that the left collapse `Φ` gives. -/
def IsLeftCollapseIso (D : Defect A B)
    (σ : NormalStarAlgHom ((O.comp (Defect.identity A) D).net.alg standard).alg
      (D.net.alg standard).alg) : Prop :=
  Function.Bijective σ.toStarAlgHom ∧
    ∃ (l : BiInterval.WhiteEmb standard.leftPart.oriented standard)
      (r : BiInterval.Emb standard.rightPart standard),
      ((∀ t, (l.toFun t : ℝ) = Φ (t - 1 / 3)) ∧ ∀ t, (r.toFun t : ℝ) = Φ (t + 1 / 3)) ∧
        (∀ x, σ ((O.fusion _ D).left _ x) = D.net.white l x) ∧
          ∀ y, σ ((O.fusion _ D).right _ y) = D.net.map r y

/-- `σ` is the isomorphism, on the upper half circle, of the composite of `D` and an identity defect
with `D` that the right collapse `Φ` gives. -/
def IsRightCollapseIso (D : Defect A B)
    (σ : NormalStarAlgHom ((O.comp D (Defect.identity B)).net.alg standard).alg
      (D.net.alg standard).alg) : Prop :=
  Function.Bijective σ.toStarAlgHom ∧
    ∃ (l : BiInterval.Emb standard.leftPart standard)
      (r : BiInterval.BlackEmb standard.rightPart.oriented standard),
      ((∀ t, (l.toFun t : ℝ) = Φ (t - 1 / 3)) ∧ ∀ t, (r.toFun t : ℝ) = Φ (t + 1 / 3)) ∧
        (∀ x, σ ((O.fusion D _).left _ x) = D.net.map l x) ∧
          ∀ y, σ ((O.fusion D _).right _ y) = D.net.black r y

/-- `q` is linear when `H` is twisted by `σ` above and by `τ` below. -/
def IsTwistedMap {H : DefectSector D E} {X : DefectSector F G}
    (σ : NormalStarAlgHom (F.net.alg standard).alg (D.net.alg standard).alg)
    (τ : NormalStarAlgHom (G.net.alg standard).alg (E.net.alg standard).alg)
    (q : X.sector.space ≃ₗᵢ[ℂ] H.sector.space) : Prop :=
  (∀ x ξ, q (X.sector.upper _ isUpper_standard x ξ) =
      H.sector.upper _ isUpper_standard (σ x) (q ξ)) ∧
    ∀ x ξ, q ((X.sector.toBimodule.right x).unop ξ) =
      (H.sector.toBimodule.right (τ x)).unop (q ξ)

/-- `U` reads the vacuum sector of the net `A` as the standard space over which sectors are fused:
the quarter turn of the vacuum circle, followed by a map of vacuum sectors. -/
def IsTurnedVacuum
    (U : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space) : Prop :=
  ∃ (R : (O.middle A).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity A)).space) (τ : _)
    (T : (O.vacuum (Defect.identity A)).sector.space →L[ℂ] _),
    IsQuarterRotation (O.middle A) (O.standard (Defect.identity A)) R ∧
      IsVacuumMap (X := (O.vacuum (Defect.identity A)).sector.toBimodule)
        (X' := (O.vacuum (Defect.identity A)).sector.toBimodule) τ
        (O.vacuumIso (Defect.identity A)) (O.vacuumIso (Defect.identity A)) T ∧
      ∀ w, U w = T (O.vacuumIso (Defect.identity A) (R w))

/-- `q` is the left quasi-identity, the isomorphism of `H₀(id) ⊠ H` with `H` twisted above and below
along the collapse `Φ`. Taken for all `H`, these isomorphisms are the left unitor of Conformal nets
III (`Supplements.ConformalNets.isLeftUnitor_iff`). They are the only ones that commute with the
maps from sectors to vacuum sectors that are linear over the net, where `H₀(id) ⊠ H₀(F)` goes to
`H₀(F)` by the `1 ⊠ 1` isomorphism and the map of vacuum sectors along `Φ`
(`Supplements.ConformalNets.exists_isLeftQuasiIdentity_iff`).

It is the unit isomorphism of Connes fusion: a unitary `U` that respects the right actions reads
`H₀(id)` as the standard space of the algebra over which it is fused with `H`, and `U ⊠ η` goes to
`η`. A unitary `m` of the white net, acting from above and, reflected, from below, then brings about
the twist along `Φ`.

See more: bdh-conformal-nets-iv p.25
Convention: the source refers to Conformal nets III, Definition 6.20, for this map. `Φ`, picked in the source, is any left collapse. `U` and `m` are any with these properties, and the map does not depend on them: every sector has exactly one left quasi-identity along `Φ` (`existsUnique_leftQuasiIdentity`). -/
def IsLeftQuasiIdentity (H : DefectSector D E)
    (q : (O.whiskerLeft (Defect.identity A) H).sector.space ≃ₗᵢ[ℂ] H.sector.space) : Prop :=
  Sector.IsLeftCollapse Φ ∧
    (∃ σ τ, IsLeftCollapseIso O Φ D σ ∧ IsLeftCollapseIso O Φ E τ ∧ IsTwistedMap σ τ q) ∧
    ∃ (U : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space) (K : Interval)
      (j : BiInterval.WhiteEmb K standard) (m : (A.net.alg K).Elements),
      (IsTurnedVacuum O U ∧ ∀ y w, U (((O.middle A).right y).unop w) =
        ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U w)) ∧
      m ∈ unitary (A.net.alg K).Elements ∧
        ∀ (ξ : (O.middle A).boundedVectors (O.vacuum (Defect.identity A)).sector.firstBimodule) η,
          (∀ w, ξ.1 w = U w) → q ((O.leftFusion _ H).iso ((O.leftFusion _ H).product.tmul ξ η)) =
            H.sector.upper _ isUpper_standard (D.net.white j m)
              ((H.sector.toBimodule.right (E.net.white j (star m))).unop η)

/-- `q` is the right quasi-identity, the isomorphism of `H ⊠ H₀(id)` with `H` twisted above and
below along the right collapse `Φ`. Taken for all `H`, these isomorphisms are the right unitor, the
mirror image of the left one (`isRightUnitor_iff`). They are the only ones that commute with the
maps from sectors to vacuum sectors that are linear over the net, where `H₀(F) ⊠ H₀(id)` goes to
`H₀(F)` by the `1 ⊠ 1` isomorphism and the map of vacuum sectors along `Φ`
(`exists_isRightQuasiIdentity_iff`).

Here the unitary `U` respects the left actions, `ξ ⊠ U w` goes to `ξ w`, and a unitary `m` of the
black net brings about the twist.

See more: bdh-conformal-nets-iv p.26
Convention: `Φ`, picked in the source, is any right collapse. `U` and `m` are any with these properties, and the map does not depend on them: every sector has exactly one right quasi-identity along `Φ` (`existsUnique_rightQuasiIdentity`). -/
def IsRightQuasiIdentity (H : DefectSector D E)
    (q : (O.whiskerRight H (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] H.sector.space) : Prop :=
  Sector.IsRightCollapse Φ ∧
    (∃ σ τ, IsRightCollapseIso O Φ D σ ∧ IsRightCollapseIso O Φ E τ ∧ IsTwistedMap σ τ q) ∧
    ∃ (U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space) (K : Interval)
      (j : BiInterval.BlackEmb K standard) (m : (B.net.alg K).Elements),
      (IsTurnedVacuum O U ∧ ∀ n w, U ((O.middle B).rep n w) =
        (O.vacuum (Defect.identity B)).sector.secondBimodule.left n (U w)) ∧
      m ∈ unitary (B.net.alg K).Elements ∧
        ∀ (ξ : (O.middle B).boundedVectors H.sector.firstBimodule) w,
          q ((O.rightFusion H _).iso ((O.rightFusion H _).product.tmul ξ (U w))) =
            H.sector.upper _ isUpper_standard (D.net.black j m)
              ((H.sector.toBimodule.right (E.net.black j (star m))).unop (ξ.1 w))

/-- `c` closes the gap: it is the map of vacuum sectors over the isomorphism `σ` of the upper halves
of `F` and `D` through which `F` acts from above on the sector `L`, read as the vacuum sector of `D`
by `r`. -/
def IsClosingMap {L : DefectSector F D} (r : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] L.sector.space)
    (c : (O.vacuum F).sector.space →L[ℂ] (O.vacuum D).sector.space) : Prop :=
  ∃ σ : NormalStarAlgHom (F.net.alg standard).alg (D.net.alg standard).alg,
    (∀ x ξ, r ((O.vacuum D).sector.upper _ isUpper_standard (σ x) ξ) =
        L.sector.upper _ isUpper_standard x (r ξ)) ∧
      IsVacuumMap (X := (O.vacuum F).sector.toBimodule) (X' := (O.vacuum D).sector.toBimodule) σ
        (O.vacuumIso F) (O.vacuumIso D) c

/-- `f` is the bottom identity of `X`, followed by the map `q` from `X` to `H` and the inverse of
the top identity of `H`, where the sectors `L` and `M` are read as vacuum sectors by `r` and `s`,
the lower one after the gap has been closed. It lies over the identities of both defects. -/
def IsPassAlong {H : DefectSector D E} {X : DefectSector F G} {L : DefectSector F D}
    {M : DefectSector G E} (r : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] L.sector.space)
    (s : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] M.sector.space)
    (q : X.sector.space ≃ₗᵢ[ℂ] H.sector.space)
    (f : (⟨A, B, F, E, O.vertical X M⟩ : SectorObj) ≅ ⟨A, B, F, E, O.vertical L H⟩) : Prop :=
  (upperFunctor.map f.hom = 𝟙 (⟨A, B, F⟩ : DefectObj) ∧
      lowerFunctor.map f.hom = 𝟙 (⟨A, B, E⟩ : DefectObj)) ∧
    ∃ i j V W c, IsBottomUnitMap O X i ∧ IsTopUnitMap O H j ∧ IsClosingMap O s c ∧
      IsVerticalMap (O.verticalFusion X (O.vacuum G)) (O.verticalFusion X M)
        (ContinuousLinearMap.id ℂ _) (s ∘L c) V ∧
      IsVerticalMap (O.verticalFusion (O.vacuum D) H) (O.verticalFusion L H) r
        (ContinuousLinearMap.id ℂ _) W ∧
      ∀ ξ η, q (i.toCLM ξ) = j.toCLM η → f.hom.toCLM (V ξ) = W η

/-- `f` and `g` pass the sector `H` through the left and through the right identity sectors of its
two defects: each is the bottom identity, followed by the quasi-identity to `H` and the inverse of
the top identity. Every sector has exactly one pair of passes:
`Supplements.ConformalNets.IdentityCellsTests.existsUnique_isIdentityPass`.

See more: bdh-conformal-nets-iv p.27
See more: bdh-conformal-nets-iv p.28
Convention: `u` and `v` read vacuum sectors as left and right identity sectors, so they stand for the diffeomorphisms `Φ_L` and `Φ_R` that twist them, here `Φ` and its mirror image. -/
def IsIdentityPass (H : DefectSector D E)
    (f : (⟨A, B, _, E, O.vertical (O.whiskerLeft _ H) (O.leftUnit E)⟩ : SectorObj) ≅
      ⟨A, B, _, E, O.vertical (O.leftUnit D) H⟩)
    (g : (⟨A, B, _, E, O.vertical (O.whiskerRight H _) (O.rightUnit E)⟩ : SectorObj) ≅
      ⟨A, B, _, E, O.vertical (O.rightUnit D) H⟩) : Prop :=
  (IsLeftUnitFunctor O Φ u S ∧ IsRightUnitFunctor O (fun s => -Φ (-s)) v T) ∧
    (∃ q, IsLeftQuasiIdentity O Φ H q ∧ IsPassAlong O (u D) (u E) q f) ∧
      ∃ q, IsRightQuasiIdentity O (fun s => -Φ (-s)) H q ∧ IsPassAlong O (v D) (v E) q g

section Composite

variable (D : Defect A B) (E : Defect B C)

/-- `f` and `g` are the left and the right identity expansion: the `1 ⊠ 1` isomorphism, with the
vacuum sector of one defect and that of the composite read as left, or as right, identity sectors.
They lie over the associator of defects above and over the identity below.

See more: bdh-conformal-nets-iv p.29
Convention: `u` and `v` read vacuum sectors as left and right identity sectors. -/
def IsIdentityExpansion
    (f : (⟨A, C, _, _, O.whiskerRight (O.leftUnit D) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.leftUnit (O.comp D E)⟩)
    (g : (⟨A, C, _, _, O.whiskerLeft D (O.rightUnit E)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.rightUnit (O.comp D E)⟩) : Prop :=
  (IsLeftUnitFunctor O Φ u S ∧ IsRightUnitFunctor O (fun s => -Φ (-s)) v T) ∧
    ((IsDefectAssociatorMap O (Defect.identity A) D E (upperFunctor.map f.hom) ∧
        IsDefectAssociatorMap O D E (Defect.identity C) (upperFunctor.map g.inv)) ∧
      lowerFunctor.map f.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
        lowerFunctor.map g.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj)) ∧
    ∃ P Q, IsFusedMap (O.rightFusion (O.vacuum D) E) (O.rightFusion (O.leftUnit D) E) (u D)
        (ContinuousLinearMap.id ℂ _) P ∧
      IsFusedMap (O.leftFusion D (O.vacuum E)) (O.leftFusion D (O.rightUnit E))
        (ContinuousLinearMap.id ℂ _) (v E) Q ∧
      f.hom.toCLM ∘L P = u (O.comp D E) ∘L (Ω.hom D E).toCLM ∧
        g.hom.toCLM ∘L Q = v (O.comp D E) ∘L (Ω.hom D E).toCLM

/-- The diffeomorphisms of an interval that are the identity near its ends. -/
def supportedDiffeos (J : Interval) : Set (Interval.Emb J J) :=
  {f | f.range = J.carrier ∧ ∃ ε > (0 : ℝ), ∀ x : J.carrier,
    (x : ℝ) < J.lo + ε ∨ J.hi - ε < (x : ℝ) → f x = x}

open Classical in
/-- A diffeomorphism of an interval that is the identity near its ends, extended by the identity to
a permutation of the line. -/
def diffeoPerm {J : Interval} (f : supportedDiffeos J) : Equiv.Perm ℝ :=
  Equiv.Perm.ofSubtype (p := (· ∈ J.carrier)) (Equiv.ofBijective f.1.toFun
    ⟨f.1.isPreserving_or_strictAnti.elim StrictMono.injective StrictAnti.injective, fun y =>
      (f.2.1.ge y.2).imp fun _ h => Subtype.ext h⟩)

/-- `f` is the flip for the element `w` of the universal central extension of the group of
diffeomorphisms of an interval `J` across the junction, a product of commutators. It lies over the
diffeomorphism between the right collapse and the left one. Read on `H₀(D) ⊠ H₀(E)`, the flip is the
action `γ` of the unitary of the middle net that implements `w`, the product of the commutators `cs`
of implementers. It lies over the identity of the lower defect.

See more: bdh-conformal-nets-iv p.29
See more: bdh-conformal-nets-iv p.30
Convention: `w` is any element over that diffeomorphism, written as a word of pairs whose commutators multiply to it. -/
def IsIdentityFlip {J : Interval} (w : List (supportedDiffeos J × supportedDiffeos J))
    (f : (⟨A, C, _, _, O.whiskerRight (O.rightUnit D) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.whiskerLeft D (O.leftUnit E)⟩) : Prop :=
  (IsLeftUnitFunctor O Φ u S ∧ IsRightUnitFunctor O (fun s => -Φ (-s)) v T) ∧
    lowerFunctor.map f.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
    (-(1 / 3) < J.lo ∧ J.hi < 1 / 3 ∧ ∀ t, (w.map fun p => ⁅diffeoPerm p.1, diffeoPerm p.2⁆).prod
      (-Φ (-t) - 1 / 3) = Φ (t - 2 / 3) + 1 / 3) ∧
    ∃ (P Q : _ →L[ℂ] _) (γ : _ →⋆ₐ[ℂ] _) (cs : List (B.net.alg J).Elements),
      IsFusedMap (O.rightFusion (O.vacuum D) E) (O.rightFusion (O.rightUnit D) E) (v D)
        (ContinuousLinearMap.id ℂ _) P ∧
      IsFusedMap (O.leftFusion D (O.vacuum E)) (O.leftFusion D (O.leftUnit E))
        (ContinuousLinearMap.id ℂ _) (u E) Q ∧
      (let X := (O.whiskerRight (O.vacuum D) E).sector.upper _ isUpper_standard;
        IsMiddleRep (K := J) (X.comp ((O.fusion D E).left standard).toStarAlgHom)
          (X.comp ((O.fusion D E).right standard).toStarAlgHom) γ) ∧
      List.Forall₂ (fun p c => IsCommutatorImplementer B.net p.1.1 p.2.1 c) w cs ∧
        f.hom.toCLM ∘L P = Q ∘L γ cs.prod

end Composite

/-- `s` is the swap of the net `A`: over the identities of both defects, it carries, with the flip
`f` of two identity defects, the left quasi-identity `r` of the vacuum sector to that of the left
identity sector, `q`. Every net has exactly one swap:
`Supplements.ConformalNets.IdentityCellsTests.existsUnique_isIdentityFlip`.

See more: bdh-conformal-nets-iv p.30
See more: bdh-conformal-nets-iv p.31
Convention: the diagram that fixes the phase of the swap is asked of every net, where the source asks it of irreducible ones and takes direct sums. -/
def IsIdentitySwap (A : FiniteNet) {J : Interval}
    (w : List (supportedDiffeos J × supportedDiffeos J))
    (s : (⟨A, A, _, _, O.leftUnit (Defect.identity A)⟩ : SectorObj) ≅
      ⟨A, A, _, _, O.rightUnit (Defect.identity A)⟩) : Prop :=
  (upperFunctor.map s.hom =
        𝟙 (⟨A, A, O.comp (Defect.identity A) (Defect.identity A)⟩ : DefectObj) ∧
      lowerFunctor.map s.hom = 𝟙 (⟨A, A, Defect.identity A⟩ : DefectObj)) ∧
    ∃ f q r P, IsIdentityFlip O Φ u v S T (Defect.identity A) (Defect.identity A) w f ∧
      IsLeftQuasiIdentity O Φ (O.leftUnit (Defect.identity A)) q ∧
      IsLeftQuasiIdentity O Φ (O.vacuum (Defect.identity A)) r ∧
      IsFusedMap (O.rightFusion (O.vacuum (Defect.identity A)) (Defect.identity A))
        (O.rightFusion (O.rightUnit (Defect.identity A)) (Defect.identity A))
        (s.hom.toCLM ∘L u (Defect.identity A)) (ContinuousLinearMap.id ℂ _) P ∧
        ∀ y, q (f.hom.toCLM (P y)) = u (Defect.identity A) (r y)

/-- The cells of `C` that are made of identity sectors are those of nets, for the choices `O`: the
passes, the identity expansions, the flip and the swap are the maps built from the `1 ⊠ 1`
isomorphism `Ω`, one collapse of the gap, one identification of vacuum sectors with left and one
with right identity sectors, and one element `w` for all flips. This is meant for a `C` whose cells
are nets, defects and sectors.

See more: bdh-conformal-nets-iv p.27
See more: bdh-conformal-nets-iv p.29
Convention: the collapse, the identifications and `w`, picked in the source, are any. These are the cells 2-13 to 2-18. -/
structure HasIdentityCells {K : ConcreteTwoCategory.{1, 0}} (C : Dicategory.Transformations K) :
    Prop where
  /-- The functors of identity sectors, the passes, the identity expansions with the flip, and the
  swap. -/
  exists_choices : ∃ (Ω : VacuumFusion O) (Φ : ℝ → ℝ)
    (u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
      (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space)
    (v : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
      (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space)
    (S T : DefectObj ⥤ SectorObj) (J : Interval)
    (w : List (supportedDiffeos J × supportedDiffeos J)),
    (IsLeftUnitFunctor O Φ u S ∧ IsRightUnitFunctor O (fun s => -Φ (-s)) v T ∧
      HEq C.leftId.toFunctor S ∧ HEq C.rightId.toFunctor T) ∧
    (∀ {A B : FiniteNet} {D E : Defect A B} (H : DefectSector D E) x,
      HEq x (⟨A, B, D, E, H⟩ : SectorObj) → ∃ f g, HEq (C.passL x).hom f.hom ∧
        HEq (C.passR x).hom g.hom ∧ IsIdentityPass O Φ u v S T H f g) ∧
    (∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N) x y e,
      HEq x (⟨A, B, D⟩ : DefectObj) → HEq y (⟨B, N, E⟩ : DefectObj) →
        (∃ f g, HEq (C.idExpandL x y e).hom f.hom ∧ HEq (C.idExpandR x y e).hom g.hom ∧
          IsIdentityExpansion O Ω Φ u v S T D E f g) ∧
        ∃ f, HEq (C.flip x y e).hom f.hom ∧ IsIdentityFlip O Φ u v S T D E w f) ∧
    ∀ (A : FiniteNet) a, HEq a A → ∃ s,
      HEq (C.swap a).hom s.hom ∧ IsIdentitySwap O Φ u v S T A w s

end Supplements.ConformalNets

end
