/-
Identity sectors, dualisable sectors and adjunctions of defects.
-/
import Canon.ConformalNet.Fusion
import Canon.ConformalNet.Sector.Congr
import Canon.VonNeumann.BimoduleAdjunction

/-!
# Adjunctions of defects

The fusion of a defect with an identity defect is joined to the defect by the identity sector, a
vacuum sector twisted by a diffeomorphism that closes the gap between the two defect points. With
these, an adjunction of two defects is a unit and a counit sector whose two composites are, up to
identity sectors and associators, the identities.

## Main definitions

* `ConformalNet.Sector.IsDualizable`: dualisable sectors.
* `ConformalNet.Sector.IsLeftIdentity`, `ConformalNet.Sector.IsRightIdentity`: identity sectors.
* `ConformalNet.BicolouredNet.Adjunction`: adjunctions of defects.
-/

open VonNeumannAlgebra FieldTheoryResults.ConformalNets
open scoped ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net}

namespace Sector

/-- A sector is dualisable when some sector in the opposite direction is adjoint to it under
vertical fusion.

See more: bdh-conformal-nets-v p.6
Convention: intertwiners are the maps of bimodules over the algebras of the two halves, as strong additivity says; an adjoint on one side is then one on the other, as the adjoint operators of unit and counit show. -/
def IsDualizable {D E : BicolouredNet A B} (H : Sector D E) : Prop :=
  ∃ (K : Sector E D) (S : StandardForm (D.alg BiInterval.standard).alg)
    (T : StandardForm (E.alg BiInterval.standard).alg),
    Nonempty (Bimodule.Adjunction S T H.toBimodule K.toBimodule)

/-- A diffeomorphism of the line that closes a gap of length `2/3` around `0` to a point, moving
the gap to the white side: near and beyond `-2/3` it is the translation by `1/3`, near and beyond
`1/3` the opposite one. -/
def IsLeftCollapse (Φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ Φ ∧ (∀ s, 0 < deriv Φ s) ∧ ∃ ε > (0 : ℝ),
    (∀ s < -(2 / 3) + ε, Φ s = s + 1 / 3) ∧ ∀ s > 1 / 3 - ε, Φ s = s - 1 / 3

/-- The mirror image of a left collapse. -/
def IsRightCollapse (Φ : ℝ → ℝ) : Prop := IsLeftCollapse fun s => -Φ (-s)

variable {D F : BicolouredNet A B}

/-- `L` is a left identity sector of `D`: a vacuum sector of `D` on which the fusion of the
identity defect with `D` acts from above through a collapse of the gap.

See more: bdh-conformal-nets-iv p.14
See more: bdh-conformal-nets-iv p.15
Convention: the diffeomorphism, which the source picks, is any one with the stated properties; only the actions of the two halves are prescribed, which for defects determines the others by strong additivity. -/
def IsLeftIdentity (φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F) (L : Sector F D) :
    Prop :=
  ∃ Φ : ℝ → ℝ, IsLeftCollapse Φ ∧
    ∃ (H : Sector D D) (U : H.space ≃ₗᵢ[ℂ] L.space)
      (l : BiInterval.WhiteEmb BiInterval.standard.leftPart.oriented BiInterval.standard)
      (r : BiInterval.Emb BiInterval.standard.rightPart BiInterval.standard),
      H.IsVacuum ∧ (∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3)) ∧
        (∀ u, (r.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3)) ∧
        (∀ x v, U (H.upper _ BiInterval.isUpper_standard (D.white l x) v) =
          L.upper _ BiInterval.isUpper_standard (φ.left _ x) (U v)) ∧
        (∀ y v, U (H.upper _ BiInterval.isUpper_standard (D.map r y) v) =
          L.upper _ BiInterval.isUpper_standard (φ.right _ y) (U v)) ∧
        ∀ x v, U (H.lower _ BiInterval.isLower_standard_reverse x v) =
          L.lower _ BiInterval.isLower_standard_reverse x (U v)

/-- `L` is a right identity sector of `D`: the mirror image of a left one, for the fusion of `D`
with the identity defect.

See more: bdh-conformal-nets-iv p.15
Convention: the diffeomorphism, which the source picks, is any one with the stated properties; only the actions of the two halves are prescribed, which for defects determines the others by strong additivity. -/
def IsRightIdentity (φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F) (L : Sector F D) :
    Prop :=
  ∃ Φ : ℝ → ℝ, IsRightCollapse Φ ∧
    ∃ (H : Sector D D) (U : H.space ≃ₗᵢ[ℂ] L.space)
      (l : BiInterval.Emb BiInterval.standard.leftPart BiInterval.standard)
      (r : BiInterval.BlackEmb BiInterval.standard.rightPart.oriented BiInterval.standard),
      H.IsVacuum ∧ (∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3)) ∧
        (∀ u, (r.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3)) ∧
        (∀ x v, U (H.upper _ BiInterval.isUpper_standard (D.map l x) v) =
          L.upper _ BiInterval.isUpper_standard (φ.left _ x) (U v)) ∧
        (∀ y v, U (H.upper _ BiInterval.isUpper_standard (D.black r y) v) =
          L.upper _ BiInterval.isUpper_standard (φ.right _ y) (U v)) ∧
        ∀ x v, U (H.lower _ BiInterval.isLower_standard_reverse x v) =
          L.lower _ BiInterval.isLower_standard_reverse x (U v)

end Sector

namespace BicolouredNet

variable {F : BicolouredNet A B} {G : BicolouredNet B A} {FG : BicolouredNet A A}
    {GF : BicolouredNet B B}

/-- The triangle identity on `F`: `F` whiskered with the unit, reassociated, followed by the
counit whiskered with `F` is the identity of `F`, both ends being joined to `F` by identity
sectors. -/
def SatisfiesTriangle (φ : Fusion F G FG) (ψ : Fusion G F GF) (η : Sector (identity B) GF)
    (ε : Sector FG (identity A)) : Prop :=
  ∃ (X P Q Y : BicolouredNet A B) (a : Fusion F (identity B) X) (b : Fusion FG F P)
      (c : Fusion F GF Q)
    (d : Fusion (identity A) F Y) (α : DefectIsoOver (NetIso.id A) (NetIso.id B) P Q)
    (H : Sector F F) (U₁ : Sector X Q) (U₂ : Sector P Y) (V : Sector X Y) (l : Sector Y F)
    (r : Sector X F),
    IsAssociator φ b ψ c α ∧ H.IsVacuum ∧
      Sector.IsHorizontalFusion a c H η U₁ ∧ Sector.IsHorizontalFusion b d ε H U₂ ∧
        Sector.IsVerticalFusion (U₁.congrLower α) U₂ V ∧
          l.IsLeftIdentity d ∧ r.IsRightIdentity a ∧ Sector.IsVerticalFusion V l r

/-- The triangle identity on `G`: the unit whiskered with `G`, reassociated, followed by `G`
whiskered with the counit is the identity of `G`, both ends being joined to `G` by identity
sectors. -/
def SatisfiesTriangle' (φ : Fusion F G FG) (ψ : Fusion G F GF) (η : Sector (identity B) GF)
    (ε : Sector FG (identity A)) : Prop :=
  ∃ (X P Q Y : BicolouredNet B A) (a : Fusion (identity B) G X) (b : Fusion GF G P)
      (c : Fusion G FG Q)
    (d : Fusion G (identity A) Y) (α : DefectIsoOver (NetIso.id B) (NetIso.id A) P Q)
    (H : Sector G G) (U₁ : Sector X P) (U₂ : Sector Q Y) (V : Sector X Y) (l : Sector X G)
    (r : Sector Y G),
    IsAssociator ψ b φ c α ∧ H.IsVacuum ∧
      Sector.IsHorizontalFusion a b η H U₁ ∧ Sector.IsHorizontalFusion c d H ε U₂ ∧
        Sector.IsVerticalFusion U₁ (U₂.congrUpper α) V ∧
          l.IsLeftIdentity a ∧ r.IsRightIdentity d ∧ Sector.IsVerticalFusion V r l

/-- An adjunction `F ⊣ G` of defects `F` from `A` to `B` and `G` from `B` to `A`: a unit sector
from the identity of `B` to `G ⊛ F` and a counit sector from `F ⊛ G` to the identity of `A`,
satisfying both triangle identities.

See more: bdh-conformal-nets-v p.5
See more: bdh-conformal-nets-v p.36
Convention: F, G and, for arbitrary nets, their composites are taken as functors; full dualisability asks F and G to be defects, and where the source needs the composites to be defects it proves that they are. -/
structure Adjunction (F : BicolouredNet A B) (G : BicolouredNet B A) where
  /-- The composite `F ⊛ G`. -/
  compFG : BicolouredNet A A
  /-- The composite `G ⊛ F`. -/
  compGF : BicolouredNet B B
  /-- It is the fusion of `F` and `G`. -/
  fusionFG : Fusion F G compFG
  /-- It is the fusion of `G` and `F`. -/
  fusionGF : Fusion G F compGF
  /-- The unit. -/
  unit : Sector (identity B) compGF
  /-- The counit. -/
  counit : Sector compFG (identity A)
  /-- The triangle identity on `F`. -/
  triangle : SatisfiesTriangle fusionFG fusionGF unit counit
  /-- The triangle identity on `G`. -/
  triangle' : SatisfiesTriangle' fusionFG fusionGF unit counit

end BicolouredNet

end ConformalNet
