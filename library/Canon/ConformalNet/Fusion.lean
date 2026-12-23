/-
Horizontal fusion of sectors and fusion of defects.
-/
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Horizontal fusion of sectors and fusion of defects

Two sectors with a common middle net `B` are glued along an interval `[-2/3, 2/3]` in the black
half of the first and in the white half of the second, centred half way between the defect
points. Over this interval `B` acts from the right on the first space and from the left on the
second, and the horizontal fusion is their Connes fusion. What remains of the two upper halves
are `[-1, 1/3]` and `[-1/3, 1]`: collapsing the part between the two defect points gives the
upper half again. The fusion of two defects is generated on it by the first defect on the one
part and the second on the other.

## Main definitions

* `ConformalNet.Sector.Gluing`: the Hilbert space of a horizontal fusion.
* `ConformalNet.BicolouredNet.Fusion`: fusion of defects.
* `ConformalNet.Sector.IsHorizontalFusion`: horizontal fusion of sectors.
* `ConformalNet.Sector.Gluing.IsFusedMap`: its value on intertwiners.
* `ConformalNet.BicolouredNet.IsAssociator`: the associator of fusion of defects.
-/

open VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The interval along which two sectors are glued. -/
def gluingInterval : Interval := ⟨-2 / 3, 2 / 3, by norm_num⟩

/-- The gluing interval in the black half of a circle. -/
def gluingBlack : Interval := ⟨1 / 3, 5 / 3, by norm_num⟩

/-- The gluing interval in the white half of a circle. -/
def gluingWhite : Interval := ⟨-5 / 3, -1 / 3, by norm_num⟩

theorem isBlack_gluingBlack : gluingBlack.IsBlack :=
  ⟨by norm_num [gluingBlack], by norm_num [gluingBlack]⟩

theorem isWhite_gluingWhite : gluingWhite.IsWhite :=
  ⟨by norm_num [gluingWhite], by norm_num [gluingWhite]⟩

/-- The gluing interval seen from the first sector, with the opposite orientation. -/
def toGluingBlack : Interval.Emb gluingInterval gluingBlack :=
  Interval.Emb.reflect 1 (by norm_num [gluingInterval, gluingBlack])
    (by norm_num [gluingInterval, gluingBlack])

/-- The gluing interval seen from the second sector, with the same orientation. -/
def toGluingWhite : Interval.Emb gluingInterval gluingWhite :=
  Interval.Emb.shift (-1) (by norm_num [gluingInterval, gluingWhite])
    (by norm_num [gluingInterval, gluingWhite])

theorem not_isPreserving_toGluingBlack : ¬ toGluingBlack.IsPreserving :=
  Interval.Emb.not_isPreserving_reflect (1 : ℝ) (by norm_num [gluingInterval, gluingBlack])
    (by norm_num [gluingInterval, gluingBlack])

theorem isPreserving_toGluingWhite : toGluingWhite.IsPreserving :=
  Interval.Emb.isPreserving_shift (-1 : ℝ) (by norm_num [gluingInterval, gluingWhite])
    (by norm_num [gluingInterval, gluingWhite])

namespace BiInterval

/-- The white part of an interval continued by a segment of length `1/3` on the black side: the
part that the first of two fused defects acts on. -/
def leftPart (I : BiInterval) : BiInterval :=
  ⟨⟨I.lo, 1 / 3, I.lo_neg.trans (by norm_num)⟩, I.lo_neg, by norm_num, I.positive⟩

/-- The black part of an interval continued by a segment of length `1/3` on the white side: the
part that the second of two fused defects acts on. -/
def rightPart (I : BiInterval) : BiInterval :=
  ⟨⟨-(1 / 3), I.hi, lt_trans (by norm_num) I.hi_pos⟩, by norm_num, I.hi_pos, I.positive⟩

theorem isUpper_leftPart : standard.leftPart.IsUpper :=
  ⟨rfl, by norm_num [standard, leftPart], by norm_num [standard, leftPart]⟩

theorem isUpper_rightPart : standard.rightPart.IsUpper :=
  ⟨rfl, by norm_num [standard, rightPart], by norm_num [standard, rightPart]⟩

theorem isLower_leftPart : standard.reverse.leftPart.IsLower :=
  ⟨rfl, by norm_num [standard, leftPart, reverse], by norm_num [standard, leftPart, reverse]⟩

theorem isLower_rightPart : standard.reverse.rightPart.IsLower :=
  ⟨rfl, by norm_num [standard, rightPart, reverse], by norm_num [standard, rightPart, reverse]⟩

section Parts

variable {I : BiInterval}

theorem IsUpper.leftPart (h : I.IsUpper) : I.leftPart.IsUpper :=
  ⟨h.1, h.2.1, by norm_num [BiInterval.leftPart]⟩

theorem IsUpper.rightPart (h : I.IsUpper) : I.rightPart.IsUpper :=
  ⟨h.1, by norm_num [BiInterval.rightPart], h.2.2⟩

theorem IsLower.leftPart (h : I.IsLower) : I.leftPart.IsLower :=
  ⟨h.1, h.2.1, by norm_num [BiInterval.leftPart]⟩

theorem IsLower.rightPart (h : I.IsLower) : I.rightPart.IsLower :=
  ⟨h.1, by norm_num [BiInterval.rightPart], h.2.2⟩

end Parts

/-- `f'` is `f` on the white part and the identity on the continuation. -/
def IsLeftContinuation {I J : BiInterval} (f : Emb I J) (f' : Emb I.leftPart J.leftPart) : Prop :=
  ∀ x' : I.leftPart.toInterval.carrier, (0 ≤ (x' : ℝ) → (f'.toFun x' : ℝ) = x') ∧
    ∀ x : I.toInterval.carrier, (x : ℝ) = x' → (x : ℝ) ≤ 0 → (f'.toFun x' : ℝ) = f.toFun x

/-- `f'` is `f` on the black part and the identity on the continuation. -/
def IsRightContinuation {I J : BiInterval} (f : Emb I J) (f' : Emb I.rightPart J.rightPart) :
    Prop :=
  ∀ x' : I.rightPart.toInterval.carrier, ((x' : ℝ) ≤ 0 → (f'.toFun x' : ℝ) = x') ∧
    ∀ x : I.toInterval.carrier, (x : ℝ) = x' → 0 ≤ (x : ℝ) → (f'.toFun x' : ℝ) = f.toFun x

end BiInterval

variable {A B C : Net}

namespace Sector

/-- The first sector of a horizontal fusion as a bimodule: the part of the upper half left over
acts from the left, the gluing interval from the right. -/
def firstBimodule {D E : BicolouredNet A B} (H : Sector D E) :
    Bimodule (D.alg BiInterval.standard.leftPart).alg (B.alg gluingInterval).alg where
  space := H.space
  left := H.upper _ BiInterval.isUpper_leftPart
  right := opHom (H.black _ isBlack_gluingBlack) (B.map toGluingBlack) (B.isOrientedHom _)
    not_isPreserving_toGluingBlack
  left_normal := H.upper_normal _ _
  right_normal := isNormalMap_comp (φ := fun y => B.map toGluingBlack y)
    (π := fun z => H.black _ isBlack_gluingBlack z) (B.map_normal _) (H.black_normal _ _)
  left_right_comm x y :=
    (H.black_upper_comm _ _ (by norm_num [BiInterval.standard, BiInterval.leftPart, gluingBlack])
      _ x).symm

/-- The second sector of a horizontal fusion as a bimodule: the gluing interval acts from the
left, the part of the lower half left over from the right. -/
def secondBimodule {D E : BicolouredNet B C} (K : Sector D E) :
    Bimodule (B.alg gluingInterval).alg (E.alg BiInterval.standard.rightPart).alg where
  space := K.space
  left := compHom (K.white _ isWhite_gluingWhite) (B.map toGluingWhite) (B.isOrientedHom _)
    isPreserving_toGluingWhite
  right := opHom (K.lower _ BiInterval.isLower_rightPart)
    (E.map BiInterval.standard.rightPart.flip) (E.map_oriented _)
    (BiInterval.not_isPreserving_flip BiInterval.standard.rightPart)
  left_normal := isNormalMap_comp (φ := fun x => B.map toGluingWhite x)
    (π := fun z => K.white _ isWhite_gluingWhite z) (B.map_normal _) (K.white_normal _ _)
  right_normal := isNormalMap_comp (φ := fun y => E.map BiInterval.standard.rightPart.flip y)
    (π := fun z => K.lower _ BiInterval.isLower_rightPart z) (E.map_oriented _).normal
    (K.lower_normal _ _)
  left_right_comm x y :=
    K.white_lower_comm _ _
      (by norm_num [BiInterval.standard, BiInterval.rightPart, BiInterval.reverse, gluingWhite])
      _ _

/-- The underlying Hilbert space of the horizontal fusion of two sectors: their Connes fusion over
the algebra of the gluing interval. Up to a unitary map that matches the operators `a ⊠ 1` and
`1 ⊠ b` it depends only on the actions of the gluing interval on the two sectors
(`ConformalNet.Sector.Gluing.exists_transport_both`). Over a conformal net every two sectors have
one, and any two of theirs are identified by such a unitary map
(`ConformalNet.Sector.exists_gluing_unique`).

See more: bdh-conformal-nets-iv p.13
Convention: this is the underlying Hilbert space alone; `IsHorizontalFusion` says which sector it carries; the gluing interval is the middle two thirds of a half circle, the scaling of the interval of the source; the standard form and the fusion are any, all being isomorphic. -/
structure Gluing {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} (H : Sector D₁ E₁)
    (K : Sector D₂ E₂) where
  /-- A standard form of the algebra of the gluing interval. -/
  std : StandardForm (B.alg gluingInterval).alg
  /-- The Connes fusion over it. -/
  product : RelativeTensorProduct std H.firstBimodule K.secondBimodule

/-- The space of a horizontal fusion. -/
abbrev Gluing.space {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {H : Sector D₁ E₁}
    {K : Sector D₂ E₂} (G : Gluing H K) : Type :=
  G.product.toBimodule.space

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {H : Sector D₁ E₁}
    {K : Sector D₂ E₂}

/-- `T` is the operator `a ⊠ 1` of the fusion. -/
def Gluing.ActsOnFirst (G : Gluing H K) (a : H.space →L[ℂ] H.space)
    (T : G.space →L[ℂ] G.space) : Prop :=
  ∀ (ξ ξ' : G.std.boundedVectors H.firstBimodule) (η : K.space),
    (ξ'.1 : G.std.space →L[ℂ] H.space) = a ∘L (ξ.1 : G.std.space →L[ℂ] H.space) →
      T (G.product.tmul ξ η) = G.product.tmul ξ' η

/-- `T` is the operator `1 ⊠ b` of the fusion. -/
def Gluing.ActsOnSecond (G : Gluing H K) (b : K.space →L[ℂ] K.space)
    (T : G.space →L[ℂ] G.space) : Prop :=
  ∀ (ξ : G.std.boundedVectors H.firstBimodule) (η : K.space),
    T (G.product.tmul ξ η) = G.product.tmul ξ (b η)

end Sector

namespace BicolouredNet

/-- `F` is the fusion of `D` and `E` over the middle net: it is generated on an interval by `D` on
the white part continued a little and `E` on the black part continued a little, naturally, and on
the upper half this is realised faithfully on the horizontal fusion of vacuum sectors of `D` and
`E`, `D` acting on the first and `E` on the second space.

The composition of two defects is defined by the algebras that they generate on the fusion of their
vacuum sectors. For defects between conformal nets these are such an `F`
(`Checks.ComposedDefect.exists_fusion_composedDefect`), and every other one is isomorphic to it
(`ConformalNet.BicolouredNet.Fusion.exists_iso`).

See more: bdh-conformal-nets-iv p.13
See more: bdh-conformal-nets-iv p.11
Convention: the fusion is a functor; that it satisfies the axioms of a defect is a theorem for finite middle nets and is not asked. -/
structure Fusion (D : BicolouredNet A B) (E : BicolouredNet B C) (F : BicolouredNet A C) where
  /-- The map of the first defect. -/
  left : ∀ I : BiInterval, NormalStarAlgHom (D.alg I.leftPart).alg (F.alg I).alg
  /-- The map of the second defect. -/
  right : ∀ I : BiInterval, NormalStarAlgHom (E.alg I.rightPart).alg (F.alg I).alg
  /-- The first map is natural. -/
  left_natural : ∀ {I J : BiInterval} (f : BiInterval.Emb I J)
    (f' : BiInterval.Emb I.leftPart J.leftPart), BiInterval.IsLeftContinuation f f' →
      ∀ x, left J (D.map f' x) = F.map f (left I x)
  /-- The second map is natural. -/
  right_natural : ∀ {I J : BiInterval} (f : BiInterval.Emb I J)
    (f' : BiInterval.Emb I.rightPart J.rightPart), BiInterval.IsRightContinuation f f' →
      ∀ x, right J (E.map f' x) = F.map f (right I x)
  /-- White intervals act through the first defect. -/
  left_white : ∀ {J : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb J I)
    (g' : BiInterval.WhiteEmb J I.leftPart), (∀ x, (g'.toFun x : ℝ) = g.toFun x) →
      ∀ x, left I (D.white g' x) = F.white g x
  /-- Black intervals act through the second defect. -/
  right_black : ∀ {J : Interval} {I : BiInterval} (g : BiInterval.BlackEmb J I)
    (g' : BiInterval.BlackEmb J I.rightPart), (∀ x, (g'.toFun x : ℝ) = g.toFun x) →
      ∀ x, right I (E.black g' x) = F.black g x
  /-- The images generate. -/
  generate : ∀ I : BiInterval, (F.alg I).alg.IsGeneratedBy
    (Set.range (fun x => (left I x).1) ∪ Set.range fun y => (right I y).1)
  /-- On the upper half it is realised on the fusion of two vacuum sectors. -/
  realised : ∃ (H : Sector D D) (K : Sector E E), H.IsVacuum ∧ K.IsVacuum ∧
    ∃ (G : Sector.Gluing H K)
      (π : (F.alg BiInterval.standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)),
      Function.Injective π ∧ IsNormalMap (fun x => π x) ∧
        (∀ x, G.ActsOnFirst (H.upper _ BiInterval.isUpper_leftPart x)
          (π (left BiInterval.standard x))) ∧
        ∀ y, G.ActsOnSecond (K.upper _ BiInterval.isUpper_rightPart y)
          (π (right BiInterval.standard y))

/-- `α` identifies the two ways of fusing three defects: it matches the maps of each of the three.
On the horizontal fusions of three sectors it is the associativity of Connes fusion,
`(ξ ⊠ η) ⊠ ζ ↦ ξ ⊠ (η ⊠ ζ)`: `FieldTheoryResults.ConformalNets.exists_horizontalAssociator`. Between conformal
nets and defects there is exactly one, by `FieldTheoryResults.ConformalNets.exists_isAssociator` and
`FieldTheoryResults.ConformalNets.isAssociator_unique`.

See more: bdh-conformal-nets-iv p.24 -/
def IsAssociator {N : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {G : BicolouredNet C N}
    {F : BicolouredNet A C}
    {F' : BicolouredNet B N} {P Q : BicolouredNet A N} (φ : Fusion D E F) (a : Fusion F G P)
    (ψ : Fusion E G F') (b : Fusion D F' Q)
    (α : DefectIsoOver (NetIso.id A) (NetIso.id N) P Q) : Prop :=
  ∀ I : BiInterval,
    (∀ x, α.hom I (a.left I (φ.left I.leftPart x)) = b.left I x) ∧
    (∀ x, α.hom I (a.left I (φ.right I.leftPart x)) = b.right I (ψ.left I.rightPart x)) ∧
      ∀ x, α.hom I (a.right I x) = b.right I (ψ.right I.rightPart x)

end BicolouredNet

namespace Sector

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}

/-- `T` is the value of horizontal fusion at the intertwiners `f` and `g`: between two Connes
fusions over one standard form it sends `ξ ⊠ η` to `f ξ ⊠ g η`. -/
def Gluing.IsFusedMap {H : Sector D₁ E₁} {K : Sector D₂ E₂} {H' : Sector D₁ E₁}
    {K' : Sector D₂ E₂} (f : Hom H H') (g : Hom K K') (G : Gluing H K)
    (R : RelativeTensorProduct G.std H'.firstBimodule K'.secondBimodule)
    (T : G.space →L[ℂ] R.toBimodule.space) : Prop :=
  ∀ (ξ : G.std.boundedVectors H.firstBimodule) (ξ' : G.std.boundedVectors H'.firstBimodule)
    (η : K.space), (ξ'.1 : G.std.space →L[ℂ] H'.space) =
        f.toCLM ∘L (ξ.1 : G.std.space →L[ℂ] H.space) →
      T (G.product.tmul ξ η) = R.tmul ξ' (g.toCLM η)

/-- `L` is the horizontal fusion of `H` and `K`: a unitary identifies it with a Connes fusion of the
two over the gluing interval, on which every interval of the circle acts as its preimage does when
the segments between the defect points of `H` and of `K` are collapsed. So a white interval acts
through `H` and a black one through `K`, and around a defect point the first of the two fused
defects acts through `H` and the second through `K`.  For defects between conformal nets every two
sectors have one, and its unitary equivalents are all of them:
`ConformalNet.Sector.exists_isHorizontalFusion_iff_unitary`.

See more: bdh-conformal-nets-iv p.13
See more: bdh-conformal-nets-iv p.14
Convention: fusions are known up to unitary equivalence, so this relation is the object map of the functor; the fused intertwiners are given by `Gluing.IsFusedMap`; meant for conformal nets and defects. -/
def IsHorizontalFusion (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂)
    (H : Sector D₁ E₁) (K : Sector D₂ E₂) (L : Sector F₁ F₂) : Prop :=
  ∃ (G : Gluing H K) (U : G.space ≃ₗᵢ[ℂ] L.space),
    (∀ J hJ x, G.ActsOnFirst (H.white J hJ x) (U.symm.conjStarAlgEquiv (L.white J hJ x))) ∧
    (∀ J hJ y, G.ActsOnSecond (K.black J hJ y) (U.symm.conjStarAlgEquiv (L.black J hJ y))) ∧
    (∀ I (hI : I.IsUpper) x, G.ActsOnFirst (H.upper _ hI.leftPart x)
      (U.symm.conjStarAlgEquiv (L.upper I hI (φ.left I x)))) ∧
    (∀ I (hI : I.IsUpper) y, G.ActsOnSecond (K.upper _ hI.rightPart y)
      (U.symm.conjStarAlgEquiv (L.upper I hI (φ.right I y)))) ∧
    (∀ I (hI : I.IsLower) x, G.ActsOnFirst (H.lower _ hI.leftPart x)
      (U.symm.conjStarAlgEquiv (L.lower I hI (ψ.left I x)))) ∧
    ∀ I (hI : I.IsLower) y, G.ActsOnSecond (K.lower _ hI.rightPart y)
      (U.symm.conjStarAlgEquiv (L.lower I hI (ψ.right I y)))

end Sector

end ConformalNet
