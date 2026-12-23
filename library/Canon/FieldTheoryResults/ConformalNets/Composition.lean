/-
Fusion of defects and Connes fusion of sectors, on objects and on morphisms.
-/
import Canon.ConformalNet.Fusion
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# The composition operations on morphisms

Fusion of defects and the vertical and horizontal Connes fusions of sectors are known on objects
as relations. Here their values on morphisms are described, with the identifications of spaces
that the relations leave implicit, and the unitors and the associator of Connes fusion are
transported along such identifications.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsFusedIso`: the fusion of two isomorphisms of defects.
* `FieldTheoryResults.ConformalNets.IsCanonicalUnitary`: the unitary of standard forms over an isomorphism.
* `FieldTheoryResults.ConformalNets.IsBimoduleUnitary`: a unitary of bimodules.
* `FieldTheoryResults.ConformalNets.IsHorizontalFusionUnitary`: an identification of a horizontal fusion.
* `FieldTheoryResults.ConformalNets.IsFusedOperator`: the Connes fusion of two operators.
* `FieldTheoryResults.ConformalNets.IsTopIdentity`, `FieldTheoryResults.ConformalNets.IsBottomIdentity`,
  `FieldTheoryResults.ConformalNets.IsVerticalAssociator`: the coherence maps of Connes fusion.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- `κ` is the fusion of the isomorphisms of defects `δ` and `ε`: on the images of either defect
in the fused one it is that isomorphism.

See more: bdh-conformal-nets-iv p.11
See more: bdh-conformal-nets-iv p.13 -/
def IsFusedIso {A B C A' B' C' : Net} {D : BicolouredNet A B} {E : BicolouredNet B C}
    {F : BicolouredNet A C} {D' : BicolouredNet A' B'} {E' : BicolouredNet B' C'}
    {F' : BicolouredNet A' C'} (φ : BicolouredNet.Fusion D E F)
    (φ' : BicolouredNet.Fusion D' E' F') {α : NetIso A A'} {β : NetIso B B'}
    {γ : NetIso C C'} (δ : DefectIsoOver α β D D') (ε : DefectIsoOver β γ E E')
    (κ : DefectIsoOver α γ F F') : Prop :=
  ∀ I : BiInterval,
    (∀ x, κ.hom I (φ.left I x) = φ'.left I (δ.hom I.leftPart x)) ∧
      ∀ y, κ.hom I (φ.right I y) = φ'.right I (ε.hom I.rightPart y)

/-- `U` is the canonical unitary between two standard forms over an isomorphism `σ` of the
algebras: it carries the one representation into the other along `σ` and the one cone onto the
other.

See more: bdh-conformal-nets-iv p.12
See more: standard notion (Haagerup, The standard form of von Neumann algebras, Theorem 2.3)
Convention: meant for `σ` an isomorphism, as where it is used. -/
def IsCanonicalUnitary {M N : VonNeumannAlgCat.{0}} (S : StandardForm M.alg)
    (S' : StandardForm N.alg) (σ : NormalStarAlgHom M.alg N.alg)
    (U : S.space ≃ₗᵢ[ℂ] S'.space) : Prop :=
  (∀ x v, U (S.rep x v) = S'.rep (σ x) (U v)) ∧ ∀ ξ, ξ ∈ S.cone ↔ U ξ ∈ S'.cone

/-- `U` is a unitary of bimodules: it commutes with both actions.

See more: bdh-conformal-nets-iv p.12 -/
def IsBimoduleUnitary {M N : VonNeumannAlgCat.{0}} (X Y : Bimodule M.alg N.alg)
    (U : X.space ≃ₗᵢ[ℂ] Y.space) : Prop :=
  (∀ x ξ, U (X.left x ξ) = Y.left x (U ξ)) ∧
    ∀ y ξ, U ((X.right y).unop ξ) = (Y.right y).unop (U ξ)

/-- `U` identifies `L` with the horizontal fusion on `G` of the sectors `H` and `K`: every interval
of the circle acts on `L` as its preimage does on `G` under the map that collapses, above and below,
the two segments between the defect points of `H` and `K`. So a white interval acts through `H` and
a black one through `K`; around a defect point the first of the two fused defects acts through `H`
on the white part continued by its segment, and the second through `K` on the black part continued
by the other segment.

See more: bdh-conformal-nets-iv p.13
See more: bdh-conformal-nets-iv p.14
Convention: horizontal fusion on objects, known up to the identification `U`; its value on intertwiners is `HorizontalFusion.IsFused`. -/
structure IsHorizontalFusionUnitary {A B C : Net} {D₁ E₁ : BicolouredNet A B}
    {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}
    (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂)
    {H : ConformalNet.Sector D₁ E₁} {K : ConformalNet.Sector D₂ E₂}
    (L : ConformalNet.Sector F₁ F₂) (G : ConformalNet.Sector.Gluing H K)
    (U : G.space ≃ₗᵢ[ℂ] L.space) : Prop where
  /-- White intervals act on the first space. -/
  white : ∀ J hJ x, G.ActsOnFirst (H.white J hJ x)
    ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L L.white J hJ x ∘L
      (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space))
  /-- Black intervals act on the second space. -/
  black : ∀ J hJ y, G.ActsOnSecond (K.black J hJ y)
    ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L L.black J hJ y ∘L
      (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space))
  /-- Around the upper defect point the first defect acts on the first space. -/
  upper_first : ∀ I (hI : I.IsUpper) x, G.ActsOnFirst (H.upper I.leftPart hI.leftPart x)
    ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L L.upper I hI (φ.left I x) ∘L
      (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space))
  /-- Around the upper defect point the second defect acts on the second space. -/
  upper_second : ∀ I (hI : I.IsUpper) y, G.ActsOnSecond (K.upper I.rightPart hI.rightPart y)
    ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L L.upper I hI (φ.right I y) ∘L
      (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space))
  /-- Around the lower defect point the first defect acts on the first space. -/
  lower_first : ∀ I (hI : I.IsLower) x, G.ActsOnFirst (H.lower I.leftPart hI.leftPart x)
    ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L L.lower I hI (ψ.left I x) ∘L
      (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space))
  /-- Around the lower defect point the second defect acts on the second space. -/
  lower_second : ∀ I (hI : I.IsLower) y, G.ActsOnSecond (K.lower I.rightPart hI.rightPart y)
    ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L L.lower I hI (ψ.right I y) ∘L
      (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space))

variable {M M' N N' P P' : VonNeumannAlgCat.{0}}

/-- `T` is the Connes fusion `f ⊠ g` over the isomorphism `σ` of the middle algebras with
canonical unitary `W`: `f` is linear over `σ` for the right actions, `g` for the left ones, and `T`
carries `ξ ⊠ η` to `f ξ W⁻¹ ⊠ g η`.

See more: bdh-conformal-nets-iv p.12
See more: bdh-conformal-nets-iv p.13
See more: bdh-conformal-nets-iv p.19
Convention: the value of Connes fusion on morphisms, also on those that are not linear over the outer algebras; its value on objects is the given relative tensor product. -/
structure IsFusedOperator {S : StandardForm N.alg} {S' : StandardForm N'.alg}
    {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg} {X' : Bimodule M'.alg N'.alg}
    {Y' : Bimodule N'.alg P'.alg} (σ : NormalStarAlgHom N.alg N'.alg)
    (R : RelativeTensorProduct S X Y) (R' : RelativeTensorProduct S' X' Y')
    (W : S.space ≃ₗᵢ[ℂ] S'.space) (f : X.space →L[ℂ] X'.space) (g : Y.space →L[ℂ] Y'.space)
    (T : R.toBimodule.space →L[ℂ] R'.toBimodule.space) : Prop where
  /-- `σ` is an isomorphism. -/
  bijective : Function.Bijective σ.toStarAlgHom
  /-- `W` is its canonical unitary. -/
  isCanonicalUnitary : IsCanonicalUnitary S S' σ W
  /-- `f` is linear over `σ`. -/
  first_linear : ∀ n, f ∘L (X.right n).unop = (X'.right (σ n)).unop ∘L f
  /-- `g` is linear over `σ`. -/
  second_linear : ∀ n, g ∘L Y.left n = Y'.left (σ n) ∘L g
  /-- The value on an elementary vector. -/
  map_tmul : ∀ (ξ : S.boundedVectors X) (ξ' : S'.boundedVectors X') (η : Y.space),
    (∀ v, ξ'.1 (W v) = f (ξ.1 v)) → T (R.tmul ξ η) = R'.tmul ξ' (g η)

/-- `i` is the top identity `L²N ⊠ Y → Y`, where `L²N` is read as `X` through the unitary of
bimodules `u`: it carries `n ⊠ η` to `n η`.

See more: bdh-conformal-nets-iv p.17
Convention: the vacuum sector is given by the unitary of bimodules `u` from the standard form, which is part of the data. -/
structure IsTopIdentity {S : StandardForm N.alg} {X : Bimodule N.alg N.alg}
    {Y : Bimodule N.alg P.alg} (u : S.space ≃ₗᵢ[ℂ] X.space) (R : RelativeTensorProduct S X Y)
    (i : R.toBimodule.space →L[ℂ] Y.space) : Prop where
  /-- `X` is the standard bimodule by `u`. -/
  isBimoduleUnitary : IsBimoduleUnitary S.toBimodule X u
  /-- The value on an elementary vector. -/
  map_tmul : ∀ (ξ : S.boundedVectors X) n η, (∀ v, ξ.1 v = u (S.rep n v)) →
    i (R.tmul ξ η) = Y.left n η

/-- `i` is the bottom identity `X ⊠ L²N → X`, where `L²N` is read as `Y` through the unitary of
bimodules `u`: it carries `ξ ⊠ v` to `ξ v`.

See more: bdh-conformal-nets-iv p.17
Convention: the vacuum sector is given by the unitary of bimodules `u` from the standard form, which is part of the data. -/
structure IsBottomIdentity {S : StandardForm N.alg} {X : Bimodule M.alg N.alg}
    {Y : Bimodule N.alg N.alg} (u : S.space ≃ₗᵢ[ℂ] Y.space) (R : RelativeTensorProduct S X Y)
    (i : R.toBimodule.space →L[ℂ] X.space) : Prop where
  /-- `Y` is the standard bimodule by `u`. -/
  isBimoduleUnitary : IsBimoduleUnitary S.toBimodule Y u
  /-- The value on an elementary vector. -/
  map_tmul : ∀ (ξ : S.boundedVectors X) v, i (R.tmul ξ (u v)) = ξ.1 v

/-- `a` is the associator of Connes fusion, where `X ⊠ Y` is read as `V` through the unitary of
bimodules `u` and `Y ⊠ Z` as `V'` through `w`: it carries `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`.

See more: bdh-conformal-nets-iv p.17
Convention: the fusions of two bimodules are given by the unitaries of bimodules `u` and `w`, which are part of the data. -/
structure IsVerticalAssociator {Q : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
    {T : StandardForm P.alg} {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg}
    {Z : Bimodule P.alg Q.alg} {V : Bimodule M.alg P.alg} {V' : Bimodule N.alg Q.alg}
    (XY : RelativeTensorProduct S X Y) (u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space)
    (YZ : RelativeTensorProduct T Y Z) (w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space)
    (VZ : RelativeTensorProduct T V Z) (XV : RelativeTensorProduct S X V')
    (a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space) : Prop where
  /-- `V` is the fusion of `X` and `Y` by `u`. -/
  first_isBimoduleUnitary : IsBimoduleUnitary XY.toBimodule V u
  /-- `V'` is the fusion of `Y` and `Z` by `w`. -/
  second_isBimoduleUnitary : IsBimoduleUnitary YZ.toBimodule V' w
  /-- The value on an elementary vector. -/
  map_tmul : ∀ (ξ : S.boundedVectors X) (η : T.boundedVectors Y) (θ : T.boundedVectors V) ζ,
    (∀ v, θ.1 v = u (XY.tmul ξ (η.1 v))) → a (VZ.tmul θ ζ) = XV.tmul ξ (w (YZ.tmul η ζ))

end FieldTheoryResults.ConformalNets
