/-
Presentations of a symmetric monoidal 3-fold Segal space as the 3-category of conformal nets.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.ConformalNet.Adjunction
import Canon.ConformalNet.SectorTensor
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.TensorCat.TC.Presentation
import Canon.FieldTheoryResults.ConformalNets.Fused
import Canon.FieldTheoryResults.ConformalNets.Tensor
import Canon.FieldTheoryResults.ConformalNets.Units

/-!
# Presentations of the 3-category of conformal nets

Bartels, Douglas and Henriques build the symmetric monoidal 3-category of finite conformal nets
as a dicategory object and apply the cobordism hypothesis to it on the assumption that a
`Γ`-object in complete 3-fold Segal spaces models it. This file says when a functor `A` from
Segal's category `Γ` to 3-uple simplicial spaces is such a model: its cells are labelled by nets,
defects, sectors and intertwiners, and the compositions, their unitors and associators, and the
monoidal product of `A` are those of conformal nets up to the comparisons stated here.

## Main definitions

* `FieldTheoryResults.ConformalNets.CellLabels`: labels of the cells.
* `FieldTheoryResults.ConformalNets.IsVerticallyCoherent`: vertical fusion with its constraints.
* `FieldTheoryResults.ConformalNets.IsHorizontallyCoherent`: fusion of defects with its constraints.
* `FieldTheoryResults.ConformalNets.IsTensorMonoidal`: the spatial tensor product with its constraints.
* `FieldTheoryResults.ConformalNets.IsTensorOfSectors`: the tensor product of sectors and intertwiners.
* `FieldTheoryResults.ConformalNets.IsComposedByFusion`: composition witnesses in all dimensions.
* `FieldTheoryResults.ConformalNets.CNPresentation`: presentations of the 3-category of conformal nets.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open ConformalNet VonNeumannAlgebra TensorCat CobordismLurie
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow doubleArrowMap)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section ThreeFold

open Bicategory

variable {V : NUpleSimplicialSpace.{0} 3} (hV : IsNFoldSegal V)

/-- An object of a 3-fold Segal space as an object of its homotopy 2-category. -/
abbrev threeFoldPt (a : V.Obj) : HomotopyBicategory (n := 1) V hV := ⟨a⟩

/-- An arrow of a 3-fold Segal space as a 1-morphism of its homotopy 2-category. -/
def threeFoldEdge {a b : V.Obj} (p : (V.homSpace a b).Obj) :
    threeFoldPt hV a ⟶ threeFoldPt hV b :=
  HomotopyBicategory.homMk p

/-- An arrow between two such arrows as a 2-morphism of the homotopy 2-category: its class. -/
def threeFoldFace {a b : V.Obj} {f g : (V.homSpace a b).Obj}
    (p : ((V.homSpace a b).homSpace f g).Obj) : threeFoldEdge hV f ⟶ threeFoldEdge hV g :=
  (SSet.π₀.mk (X := mapSpace (V.homSpace a b).zeroSlice ((V.homSpace a b).objZero f)
    ((V.homSpace a b).objZero g)) p :
      FirstHoCat.Hom (h := isSegalSpace_zeroSlice (hV.homSpace a b)) ⟨f⟩ ⟨g⟩)

/-- The comparisons `e` and `e'` of composites are natural at the 2-morphisms `p`, `q` and `r`. -/
def IsNaturalThreeFold {a b c : V.Obj} {f f' : (V.homSpace a b).Obj} {g g' : (V.homSpace b c).Obj}
    {k k' : (V.homSpace a c).Obj} (p : ((V.homSpace a b).homSpace f f').Obj)
    (q : ((V.homSpace b c).homSpace g g').Obj) (r : ((V.homSpace a c).homSpace k k').Obj)
    (e : threeFoldEdge hV f ≫ threeFoldEdge hV g ≅ threeFoldEdge hV k)
    (e' : threeFoldEdge hV f' ≫ threeFoldEdge hV g' ≅ threeFoldEdge hV k') : Prop :=
  (threeFoldFace hV p ▷ threeFoldEdge hV g ≫ threeFoldEdge hV f' ◁ threeFoldFace hV q) ≫ e'.hom =
    e.hom ≫ threeFoldFace hV r

end ThreeFold

section TwoFold

open Bicategory

variable {W : NUpleSimplicialSpace.{0} 2} (hW : IsNFoldSegal W)

/-- An object of a 2-fold Segal space as an object of its homotopy 2-category. -/
abbrev twoFoldPt (a : W.Obj) : HomotopyBicategory (n := 0) W hW := ⟨a⟩

/-- An arrow of a 2-fold Segal space as a 1-morphism of its homotopy 2-category. -/
def twoFoldEdge {a b : W.Obj} (p : (W.homSpace a b).Obj) : twoFoldPt hW a ⟶ twoFoldPt hW b :=
  HomotopyBicategory.homMk p

/-- An arrow between two such arrows as a 2-morphism of the homotopy 2-category: its class. -/
def twoFoldFace {a b : W.Obj} {f g : (W.homSpace a b).Obj}
    (p : ((W.homSpace a b).homSpace f g).Obj) : twoFoldEdge hW f ⟶ twoFoldEdge hW g :=
  (SSet.π₀.mk (X := mapSpace (W.homSpace a b).zeroSlice ((W.homSpace a b).objZero f)
    ((W.homSpace a b).objZero g)) p :
      FirstHoCat.Hom (h := isSegalSpace_zeroSlice (hW.homSpace a b)) ⟨f⟩ ⟨g⟩)

/-- The comparisons `e` and `e'` of composites are natural at the 2-morphisms `p`, `q` and `r`. -/
def IsNaturalTwoFold {a b c : W.Obj} {f f' : (W.homSpace a b).Obj} {g g' : (W.homSpace b c).Obj}
    {k k' : (W.homSpace a c).Obj} (p : ((W.homSpace a b).homSpace f f').Obj)
    (q : ((W.homSpace b c).homSpace g g').Obj) (r : ((W.homSpace a c).homSpace k k').Obj)
    (e : twoFoldEdge hW f ≫ twoFoldEdge hW g ≅ twoFoldEdge hW k)
    (e' : twoFoldEdge hW f' ≫ twoFoldEdge hW g' ≅ twoFoldEdge hW k') : Prop :=
  (twoFoldFace hW p ▷ twoFoldEdge hW g ≫ twoFoldEdge hW f' ◁ twoFoldFace hW q) ≫ e'.hom =
    e.hom ≫ twoFoldFace hW r

end TwoFold

/-- The identity intertwiner of a sector. -/
def idHom {A B : Net} {D E : BicolouredNet A B} (H : Sector D E) : Sector.Hom H H where
  toCLM := ContinuousLinearMap.id ℂ H.space
  comm_white _ _ _ := rfl
  comm_black _ _ _ := rfl
  comm_upper _ _ _ := rfl
  comm_lower _ _ _ := rfl

/-- The composite of two intertwiners. -/
def compHom {A B : Net} {D E : BicolouredNet A B} {H K L : Sector D E} (f : Sector.Hom H K)
    (g : Sector.Hom K L) : Sector.Hom H L where
  toCLM := g.toCLM ∘L f.toCLM
  comm_white J h x := by
    rw [ContinuousLinearMap.comp_assoc, f.comm_white, ← ContinuousLinearMap.comp_assoc,
      g.comm_white, ContinuousLinearMap.comp_assoc]
  comm_black J h x := by
    rw [ContinuousLinearMap.comp_assoc, f.comm_black, ← ContinuousLinearMap.comp_assoc,
      g.comm_black, ContinuousLinearMap.comp_assoc]
  comm_upper J h x := by
    rw [ContinuousLinearMap.comp_assoc, f.comm_upper, ← ContinuousLinearMap.comp_assoc,
      g.comm_upper, ContinuousLinearMap.comp_assoc]
  comm_lower J h x := by
    rw [ContinuousLinearMap.comp_assoc, f.comm_lower, ← ContinuousLinearMap.comp_assoc,
      g.comm_lower, ContinuousLinearMap.comp_assoc]

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Labels of the cells of all four dimensions of `A⟨1⟩` by finite conformal nets, defects,
sectors and intertwiners. -/
structure CellLabels (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) where
  /-- The object of a finite conformal net. -/
  obj : FiniteNet → (A.obj (1 : ℕ)).Obj
  /-- The 1-morphism of a defect. -/
  one {X Y} : Defect X Y → (oneHom (A.obj (1 : ℕ)) (obj X) (obj Y)).Obj
  /-- The 2-morphism of a sector. -/
  two {X Y} {D E : Defect X Y} : DefectSector D E → (twoHom (A.obj (1 : ℕ)) (one D) (one E)).Obj
  /-- The 3-morphism of an intertwiner. -/
  three {X Y} {D E : Defect X Y} {H K : DefectSector D E} :
    Sector.Hom H.sector K.sector →
      ((twoHom (A.obj (1 : ℕ)) (one D) (one E)).homSpace (two H) (two K)).Obj

section Models

open Bicategory

variable {V : NUpleSimplicialSpace.{0} 3} (hV : IsNFoldSegal V) {W : NUpleSimplicialSpace.{0} 2}
  (hW : IsNFoldSegal W)

/-- Labels of the objects, arrows and 2-arrows of `W` by the defects from `X` to `Y`, the sectors
and the intertwiners between them turn its compositions into vertical fusion: in the homotopy
2-category there is, for each presented vertical fusion, an isomorphism from the composite to the
fused sector, natural in intertwiners; for each vacuum sector identified with a standard form one
from the identity; under these the unitors are `n ⊠ η ↦ n η` and `ξ ⊠ v ↦ ξ v` and the associator
is `(ξ ⊠ η) ⊠ ζ ↦ ξ ⊠ (η ⊠ ζ)`. -/
def IsVerticalModel {X Y : FiniteNet} (one : Defect X Y → W.Obj)
    (two : ∀ {D E : Defect X Y}, DefectSector D E → (W.homSpace (one D) (one E)).Obj)
    (three : ∀ {D E : Defect X Y} {H K : DefectSector D E}, Sector.Hom H.sector K.sector →
      ((W.homSpace (one D) (one E)).homSpace (two H) (two K)).Obj) : Prop :=
  ∃ (c : ∀ {D E F : Defect X Y} {S : StandardForm (E.net.alg BiInterval.standard).alg}
      {H : DefectSector D E} {K : DefectSector E F} {L : DefectSector D F},
      VerticalFusion S H.sector K.sector L.sector →
        (twoFoldEdge hW (two H) ≫ twoFoldEdge hW (two K) ≅ twoFoldEdge hW (two L)))
    (u : ∀ {D : Defect X Y} {S : StandardForm (D.net.alg BiInterval.standard).alg}
      {H : DefectSector D D} (U : S.space ≃ₗᵢ[ℂ] H.sector.space),
      IsBimoduleUnitary S.toBimodule H.sector.toBimodule U →
        (𝟙 (twoFoldPt hW (one D)) ≅ twoFoldEdge hW (two H))),
    (∀ {D E F : Defect X Y} {S : StandardForm (E.net.alg BiInterval.standard).alg}
      {H H' : DefectSector D E} {K K' : DefectSector E F} {L L' : DefectSector D F}
      (v : VerticalFusion S H.sector K.sector L.sector)
      (v' : VerticalFusion S H'.sector K'.sector L'.sector) (f : Sector.Hom H.sector H'.sector)
      (g : Sector.Hom K.sector K'.sector) (h : Sector.Hom L.sector L'.sector),
      v.IsFused v' f g h →
        IsNaturalTwoFold hW (three f) (three g) (three h) (c v) (c v')) ∧
    (∀ {D E : Defect X Y} {S : StandardForm (D.net.alg BiInterval.standard).alg}
      {H : DefectSector D D} {K L : DefectSector D E} (U : S.space ≃ₗᵢ[ℂ] H.sector.space)
      (hU : IsBimoduleUnitary S.toBimodule H.sector.toBimodule U)
      (v : VerticalFusion S H.sector K.sector L.sector) (i : Sector.Hom L.sector K.sector),
      IsTopIdentity U v.product (i.toCLM ∘L
          (v.iso.toContinuousLinearEquiv : v.product.toBimodule.space →L[ℂ] L.sector.space)) →
        (u U hU).hom ▷ twoFoldEdge hW (two K) ≫ (c v).hom ≫ twoFoldFace hW (three i) =
          (λ_ (twoFoldEdge hW (two K))).hom) ∧
    (∀ {D E : Defect X Y} {S : StandardForm (E.net.alg BiInterval.standard).alg}
      {H L : DefectSector D E} {K : DefectSector E E} (U : S.space ≃ₗᵢ[ℂ] K.sector.space)
      (hU : IsBimoduleUnitary S.toBimodule K.sector.toBimodule U)
      (v : VerticalFusion S H.sector K.sector L.sector) (i : Sector.Hom L.sector H.sector),
      IsBottomIdentity U v.product (i.toCLM ∘L
          (v.iso.toContinuousLinearEquiv : v.product.toBimodule.space →L[ℂ] L.sector.space)) →
        twoFoldEdge hW (two H) ◁ (u U hU).hom ≫ (c v).hom ≫ twoFoldFace hW (three i) =
          (ρ_ (twoFoldEdge hW (two H))).hom) ∧
    ∀ {D E F G : Defect X Y} {S : StandardForm (E.net.alg BiInterval.standard).alg}
      {S' : StandardForm (F.net.alg BiInterval.standard).alg}
      {H : DefectSector D E} {K : DefectSector E F} {M : DefectSector F G}
      {HK : DefectSector D F} {KM : DefectSector E G} {P Q : DefectSector D G}
      (v₁ : VerticalFusion S H.sector K.sector HK.sector)
      (v₂ : VerticalFusion S' HK.sector M.sector P.sector)
      (v₃ : VerticalFusion S' K.sector M.sector KM.sector)
      (v₄ : VerticalFusion S H.sector KM.sector Q.sector) (i : Sector.Hom P.sector Q.sector),
      IsVerticalAssociator v₁.product v₁.iso v₃.product v₃.iso v₂.product v₄.product
          ((v₄.iso.symm.toContinuousLinearEquiv :
              Q.sector.space →L[ℂ] v₄.product.toBimodule.space) ∘L i.toCLM ∘L
            (v₂.iso.toContinuousLinearEquiv : v₂.product.toBimodule.space →L[ℂ] P.sector.space)) →
        (α_ (twoFoldEdge hW (two H)) (twoFoldEdge hW (two K)) (twoFoldEdge hW (two M))).hom ≫
            twoFoldEdge hW (two H) ◁ (c v₃).hom ≫ (c v₄).hom =
          (c v₁).hom ▷ twoFoldEdge hW (two M) ≫ (c v₂).hom ≫ twoFoldFace hW (three i)

/-- Labels of the objects, arrows and 2-arrows of `V` by nets, defects and sectors turn its
composition into fusion of defects: in the homotopy 2-category there is, for each fusion, an
isomorphism from the composite to the fused defect, natural for horizontal fusion of sectors, and
one from each identity to the identity defect; under these the unitors are the identity sectors
and the associator is the vacuum sector carried along the associator of fusion. -/
def IsHorizontalModel (obj : FiniteNet → V.Obj)
    (one : ∀ {X Y : FiniteNet}, Defect X Y → (V.homSpace (obj X) (obj Y)).Obj)
    (two : ∀ {X Y : FiniteNet} {D E : Defect X Y}, DefectSector D E →
      ((V.homSpace (obj X) (obj Y)).homSpace (one D) (one E)).Obj) : Prop :=
  ∃ (c : ∀ {X Y Z : FiniteNet} {D : Defect X Y} {E : Defect Y Z} {F : Defect X Z},
      BicolouredNet.Fusion D.net E.net F.net →
        (threeFoldEdge hV (one D) ≫ threeFoldEdge hV (one E) ≅ threeFoldEdge hV (one F)))
    (u : ∀ X : FiniteNet,
      𝟙 (threeFoldPt hV (obj X)) ≅ threeFoldEdge hV (one (Defect.identity X))),
    (∀ {X Y Z : FiniteNet} {D D' : Defect X Y} {E E' : Defect Y Z} {F F' : Defect X Z}
      (φ : BicolouredNet.Fusion D.net E.net F.net)
      (ψ : BicolouredNet.Fusion D'.net E'.net F'.net) (H : DefectSector D D')
      (K : DefectSector E E') (L : DefectSector F F'),
      Sector.IsHorizontalFusion φ ψ H.sector K.sector L.sector →
        IsNaturalThreeFold hV (two H) (two K) (two L) (c φ) (c ψ)) ∧
    (∀ {X Y : FiniteNet} {D F : Defect X Y}
      (φ : BicolouredNet.Fusion (Defect.identity X).net D.net F.net) (L : DefectSector F D),
      Sector.IsLeftIdentity φ L.sector →
        (u X).hom ▷ threeFoldEdge hV (one D) ≫ (c φ).hom ≫ threeFoldFace hV (two L) =
          (λ_ (threeFoldEdge hV (one D))).hom) ∧
    (∀ {X Y : FiniteNet} {D F : Defect X Y}
      (φ : BicolouredNet.Fusion D.net (Defect.identity Y).net F.net) (L : DefectSector F D),
      Sector.IsRightIdentity φ L.sector →
        threeFoldEdge hV (one D) ◁ (u Y).hom ≫ (c φ).hom ≫ threeFoldFace hV (two L) =
          (ρ_ (threeFoldEdge hV (one D))).hom) ∧
    ∀ {U X Y Z : FiniteNet} {D : Defect U X} {E : Defect X Y} {G : Defect Y Z}
      {F : Defect U Y} {F' : Defect X Z} {P Q : Defect U Z}
      (φ : BicolouredNet.Fusion D.net E.net F.net) (a : BicolouredNet.Fusion F.net G.net P.net)
      (ψ : BicolouredNet.Fusion E.net G.net F'.net) (b : BicolouredNet.Fusion D.net F'.net Q.net)
      (α : DefectIsoOver (NetIso.id U.net) (NetIso.id Z.net) P.net Q.net) (H : DefectSector Q Q)
      (L : DefectSector P Q),
      BicolouredNet.IsAssociator φ a ψ b α → H.sector.IsVacuum →
        L.sector = H.sector.congrUpper α →
          (α_ (threeFoldEdge hV (one D)) (threeFoldEdge hV (one E))
              (threeFoldEdge hV (one G))).hom ≫
              threeFoldEdge hV (one D) ◁ (c ψ).hom ≫ (c b).hom =
            (c φ).hom ▷ threeFoldEdge hV (one G) ≫ (c a).hom ≫ threeFoldFace hV (two L)

end Models

/-- Between two nets the labels turn the vertical composition of `A` into vertical fusion. In the
homotopy 2-category of 1-morphisms there is, for each presented vertical fusion, an isomorphism
from the composite to the fused sector, natural in intertwiners; for each vacuum sector with an
identification with a standard form, one from the identity; under these the unitors are
`n ⊠ η ↦ n η` and `ξ ⊠ v ↦ ξ v` and the associator is `(ξ ⊠ η) ⊠ ζ ↦ ξ ⊠ (η ⊠ ζ)`.

See more: bdh-conformal-nets-iv p.12
See more: bdh-conformal-nets-iv p.6
Convention: vertical composition of the model compared with Connes fusion through isomorphisms natural in intertwiners and carrying its constraints to those of Connes fusion, read on elementary tensors; fusions over different standard forms are not compared with each other. -/
def IsVerticallyCoherent {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ℓ : CellLabels A)
    (hX : IsNFoldSegal (A.obj (1 : ℕ))) : Prop :=
  ∀ X Y : FiniteNet,
    IsVerticalModel (W := oneHom (A.obj (1 : ℕ)) (ℓ.obj X) (ℓ.obj Y))
      (hX.homSpace (ℓ.obj X) (ℓ.obj Y)) ℓ.one ℓ.two ℓ.three

/-- The labels turn composition along objects into fusion of defects. In the homotopy 2-category
there is, for each fusion of defects, an isomorphism from the composite to the fused defect,
natural for horizontal fusion of sectors, and one from each identity to the identity defect; under
these the unitors are the identity sectors and the associator is the vacuum sector carried along
the associator of fusion.

See more: bdh-conformal-nets-iv p.11
See more: bdh-conformal-nets-iv p.14
See more: bdh-conformal-nets-iv p.24
Convention: composition of the model compared with fusion through isomorphisms natural for horizontal fusion of sectors (p.13) and carrying its constraints to those of the source, which at this level are classes of sectors. -/
def IsHorizontallyCoherent {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ℓ : CellLabels A)
    (hX : IsNFoldSegal (A.obj (1 : ℕ))) : Prop :=
  IsHorizontalModel (V := A.obj (1 : ℕ)) hX ℓ.obj ℓ.one ℓ.two

open MonoidalCategory in
/-- The monoidal product of labelled objects and 1-morphisms is the spatial tensor product. In
the symmetric monoidal homotopy category of `A` there is an isomorphism from the unit to the
trivial net and one for each tensor product of nets, natural for tensor products of defects;
under these the symmetry exchanges the factors, the associator reassociates them and the unitors
are `x ↦ x ⊗ 1` and `y ↦ 1 ⊗ y`.

See more: bdh-conformal-nets-iv p.7
See more: bdh-conformal-nets-iv p.8
Convention: products up to invertible cells, none chosen; the constraints are compared in the symmetric monoidal homotopy category of the model. -/
def IsTensorMonoidal {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ℓ : CellLabels A) : Prop :=
  ∃ (M : MonoidalCategory (hoCat (A.obj (1 : ℕ))))
    (S : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ M)
    (_ : @InducedComparisons 2 A M S) (e : 𝟙_ _ ≅ hoCat.mk (ℓ.obj FiniteNet.trivial))
    (m : ∀ {X Y Z : FiniteNet}, Net.TensorProduct X.net Y.net Z.net →
      (hoCat.mk (ℓ.obj X) ⊗ hoCat.mk (ℓ.obj Y) ≅ hoCat.mk (ℓ.obj Z))),
    (∀ {X Y Z X' Y' Z' : FiniteNet} (τ : Net.TensorProduct X.net Y.net Z.net)
      (τ' : Net.TensorProduct X'.net Y'.net Z'.net) (D : Defect X X') (E : Defect Y Y')
      (F : Defect Z Z'), Nonempty (BicolouredNet.TensorProduct τ τ' D.net E.net F.net) →
        (hoCat.homMk (ℓ.one D) ⊗ₘ hoCat.homMk (ℓ.one E)) ≫ (m τ').hom =
          (m τ).hom ≫ hoCat.homMk (ℓ.one F)) ∧
    (∀ {X Y Z : FiniteNet} (τ : Net.TensorProduct X.net Y.net Z.net)
      (τ' : Net.TensorProduct Y.net X.net Z.net), (∀ I, IsExchangeMap (τ.iso I) (τ'.iso I) (NormalStarAlgHom.id _)) →
        (β_ (hoCat.mk (ℓ.obj X)) (hoCat.mk (ℓ.obj Y))).hom ≫ (m τ').hom = (m τ).hom) ∧
    (∀ {X Y Z T U P : FiniteNet} (τ : Net.TensorProduct X.net Y.net T.net)
      (σ : Net.TensorProduct Y.net Z.net U.net) (π : Net.TensorProduct T.net Z.net P.net)
      (π' : Net.TensorProduct X.net U.net P.net), τ.IsAssociated σ π π' →
        ((m τ).hom ▷ hoCat.mk (ℓ.obj Z)) ≫ (m π).hom =
          (MonoidalCategory.associator _ _ _).hom ≫ (hoCat.mk (ℓ.obj X) ◁ (m σ).hom) ≫ (m π').hom) ∧
    (∀ {X : FiniteNet} (κ : Net.TensorProduct FiniteNet.trivial.net X.net X.net),
      (∀ I x, κ.iso I x = rightFactor _ x) →
        (e.hom ▷ hoCat.mk (ℓ.obj X)) ≫ (m κ).hom = (λ_ (hoCat.mk (ℓ.obj X))).hom) ∧
    ∀ {X : FiniteNet} (κ : Net.TensorProduct X.net FiniteNet.trivial.net X.net),
      (∀ I x, κ.iso I x = leftFactor _ x) →
        (hoCat.mk (ℓ.obj X) ◁ e.hom) ≫ (m κ).hom = (ρ_ (hoCat.mk (ℓ.obj X))).hom

/-- One level up, for each pair of given tensor products of nets, the monoidal product of labelled
sectors is their tensor product, through one family of identifications of the tensor products of
defects. -/
def IsTensorProductTwo {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (one : ∀ {X Y : FiniteNet}, Defect X Y → (A.obj (1 : ℕ)).Obj)
    (two : ∀ {X Y : FiniteNet} {D E : Defect X Y}, DefectSector D E →
      ((A.obj (1 : ℕ)).homSpace (one D) (one E)).Obj) : Prop :=
  ∀ {X X' Y Y' P Q : FiniteNet} (τ : Net.TensorProduct X.net X'.net P.net)
    (σ : Net.TensorProduct Y.net Y'.net Q.net),
    IsSymmetricTensorFamily A
      (T := Σ (D : Defect X Y) (E : Defect X' Y') (F : Defect P Q),
        BicolouredNet.TensorProduct τ σ D.net E.net F.net)
      (S := fun φ ψ => Σ (H : DefectSector φ.1 ψ.1) (K : DefectSector φ.2.1 ψ.2.1)
        (L : DefectSector φ.2.2.1 ψ.2.2.1),
        {U : L.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space K.sector.space //
          Sector.IsTensor φ.2.2.2 ψ.2.2.2 H.sector K.sector L.sector U})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun φ => one φ.1) (fun φ => one φ.2.1) (fun φ => one φ.2.2.1)
      (fun s => two s.1) (fun s => two s.2.1) (fun s => two s.2.2.1)
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)

/-- Two levels up, for given tensor products of defects, the monoidal product of labelled
intertwiners is their tensor product. -/
def IsTensorProductThree {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (two : ∀ {X Y : FiniteNet} {D E : Defect X Y}, DefectSector D E → (A.obj (1 : ℕ)).Obj)
    (three : ∀ {X Y : FiniteNet} {D E : Defect X Y} {H K : DefectSector D E},
      Sector.Hom H.sector K.sector → ((A.obj (1 : ℕ)).homSpace (two H) (two K)).Obj) : Prop :=
  ∀ {X X' Y Y' P Q : FiniteNet} {τ : Net.TensorProduct X.net X'.net P.net}
    {σ : Net.TensorProduct Y.net Y'.net Q.net} {D E : Defect X Y} {D' E' : Defect X' Y'}
    {F G : Defect P Q} (φ : BicolouredNet.TensorProduct τ σ D.net D'.net F.net)
    (ψ : BicolouredNet.TensorProduct τ σ E.net E'.net G.net),
    IsSymmetricTensorFamily A
      (T := Σ (H : DefectSector D E) (K : DefectSector D' E') (L : DefectSector F G),
        {U : L.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space K.sector.space //
          Sector.IsTensor φ ψ H.sector K.sector L.sector U})
      (S := fun u u' => {s : Sector.Hom u.1.sector u'.1.sector ×
          Sector.Hom u.2.1.sector u'.2.1.sector × Sector.Hom u.2.2.1.sector u'.2.2.1.sector //
        Sector.IsTensorHom u.2.2.2.1 u'.2.2.2.1 s.1 s.2.1 s.2.2})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun u => two u.1) (fun u => two u.2.1) (fun u => two u.2.2.1)
      (fun s => three s.1.1) (fun s => three s.1.2.1) (fun s => three s.1.2.2)
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)

/-- The monoidal product of labelled sectors and intertwiners is their tensor product on Hilbert
spaces: for each pair of given tensor products (of nets; one level up, of defects) through one
family of identifications.

See more: bdh-conformal-nets-iv p.9
Convention: products up to invertible cells, none chosen, over given tensor products of nets and of defects, in the arrows of the model. -/
def IsTensorOfSectors {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ℓ : CellLabels A) : Prop :=
  IsTensorProductTwo (A ⋙ arrowsFunctor 2)
        (fun {X Y} D => objMap (homSpaceArrow _ (ℓ.obj X) (ℓ.obj Y)) (ℓ.one D))
        (fun {X Y} {_ _} H =>
          objMap (homSpaceMap (homSpaceArrow _ (ℓ.obj X) (ℓ.obj Y)) _ _) (ℓ.two H)) ∧
      IsTensorProductThree (A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
        (fun {_ _} {D E} H => objMap (doubleArrowMap _ (ℓ.one D) (ℓ.one E)) (ℓ.two H))
        (fun {_ _} {D E} {_ _} f =>
          objMap (homSpaceMap (doubleArrowMap _ (ℓ.one D) (ℓ.one E)) _ _) (ℓ.three f))

/-- Composition along objects is fusion in all dimensions at once: through one family of
composition witnesses defects compose by fusion, sectors by horizontal fusion and intertwiners by
the horizontal fusion of intertwiners.

See more: bdh-conformal-nets-iv p.11
See more: bdh-conformal-nets-iv p.13
Convention: composites of the model are witnesses, not chosen; one for each fusion of defects, coherently one level up for each presented horizontal fusion of sectors over each standard form. -/
def IsComposedByFusion {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ℓ : CellLabels A) : Prop :=
  ∀ X Y Z : FiniteNet,
  ∃ t : (Σ (D : Defect X Y) (E : Defect Y Z) (F : Defect X Z),
      BicolouredNet.Fusion D.net E.net F.net) →
        ((A.obj (1 : ℕ)).compSpace (ℓ.obj X) (ℓ.obj Y) (ℓ.obj Z)).Obj,
    TCPresentation.IsNaturalCompositeAt ((A.obj (1 : ℕ)).compFirst (ℓ.obj X) (ℓ.obj Y) (ℓ.obj Z))
        ((A.obj (1 : ℕ)).compSecond (ℓ.obj X) (ℓ.obj Y) (ℓ.obj Z))
        ((A.obj (1 : ℕ)).compComposite (ℓ.obj X) (ℓ.obj Y) (ℓ.obj Z))
        (S := fun τ τ' => {s : DefectSector τ.1 τ'.1 × DefectSector τ.2.1 τ'.2.1 ×
            DefectSector τ.2.2.1 τ'.2.2.1 //
          Sector.IsHorizontalFusion τ.2.2.2 τ'.2.2.2 s.1.sector s.2.1.sector s.2.2.sector})
        (fun τ => ℓ.one τ.1) (fun τ => ℓ.one τ.2.1) (fun τ => ℓ.one τ.2.2.1)
        (fun s => ℓ.two s.1.1) (fun s => ℓ.two s.1.2.1) (fun s => ℓ.two s.1.2.2) t ∧
      ∀ {D D' : Defect X Y} {E E' : Defect Y Z} {F F' : Defect X Z}
        (φ : BicolouredNet.Fusion D.net E.net F.net)
        (ψ : BicolouredNet.Fusion D'.net E'.net F'.net)
        (S : StandardForm (Y.net.alg gluingInterval).alg),
        ∃ t', TCPresentation.IsNaturalCompositeAt
          (homSpaceArrow _ (t ⟨D, E, F, φ⟩) (t ⟨D', E', F', ψ⟩) ≫
            (curryMap ((A.obj (1 : ℕ)).compFirst (ℓ.obj X) (ℓ.obj Y) (ℓ.obj Z))).app (op ⦋1⦌))
          (homSpaceArrow _ (t ⟨D, E, F, φ⟩) (t ⟨D', E', F', ψ⟩) ≫
            (curryMap ((A.obj (1 : ℕ)).compSecond (ℓ.obj X) (ℓ.obj Y) (ℓ.obj Z))).app (op ⦋1⦌))
          (homSpaceArrow _ (t ⟨D, E, F, φ⟩) (t ⟨D', E', F', ψ⟩) ≫
            (curryMap ((A.obj (1 : ℕ)).compComposite (ℓ.obj X) (ℓ.obj Y) (ℓ.obj Z))).app (op ⦋1⦌))
          (T := Σ (H : DefectSector D D') (K : DefectSector E E') (L : DefectSector F F'),
            HorizontalFusion S φ ψ H.sector K.sector L.sector)
          (S := fun c c' => {s : Sector.Hom c.1.sector c'.1.sector ×
              Sector.Hom c.2.1.sector c'.2.1.sector ×
              Sector.Hom c.2.2.1.sector c'.2.2.1.sector //
            c.2.2.2.IsFused c'.2.2.2 s.1 s.2.1 s.2.2})
          (fun c => objMap (homSpaceArrow _ (ℓ.one D) (ℓ.one D')) (ℓ.two c.1))
          (fun c => objMap (homSpaceArrow _ (ℓ.one E) (ℓ.one E')) (ℓ.two c.2.1))
          (fun c => objMap (homSpaceArrow _ (ℓ.one F) (ℓ.one F')) (ℓ.two c.2.2.1))
          (fun s => objMap (homSpaceMap (homSpaceArrow _ (ℓ.one D) (ℓ.one D')) _ _) (ℓ.three s.1.1))
          (fun s => objMap (homSpaceMap (homSpaceArrow _ (ℓ.one E) (ℓ.one E')) _ _) (ℓ.three s.1.2.1))
          (fun s => objMap (homSpaceMap (homSpaceArrow _ (ℓ.one F) (ℓ.one F')) _ _) (ℓ.three s.1.2.2))
          t'

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A presentation of a functor `A` from Segal's category `Γ` to 3-uple simplicial spaces as the
symmetric monoidal 3-category of conformal nets: `A` is a symmetric monoidal complete 3-fold
Segal space, finite conformal nets label its objects, defects its 1-morphisms, sectors its
2-morphisms and intertwiners its 3-morphisms, and

* labels exhaust the cells, are equivalent exactly when the cells of conformal nets are, and
  3-morphisms are a discrete copy of intertwiners, composed as operators;
* composition along objects is fusion of defects, of sectors and of intertwiners, with the unitors
  and associator of defects as classes of sectors, and composition along defects is vertical
  fusion, with its unitors and associator as intertwiners;
* the monoidal product is the spatial tensor product, with unit the trivial net.

See more: bdh-conformal-nets-v p.10
See more: bdh-conformal-nets-iv p.6
See more: bdh-conformal-nets-iv p.13
Convention: footnote 1's Γ-object equivalent to CN: labels exhaust cells up to equivalence, bijective on 3-cells. Not compared: switch, higher coherence, product above objects (symmetry, associator, links of pairs), witnesses beyond invertible cells; theorems over presentations are stronger. Separable spaces. -/
structure CNPresentation (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) extends CellLabels A where
  /-- The functor is a symmetric monoidal complete 3-fold Segal space. -/
  monoidal : IsSymmetricMonoidalComplete A
  /-- Every object is equivalent to that of a finite conformal net. -/
  obj_essSurj (x : (A.obj (1 : ℕ)).Obj) : ∃ X, IsEquivalentObj (A.obj (1 : ℕ)) (obj X) x
  /-- Every 1-morphism is equivalent to that of a defect. -/
  one_essSurj {X Y} (x : (oneHom (A.obj (1 : ℕ)) (obj X) (obj Y)).Obj) :
    ∃ D : Defect X Y, IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (obj X) (obj Y)) (one D) x
  /-- Every 2-morphism is equivalent to that of a sector. -/
  two_essSurj {X Y} {D E : Defect X Y} (x : (twoHom (A.obj (1 : ℕ)) (one D) (one E)).Obj) :
    ∃ H : DefectSector D E, IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (one D) (one E)) (two H) x
  /-- The objects of two nets are equivalent exactly when defects between them fuse, in both
  orders, to defects that invertible sectors join to the identity defects. -/
  obj_equiv_iff {X Y} : IsEquivalentObj (A.obj (1 : ℕ)) (obj X) (obj Y) ↔
    ∃ (D : Defect X Y) (E : Defect Y X) (F : Defect X X) (G : Defect Y Y)
      (H : DefectSector F (Defect.identity X)) (K : DefectSector G (Defect.identity Y)),
      Nonempty (BicolouredNet.Fusion D.net E.net F.net) ∧
        Nonempty (BicolouredNet.Fusion E.net D.net G.net) ∧
          H.sector.IsInvertible ∧ K.sector.IsInvertible
  /-- The 1-morphisms of two defects are equivalent exactly when an invertible sector joins
  them. -/
  one_equiv_iff {X Y} {D E : Defect X Y} :
    IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (obj X) (obj Y)) (one D) (one E) ↔
      ∃ H : DefectSector D E, H.sector.IsInvertible
  /-- The 2-morphisms of two sectors are equivalent exactly when the sectors are isomorphic. -/
  two_equiv_iff {X Y} {D E : Defect X Y} {H K : DefectSector D E} :
    IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (one D) (one E)) (two H) (two K) ↔
      ∃ f : Sector.Hom H.sector K.sector, Function.Bijective f.toCLM
  /-- The classes of 3-morphisms are the intertwiners. -/
  three_bijective {X Y} {D E : Defect X Y} (H K : DefectSector D E) :
    Function.Bijective fun f : Sector.Hom H.sector K.sector =>
      twoFoldFace (W := oneHom (A.obj (1 : ℕ)) (obj X) (obj Y)) ((monoidal.2 _).1.homSpace _ _)
        (three f)
  /-- The spaces of 3-morphisms are homotopy discrete. -/
  three_discrete {X Y} {D E : Defect X Y} (H K : DefectSector D E) :
    IsHomotopyDiscrete ((twoHom (A.obj (1 : ℕ)) (one D) (one E)).homSpace (two H) (two K)).core
  /-- The identity intertwiner labels the identity 3-morphism. -/
  three_id {X Y} {D E : Defect X Y} (H : DefectSector D E) :
    twoFoldFace (W := oneHom (A.obj (1 : ℕ)) (obj X) (obj Y)) ((monoidal.2 _).1.homSpace _ _)
      (three (idHom H.sector)) = 𝟙 _
  /-- Composition of 3-morphisms is composition of intertwiners. -/
  three_comp {X Y} {D E : Defect X Y} {H K L : DefectSector D E}
    (f : Sector.Hom H.sector K.sector) (g : Sector.Hom K.sector L.sector) :
    twoFoldFace (W := oneHom (A.obj (1 : ℕ)) (obj X) (obj Y)) ((monoidal.2 _).1.homSpace _ _)
        (three (compHom f g)) =
      twoFoldFace (W := oneHom (A.obj (1 : ℕ)) (obj X) (obj Y)) ((monoidal.2 _).1.homSpace _ _)
          (three f) ≫
        twoFoldFace (W := oneHom (A.obj (1 : ℕ)) (obj X) (obj Y)) ((monoidal.2 _).1.homSpace _ _)
          (three g)
  /-- Composition along defects is vertical fusion, with its units and associator. -/
  vertical : IsVerticallyCoherent toCellLabels (monoidal.2 _).1
  /-- Composition along objects is fusion of defects, with its units and associator. -/
  horizontal : IsHorizontallyCoherent toCellLabels (monoidal.2 _).1
  /-- Composition along objects in all dimensions at once is fusion. -/
  composition : IsComposedByFusion toCellLabels
  /-- The trivial net is the unit and nets and defects multiply by the spatial tensor product. -/
  product : IsTensorMonoidal toCellLabels
  /-- Sectors and intertwiners multiply by the tensor product. -/
  product_sectors : IsTensorOfSectors toCellLabels

end FieldTheoryResults.ConformalNets
