import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.DrinfeldCentre.Unit

/-!
# The Drinfeld centre of a monoidal bicategory

The Drinfeld centre `Z(C)` of a monoidal bicategory `C` is the braided monoidal bicategory of
half-braided objects of `C`, in which the tensor product of two objects carries the composite
half-braiding and the braiding of `(a, h)` with `(c, k)` is `h_c`.

A central homomorphism from a braided monoidal bicategory `Z` to `C` is a monoidal homomorphism
`U` together with a lift of `U` to half-braided objects that respects the tensor products, the
units, the associators, the braidings and the hexagonators: it is a braided monoidal homomorphism
`Z ⟶ Z(C)` followed by the forgetful homomorphism, unwound so that no structure on `Z(C)` has to
be chosen. `Z` is a Drinfeld centre of `C` when this lift is a biequivalence.

## Main definitions

* `HigherFusion.CentralHomomorphism Br C`: central homomorphisms.
* `HigherFusion.CentralHomomorphism.IsDrinfeldCentre`: the lift is a biequivalence.
* `HigherFusion.IsLinearDrinfeldCentre Br k C`: linear Drinfeld centres.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]

/-- The square of a braiding at two 1-morphisms `f`, `g`, pasted from the cells over `f` and the
naturality of the first half-braiding at `g`. -/
def crossSquare {S : TensorAssociator M} {a a' x x' : M} {h : BraidFamily S a}
    {h' : BraidFamily S a'} (n : FamilySquares S h) {f : a ⟶ a'} (γ : CellOver S h h' f)
    (g : x ⟶ x') : S.tensorHom f g ≫ h' x' ≅ h x ≫ S.tensorHom g f :=
  whiskerRightIso (S.tensorHomIso (λ_ f).symm (ρ_ g).symm ≪≫
      (tensorator S.tensor (𝟙 a) f g (𝟙 x')).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (γ x') ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (n g) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (tensorator S.tensor g (𝟙 x') (𝟙 a) f ≪≫
      S.tensorHomIso (ρ_ g) (λ_ f))

variable {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  (Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors)
  (U : MonoidalHomomorphism MZ C)

/-- An invertible 2-morphism from `h_b` at `U b'`, followed by the tensor comparison, to the
tensor comparison followed by the image of the braiding. -/
abbrev CentralBraidingCell (h : ∀ b, TwoHalfBraiding C (U.obj b)) (b b' : Z) :=
  (h b).app (U.obj b') ≫ U.χ.hom.app (b', b) ≅
    U.χ.hom.app (b, b') ≫ U.map (Br.braiding.bApp b b')

/-- The side of the first hexagonator axiom through the hexagonator of `Z`, two associativity
cells and the comparison of the braidings at `(A, B ⊗ D)`. -/
def centralHexagonA (h : ∀ b, TwoHalfBraiding C (U.obj b))
    (u : ∀ b b', CentralBraidingCell Br U h b b') (A B D : Z) :
    C.tensorHom (U.χ.hom.app (A, B)) (𝟙 (U.obj D)) ≫ U.χ.hom.app (MZ.tensorObj A B, D) ≫
        U.map (MZ.tensorHom (Br.braiding.bApp A B) (𝟙 D)) ≫ U.map (MZ.assocApp B A D) ≫
        U.map (MZ.tensorHom (𝟙 B) (Br.braiding.bApp A D)) ≅
      C.assocApp (U.obj A) (U.obj B) (U.obj D) ≫
        (h A).app (C.tensorObj (U.obj B) (U.obj D)) ≫
        C.assocApp (U.obj B) (U.obj D) (U.obj A) ≫
        C.tensorHom (𝟙 (U.obj B)) (U.χ.hom.app (D, A)) ≫
        U.χ.hom.app (B, MZ.tensorObj D A) :=
  whiskerLeftIso _ (whiskerLeftIso _ ((U.mapComp₃ _ _ _).symm ≪≫ U.map₂Iso (Br.hexagonators.hexR A
      B D).symm ≪≫ U.mapComp₃ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (U.ω A B D) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso ((u A (MZ.tensorObj B D)).symm) _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso ((h A).squares (U.χ.hom.app (B, D))) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (U.ω B D A))

/-- The side of the first hexagonator axiom through the monoidality cell of the half-braiding,
the comparisons of the braidings at `(A, B)` and `(A, D)` and one associativity cell. -/
def centralHexagonB (h : ∀ b, TwoHalfBraiding C (U.obj b))
    (u : ∀ b b', CentralBraidingCell Br U h b b') (A B D : Z) :
    C.tensorHom (U.χ.hom.app (A, B)) (𝟙 (U.obj D)) ≫ U.χ.hom.app (MZ.tensorObj A B, D) ≫
        U.map (MZ.tensorHom (Br.braiding.bApp A B) (𝟙 D)) ≫ U.map (MZ.assocApp B A D) ≫
        U.map (MZ.tensorHom (𝟙 B) (Br.braiding.bApp A D)) ≅
      C.assocApp (U.obj A) (U.obj B) (U.obj D) ≫
        (h A).app (C.tensorObj (U.obj B) (U.obj D)) ≫
        C.assocApp (U.obj B) (U.obj D) (U.obj A) ≫
        C.tensorHom (𝟙 (U.obj B)) (U.χ.hom.app (D, A)) ≫
        U.χ.hom.app (B, MZ.tensorObj D A) :=
  whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso ((whiskerRightIso (C.tensorHomIso (Iso.refl (U.map
      (Br.braiding.bApp A B))) (U.mapId D).symm) (U.χ.hom.app (MZ.tensorObj B A, D)) ≪≫
      tensorComparisonNat U.χ.hom (Br.braiding.bApp A B) (𝟙 D)).symm) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (C.tensorNat (u A B).symm (Iso.refl (𝟙 (U.obj D) ≫ 𝟙 (U.obj D)))) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ whiskerLeftIso _ (whiskerRightIso (U.ω B A D) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (C.tensorHomIso
      (U.mapId B).symm (Iso.refl (U.map (Br.braiding.bApp A D)))) (U.χ.hom.app (B, MZ.tensorObj D
      A)) ≪≫ tensorComparisonNat U.χ.hom (𝟙 B) (Br.braiding.bApp A D)).symm))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (C.tensorNat (Iso.refl (𝟙 (U.obj B) ≫ 𝟙
      (U.obj B))) (u A D).symm) _)) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (((h A).monoidality (U.obj B) (U.obj D)).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _)

/-- The side of the second hexagonator axiom through the hexagonator of `Z`, two mates of
associativity cells, the comparison of the braidings at `(A ⊗ B, D)` and the cell of the
half-braiding of `A ⊗ B` at `U D`. -/
def centralHexagonC (h : ∀ b, TwoHalfBraiding C (U.obj b))
    (u : ∀ b b', CentralBraidingCell Br U h b b')
    (s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
      (h (MZ.tensorObj b b')).app (U.χ.hom.app (b, b'))) (A B D : Z) :
    C.tensorHom (𝟙 (U.obj A)) (U.χ.hom.app (B, D)) ≫ U.χ.hom.app (A, MZ.tensorObj B D) ≫
        U.map (MZ.tensorHom (𝟙 A) (Br.braiding.bApp B D)) ≫ U.map (MZ.assocInvApp A D B) ≫
        U.map (MZ.tensorHom (Br.braiding.bApp A D) (𝟙 B)) ≅
      C.assocInvApp (U.obj A) (U.obj B) (U.obj D) ≫
        tensorFamily (h A).app (h B).app (U.obj D) ≫
        C.assocInvApp (U.obj D) (U.obj A) (U.obj B) ≫
        C.tensorHom (U.χ.hom.app (D, A)) (𝟙 (U.obj B)) ≫
        U.χ.hom.app (MZ.tensorObj D A, B) :=
  whiskerLeftIso _ (whiskerLeftIso _ ((U.mapComp₃ _ _ _).symm ≪≫ U.map₂Iso (Br.hexagonators.hexS A
      B D).symm ≪≫ U.mapComp₃ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (TensorComparison.ωStar U.χ.hom U.ω A B D) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso ((u (MZ.tensorObj A B) D).symm) _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (s A B (U.obj D)) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (TensorComparison.ωStar U.χ.hom U.ω D A B))

/-- The side of the second hexagonator axiom through the hexagonator of the centre, the
comparisons of the braidings at `(B, D)` and `(A, D)` and one mate of an associativity cell. -/
def centralHexagonD (h : ∀ b, TwoHalfBraiding C (U.obj b))
    (u : ∀ b b', CentralBraidingCell Br U h b b') (A B D : Z) :
    C.tensorHom (𝟙 (U.obj A)) (U.χ.hom.app (B, D)) ≫ U.χ.hom.app (A, MZ.tensorObj B D) ≫
        U.map (MZ.tensorHom (𝟙 A) (Br.braiding.bApp B D)) ≫ U.map (MZ.assocInvApp A D B) ≫
        U.map (MZ.tensorHom (Br.braiding.bApp A D) (𝟙 B)) ≅
      C.assocInvApp (U.obj A) (U.obj B) (U.obj D) ≫
        tensorFamily (h A).app (h B).app (U.obj D) ≫
        C.assocInvApp (U.obj D) (U.obj A) (U.obj B) ≫
        C.tensorHom (U.χ.hom.app (D, A)) (𝟙 (U.obj B)) ≫
        U.χ.hom.app (MZ.tensorObj D A, B) :=
  whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso ((whiskerRightIso (C.tensorHomIso (U.mapId A).symm (Iso.refl
      (U.map (Br.braiding.bApp B D)))) (U.χ.hom.app (A, MZ.tensorObj D B)) ≪≫ tensorComparisonNat
      U.χ.hom (𝟙 A) (Br.braiding.bApp B D)).symm) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (C.tensorNat (Iso.refl (𝟙 (U.obj A) ≫ 𝟙 (U.obj A))) (u B D).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (TensorComparison.ωStar U.χ.hom U.ω A D B) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (C.tensorHomIso
      (Iso.refl (U.map (Br.braiding.bApp A D))) (U.mapId B).symm) (U.χ.hom.app (MZ.tensorObj D A,
      B)) ≪≫ tensorComparisonNat U.χ.hom (Br.braiding.bApp A D) (𝟙 B)).symm))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (C.tensorNat (u A D).symm (Iso.refl (𝟙
      (U.obj B) ≫ 𝟙 (U.obj B)))) _)) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((hexagonCell (h A).app (h B).app (U.obj D)).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _)

/-- Comparisons `u` of half-braidings of the objects `U b` with the braiding of `Z` **respect the
first hexagonators**: for all `A`, `B`, `D` the pasting of the image of the hexagonator of `Z`,
two associativity cells and `u` at `(A, B ⊗ D)` is the pasting of the monoidality cell of the
half-braiding of `U A`, one associativity cell and `u` at `(A, B)` and `(A, D)`. For a monoidal
homomorphism to the half-braided objects this is the first axiom of a braided monoidal homomorphism:
`FurtherProofs.EmergentFermions.CentreLaws.respectsFirstHexagon_iff`. The laws of the centre that
this theorem uses hold for every monoidal bicategory (`Supplements.centreLaws`).

See more: standard textbooks
Convention: this is the first axiom of a braided monoidal homomorphism into the Drinfeld centre, whose hexagonator there is the monoidality cell of the first half-braiding. -/
def RespectsFirstHexagon (h : ∀ b, TwoHalfBraiding C (U.obj b))
    (u : ∀ b b', CentralBraidingCell Br U h b b') : Prop :=
  ∀ A B D : Z, (centralHexagonA Br U h u A B D).hom = (centralHexagonB Br U h u A B D).hom

/-- Comparisons `u` and cells `s` over the tensor comparisons **respect the second
hexagonators**: for all `A`, `B`, `D` the pasting of the image of the hexagonator of `Z`, two
mates of associativity cells, `u` at `(A ⊗ B, D)` and `s` at `U D` is the pasting of the
hexagonator of the centre, one such mate and `u` at `(B, D)` and `(A, D)`. For a monoidal
homomorphism to the half-braided objects this is the second axiom of a braided monoidal
homomorphism: `FurtherProofs.EmergentFermions.CentreLaws.respectsSecondHexagon_iff`.

See more: standard textbooks
Convention: this is the second axiom of a braided monoidal homomorphism into the Drinfeld centre, whose hexagonator there is the composite half-braiding of a tensor product with its outer associators cancelled. -/
def RespectsSecondHexagon (h : ∀ b, TwoHalfBraiding C (U.obj b))
    (u : ∀ b b', CentralBraidingCell Br U h b b')
    (s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
      (h (MZ.tensorObj b b')).app (U.χ.hom.app (b, b'))) : Prop :=
  ∀ A B D : Z, (centralHexagonC Br U h u s A B D).hom = (centralHexagonD Br U h u A B D).hom

/-- A cell `t` over the unit comparison `ι` of `U`, cells `c` over the 1-morphisms `U f` and `s`
over the tensor comparisons **respect the unitors** when the unit cells `γ_b` and `δ_b` of `U` are
2-morphisms of the Drinfeld centre, for every `b`. With the other conditions on a central
homomorphism this describes the braided monoidal homomorphisms to the half-braided objects:
`Supplements.exists_centralHomomorphism_iff`.

See more: standard textbooks
Convention: these are the unit cells of a monoidal homomorphism into the Drinfeld centre, whose unitors are those of `C`, with the cells that are pasted from their naturality and the 2-unitors of `C`. -/
def RespectsUnitors (h : ∀ b, TwoHalfBraiding C (U.obj b))
    (c : ∀ {b b' : Z} (f : b ⟶ b'), CellOver C.toTensorAssociator (h b).app (h b').app (U.map f))
    (s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
      (h (MZ.tensorObj b b')).app (U.χ.hom.app (b, b')))
    (t : CellOver C.toTensorAssociator (unitBraid C).app (h MZ.tensorUnit.unit).app U.ι.hom) :
    Prop :=
  ∀ b, CellCompatible (leftUnitorCell C (h b).app)
      (compCell (tensorCell t (idCell (h b).app))
        (compCell (s MZ.tensorUnit.unit b) (c (MZ.tensorUnit.lApp b)))) (U.γ b).hom ∧
    CellCompatible (compCell (tensorCell (idCell (h b).app) t)
        (compCell (s b MZ.tensorUnit.unit) (c (MZ.tensorUnit.rApp b))))
      (rightUnitorCell C (h b).app) (U.δ b).hom

/-- Cells `c` over the 1-morphisms `U f` and `s` over the tensor comparisons **lift the unit** of
`U` when the unit comparison `ι` is a 1-morphism of the Drinfeld centre, from the unit object with
the half-braiding of its two unitors to the half-braided object `U 1`, and its cell respects the
unitors. The central homomorphisms are the braided monoidal homomorphisms to the half-braided
objects: `Supplements.exists_centralHomomorphism_iff`. There is only one such cell,
`HigherFusion.liftsUnit_iff_existsUnique`, and it exists as soon as `c` and `s` respect composites
and tensor products, `HigherFusion.LiftLaws.liftsUnit`.

See more: standard textbooks
Convention: this is the unit part of a monoidal homomorphism into the Drinfeld centre, whose unit is the unit object with the half-braiding along which the unitors lift: an object passes it through the left unitor and the inverse right unitor of `C`. -/
def LiftsUnit (h : ∀ b, TwoHalfBraiding C (U.obj b))
    (c : ∀ {b b' : Z} (f : b ⟶ b'), CellOver C.toTensorAssociator (h b).app (h b').app (U.map f))
    (s : ∀ b b', CellOver C.toTensorAssociator (tensorFamily (h b).app (h b').app)
      (h (MZ.tensorObj b b')).app (U.χ.hom.app (b, b'))) : Prop :=
  ∃ t : CellOver C.toTensorAssociator (unitBraid C).app (h MZ.tensorUnit.unit).app U.ι.hom,
    CellNatural (fun g => (unitBraid C).naturality g) (h MZ.tensorUnit.unit).squares t ∧
    CellMonoidal (unitMonoidality C) (h MZ.tensorUnit.unit).monoidality t ∧
    RespectsUnitors U h c s t

/-- A **central homomorphism** from a braided monoidal bicategory `Z` to a monoidal bicategory
`C`: a monoidal homomorphism `U : Z ⟶ C` that is lifted to the Drinfeld centre of `C` as a
braided monoidal homomorphism. These are the braided monoidal homomorphisms from `Z` to the
half-braided objects of `C`, by `Supplements.exists_centralHomomorphism_iff`.

So every `U b` has a half-braiding and every `U f` is a 1-morphism of the centre, functorially;
every `χ_{b,b'}` is a 1-morphism of the centre out of the composite half-braiding of the tensor
product, naturally and compatibly with the associativity cells; the unit comparison is a 1-morphism
of the centre, compatibly with the unit cells; and `h_b` at `U b'` is compared with the braiding of
`Z` by natural 2-morphisms `u_{b,b'}` of the centre, compatibly with the two hexagonators.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.13
Convention: the centre's tensor product has the composite half-braiding, its braiding is that of the first object at the second, its unit is the unit object with the half-braiding along which the unitors lift, made of the two unitors of `C`; the lift is recorded by its cells. -/
structure CentralHomomorphism (C : MonoidalBicategory M) extends MonoidalHomomorphism MZ C where
  /-- The half-braiding of `U b`. -/
  halfBraiding (b : Z) : TwoHalfBraiding C (obj b)
  /-- The cells that make `U f` a 1-morphism of the centre. -/
  cell {b b' : Z} (f : b ⟶ b') :
    CellOver C.toTensorAssociator (halfBraiding b).app (halfBraiding b').app (map f)
  /-- The cells over `U f` are natural. -/
  cell_natural {b b' : Z} (f : b ⟶ b') :
    CellNatural (halfBraiding b).squares (halfBraiding b').squares (cell f)
  /-- The cells over `U f` are monoidal. -/
  cell_monoidal {b b' : Z} (f : b ⟶ b') :
    CellMonoidal (halfBraiding b).monoidality (halfBraiding b').monoidality (cell f)
  /-- The image of a 2-morphism is a 2-morphism of the centre. -/
  cell_map₂ {b b' : Z} {f g : b ⟶ b'} (η : f ⟶ g) : CellCompatible (cell f) (cell g) (map₂ η)
  /-- The unit constraint of `U` is a 2-morphism of the centre. -/
  cell_id (b : Z) : CellCompatible (cell (𝟙 b)) (idCell (halfBraiding b).app) (mapId b).hom
  /-- The composition constraint of `U` is a 2-morphism of the centre. -/
  cell_comp {b b' b'' : Z} (f : b ⟶ b') (g : b' ⟶ b'') :
    CellCompatible (cell (f ≫ g)) (compCell (cell f) (cell g)) (mapComp f g).hom
  /-- The cells that make `χ` a 1-morphism of the centre. -/
  tensorLift (b b' : Z) : CellOver C.toTensorAssociator
    (tensorFamily (halfBraiding b).app (halfBraiding b').app)
    (halfBraiding (MZ.tensorObj b b')).app (χ.hom.app (b, b'))
  /-- The cells over `χ` are natural. -/
  tensorLift_natural (b b' : Z) : CellNatural
    (tensorFamilySquares (halfBraiding b).squares (halfBraiding b').squares)
    (halfBraiding (MZ.tensorObj b b')).squares (tensorLift b b')
  /-- The cells over `χ` are monoidal. -/
  tensorLift_monoidal (b b' : Z) : CellMonoidal
    (tensorMonoidality C.pentagonator (halfBraiding b).monoidality (halfBraiding b').monoidality)
    (halfBraiding (MZ.tensorObj b b')).monoidality (tensorLift b b')
  /-- The naturality cells of `χ` are 2-morphisms of the centre. -/
  tensorLift_square {b b' d d' : Z} (f : b ⟶ d) (g : b' ⟶ d') : CellCompatible
    (compCell (tensorCell (cell f) (cell g)) (tensorLift d d'))
    (compCell (tensorLift b b') (cell (MZ.tensorHom f g)))
    (tensorComparisonNat χ.hom f g).hom
  /-- The associativity cells are 2-morphisms of the centre. -/
  tensorLift_assoc (a b d : Z) : CellCompatible
    (compCell (tensorCell (tensorLift a b) (idCell (halfBraiding d).app))
      (compCell (tensorLift (MZ.tensorObj a b) d) (cell (MZ.assocApp a b d))))
    (compCell (associatorCell C.pentagonator (halfBraiding a).app (halfBraiding b).app
        (halfBraiding d).app)
      (compCell (tensorCell (idCell (halfBraiding a).app) (tensorLift b d))
        (tensorLift a (MZ.tensorObj b d))))
    (ω a b d).hom
  /-- The unit comparison is a 1-morphism of the centre, and its unit cells are 2-morphisms. -/
  liftsUnit : LiftsUnit toMonoidalHomomorphism halfBraiding cell tensorLift
  /-- The comparison `u` of the half-braidings with the braiding. -/
  u (b b' : Z) : CentralBraidingCell Br toMonoidalHomomorphism halfBraiding b b'
  /-- `u` is a modification. -/
  u_naturality {b b' d d' : Z} (f : b ⟶ d) (g : b' ⟶ d') :
    C.tensorHom (map f) (map g) ◁ (u d d').hom ≫
        (pasteNat (tensorComparisonNat χ.hom f g)
          (toPseudofunctor.mapSquare (Br.braiding.bNat f g))).hom =
      (pasteNat (crossSquare (halfBraiding b).squares (cell f) (map g))
          (tensorComparisonNat χ.hom g f)).hom ≫
        (u b b').hom ▷ map (MZ.tensorHom g f)
  /-- `u` is a 2-morphism of the centre. -/
  u_comm (b b' : Z) : CellCompatible
    (compCell (braidingCell (halfBraiding b).squares (halfBraiding b).monoidality
      (halfBraiding b').app) (tensorLift b' b))
    (compCell (tensorLift b b') (cell (Br.braiding.bApp b b')))
    (u b b').hom
  /-- `u` carries the monoidality of the half-braidings to the first hexagonator. -/
  hexagon₁ : RespectsFirstHexagon Br toMonoidalHomomorphism halfBraiding u
  /-- `u` carries the hexagonator of the centre to the second hexagonator. -/
  hexagon₂ : RespectsSecondHexagon Br toMonoidalHomomorphism halfBraiding u tensorLift

namespace CentralHomomorphism

variable {Br} (K : CentralHomomorphism Br C)

/-- The lift of `U` on the category of 1-morphisms from `b` to `b'`, with values in the
1-morphisms of the centre between the two half-braided objects. -/
def lift (b b' : Z) : (b ⟶ b') ⥤ TwoHalfBraiding.Hom (K.halfBraiding b) (K.halfBraiding b') where
  obj f := ⟨K.map f, K.cell f, K.cell_natural f, K.cell_monoidal f⟩
  map η := ⟨K.map₂ η, K.cell_map₂ η⟩
  map_id f := Subtype.ext (K.map₂_id f)
  map_comp η θ := Subtype.ext (K.map₂_comp η θ)

/-- A central homomorphism `Z ⟶ C` exhibits `Z` as a **Drinfeld centre** of `C` when its lift is
a biequivalence onto the half-braided objects of `C`: every half-braided object is equivalent to
the lift of some object of `Z`, and the lift is an equivalence on each category of 1-morphisms.

The half-braided objects form a braided monoidal bicategory `Z(C)` themselves: a tensor product
carries the composite half-braiding, and the braiding of `(a, h)` with `(c, k)` is `h_c`
(`Supplements.centreLaws_braiding`). It is a Drinfeld centre of `C` in the sense defined here
(`Supplements.exists_isDrinfeldCentre`), and what is braided monoidally equivalent to it is one
and nothing else (`Supplements.exists_isDrinfeldCentre_iff`).

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.13
Convention: the centre is characterised up to braided monoidal equivalence, and a 1-morphism of the centre over an equivalence of `C` counts as an equivalence, its inverse being the mate. -/
structure IsDrinfeldCentre : Prop where
  /-- Every half-braided object is equivalent to the lift of an object of `Z`. -/
  exists_equivalence (a : M) (h : TwoHalfBraiding C a) :
    ∃ (b : Z) (f : TwoHalfBraiding.Hom (K.halfBraiding b) h)
      (e : Bicategory.Equivalence (K.obj b) a), e.hom = f.hom
  /-- The lift is an equivalence on each category of 1-morphisms. -/
  isEquivalence_lift (b b' : Z) : (K.lift b b').IsEquivalence

end CentralHomomorphism

variable (k : Type*) [Field k] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- A linear braided monoidal bicategory `Z` is **the Drinfeld centre** of a linear monoidal
bicategory `C` when some central homomorphism `Z ⟶ C` that is linear on 2-morphisms exhibits it
as one. These are the `Z` that are linearly braided monoidally equivalent to the braided monoidal
bicategory of half-braided objects of `C` (`Supplements.isLinearDrinfeldCentre_iff`). In both, the
compositions and the tensor product of 2-morphisms are bilinear.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.13
Convention: `Z(C)` is known only up to braided monoidal equivalence, so being equivalent to it is what is defined; a homomorphism is linear when it is linear on 2-morphisms. -/
def IsLinearDrinfeldCentre (C : MonoidalBicategory M) : Prop :=
  MZ.IsLinear k ∧ C.IsLinear k ∧
    ∃ K : CentralHomomorphism Br C, K.IsDrinfeldCentre ∧ K.toPseudofunctor.IsLinear k

end HigherFusion

end
