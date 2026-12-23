import Canon.ClassicalLanglands.DModule.ExternalProduct
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionMap

/-!
# Comparisons of inverse images and external products

The inverse image in degree zero `f^* M` of a D-module receives the sections `1 ⊗ m`.  The
comparisons of inverse images along composites, of external products with inverse images, and of
the two bracketings of external products are the maps fixed by their values on such sections.

## Main definitions

* `LanglandsSatake.IsPullbackComposition`: `h^* M ⟶ f^* g^* M` for `h = f ≫ g`.
* `LanglandsSatake.IsPairingPullback`: `F^* (M ⊠ N) ⟶ M' ⊠ N'`.
* `LanglandsSatake.IsPairingAssociator`: `F^* (M ⊠ (N ⊠ L)) ⟶ (M ⊠ N) ⊠ L`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}

/-- The inverse image of D-modules in degree zero, `M ↦ D_{X→Y} ⊗ f⁻¹ M`. -/
abbrev modulePullback (f : X ⟶ Y) : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (transferBimodule f).sheafTensorOnSheaves

/-- A map `h^* M ⟶ f^* g^* M`, for `h = f ≫ g`, is the comparison of inverse images when it
takes each section `1 ⊗ m` to `1 ⊗ (1 ⊗ m)`. -/
def IsPullbackComposition {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (_hfg : f ≫ g = h)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (γ : transferPullback h M ⟶ transferPullback f (transferPullback g M)) : Prop :=
  ∀ (W : X.left.Opens) (V : Z.left.Opens) (m : DSections M V) (hW : W ≤ h.left ⁻¹ᵁ V)
    (hW' : W ≤ f.left ⁻¹ᵁ (g.left ⁻¹ᵁ V)),
    (γ.val.app (.op W)).hom (transferUnitOn h M hW m) =
      transferUnitOn f (transferPullback g M) hW' (transferUnitOn g M le_rfl m)

variable {X' Y' Z' : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y} {p' : Z' ⟶ X'}
  {q' : Z' ⟶ Y'} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {M' : SheafOfModules.{u} (differentialOperatorSheaf X')}
  {N' : SheafOfModules.{u} (differentialOperatorSheaf Y')}
  {E' : SheafOfModules.{u} (differentialOperatorSheaf Z')}

/-- A map `F^* E ⟶ E'` is the comparison of two pairings over `F`, given maps `u` and `v` of the
sections of the factors over `a` and `b`, when it takes `1 ⊗ φ(m, n)` to `φ'(u m, v n)`. -/
def IsPairingPullback (F : Z' ⟶ Z) {a : X' ⟶ X} {b : Y' ⟶ Y}
    (φ : DModulePairing p q M N E) (φ' : DModulePairing p' q' M' N' E')
    (u : ∀ U : X.left.Opens, DSections M U →+ DSections M' (a.left ⁻¹ᵁ U))
    (v : ∀ V : Y.left.Opens, DSections N V →+ DSections N' (b.left ⁻¹ᵁ V))
    (θ : transferPullback F E ⟶ E') : Prop :=
  ∀ (W : Z'.left.Opens) (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U)
    (n : DSections N V) (hW : W ≤ F.left ⁻¹ᵁ (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V))
    (hW' : W ≤ p'.left ⁻¹ᵁ (a.left ⁻¹ᵁ U) ⊓ q'.left ⁻¹ᵁ (b.left ⁻¹ᵁ V)),
    (θ.val.app (.op W)).hom (transferUnitOn F E hW (φ.app U V m n)) =
      restrictDSection E' hW'
        (φ'.app (a.left ⁻¹ᵁ U) (b.left ⁻¹ᵁ V) (u U m) (v V n))

variable {A B C P Q R L : Over (Spec (CommRingCat.of k))}
  {pA : P ⟶ A} {pB : P ⟶ B} {qP : R ⟶ P} {qC : R ⟶ C} {rB : Q ⟶ B} {rC : Q ⟶ C}
  {sA : L ⟶ A} {sQ : L ⟶ Q}
  {MA : SheafOfModules.{u} (differentialOperatorSheaf A)}
  {MB : SheafOfModules.{u} (differentialOperatorSheaf B)}
  {MC : SheafOfModules.{u} (differentialOperatorSheaf C)}
  {EP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {ER : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {EQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {EL : SheafOfModules.{u} (differentialOperatorSheaf L)}

/-- A map `F^* (M ⊠ (N ⊠ L)) ⟶ (M ⊠ N) ⊠ L` is the **associator of external products** when it
takes `1 ⊗ (m ⊠ (n ⊠ l))` to `(m ⊠ n) ⊠ l` for all sections of the three factors, on the opens
where both are defined.  The products are given by pairings of sections.

See more: standard notion (the associativity isomorphism of external tensor products, m ⊠ (n ⊠ l) ↦ (m ⊠ n) ⊠ l)
Convention: external products enter as pairings of sections and inverse images in degree zero, with F in the place of the associativity of the products of spaces; the map is only required to have these values, which fix it when such sections generate. -/
def IsPairingAssociator (F : R ⟶ L) (φ : DModulePairing pA pB MA MB EP)
    (ψ : DModulePairing qP qC EP MC ER) (φ' : DModulePairing rB rC MB MC EQ)
    (ψ' : DModulePairing sA sQ MA EQ EL) (θ : transferPullback F EL ⟶ ER) : Prop :=
  ∀ (W : R.left.Opens) (U : A.left.Opens) (V : B.left.Opens) (V' : C.left.Opens)
    (m : DSections MA U) (n : DSections MB V) (l : DSections MC V')
    (hW : W ≤ F.left ⁻¹ᵁ (sA.left ⁻¹ᵁ U ⊓ sQ.left ⁻¹ᵁ (rB.left ⁻¹ᵁ V ⊓ rC.left ⁻¹ᵁ V')))
    (hW' : W ≤ qP.left ⁻¹ᵁ (pA.left ⁻¹ᵁ U ⊓ pB.left ⁻¹ᵁ V) ⊓ qC.left ⁻¹ᵁ V'),
    (θ.val.app (.op W)).hom
        (transferUnitOn F EL hW (ψ'.app U _ m (φ'.app V V' n l))) =
      restrictDSection ER hW' (ψ.app _ V' (φ.app U V m n) l)

end LanglandsSatake

end
