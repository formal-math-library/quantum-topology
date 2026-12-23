import Canon.AlgebraicTopology.Spectrum.Symmetric.StableHomotopyCategory
import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
import Canon.Topology.PointedTop
import Mathlib.Algebra.Ring.NegOnePow


open CategoryTheory MonoidalCategory

universe w v v' u u'

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (L : C ⥤ D)

abbrev sphereObj (n : ℤ) : D := L.obj (S.gradedSphere n)

abbrev gradedHom (n : ℤ) (X Y : D) : Type v' := S.sphereObj L n ⊗ X ⟶ Y

variable [L.IsLocalization S.stableEquivalence]

noncomputable def shcFundamentalClass (n : ℤ) : (S.trueHomotopyLift L n).obj (S.sphereObj L n) :=
  (Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy n)
    (S.trueHomotopyLift L n)).inv.app _ (S.gradedFundamentalClass n)

noncomputable def evalSHC (n : ℤ) {Y : D} (f : S.sphereObj L n ⟶ Y) :
    (S.trueHomotopyLift L n).obj Y :=
  (S.trueHomotopyLift L n).map f (S.shcFundamentalClass L n)

end SymmetricSpectrum.HomotopySetting

namespace SymmetricSpectrum

open HomotopySetting

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

structure SpherePairingData (S : HomotopySetting.{w} C) (L : C ⥤ D)
    [L.IsLocalization S.stableEquivalence] where
  smash : C ⥤ C ⥤ C
  smashLeftUnit : smash.obj S.sphere ≅ 𝟭 C
  smashRightUnit : smash.flip.obj S.sphere ≅ 𝟭 C
  smashAssoc : bifunctorComp₁₂ smash smash ≅ bifunctorComp₂₃ smash smash
  pairing (k l : ℤ) (X Y : C) : (S.trueHomotopy k).obj X →+ (S.trueHomotopy l).obj Y →+
    (S.trueHomotopy (k + l)).obj ((smash.obj X).obj Y)
  pairing_map_left (k l : ℤ) {X X' : C} (f : X ⟶ X') (Y : C) (x : (S.trueHomotopy k).obj X)
      (y : (S.trueHomotopy l).obj Y) :
    pairing k l X' Y ((S.trueHomotopy k).map f x) y =
      (S.trueHomotopy (k + l)).map ((smash.map f).app Y) (pairing k l X Y x y)
  pairing_map_right (k l : ℤ) (X : C) {Y Y' : C} (g : Y ⟶ Y') (x : (S.trueHomotopy k).obj X)
      (y : (S.trueHomotopy l).obj Y) :
    pairing k l X Y' x ((S.trueHomotopy l).map g y) =
      (S.trueHomotopy (k + l)).map ((smash.obj X).map g) (pairing k l X Y x y)
  pairing_unit_left (l : ℤ) (Y : C) (y : (S.trueHomotopy l).obj Y) :
    (S.trueHomotopy (0 + l)).map (smashLeftUnit.hom.app Y)
        (pairing 0 l S.sphere Y (S.gradedFundamentalClass 0) y) =
      (eqToHom (by rw [zero_add]) : (S.trueHomotopy l).obj Y ⟶ (S.trueHomotopy (0 + l)).obj Y) y
  pairing_unit_right (k : ℤ) (X : C) (x : (S.trueHomotopy k).obj X) :
    (S.trueHomotopy (k + 0)).map (smashRightUnit.hom.app X)
        (pairing k 0 X S.sphere x (S.gradedFundamentalClass 0)) =
      (eqToHom (by rw [add_zero]) : (S.trueHomotopy k).obj X ⟶ (S.trueHomotopy (k + 0)).obj X) x
  pairing_assoc (k l m : ℤ) (X Y Z : C) (x : (S.trueHomotopy k).obj X)
      (y : (S.trueHomotopy l).obj Y) (z : (S.trueHomotopy m).obj Z) :
    (S.trueHomotopy (k + l + m)).map (((smashAssoc.hom.app X).app Y).app Z)
        (pairing (k + l) m ((smash.obj X).obj Y) Z (pairing k l X Y x y) z) =
      (eqToHom (by rw [add_assoc]) :
        (S.trueHomotopy (k + (l + m))).obj ((smash.obj X).obj ((smash.obj Y).obj Z)) ⟶
          (S.trueHomotopy (k + l + m)).obj ((smash.obj X).obj ((smash.obj Y).obj Z)))
        (pairing k (l + m) X ((smash.obj Y).obj Z) x (pairing l m Y Z y z))
  unitIso : L.obj S.sphere ≅ 𝟙_ D
  smashComparison : L ⋙ curriedTensor D ⋙ (Functor.whiskeringLeft C D D).obj L ⟶
    smash ⋙ (Functor.whiskeringRight C C D).obj L
  smashComparison_unit_left (Y : C) :
    (unitIso.inv ▷ L.obj Y) ≫ (smashComparison.app S.sphere).app Y ≫
      L.map (smashLeftUnit.hom.app Y) = (λ_ (L.obj Y)).hom
  smashComparison_unit_right (X : C) :
    (L.obj X ◁ unitIso.inv) ≫ (smashComparison.app X).app S.sphere ≫
      L.map (smashRightUnit.hom.app X) = (ρ_ (L.obj X)).hom
  smashComparison_assoc (X Y Z : C) :
    ((smashComparison.app X).app Y ▷ L.obj Z) ≫
        (smashComparison.app ((smash.obj X).obj Y)).app Z ≫
          L.map (((smashAssoc.hom.app X).app Y).app Z) =
      (α_ (L.obj X) (L.obj Y) (L.obj Z)).hom ≫ (L.obj X ◁ (smashComparison.app Y).app Z) ≫
        (smashComparison.app X).app ((smash.obj Y).obj Z)
  flatIso (m n : ℤ) : L.obj ((smash.obj (S.gradedSphere m)).obj (S.gradedSphere n)) ≅
    S.sphereObj L m ⊗ S.sphereObj L n
  flatIso_inv (m n : ℤ) :
    (flatIso m n).inv = (smashComparison.app (S.gradedSphere m)).app (S.gradedSphere n)
  represents (n : ℤ) (Y : D) : Function.Bijective (S.evalSHC L n (Y := Y))
  represents_pairing (m n : ℤ) (Y : D) :
    Function.Bijective (fun f : L.obj ((smash.obj (S.gradedSphere m)).obj (S.gradedSphere n)) ⟶ Y =>
      (S.trueHomotopyLift L (m + n)).map f
        ((Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy (m + n))
          (S.trueHomotopyLift L (m + n))).inv.app _
            (pairing m n _ _ (S.gradedFundamentalClass m) (S.gradedFundamentalClass n))))

structure SymmetricSpherePairingData (S : HomotopySetting.{w} C) (L : C ⥤ D)
    [L.IsLocalization S.stableEquivalence] [SymmetricCategory D] extends SpherePairingData S L where
  smashTwist : smash ≅ smash.flip
  pairing_comm (k l : ℤ) (X Y : C) (x : (S.trueHomotopy k).obj X)
      (y : (S.trueHomotopy l).obj Y) :
    pairing k l X Y x y = ((k * l).negOnePow : ℤ) •
      (eqToHom (by rw [add_comm]) : (S.trueHomotopy (l + k)).obj ((smash.obj X).obj Y) ⟶
          (S.trueHomotopy (k + l)).obj ((smash.obj X).obj Y))
        ((S.trueHomotopy (l + k)).map ((smashTwist.hom.app Y).app X) (pairing l k Y X y x))
  smashComparison_braiding (X Y : C) :
    (β_ (L.obj X) (L.obj Y)).hom ≫ (smashComparison.app Y).app X =
      (smashComparison.app X).app Y ≫ L.map ((smashTwist.hom.app X).app Y)

namespace SpherePairingData

variable {S : HomotopySetting.{w} C} {L : C ⥤ D} [L.IsLocalization S.stableEquivalence]
  [SymmetricCategory D] (P : SpherePairingData S L)

noncomputable def evalEquiv (n : ℤ) (Y : D) :
    (S.sphereObj L n ⟶ Y) ≃ (S.trueHomotopyLift L n).obj Y :=
  Equiv.ofBijective _ (P.represents n Y)

noncomputable def fundamentalProduct (m n : ℤ) :
    (S.trueHomotopyLift L (m + n)).obj (S.sphereObj L m ⊗ S.sphereObj L n) :=
  (S.trueHomotopyLift L (m + n)).map (P.flatIso m n).hom
    ((Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy (m + n))
      (S.trueHomotopyLift L (m + n))).inv.app _
        (P.pairing m n _ _ (S.gradedFundamentalClass m) (S.gradedFundamentalClass n)))

noncomputable def spherePairing (m n : ℤ) :
    S.sphereObj L (m + n) ⟶ S.sphereObj L m ⊗ S.sphereObj L n :=
  (P.evalEquiv (m + n) _).symm (P.fundamentalProduct m n)

noncomputable def gradedComp {m n : ℤ} {X Y Z : D} (f : S.gradedHom L m Y Z)
    (g : S.gradedHom L n X Y) : S.gradedHom L (m + n) X Z :=
  (P.spherePairing m n ▷ X) ≫ (α_ _ _ _).hom ≫ (S.sphereObj L m ◁ g) ≫ f

noncomputable def derivedPairing {n n' : ℤ} {Y Y' : D} (x : (S.trueHomotopyLift L n).obj Y)
    (y : (S.trueHomotopyLift L n').obj Y') : (S.trueHomotopyLift L (n + n')).obj (Y ⊗ Y') :=
  S.evalSHC L (n + n')
    (P.spherePairing n n' ≫ ((P.evalEquiv n Y).symm x ⊗ₘ (P.evalEquiv n' Y').symm y))

noncomputable def gradedAction {n m : ℤ} {X Y : D} (g : S.gradedHom L n X Y)
    (x : (S.trueHomotopyLift L m).obj X) : (S.trueHomotopyLift L (n + m)).obj Y :=
  (S.trueHomotopyLift L (n + m)).map g (P.derivedPairing (S.shcFundamentalClass L n) x)

variable {susp : D ⥤ D} (e : susp ≅ tensorLeft (S.sphereObj L 1))

noncomputable def gradingShiftIso [∀ m k, IsIso (P.spherePairing m k)] (n : ℤ) (X : D) :
    S.sphereObj L n ⊗ susp.obj X ≅ S.sphereObj L (n + 1) ⊗ X :=
  whiskerLeftIso _ (e.app X) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (asIso (P.spherePairing n 1)).symm X

noncomputable def gradedHomSuspSource [∀ m k, IsIso (P.spherePairing m k)] (n : ℤ) {X Y : D}
    (g : S.gradedHom L (n + 1) X Y) : S.gradedHom L n (susp.obj X) Y :=
  (P.gradingShiftIso e n X).hom ≫ g

noncomputable def gradedHomSuspTarget {n : ℤ} {X Y : D} (g : S.gradedHom L n X Y) :
    S.gradedHom L (1 + n) X (susp.obj Y) :=
  (P.spherePairing 1 n ▷ X) ≫ (α_ _ _ _).hom ≫ e.inv.app (S.sphereObj L n ⊗ X) ≫ susp.map g

end SpherePairingData

namespace SymmetricSpherePairingData

variable {S : HomotopySetting.{w} C} {L : C ⥤ D} [L.IsLocalization S.stableEquivalence]
  [SymmetricCategory D] (P : SymmetricSpherePairingData S L)

noncomputable def gradedSmash {n n' : ℤ} {X Y X' Y' : D} (g : S.gradedHom L n X Y)
    (g' : S.gradedHom L n' X' Y') : S.gradedHom L (n + n') (X ⊗ X') (Y ⊗ Y') :=
  (P.spherePairing n n' ▷ (X ⊗ X')) ≫ tensorμ _ _ _ _ ≫ (g ⊗ₘ g')

end SymmetricSpherePairingData

end SymmetricSpectrum

def PointedTop.smashProduct (K L : PointedTop.{u}) : PointedTop.{u} :=
  ⟨SmashProduct K.base L.base, SmashProduct.base K.base L.base⟩

def PointedTop.smashMap {K K' L L' : PointedTop.{u}} (f : K ⟶ K') (g : L ⟶ L') :
    K.smashProduct L ⟶ K'.smashProduct L' :=
  ⟨⟨Quot.lift (fun p : K × L => SmashProduct.mk K'.base L'.base (f.1 p.1) (g.1 p.2))
      (fun p q h => Quot.sound
        ⟨h.1.imp (fun e => by rw [e]; exact f.2) (fun e => by rw [e]; exact g.2),
          h.2.imp (fun e => by rw [e]; exact f.2) (fun e => by rw [e]; exact g.2)⟩),
    continuous_quot_lift _ (continuous_quot_mk.comp
      ((f.1.continuous.comp continuous_fst).prodMk (g.1.continuous.comp continuous_snd)))⟩,
    show SmashProduct.mk _ _ (f.1 K.base) (g.1 L.base) = SmashProduct.mk _ _ K'.base L'.base by
      rw [f.2, g.2]⟩

def PointedTop.smashTwist (K L : PointedTop.{u}) : K.smashProduct L ⟶ L.smashProduct K :=
  ⟨⟨Quot.lift (fun p : K × L => SmashProduct.mk L.base K.base p.2 p.1)
      (fun _ _ h => Quot.sound ⟨h.1.symm, h.2.symm⟩),
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_snd.prodMk continuous_fst))⟩,
    rfl⟩
