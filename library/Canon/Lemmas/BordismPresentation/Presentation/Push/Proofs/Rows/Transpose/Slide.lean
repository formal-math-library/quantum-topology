/-
Components exchanged as closed 1-cells of the unit object.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Component
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.LoopPairs
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.ScalarSlide

/-!
# Components slide as scalars

The cup, the pairs and the cap of a component pass every 1-cell behind them, and together they are
a scalar, so on the unit object they pass by the braiding of endomorphisms of the unit.  As the
scan of a component is natural behind it, one component passes another as their surfaces are
exchanged.

## Main definitions

* `Push.componentOn`, `Push.componentSlide`: a component on slots and its passage.
* `Push.twoScans`: two components scanned one after the other.

## Main results

* `Push.componentSlide_natural`, `Push.componentSlide_comp`.
* `Push.twoScans_braiding`: the passage of two components is the braiding of their surfaces.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.BicatSquare
open Canon.SymmetricMonoidalBicategoryData (tensorHom tensorIso tensorId compTensorRight
  elbowExchangeSquare leftUnitorNat)
open BordismPresentation.MappingClass (surface)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q r s : ℕ}

/-- A component on slots: a cup, the pairs of the new colour, and the cap. -/
abbrev componentOn (q g : ℕ) : Forest.slots D.obj q ⟶ Forest.slots D.obj q :=
  Forest.cupHead D.unit (Forest.slots D.obj q) ≫ pairsRun D (loops q g) ≫
    Forest.capHead D.counit (Forest.slots D.obj q)

/-- The pairs of a new colour pass a 1-cell behind them. -/
def loopsSlide (h : Forest.slots D.obj q ⟶ Forest.slots D.obj r) : (g : ℕ) →
    BicatSquare (pairsRun D (loops q g)) (pairsRun D (loops r g)) (tensorHom (𝟙 D.obj) h)
      (tensorHom (𝟙 D.obj) h)
  | 0 => BicatSquare.id _
  | g + 1 => BicatSquare.paste
      (Forest.pairSquare (D.unit ≫ D.comul) (c := (0 : Fin (q + 1))) (d := 0)
        (c' := (0 : Fin (r + 1))) (d' := 0) (Forest.pantsHeadNat D.mul h)
        (Forest.pantsHeadNat D.mul h))
      (loopsSlide h g)

/-- A component passes a 1-cell behind it. -/
def componentSlide (h : Forest.slots D.obj q ⟶ Forest.slots D.obj r) (g : ℕ) :
    BicatSquare (componentOn D q g) (componentOn D r g) h h :=
  BicatSquare.paste (Forest.cupHeadNat D.unit h)
    (BicatSquare.paste (loopsSlide D h g) (Forest.capHeadNat D.counit h))

/-- The 1-cell on the first factor of a row of tori. -/
def torusRun : ℕ → (D.obj ⟶ D.obj)
  | 0 => 𝟙 _
  | g + 1 => Forest.torusOf D.mul (D.unit ≫ D.comul) ≫ torusRun g

/-- The pairs of the newest colour as that 1-cell. -/
def loopsHead (q : ℕ) : (g : ℕ) →
    (pairsRun D (loops q g) ≅ tensorHom (torusRun D g) (𝟙 (Forest.slots D.obj q)))
  | 0 => (tensorId _ _).symm
  | g + 1 => whiskerRightIso (Forest.headPair D.mul D.assoc _ q) _ ≪≫
      whiskerLeftIso _ (loopsHead q g) ≪≫ compTensorRight _ _ _

/-- The endomorphism of the unit whose scalar a component is. -/
abbrev componentScalar (g : ℕ) : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit :=
  (D.unit ≫ torusRun D g) ≫ D.counit

/-- A component is a scalar. -/
def componentScalarIso (q g : ℕ) :
    componentOn D q g ≅ ScalarSlide.scalar (componentScalar D g) (Forest.slots D.obj q) :=
  whiskerLeftIso _ (whiskerRightIso (loopsHead D q g) _) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorRight _ _ _) _ ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorRight _ _ _) _)

variable {D}

/-- The pairs of a new colour pass as their 1-cell. -/
theorem isCompatible_loopsHead (h : Forest.slots D.obj q ⟶ Forest.slots D.obj r) : ∀ g : ℕ,
    IsCompatible (loopsSlide D h g) (elbowExchangeSquare (torusRun D g) h) (loopsHead D q g)
      (loopsHead D r g)
  | 0 => (Forest.isCompatible_elbowId h).symm
  | g + 1 =>
    ((Forest.isCompatible_headPair D.assoc _ h).pasteRight _).trans
      (((isCompatible_loopsHead h g).pasteLeft _).trans (Forest.isCompatible_elbowComp _ _ h))

/-- A component passes as a scalar. -/
theorem isCompatible_componentScalarIso (h : Forest.slots D.obj q ⟶ Forest.slots D.obj r)
    (g : ℕ) :
    IsCompatible (componentSlide D h g) (ScalarSlide.scalarSlide (componentScalar D g) h)
      (componentScalarIso D q g) (componentScalarIso D r g) := by
  have e : (Canon.SymmetricMonoidalBicategoryData.interchange (componentScalar D g) h).symm =
      elbowExchangeSquare (componentScalar D g) h :=
    (tensor_idSides_id _ _).symm
  dsimp only [ScalarSlide.scalarSlide, ScalarSlide.slide, ScalarSlide.pull]
  erw [e]
  exact (((isCompatible_loopsHead h g).pasteRight (Forest.capHeadNat D.counit h)).pasteLeft
      (Forest.cupHeadNat D.unit h)).trans ((isCompatible_paste_assoc _ _ _).trans
    (((isCompatible_paste_assoc _ _ _).symm.trans
      (((Forest.isCompatible_elbowComp D.unit (torusRun D g) h).pasteRight _).trans
        ((isCompatible_paste_assoc _ _ _).symm.trans
          ((Forest.isCompatible_elbowComp (D.unit ≫ torusRun D g) D.counit h).pasteRight
            (leftUnitorNat h))))).pasteLeft (leftUnitorNat h).mate))

/-- Squares with the same ends which are compatible with one square along the same cells agree. -/
theorem squares_eq_of_isCompatible {B : Type*} [Bicategory B] {x y x' y' : B} {u u₁ : x ⟶ y}
    {v v₁ : x' ⟶ y'} {f : x ⟶ x'} {g : y ⟶ y'} {σ τ : BicatSquare u v f g}
    {ρ : BicatSquare u₁ v₁ f g} {p : u ≅ u₁} {p' : v ≅ v₁} (h : IsCompatible σ ρ p p')
    (h' : IsCompatible τ ρ p p') : σ = τ :=
  Iso.ext ((cancel_mono (p.hom ▷ g)).1 (Eq.trans (Eq.symm h) h'))

/-- The passage of a component along a composite. -/
theorem componentSlide_comp (F : Forest.slots D.obj q ⟶ Forest.slots D.obj r)
    (G : Forest.slots D.obj r ⟶ Forest.slots D.obj s) (g : ℕ) :
    componentSlide D (F ≫ G) g =
      BicatSquare.comp (componentSlide D F g) (componentSlide D G g) := by
  refine squares_eq_of_isCompatible (isCompatible_componentScalarIso (F ≫ G) g) ?_
  rw [ScalarSlide.scalarSlide_comp]
  exact (isCompatible_componentScalarIso F g).comp (isCompatible_componentScalarIso G g)

/-- The passage of a component is natural in the 1-cell passed. -/
theorem componentSlide_natural {F G : Forest.slots D.obj q ⟶ Forest.slots D.obj r} (η : F ⟶ G)
    (g : ℕ) : IsNatural (componentSlide D F g) (componentSlide D G g) η η := by
  have hF := isCompatible_componentScalarIso F g
  have hG := isCompatible_componentScalarIso G g
  have hn : IsNatural (ScalarSlide.scalarSlide (componentScalar D g) F)
      (ScalarSlide.scalarSlide (componentScalar D g) G) η η :=
    ScalarSlide.isNatural_slide _
      (Canon.SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural η)
  simp only [IsCompatible, IsNatural] at hF hG hn ⊢
  rw [← cancel_mono ((componentScalarIso D q g).hom ▷ G), Category.assoc, Category.assoc, ← hG,
    ← whisker_exchange_assoc, hn, reassoc_of% hF, whisker_exchange]

variable (h : D.RigidityLaw)

/-- Two components scanned one after the other. -/
def twoScans (q a b : ℕ) :
    Forest.addAll D.unit q ≫ componentOn D q a ≫ componentOn D q b ≅
      (surface D a ≫ surface D b) ≫ Forest.addAll D.unit q :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (componentScan.{w, v, u₁, u} D h q a) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (componentScan.{w, v, u₁, u} D h q b) ≪≫ (α_ _ _ _).symm

/-- A component on no slots is its surface. -/
abbrev componentZero (g : ℕ) : componentOn D 0 g ≅ surface D g :=
  (λ_ _).symm ≪≫ componentScan.{w, v, u₁, u} D h 0 g ≪≫ ρ_ _

/-- The slots added as a map of no colours. -/
def addMap (q : ℕ) : ColourMap D 0 q where
  toFun c := c.elim0
  hom := Forest.addAll D.unit q
  carries c := c.elim0

/-- The pairs behind a map pass it as they pass its 1-cell. -/
theorem loopsSquare_eq (F : ColourMap D q r) : ∀ g : ℕ,
    loopsSquare F g = loopsSlide D F.hom g
  | 0 => rfl
  | g + 1 => by
    rw [loopsSquare, loopsSlide, ← loopsSquare_eq F g, ColourMap.pairNat, pairPass_eq]
    rfl

/-- A cell which commutes with a square along an added 1-cell is that square and the cell on the
source. -/
theorem eq_comp_of_isCompatible {B : Type*} [Bicategory B] {o X : B} {A : o ⟶ X} {E : X ⟶ X}
    {E₀ S : o ⟶ o} (C : BicatSquare E₀ E A A) (K₀ : 𝟙 o ≫ E₀ ≅ S ≫ 𝟙 o) (K : A ≫ E ≅ S ≫ A)
    (hK : IsCompatible (BicatSquare.paste (λ_ A ≪≫ (λ_ A).symm) C)
      (BicatSquare.paste (idSides S) (λ_ A ≪≫ (λ_ A).symm)) K₀ K) :
    K = C ≪≫ whiskerRightIso ((λ_ E₀).symm ≪≫ K₀ ≪≫ ρ_ S) A := by
  simp only [IsCompatible] at hK
  ext
  dsimp [BicatSquare.paste, BicatSquare.idSides, whiskerLeftIso, whiskerRightIso] at hK ⊢
  calc K.hom = 𝟙 _ ⊗≫ (𝟙 o ◁ K.hom ≫ (α_ _ _ _).inv ≫
        ((λ_ S).hom ≫ (ρ_ S).inv) ▷ A ≫ (α_ _ _ _).hom ≫
          S ◁ ((λ_ A).hom ≫ (λ_ A).inv) ≫ (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hK]; bicategory

/-- A component is scanned past the colours added. -/
theorem componentScan_eq (q g : ℕ) :
    componentScan.{w, v, u₁, u} D h q g =
      componentSlide D (q := 0) (Forest.addAll D.unit q) g ≪≫
        whiskerRightIso (componentZero.{w, v, u₁, u} h g) _ := by
  have k := isCompatible_componentScan.{w, v, u₁, u} (addMap (D := D) q) (λ_ _) h g
  rw [loopsSquare_eq] at k
  exact eq_comp_of_isCompatible (componentSlide D (q := 0) (Forest.addAll D.unit q) g)
    (componentScan.{w, v, u₁, u} D h 0 g) (componentScan.{w, v, u₁, u} D h q g) k

/-- At the unit a component passes by the braiding of its surface. -/
theorem isCompatible_componentZero (g : ℕ)
    (x : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit) :
    IsCompatible (componentSlide D (q := 0) (r := 0) x g)
      (Canon.SymmetricMonoidalBicategory.endUnitBraiding x (surface D g))
      (componentZero.{w, v, u₁, u} h g) (componentZero.{w, v, u₁, u} h g) := by
  have k := (isCompatible_componentScalarIso (q := 0) (r := 0) x g).trans
    (ScalarSlide.isCompatible_scalarSlide_unit (componentScalar D g) x)
  let φ := (componentScalarIso D 0 g ≪≫ ScalarSlide.scalarUnit (componentScalar D g)).symm ≪≫
    componentZero.{w, v, u₁, u} h g
  have hn : IsCompatible (Canon.SymmetricMonoidalBicategory.endUnitBraiding x _)
      (Canon.SymmetricMonoidalBicategory.endUnitBraiding x (surface D g)) φ φ :=
    Canon.SymmetricMonoidalBicategory.endUnitBraiding_naturality_right x φ.hom
  convert k.trans hn using 1 <;> simp [φ]

/-- Two passages and a scan compose to a braiding of the surfaces. -/
theorem twoScans_step {B : Type*} [Bicategory B] {o X : B} {A : o ⟶ X} {ea eb : X ⟶ X}
    {e₀ sa sb : o ⟶ o} (θ : A ≫ ea ≅ sa ≫ A) (σA : BicatSquare e₀ eb A A)
    (σE : BicatSquare eb eb ea ea) (σS : BicatSquare e₀ e₀ sa sa) (ω : e₀ ≅ sb)
    (β : sa ≫ sb ≅ sb ≫ sa)
    (hn : IsNatural (BicatSquare.comp σA σE) (BicatSquare.comp σS σA) θ.hom θ.hom)
    (hS : IsCompatible σS β ω ω) :
    whiskerLeftIso A σE ≪≫ (α_ A eb ea).symm ≪≫
        whiskerRightIso (σA ≪≫ whiskerRightIso ω A) ea ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso sb θ ≪≫
          (α_ _ _ _).symm =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso θ eb ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso sa (σA ≪≫ whiskerRightIso ω A) ≪≫ (α_ _ _ _).symm) ≪≫
        whiskerRightIso β A := by
  simp only [IsNatural, IsCompatible] at hn hS
  ext
  dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso] at hn hS ⊢
  simp only [Category.assoc] at hn
  calc
    _ = 𝟙 _ ⊗≫ A ◁ σE.hom ⊗≫ σA.hom ▷ ea ⊗≫ (ω.hom ▷ (A ≫ ea) ≫ sb ◁ θ.hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ ((α_ A ea eb).hom ≫ A ◁ σE.hom ≫ (α_ A eb ea).inv ≫ σA.hom ▷ ea ≫
          (α_ e₀ A ea).hom ≫ e₀ ◁ θ.hom) ⊗≫ ω.hom ▷ (sa ≫ A) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ θ.hom ▷ eb ⊗≫ sa ◁ σA.hom ⊗≫ (σS.hom ≫ ω.hom ▷ sa) ▷ A ⊗≫ 𝟙 _ := by
      rw [← hn]; bicategory
    _ = _ := by rw [← hS]; bicategory

/-- **Two components pass each other as their surfaces are exchanged.** -/
theorem twoScans_braiding (q a b : ℕ) :
    whiskerLeftIso (Forest.addAll D.unit q) (componentSlide D (componentOn D q a) b) ≪≫
        twoScans.{w, v, u₁, u} h q b a =
      twoScans.{w, v, u₁, u} h q a b ≪≫ whiskerRightIso
        (Canon.SymmetricMonoidalBicategory.endUnitBraiding (surface D a) (surface D b)) _ := by
  have hn := componentSlide_natural (q := 0) (componentScan.{w, v, u₁, u} D h q a).hom b
  erw [componentSlide_comp (q := 0) (r := q) (Forest.addAll D.unit q) (componentOn D q a) b,
    componentSlide_comp (q := 0) (r := 0) (surface D a) (Forest.addAll D.unit q) b] at hn
  have e := componentScan_eq.{w, v, u₁, u} h q b
  simp only [twoScans, e]
  exact twoScans_step _ _ _ _ (componentZero h b)
    (Canon.SymmetricMonoidalBicategory.endUnitBraiding (surface D a) (surface D b))
    hn (isCompatible_componentZero h b (surface D a))

end BordismPresentation.Push
