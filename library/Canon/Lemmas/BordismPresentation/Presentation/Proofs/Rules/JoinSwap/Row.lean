/-
A scalar absorbed by a row, moved past a row.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.JoinSwap.Ends
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.JoinSwap.Powers
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.RowPast
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# A scalar absorbed by a row

For data of a modular object let `e` be a square carrying the action of `A` on `A ⊗ A` to that on
`A`, along which one torus compares with its slides.  Then so does a row, and a scalar absorbed
by a row commutes with sliding past a torus, by pushing that torus past the row.

## Main results

* `BordismPresentation.JoinSwap.exists_pull_tower`: rows compare.
* `BordismPresentation.JoinSwap.absorb_tower`, `emit_tower`: a scalar absorbed or emitted by a
  row, past another row.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.BicatSquare Canon.SymmetricMonoidalBicategoryData
open BordismPresentation.MappingClass BordismPresentation.Planar BordismPresentation.ScalarSlide

noncomputable section

namespace BordismPresentation.JoinSwap

section Mate

variable {B : Type u} [Bicategory.{w, v} B] {A X : B} {d : A ⟶ X} {m : X ⟶ A}
  (adj : Bicategory.Adjunction m d) {P P' : A ⟶ A} {P₂ P₂' : X ⟶ X}

/-- A cell past a composite, one factor at a time. -/
abbrev pastTwo (σ : m ≫ P ≅ P₂ ≫ m) (δ : d ≫ P₂ ≅ P ≫ d) : (d ≫ m) ≫ P ≅ P ≫ (d ≫ m) :=
  α_ _ _ _ ≪≫ whiskerLeftIso d σ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso δ m ≪≫ α_ _ _ _

/-- A cell carried past `m` is carried past `d ≫ m` by the mates. -/
theorem pastTwo_natural (σ : m ≫ P ≅ P₂ ≫ m) (σ' : m ≫ P' ≅ P₂' ≫ m)
    (δ : d ≫ P₂ ≅ P ≫ d) (δ' : d ≫ P₂' ≅ P' ≫ d) (hδ : δ.hom = mateEquiv adj adj σ.inv)
    (hδ' : δ'.hom = mateEquiv adj adj σ'.inv) {Ω : P ⟶ P'} {Ω₂ : P₂ ⟶ P₂'}
    (h : m ◁ Ω ≫ σ'.hom = σ.hom ≫ Ω₂ ▷ m) :
    (d ≫ m) ◁ Ω ≫ (pastTwo σ' δ').hom = (pastTwo σ δ).hom ≫ Ω ▷ (d ≫ m) := by
  have h' : Ω₂ ▷ m ≫ σ'.inv = σ.inv ≫ m ◁ Ω := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  have e := Planar.mate_natural adj σ.inv σ'.inv Ω₂ Ω h'
  rw [← hδ, ← hδ'] at e
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ d ◁ (m ◁ Ω ≫ σ'.hom) ⊗≫ δ'.hom ▷ m ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ d ◁ σ.hom ⊗≫ (d ◁ Ω₂ ≫ δ'.hom) ▷ m ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [e]; bicategory

/-- Cells past two composed, one at a time. -/
theorem pastBoth_natural {T R : A ⟶ A} {f : R ≫ P ⟶ P ≫ R} {f' : R ≫ P' ⟶ P' ≫ R}
    {g : T ≫ P ⟶ P ≫ T} {g' : T ≫ P' ⟶ P' ≫ T} {Ω : P ⟶ P'} (h : R ◁ Ω ≫ f' = f ≫ Ω ▷ R)
    (h' : T ◁ Ω ≫ g' = g ≫ Ω ▷ T) :
    (T ≫ R) ◁ Ω ≫ (α_ _ _ _).hom ≫ T ◁ f' ≫ (α_ _ _ _).inv ≫ g' ▷ R ≫ (α_ _ _ _).hom =
      ((α_ _ _ _).hom ≫ T ◁ f ≫ (α_ _ _ _).inv ≫ g ▷ R ≫ (α_ _ _ _).hom) ≫ Ω ▷ (T ≫ R) := by
  calc
    _ = 𝟙 _ ⊗≫ T ◁ (R ◁ Ω ≫ f') ⊗≫ g' ▷ R ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ T ◁ f ⊗≫ (T ◁ Ω ≫ g') ▷ R ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [h']; bicategory

end Mate

section Slide

variable {M : Type u} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {A X : M}
  {d : A ⟶ X} {m : X ⟶ A} (adj : Bicategory.Adjunction m d) (Q : (unit : M) ⟶ unit)

/-- The slide of a scalar past a right adjoint is the mate of that past the left one. -/
theorem scalarSlide_mate :
    (scalarSlide Q d).hom = mateEquiv adj adj (scalarSlide Q m).inv := by
  have hn := isNatural_slide Q (e := leftUnitorNat (d ≫ m)) (e₁ := leftUnitorNat (𝟙 A))
    (η := adj.counit) (θ := adj.counit)
    (SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural adj.counit)
  change IsNatural (scalarSlide Q (d ≫ m)) (scalarSlide Q (𝟙 A)) adj.counit adj.counit at hn
  rw [scalarSlide_id, scalarSlide_comp] at hn
  generalize scalarSlide Q d = δ at hn ⊢
  generalize scalarSlide Q m = σ at hn ⊢
  generalize scalar Q A = S at δ σ hn ⊢
  generalize scalar Q X = S₂ at δ σ hn ⊢
  rw [mateEquiv_apply']
  simp only [IsNatural, BicatSquare.comp, BicatSquare.idSides] at hn
  dsimp [whiskerLeftIso, whiskerRightIso] at hn
  have hc : adj.counit ▷ S = (α_ _ _ _).hom ≫ d ◁ σ.hom ≫ (α_ _ _ _).inv ≫ δ.hom ▷ m ⊗≫
      S ◁ adj.counit ⊗≫ 𝟙 (𝟙 A ≫ S) := by
    rw [← cancel_mono ((λ_ S).hom ≫ (ρ_ S).inv), hn]; bicategory
  symm
  calc
    _ = 𝟙 _ ⊗≫ d ◁ S₂ ◁ adj.unit ⊗≫ d ◁ σ.inv ▷ d ⊗≫ (adj.counit ▷ S) ▷ d ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ d ◁ S₂ ◁ adj.unit ⊗≫ d ◁ (σ.inv ≫ σ.hom) ▷ d ⊗≫ δ.hom ▷ m ▷ d ⊗≫
          S ◁ adj.counit ▷ d ⊗≫ 𝟙 _ := by rw [hc]; bicategory
    _ = 𝟙 _ ⊗≫ ((d ≫ S₂) ◁ adj.unit ≫ δ.hom ▷ (m ≫ d)) ⊗≫ S ◁ adj.counit ▷ d ⊗≫ 𝟙 _ := by
      rw [σ.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ δ.hom ⊗≫ S ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

end Slide

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N} (h : D.IsRibbon)

/-- The action of `A` on `A ⊗ A` by the first factor. -/
abbrev pairAction (D : ModularObjectData N) :
    tensorObj D.obj (tensorObj D.obj D.obj) ⟶ tensorObj D.obj D.obj :=
  N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)

/-- The slide of a row, as a square. -/
abbrev iotaSquare (n : ℕ) :
    BicatSquare (tensorHom (tower D n) (𝟙 D.obj)) (tower D n) D.mul D.mul :=
  iotaPow h n

variable {e : Push.Forest.Carries (pairAction D) D.mul D.mul}

/-- A row compares with its slides as soon as one torus does. -/
theorem exists_pull_tower
    (he : ∃ z, IsCompatible (pull (torus D) e)
      (BicatSquare.paste e (u' := tensorHom (torus D) (𝟙 D.obj)) (v' := torus D) (h := D.mul)
        (iotaL h)) z (iotaL h).symm) :
    ∀ n, ∃ z, IsCompatible (pull (tower D n) e) (BicatSquare.paste e (iotaSquare h n)) z
      (iotaPow h n).symm
  | 0 => by
    have k := (isCompatible_pull_id e).trans
      ((isCompatible_changeEnds (tensorId D.obj D.obj).symm (Iso.refl (𝟙 D.obj))
        (BicatSquare.id D.mul)).pasteLeft e)
    have e₁ : BicatSquare.changeEnds (tensorId D.obj D.obj).symm (Iso.refl (𝟙 D.obj))
        (BicatSquare.id D.mul) = iotaSquare h 0 := by
      refine Iso.ext ?_
      dsimp only [iotaSquare, iotaPow, BicatSquare.changeEnds, BicatSquare.id, Iso.trans, Iso.symm,
        Iso.refl, whiskerLeftIso, whiskerRightIso]
      erw [whiskerLeft_id, Category.id_comp]
      repeat erw [Category.assoc]
      rfl
    have e₂ : pastNone D.mul ≪≫ whiskerLeftIso D.mul (Iso.refl (𝟙 D.obj)) =
        (iotaPow h 0).symm := by
      refine Iso.ext ?_
      dsimp only [iotaPow, pastNone, Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso]
      erw [whiskerLeft_id, Category.comp_id]
      repeat erw [Category.assoc]
      rfl
    exact ⟨_, e₁ ▸ e₂ ▸ k⟩
  | n + 1 => by
    obtain ⟨z₁, h₁⟩ := he
    obtain ⟨z₂, h₂⟩ := exists_pull_tower ⟨z₁, h₁⟩ n
    have k := (isCompatible_pull_comp h₁ h₂).trans
      ((isCompatible_changeEnds (compTensorRight (torus D) (tower D n) D.obj)
        (Iso.refl (torus D ≫ tower D n))
        (BicatSquare.paste (u := tensorHom (torus D) (𝟙 D.obj)) (v := torus D) (f := D.mul)
          (iotaL h) (iotaSquare h n))).pasteLeft e)
    have e₁ : BicatSquare.changeEnds (compTensorRight (torus D) (tower D n) D.obj)
        (Iso.refl (torus D ≫ tower D n))
        (BicatSquare.paste (u := tensorHom (torus D) (𝟙 D.obj)) (v := torus D) (f := D.mul)
          (iotaL h) (iotaSquare h n)) = iotaSquare h (n + 1) := by
      refine Iso.ext ?_
      dsimp only [iotaSquare, iotaPow, BicatSquare.changeEnds, BicatSquare.paste, Iso.trans,
        Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso]
      erw [whiskerLeft_id, Category.id_comp]
      repeat erw [Category.assoc]
      rfl
    have e₂ : pastBoth (iotaL h).symm (iotaPow h n).symm ≪≫
        whiskerLeftIso D.mul (Iso.refl (torus D ≫ tower D n)) = (iotaPow h (n + 1)).symm := by
      refine Iso.ext ?_
      dsimp only [iotaPow, pastBoth, Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso]
      erw [whiskerLeft_id, Category.comp_id]
      repeat erw [Category.assoc]
      rfl
    exact ⟨_, e₁ ▸ e₂ ▸ k⟩

variable (Q : (unit : N.carrier) ⟶ unit)

/-- A torus passes a row one of its two factors at a time. -/
theorem pushPast_eq (n : ℕ) :
    pushPast h n = pastTwo (iotaPow h n) (comulPow h n).symm :=
  rfl

/-- A cell commuting with the slides past a torus commutes with those past a row. -/
theorem tower_natural {P P' : D.obj ⟶ D.obj} {Ω : P ⟶ P'}
    (E : ∀ a, tower D a ≫ P ≅ P ≫ tower D a) (E' : ∀ a, tower D a ≫ P' ≅ P' ≫ tower D a)
    {F : torus D ≫ P ≅ P ≫ torus D} {F' : torus D ≫ P' ≅ P' ≫ torus D}
    (h₀ : (E 0).hom = (λ_ P).hom ≫ (ρ_ P).inv) (h₀' : (E' 0).hom = (λ_ P').hom ≫ (ρ_ P').inv)
    (hs : ∀ a, (E (a + 1)).hom = (α_ _ _ _).hom ≫ torus D ◁ (E a).hom ≫ (α_ _ _ _).inv ≫
      F.hom ▷ tower D a ≫ (α_ _ _ _).hom)
    (hs' : ∀ a, (E' (a + 1)).hom = (α_ _ _ _).hom ≫ torus D ◁ (E' a).hom ≫ (α_ _ _ _).inv ≫
      F'.hom ▷ tower D a ≫ (α_ _ _ _).hom)
    (hΩ : torus D ◁ Ω ≫ F'.hom = F.hom ≫ Ω ▷ torus D) :
    ∀ a, tower D a ◁ Ω ≫ (E' a).hom = (E a).hom ≫ Ω ▷ tower D a
  | 0 => by
    rw [h₀, h₀']
    change 𝟙 D.obj ◁ Ω ≫ _ = _ ≫ Ω ▷ 𝟙 D.obj
    simp
  | a + 1 => by
    rw [hs, hs']
    exact pastBoth_natural (tower_natural E E' h₀ h₀' hs hs' hΩ a) hΩ

/-- The slide of a scalar past a torus is made of those past the copants and the pants. -/
theorem scalarSlide_torus :
    scalarSlide Q (torus D) = pastTwo (scalarSlide Q D.mul) (scalarSlide Q D.comul) :=
  scalarSlide_comp Q D.comul D.mul

variable {s : (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj D.obj D.obj)).hom ≅
    tensorHom D.unit (𝟙 (tensorObj D.obj D.obj)) ≫ pairAction D}
  (hs : IsCompatible (leftUnitorNat D.mul) (pull D.unit e) s D.leftUnit.symm)
  (he : ∃ z, IsCompatible (pull (torus D) e)
    (BicatSquare.paste e (u' := tensorHom (torus D) (𝟙 D.obj)) (v' := torus D) (h := D.mul)
      (iotaL h)) z (iotaL h).symm)

/-- The scalar slides past the rows, one torus at a time. -/
theorem scalarSlide_tower_succ (a : ℕ) :
    (scalarSlide Q (tower D (a + 1))).hom = (α_ _ _ _).hom ≫
      torus D ◁ (scalarSlide Q (tower D a)).hom ≫ (α_ _ _ _).inv ≫
        (scalarSlide Q (torus D)).hom ▷ tower D a ≫ (α_ _ _ _).hom := by
  change (scalarSlide Q (torus D ≫ tower D a)).hom = _
  rw [scalarSlide_comp]
  rfl

include hs he in
/-- **A scalar absorbed by a row passes another row by pushing it.** -/
theorem absorb_tower (n : ℕ) (μ : Q ≫ D.unit ⟶ D.unit ≫ tower D n) (a : ℕ) :
    tower D a ◁ absorb Q D.unit D.leftUnit.symm (iotaPow h n).symm μ ≫ (pushTower h a n).hom =
      (scalarSlide Q (tower D a)).hom ≫
        absorb Q D.unit D.leftUnit.symm (iotaPow h n).symm μ ▷ tower D a := by
  obtain ⟨z, hz⟩ := exists_pull_tower h he n
  refine tower_natural (fun a => scalarSlide Q (tower D a)) (fun a => pushTower h a n)
    (F := scalarSlide Q (torus D)) (F' := pushPast h n)
    (congrArg Iso.hom (scalarSlide_id Q D.obj)) rfl (scalarSlide_tower_succ Q) (fun a => rfl)
    ?_ a
  rw [pushPast_eq, scalarSlide_torus]
  refine pastTwo_natural (mulAdjunction D (biadjointLaw_of_isRibbon h)) (Ω₂ := absorb Q D.unit s z
      μ) _ _ _ _
    (scalarSlide_mate _ Q) (comulPow_inv h n) ?_
  exact slide_absorb Q D.unit s z hs hz μ

include hs he in
/-- **A scalar emitted by a row passes another row by pushing it.** -/
theorem emit_tower (n : ℕ) (μ : D.unit ≫ tower D n ⟶ Q ≫ D.unit) (a : ℕ) :
    tower D a ◁ emit Q D.unit D.leftUnit.symm (iotaPow h n).symm μ ≫
        (scalarSlide Q (tower D a)).hom =
      (pushTower h a n).hom ≫
        emit Q D.unit D.leftUnit.symm (iotaPow h n).symm μ ▷ tower D a := by
  obtain ⟨z, hz⟩ := exists_pull_tower h he n
  refine tower_natural (fun a => pushTower h a n) (fun a => scalarSlide Q (tower D a))
    (F := pushPast h n) (F' := scalarSlide Q (torus D))
    rfl (congrArg Iso.hom (scalarSlide_id Q D.obj)) (fun a => rfl) (scalarSlide_tower_succ Q)
    ?_ a
  rw [pushPast_eq, scalarSlide_torus]
  refine pastTwo_natural (mulAdjunction D (biadjointLaw_of_isRibbon h)) (Ω₂ := emit Q D.unit s z μ)
      _ _ _ _
    (comulPow_inv h n) (scalarSlide_mate _ Q) ?_
  exact slide_emit Q D.unit s z hs hz μ

end BordismPresentation.JoinSwap
