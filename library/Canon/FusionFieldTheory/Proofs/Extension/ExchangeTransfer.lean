/-
Two different arrows on the two sides of an exchange.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeUnit
import Canon.FusionFieldTheory.Proofs.Extension.ArrowTarget
import Canon.FusionFieldTheory.Proofs.Extension.BoundaryBend
import Canon.FusionFieldTheory.Proofs.Extension.TargetMap

/-!
# Two different arrows on the two sides of an exchange

Let `C` be a target and `AR` one of arrows of it, with identity arrows `i` and ends `s`, `t`.
Two parallel 2-morphisms of `C` have two different arrows between them when `AR` has two cells
over them. This is kept by composing with an invertible 2-morphism. So when two 2-morphisms on two
pairs of objects become equal on three objects, bent by the elbows of the other pairs, and the
values of the boundaries agree along the two invertible 2-morphisms at the ends, the two pairs have
two different arrows between the values of their sources and targets together, provided closing
the values of either pair by its elbow keeps two different arrows.

## Main definitions and results

* `FusionFieldTheory.Extension.HasTwoArrowsOver`, `hasTwoArrowsOver_iff_of_map`
* `FusionFieldTheory.Extension.HasTwoCells`, `hasTwoCells_comp_iff`
* `FusionFieldTheory.Extension.hasTwoCells_exchange_iff`: **the exchange**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Over

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {H' : Type u₁} [Category.{v₁} H'] {H : Type u₂} [Category.{v₂} H]
  {K' : Type u₃} [Category.{v₃} K'] {K : Type u₄} [Category.{v₄} K]
  {S T : H' ⥤ H} {D : H ⥤ H'} {S' T' : K' ⥤ K} {D' : K ⥤ K'}

/-- Two different arrows between parallel morphisms, `D` being the identity arrows, whose source
and target are the morphisms again by `eS` and `eT`. -/
def HasTwoArrowsOver (eS : D ⋙ S ≅ 𝟭 H) (eT : D ⋙ T ≅ 𝟭 H) {f g : H} (p q : f ⟶ g) : Prop :=
  HasTwoArrows S T (eS.hom.app f ≫ p ≫ eS.inv.app g) (eT.hom.app f ≫ q ≫ eT.inv.app g)

variable (eS : D ⋙ S ≅ 𝟭 H) (eT : D ⋙ T ≅ 𝟭 H) (eS' : D' ⋙ S' ≅ 𝟭 K) (eT' : D' ⋙ T' ≅ 𝟭 K)
  {f g : H} {X Y : K}

/-- The end of an identity arrow is the morphism. -/
theorem map_map_eq {G : H' ⥤ H} (e : D ⋙ G ≅ 𝟭 H) (p : f ⟶ g) :
    G.map (D.map p) = e.hom.app f ≫ p ≫ e.inv.app g :=
  (NatIso.naturality_2 e p).symm

/-- A map of morphisms which comes from a bijection of arrows, compatible with their ends and
with identity arrows, keeps and reflects two different arrows. -/
theorem hasTwoArrowsOver_iff_of_map {Φ : (f ⟶ g) → (X ⟶ Y)} (hΦ : Function.Injective Φ)
    {Φ' : (D.obj f ⟶ D.obj g) → (D'.obj X ⟶ D'.obj Y)} (hΦ' : Function.Bijective Φ')
    (hS : ∀ θ θ', S.map θ = S.map θ' → S'.map (Φ' θ) = S'.map (Φ' θ'))
    (hT : ∀ θ θ', T.map θ = T.map θ' → T'.map (Φ' θ) = T'.map (Φ' θ'))
    (hD : ∀ p, Φ' (D.map p) = D'.map (Φ p)) (p q : f ⟶ g) :
    HasTwoArrowsOver eS' eT' (Φ p) (Φ q) ↔ HasTwoArrowsOver eS eT p q := by
  have key : ∀ {G : H' ⥤ H} {G' : K' ⥤ K} (e : D ⋙ G ≅ 𝟭 H) (e' : D' ⋙ G' ≅ 𝟭 K),
      (∀ θ θ', G.map θ = G.map θ' → G'.map (Φ' θ) = G'.map (Φ' θ')) →
      ∀ θ r, G.map θ = e.hom.app f ≫ r ≫ e.inv.app g ↔
        G'.map (Φ' θ) = e'.hom.app X ≫ Φ r ≫ e'.inv.app Y := by
    intro G G' e e' h θ r
    constructor
    · intro hθ
      rw [h θ (D.map r) (hθ.trans (map_map_eq e r).symm), hD, map_map_eq e']
    · intro hθ
      let r' : f ⟶ g := e.inv.app f ≫ G.map θ ≫ e.hom.app g
      have hr' : G.map θ = e.hom.app f ≫ r' ≫ e.inv.app g := by simp [r']
      rw [h θ (D.map r') (hr'.trans (map_map_eq e r').symm), hD, map_map_eq e',
        cancel_epi, cancel_mono] at hθ
      rw [hr', hΦ hθ]
  constructor
  · rintro ⟨θ, θ', hne, h₁, h₂, h₃, h₄⟩
    obtain ⟨a, rfl⟩ := hΦ'.2 θ
    obtain ⟨b, rfl⟩ := hΦ'.2 θ'
    exact ⟨a, b, fun h ↦ hne (congrArg Φ' h), (key eS eS' hS a p).2 h₁,
      (key eS eS' hS b p).2 h₂, (key eT eT' hT a q).2 h₃, (key eT eT' hT b q).2 h₄⟩
  · rintro ⟨θ, θ', hne, h₁, h₂, h₃, h₄⟩
    exact ⟨Φ' θ, Φ' θ', fun h ↦ hne (hΦ'.1 h), (key eS eS' hS θ p).1 h₁,
      (key eS eS' hS θ' p).1 h₂, (key eT eT' hT θ q).1 h₃, (key eT eT' hT θ' q).1 h₄⟩

/-- An invertible morphism before changes nothing. -/
theorem hasTwoArrowsOver_comp_iff {h : H} (i : h ≅ f) (p q : f ⟶ g) :
    HasTwoArrowsOver eS eT (i.hom ≫ p) (i.hom ≫ q) ↔ HasTwoArrowsOver eS eT p q :=
  hasTwoArrowsOver_iff_of_map eS eT eS eT (Φ := fun r ↦ i.hom ≫ r)
    (fun _ _ hab ↦ (cancel_epi i.hom).1 hab) (Φ' := fun θ ↦ (D.mapIso i).hom ≫ θ)
    (Equiv.bijective (D.mapIso i).symm.homFromEquiv)
    (fun θ θ' hθ ↦ by rw [S.map_comp, S.map_comp, hθ])
    (fun θ θ' hθ ↦ by rw [T.map_comp, T.map_comp, hθ])
    (fun r ↦ (D.map_comp _ _).symm) p q

/-- A functor followed by a morphism keeps and reflects two different arrows when it comes with
one of arrows, natural isomorphisms with the ends and the identity arrows, and is bijective. -/
theorem hasTwoArrowsOver_map_comp_iff {B : H ⥤ K} {B' : H' ⥤ K'} (σ : B' ⋙ S' ≅ S ⋙ B)
    (τ : B' ⋙ T' ≅ T ⋙ B) (δ : B ⋙ D' ≅ D ⋙ B') (α : B.obj g ⟶ Y)
    (hinj : Function.Injective fun r : f ⟶ g ↦ B.map r ≫ α)
    (hbij : Function.Bijective fun θ : D.obj f ⟶ D.obj g ↦
      B'.map θ ≫ δ.inv.app g ≫ D'.map α) (p q : f ⟶ g) :
    HasTwoArrowsOver eS' eT' (B.map p ≫ α) (B.map q ≫ α) ↔ HasTwoArrowsOver eS eT p q := by
  refine hasTwoArrowsOver_iff_of_map eS eT eS' eT' hinj
    (Φ' := fun θ ↦ δ.hom.app f ≫ B'.map θ ≫ δ.inv.app g ≫ D'.map α)
    ((Equiv.bijective (δ.app f).symm.homFromEquiv).comp hbij) ?_ ?_ ?_ p q
  · intro θ θ' hθ
    have e : S'.map (B'.map θ) = S'.map (B'.map θ') := by
      rw [show S'.map (B'.map θ) = _ from (NatIso.naturality_2 σ θ).symm,
        show S'.map (B'.map θ') = _ from (NatIso.naturality_2 σ θ').symm]
      simp only [Functor.comp_map, hθ]
    simp only [S'.map_comp, e]
  · intro θ θ' hθ
    have e : T'.map (B'.map θ) = T'.map (B'.map θ') := by
      rw [show T'.map (B'.map θ) = _ from (NatIso.naturality_2 τ θ).symm,
        show T'.map (B'.map θ') = _ from (NatIso.naturality_2 τ θ').symm]
      simp only [Functor.comp_map, hθ]
    simp only [T'.map_comp, e]
  · intro r
    have e : δ.hom.app f ≫ B'.map (D.map r) ≫ δ.inv.app g = D'.map (B.map r) :=
      NatIso.naturality_2 δ r |>.trans rfl
    rw [D'.map_comp, ← e]
    simp

end Over

section Cells

universe w

variable {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} {hC : IsSymmetricMonoidalComplete C}
  {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C}

/-- An end of the identity arrow of an object is the object. -/
theorem end_obj (hs : i ≫ s = 𝟙 C) {k : SegalGamma} (x : LabelBicat hC k) :
    (targetMap hA hC s k).obj ((targetMap hC hA i k).obj x) = x :=
  (targetMap_obj_trans i hs x).trans (targetMap_obj_of_eq_id rfl x)

variable (hA) (i) in
/-- The identity arrows of 1-morphisms. -/
abbrev idCells (a b : LabelBicat hC oneLabel) :
    (a ⟶ b) ⥤ ((targetMap hC hA i oneLabel).obj a ⟶ (targetMap hC hA i oneLabel).obj b) :=
  targetHom i rfl rfl

variable (hA) in
/-- An end of arrows between 1-morphisms. -/
abbrev endCells (hs : i ≫ s = 𝟙 C) (a b : LabelBicat hC oneLabel) :
    ((targetMap hC hA i oneLabel).obj a ⟶ (targetMap hC hA i oneLabel).obj b) ⥤ (a ⟶ b) :=
  targetHom s (end_obj hs a) (end_obj hs b)

variable (hA) in
/-- An end of an identity arrow between 1-morphisms is the 1-morphism. -/
def endIso (hs : i ≫ s = 𝟙 C) (a b : LabelBicat hC oneLabel) :
    idCells hA i a b ⋙ endCells hA hs a b ≅ 𝟭 _ :=
  targetHomTrans i hs rfl rfl (end_obj hs a) (end_obj hs b) (targetMap_obj_of_eq_id rfl a)
      (targetMap_obj_of_eq_id rfl b) ≪≫
    targetHomOfEqId rfl (targetMap_obj_of_eq_id rfl a) (targetMap_obj_of_eq_id rfl b)

variable (hA) in
/-- Two parallel 2-morphisms have two different arrows between them, for a target of arrows with
identity arrows `i` and ends `s`, `t`. -/
def HasTwoCells (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C) {a b : LabelBicat hC oneLabel}
    {f g : a ⟶ b} (p q : f ⟶ g) : Prop :=
  HasTwoArrowsOver (endIso hA hs a b) (endIso hA ht a b) p q

variable (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C)

/-- An invertible 2-morphism before changes nothing. -/
theorem hasTwoCells_comp_iff {a b : LabelBicat hC oneLabel} {f f' g : a ⟶ b} (j : f' ≅ f)
    (p q : f ⟶ g) : HasTwoCells hA hs ht (j.hom ≫ p) (j.hom ≫ q) ↔ HasTwoCells hA hs ht p q :=
  hasTwoArrowsOver_comp_iff _ _ j p q

variable {e P z T o : LabelBicat hC oneLabel}

variable {Q x : LabelBicat hC oneLabel}

/-- **Exchange.** Let `u` on one pair and `ε` on the other become equal on three objects, bent,
along `σ` and `τ`, let the values of the boundaries agree along these, and let closing by either
elbow keep two different arrows. Then the values of the source and of `u` followed by the value of
the target have two different arrows between them exactly when those for `ε` do. -/
theorem hasTwoCells_exchange_iff (ue : TensorObj hC e e e) (wP : TensorObj hC P z T)
    (ue₁ : TensorObj hC e e e) (wQ : TensorObj hC Q x T) (R R₁ : T ⟶ o) {fz : e ⟶ z} {fx : e ⟶ x}
    (fP : e ⟶ P) (fQ : e ⟶ Q) {fo : e ⟶ o} (α : (sideBend ue wP R fz).obj fP ⟶ fo)
    (α₁ : (sideBend ue₁ wQ R₁ fx).obj fQ ⟶ fo)
    (ι : (TensorObj.tensor ue wP).obj (fP, fz) ≅ (TensorObj.tensor ue₁ wQ).obj (fQ, fx))
    {gS gT : P ⟶ P} {fS fT : Q ⟶ Q} (u : gS ⟶ gT) (ε : fS ⟶ fT)
    (σ : (TensorObj.bendBefore wP wP R).obj gS ≅ (TensorObj.bendBefore wQ wQ R₁).obj fS)
    (τ : (TensorObj.bendBefore wP wP R).obj gT ≅ (TensorObj.bendBefore wQ wQ R₁).obj fT)
    (hu : (TensorObj.bendBefore wP wP R).map u =
      σ.hom ≫ (TensorObj.bendBefore wQ wQ R₁).map ε ≫ τ.inv)
    (AgS : fP ≫ gS ⟶ fP) (AgT : fP ≫ gT ⟶ fP) (AfS : fQ ≫ fS ⟶ fQ) (AfT : fQ ≫ fT ⟶ fQ)
    (hS : bendValue ue wP R fP α AgS =
      ι.hom ▷ _ ≫ _ ◁ σ.hom ≫ bendValue ue₁ wQ R₁ fQ α₁ AfS)
    (hT : bendValue ue wP R fP α AgT =
      ι.hom ▷ _ ≫ _ ◁ τ.hom ≫ bendValue ue₁ wQ R₁ fQ α₁ AfT)
    (hP : ∀ Y Y' : fP ≫ gS ⟶ fP, HasTwoCells hA hs ht (bendValue ue wP R fP α Y)
      (bendValue ue wP R fP α Y') ↔ HasTwoCells hA hs ht Y Y')
    (hQ : ∀ Y Y' : fQ ≫ fS ⟶ fQ, HasTwoCells hA hs ht (bendValue ue₁ wQ R₁ fQ α₁ Y)
      (bendValue ue₁ wQ R₁ fQ α₁ Y') ↔ HasTwoCells hA hs ht Y Y') :
    HasTwoCells hA hs ht AfS (fQ ◁ ε ≫ AfT) ↔ HasTwoCells hA hs ht AgS (fP ◁ u ≫ AgT) := by
  let J := Bicategory.whiskerRightIso ι ((TensorObj.bendBefore wP wP R).obj gS) ≪≫
    Bicategory.whiskerLeftIso _ σ
  have hu' : bendValue ue wP R fP α (fP ◁ u ≫ AgT) =
      J.hom ≫ bendValue ue₁ wQ R₁ fQ α₁ (fQ ◁ ε ≫ AfT) := by
    rw [bendValue_whiskerLeft, bendValue_whiskerLeft, hT, hu]
    simp only [J, Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Category.assoc]
    rw [Bicategory.whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc,
      ← Bicategory.whiskerLeft_comp_assoc]
    simp
  have hS' : bendValue ue wP R fP α AgS = J.hom ≫ bendValue ue₁ wQ R₁ fQ α₁ AfS :=
    hS.trans (Category.assoc _ _ _).symm
  rw [← hP, hS', hu', hasTwoCells_comp_iff, hQ]

end Cells

end FusionFieldTheory.Extension
