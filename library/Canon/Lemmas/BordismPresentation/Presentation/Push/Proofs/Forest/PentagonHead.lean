/-
The associativity of pants at the head satisfies the pentagon.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Pentagon
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.UnitKelly
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.AssocCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerHeadCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Products
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths

/-!
# The pentagon of pants at the head

The pentagon between paths of pants, read along the cells from the layers to the heads, is the
pentagon at the head in front of every nested product and hence in front of every slots.

## Main results

* `Push.headPentagon_nest`, `Push.headPentagon_slots`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorObj tensorHom tensorHom₂
  tensorIso tensorId compTensorLeft)
open Canon.SymmetricMonoidalComputad (Word LayerReading)

noncomputable section

namespace BordismPresentation.Push

section Abstract

variable {B : Type u₁} [Bicategory.{w, v} B] {a b c : B}

/-- Two composable 1-cells with a final identity, changed along isomorphisms. -/
def twoCells {p P : a ⟶ b} {r R : b ⟶ c} (i : p ≅ P) (j : r ≅ R) :
    p ≫ r ≫ 𝟙 c ≅ P ≫ R :=
  whiskerLeftIso _ (ρ_ r) ≪≫ whiskerRightIso i r ≪≫ whiskerLeftIso P j

variable {d : B}

/-- Three composable 1-cells with a final identity, changed along isomorphisms. -/
def threeCells {p P : a ⟶ b} {r R : b ⟶ c} {o O : c ⟶ d} (i : p ≅ P) (j : r ≅ R) (k : o ≅ O) :
    p ≫ r ≫ o ≫ 𝟙 d ≅ P ≫ R ≫ O :=
  whiskerLeftIso _ (twoCells j k) ≪≫ whiskerRightIso i _

variable {p₂ P₂ q₁ Q₁ r₀ R₀ : a ⟶ b} {p₁ P₁ q₀ Q₀ : b ⟶ c} {p₀ P₀ : c ⟶ d}

/-- A cell of the first two of three 1-cells, changed along isomorphisms. -/
theorem conjugate_first (i : p₂ ≅ P₂) (i' : q₁ ≅ Q₁) (j : p₁ ≅ P₁) (j' : q₀ ≅ Q₀) (k : p₀ ≅ P₀)
    (C : P₂ ≫ P₁ ≅ Q₁ ≫ Q₀) :
    𝟙 (p₂ ≫ p₁ ≫ p₀ ≫ 𝟙 d) ⊗≫ (twoCells i j ≪≫ C ≪≫ (twoCells i' j').symm).hom ▷ (p₀ ≫ 𝟙 d) ⊗≫
        𝟙 (q₁ ≫ q₀ ≫ p₀ ≫ 𝟙 d) =
      (threeCells i j k).hom ≫ ((α_ _ _ _).inv ≫ C.hom ▷ P₀ ≫ (α_ _ _ _).hom) ≫
        (threeCells i' j' k).inv := by
  simp only [threeCells, twoCells, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  symm
  calc _ = 𝟙 _ ⊗≫ p₂ ◁ j.hom ▷ p₀ ⊗≫ ((p₂ ≫ P₁) ◁ k.hom ≫ (i.hom ▷ P₁) ▷ P₀) ⊗≫ C.hom ▷ P₀ ⊗≫
        ((i'.inv ▷ Q₀) ▷ P₀ ≫ (q₁ ≫ Q₀) ◁ k.inv) ⊗≫ q₁ ◁ j'.inv ▷ p₀ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (p₂ ◁ j.hom ≫ i.hom ▷ P₁) ▷ p₀ ⊗≫ ((P₂ ≫ P₁) ◁ k.hom ≫ C.hom ▷ P₀) ⊗≫
        (Q₁ ≫ Q₀) ◁ k.inv ⊗≫ (i'.inv ▷ Q₀ ≫ q₁ ◁ j'.inv) ▷ p₀ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (i.hom ▷ P₁) k.hom, ← whisker_exchange (i'.inv ▷ Q₀) k.inv]; bicategory
    _ = 𝟙 _ ⊗≫ (i.hom ▷ p₁ ≫ P₂ ◁ j.hom) ▷ p₀ ⊗≫ C.hom ▷ p₀ ⊗≫
        (Q₁ ≫ Q₀) ◁ (k.hom ≫ k.inv) ⊗≫ (Q₁ ◁ j'.inv ≫ i'.inv ▷ q₀) ▷ p₀ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange C.hom k.hom, whisker_exchange i.hom j.hom,
        ← whisker_exchange i'.inv j'.inv]
      bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A cell of the last two of three 1-cells, changed along isomorphisms. -/
theorem conjugate_last {p₀' P₀' : c ⟶ d} (i : p₂ ≅ P₂) (j : p₁ ≅ P₁) (j' : q₀ ≅ Q₀)
    (k : p₀ ≅ P₀) (k' : p₀' ≅ P₀') (C : P₁ ≫ P₀ ≅ Q₀ ≫ P₀') :
    𝟙 (p₂ ≫ p₁ ≫ p₀ ≫ 𝟙 d) ⊗≫ p₂ ◁ (twoCells j k ≪≫ C ≪≫ (twoCells j' k').symm).hom ⊗≫
        𝟙 (p₂ ≫ q₀ ≫ p₀' ≫ 𝟙 d) =
      (threeCells i j k).hom ≫ P₂ ◁ C.hom ≫ (threeCells i j' k').inv := by
  simp only [threeCells, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  generalize (twoCells j k).hom = T, (twoCells j' k').inv = T'
  symm
  calc _ = 𝟙 _ ⊗≫ p₂ ◁ T ⊗≫ (i.hom ▷ (P₁ ≫ P₀) ≫ P₂ ◁ C.hom) ⊗≫
        i.inv ▷ (Q₀ ≫ P₀') ⊗≫ p₂ ◁ T' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ p₂ ◁ (T ≫ C.hom) ⊗≫ (i.hom ≫ i.inv) ▷ (Q₀ ≫ P₀') ⊗≫
        p₂ ◁ T' ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- Equations of cells between layers are equations of cells between what they are changed
into. -/
theorem pentagon_transfer (i₂ : p₂ ≅ P₂) (i₁ : p₁ ≅ P₁) (i₀ : p₀ ≅ P₀) (j₁ : q₁ ≅ Q₁)
    (j₀ : q₀ ≅ Q₀) (k₀ : r₀ ≅ R₀) (A₀ : Q₀ ≫ P₀ ≅ P₁ ≫ P₀) (A₁ : Q₁ ≫ P₁ ≅ P₂ ≫ P₁)
    (X : R₀ ≫ Q₀ ≅ Q₁ ≫ Q₀) (E : R₀ ≫ P₁ ≅ P₂ ≫ Q₀)
    (h : 𝟙 (p₂ ≫ p₁ ≫ p₀ ≫ 𝟙 d) ⊗≫
        (twoCells i₂ i₁ ≪≫ A₁.symm ≪≫ (twoCells j₁ i₁).symm).hom ▷ (p₀ ≫ 𝟙 d) ⊗≫
        q₁ ◁ (twoCells i₁ i₀ ≪≫ A₀.symm ≪≫ (twoCells j₀ i₀).symm).hom ⊗≫
        (twoCells j₁ j₀ ≪≫ X.symm ≪≫ (twoCells k₀ j₀).symm).hom ▷ (p₀ ≫ 𝟙 d) ⊗≫
        𝟙 (r₀ ≫ q₀ ≫ p₀ ≫ 𝟙 d) =
      𝟙 (p₂ ≫ p₁ ≫ p₀ ≫ 𝟙 d) ⊗≫
        p₂ ◁ (twoCells i₁ i₀ ≪≫ A₀.symm ≪≫ (twoCells j₀ i₀).symm).hom ⊗≫
        (twoCells i₂ j₀ ≪≫ E.symm ≪≫ (twoCells k₀ i₁).symm).hom ▷ (p₀ ≫ 𝟙 d) ⊗≫
        r₀ ◁ (twoCells i₁ i₀ ≪≫ A₀.symm ≪≫ (twoCells j₀ i₀).symm).hom ⊗≫
        𝟙 (r₀ ≫ q₀ ≫ p₀ ≫ 𝟙 d)) :
    R₀ ◁ A₀.hom ≫ (α_ _ _ _).inv ≫ E.hom ▷ P₀ ≫ (α_ _ _ _).hom ≫ P₂ ◁ A₀.hom ≫ (α_ _ _ _).inv =
      ((α_ _ _ _).inv ≫ X.hom ▷ P₀ ≫ (α_ _ _ _).hom ≫ Q₁ ◁ A₀.hom ≫ (α_ _ _ _).inv) ≫
        A₁.hom ▷ P₀ := by
  let x : P₂ ≫ P₁ ≫ P₀ ≅ R₀ ≫ Q₀ ≫ P₀ :=
    ((α_ _ _ _).symm ≪≫ whiskerRightIso A₁.symm P₀ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso Q₁ A₀.symm ≪≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso X.symm P₀ ≪≫ α_ _ _ _)
  let y : P₂ ≫ P₁ ≫ P₀ ≅ R₀ ≫ Q₀ ≫ P₀ :=
    whiskerLeftIso P₂ A₀.symm ≪≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso E.symm P₀ ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso R₀ A₀.symm
  have hx : (threeCells i₂ i₁ i₀).hom ≫ x.hom ≫ (threeCells k₀ j₀ i₀).inv =
      (threeCells i₂ i₁ i₀).hom ≫ y.hom ≫ (threeCells k₀ j₀ i₀).inv := by
    calc _ = ((threeCells i₂ i₁ i₀).hom ≫ ((α_ _ _ _).inv ≫ A₁.symm.hom ▷ P₀ ≫ (α_ _ _ _).hom) ≫
            (threeCells j₁ i₁ i₀).inv) ≫
          ((threeCells j₁ i₁ i₀).hom ≫ Q₁ ◁ A₀.symm.hom ≫ (threeCells j₁ j₀ i₀).inv) ≫
          ((threeCells j₁ j₀ i₀).hom ≫ ((α_ _ _ _).inv ≫ X.symm.hom ▷ P₀ ≫ (α_ _ _ _).hom) ≫
            (threeCells k₀ j₀ i₀).inv) := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, x, Iso.trans_hom, Iso.symm_hom,
            whiskerRightIso_hom, whiskerLeftIso_hom]
      _ = ((threeCells i₂ i₁ i₀).hom ≫ P₂ ◁ A₀.symm.hom ≫ (threeCells i₂ j₀ i₀).inv) ≫
          ((threeCells i₂ j₀ i₀).hom ≫ ((α_ _ _ _).inv ≫ E.symm.hom ▷ P₀ ≫ (α_ _ _ _).hom) ≫
            (threeCells k₀ i₁ i₀).inv) ≫
          ((threeCells k₀ i₁ i₀).hom ≫ R₀ ◁ A₀.symm.hom ≫ (threeCells k₀ j₀ i₀).inv) := by
          rw [← conjugate_first, ← conjugate_last, ← conjugate_first, ← conjugate_last,
            ← conjugate_first, ← conjugate_last]
          generalize (twoCells i₁ i₀ ≪≫ A₀.symm ≪≫ (twoCells j₀ i₀).symm).hom = T₀,
            (twoCells i₂ i₁ ≪≫ A₁.symm ≪≫ (twoCells j₁ i₁).symm).hom = T₁,
            (twoCells j₁ j₀ ≪≫ X.symm ≪≫ (twoCells k₀ j₀).symm).hom = T₂,
            (twoCells i₂ j₀ ≪≫ E.symm ≪≫ (twoCells k₀ i₁).symm).hom = T₃ at h ⊢
          calc _ = _ := by bicategory
            _ = _ := h
            _ = _ := by bicategory
      _ = _ := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, y, Iso.trans_hom, Iso.symm_hom,
            whiskerRightIso_hom, whiskerLeftIso_hom]
  have hxy : x = y := Iso.ext ((cancel_mono _).1 ((cancel_epi _).1 hx))
  have := congrArg Iso.inv hxy
  simp only [x, y, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc] at this
  simp only [Category.assoc]
  rw [← cancel_mono (α_ P₂ P₁ P₀).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at this ⊢
  exact this.symm

/-- An exchange of a layer with a lifted path of one layer, changed along isomorphisms. -/
theorem exchange_conjugate {p P : a ⟶ b} {q Q : b ⟶ c} {r R : a ⟶ b} {o O : b ⟶ c}
    {s' : b ⟶ c} {R' : a ⟶ b} (i : p ≅ P) (j : q ≅ Q) (k : r ≅ R) (l : o ≅ O)
    {x : q ≫ 𝟙 c ≅ s'} {z : s' ≅ Q} (hx : x ≪≫ z = ρ_ q ≪≫ j)
    {y : r ≫ 𝟙 b ≅ R'} {t : R' ≅ R} (hy : y ≪≫ t = ρ_ r ≪≫ k)
    {S : R' ≫ O ≅ P ≫ s'} {E : R ≫ O ≅ P ≫ Q}
    (hn : t.hom ▷ O ≫ E.hom = S.hom ≫ P ◁ z.hom) :
    whiskerRightIso (ρ_ p ≪≫ i) (q ≫ 𝟙 c) ≪≫ whiskerLeftIso P x ≪≫ S.symm ≪≫
        whiskerRightIso y.symm O ≪≫ whiskerLeftIso (r ≫ 𝟙 b) (l.symm ≪≫ (ρ_ o).symm) =
      whiskerRightIso (ρ_ p) (q ≫ 𝟙 c) ≪≫ (twoCells i j ≪≫ E.symm ≪≫ (twoCells k l).symm) ≪≫
        whiskerRightIso (ρ_ r).symm (o ≫ 𝟙 c) := by
  have hS : S.inv = P ◁ z.hom ≫ E.inv ≫ t.inv ▷ O := by
    have h := congrArg (fun m => S.inv ≫ m ≫ E.inv ≫ t.inv ▷ O) hn
    simpa using h
  have hx' : x.hom ≫ z.hom = (ρ_ q).hom ≫ j.hom := congrArg Iso.hom hx
  have hy' : t.inv ≫ y.inv = k.inv ≫ (ρ_ r).inv := congrArg Iso.inv hy
  refine Iso.ext ?_
  simp only [twoCells, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [hS]
  calc _ = (ρ_ p).hom ▷ (q ≫ 𝟙 c) ⊗≫ i.hom ▷ (q ≫ 𝟙 c) ⊗≫ P ◁ (x.hom ≫ z.hom) ⊗≫ E.inv ⊗≫
        (t.inv ≫ y.inv) ▷ O ⊗≫ (r ≫ 𝟙 b) ◁ (l.inv ≫ (ρ_ o).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = (ρ_ p).hom ▷ (q ≫ 𝟙 c) ⊗≫ (i.hom ▷ (q ≫ 𝟙 c) ≫ P ◁ (ρ_ q).hom) ⊗≫ P ◁ j.hom ⊗≫
        E.inv ⊗≫ (k.inv ▷ O ≫ r ◁ l.inv) ⊗≫ 𝟙 _ := by rw [hx', hy']; bicategory
    _ = _ := by rw [← whisker_exchange, ← whisker_exchange]; bicategory

end Abstract

section Monoidal

open Canon.SymmetricMonoidalBicategoryData (compTensorLeft_comp_id)
open Canon.HomFunctor (tensorHom₂_comp tensorHom₂_id compTensorLeft_natural_left
  compTensorLeft_natural_right)

variable {B : Type u₁} [Bicategory.{w, v} B] [Canon.SymmetricMonoidalBicategory B] (x : B)
  {a b c : B} {f F : a ⟶ b} {g G : b ⟶ c}

/-- A cell behind a letter from a composite. -/
theorem tensorHom₂_id_comp {h h' h'' : a ⟶ b} (η : h ⟶ h') (θ : h' ⟶ h'') :
    tensorHom₂ (𝟙 (𝟙 x)) (η ≫ θ) = tensorHom₂ (𝟙 (𝟙 x)) η ≫ tensorHom₂ (𝟙 (𝟙 x)) θ := by
  rw [← tensorHom₂_comp, Category.id_comp]

/-- Cells behind a letter compose. -/
theorem tensorIso_id_trans {h h' h'' : a ⟶ b} (η : h ≅ h') (θ : h' ≅ h'') :
    tensorIso (Iso.refl (𝟙 x)) η ≪≫ tensorIso (Iso.refl (𝟙 x)) θ =
      tensorIso (Iso.refl (𝟙 x)) (η ≪≫ θ) :=
  Iso.ext (tensorHom₂_id_comp x η.hom θ.hom).symm

/-- A letter in front of one 1-cell, changed along an isomorphism. -/
theorem lift_oneCell (i : f ≅ F) :
    (whiskerLeftIso _ (tensorId x b).symm ≪≫ compTensorLeft x f (𝟙 b)) ≪≫
        tensorIso (Iso.refl (𝟙 x)) (ρ_ f ≪≫ i) =
      ρ_ _ ≪≫ tensorIso (Iso.refl (𝟙 x)) i := by
  refine Iso.ext ?_
  have k := compTensorLeft_comp_id x f
  change (_ ≫ _) ≫ tensorHom₂ (𝟙 (𝟙 x)) ((ρ_ f).hom ≫ i.hom) = _ ≫ tensorHom₂ (𝟙 (𝟙 x)) i.hom
  rw [tensorHom₂_id_comp, ← k]
  simp only [whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]

/-- A letter in front of two 1-cells, changed along isomorphisms. -/
theorem lift_twoCells (i : f ≅ F) (j : g ≅ G) :
    (whiskerLeftIso _ (whiskerLeftIso _ (tensorId x c).symm ≪≫ compTensorLeft x g (𝟙 c)) ≪≫
          compTensorLeft x f (g ≫ 𝟙 c)) ≪≫
        tensorIso (Iso.refl (𝟙 x)) (twoCells i j) =
      twoCells (tensorIso (Iso.refl (𝟙 x)) i) (tensorIso (Iso.refl (𝟙 x)) j) ≪≫
        compTensorLeft x F G := by
  refine Iso.ext ?_
  have k := congrArg (fun z => tensorHom (𝟙 x) f ◁ z) (compTensorLeft_comp_id x g)
  change (_ ≫ _) ≫ tensorHom₂ (𝟙 (𝟙 x)) (f ◁ (ρ_ g).hom ≫ i.hom ▷ g ≫ F ◁ j.hom) =
    (tensorHom (𝟙 x) f ◁ (ρ_ (tensorHom (𝟙 x) g)).hom ≫
      tensorHom₂ (𝟙 (𝟙 x)) i.hom ▷ tensorHom (𝟙 x) g ≫
        tensorHom (𝟙 x) F ◁ tensorHom₂ (𝟙 (𝟙 x)) j.hom) ≫ _
  rw [tensorHom₂_id_comp, tensorHom₂_id_comp]
  simp only [Category.assoc, compTensorLeft_natural_right,
    reassoc_of% (compTensorLeft_natural_left x i.hom g),
    ← reassoc_of% (compTensorLeft_natural_right x f (ρ_ g).hom)]
  simp only [whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_hom]
  simp only [compTensorLeft, Canon.SymmetricMonoidalBicategoryData.tensorComp, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerLeft_comp, Category.assoc] at k ⊢
  rw [← reassoc_of% k]

/-- A cell behind a letter between two 1-cells, changed along isomorphisms. -/
theorem lift_conjugate {b' : B} {f' F' : a ⟶ b'} {g' G' : b' ⟶ c} (i : f ≅ F) (j : g ≅ G)
    (i' : f' ≅ F') (j' : g' ≅ G') (C : F ≫ G ≅ F' ≫ G') :
    (whiskerLeftIso _ (whiskerLeftIso _ (tensorId x c).symm ≪≫ compTensorLeft x g (𝟙 c)) ≪≫
          compTensorLeft x f (g ≫ 𝟙 c)).hom ≫
        tensorHom₂ (𝟙 (𝟙 x)) (twoCells i j ≪≫ C ≪≫ (twoCells i' j').symm).hom ≫
        (whiskerLeftIso _ (whiskerLeftIso _ (tensorId x c).symm ≪≫ compTensorLeft x g' (𝟙 c)) ≪≫
          compTensorLeft x f' (g' ≫ 𝟙 c)).inv =
      (twoCells (tensorIso (Iso.refl (𝟙 x)) i) (tensorIso (Iso.refl (𝟙 x)) j) ≪≫
        (compTensorLeft x F G ≪≫ tensorIso (Iso.refl (𝟙 x)) C ≪≫ (compTensorLeft x F' G').symm) ≪≫
        (twoCells (tensorIso (Iso.refl (𝟙 x)) i') (tensorIso (Iso.refl (𝟙 x)) j')).symm).hom := by
  have h₁ := congrArg Iso.hom (lift_twoCells x i j)
  have h₂ := congrArg Iso.inv (lift_twoCells x i' j')
  rw [Iso.trans_hom, Iso.trans_hom (α := twoCells _ _)] at h₁
  rw [Iso.trans_inv, Iso.trans_inv (α := twoCells _ _)] at h₂
  rw [Iso.trans_hom (α := twoCells i j), Iso.trans_hom (α := C), Iso.symm_hom, tensorHom₂_id_comp,
    tensorHom₂_id_comp, Category.assoc, Category.assoc]
  erw [h₂]
  erw [reassoc_of% h₁]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rfl

end Monoidal

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The pentagon at the head, in front of a nested product. -/
theorem headPentagon_nest (h : D.RigidityLaw)
    (hp : Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc)
    (L : List PUnit.{u + 1}) :
    Forest.HeadPentagon D.assoc (nest (letterValue D) L) := by
  have key := pants_pentagon_paths h (assocHead D) (fun L => matches_assocHead D h L) hp L
  have hT : ∀ L : List PUnit.{u + 1}, assocHead D L =
      twoCells (pantsLayerIso D (letter :: L)) (pantsLayerIso D L) ≪≫
        (Forest.pantsAssoc D.assoc (nest (letterValue D) L)).symm ≪≫
        (twoCells (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L))
          (pantsLayerIso D L)).symm := fun L => by
    simp only [assocHead, twoLayers, twoCells]
    congr 2
    refine Iso.ext ?_
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
    rw [Bicategory.whiskerLeft_comp]
    exact (whisker_exchange_assoc _ _ _).symm
  rw [hT, hT, exchange_pants_head] at key
  dsimp only [Word.liftCell, pathValue, Layers.eval, Layers.evalLift, Layers.lift] at key
  rw [lift_conjugate] at key
  rw [exchange_conjugate (pantsLayerIso D (letter :: letter :: L))
    (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L))
    (tensorIso (Iso.refl (𝟙 D.obj)) (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)))
    (pantsLayerIso D (letter :: L))
    (E := Forest.pantsHeadNat D.mul (Forest.pantsHead D.mul (nest (letterValue D) L)))
    (t := tensorIso (Iso.refl (𝟙 D.obj)) (tensorIso (Iso.refl (𝟙 D.obj))
      (ρ_ (layerValue D (.pants L)) ≪≫ pantsLayerIso D L)))
    (lift_oneCell D.obj (pantsLayerIso D L)) ?hy ?hn] at key
  case hy =>
    refine (Iso.trans_assoc _ _ _).trans ?_
    refine (congrArg (fun e => _ ≪≫ e) ((tensorIso_id_trans D.obj _ _).trans
      (congrArg (fun e => tensorIso (Iso.refl (𝟙 D.obj)) e)
        (lift_oneCell D.obj (pantsLayerIso D L))))).trans ?_
    exact lift_oneCell D.obj (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L))
  case hn =>
    exact pantsHeadNat_natural D.mul (ρ_ (layerValue D (.pants L)) ≪≫ pantsLayerIso D L).hom
  refine (congrArg (fun z => z) ?_).mp (pentagon_transfer (pantsLayerIso D (letter :: letter :: L))
    (pantsLayerIso D (letter :: L)) (pantsLayerIso D L)
    (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D (letter :: L)))
    (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L))
    (tensorIso (Iso.refl (𝟙 D.obj)) (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)))
    (Forest.pantsAssoc D.assoc (nest (letterValue D) L))
    (Forest.pantsAssoc D.assoc (nest (letterValue D) (letter :: L)))
    (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
      (Forest.pantsAssoc D.assoc (nest (letterValue D) L)))
    (Forest.pantsHeadNat D.mul (Forest.pantsHead D.mul (nest (letterValue D) L))) ?_)
  · rfl
  · rw [tensor_id_square, Iso.trans_symm, Iso.trans_symm,
      Canon.SymmetricMonoidalBicategoryData.tensorIso_symm, Iso.refl_symm,
      Iso.symm_symm_eq]
    rw [Iso.trans_assoc (compTensorLeft _ _ _)]
    simp only [letterValue, letter] at key ⊢
    dsimp only [Layer.eval] at key
    generalize (twoCells (pantsLayerIso D (PUnit.unit :: L)) (pantsLayerIso D L) ≪≫ _) = T₀,
      (twoCells (pantsLayerIso D (PUnit.unit :: PUnit.unit :: L))
        (pantsLayerIso D (PUnit.unit :: L)) ≪≫ _) = T₁,
      (twoCells (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D (PUnit.unit :: L)))
        (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)) ≪≫ _) = T₂,
      (twoCells (pantsLayerIso D (PUnit.unit :: PUnit.unit :: L))
        (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)) ≪≫ _) = T₃ at key ⊢
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom] at key ⊢
    calc _ = _ := by bicategory
      _ = _ := key
      _ = _ := by bicategory

/-- The pentagon at the head, in front of the slots of colours. -/
theorem headPentagon_slots (h : D.RigidityLaw)
    (hp : Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc) (q : ℕ) :
    Forest.HeadPentagon D.assoc (Forest.slots D.obj q) := by
  have e : ∀ q : ℕ, Forest.slots D.obj q =
      nest (letterValue.{w, v, u₁, 0} D) (List.replicate q letter) := fun q => by
    induction q with
    | zero => rfl
    | succ q ih => simp only [Forest.slots, List.replicate_succ, ih]
  rw [e]
  exact headPentagon_nest D h hp _

end BordismPresentation.Push
