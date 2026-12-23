import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.HeadInsertion
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.HeadRemoval
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.SwapSlides

/-!
# Interchanges with paths

The interchanges of an exchange, of an insertion and of a removal with a path are members of a
congruence as soon as those with its layers are, and may be checked on any path to which a member
leads.

## Main definitions

* `CobordismLow.slidePathIso`: the interchange of an exchange with a path.

## Main results

* `CobordismLow.mem_slidePathIso_cons`, `CobordismLow.mem_slidePathIso_transfer`, and the same
  for `insertPathIso` and `removePathIso`.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {G : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- A natural family of squares, conjugated by comparisons of its sides. -/
theorem square_follow {B : Type u} [Bicategory.{w, v} B] {x x' y y' : B} {S : x ⟶ y}
    {S' : x' ⟶ y'} {F F' A₀ B₀ : x ⟶ x'} {H H' C₀ D₀ : y ⟶ y'} {t t' : x ⟶ y'}
    (A : A₀ ≅ F) (A' : C₀ ≅ H) (B' : B₀ ≅ F') (D : D₀ ≅ H') (W : BicatSquare S S' F H)
    (W' : BicatSquare S S' F' H') (E : t ≅ A₀ ≫ S' ≫ 𝟙 y') (E' : t' ≅ B₀ ≫ S' ≫ 𝟙 y')
    (k : F ≅ F') (l : H ≅ H') (h : BicatSquare.IsNatural W W' k.hom l.hom) :
    whiskerLeftIso S D ≪≫ W'.symm ≪≫ whiskerRightIso B'.symm S' ≪≫
        whiskerLeftIso B₀ (ρ_ S').symm ≪≫ E'.symm =
      whiskerLeftIso S (A' ≪≫ l ≪≫ D.symm).symm ≪≫
        (whiskerLeftIso S A' ≪≫ W.symm ≪≫ whiskerRightIso A.symm S' ≪≫
          whiskerLeftIso A₀ (ρ_ S').symm ≪≫ E.symm) ≪≫
        (E ≪≫ whiskerRightIso (A ≪≫ k ≪≫ B'.symm) _ ≪≫ E'.symm) := by
  simp only [BicatSquare.IsNatural] at h
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  calc
    _ = S ◁ D.hom ≫ S ◁ l.inv ≫ W.inv ≫ k.hom ▷ S' ≫ B'.inv ▷ S' ≫ B₀ ◁ (ρ_ S').inv ≫
        E'.inv := by
      have h' : W.inv ≫ k.hom ▷ S' = S ◁ l.hom ≫ W'.inv := by
        rw [Iso.inv_comp_eq, ← reassoc_of% h]
        simp
      rw [reassoc_of% h', ← whiskerLeft_comp_assoc S l.inv, Iso.inv_hom_id]
      simp
    _ = _ := by simp

section Slide

variable (x y : O)

/-- An exchange commutes with a path further to the right. -/
def slidePathIso {L L' : List O} (q : Layers G L L') :
    (Layers.cons (.swap x y L) ((q.lift x).lift y)).eval obj hom ≅
      (((q.lift y).lift x).append (.single (.swap x y L'))).eval obj hom :=
  whiskerLeftIso _ (PathReading.liftTwiceIso y x q) ≪≫
    (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (q.eval obj hom)).symm ≪≫
    whiskerRightIso (PathReading.liftTwiceIso x y q).symm _ ≪≫ whiskerLeftIso _ (ρ_ _).symm ≪≫
    (((q.lift y).lift x).evalAppend obj hom (.single (.swap x y L'))).symm

/-- The cell of the empty path is trivial. -/
theorem slidePathIso_nil (L : List O) :
    slidePathIso (obj := obj) (hom := hom) x y (.nil L) = Iso.refl _ := by
  ext
  simp only [slidePathIso, Layers.evalAppend, swapHeadNat_id]
  have e : ∀ z z' : O, PathReading.liftTwiceIso (obj := obj) (layerHom := hom) z z' (Layers.nil L) =
      (tensorIso (Iso.refl _) (tensorId (obj z') (nest obj L)) ≪≫
        tensorId (obj z) (tensorObj (obj z') (nest obj L))).symm := fun z z' => Iso.ext rfl
  rw [e, e]
  generalize tensorIso (Iso.refl (𝟙 (obj x))) (tensorId (obj y) (nest obj L)) ≪≫
    tensorId (obj x) (tensorObj (obj y) (nest obj L)) = T
  generalize tensorIso (Iso.refl (𝟙 (obj y))) (tensorId (obj x) (nest obj L)) ≪≫
    tensorId (obj y) (tensorObj (obj x) (nest obj L)) = T'
  simp [Layers.eval, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The cell of a path begins with the slide of its first layer. -/
theorem slidePathIso_cons {L L' L'' : List O} (f : Layer G L L') (p : Layers G L' L'') :
    slidePathIso (obj := obj) (hom := hom) x y (.cons f p) =
      ((Layers.cons (.swap x y L) (.single (.cons y (.cons x f)))).evalAppend obj hom
          ((p.lift x).lift y) ≪≫
        whiskerRightIso ((Move.slide x y f).eval obj hom) _ ≪≫
        ((Layers.cons (.cons x (.cons y f)) (.single (.swap x y L'))).evalAppend obj hom
          ((p.lift x).lift y)).symm) ≪≫
      whiskerLeftIso ((Layer.cons x (Layer.cons y f)).eval obj hom) (slidePathIso x y p) := by
  simp only [slidePathIso]
  rw [PathReading.liftTwiceIso_cons, PathReading.liftTwiceIso_cons]
  exact PathReading.swapPath_conj _ _ _ _ _ _ _ _
    (swapHeadNat_symm_paste (obj x) (obj y) (f.eval obj hom) (p.eval obj hom))

/-- The cell of a single layer is its slide. -/
theorem slidePathIso_single {L L' : List O} (f : Layer G L L') :
    slidePathIso (obj := obj) (hom := hom) x y (.single f) = (Move.slide x y f).eval obj hom := by
  refine (slidePathIso_cons x y f (.nil L')).trans ?_
  rw [slidePathIso_nil]
  ext
  simp [Layers.evalAppend, Move.eval, whiskerLeftIso, whiskerRightIso]

/-- A cell between two paths, behind two letters. -/
theorem liftTwice_cell (z z' : O) {L L' : List O} {p q : Layers G L L'}
    (κ : p.eval obj hom ≅ q.eval obj hom) :
    (p.lift z').evalLift obj hom z ≪≫
        tensorIso (Iso.refl _) (p.evalLift obj hom z' ≪≫ tensorIso (Iso.refl _) κ ≪≫
          (q.evalLift obj hom z').symm) ≪≫ ((q.lift z').evalLift obj hom z).symm =
      PathReading.liftTwiceIso z z' p ≪≫
        tensorIso (Iso.refl _) (tensorIso (Iso.refl _) κ) ≪≫
        (PathReading.liftTwiceIso z z' q).symm := by
  ext
  simp only [PathReading.liftTwiceIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, tensorIso,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  congr 1
  erw [← reassoc_of% HomFunctor.tensorHom₂_comp, ← reassoc_of% HomFunctor.tensorHom₂_comp]
  simp

/-- The cell of a path follows a cell of the path. -/
theorem slidePathIso_natural {L L' : List O} {p q : Layers G L L'}
    (κ : p.eval obj hom ≅ q.eval obj hom) :
    slidePathIso x y q =
      whiskerLeftIso _ ((p.lift x).evalLift obj hom y ≪≫
        tensorIso (Iso.refl _) (p.evalLift obj hom x ≪≫ tensorIso (Iso.refl _) κ ≪≫
          (q.evalLift obj hom x).symm) ≪≫ ((q.lift x).evalLift obj hom y).symm).symm ≪≫
      slidePathIso x y p ≪≫
      (((p.lift y).lift x).evalAppend obj hom (.single (.swap x y L')) ≪≫
        whiskerRightIso ((p.lift y).evalLift obj hom x ≪≫
          tensorIso (Iso.refl _) (p.evalLift obj hom y ≪≫ tensorIso (Iso.refl _) κ ≪≫
            (q.evalLift obj hom y).symm) ≪≫ ((q.lift y).evalLift obj hom x).symm) _ ≪≫
        (((q.lift y).lift x).evalAppend obj hom _).symm) := by
  rw [liftTwice_cell, liftTwice_cell]
  exact square_follow _ _ _ _ _ _ _ _ _ _
    (swapHeadNat_natural (𝟙 (𝟙 (obj x))) (𝟙 (𝟙 (obj y))) κ.hom)

end Slide

variable {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj hom ≅ q.eval obj hom) → Prop}
  (h : IsLayerCongruence (obj := obj) (hom := hom) P)

include h

/-- An exchange slides past a path if it slides past its first layer and past the rest. -/
theorem mem_slidePathIso_cons (x y : O) {L L' L'' : List O} {f : Layer G L L'}
    {p : Layers G L' L''} (hf : P ((Move.slide x y f).eval obj hom))
    (hp : P (slidePathIso x y p)) :
    P (slidePathIso x y (.cons f p)) := by
  rw [slidePathIso_cons]
  exact h.trans (h.append ((p.lift x).lift y) hf) (h.prepend (.cons x (.cons y f)) hp)

/-- An exchange slides past every path to which a member leads from one it slides past. -/
theorem mem_slidePathIso_transfer (x y : O) {L L' : List O} {p q : Layers G L L'}
    {κ : p.eval obj hom ≅ q.eval obj hom} (hκ : P κ) (hp : P (slidePathIso x y p)) :
    P (slidePathIso x y q) := by
  rw [slidePathIso_natural x y κ]
  exact h.trans (h.symm (h.prepend (.swap x y L) (h.lift y (h.lift x hκ))))
    (h.trans hp (h.append (.single (.swap x y L')) (h.lift x (h.lift y hκ))))

variable {a b : O}

section Insertion

variable {c : unit ⟶ tensorObj (obj a) (obj b)} {ins : ∀ L, G L (a :: b :: L)}
  {η : ∀ L, hom (ins L) ≅ coevHead c (nest obj L)}

/-- An insertion commutes with a path if it does with its first layer and with the rest. -/
theorem mem_insertPathIso_cons {L L' L'' : List O} {f : Layer G L L'} {p : Layers G L' L''}
    (hf : P (insertInterchange η f)) (hp : P (insertPathIso η p)) :
    P (insertPathIso η (.cons f p)) := by
  rw [insertPathIso_cons]
  exact h.trans (h.prepend f hp) (h.append ((p.lift b).lift a) hf)

/-- An insertion commutes with every path to which a member leads from one it commutes with. -/
theorem mem_insertPathIso_transfer {L L' : List O} {p q : Layers G L L'}
    {κ : p.eval obj hom ≅ q.eval obj hom} (hκ : P κ) (hp : P (insertPathIso η p)) :
    P (insertPathIso η q) := by
  rw [insertPathIso_natural η κ]
  exact h.trans (h.symm (h.append (.single (.of (ins L'))) hκ))
    (h.trans hp (h.prepend (.of (ins L)) (h.lift a (h.lift b hκ))))

end Insertion

section Removal

variable {e : tensorObj (obj a) (obj b) ⟶ unit} {rem : ∀ L, G (a :: b :: L) L}
  {ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L)}

/-- A removal commutes with a path if it does with its first layer and with the rest. -/
theorem mem_removePathIso_cons {L L' L'' : List O} {f : Layer G L L'} {p : Layers G L' L''}
    (hf : P (removeInterchange ε f)) (hp : P (removePathIso ε p)) :
    P (removePathIso ε (.cons f p)) := by
  rw [removePathIso_cons]
  exact h.trans (h.prepend (.cons a (.cons b f)) hp) (h.append p hf)

/-- A removal commutes with every path to which a member leads from one it commutes with. -/
theorem mem_removePathIso_transfer {L L' : List O} {p q : Layers G L L'}
    {κ : p.eval obj hom ≅ q.eval obj hom} (hκ : P κ) (hp : P (removePathIso ε p)) :
    P (removePathIso ε q) := by
  rw [removePathIso_natural ε κ]
  exact h.trans (h.symm (h.append (.single (.of (rem L'))) (h.lift a (h.lift b hκ))))
    (h.trans hp (h.prepend (.of (rem L)) hκ))

end Removal

end CobordismLow
