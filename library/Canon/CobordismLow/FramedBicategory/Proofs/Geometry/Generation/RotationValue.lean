import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ClosedShadow
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.SlideCells
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Values
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.RotationNatural

/-!
# Rotations of standard circles as values

Let a pseudofunctor into framed points take a state, an elbow and an endomorphism of their middle
object to a standard state, to the evaluation and to a turned pair of lines. If the endomorphism
slides off both, the rotation of the standard circle is a value, whatever the chosen value of the
circle: rotations commute with every cell.

## Main results

* `CobordismLow.Generation.isListValue_rotationHom`.
-/

open CategoryTheory Bicategory

universe w v u

noncomputable section

namespace CobordismLow.Generation

open FramedModel

variable {X : FramedPoints} (hX : FramedPoints.empty = X)

/-- A rotation read at equal objects is made of any slides of turned lines along the elbows. -/
theorem map_rotationHom_eq_of_slides {Y : FramedPoints} (hY : (pairEnd : FramedPoints) = Y)
    (n k : ℤ) {S : X ⟶ Y} {E : Y ⟶ X} {Q : Y ⟶ Y} (hS : HEq S (stateArrow n))
    (hE : HEq E evArrow) (q : (endsFunctor hY).obj (FramedBordism.turnedLine pairEnd k) ≅ Q)
    (I : E ≅ Q ≫ E) (J : S ≫ Q ≅ S) :
    ∃ w : (endsFunctor hX).obj (circleTurn n) = S ≫ E,
      (endsFunctor hX).map (FramedBordism.rotationHom rfl rfl (circleTurn n) k) =
        eqToHom w ≫ (S ◁ I.hom ≫ (α_ S Q E).inv ≫ J.hom ▷ E) ≫ eqToHom w.symm := by
  subst hX hY
  obtain rfl := eq_of_heq hS
  obtain rfl := eq_of_heq hE
  exact ⟨rfl, (rotationHom_eq_of_slides n k q I J).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- A rotation is the same read through any identification with its circle. -/
theorem map_rotationHom_conj (n k : ℤ) {P : X ⟶ X}
    (φ ψ : P ≅ (endsFunctor hX).obj (circleTurn n)) :
    φ.hom ≫ (endsFunctor hX).map (FramedBordism.rotationHom rfl rfl (circleTurn n) k) ≫ φ.inv =
      ψ.hom ≫ (endsFunctor hX).map (FramedBordism.rotationHom rfl rfl (circleTurn n) k) ≫
        ψ.inv := by
  subst hX
  have h := FramedBordism.rotationHom_comp (X := FramedPoints.empty) (Y := FramedPoints.empty)
    rfl rfl k (ψ.inv ≫ φ.hom : circleTurn n ⟶ circleTurn n)
  rw [← cancel_epi ψ.inv, ← cancel_mono φ.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm.trans h.symm

variable {B : Type u} [Bicategory.{w, v} B] {F : Pseudofunctor B FramedPoints} {a p : B}

/-- Slides of a turned pair of lines make the rotation of a standard circle a value between
lists of circles. -/
theorem isListValue_rotationHom (ha : FramedPoints.empty = F.obj a)
    (hp : (pairEnd : FramedPoints) = F.obj p) {σ : ℤ → (a ⟶ a)}
    (e : ∀ n, F.map (σ n) ≅ (endsFunctor ha).obj (circleTurn n)) (n k : ℤ)
    {s : a ⟶ p} {e₀ : p ⟶ a} {t : p ⟶ p} (hσ : Nonempty (σ n ≅ s ≫ e₀))
    {S : F.obj a ⟶ F.obj p} (hS : HEq S (stateArrow n)) (hs : Nonempty (F.map s ≅ S))
    {E : F.obj p ⟶ F.obj a} (hE : HEq E evArrow) (he : Nonempty (F.map e₀ ≅ E))
    (ht : Nonempty (F.map t ≅ (endsFunctor hp).obj (FramedBordism.turnedLine pairEnd k)))
    (hev : Nonempty (t ≫ e₀ ≅ e₀)) (hst : Nonempty (s ≫ t ≅ s)) :
    IsListValue F σ e
      ((endsFunctor ha).map (FramedBordism.rotationHom rfl rfl (circleTurn n) k)) := by
  obtain ⟨c⟩ := hσ
  obtain ⟨is⟩ := hs
  obtain ⟨ie⟩ := he
  obtain ⟨q⟩ := ht
  obtain ⟨σ₁⟩ := hev
  obtain ⟨σ₂⟩ := hst
  obtain ⟨I, J, y, hy⟩ := exists_slides_isValue (F := F) (s := fun _ : Unit ↦ s)
    (fun _ ↦ is) ie () q σ₁.symm σ₂
  obtain ⟨w, hw⟩ := map_rotationHom_eq_of_slides ha hp n k hS hE (Iso.refl _) I J
  refine isListValue_singleton ⟨c.hom ≫ y ≫ c.inv, ?_⟩
  rw [map_rotationHom_conj ha n k (e n)
    (F.map₂Iso c ≪≫ circleIso (fun _ : Unit ↦ is) ie () ≪≫ eqToIso w.symm), hw,
    F.map₂_comp, F.map₂_comp, hy]
  simp

end CobordismLow.Generation
