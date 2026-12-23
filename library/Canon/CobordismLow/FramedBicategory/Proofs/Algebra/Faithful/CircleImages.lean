import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Moves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation

/-!
# The values of the powers of the Serre automorphism in a model

The endomorphism of a state is determined by the state, and a circle is a closed state. So where
the right adjoint of the evaluation has the value of the coevaluation followed by the first member
of an additive family of endomorphisms, the powers of the Serre automorphism have the values of
the members of that family.

## Main results

* `CobordismLow.FullyDualData.nonempty_iso_of_coev_comp`: a state determines its endomorphism.
* `CobordismLow.FullyDualData.nonempty_circle_iso_state_comp_ev`: the circles as closed states.
* `CobordismLow.FreeFramed.nonempty_evalHom_serrePow_iso`: the values of the powers of the Serre
  automorphism.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace CobordismLow

open Canon Canon.SymmetricMonoidalBicategoryData Canon.ClassCategory

section Braided

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- With one zigzag trivial, an endomorphism is determined by the coevaluation followed by it. -/
theorem eq_of_coev_comp {a b : C} (e : a ⊗ b ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ a ⊗ b)
    (hz : (ρ_ a).inv ≫ a ◁ (c ≫ (β_ a b).hom) ≫ (α_ a b a).inv ≫ e ▷ a ≫ (λ_ a).hom = 𝟙 a)
    {f h : a ⟶ a} (eq : c ≫ f ▷ b = c ≫ h ▷ b) : f = h := by
  have back : ∀ k : a ⟶ a, k = (ρ_ a).inv ≫ a ◁ ((c ≫ k ▷ b) ≫ (β_ a b).hom) ≫
      (α_ a b a).inv ≫ e ▷ a ≫ (λ_ a).hom := fun k => by
    rw [Category.assoc, BraidedCategory.braiding_naturality_left, ← Category.assoc]
    calc k = ((ρ_ a).inv ≫ a ◁ (c ≫ (β_ a b).hom) ≫ (α_ a b a).inv ≫ e ▷ a ≫ (λ_ a).hom) ≫ k := by
          rw [hz, Category.id_comp]
      _ = 𝟙 _ ⊗≫ a ◁ (c ≫ (β_ a b).hom) ⊗≫ (e ▷ a ≫ 𝟙_ C ◁ k) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [back f, back h, eq]

end Braided

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

namespace FullyDualData

variable (D : FullyDualData M)

/-- An endomorphism of the object is determined by the coevaluation followed by it. -/
theorem nonempty_iso_of_coev_comp {f h : D.plus ⟶ D.plus}
    (e : Nonempty (D.coev ≫ tensorHom f (𝟙 D.minus) ≅ D.coev ≫ tensorHom h (𝟙 D.minus))) :
    Nonempty (f ≅ h) := by
  obtain ⟨e⟩ := e
  exact nonempty_iso (eq_of_coev_comp (a := (⟨D.plus⟩ : ClassCategory M)) (b := ⟨D.minus⟩)
    (cls D.ev) (cls D.coev) (cls_eq D.dualData.zigzag.some) (f := cls f) (h := cls h) (cls_eq e))

open Bicategory

/-- A circle is the state of one turn less, closed by the evaluation. -/
theorem nonempty_circle_iso_state_comp_ev {S : SlidPowers D.ev} {q : ℤ}
    (hS : Nonempty (S.pow (q, 0) ≅ tensorHom (D.serrePow q) (𝟙 D.minus))) :
    Nonempty (S.circle D.adjLeft q ≅ D.state (q - 1) ≫ D.ev) := by
  obtain ⟨s⟩ := hS
  obtain ⟨l⟩ := D.nonempty_evLeft_iso_state
  obtain ⟨m⟩ := D.nonempty_state_shift (-1) q
  exact ⟨whiskerRightIso (whiskerRightIso l _ ≪≫ whiskerLeftIso _ s ≪≫ m ≪≫
    eqToIso (congrArg D.state (neg_add_eq_sub 1 q))) D.ev⟩

end FullyDualData

namespace FreeFramed

open Bicategory

open Canon.SymmetricMonoidalPresentation.Free

variable (I : presentation.Model M)

/-- Where the right adjoint of the evaluation has the value of the coevaluation followed by the
first member of an additive family of endomorphisms, the powers of the Serre automorphism have the
values of the members. -/
theorem nonempty_evalHom_serrePow_iso {ℓ : ℤ → (I.obj .plus ⟶ I.obj .plus)}
    (h₀ : Nonempty (ℓ 0 ≅ 𝟙 _)) (step : ∀ n, Nonempty (ℓ n ≫ ℓ 1 ≅ ℓ (n + 1)))
    (hR : Nonempty ((FullyDualData.ofModel I).evRight ≅
      (FullyDualData.ofModel I).coev ≫ tensorHom (ℓ 1) (𝟙 (I.obj .minus)))) (n : ℤ) :
    Nonempty ((evalPseudofunctor I).map (universalData.serrePow n) ≅ ℓ n) := by
  let D := FullyDualData.ofModel I
  let J := evalPseudofunctor I
  obtain ⟨r⟩ := universalData.nonempty_evRight_iso.map J.map₂Iso
  obtain ⟨r'⟩ := hR
  obtain ⟨s⟩ : Nonempty (ℓ 1 ≅ J.map universalData.serre) :=
    D.nonempty_iso_of_coev_comp ⟨r'.symm ≪≫ r⟩
  obtain ⟨u⟩ := universalData.nonempty_serre_comp_serreInv.map J.map₂Iso
  obtain ⟨c⟩ := universalData.nonempty_serreInv_comp_serre.map J.map₂Iso
  obtain ⟨i⟩ := nonempty_iso_powOf h₀ step ⟨u⟩ ⟨c⟩ ⟨s⟩ n
  obtain ⟨j⟩ := nonempty_iso_powOf (P := fun n => J.map (universalData.serrePow n))
    ⟨J.mapId _⟩
    (fun m => (universalData.nonempty_serrePow_add m 1).map J.map₂Iso) ⟨u⟩ ⟨c⟩
    ⟨J.map₂Iso (λ_ universalData.serre)⟩ n
  exact ⟨j ≪≫ i.symm⟩

end FreeFramed

end CobordismLow
