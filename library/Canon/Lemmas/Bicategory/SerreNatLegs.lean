/-
The naturality 2-cell of the Serre automorphisms is natural in the 1-cell.
-/
import Canon.Lemmas.Bicategory.DualityFull

/-!
# Naturality of the 2-cell `s_f` in the 1-cell `f`

The naturality 2-cell `s_f : S_Y ∘ f ⇒ f ∘ S_X` of the Serre automorphisms is pasted from a
transport of the duality data of `X` to those of `Y` along `f`.  Let `φ : f ⇒ f₂` be a 2-cell
and let transports along `f` and along `f₂` be given whose 1-cells between the duals are joined
by a 2-cell that, together with `φ`, carries one comparison of the evaluations to the other.
Then `s_f` and `s_{f₂}` commute with `φ`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong

open MonoidalBicategory

variable {C : SymMonBicat.{w, v, u}} {D D' : C.AdjointDualPair}
  {f f₂ : D.pair.left ⟶ D'.pair.left} (T : D.TransportAlong D' f)
  (T₂ : D.TransportAlong D' f₂) (φ : f ⟶ f₂) (θ : T.right ⟶ T₂.right)
  (h : T.evIso.hom ≫ C.monoidal.tensor.map₂ (φ ×ₘ θ) ▷ D'.pair.ev = T₂.evIso.hom)

include h

theorem evIso_inv_of_legs :
    T.evIso.inv = C.monoidal.tensor.map₂ (φ ×ₘ θ) ▷ D'.pair.ev ≫ T₂.evIso.inv := by
  rw [Iso.eq_comp_inv, Iso.inv_comp_eq]
  exact h.symm

theorem evRIso_hom_of_legs :
    T.evRIso.hom = D.evR ◁ C.monoidal.tensor.map₂ (φ ×ₘ θ) ≫ T₂.evRIso.hom := by
  have e : T.evIso.inv ≫ (ρ_ D.pair.ev).inv =
      C.monoidal.tensor.map₂ (φ ×ₘ θ) ▷ D'.pair.ev ≫ (T₂.evIso.inv ≫ (ρ_ D.pair.ev).inv) ≫
        D.pair.ev ◁ 𝟙 (𝟙 C.monoidal.tensorUnit.unit) := by
    rw [evIso_inv_of_legs T T₂ φ θ h]
    simp
  have m := T.mate
  rw [e, mateEquiv_whisker, ← T₂.mate] at m
  exact (cancel_mono (λ_ D'.evR).inv).1 (by simpa using m)

/-- The squares of the right adjoints of two transports joined by 2-cells. -/
theorem evRSq_legs :
    𝟙 (𝟙 C.monoidal.tensorUnit.unit) ▷ D'.evR ≫ T₂.evRSq.hom =
      T.evRSq.hom ≫ D.evR ◁ C.monoidal.tensor.map₂ (φ ×ₘ θ) := by
  have e := evRIso_hom_of_legs T T₂ φ θ h
  have e' : T₂.evRIso.inv = T.evRIso.inv ≫ D.evR ◁ C.monoidal.tensor.map₂ (φ ×ₘ θ) := by
    rw [Iso.eq_inv_comp, Iso.comp_inv_eq]
    exact e
  simp only [evRSq, Iso.trans_hom, Iso.symm_hom, e', id_whiskerRight, Category.id_comp,
    Category.assoc]

/-- The squares of the evaluations of two transports joined by 2-cells. -/
theorem evSq_legs :
    C.monoidal.tensor.map₂ (φ ×ₘ θ) ▷ D'.pair.ev ≫ T₂.evSq.hom =
      T.evSq.hom ≫ D.pair.ev ◁ 𝟙 (𝟙 C.monoidal.tensorUnit.unit) := by
  simp only [evSq, Iso.trans_hom, Iso.symm_hom, evIso_inv_of_legs T T₂ φ θ h, whiskerLeft_id,
    Category.comp_id, Category.assoc]

/-- The naturality 2-cells of the Serre automorphisms commute with a 2-cell `φ : f ⇒ f₂`, when
they are formed with transports along `f` and along `f₂` whose 1-cells between the duals are
joined by a 2-cell that, together with `φ`, carries the comparison of the evaluations of the
first to that of the second. -/
theorem serreNaturality_legs :
    φ ▷ D'.serre ≫ T₂.serreNaturality.hom = T.serreNaturality.hom ≫ D.serre ◁ φ := by
  refine sqPaste2_legs
    (μ₁ := C.monoidal.tensor.map₂ (φ ×ₘ 𝟙 (𝟙 C.monoidal.tensorUnit.unit))) ?_
    (sqPaste2_legs (μ₁ := C.monoidal.tensor.map₂ (φ ×ₘ C.monoidal.tensor.map₂ (φ ×ₘ θ))) ?_
      (sqPaste5_legs
        (μ₁ := C.monoidal.tensor.map₂ (C.monoidal.tensor.map₂ (φ ×ₘ φ) ×ₘ θ))
        (μ₂ := C.monoidal.tensor.map₂ (C.monoidal.tensor.map₂ (φ ×ₘ φ) ×ₘ θ))
        (μ₃ := C.monoidal.tensor.map₂ (φ ×ₘ C.monoidal.tensor.map₂ (φ ×ₘ θ)))
        (μ₄ := C.monoidal.tensor.map₂ (φ ×ₘ 𝟙 (𝟙 C.monoidal.tensorUnit.unit)))
        ?_ ?_ ?_ ?_ ?_))
  · exact C.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality φ
  · exact C.monoidal.tensorNat_legs (sqId_symm_legs φ) (evRSq_legs T T₂ φ θ h)
  · exact C.monoidal.associator.inv.naturality_naturality
      (f := (f ×ₘ f) ×ₘ T.right) (g := (f₂ ×ₘ f₂) ×ₘ T₂.right) ((φ ×ₘ φ) ×ₘ θ)
  · exact C.monoidal.tensorNat_legs
      (C.symmetric.braiding.hom.naturality_naturality (f := f ×ₘ f) (g := f₂ ×ₘ f₂)
        (φ ×ₘ φ)) (sqId_symm_legs θ)
  · exact C.monoidal.associator.hom.naturality_naturality
      (f := (f ×ₘ f) ×ₘ T.right) (g := (f₂ ×ₘ f₂) ×ₘ T₂.right) ((φ ×ₘ φ) ×ₘ θ)
  · exact C.monoidal.tensorNat_legs (sqId_symm_legs φ) (evSq_legs T T₂ φ θ h)
  · exact C.monoidal.tensorUnit.rightUnitor.hom.naturality_naturality φ

end CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong
