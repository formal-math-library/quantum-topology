/-
An arc hooked by two arcs is a hook on the band of the two.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.PairArcs

/-!
# Two hooks on one arc

An arc from below whose first leg is hooked by an arc is a hook from below on the first leg of
that arc.  So an arc hooked by two arcs, one above the other, hooks from below the band of their
first legs, after the second legs have passed.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.pairCap`, `shufflePair`, `bandGadget`, `cohookStrands`.

## Main results

* `FiniteTypeFoundations.LinkedRings.cups_hookArcs`: one hook.
* `FiniteTypeFoundations.LinkedRings.hookArcs_hookArcs`: two hooks.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- The cap of two parallel arcs. -/
def pairCap : (s ⊗ s) ⊗ (s' ⊗ s') ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ s ◁ ev ▷ s' ⊗≫ ev

/-- The second arc passes inside the first. -/
def shufflePair (s s' : C) : (s ⊗ s') ⊗ (s ⊗ s') ⟶ (s ⊗ s) ⊗ (s' ⊗ s') :=
  𝟙 _ ⊗≫ s ◁ (β_ (s ⊗ s') s').inv ⊗≫ 𝟙 _

/-- A band, with what closes it, hooked from below by an arc. -/
def bandGadget {a a' : C} (c : a ⊗ a' ⟶ 𝟙_ C) : a ⊗ a' ⟶ s ⊗ s' :=
  cohookBand η a ▷ a' ≫ (α_ (s ⊗ s') a a').hom ≫ (s ⊗ s') ◁ c ≫ (ρ_ (s ⊗ s')).hom

/-- The hook moves to the other arc. -/
theorem cups_hookArcs :
    (ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ≫ hookArcs ev = bandGadget η ev := by
  have h : (ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ⊗≫ s ◁ clasp false s' s ▷ s' ⊗≫
      ev ▷ (s ⊗ s') ≫ (λ_ (s ⊗ s')).hom =
      (λ_ (s ⊗ s')).inv ≫ η ▷ (s ⊗ s') ⊗≫ s ◁ clasp false s' s ▷ s' ⊗≫
        (s ⊗ s') ◁ ev ≫ (ρ_ (s ⊗ s')).hom :=
    @claspArcs_eq C _ _ (reverseBraiding C) s s' η ev
  calc _ = (ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ⊗≫ s ◁ clasp false s' s ▷ s' ⊗≫
        ev ▷ (s ⊗ s') ≫ (λ_ (s ⊗ s')).hom := by
        simp only [hookArcs, hookBand]; monoidal
    _ = _ := by rw [h]; simp only [bandGadget, cohookBand]; monoidal

/-- **Two hooks on one arc are a hook on the band of both.** -/
theorem hookArcs_hookArcs :
    (s ⊗ s') ◁ ((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ≫ hookArcs ev) ≫ hookArcs ev =
      shufflePair s s' ≫ bandGadget η (pairCap ev) := by
  obtain ⟨K, hK⟩ : ∃ K : s' ⊗ (s ⊗ s') ⟶ s',
      K = 𝟙 _ ⊗≫ clasp false s' s ▷ s' ⊗≫ (s' ◁ ev ≫ (ρ_ s').hom) := ⟨_, rfl⟩
  have hgad : bandGadget η ev = (λ_ _).inv ≫ η ▷ (s ⊗ s') ⊗≫ s ◁ K := by
    simp only [bandGadget, cohookBand, hK]; monoidal
  have hsplit : clasp false s' (s ⊗ s) = 𝟙 _ ⊗≫ (β_ s s').inv ▷ s ⊗≫
      s ◁ clasp false s' s ⊗≫ (β_ s' s).inv ▷ s ⊗≫ 𝟙 _ := by
    simp only [clasp, BraidedCategory.braiding_tensor_left_inv,
      BraidedCategory.braiding_tensor_right_inv]
    monoidal
  have hcap : (β_ s' s).inv ▷ s' ⊗≫ s' ◁ ev ≫ (ρ_ s').hom =
      𝟙 ((s ⊗ s') ⊗ s') ⊗≫ s ◁ (β_ s' s').hom ⊗≫ ev ▷ s' ≫ (λ_ s').hom :=
    @cap_pass C _ _ (reverseBraiding C) s s' ev s'
  have hK' : (s ⊗ s') ◁ bandGadget η ev ≫ hookArcs ev =
      𝟙 _ ⊗≫ ((s ⊗ s') ◁ η ≫ hookArcs ev) ▷ (s ⊗ s') ⊗≫ s ◁ K := by
    rw [hgad]
    calc _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ η ▷ (s ⊗ s') ⊗≫
          ((((s ⊗ s') ⊗ s) ◁ K) ≫ hookBand ev s ▷ s') ⊗≫ 𝟙 _ := by
          simp only [hookArcs]; monoidal
      _ = _ := by rw [whisker_exchange]; simp only [hookArcs]; monoidal
  rw [cups_hookArcs, hK']
  have hflip : (s ⊗ s') ◁ η ≫ hookArcs ev = (ρ_ _).hom ≫ bandGadget η ev := by
    rw [← cups_hookArcs]; simp
  rw [hflip]
  symm
  calc shufflePair s s' ≫ bandGadget η (pairCap ev)
      = 𝟙 _ ⊗≫ (s ◁ (β_ (s ⊗ s') s').inv ⊗≫ ((λ_ (s ⊗ s)).inv ≫ η ▷ (s ⊗ s)) ▷ (s' ⊗ s')) ⊗≫
          s ◁ (clasp false s' (s ⊗ s) ▷ (s' ⊗ s')) ⊗≫ (s ⊗ s') ◁ pairCap ev ⊗≫ 𝟙 _ := by
        simp only [shufflePair, bandGadget, cohookBand]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (s ◁ (β_ (s ⊗ s') s').inv) ≫ η ▷ (s ⊗ ((s ⊗ s') ⊗ s'))) ⊗≫
          s ◁ (clasp false s' (s ⊗ s) ▷ (s' ⊗ s')) ⊗≫ (s ⊗ s') ◁ pairCap ev ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (s ⊗ (s' ⊗ (s ⊗ s'))) ⊗≫
          s ◁ ((s' ⊗ s) ◁ (β_ (s ⊗ s') s').inv ≫ (β_ s s').inv ▷ ((s ⊗ s') ⊗ s')) ⊗≫
          s ◁ (s ◁ (clasp false s' s ▷ s')) ▷ s' ⊗≫
          (s ◁ ((β_ s' s).inv ▷ (s ⊗ s')) ▷ s') ⊗≫ s ◁ (s' ⊗ s) ◁ ev ▷ s' ⊗≫
          s ◁ s' ◁ ev ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, hsplit]; simp only [pairCap]; monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (s ⊗ (s' ⊗ (s ⊗ s'))) ⊗≫ s ◁ (β_ s s').inv ▷ (s' ⊗ (s ⊗ s')) ⊗≫
          s ◁ s ◁ (s' ◁ (β_ (s ⊗ s') s').inv ⊗≫ clasp false s' s ▷ s' ▷ s') ⊗≫
          s ◁ (((β_ s' s).inv ▷ (s ⊗ s') ≫ (s' ⊗ s) ◁ ev) ▷ s') ⊗≫
          s ◁ s' ◁ ev ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (s ⊗ (s' ⊗ (s ⊗ s'))) ⊗≫ s ◁ (β_ s s').inv ▷ (s' ⊗ (s ⊗ s')) ⊗≫
          s ◁ s ◁ (s' ◁ (β_ (s ⊗ s') s').inv ⊗≫ K ▷ s') ⊗≫
          s ◁ ((β_ s' s).inv ▷ s' ⊗≫ s' ◁ ev ≫ (ρ_ s').hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, hK]; monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (s ⊗ (s' ⊗ (s ⊗ s'))) ⊗≫ s ◁ (β_ s s').inv ▷ (s' ⊗ (s ⊗ s')) ⊗≫
          s ◁ s ◁ (s' ◁ (β_ (s ⊗ s') s').inv ⊗≫ (K ▷ s' ≫ (β_ s' s').hom)) ⊗≫
          s ◁ ev ▷ s' ⊗≫ 𝟙 _ := by
        rw [hcap]; monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (s ⊗ (s' ⊗ (s ⊗ s'))) ⊗≫ s ◁ (β_ s s').inv ▷ (s' ⊗ (s ⊗ s')) ⊗≫
          s ◁ s ◁ (s' ◁ ((β_ (s ⊗ s') s').inv ≫ (β_ (s ⊗ s') s').hom) ⊗≫
            (β_ s' s').hom ▷ (s ⊗ s')) ⊗≫
          s ◁ ((s ⊗ s') ◁ K ≫ ev ▷ s') ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (s ⊗ (s' ⊗ (s ⊗ s'))) ⊗≫
          s ◁ ((β_ s s').inv ▷ s' ⊗≫ (s ◁ (β_ s' s').hom ⊗≫ ev ▷ s' ≫ (λ_ s').hom)) ▷ (s ⊗ s') ⊗≫
          s ◁ K ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, whisker_exchange]; monoidal
    _ = _ := by
        have hcap' : (β_ s' s).inv ▷ s' ⊗≫ s' ◁ ev ≫ (ρ_ s').hom =
            𝟙 ((s ⊗ s') ⊗ s') ⊗≫ (s ◁ (β_ s' s').hom ⊗≫ ev ▷ s' ≫ (λ_ s').hom) := by
          rw [hcap]
        calc _ = 𝟙 _ ⊗≫ η ▷ (s ⊗ (s' ⊗ (s ⊗ s'))) ⊗≫
              s ◁ ((β_ s s').inv ▷ s' ⊗≫ (𝟙 ((s ⊗ s') ⊗ s') ⊗≫
                (s ◁ (β_ s' s').hom ⊗≫ ev ▷ s' ≫ (λ_ s').hom))) ▷ (s ⊗ s') ⊗≫
              s ◁ K ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by
            rw [← hcap']
            simp only [bandGadget, cohookBand, clasp]
            monoidal

end FiniteTypeFoundations.LinkedRings

end
