/-
Maps between parts that carry crossings also carry the crossings back.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.PartCommute

/-!
# Maps between parts with crossings

A map between the objects of two parts that carries the crossings of one to those of the other
and absorbs the idempotents is linear on both sides and carries the crossings back as well.

## Main results

* `FieldTheoryResults.Orbifold.IsPartCrossing.map_left`, `map_right`: linearity.
* `FieldTheoryResults.Orbifold.IsPartCrossing.map_crossBar`: the crossings back.
* `FieldTheoryResults.Orbifold.IsPartCrossing.absorb_source`, `absorb_target`: the idempotents.
* `FieldTheoryResults.Orbifold.isPartCrossing_sigma`: objects of `C_A` are parts.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X Y : C} {P : BimoduleStructure D.A D.A X} {Q : BimoduleStructure D.A D.A Y} {i : Fin 2}
  {e : X ⟶ X} {e' : Y ⟶ Y} {t : X ⊗ D.T ⟶ D.T ⊗ X} {t' : D.T ⊗ X ⟶ X ⊗ D.T}
  {s : Y ⊗ D.T ⟶ D.T ⊗ Y} {s' : D.T ⊗ Y ⟶ Y ⊗ D.T} {f : X ⟶ Y}

/-- The idempotent of the source is absorbed when there is nothing to glue at the target. -/
theorem IsPartCrossing.absorb_source (h : IsPartCrossing D P i e t t')
    (h' : IsPartCrossing D Q i (𝟙 Y) s s') (hf : f ▷ D.T ≫ s = t ≫ D.T ◁ f) : e ≫ f = f := by
  refine eq_of_contraction_below (D := D) Q.actRight_one ?_
  have c : s ≫ s' = contraction Q.actRight D.bimodule.actLeft := by simpa using h'.comp_bar
  rw [← c, comp_whiskerRight_assoc, reassoc_of% hf, reassoc_of% h.below]

/-- The idempotent of the target is absorbed when there is nothing to glue at the source. -/
theorem IsPartCrossing.absorb_target (h : IsPartCrossing D P i (𝟙 X) t t')
    (h' : IsPartCrossing D Q i e' s s') (hf : f ▷ D.T ≫ s = t ≫ D.T ◁ f) : f ≫ e' = f := by
  refine eq_of_contraction_above (D := D) (i := i) P.one_actLeft P.mul_actLeft ?_
  have c : t' ≫ t = contraction (D.actAt i) P.actLeft := by simpa using h.bar_comp
  rw [← c, Category.assoc, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    ← reassoc_of% hf, h'.above, hf]

variable (h : IsPartCrossing D P i e t t') (h' : IsPartCrossing D Q i e' s s')
  (hef : e ≫ f = f) (hfe : f ≫ e' = f) (hf : f ▷ D.T ≫ s = t ≫ D.T ◁ f)

include h h' hfe hf

/-- The map is linear on the left. -/
theorem IsPartCrossing.map_left : D.A ◁ f ≫ Q.actLeft = P.actLeft ≫ f := by
  have hc : (D.A ◁ f ≫ Q.actLeft) ▷ D.T ≫ s = (P.actLeft ≫ f) ▷ D.T ≫ s := by
    have hl := h'.crossing.left
    have hr := h.crossing.left
    simp only [actFirstLeft, Category.assoc] at hl hr
    rw [← cancel_epi (α_ D.A X D.T).inv, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      ← associator_inv_naturality_middle_assoc, hl, hf, reassoc_of% hr,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hf, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange]
  have hd := congrArg (fun z => z ≫ s') hc
  simp only [Category.assoc, h'.comp_bar] at hd
  have he : D.A ◁ e' ≫ Q.actLeft = Q.actLeft ≫ e' := h'.left
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc] at hd
  have key := eq_of_contraction_below (D := D) Q.actRight_one hd
  simp only [Category.assoc, ← he, hfe] at key
  rwa [← MonoidalCategory.whiskerLeft_comp_assoc, hfe] at key

omit hfe

include hef

/-- The map is linear on the right. -/
theorem IsPartCrossing.map_right : f ▷ D.A ≫ Q.actRight = P.actRight ≫ f := by
  have hs := h'.crossing.right
  have ht := h.crossing.right
  simp only [actSecondRight, Category.assoc] at hs ht
  have hc : t ▷ D.A ≫ (α_ D.T X D.A).hom ≫ D.T ◁ (f ▷ D.A ≫ Q.actRight) =
      t ▷ D.A ≫ (α_ D.T X D.A).hom ≫ D.T ◁ (P.actRight ≫ f) := by
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← hf,
      comp_whiskerRight_assoc, ← hs, ← reassoc_of% ht, ← hf, associator_naturality_left_assoc,
      whisker_exchange_assoc]
  have hd := congrArg (fun z => t' ▷ D.A ≫ z) hc
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, h.bar_comp] at hd
  simp only [comp_whiskerRight, Category.assoc] at hd
  have e₁ : contraction (D.actAt i) P.actLeft ▷ D.A ≫ (α_ D.T X D.A).hom =
      (α_ D.T X D.A).hom ≫ contraction (D.actAt i) (actFirstLeft P.actLeft D.A) := by
    simp only [contraction_eq, actFirstLeft]; monoidal
  rw [reassoc_of% e₁, reassoc_of% e₁, associator_naturality_middle_assoc,
    associator_naturality_middle_assoc, cancel_epi] at hd
  have e₂ : contraction (D.actAt i) (actFirstLeft P.actLeft D.A) ≫ D.T ◁ (e ▷ D.A) =
      D.T ◁ (e ▷ D.A) ≫ contraction (D.actAt i) (actFirstLeft P.actLeft D.A) := by
    refine (whiskerLeft_contraction_comm i ?_).symm
    simp only [actFirstLeft, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight, h.left]
  rw [← reassoc_of% e₂, ← reassoc_of% e₂, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp] at hd
  have key := eq_of_contraction_above (D := D) (i := i)
    (passBimodule false P D.A).one_actLeft
    (passBimodule false P D.A).mul_actLeft hd
  rw [← comp_whiskerRight_assoc, hef, reassoc_of% h.right, hef] at key
  exact key

include hfe

/-- **The map carries the crossings back.** -/
theorem IsPartCrossing.map_crossBar : t' ≫ f ▷ D.T = D.T ◁ f ≫ s' := by
  have hl := h.map_left h' hfe hf
  have hr := h.map_right h' hef hf
  have b : f ▷ D.T ≫ contraction Q.actRight D.bimodule.actLeft =
      contraction P.actRight D.bimodule.actLeft ≫ f ▷ D.T := by
    simpa using contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
      (l' := D.bimodule.actLeft) hr (by simp)
  have a : contraction (D.actAt i) P.actLeft ≫ D.T ◁ f =
      D.T ◁ f ≫ contraction (D.actAt i) Q.actLeft := by
    simpa using (contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
      hl).symm
  calc
    _ = t' ≫ (f ≫ e') ▷ D.T ≫ contraction Q.actRight D.bimodule.actLeft := by
      rw [hfe, b, ← Category.assoc t', h.crossingBar.comp_below]
    _ = (t' ≫ t) ≫ D.T ◁ f ≫ s' := by
      rw [comp_whiskerRight_assoc, ← h'.comp_bar, reassoc_of% hf, Category.assoc]
    _ = _ := by
      rw [h.bar_comp, Category.assoc, reassoc_of% a, h'.crossingBar.above_comp,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hef]

omit h h' hef hfe hf

/-- **An object of `C_A` is a part with nothing to glue.** -/
theorem isPartCrossing_sigma (Z : D.CrossingObject) (i : Fin 2) :
    IsPartCrossing D Z.bimodule i (𝟙 Z.X) (Z.sigma i) (Z.sigmaBar i) :=
  IsPartCrossing.of_inverse (Z.isCrossing_sigma i) (Z.isCrossingBar_sigmaBar i)
    (Z.sigma_sigmaBar i) (Z.sigmaBar_sigma i)

end FieldTheoryResults.Orbifold

end
