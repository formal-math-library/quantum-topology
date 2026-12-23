import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Carrier

/-!
# Restriction to an induced object of the centre, on both sides

An object of the centre induced from `X` corepresents the morphisms out of `X` (older part of the library) and
also represents the morphisms into `X`: seen from `X` the inverse half-braiding crosses through the
unit as well.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits Module

namespace Export.CentreInduction

open Canon Canon.DrinfeldCenter

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The inverse half-braiding at `U` is the half-braiding at the dual of `U`, bent around through
an isomorphism of `U` with its double dual. -/
theorem inv_eq_bend [RightRigidCategory C] (Y : DrinfeldCenter C) {U : C}
    (ψ : U ≅ ((Uᘁ)ᘁ : C)) :
    (Y.2.β U).inv = 𝟙 _ ⊗≫ (U ⊗ Y.1) ◁ coevalVia ψ ⊗≫ U ◁ (Y.2.β (Uᘁ : C)).hom ▷ U ⊗≫
      evalVia ψ ▷ (Y.1 ⊗ U) ⊗≫ 𝟙 _ := by
  rw [← cancel_epi (Y.2.β U).hom, Iso.hom_inv_id]
  symm
  have hev : (Y.2.β U).hom ▷ (Uᘁ : C) ⊗≫ U ◁ (Y.2.β (Uᘁ : C)).hom ⊗≫ evalVia ψ ▷ Y.1 =
      𝟙 _ ⊗≫ Y.1 ◁ evalVia ψ ⊗≫ 𝟙 _ := by
    have h1 := Y.2.naturality (evalVia ψ)
    have h2 : (Y.2.β (𝟙_ C)).hom = (ρ_ Y.1).hom ≫ (λ_ Y.1).inv := halfBraiding_unit Y.2
    rw [Y.2.monoidal, h2] at h1
    calc
      _ = 𝟙 _ ⊗≫ ((α_ Y.1 U (Uᘁ : C)).inv ≫ (Y.2.β U).hom ▷ (Uᘁ : C) ≫
          (α_ U Y.1 (Uᘁ : C)).hom ≫ U ◁ (Y.2.β (Uᘁ : C)).hom ≫ (α_ U (Uᘁ : C) Y.1).inv) ≫
            evalVia ψ ▷ Y.1 := by monoidal
      _ = 𝟙 _ ⊗≫ (Y.1 ◁ evalVia ψ ≫ (ρ_ Y.1).hom ≫ (λ_ Y.1).inv) := by
        rw [h1]
      _ = _ := by monoidal
  calc
    _ = 𝟙 _ ⊗≫ ((Y.2.β U).hom ▷ 𝟙_ C ≫ (U ⊗ Y.1) ◁ coevalVia ψ) ⊗≫
        U ◁ (Y.2.β (Uᘁ : C)).hom ▷ U ⊗≫ evalVia ψ ▷ (Y.1 ⊗ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Y.1 ⊗ U) ◁ coevalVia ψ ⊗≫
        ((Y.2.β U).hom ▷ (Uᘁ : C) ⊗≫ U ◁ (Y.2.β (Uᘁ : C)).hom ⊗≫ evalVia ψ ▷ Y.1) ▷ U ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Y.1 ◁ (U ◁ coevalVia ψ ⊗≫ evalVia ψ ▷ U) ⊗≫ 𝟙 _ := by rw [hev]; monoidal
    _ = _ := by rw [evalVia_zigzag]; monoidal

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] {ι : Type w} [Fintype ι] {s : ι → C}
  {h : IsSplittingFamily k s} {u : ι} {e : s u ≅ 𝟙_ C}

/-- At a member which is not the unit, nothing crosses backwards from `X` to `X`. -/
theorem inv_crossing_of_ne (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) {X : C} {Y : DrinfeldCenter C}
    {i : X ⟶ Y.1} {p : Y.1 ⟶ X}
    (hb : ∀ U, i ▷ U ≫ (Y.2.β U).hom ≫ U ◁ p = unitSwap h e X U) {j : ι} (hj : j ≠ u) :
    s j ◁ i ≫ (Y.2.β (s j)).inv ≫ p ▷ s j = 0 := by
  classical
  obtain ⟨m, ⟨em⟩⟩ := h.exists_rightDual_iso j
  have hz : ∀ f : s u ⟶ ((s j)ᘁ : C), f = 0 := fun f => by
    by_cases hm : m = u
    · subst hm
      exfalso
      -- then the dual of `s j` is the unit, hence so is `s j`
      let _ : HasRightDual (𝟙_ C) := unitChosenDual C
      have ej : s j ≅ s m :=
        ψ j ≪≫ (rightDualMapIso (em ≪≫ e)).symm ≪≫ unitRightDualIso C ≪≫ e.symm
      exact hj (h.eq_of_iso ej)
    · rw [← cancel_mono em.hom, zero_comp]
      exact h.eq_zero u m (Ne.symm hm) _
  have hswap : unitSwap h e X ((s j)ᘁ : C) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      simp [crossUnit, hz (h.incl ((s j)ᘁ : C) u b)]
  rw [inv_eq_bend Y (ψ j)]
  calc
    _ = 𝟙 _ ⊗≫ (s j ⊗ X) ◁ coevalVia (ψ j) ⊗≫
        s j ◁ (i ▷ ((s j)ᘁ : C) ≫ (Y.2.β ((s j)ᘁ : C)).hom ≫ ((s j)ᘁ : C) ◁ p) ▷ s j ⊗≫
          evalVia (ψ j) ▷ (X ⊗ s j) ⊗≫ 𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ ((s j ◁ i) ▷ 𝟙_ C ≫ (s j ⊗ Y.1) ◁ coevalVia (ψ j)) ⊗≫
            s j ◁ (Y.2.β ((s j)ᘁ : C)).hom ▷ s j ⊗≫
              (evalVia (ψ j) ▷ (Y.1 ⊗ s j) ≫ 𝟙_ C ◁ (p ▷ s j)) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = 0 := by rw [hb, hswap]; simp [monoidalComp]

/-- Averaging is inverse to following by the projection of an object which is seen from `X` to
cross through the unit. -/
theorem average_comp_proj {ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)} {δ : ι → k}
    (hu : δ u • leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C)) {X : C} {Y Z : DrinfeldCenter C}
    {i : X ⟶ Y.1} {p : Y.1 ⟶ X} (hip : i ≫ p = 𝟙 X)
    (hb : ∀ U, i ▷ U ≫ (Y.2.β U).hom ≫ U ◁ p = unitSwap h e X U) (g : Z.1 ⟶ X) :
    average s ψ δ (g ≫ i) ≫ p = g := by
  have hterm : ∀ j, loopVia (ψ j) (conjBraiding (g ≫ i) (s j)) ≫ p =
      loopVia (ψ j) ((Z.2.β (s j)).hom ≫ s j ◁ g ≫
        (s j ◁ i ≫ (Y.2.β (s j)).inv ≫ p ▷ s j)) := fun j => by
    rw [← Category.id_comp (loopVia (ψ j) (conjBraiding (g ≫ i) (s j)) ≫ p), ← loopVia_naturality]
    simp [conjBraiding]
  simp only [average, Preadditive.sum_comp, Linear.smul_comp, hterm]
  rw [Finset.sum_eq_single u]
  · have hn : (Y.2.β (s u)).inv = e.hom ▷ Y.1 ≫ (λ_ Y.1).hom ≫ (ρ_ Y.1).inv ≫ Y.1 ◁ e.inv := by
      rw [← cancel_epi (Y.2.β (s u)).hom, Iso.hom_inv_id, ← Y.2.naturality_assoc,
        halfBraiding_unit]
      simp
    have hZ : (Z.2.β (s u)).hom ≫ e.hom ▷ Z.1 = Z.1 ◁ e.hom ≫ (ρ_ Z.1).hom ≫ (λ_ Z.1).inv := by
      rw [← Z.2.naturality, halfBraiding_unit]
    have hg : (Z.2.β (s u)).hom ≫ s u ◁ g ≫ (s u ◁ i ≫ (Y.2.β (s u)).inv ≫ p ▷ s u) =
        g ▷ s u := by
      rw [hn]
      calc
        _ = 𝟙 _ ⊗≫ (Z.2.β (s u)).hom ⊗≫ (s u ◁ (g ≫ i) ≫ e.hom ▷ Y.1) ⊗≫
            (Y.1 ◁ e.inv ≫ p ▷ s u) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ ((Z.2.β (s u)).hom ≫ e.hom ▷ Z.1) ⊗≫ (g ≫ i ≫ p) ⊗≫ X ◁ e.inv ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]; monoidal
        _ = 𝟙 _ ⊗≫ (Z.1 ◁ e.hom ≫ g ▷ 𝟙_ C) ⊗≫ X ◁ e.inv ⊗≫ 𝟙 _ := by
          rw [hZ, hip]; monoidal
        _ = 𝟙 _ ⊗≫ g ▷ s u ⊗≫ X ◁ (e.hom ≫ e.inv) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
        _ = _ := by rw [e.hom_inv_id]; monoidal
    rw [hg, loopVia_whiskerRight, ← Linear.comp_smul, ← Linear.comp_smul, ← Linear.smul_comp,
      ← MonoidalLinear.whiskerLeft_smul, hu]
    simp
  · intro j _ hj
    simp [inv_crossing_of_ne ψ hb hj, loopVia]
  · simp

/-- Every object has an object of the centre which restricts bijectively to it on both sides, and
which is carried by the sum of the conjugates. -/
theorem exists_inducedObject [HasFiniteBiproducts C] (h : IsSplittingFamily k s)
    (e : s u ≅ 𝟙_ C) (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) (δ : ι → k) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ j, rightQuantumTrace (ψ j).inv = δ j • 𝟙 (𝟙_ C)) (hδ0 : ∀ j, δ j ≠ 0)
    (hu : δ u • leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C)) (X : C) :
    ∃ (Y : Center C) (i : X ⟶ Y.1) (p : Y.1 ⟶ X), i ≫ p = 𝟙 X ∧
      (∀ Z : Center C, Function.Bijective fun f : Y ⟶ Z => i ≫ f.f) ∧
      (∀ Z : Center C, Function.Bijective fun f : Z ⟶ Y => f.f ≫ p) ∧
      Nonempty (Y.1 ≅ ⨁ fun j => (s j ⊗ X) ⊗ ((s j)ᘁ : C)) := by
  obtain ⟨Y, i, p, H, hY⟩ : ∃ (Y : DrinfeldCenter C) (i : X ⟶ Y.1) (p : Y.1 ⟶ X),
      IsInduced h e ψ δ X Y i p ∧
        Nonempty (Y.1 ≅ ⨁ fun j => (s j ⊗ X) ⊗ ((s j)ᘁ : C)) :=
    ⟨_, _, _, isInduced_inductionObj h e ψ δ X h1 hδ hδ0 hu, ⟨Iso.refl _⟩⟩
  refine ⟨Y, i, p, H.incl_proj, fun Z => ?_, fun Z => ?_, hY⟩
  · exact Function.bijective_iff_has_inverse.2 ⟨fun g => averageHom h h1 hδ (p ≫ g),
      fun f => DrinfeldCenter.hom_ext (H.average_incl_comp (Z := (Z : DrinfeldCenter C)) f),
      fun g => incl_comp_average h e hu H.braiding g⟩
  · refine Function.bijective_iff_has_inverse.2
      ⟨fun g => averageHom h h1 hδ (g ≫ i), fun f => DrinfeldCenter.hom_ext ?_,
        fun g => average_comp_proj hu H.incl_proj H.braiding g⟩
    have := average_comp s ψ δ (X := Y) (Y := Y) (X' := Z) (Y' := Y) f (p ≫ i) (𝟙 Y)
    simp [H.average_eq_id] at this
    change average s ψ δ ((f.f ≫ p) ≫ i) = f.f
    rw [Category.assoc]
    exact this

end Export.CentreInduction
