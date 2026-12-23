/-
Squares with two sides at the unit are determined by the start of their free side.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsCartesian

/-!
# Lifts to the unit

Let `a₀, a₁ : V ⟶ V'` be the sides of squares at the two ends of one direction, `w, w'` the ends in
the other direction, and let `σ` degenerate an object. If a square whose side `a₁` is degenerate is
the side `a₀` with the end of the square, then a pinned square whose side `a₁` is at the pinned
degenerate object is the same as its pinned side `a₀`: the pinned object is terminal.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_pinnedStart`
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_pinnedStart_of_pins`: with moving pins.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {V V' M M' O : SSet.{0}} [SSet.KanComplex V] [SSet.KanComplex V'] [SSet.KanComplex M]
  [SSet.KanComplex M'] [SSet.KanComplex O] {a₀ a₁ : V ⟶ V'} {w : V ⟶ M} {w' : V' ⟶ M'}
  {m₀ m₁ : M ⟶ M'} {σ : M' ⟶ V'} {o : O ⟶ M} {o' : O ⟶ M'}

/-- **The pinned object is terminal.** -/
theorem isWeakEquivalence_pinnedStart (h₀ : w ≫ m₀ = a₀ ≫ w') (h₁ : w ≫ m₁ = a₁ ≫ w')
    (hσ : σ ≫ w' = 𝟙 M') (ho₀ : o ≫ m₀ = 𝟙 O ≫ o') (ho₁ : o ≫ m₁ = 𝟙 O ≫ o')
    (hkey : IsHomotopyPullback (hoPullback.fst a₁ σ ≫ a₀) (hoPullback.fst a₁ σ ≫ w) w' m₀) :
    IsWeakEquivalence
      (hoPullback.fst (hoPullback.map (f := w) (g := o) (f' := w') (g' := o') a₁ (𝟙 O) m₁ h₁ ho₁)
          (hoPullback.lift (a := o' ≫ σ) (b := 𝟙 O) (f := w') (g := o')
            (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])) ≫
        hoPullback.map a₀ (𝟙 O) m₀ h₀ ho₀) := by
  have hs : (o' ≫ σ) ≫ w' = 𝟙 O ≫ o' := by
    rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]
  have := kanComplex_hoPullback a₁ σ
  have := kanComplex_hoPullback a₁ (o' ≫ σ)
  have := kanComplex_hoPullback m₁ o'
  have := kanComplex_hoPullback m₁ (𝟙 M')
  have := kanComplex_hoPullback (𝟙 O) (𝟙 O)
  have := kanComplex_hoPullback w o
  have := kanComplex_hoPullback w' o'
  -- squares over the degenerate pinned object, as squares with a degenerate side over the pins
  have c₁ : a₁ ≫ 𝟙 V' = 𝟙 V ≫ a₁ := (Category.comp_id _).trans (Category.id_comp _).symm
  have c₂ : (o' ≫ σ) ≫ 𝟙 V' = o' ≫ σ := Category.comp_id _
  have e₁ : σ ≫ w' = 𝟙 M' ≫ 𝟙 M' := hσ.trans (Category.id_comp _).symm
  have e₂ : m₁ ≫ 𝟙 M' = 𝟙 M ≫ m₁ := (Category.comp_id _).trans (Category.id_comp _).symm
  have e₃ : o' ≫ 𝟙 M' = o' ≫ 𝟙 M' := rfl
  have hV := isHomotopyPullback_id_left w
  have hO := (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left o')
  have hM := isHomotopyPullback_id_left w'
  let α := hoPullback.map (𝟙 V) o' (𝟙 V') c₁ c₂
  let P : hoPullback a₁ (o' ≫ σ) ⟶ hoPullback m₁ o' := hoPullback.map w (𝟙 O) w' h₁.symm hs
  have sq := Codiagonal.hoPullback_map_square c₁ c₂ h₁.symm e₁ h₁.symm hs e₂ e₃ hV.w hO.w hM.w
  have hA := IsHomotopyPullback.of_isWeakEquivalence_lift sq
    (HigherCat.Bridge.isWeakEquivalence_lift_hoPullback_map c₁ c₂ h₁.symm hs h₁.symm e₁ e₂ e₃
      hV.isWeakEquivalence_lift hO.isWeakEquivalence_lift hM.isWeakEquivalence_lift sq)
  have hA' : IsHomotopyPullback α P (hoPullback.fst a₁ σ ≫ w) (hoPullback.fst m₁ o') := by
    refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _)
      (isWeakEquivalence_hoPullback_fst_of_isIso m₁ (𝟙 M')) ?_ ?_ ?_ ?_ hA.w ?_).1 hA
    · simp [α]
    · simp [P]
    · simp
    · simp
    · simp [α, P]
  have h := ((isHomotopyPullback_flip_iff _ _ _ _).1
    ((((isHomotopyPullback_flip_iff _ _ _ _).1 hkey).paste_iff
      ((isHomotopyPullback_flip_iff _ _ _ _).1 hA').w).2
        ((isHomotopyPullback_flip_iff _ _ _ _).1 hA')))
  -- the pinned object, twice
  let R : hoPullback (𝟙 O) (𝟙 O) ⟶ hoPullback m₁ o' :=
    hoPullback.map o (𝟙 O) o' ((Category.id_comp o').trans (ho₁.trans (Category.id_comp _)).symm)
      rfl
  have hR : R ≫ hoPullback.fst m₁ o' ≫ m₀ = 𝟙 _ ≫ hoPullback.fst (𝟙 O) (𝟙 O) ≫ o' := by
    simp [R, ho₀]
  have hw := (isWeakEquivalence_hoPullback_map_of_isHomotopyPullback h hR).comp
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := w') (g := hoPullback.fst _ _ ≫ o')
      (f' := w') (g' := o') (isWeakEquivalence_id V')
      (isWeakEquivalence_hoPullback_fst_of_isIso (𝟙 O) (𝟙 O)) (isWeakEquivalence_id M')
      (by simp) (by simp))
  -- rows against columns
  let τ : hoPullback (𝟙 O) (𝟙 O) ⟶ hoPullback w' o' :=
    hoPullback.map (o' ≫ σ) (𝟙 O) o' ((Category.id_comp o').trans
      (hs.trans (Category.id_comp o')).symm) rfl
  let l : O ⟶ hoPullback (𝟙 O) (𝟙 O) :=
    hoPullback.lift (a := 𝟙 O) (b := 𝟙 O) (f := 𝟙 O) (g := 𝟙 O) rfl
  let I := hoPullback.interchange (f₁ := w) (g₁ := o) (f₀ := w') (g₀ := o') (f₂ := 𝟙 O)
    (g₂ := 𝟙 O) (a₁ := a₁) (b₁ := 𝟙 O) (c₁ := m₁) (a₂ := o' ≫ σ) (b₂ := 𝟙 O) (c₂ := o') h₁ ho₁
    ((Category.id_comp o').trans (hs.trans (Category.id_comp o')).symm) rfl h₁.symm
    (hs.trans rfl) ho₁.symm rfl
  have hl : hoPullback.lift (a := o' ≫ σ) (b := 𝟙 O) (f := w') (g := o') hs = l ≫ τ :=
    ((hoPullback.lift_map _ _ _ _ _ _).trans
      (hoPullback.lift_congr _ (Category.id_comp _) (Category.id_comp _))).symm
  have := kanComplex_hoPullback (hoPullback.map a₁ (𝟙 O) m₁ h₁ ho₁) τ
  refine (congrArg IsWeakEquivalence ?_).mp
    (((isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (f := hoPullback.map a₁ (𝟙 O) m₁ h₁ ho₁) (f' := hoPullback.map a₁ (𝟙 O) m₁ h₁ ho₁)
      (g := hoPullback.lift (a := o' ≫ σ) (b := 𝟙 O) (f := w') (g := o') hs) (g' := τ)
      (isWeakEquivalence_id _) (isWeakEquivalence_hoPullback_lift_id (𝟙 O))
      (isWeakEquivalence_id _) (by simp) (by rw [Category.comp_id, hl])).comp
        (isWeakEquivalence_of_isIso I)).comp hw)
  refine hoPullback.hom_ext ?_ ?_ ?_ <;>
    simp [I, α, P, R, τ, hoPullback.map_fst_assoc]

/-- The pinned object is terminal, for pins which move with the squares up to homotopy. -/
theorem isWeakEquivalence_pinnedStart_of_pins {O₁ : SSet.{0}} [SSet.KanComplex O₁] {o₁ : O₁ ⟶ M}
    {b₀ b₁ : O₁ ⟶ O} {c : O ⟶ O₁} (h₀ : w ≫ m₀ = a₀ ≫ w') (h₁ : w ≫ m₁ = a₁ ≫ w')
    (hσ : σ ≫ w' = 𝟙 M') (k₀ : o₁ ≫ m₀ = b₀ ≫ o') (k₁ : o₁ ≫ m₁ = b₁ ≫ o')
    (hc₀ : c ≫ b₀ = 𝟙 O) (hc₁ : c ≫ b₁ = 𝟙 O) (hc : IsWeakEquivalence c)
    (hkey : IsHomotopyPullback (hoPullback.fst a₁ σ ≫ a₀) (hoPullback.fst a₁ σ ≫ w) w' m₀) :
    IsWeakEquivalence
      (hoPullback.fst (hoPullback.map (f := w) (g := o₁) (f' := w') (g' := o') a₁ b₁ m₁ h₁ k₁)
          (hoPullback.lift (a := o' ≫ σ) (b := 𝟙 O) (f := w') (g := o')
            (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])) ≫
        hoPullback.map a₀ b₀ m₀ h₀ k₀) := by
  have e₀ : (c ≫ o₁) ≫ m₀ = 𝟙 O ≫ o' := by
    rw [Category.assoc, k₀, reassoc_of% hc₀, Category.id_comp]
  have e₁ : (c ≫ o₁) ≫ m₁ = 𝟙 O ≫ o' := by
    rw [Category.assoc, k₁, reassoc_of% hc₁, Category.id_comp]
  have h := isWeakEquivalence_pinnedStart h₀ h₁ hσ e₀ e₁ hkey
  let θ : hoPullback w (c ≫ o₁) ⟶ hoPullback w o₁ :=
    hoPullback.map (𝟙 V) c (𝟙 M) (Category.id_comp w ▸ Category.comp_id w) (Category.comp_id _)
  have hθ₀ : θ ≫ hoPullback.map a₀ b₀ m₀ h₀ k₀ = hoPullback.map a₀ (𝟙 O) m₀ h₀ e₀ :=
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (hoPullback.map_congr _ _ (Category.id_comp _) hc₀ (Category.id_comp _))
  have hθ₁ : θ ≫ hoPullback.map a₁ b₁ m₁ h₁ k₁ = hoPullback.map a₁ (𝟙 O) m₁ h₁ e₁ :=
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (hoPullback.map_congr _ _ (Category.id_comp _) hc₁ (Category.id_comp _))
  have := kanComplex_hoPullback w (c ≫ o₁)
  have := kanComplex_hoPullback w o₁
  have := kanComplex_hoPullback w' o'
  let l : O ⟶ hoPullback w' o' := hoPullback.lift (a := o' ≫ σ) (b := 𝟙 O) (f := w') (g := o')
    (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  let θ' := hoPullback.map (f := hoPullback.map a₁ (𝟙 O) m₁ h₁ e₁) (g := l)
    (f' := hoPullback.map a₁ b₁ m₁ h₁ k₁) (g' := l) θ (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans hθ₁.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine IsWeakEquivalence.of_comp_left (f := θ')
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) hc
        (isWeakEquivalence_id _) _ _) (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _) ?_
  refine (congrArg IsWeakEquivalence ?_).mp h
  simp only [θ', l, hoPullback.map_fst_assoc, hθ₀]

end FusionFieldTheory.CosliceTwo
