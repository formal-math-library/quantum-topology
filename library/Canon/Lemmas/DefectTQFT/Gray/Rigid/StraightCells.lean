import Canon.Lemmas.DefectTQFT.Gray.Cells.Cell
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Tame
import Canon.Lemmas.DefectTQFT.Gray.Rigid.BentPrism
import Canon.Lemmas.DefectTQFT.Gray.Rigid.Triangulator

/-!
# Cells over diagrams that are pulled straight

Cells over parallel surfaces are rigid, so over any diagram that a map of diagrams carries to
parallel surfaces two cells with the same ends are equal. The Z of a word is such a diagram and
the triangulator is a cell over it.

## Main results

* `DefectTQFT.DualPresentation.IsCell.eq_of_straight`.
* `DefectTQFT.exists_isDiagramMap_zorro_straight`,
  `DefectTQFT.DualPresentation.isCell_triangulatorBall`.
-/

open Set CategoryTheory Filter Topology

noncomputable section

universe u

namespace DefectTQFT

/-- A face turned by a map fixed outside the open square stays in the boundary. -/
theorem turnFace_mem_cubeBoundary {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hθ : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ p = p) (c : Bool) {q : Fin 3 → ℝ}
    (hq : q ∈ cubeBoundary) : turnFace c θ q ∈ cubeBoundary := by
  by_cases h : q 2 = if c then 1 else 0
  · rw [turnFace, if_pos h]
    refine ⟨fun i => ?_, 2, by cases c <;> simp [h]⟩
    have hm := (mem_square_of_fixed hθ (p := (q 0, q 1))).2 ⟨hq.1 0, hq.1 1⟩
    fin_cases i
    exacts [hm.1, hm.2, hq.1 2]
  · rwa [turnFace, if_neg h]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}

/-- The product picture of a diagram is steady on surfaces. -/
theorem eventually_productMark_eq_of_surface {f g : SurfaceWord A.data a b}
    (X : FoldedSequence f g) (q : Fin 3 → ℝ) {x : D.Label 2 × ℤˣ}
    (h : productMark FoldedLabel.glyph X q = .surface x) : ∀ᶠ r in 𝓝 q,
      (productMark FoldedLabel.glyph X r).stratum = (productMark FoldedLabel.glyph X q).stratum →
        productMark FoldedLabel.glyph X r = productMark FoldedLabel.glyph X q := by
  have hs := (X.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph).steady q
    (mem_univ q) fun y e => by
      have e' : Mark.surface x = Mark.crease y := h.symm.trans e
      simp at e'
  rwa [nhdsWithin_univ] at hs

variable (f : SurfaceWord A.data a b) {f' g' : SurfaceWord A.data a b}

/-- Parallel surfaces make a tame product. -/
theorem isTame_productMark_straight :
    IsTame univ (productMark FoldedLabel.glyph (FoldedSequence.straight f)) (fun _ => []) 0 := by
  rw [show productMark FoldedLabel.glyph (FoldedSequence.straight f) = fun q => f.drawing (q 0)
    from funext fun q => FoldedSequence.drawing_straight f _ _]
  exact (SurfaceWord.isRegularPicture_straight f univ).isTame

/-- The Z of a word is carried straight by a map of diagrams. -/
theorem exists_isDiagramMap_zorro_straight :
    ∃ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine θ ∧ IsPiecewiseAffine θ.symm ∧
      IsDiagramMap θ (FoldedSequence.zorro f) (FoldedSequence.straight f) := by
  obtain ⟨θ, leg, hθ, hθ', hleg, hfix, hbent, hlegs⟩ :=
    FoldedSequence.exists_zorro_straightening (glyph := FoldedLabel.glyph (A := A))
      (fun _ => rfl) (fun x => FoldedLabel.glyph_dagger x) f
  refine ⟨θ, hθ, hθ', hfix, ?_⟩
  rw [show productMark FoldedLabel.glyph (FoldedSequence.straight f) = fun q => f.drawing (q 0)
    from funext fun q => FoldedSequence.drawing_straight f _ _]
  refine SurfaceWord.keepsMarks_prismMap_of_bent f hθ hθ' hfix (fun p hp => ?_) hleg.continuous
    (fun p hp => FoldedSequence.drawing_straight f (θ p).1 (θ p).2 ▸ hbent p hp) hlegs
    fun q x => eventually_productMark_eq_of_surface (FoldedSequence.zorro f) q
  rcases hp with hp | hp
  · have h := StepSequence.drawingAt_outside FoldedLabel.glyph (FoldedSequence.zorro f)
      ((1 - p.2) * (FoldedSequence.zorro f).gens.length) p.1
    rcases not_and_or.1 hp with hp | hp
    · exact (h.2 (not_lt.1 hp)).trans ((f.drawing_outside p.1).2 (not_lt.1 hp)).symm
    · exact (h.1 (not_lt.1 hp)).trans ((f.drawing_outside p.1).1 (not_lt.1 hp)).symm
  · rcases not_and_or.1 hp with hp | hp
    · exact (StepSequence.drawing_of_nonpos FoldedLabel.glyph _ (not_lt.1 hp) p.1).trans
        (congrArg (fun w : SurfaceWord A.data a b => w.drawing p.1) f.id_comp)
    · exact (StepSequence.drawing_of_one_le FoldedLabel.glyph _ (not_lt.1 hp) p.1).trans
        (congrArg (fun w : SurfaceWord A.data a b => w.drawing p.1) f.comp_id)

namespace DualPresentation

variable {P : DualPresentation A} {X X' : FoldedSequence f' g'}
  {s t : DefectObj.empty D ⟶ P.sphere X X'}

/-- Rigidity: two product cells over parallel surfaces with the same ends are equal. -/
theorem IsProductCell.eq_straight {θ₀ θ₁ τ₀ τ₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hs : P.IsProductCell s (FoldedSequence.straight f) θ₀ θ₁)
    (ht : P.IsProductCell t (FoldedSequence.straight f) τ₀ τ₁) : s = t := by
  have hμ : productMark FoldedLabel.glyph (FoldedSequence.straight f) = fun q => f.drawing (q 0) :=
    funext fun q => FoldedSequence.drawing_straight f _ _
  -- the symmetry between two maps of one diagram onto the surfaces
  have key : ∀ {Z : FoldedSequence f' g'} {θ τ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)},
      IsDiagramMap θ Z (FoldedSequence.straight f) → IsDiagramMap τ Z (FoldedSequence.straight f) →
      IsPiecewiseAffine (θ.symm.trans τ) ∧ IsPiecewiseAffine (θ.symm.trans τ).symm ∧
        (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ.symm.trans τ p = p) ∧
        ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 →
          (f.drawing ((θ.symm.trans τ) p).1).stratum = (f.drawing p.1).stratum := by
    intro Z θ τ hθ hτ
    have pa : ∀ {η : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}, IsDiagramMap η Z (FoldedSequence.straight f) →
        IsPiecewiseAffine η ∧ IsPiecewiseAffine η.symm := fun {η} hη =>
      ⟨isPiecewiseAffine_of_prismMap hη.keeps.isPiecewiseAffine,
        isPiecewiseAffine_of_prismMap (θ := η.symm) hη.keeps.isPiecewiseAffine_symm⟩
    refine ⟨(pa hτ).1.comp (pa hθ).2, (pa hθ).1.comp (pa hτ).2, fun p hp => ?_, fun p _ _ => ?_⟩
    · rw [Homeomorph.trans_apply, θ.symm_apply_eq.2 (hθ.outside p hp).symm, hτ.outside p hp]
    · have h₁ : _ = _ := hθ.keeps.stratum_eq ![(θ.symm p).1, (θ.symm p).2, 0] (mem_univ _)
      have h₂ : _ = _ := hτ.keeps.stratum_eq ![(θ.symm p).1, (θ.symm p).2, 0] (mem_univ _)
      rw [hμ] at h₁ h₂
      simpa [prismMap] using h₂.trans h₁.symm
  obtain ⟨hg₀, hg₀', hfix₀, hstr₀⟩ := key hs.bottom ht.bottom
  obtain ⟨hg₁, hg₁', hfix₁, hstr₁⟩ := key hs.top ht.top
  have mem : ∀ x, turnFace true θ₁ (turnFace false θ₀ ((P.sphereChart X X').toHomeomorph x).1) ∈
      cubeBoundary := fun x => turnFace_mem_cubeBoundary hs.top.outside _
    (turnFace_mem_cubeBoundary hs.bottom.outside _ ((P.sphereChart X X').toHomeomorph x).2)
  have hp := hs.pictured
  rw [hμ] at hp
  have h₁ := hp.turn_straight f false _ hg₀ hg₀' hfix₀ hstr₀ one_pos le_rfl
    (fun x => isEmpty_empty.elim x) mem
  have h₂ := h₁.turn_straight f true _ hg₁ hg₁' hfix₁ hstr₁ one_pos le_rfl
    (fun x => isEmpty_empty.elim x) fun x => turnFace_mem_cubeBoundary hfix₀ _ (mem x)
  have hpt := ht.pictured
  rw [hμ] at hpt
  refine h₂.unique ?_
  convert hpt using 1
  funext x
  set q := ((P.sphereChart X X').toHomeomorph x).1
  rcases eq_or_ne (q 2) 0 with h0 | h0
  · simp [turnFace, h0]
  rcases eq_or_ne (q 2) 1 with h1 | h1
  · simp [turnFace, h1]
  · simp [turnFace, h0, h1]

/-- Rigidity: two cells over a diagram that is pulled straight, with the same ends, are equal. -/
theorem IsCell.eq_of_straight {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hθ : IsDiagramMap θ X (FoldedSequence.straight f))
    (hX : IsTame univ (productMark FoldedLabel.glyph X) (fun _ => []) 0)
    (hX' : IsTame univ (productMark FoldedLabel.glyph X') (fun _ => []) 0)
    (hs : P.IsCell s) (ht : P.IsCell t) : s = t := by
  obtain ⟨θs, hs'⟩ := hs.exists_isProductCell hθ hX hX' (isTame_productMark_straight f)
  obtain ⟨θt, ht'⟩ := ht.exists_isProductCell hθ hX hX' (isTame_productMark_straight f)
  exact IsProductCell.eq_straight f hs' ht'

variable (P)

/-- The triangulator is the product cell over the straight surfaces whose bottom is turned by any
map of diagrams from the Z. -/
theorem isProductCell_triangulatorBall {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hθ : IsPiecewiseAffine θ)
    (hθ' : IsPiecewiseAffine θ.symm)
    (h : IsDiagramMap θ (FoldedSequence.zorro f) (FoldedSequence.straight f)) :
    P.IsProductCell (P.triangulatorBall f).toHom (FoldedSequence.straight f) θ
      (Homeomorph.refl _) := by
  refine ⟨h, IsDiagramMap.refl fun _ _ => rfl, ?_⟩
  rw [show productMark FoldedLabel.glyph (FoldedSequence.straight f) = fun q => f.drawing (q 0)
    from funext fun q => FoldedSequence.drawing_straight f _ _]
  have hp := P.triangulatorBall_isPictured f hθ hθ' h.outside (fun p _ => ?_) (fun _ => 0)
  · convert hp using 1
    funext x
    generalize turnFace false θ _ = q
    simp only [turnFace, if_true, Homeomorph.refl_apply, id_eq]
    split_ifs
    · funext i
      fin_cases i <;> rfl
    · rfl
  · exact (h.keeps.stratum_eq ![p.1, p.2, 0] (mem_univ _)).symm

/-- The triangulator is a cell. -/
theorem isCell_triangulatorBall {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hθ : IsPiecewiseAffine θ)
    (hθ' : IsPiecewiseAffine θ.symm)
    (h : IsDiagramMap θ (FoldedSequence.zorro f) (FoldedSequence.straight f))
    (hZ : IsTame univ (productMark FoldedLabel.glyph (FoldedSequence.zorro f)) (fun _ => []) 0) :
    P.IsCell (P.triangulatorBall f).toHom :=
  (P.isProductCell_triangulatorBall f hθ hθ' h).isCell hZ (isTame_productMark_straight f)

end DualPresentation

end DefectTQFT

end
