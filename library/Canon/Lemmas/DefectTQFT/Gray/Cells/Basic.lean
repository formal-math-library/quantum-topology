import Canon.DefectTQFT.Gray.DualPresentation
import Canon.Lemmas.DefectTQFT.Gray.Engine.KeepsMarks
import Canon.Lemmas.DefectTQFT.Gray.Rigid.StraightPicture

/-!
# Product cells

A map of diagrams is a homeomorphism of the plane, the identity outside the square, whose prism
carries the product picture of one diagram to that of another. A product cell over a diagram `X₀`
is a closed ball pictured as the product on `X₀` whose two ends are turned by maps of diagrams
onto `X₀`: one for the bottom, one for the top.

## Main definitions and results

* `DefectTQFT.prismMap`, `DefectTQFT.IsDiagramMap` with `refl`, `trans`, `symm`.
* `DefectTQFT.DualPresentation.IsProductCell`, `DefectTQFT.DualPresentation.IsProductCell.rebase`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

/-- The prism over a homeomorphism of the plane of the first two coordinates. -/
def prismMap (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun q := ![(θ (q 0, q 1)).1, (θ (q 0, q 1)).2, q 2]
  invFun q := ![(θ.symm (q 0, q 1)).1, (θ.symm (q 0, q 1)).2, q 2]
  left_inv q := by funext i; fin_cases i <;> simp
  right_inv q := by funext i; fin_cases i <;> simp
  continuous_toFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  continuous_invFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

@[simp]
theorem prismMap_refl : prismMap (Homeomorph.refl (ℝ × ℝ)) = Homeomorph.refl _ :=
  Homeomorph.ext fun q => by
    show ![q 0, q 1, q 2] = q
    funext i; fin_cases i <;> rfl

theorem prismMap_trans (θ θ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    prismMap (θ.trans θ') = (prismMap θ).trans (prismMap θ') :=
  Homeomorph.ext fun _ => rfl

theorem prismMap_symm (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : prismMap θ.symm = (prismMap θ).symm :=
  Homeomorph.ext fun _ => rfl

/-- A map fixed outside the open square sends the square into itself. -/
theorem mem_square_of_fixed {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hθ : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ p = p) {p : ℝ × ℝ} :
    ((θ p).1 ∈ Icc 0 1 ∧ (θ p).2 ∈ Icc 0 1) ↔ (p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1) := by
  by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1
  swap
  · rw [hθ p (not_and_or.1 hp)]
  refine iff_of_true ?_ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  by_contra hn
  have hout : (θ p).1 ∉ Ioo (0 : ℝ) 1 ∨ (θ p).2 ∉ Ioo (0 : ℝ) 1 :=
    (not_and_or.1 hn).imp (fun h h' => h (Ioo_subset_Icc_self h'))
      fun h h' => h (Ioo_subset_Icc_self h')
  exact hn (by
    rw [θ.injective (hθ _ hout)]
    exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g f' g' f'' g'' : SurfaceWord A.data a b}

/-- The homeomorphism of the plane, fixed outside the open square, carries one diagram to the
other, as a prism with orientations. -/
structure IsDiagramMap (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (X : FoldedSequence f g)
    (X₀ : FoldedSequence f' g') : Prop where
  outside : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ p = p
  keeps : KeepsMarks (prismMap θ) univ (productMark FoldedLabel.glyph X)
    (productMark FoldedLabel.glyph X₀)

/-- The empty object has no points. -/
theorem isEmpty_empty : IsEmpty (DefectObj.empty D).complex.Space :=
  ⟨fun x => by
    have := x.2.2.2.1
    simp [DefectObj.empty, StratifiedComplex.faces, StratifiedComplex.empty] at this⟩

namespace IsDiagramMap

variable {θ θ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {X : FoldedSequence f g} {Y : FoldedSequence f' g'}
  {W : FoldedSequence f'' g''}

/-- Diagrams drawn alike. -/
theorem refl (h : ∀ x y, X.drawing FoldedLabel.glyph x y = Y.drawing FoldedLabel.glyph x y) :
    IsDiagramMap (Homeomorph.refl _) X Y :=
  ⟨fun _ _ => rfl, prismMap_refl ▸ KeepsMarks.refl fun q _ => h (q 0) (q 1)⟩

/-- Composites of maps of diagrams. -/
theorem trans (h : IsDiagramMap θ X Y) (h' : IsDiagramMap θ' Y W)
    (hX : IsTame univ (productMark FoldedLabel.glyph X) (fun _ => []) 0)
    (hW : IsTame univ (productMark FoldedLabel.glyph W) (fun _ => []) 0) :
    IsDiagramMap (θ.trans θ') X W := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, h.outside p hp, h'.outside p hp]
  · rw [prismMap_trans]
    refine h.keeps.trans h'.keeps (mapsTo_univ _ _) hX.isVolume ?_
    rw [image_univ, ((prismMap θ).trans (prismMap θ')).surjective.range_eq]
    exact hW.isVolume

/-- The inverse map of diagrams. -/
theorem symm (h : IsDiagramMap θ X Y)
    (hX : IsTame univ (productMark FoldedLabel.glyph X) (fun _ => []) 0) :
    IsDiagramMap θ.symm Y X := by
  refine ⟨fun p hp => θ.symm_apply_eq.2 (h.outside p hp).symm, ?_⟩
  rw [prismMap_symm]
  exact h.keeps.symm hX (by rw [image_univ, (prismMap θ).surjective.range_eq])

/-- The prism keeps the cube. -/
theorem image_cube (h : IsDiagramMap θ X Y) :
    prismMap θ '' {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
  have key : ∀ q : Fin 3 → ℝ,
      (∀ i, prismMap θ q i ∈ Icc (0 : ℝ) 1) ↔ ∀ i, q i ∈ Icc (0 : ℝ) 1 := fun q => by
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    show ((θ (q 0, q 1)).1 ∈ _ ∧ (θ (q 0, q 1)).2 ∈ _ ∧ q 2 ∈ _) ↔ _
    rw [← and_assoc, mem_square_of_fixed h.outside, and_assoc]
    rfl
  refine subset_antisymm (image_subset_iff.2 fun q hq => (key q).2 hq) fun q hq =>
    ⟨(prismMap θ).symm q, (key _).1 ?_, (prismMap θ).apply_symm_apply q⟩
  rwa [(prismMap θ).apply_symm_apply]

/-- A map of diagrams after the ends turned below and above. -/
theorem prismMap_turnFace (h : IsDiagramMap θ X Y) (θ₀ θ₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    {q : Fin 3 → ℝ} (hq : q ∈ cubeBoundary) :
    prismMap θ (turnFace true θ₁ (turnFace false θ₀ q)) =
      turnFace true (θ₁.trans θ) (turnFace false (θ₀.trans θ) q) := by
  rcases eq_or_ne (q 2) 0 with h0 | h0
  · simp [turnFace, prismMap, h0]
  rcases eq_or_ne (q 2) 1 with h1 | h1
  · simp [turnFace, prismMap, h1]
  obtain ⟨-, i, hi⟩ := hq
  have hedge : (q 0, q 1).1 ∉ Ioo (0 : ℝ) 1 ∨ (q 0, q 1).2 ∉ Ioo (0 : ℝ) 1 := by
    fin_cases i
    · exact .inl (by rcases hi with h | h <;> simp at h <;> simp [h])
    · exact .inr (by rcases hi with h | h <;> simp at h <;> simp [h])
    · simp_all
  simp only [turnFace, Bool.false_eq_true, if_false, if_true, h0, h1]
  show ![(θ (q 0, q 1)).1, (θ (q 0, q 1)).2, q 2] = q
  rw [h.outside _ hedge]
  funext i
  fin_cases i <;> rfl

end IsDiagramMap

namespace DualPresentation

variable (P : DualPresentation A) {X X' : FoldedSequence f g}

/-- The closed ball is pictured as the product on `X₀` with the bottom of its end turned by `θ`
and the top by `θ'`. -/
structure IsProductCell (s : DefectObj.empty D ⟶ P.sphere X X') (X₀ : FoldedSequence f' g')
    (θ θ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  bottom : IsDiagramMap θ X X₀
  top : IsDiagramMap θ' X' X₀
  pictured : IsPicturedHom s {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} (productMark FoldedLabel.glyph X₀)
    (fun _ => 0)
    fun x => turnFace true θ' (turnFace false θ ((P.sphereChart X X').toHomeomorph x).1)

variable {P}

/-- A cell moved to a diagram that its diagram is mapped to. -/
theorem IsProductCell.rebase {s : DefectObj.empty D ⟶ P.sphere X X'}
    {X₀ : FoldedSequence f' g'} {X₁ : FoldedSequence f'' g''}
    {θ θ' ζ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (h : P.IsProductCell s X₀ θ θ') (hζ : IsDiagramMap ζ X₀ X₁)
    (hX : IsTame univ (productMark FoldedLabel.glyph X) (fun _ => []) 0)
    (hX' : IsTame univ (productMark FoldedLabel.glyph X') (fun _ => []) 0)
    (hX₁ : IsTame univ (productMark FoldedLabel.glyph X₁) (fun _ => []) 0) :
    P.IsProductCell s X₁ (θ.trans ζ) (θ'.trans ζ) := by
  refine ⟨h.bottom.trans hζ hX hX₁, h.top.trans hζ hX' hX₁, ?_⟩
  obtain ⟨V, hV, hp⟩ := h.pictured
  refine ⟨V, hV, (hp.push (hζ.keeps.mono (subset_univ _)) hζ.image_cube
    (IsVolume.mono hX₁.isVolume (subset_univ _))).congr_places
    (fun x => isEmpty_empty.elim x) fun x => ?_⟩
  exact hζ.prismMap_turnFace θ θ' ((P.sphereChart X X').toHomeomorph x).2

end DualPresentation

end DefectTQFT

end
