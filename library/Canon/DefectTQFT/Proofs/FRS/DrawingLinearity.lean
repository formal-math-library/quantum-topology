/-
Recoloured presentations that differ by drawings in a cube.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.CubeLinearity

/-!
# Recoloured presentations are linear in a cube of drawings

Let diagrams show drawings between centred boundaries in a cube away from annuli with the same
points and agree outside.  A linear relation between the values of the drawings is one between
those of the diagrams with recoloured annuli.

## Main results

* `DefectTQFT.RT.presentedVal_of_isPresentedBy`: presented diagrams have the value of the
  expression.
* `DefectTQFT.RT.sum_mul_recolouring_drawings_eq_zero`: linearity of recoloured presentations.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

universe v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {k : Type v} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- A closed diagram presented by an expression has the value of the expression. -/
theorem presentedVal_of_isPresentedBy (hθ : TensorCat.IsRibbon θ)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : G.IsPresentedBy E) :
    G.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty =
      (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).hom ≫ RibbonDiagramB.eval θ E ≫
        (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).inv := by
  obtain ⟨G₀, hG₀, hdef⟩ := h
  rw [← hdef.presentedVal_eq hθ]
  exact RibbonDiagramB.hasValue_presentedVal hθ E G₀ hG₀

/-- **Linearity in a cube of drawings, for one colouring of the annuli.** -/
theorem sum_mul_recolouring_drawings_eq_zero (hθ : TensorCat.IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C)))) {ι : Type*} [Fintype ι]
    {A A' : Boundary C} (hA : A.IsCentred) (hA' : A'.IsCentred) (D : ι → Diagram A A')
    (c : ι → k) (hsum : ∑ a, c a • (D a).presentedVal hθ hA hA' = 0) {n : ℕ}
    (G : ι → Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (κ : ∀ a, Fin n → Fin (G a).graph.ribbons) {δ : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hpic : ∀ {l : ℕ} (f : Fin l → ι),
      SurfaceDiagram.IsCubePicture δ (fun b => (D (f b)).figure) fun b => (G (f b)).toSurface)
    (hoff : ∀ a j, ∀ s ∈ Icc (0 : ℝ) 1,
      ((((G a).strand (κ a j) s).1, ((G a).strand (κ a j) s).2.1),
        ((G a).strand (κ a j) s).2.2) ∉ δ '' Icc 0 1)
    (hsame : ∀ a a' j, (G a).strand (κ a j) '' Icc 0 1 = (G a').strand (κ a' j) '' Icc 0 1)
    {V : Fin n → C} {F : ι → k}
    (hF : ∀ a, ∃ G' E', (G a).IsRecolouring (κ a) V G' ∧ G'.IsPresentedBy E' ∧
      RibbonDiagramB.eval θ E' = F a • 𝟙 (𝟙_ C)) :
    ∑ a, c a * F a = 0 := by
  choose G' E' hrec hpres hev using hF
  let f := (Fintype.equivFin ι).symm
  have key := Diagram.sum_presentedVal_eq_zero_of_isCubePicture hθ Boundary.isCentred_empty
    Boundary.isCentred_empty hA hA' (fun b => c (f b)) (fun b => G' (f b)) (fun b => D (f b))
    (isCubePicture_of_isRecolouring (fun b => κ (f b)) V (fun b => hrec _) (hpic f)
      (fun b => hoff _) fun b b' => hsame _ _)
    ((f.sum_comp fun a => c a • (D a).presentedVal hθ hA hA').trans hsum)
  rw [f.sum_comp fun a => c a •
    (G' a).presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty] at key
  simp only [presentedVal_of_isPresentedBy hθ (hpres _)] at key
  have key' : ∑ a, c a • RibbonDiagramB.eval θ (E' a) = 0 :=
    calc ∑ a, c a • RibbonDiagramB.eval θ (E' a)
        = (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).inv ≫
          (∑ a, c a • (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).hom ≫
            RibbonDiagramB.eval θ (E' a) ≫
              (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).inv) ≫
          (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).hom := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id,
              Category.comp_id, Iso.inv_hom_id_assoc]
      _ = 0 := (congrArg (fun g => (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).inv ≫ g ≫
          (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).hom) key).trans
        (by erw [Limits.zero_comp, Limits.comp_zero])
  have key'' : ∑ a, (c a * F a) • 𝟙 (𝟙_ C) = 0 :=
    (Finset.sum_congr rfl fun a _ => by
      rw [hev a]; exact mul_smul (c a) (F a) (𝟙 (𝟙_ C))).trans key'
  rw [← Finset.sum_smul] at key''
  refine h1.1 ?_
  rw [map_zero]
  exact (Algebra.algebraMap_eq_smul_one _).trans key''

end DefectTQFT.RT

end
