/-
The values of recoloured presentations are linear in a cube.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.KirbyCut
import Canon.DGGPR.Proofs.Local.PresentedValues

/-!
# Recoloured presentations are linear in a cube

Let diagrams show expressions in a cube away from annuli with the same points and agree outside,
and give the annuli colours of their own.  The recoloured diagrams still differ in the cube alone,
so a linear relation between the Reshetikhin–Turaev values of the expressions is one between those
of the recoloured diagrams.

## Main results

* `DefectTQFT.RT.isCubePicture_of_isRecolouring`: recoloured annuli keep pictures in a cube.
* `DefectTQFT.RT.sum_mul_recolouring_eq_zero`: linearity for every colouring of the annuli.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

universe w v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Picture

variable [RightRigidCategory C]

/-- **Recolouring the annuli one by one keeps pictures in a cube**: the annuli lie off the cube
and have the same points in all diagrams. -/
theorem isCubePicture_of_isRecolouring {m n : ℕ} {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    {F : Fin m → Figure C} {G G' : Fin m → Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (κ : ∀ a, Fin n → Fin (G a).graph.ribbons) (V : Fin n → C)
    (hG' : ∀ a, (G a).IsRecolouring (κ a) V (G' a))
    (h : SurfaceDiagram.IsCubePicture ε F fun a => (G a).toSurface)
    (hoff : ∀ a j, ∀ s ∈ Icc (0 : ℝ) 1,
      ((((G a).strand (κ a j) s).1, ((G a).strand (κ a j) s).2.1),
        ((G a).strand (κ a j) s).2.2) ∉ ε '' Icc 0 1)
    (hsame : ∀ a a' j, (G a).strand (κ a j) '' Icc 0 1 = (G a').strand (κ a' j) '' Icc 0 1) :
    SurfaceDiagram.IsCubePicture ε F fun a => (G' a).toSurface := by
  have h₂ : ∀ a, (G' a).toSurface.figure.2 = (G a).toSurface.figure.2 := fun a => by
    rw [Diagram.figure_toSurface, Diagram.figure_toSurface, RibbonGraphB.Figure.toSurface, RibbonGraphB.Figure.toSurface,
      (hG' a).1]
  have h₁ : ∀ a z, z ∈ (G' a).toSurface.figure.1 ↔ ∃ X : C,
      (z.1, z.2.1, z.2.2.1, X) ∈ (G a).toSurface.figure.1 ∧
        ((∀ j, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ ((((G a).strand (κ a j) s).1,
            ((G a).strand (κ a j) s).2.1), ((G a).strand (κ a j) s).2.2)) ∧ z.2.2.2 = X ∨
          ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = ((((G a).strand (κ a j) s).1,
            ((G a).strand (κ a j) s).2.1), ((G a).strand (κ a j) s).2.2) ∧ z.2.2.2 = V j) := by
    intro a z
    rw [Diagram.figure_toSurface, Diagram.figure_toSurface, RibbonGraphB.Figure.toSurface, RibbonGraphB.Figure.toSurface,
      (hG' a).2]
    constructor
    · rintro ⟨w, ⟨X, hX, hc⟩, rfl⟩
      refine ⟨X, ⟨_, hX, rfl⟩, ?_⟩
      rcases hc with ⟨hne, hY⟩ | ⟨j, s, hs, hp, hY⟩
      · exact Or.inl ⟨fun j s hs e => hne j s hs (surfacePt_injective e), hY⟩
      · exact Or.inr ⟨j, s, hs, congrArg surfacePt hp, hY⟩
    · rintro ⟨X, ⟨w, hw, e⟩, hc⟩
      refine ⟨(w.1, w.2.1, w.2.2.1, z.2.2.2), ⟨X, ?_, ?_⟩, ?_⟩
      · exact (show w.2.2.2 = X from congrArg (fun p => p.2.2.2) e) ▸ hw
      · have hp : surfacePt w.1 = z.1 := congrArg Prod.fst e
        rcases hc with ⟨hne, hY⟩ | ⟨j, s, hs, hj, hY⟩
        · exact Or.inl ⟨fun j s hs hj => hne j s hs (hp.symm.trans (congrArg surfacePt hj)), hY⟩
        · exact Or.inr ⟨j, s, hs, surfacePt_injective (hp.trans hj), hY⟩
      · exact Prod.ext (congrArg Prod.fst e :) (Prod.ext (congrArg (fun p => p.2.1) e :)
          (Prod.ext (congrArg (fun p => p.2.2.1) e :) rfl))
  refine ⟨h.cube, fun a => Prod.ext ?_ ?_, fun a a' => Prod.ext ?_ ?_⟩
  · rw [← congrArg Prod.fst (h.inside_eq a)]
    refine Set.ext fun z => ⟨?_, fun hz => ⟨(h₁ a z).2 ⟨z.2.2.2, hz.1, Or.inl ⟨?_, rfl⟩⟩, hz.2⟩⟩
    · rintro ⟨hz, hi⟩
      obtain ⟨X, hX, ⟨-, hY⟩ | ⟨j, s, hs, hp, -⟩⟩ := (h₁ a z).1 hz
      · subst hY
        exact ⟨hX, hi⟩
      · exact absurd (hp ▸ hi) (hoff a j s hs)
    · intro j s hs e
      exact hoff a j s hs (e ▸ hz.2)
  · refine Eq.trans (Set.ext fun w => ?_) (congrArg Prod.snd (h.inside_eq a))
    exact and_congr_left' (Set.ext_iff.1 (h₂ a) w)
  · suffices H : ∀ a a', ((G' a).toSurface.figure.outside (ε '' Icc 0 1)).1 ⊆
        ((G' a').toSurface.figure.outside (ε '' Icc 0 1)).1 from (H a a').antisymm (H a' a)
    rintro b b' z ⟨hz, ho⟩
    obtain ⟨X, hX, hc⟩ := (h₁ b z).1 hz
    have hX' : (z.1, z.2.1, z.2.2.1, X) ∈ ((G b').toSurface.figure.outside (ε '' Icc 0 1)).1 :=
      h.outside_eq b b' ▸ ⟨hX, ho⟩
    refine ⟨(h₁ b' z).2 ⟨X, hX'.1, ?_⟩, ho⟩
    rcases hc with ⟨hne, hY⟩ | ⟨j, s, hs, hp, hY⟩
    · refine Or.inl ⟨fun j s hs e => ?_, hY⟩
      obtain ⟨s', hs', e'⟩ := hsame b' b j ▸ mem_image_of_mem ((G b').strand (κ b' j)) hs
      exact hne j s' hs' (e.trans (congrArg surfacePt e'.symm))
    · obtain ⟨s', hs', e'⟩ := hsame b b' j ▸ mem_image_of_mem ((G b).strand (κ b j)) hs
      exact Or.inr ⟨j, s', hs', hp.trans (congrArg surfacePt e'.symm), hY⟩
  · have e : ∀ b, ((G' b).toSurface.figure.outside (ε '' Icc 0 1)).2 =
        ((G b).toSurface.figure.outside (ε '' Icc 0 1)).2 := fun b =>
      Set.ext fun w => and_congr_left' (Set.ext_iff.1 (h₂ b) w)
    exact (e a).trans ((congrArg Prod.snd (h.outside_eq a a')).trans (e a').symm)

end Picture

variable [RigidCategory C] [BraidedCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Linearity in a cube for one colouring of the annuli.** -/
theorem sum_mul_recolouring_eq_zero (hθ : TensorCat.IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C)))) {ι : Type*} [Fintype ι]
    {X Y : FreeMonoidalCategory (C × Bool)} (E : ι → RibbonDiagramB C X Y) (c : ι → k)
    (hsum : ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0) {n : ℕ}
    (G : ι → Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (κ : ∀ a, Fin n → Fin (G a).graph.ribbons)
    (D : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    (hD : ∀ a, (D a).figure = RibbonDiagramB.figure (E a)) {δ : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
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
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := fun h => absurd
    (h1.1 (show algebraMap k (End (𝟙_ C)) 1 = algebraMap k (End (𝟙_ C)) 0 by
      rw [map_one, map_zero]; exact h)) one_ne_zero
  let v : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit → k :=
    fun A => TensorCat.endScalar k (RibbonDiagramB.eval θ A)
  have hvF : ∀ a, v (E' a) = F a := fun a =>
    (congrArg (TensorCat.endScalar k) (hev a)).trans (TensorCat.endScalar_smul_id k h0 _)
  let f := (Fintype.equivFin ι).symm
  rw [← f.sum_comp]
  simp only [← hvF]
  refine RibbonDiagramB.sum_mul_eq_zero_of_isCubePicture hθ v
    (fun _ _ h => congrArg (TensorCat.endScalar k) (RibbonDiagramB.eval_eq_of_isotopic hθ h))
    (fun b => G' (f b)) (fun b => E (f b)) (fun b => D (f b)) (fun b => hD _)
    (isCubePicture_of_isRecolouring (fun b => κ (f b)) V (fun b => hrec _) (hpic f)
      (fun b => hoff _) fun b b' => hsame _ _)
    (fun b => E' (f b)) (fun b => hpres _) (fun b => c (f b)) fun Z A B => ?_
  refine (f.sum_comp fun a => c a * v (A.comp (((RibbonDiagramB.id Z).tensor (E a)).comp B))).trans
    ?_
  let Φ : (RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) →ₗ[k] k :=
    { toFun := fun g => TensorCat.endScalar k
        (RibbonDiagramB.eval θ A ≫ (RibbonDiagramB.obj Z ◁ g) ≫ RibbonDiagramB.eval θ B)
      map_add' := fun g g' => by
        erw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
        exact TensorCat.endScalar_add h1 _ _
      map_smul' := fun r g => by
        erw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
        exact TensorCat.endScalar_smul h1 _ _ }
  have hΦ : ∀ a, v (A.comp (((RibbonDiagramB.id Z).tensor (E a)).comp B)) =
      Φ (RibbonDiagramB.eval θ (E a)) := fun a => by
    show TensorCat.endScalar k (RibbonDiagramB.eval θ A ≫
      (𝟙 (RibbonDiagramB.obj Z) ⊗ₘ RibbonDiagramB.eval θ (E a)) ≫ RibbonDiagramB.eval θ B) = _
    erw [id_tensorHom]
    rfl
  simpa [hΦ, map_sum, map_smul] using congrArg Φ hsum

end DefectTQFT.RT

end
