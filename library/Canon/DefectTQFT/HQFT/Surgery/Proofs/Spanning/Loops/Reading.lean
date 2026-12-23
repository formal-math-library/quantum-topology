/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Place
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Space

/-!
# The coloured loops, read from the drawing space

The arcs of the loops outside the sector, with one coupon on the square of the sector, are read in
the handlebody as the figure of a colouring of the loops.

## Main results

* `SkeinStructure.GraphBasis.IsLocalFunction.exists_loopGraph`: the colouring of the loops.
-/

open scoped Manifold ContDiff Topology
open Set Filter CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB
open SkeinStructure.GraphBasis FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

variable {g : ℕ}

/-- The chart of the standard handlebody at a point of the drawing space near the loops. -/
theorem mdifferentiableAt_ofSpace_polarSpace {p : ℝ × ℝ × ℝ}
    (hp : polarSpace p ∈ Model.openSolid g) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Model.ofSpace g ∘ polarSpace) p :=
  (((Model.contMDiffOn_ofSpace g).contMDiffAt
    ((Model.isOpen_openSolid g).mem_nhds hp)).mdifferentiableAt (by simp)).comp p
    (contDiff_polarSpace.differentiable (by simp) p).mdifferentiableAt

/-- The coordinates of an arc of the loops, at a place of its box. -/
def arcPlace (g i : ℕ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (sheetHeight g / 2 * q.2.2, loopScale g (4 * (i : ℝ) + 1 + 1 * q.1),
    -(3 * Real.pi / 4) + 3 * Real.pi / 2 * q.2.1)

/-- An arc of the loops in these coordinates. -/
theorem arcSpace_eq (g i : ℕ) : arcSpace g i = polarSpace ∘ arcPlace g i :=
  rfl

/-- The middle line of an arc in these coordinates. -/
theorem arcPlace_middle {i : ℕ} (hi : i < g) (s : ℝ) :
    arcPlace g i (1 / 2, s, 0) =
      (0, loopRadius i, -(3 * Real.pi / 4) + 3 * Real.pi / 2 * s) := by
  simp only [arcPlace, loopScale_arc hi (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num), mul_zero,
    sub_self, zero_div, add_zero]

/-- The middle line of an arc is inside. -/
theorem polarSpace_loop_mem {i : ℕ} (hi : i < g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    polarSpace (0, loopRadius i, -(3 * Real.pi / 4) + 3 * Real.pi / 2 * s) ∈
      Model.openSolid g := by
  rw [← arcPlace_middle hi s]
  exact arcSpace_mem hi (q := (1 / 2, s, 0)) ⟨by norm_num, hs, by norm_num⟩

/-- The length and the height of an arc go to multiples of the angle and of the height. -/
theorem fderiv_arcPlace (g i : ℕ) (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (arcPlace g i) q (0, 1, 0) = (3 * Real.pi / 2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ∧
      fderiv ℝ (arcPlace g i) q (0, 0, 1) = (sheetHeight g / 2) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have hr : HasFDerivAt (fun q : ℝ × ℝ × ℝ => loopScale g (4 * (i : ℝ) + 1 + 1 * q.1))
      (deriv (loopScale g) (4 * (i : ℝ) + 1 + 1 * q.1) •
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) q :=
    (((contDiff_loopScale g).differentiable (by simp)).differentiableAt.hasDerivAt
      ).comp_hasFDerivAt q ((hasFDerivAt_fst.const_mul (1 : ℝ)).const_add _)
  have hh : HasFDerivAt (fun q : ℝ × ℝ × ℝ => sheetHeight g / 2 * q.2.2)
      ((sheetHeight g / 2) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd.const_mul _
  have hθ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => -(3 * Real.pi / 4) + 3 * Real.pi / 2 * q.2.1)
      ((3 * Real.pi / 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    (hasFDerivAt_snd.fst.const_mul _).const_add _
  have hd : HasFDerivAt (arcPlace g i) _ q := hh.prodMk (hr.prodMk hθ)
  rw [hd.fderiv]
  constructor <;> simp

/-- The differential of the middle line of an arc, lengthwise and across. -/
theorem mfderiv_arc_middle {i : ℕ} (hi : i < g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Model.ofSpace g ∘ arcSpace g i) (1 / 2, s, 0)
        ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
      (3 * Real.pi / 2) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Model.ofSpace g ∘ polarSpace)
        (0, loopRadius i, -(3 * Real.pi / 4) + 3 * Real.pi / 2 * s)
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Model.ofSpace g ∘ arcSpace g i) (1 / 2, s, 0)
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
      (sheetHeight g / 2) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Model.ofSpace g ∘ polarSpace)
        (0, loopRadius i, -(3 * Real.pi / 4) + 3 * Real.pi / 2 * s)
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have hd : DifferentiableAt ℝ (arcPlace g i) (1 / 2, s, 0) := by
    have := (contDiff_loopScale g).differentiable (n := ∞) (by simp)
    unfold arcPlace
    fun_prop
  have h := mfderiv_comp (1 / 2, s, 0)
    (mdifferentiableAt_ofSpace_polarSpace
      (g := g) (by rw [arcPlace_middle hi]; exact polarSpace_loop_mem hi hs))
    hd.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h
  obtain ⟨e₁, e₂⟩ := fderiv_arcPlace g i (1 / 2, s, 0)
  rw [arcSpace_eq, ← Function.comp_assoc, h, arcPlace_middle hi]
  generalize hΛ : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Model.ofSpace g ∘ polarSpace)
    (0, loopRadius i, -(3 * Real.pi / 4) + 3 * Real.pi / 2 * s) :
      (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) = Λ
  exact ⟨(congrArg Λ e₁).trans (Λ.map_smul _ _), (congrArg Λ e₂).trans (Λ.map_smul _ _)⟩

/-- Multiples of proportional values of two linear maps. -/
theorem apply_smul_of_proportional (L₁ L₂ : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))
    {v y : ℝ × ℝ × ℝ} {Y : EuclideanSpace ℝ (Fin (2 + 1))} {c : ℝ} (h₁ : L₁ v = Y)
    (h₂ : L₂ y = c • Y) (t : ℝ) : L₁ ((t * c) • v) = t • L₂ y := by
  rw [map_smul, h₁, h₂, smul_smul]

/-- Combinations of proportional values of two linear maps. -/
theorem apply_add_of_proportional (L₁ L₂ : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))
    {v y v' y' : ℝ × ℝ × ℝ} {Y Y' : EuclideanSpace ℝ (Fin (2 + 1))} {c c' : ℝ} (h₁ : L₁ v = Y)
    (h₂ : L₂ y = c • Y) (h₁' : L₁ v' = Y') (h₂' : L₂ y' = c' • Y') (t t' : ℝ) :
    L₁ ((t * c) • v + (t' * c') • v') = t • L₂ y + t' • L₂ y' := by
  rw [map_add, apply_smul_of_proportional L₁ L₂ h₁ h₂, apply_smul_of_proportional L₁ L₂ h₁' h₂']

end ShortProofs.SurgeryHQFT

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type*} [CommRing k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {N : Type*} [AddCommGroup N] [Module k N] {g : ℕ}
  {v : DecoratedCobordism DecoratedSurface.empty (loopSurface g : DecoratedSurface C) → N}

/-- **The reading of the loops**: the arcs outside the sector with one coupon on its square are
shown with the value of a colouring of the loops. -/
theorem IsLocalFunction.exists_loopGraph (hv : IsLocalFunction k θ v) (hg : 0 < g)
    (p₀ : (Model.surface g).carrier) (a : Fin g → C)
    (f : RibbonGraphB.tensorList (List.ofFn a) ⟶ RibbonGraphB.tensorList (List.ofFn a))
    {G : Figure C} {w : unitSquare → ℝ × ℝ × ℝ} (hw : IsSameCoupon (unitSquare.domRestrict (loopSquare g)) w)
    (hfst : G.1 = loopArcs g a) (hsnd : G.2 = {(w, Arrow.mk f)})
    (hG : IsShown (loopModel g) G) :
    ∃ (γ : GraphColours (modelLoops hg p₀) C)
      (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := (loopSurface g : DecoratedSurface C)) (Model.bordism g)),
      T.figure = γ.figure ∧ figureValue v (loopModel g) G = v ⟨Model.bordism g, T, 0⟩ := by
  obtain ⟨T, hT', hvec⟩ := hv.exists_graph hG
    ⟨_, (hG.mem_drawingSpace.2 (w, Arrow.mk f) (by rw [hsnd]; rfl)
      ⟨(0, 0), by norm_num, by norm_num⟩).1⟩
  let γ : GraphColours (modelLoops hg p₀) C := ⟨fun x => a x.2, fun _ => f⟩
  refine ⟨γ, T, hT'.trans ?_, hvec⟩
  let χ : ℝ × ℝ × ℝ → (Model.bordism g).carrier := Model.ofSpace g ∘ cubeShear g
  show Figure.image (𝓡∂ (2 + 1)) χ G = γ.figure
  have hχ : χ ∘ loopPlace g = Model.ofSpace g ∘ polarSpace :=
    funext fun p => congrArg (Model.ofSpace g) (cubeShear_loopPlace g p)
  have hD : ∀ {p}, polarSpace p ∈ Model.openSolid g → ∀ v : ℝ × ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (loopPlace g p) (fderiv ℝ (loopPlace g) p v) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Model.ofSpace g ∘ polarSpace) p v := by
    intro p hp v
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (loopPlace g p) :=
      (((Model.contMDiffOn_ofSpace g).contMDiffAt ((Model.isOpen_openSolid g).mem_nhds
        (by rwa [cubeShear_loopPlace]))).mdifferentiableAt (by simp)).comp _
        ((Model.contDiff_shearMap g _ _ _ contDiff_const).differentiable (by simp) _
          ).mdifferentiableAt
    have h := mfderiv_comp p hm
      ((contDiff_loopPlace g).differentiable (by simp) p).mdifferentiableAt
    rw [mfderiv_eq_fderiv, hχ] at h
    exact (congrArg (fun L => L v) h).symm
  have hpi := Real.pi_pos
  have hH := sheetHeight_pos g
  refine Prod.ext ?_ (Set.ext fun W => ?_)
  · ext z
    constructor
    · rintro ⟨z₀, hz₀, rfl⟩
      rw [hfst] at hz₀
      obtain ⟨i, φ, hφ, α, hα, β, hβ, ε, rfl⟩ := hz₀
      have hφ' : (φ + 3 * Real.pi / 4) / (3 * Real.pi / 2) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hφ.1]) (by positivity),
          (div_le_one (by positivity)).2 (by linarith [hφ.2])⟩
      obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1,
          φ = -(3 * Real.pi / 4) + 3 * Real.pi / 2 * s :=
        ⟨_, hφ', by rw [mul_div_cancel₀ _ (by positivity)]; ring⟩
      obtain ⟨e₁, e₂⟩ := mfderiv_arc_middle i.2 hs
      have hp := polarSpace_loop_mem i.2 hs
      refine ⟨⟨(0 : Fin 1), i⟩, s, hs, α / (3 * Real.pi / 2), by positivity,
        β / (sheetHeight g / 2), by positivity, ε / (3 * Real.pi / 2),
        figurePoint_ext ?_ ?_ ?_ _⟩
      · show χ (loopPlace g _) = Model.ofSpace g (arcSpace g i (1 / 2, s, 0))
        rw [arcSpace_eq, Function.comp_apply, arcPlace_middle (g := g) i.2]
        exact congrFun hχ _
      · exact (congrArg (mfderiv _ _ χ _) (congrArg (· • fderiv ℝ (loopPlace g) _ _)
          (div_mul_cancel₀ α (by positivity : (3 * Real.pi / 2 : ℝ) ≠ 0)).symm)).trans
          (apply_smul_of_proportional _ _ (hD hp _) e₁ _)
      · exact (congrArg (mfderiv _ _ χ _) (congrArg₂ (· + ·)
          (congrArg (· • fderiv ℝ (loopPlace g) _ _)
            (div_mul_cancel₀ β (by positivity : (sheetHeight g / 2 : ℝ) ≠ 0)).symm)
          (congrArg (· • fderiv ℝ (loopPlace g) _ _)
            (div_mul_cancel₀ ε (by positivity : (3 * Real.pi / 2 : ℝ) ≠ 0)).symm))).trans
          (apply_add_of_proportional _ _ (hD hp _) e₂ (hD hp _) e₁ _ _)
    · rintro ⟨⟨c, (i : Fin g)⟩, s, hs, α, hα, β, hβ, ε, rfl⟩
      obtain ⟨e₁, e₂⟩ := mfderiv_arc_middle (g := g) i.2 hs
      have hp := polarSpace_loop_mem (g := g) i.2 hs
      refine ⟨_, hfst.ge ⟨i, -(3 * Real.pi / 4) + 3 * Real.pi / 2 * s, ?_,
        α * (3 * Real.pi / 2), by positivity, β * (sheetHeight g / 2), by positivity,
        ε * (3 * Real.pi / 2), rfl⟩,
        figurePoint_ext ?_ ?_ ?_ _⟩
      · exact ⟨le_add_of_nonneg_right (by have := hs.1; positivity),
          by nlinarith [hs.2]⟩
      · show χ (loopPlace g _) = Model.ofSpace g (arcSpace g i (1 / 2, s, 0))
        rw [arcSpace_eq, Function.comp_apply, arcPlace_middle (g := g) i.2]
        exact congrFun hχ _
      · exact apply_smul_of_proportional _ _ (hD hp _) e₁ _
      · exact apply_add_of_proportional _ _ (hD hp _) e₂ (hD hp _) e₁ _ _
  · have hsq : IsSameCoupon (unitSquare.domRestrict (square (modelLoops hg p₀) (0 : Fin 1)))
        (χ ∘ w) := by
      obtain ⟨ρ, hρ, hb⟩ := hw
      refine ⟨ρ, fun q => ?_, hb⟩
      show χ (w q) = Model.ofSpace g (couponSpace g ((ρ q).1.1, (ρ q).1.2, 0))
      rw [hρ]
      show Model.ofSpace g (cubeShear g (loopSquare g (ρ q).1)) = _
      rw [← toCube_couponSpace, cubeShear_toCube]
    constructor
    · rintro ⟨w₀, hw₀, e, hW⟩
      rw [hsnd, mem_singleton_iff] at hw₀
      subst hw₀
      exact ⟨(0 : Fin 1), e, hsq.trans hW⟩
    · rintro ⟨c, e, hW⟩
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨_, hsnd.ge rfl, e, hsq.symm.trans hW⟩

end SkeinStructure.GraphBasis

end
