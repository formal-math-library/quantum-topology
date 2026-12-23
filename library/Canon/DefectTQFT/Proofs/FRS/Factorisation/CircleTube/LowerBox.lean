/-
The coupons on the lower half of the new core.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.LoopPairPlace
import Canon.DefectTQFT.Proofs.RT.Surgery.TubeLoop

/-!
# The lower half of the new core

On a loop of colour `x` along the new core an isomorphism of `y` with the dual of `x` puts two
coupons on the lower half: one across the angle `3 π / 2`, as across a glued disc, with the
inverse of the dimension of `y`, and the other nearer to the angle `π`.

## Main results

* `DefectTQFT.FRS.exists_lowerPair`: the two coupons and the vector.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB DGGPR Real
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- The negatives of shifted angles. -/
theorem image_neg_coe (c : ℝ) (J : Set ℝ) :
    Neg.neg '' ((fun t : ℝ => (t : Real.Angle)) '' ((fun u => c - u) '' J)) =
      (fun u : ℝ => ((u - c : ℝ) : Real.Angle)) '' J := by
  simp only [image_image]
  refine congrArg (· '' J) (funext fun u => ?_)
  rw [← Real.Angle.coe_neg, neg_sub]

/-- **The coupons on the lower half of the core.**  The first is met at `3 π / 2 + π s / 2` and
the second left at `top`, going down the angle. -/
theorem exists_lowerPair (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {S : DecoratedSurface C}
    {W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
    {τ : Circle × ℂ → W.carrier} (Sg : RT.TubeSurgery W τ) {R : ℝ} (hR : 0 < R) {x y : C}
    (e : y ≅ xᘁ) (hy : TensorCat.ribbonScalarDim k θ y ≠ 0) {s δ w top bot : ℝ} (hs : 0 < s)
    (hs1 : s < 1) (hδ : 0 < δ) (hw : 0 < w) (htop : π < top) (hbot : top < bot)
    (hbot' : bot < 3 * π / 2 - π * s / 2) (F : BordismFigure C Sg.manifold.carrier)
    (hF : ∀ u a b : ℝ, u ∈ Icc π (2 * π) → |a| ≤ max (δ / 16) w → |b| ≤ max (δ / 16) w →
      (∀ z ∈ F.1, z.1 ≠ Sg.newTube (Circle.exp u, ⟨a, b⟩)) ∧
      ∀ z ∈ F.2, ∀ q, z.1 q ≠ Sg.newTube (Circle.exp u, ⟨a, b⟩)) (n : ℤ)
    (M₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S)
      Sg.manifold)
    (hM₀ : M₀.figure = F ⊔ (RT.loopArc (Sg.tubeLoop R (π / 4)) (x, true) univ, ∅)) :
    ∃ M : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S)
        Sg.manifold,
      M.figure = F ⊔
        (RT.loopArc (Sg.tubeLoop R (π / 4)) (x, true)
            ((fun u : ℝ => ((u - π / 4 : ℝ) : Real.Angle)) '' Ioo top (3 * π / 2 + π * s / 2))ᶜ ∪
          RT.loopArc (Sg.tubeLoop R (π / 4)) (y, false)
            ((fun u : ℝ => ((u - π / 4 : ℝ) : Real.Angle)) '' Icc bot (3 * π / 2 - π * s / 2)),
        {z | z.2 = Arrow.mk ((TensorCat.ribbonScalarDim k θ y)⁻¹ • e.inv) ∧
            IsSameCoupon (fun q : unitSquare => Sg.newTube
              (Circle.exp (3 * π / 2 - π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2),
                ((δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16 : ℝ) : ℂ))) z.1 ∨
          z.2 = Arrow.mk e.hom ∧
            IsSameCoupon (fun q : unitSquare => Sg.newTube
              (Circle.exp (bot - (bot - top) * (q : ℝ × ℝ).2),
                ((w * ((q : ℝ × ℝ).1 - 1 / 2) : ℝ) : ℂ))) z.1}) ∧
      fillingVector Z.map Z.unit
          (⟨Sg.manifold, M₀, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
        TensorCat.ribbonScalarDim k θ y • fillingVector Z.map Z.unit
          (⟨Sg.manifold, M, n⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  have hπ := pi_pos
  set c := π / 4 with hc
  have hT := Sg.isLoopCoords_tubeLoop hR c
  obtain ⟨m, hm, hm1, hm2⟩ : ∃ m > (0 : ℝ), m ≤ top - π ∧ m ≤ π * (1 - s) / 4 :=
    ⟨min (top - π) (π * (1 - s) / 4), lt_min (by linarith)
      (div_pos (mul_pos pi_pos (sub_pos.2 hs1)) four_pos), min_le_left _ _,
      min_le_right _ _⟩
  have hneg : ∀ J, RT.loopArc (RT.reverseLoop (Sg.tubeLoop R c)) (x, false) J =
      RT.loopArc (Sg.tubeLoop R c) (x, true) (Neg.neg '' J) := fun J => hT.loopArc_reverse x _ J
  have hneg' : ∀ J, RT.loopArc (RT.reverseLoop (Sg.tubeLoop R c)) (y, true) J =
      RT.loopArc (Sg.tubeLoop R c) (y, false) (Neg.neg '' J) := fun J => hT.loopArc_reverse y _ J
  obtain ⟨M, hM, hvec⟩ := hT.reverse.exists_placedPair hθ hD Z
    (u₁ := c - (3 * π / 2 + π * s / 2)) (u₂ := c - (3 * π / 2 - π * s / 2))
    (u₃ := c - bot) (u₄ := c - top) (m := m) (by nlinarith) (by linarith) (by linarith) hm
    (by nlinarith) (r₁ := δ / (16 * R)) (r₂ := w / R) (by positivity) (by positivity)
    (a := (x, false)) (b := (y, true)) ((TensorCat.ribbonScalarDim k θ y)⁻¹ • e.inv) e.hom
    (TensorCat.ribbonScalarDim k θ y)⁻¹
    (by
      show ((TensorCat.ribbonScalarDim k θ y)⁻¹ • e.inv) ≫ e.hom =
        (TensorCat.ribbonScalarDim k θ y)⁻¹ • 𝟙 (xᘁ)
      rw [Linear.smul_comp, e.inv_hom_id]) F (fun u p q hu hp hq => by
      have hmax : R * max (δ / (16 * R)) (w / R) = max (δ / 16) w := by
        rw [mul_max_of_nonneg _ _ hR.le]
        congr 1 <;> field_simp
      obtain ⟨h1, h2⟩ := hF (-u + c) (R * q) (-(R * p))
        ⟨by linarith [hu.2], by nlinarith [hu.1]⟩
        (by rw [abs_mul, abs_of_pos hR, ← hmax]; exact mul_le_mul_of_nonneg_left hq hR.le)
        (by rw [abs_neg, abs_mul, abs_of_pos hR, ← hmax]
            exact mul_le_mul_of_nonneg_left hp hR.le)
      have ep : RT.reverseLoop (Sg.tubeLoop R c) (u, p, q) =
          Sg.newTube (Circle.exp (-u + c), ⟨R * q, -(R * p)⟩) := by
        simp [RT.reverseLoop, RT.TubeSurgery.tubeLoop]
      exact ⟨fun z hz => ep ▸ h1 z hz, fun z hz s => ep ▸ h2 z hz s⟩) n M₀
    (by
      rw [hM₀, hneg, image_univ_of_surjective neg_involutive.surjective])
  refine ⟨M, hM.trans ?_, ?_⟩
  · rw [hneg, hneg', image_compl_eq neg_involutive.bijective,
      show Ioo (c - (3 * π / 2 + π * s / 2)) (c - top) =
        (fun u => c - u) '' Ioo top (3 * π / 2 + π * s / 2) by rw [image_const_sub_Ioo],
      show Icc (c - (3 * π / 2 - π * s / 2)) (c - bot) =
        (fun u => c - u) '' Icc bot (3 * π / 2 - π * s / 2) by rw [image_const_sub_Icc],
      image_neg_coe, image_neg_coe]
    have hrect : ∀ u v r : ℝ, RT.loopRect (RT.reverseLoop (Sg.tubeLoop R c)) u v r =
        fun q : unitSquare => Sg.newTube (Circle.exp (c - (u + (v - u) * (q : ℝ × ℝ).2)),
          ((R * (r * ((q : ℝ × ℝ).1 - 1 / 2)) : ℝ) : ℂ)) := fun u v r => funext fun q => by
      simp only [RT.loopRect, RT.reverseLoop, RT.TubeSurgery.tubeLoop]
      refine congrArg Sg.newTube (Prod.ext (congrArg Circle.exp (by ring)) ?_)
      simp [Complex.ext_iff]
    rw [hrect, hrect]
    refine congrArg (F ⊔ ·) (Prod.ext rfl (Set.ext fun z => ?_))
    refine or_congr (and_congr Iff.rfl (iff_of_eq (congrArg (IsSameCoupon · z.1)
      (funext fun q => ?_)))) (and_congr Iff.rfl (iff_of_eq (congrArg (IsSameCoupon · z.1)
      (funext fun q => ?_)))) <;>
    · refine congrArg Sg.newTube (Prod.ext (congrArg Circle.exp (by ring)) ?_)
      refine congrArg (fun t : ℝ => (t : ℂ)) ?_
      field_simp
  · rw [hvec, smul_smul, mul_inv_cancel₀ hy, one_smul]

end DefectTQFT.FRS

end
