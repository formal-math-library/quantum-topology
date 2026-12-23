/-
Ordered heights normalised to ordered functions of the interior.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.OrderedHeights.Model

/-!
# Normalising an ordered height

In the coordinate of the interval and scaled, an ordered height of a based cobordism is an
ordered tame Morse function of the interior, and it is joined by a path of ordered heights to
every model of that function.

## Main results

* `FloerAnalysis.Piece.isOrdered_normalised`;
* `FloerAnalysis.Piece.exists_isModelOf_normalised`.
-/

noncomputable section

open Set Filter Function Topology HandleCalculus
open scoped Manifold ContDiff

namespace FloerAnalysis

namespace Piece

variable {X X' : BasedThreeManifold} {W : BasedCobordism X X'}
  {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U]
  [Nonempty X.toClosedOrientedManifold.carrier] [Nonempty X'.toClosedOrientedManifold.carrier]
  {ι : U → W.bordism.carrier} {E : Ends 4 U} {f₀ : W.bordism.carrier → ℝ}
  (hM : BordismB.IsInteriorModel W.bordism ι E f₀)
include hM

/-- An ordered height is, after normalisation, an ordered function. -/
theorem isOrdered_normalised {g : W.bordism.carrier → ℝ} (hg : IsOrdered ⟨W, g⟩) :
    E.IsOrdered fun u => levelInv (endCoord (g (ι u))) := by
  have he := hg.1.isEndFunction
  obtain ⟨hm, hl⟩ := hg.morse_levelled_comp hM
  have hd : 0 < endCoord (2 / 3) - endCoord (1 / 3) := sub_pos.2 endCoord_third_lt
  have hφc : ContDiffOn ℝ ∞ (levelInv ∘ endCoord) (Ioo 0 1) :=
    (contDiffOn_endCoord.sub contDiffOn_const).div_const _
  have hφd : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < deriv (levelInv ∘ endCoord) s := fun s hs => by
    have h : HasDerivAt (levelInv ∘ endCoord)
        (deriv endCoord s / (endCoord (2 / 3) - endCoord (1 / 3))) s :=
      (((contDiffOn_endCoord.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
        (by simp)).hasDerivAt.sub_const _).div_const _
    rw [h.deriv]
    exact div_pos (deriv_endCoord_pos hs) hd
  obtain ⟨hm', hl'⟩ := morse_levelled_postcomp hm hl (S := Ioo 0 1)
    (φ := levelInv ∘ endCoord) (fun u => he.mem_Ioo_apply hM u) (by norm_num) (by norm_num)
    (fun u => hφc.contDiffAt (isOpen_Ioo.mem_nhds (he.mem_Ioo_apply hM u)))
    (fun u => hφd _ (he.mem_Ioo_apply hM u))
    (strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hφc.continuousOn
      (by rw [interior_Ioo]; exact hφd))
  refine Ends.isOrdered_iff.2 ⟨⟨hm', he.isTame hM hd⟩, ?_⟩
  rw [comp_apply, comp_apply, show levelInv (endCoord (1 / 3)) = 0 by
      rw [← level_zero, levelInv_level], show levelInv (endCoord (2 / 3)) = 1 by
      rw [← level_one, levelInv_level]] at hl'
  exact hl'

/-- An ordered height is joined to a model of its normalisation. -/
theorem exists_isModelOf_normalised [T2Space U] {g : W.bordism.carrier → ℝ}
    (hg : IsOrdered ⟨W, g⟩) :
    ∃ g', IsModelOf W ι E f₀ (fun u => levelInv (endCoord (g (ι u)))) g' ∧
      Relation.EqvGen (IsOrderedStep W) g g' := by
  have hord := isOrdered_normalised hM hg
  obtain ⟨g', hg'⟩ := exists_isModelOf (W := W) (ι := ι) (f₀ := f₀) hord
  refine ⟨g', hg', .rel _ _ ?_⟩
  have he := hg.1.isEndFunction
  have he' := (hg'.isOrdered hM).1.isEndFunction
  obtain ⟨-, a, C, hr, hg'eq⟩ := hg'
  set k : U → ℝ := fun u => endCoord (g (ι u)) with hk
  have hlk : level ∘ (fun u => levelInv (endCoord (g (ι u)))) = k :=
    funext fun u => level_levelInv _
  rw [hlk] at hr hg'eq
  set γ := Real.smoothTransition
  refine .inl ⟨fun t x => (1 - γ t) * g x + γ t * g' x, ?_, fun t _ => ?_,
    by simp [γ, Real.smoothTransition.zero], by simp [γ, Real.smoothTransition.one]⟩
  · have hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × W.bordism.carrier => γ q.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact ((contMDiff_const.sub hγ).mul (he.contMDiff.comp contMDiff_snd)).add
      (hγ.mul (he'.contMDiff.comp contMDiff_snd))
  have ht : γ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hG := he.convexComb he' ht
  obtain ⟨hm, hl⟩ := hg.morse_levelled_comp hM
  obtain ⟨hGm, hGl⟩ := morse_levelled_of_germ (E := E) hm hl
    (k' := fun u => (1 - γ t) * g (ι u) + γ t * g' (ι u))
    (hG.contMDiff.comp hM.isLocalDiffeomorph.contMDiff) fun u => by
      -- near the ends of the interior both increase, elsewhere they agree
      rcases lt_or_ge |E.height u| a with hu | hu
      · refine .inl ((Ends.blend_eventuallyEq (E := E) (k := k) (C := C) hu).mono fun y hy => ?_)
        have e : g' (ι y) = g (ι y) := by
          rw [hg'eq, hM.extend_apply, hy, hk, BordismB.sigmoid_endCoord (he.mem_Ioo_apply hM y)]
        simp only [comp_apply, e]
        ring
      have hks : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ k := hlk ▸ (morse_levelled_level hord).1.1
      have hbs := Ends.contMDiff_blend (E := E) hks a C
      have e1 : g ∘ ι = Real.sigmoid ∘ k := funext fun y => by
        simp only [comp_apply, hk, BordismB.sigmoid_endCoord (he.mem_Ioo_apply hM y)]
      have e2 : g' ∘ ι = Real.sigmoid ∘ E.blend a C k := by rw [hg'eq, hM.extend_comp]
      refine .inr (Manifold.differential_convexComb_pos (f := g ∘ ι) (g := g' ∘ ι)
        (((he.contMDiff.comp hM.isLocalDiffeomorph.contMDiff) u).mdifferentiableAt (by simp))
        (((he'.contMDiff.comp hM.isLocalDiffeomorph.contMDiff) u).mdifferentiableAt (by simp)) ht
        ?_ ?_)
      · rw [e1]
        exact Manifold.differential_postcomp_pos ((hks u).mdifferentiableAt (by simp))
          (deriv_sigmoid_pos _) (hr.pos u hu)
      · rw [e2]
        exact Manifold.differential_postcomp_pos ((hbs u).mdifferentiableAt (by simp))
          (deriv_sigmoid_pos _)
          (Ends.differential_blend_pos hr.nonneg hks hr.bound (hr.height_pos u hu) (hr.pos u hu))
  exact isOrdered_of_comp hM hG hGm hGl

end Piece

end FloerAnalysis

end
