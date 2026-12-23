/-
The shifted conormal of a knot is Lagrangian for all forms that are standard near it.
-/
import Canon.Lemmas.BareCurves.Path.FlatEmbedding
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldEmbedding

/-!
# The shifted conormal is Lagrangian

## Main result

* `BareCurves.IsFlatConormal.isLagrangianEmbedding`: the shifted conormal of a knot is Lagrangian
  for the sum of the form of the cone and a multiple of a form that vanishes near it.
-/

open ConifoldTransition KnotContact Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {K : SpaceKnot}
  {b g : ℝ → ℝ} {N N' : ℝ → Space} {R h : ℝ} {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}

/-- The shifted conormal is Lagrangian for each factor of the form of the line. -/
theorem IsFlatConormal.isLagrangianEmbedding (hK : IsFlatConormal E K b g N N' R h e i)
    (hτ : IsCutArea τ F) (hi : ∀ x, e (i (torusPoint x)) = conifoldMap (F x)) {a : ℝ}
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hσ : IsRestriction e σ fun x => coneForm + a • τ x) :
    σ.IsLagrangianEmbedding (𝓡 3) i := by
  have hh := hK.height_pos
  have he := hK.isSmoothEmbedding
  have hO : IsOpen {q : Phase | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hm (x : ℝ × ℂ) : conormalPoint K b g N N' 0 0 0 x ∈ flatPart R h := by
    have h1 : (conormalPoint K b g N N' 0 0 0 x).1 = K 0 x.1 := by simp [conormalPoint]
    have h2 := hK.le_norm _ ⟨x.1, h1.symm, (inner_conormalPoint_zero hK.toIsConormalFrame x).2.2⟩
    exact ⟨h1 ▸ hK.norm_lt x.1, by linarith⟩
  let j (m : thickening Annulus.region) : flatPart R h := ⟨_, hm (torusCoord 0 m)⟩
  have h0 (m) : (j m).1.2 ≠ 0 := norm_pos_iff.1 (hh.trans (j m).2.2)
  obtain ⟨σ', hσ', -, -, ⟨⟨-, hjs, hji⟩, -, hj⟩, -⟩ :=
    exists_flatForm hK.toIsConormalFrame one_pos hh (i := j) fun _ => rfl
  have hf (m) : DifferentiableAt ℝ flatPoint (j m).1 :=
    (contDiffOn_flatPoint.contDiffAt (hO.mem_nhds (h0 m))).differentiableAt (by simp)
  have hei : e ∘ i = fun m => flatPoint (j m) := funext hK.apply_eq
  have his : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i := fun m => by
    refine contMDiffAt_of_immersion_comp he.contMDiff he.isEmbedding.isInducing
      (he.isImmersion.injective_mfderiv (by simp) _) ?_
    rw [hei]
    exact ContMDiffAt.comp m (g := flatPoint)
      (contDiffOn_flatPoint.contDiffAt (hO.mem_nhds (h0 m))).contMDiffAt
      (contMDiff_subtype_val.comp hjs m)
  have hd (m) (v : TangentSpace (𝓡 3) m) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m v) =
        fderiv ℝ flatPoint (j m) (mfderiv (𝓡 3) 𝓘(ℝ, Phase) j m v) := by
    have h1 := (he.contMDiff.mdifferentiableAt (x := i m) (by simp)).hasMFDerivAt.comp m
      (his.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (contMDiff_subtype_val (I := 𝓘(ℝ, Phase)) (n := ∞)).mdifferentiableAt (x := j m)
      (by simp) |>.hasMFDerivAt.comp m (hjs.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [mfderiv_opens_subtype_val] at h2
    rw [hei] at h1
    exact DFunLike.congr_fun (hasMFDerivAt_unique h1
      (HasMFDerivAt.comp m (g := flatPoint) (hf m).hasFDerivAt.hasMFDerivAt h2)) v
  refine ⟨⟨hK.isClosedEmbedding.isEmbedding, his, fun m v w hvw => ?_⟩, ?_, fun m v w => ?_⟩
  · exact hji m (injective_fderiv_flatPoint (h0 m)
      ((hd m v).symm.trans ((congrArg _ hvw).trans (hd m w))))
  · rw [finrank_eq_six he hK.range_eq, finrank_euclideanSpace_fin]
  · obtain ⟨ε, hε, h1⟩ := hτ.eq_zero
    obtain ⟨x, rfl⟩ := torusPoint_surjective m
    have h2 := image_flatPoint.le (mem_image_of_mem flatPoint (h0 (torusPoint x)))
    have h3 : flatPoint (j (torusPoint x)) = conifoldMap (F x) :=
      (hK.apply_eq _).symm.trans (hi x)
    have hT (v : TangentSpace (𝓡 3) (torusPoint x)) :=
      (range_fderiv_flatPoint (h0 (torusPoint x))).le
        (mem_range_self (mfderiv (𝓡 3) 𝓘(ℝ, Phase) j (torusPoint x) v))
    have h4 := h1 x _ h2.1 (by
      rw [← h3, sub_self, norm_zero]
      exact mul_pos hε (norm_pos_iff.2 h2.2.1)) _ (hT v) _ (hT w)
    have h5 := (coneForm_flatPoint (h0 (torusPoint x)) _ _).trans
      ((hσ' _ _ _).symm.trans (hj (torusPoint x) v w))
    rw [hσ, hd, hd, hK.apply_eq]
    refine (congrArg₂ (· + a * ·) h5 h4).trans ?_
    simp

end BareCurves
