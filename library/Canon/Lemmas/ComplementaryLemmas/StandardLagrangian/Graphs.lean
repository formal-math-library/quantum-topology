/-
Smooth families of graphs of one-forms on the line.
-/
import Canon.Lemmas.ComplementaryLemmas.Cotangent.Line
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Family

/-!
# Families of graphs

The graphs of the one-forms `f(t, x) dx` on the line, for a smooth function `f`, form a smooth
family of branes.

## Main definitions

* `ComplementaryLemmas.LineBrane.graph f t`: the plane curve `u ↦ (u, f(t, u))`.
* `ComplementaryLemmas.LineBrane.graphBrane hf t`: the graph as a brane.

## Main result

* `ComplementaryLemmas.LineBrane.isSmoothEmbedding_graph`: the graphs form a smooth family.
-/

open Function Manifold MicrolocalSheaf Set
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.LineBrane

variable {f : ℝ → ℝ → ℝ}

/-- The graph of the function `f t` as a plane curve. -/
def graph (f : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ × ℝ := (u, f t u)

/-- The family of graphs is smooth. -/
theorem contDiff_uncurry_graph (hf : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ (uncurry (graph f)) :=
  contDiff_snd.prodMk hf

/-- The derivative of the functions of the family. -/
theorem hasDerivAt_graph (hf : ContDiff ℝ ∞ (uncurry f)) (t u : ℝ) :
    HasDerivAt (graph f t) (1, fderiv ℝ (uncurry f) (t, u) (0, 1)) u :=
  (hasDerivAt_id u).prodMk ((hf.differentiable (by simp) (t, u)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u t).prodMk (hasDerivAt_id u)))

/-- A graph is closed in the plane. -/
theorem isClosedEmbedding_graph (hf : ContDiff ℝ ∞ (uncurry f)) (t : ℝ) :
    Topology.IsClosedEmbedding (graph f t) := by
  have h : Continuous (f t) := hf.continuous.comp (Continuous.prodMk_right t)
  refine ⟨LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
    (continuous_id.prodMk h), ?_⟩
  have h1 : range (graph f t) = {p | p.2 = f t p.1} := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      rfl
    · exact fun h => ⟨p.1, Prod.ext rfl h.symm⟩
  rw [h1]
  exact isClosed_eq continuous_snd (h.comp continuous_fst)

/-- The derivatives of the functions of the family are continuous. -/
theorem continuous_fderiv_graph (hf : ContDiff ℝ ∞ (uncurry f)) :
    Continuous fun q : ℝ × ℝ => fderiv ℝ (uncurry f) q (0, 1) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The graphs as branes. -/
def graphBrane (hf : ContDiff ℝ ∞ (uncurry f)) (t : ℝ) : LagrangianBrane background
    𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  lagrangianBrane (a := fun _ => 1) ((contDiff_uncurry_graph hf).comp
    (contDiff_const.prodMk contDiff_id)) (isClosedEmbedding_graph hf t) continuous_const
    ((continuous_fderiv_graph hf).comp (Continuous.prodMk_right t)) (fun _ => one_pos)
    (hasDerivAt_graph hf t)

/-- The gradings of the graphs vary continuously. -/
theorem continuous_grading_graphBrane (hf : ContDiff ℝ ∞ (uncurry f)) : Continuous
    fun q : ℝ × EuclideanSpace ℝ (Fin 1) => (graphBrane hf q.1).brane.grading.toFun q.2 := by
  have h1 := (continuous_fderiv_graph hf).comp
    (continuous_fst.prodMk (lineEquiv.continuous.comp continuous_snd) :
      Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 1) => (q.1, lineEquiv q.2))
  exact (Real.continuous_arctan.comp (h1.div_const 1)).neg.div_const _

/-- The graphs are smoothly embedded in the product of the cotangent bundle and the line. -/
theorem isSmoothEmbedding_graph (hf : ContDiff ℝ ∞ (uncurry f)) : IsSmoothEmbedding
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
    ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) ∞
    fun q : ℝ × EuclideanSpace ℝ (Fin 1) => (curve (graph f q.1) q.2, q.1) := by
  set F : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ × (ℝ →L[ℝ] ℝ) :=
    fun q => planeEquiv (graph f q.1 (lineEquiv q.2))
  have hF : ContDiff ℝ ∞ F := planeEquiv.contDiff.comp
    ((contDiff_uncurry_graph hf).comp
      (contDiff_fst.prodMk (lineEquiv.contDiff.comp contDiff_snd)))
  have hF1 : ContDiff ℝ ∞ fun q => (F q, q.1) := hF.prodMk contDiff_fst
  let G : (ℝ × (ℝ →L[ℝ] ℝ)) × ℝ → ℝ × EuclideanSpace ℝ (Fin 1) :=
    fun z => (z.2, lineEquiv.symm z.1.1)
  have hG : ContDiff ℝ ∞ G := contDiff_snd.prodMk (lineEquiv.symm.contDiff.comp contDiff_fst.fst)
  have hinv : LeftInverse G fun q => (F q, q.1) := fun q =>
    Prod.ext rfl (lineEquiv.symm_apply_apply q.2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine isSmoothEmbedding_ofPair_prodMk hF contDiff_fst (fun q => ?_)
    (hinv.isEmbedding hG.continuous hF1.continuous)
  have h1 := ((hG.differentiable (by simp) _).hasFDerivAt).comp q
    (hF1.differentiable (by simp) q).hasFDerivAt
  rw [hinv.comp_eq_id] at h1
  have h2 := h1.unique (hasFDerivAt_id q)
  exact LeftInverse.injective (g := fderiv ℝ G (F q, q.1)) fun v => DFunLike.congr_fun h2 v

/-- The length of a covector of a plane curve. -/
theorem norm_toPair_curve (c : ℝ → ℝ × ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    ‖(toPair (curve c v)).2‖ = |(c (lineEquiv v)).2| := by
  rw [CotangentLine.norm_eq_abs_coeff]
  exact congrArg abs (mul_one _)

/-- The length of a covector of a graph. -/
theorem covectorNorm_graph (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    CotangentSpace.covectorNorm (flatMetric (curve (graph f t) v).proj)
      (curve (graph f t) v).2 = |f t (lineEquiv v)| :=
  (covectorNorm_flatMetric _ (toPair (curve (graph f t) v)).2).trans (norm_toPair_curve _ v)

/-- The time and the length form a submersion where `f` and its derivative do not vanish. -/
theorem surjective_mfderiv_graph (hf : ContDiff ℝ ∞ (uncurry f))
    {q : ℝ × EuclideanSpace ℝ (Fin 1)} (h0 : f q.1 (lineEquiv q.2) ≠ 0)
    (h1 : fderiv ℝ (uncurry f) (q.1, lineEquiv q.2) (0, 1) ≠ 0) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × EuclideanSpace ℝ (Fin 1) => (q.1, CotangentSpace.covectorNorm
        (flatMetric (curve (graph f q.1) q.2).proj) (curve (graph f q.1) q.2).2)) q) := by
  have hf1 : (fun q : ℝ × EuclideanSpace ℝ (Fin 1) => (q.1, CotangentSpace.covectorNorm
      (flatMetric (curve (graph f q.1) q.2).proj) (curve (graph f q.1) q.2).2)) =
      fun q => (q.1, |uncurry f (q.1, lineEquiv q.2)|) :=
    funext fun q => Prod.ext rfl (covectorNorm_graph q.1 q.2)
  set D := fderiv ℝ (uncurry f) (q.1, lineEquiv q.2)
  set ε : ℝ := ((SignType.sign (f q.1 (lineEquiv q.2)) : SignType) : ℝ)
  have hε : ε ≠ 0 := by
    rcases h0.lt_or_gt with h | h
    · simp [ε, sign_neg h]
    · simp [ε, sign_pos h]
  have h2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) => (q.1, lineEquiv q.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        (lineEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) q :=
    ((ContinuousLinearMap.id ℝ ℝ).prodMap
      (lineEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).hasFDerivAt
  have h3 := (hf.differentiable (by simp) (q.1, lineEquiv q.2)).hasFDerivAt.comp q h2
  have h4 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) =>
      |uncurry f (q.1, lineEquiv q.2)|) _ q :=
    HasDerivAt.comp_hasFDerivAt q (hasDerivAt_abs h0) h3
  rw [hf1, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv,
    (hasFDerivAt_fst.prodMk h4).fderiv]
  have h5 : ∀ x y : ℝ, ∃ b : ℝ, ε * D (x, b) = y := fun x y => by
    refine ⟨(ε⁻¹ * y - D (x, 0)) / D (0, 1), ?_⟩
    have h6 : ∀ b : ℝ, D (x, b) = D (x, 0) + b * D (0, 1) := fun b => by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      simp
    rw [h6, div_mul_cancel₀ _ h1, add_sub_cancel, mul_inv_cancel_left₀ hε]
  intro z
  obtain ⟨b, hb⟩ := h5 z.1 z.2
  refine ⟨(z.1, lineEquiv.symm b), Prod.ext rfl (Eq.trans ?_ hb)⟩
  exact congrArg (fun b => ε * D (z.1, b)) (lineEquiv.apply_symm_apply b)

end ComplementaryLemmas.LineBrane
