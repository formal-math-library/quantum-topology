/-
Every connection is the pullback of the form of the frames of `ℓ²`.
-/
import Canon.Lemmas.ChernSimons.Universal.FrameCalculus
import Canon.Lemmas.ChernSimons.Universal.Pullback
import Canon.Lemmas.ChernSimons.Universal.Space

/-!
# Connection maps into the frames of `ℓ²`

The isometric maps of `ChernSimons.Universal.exists_isometricMap` are smooth equivariant maps into
the frames, on which the form `p (N^* dN)` of the frames is `p (F^* dF) = p (deriv ∘ A) = A`.

## Main results

* `ChernSimons.Universal.exists_frameMap`: every connection is pulled back by a map into the
  frames.
-/

open Bundle MulOpposite ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G X} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]

/-- **Every connection is pulled back from the frames of `ℓ²`**: some smooth equivariant map `F`
into the frames pulls `p (N^* dN)` back to the given connection. -/
theorem exists_frameMap (R : FrameRep I G) {hQ : Q.IsSmooth IX I IQ}
    {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
    (hA : Q.IsConnection I IQ hQ A) :
    ∃ F : Q.E → FrameSpace R EllTwo,
      ContMDiff IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) ∞ F ∧
      (∀ (g : G) q, F (op g • q) = op g • F q) ∧
      ∀ q v, frameForm R.proj (F q).val
        (mfderiv IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) F q v) = A q v := by
  obtain ⟨f, hf, hgram, hfg, hfA⟩ := exists_isometricMap R hA
  let F : Q.E → FrameSpace R EllTwo := fun q => ⟨f q, isometric_mem_frames (hgram q)⟩
  have hF : ContMDiff IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) ∞ F :=
    FrameSpace.contMDiff_iff.2 hf
  refine ⟨F, hF, fun g q => FrameSpace.ext (hfg g q), fun q v => ?_⟩
  have h := FrameSpace.mfderiv_coe_comp (hF.mdifferentiableAt (x := q) (by simp))
  refine (congrArg (frameForm R.proj (f q)) (DFunLike.congr_fun h v).symm).trans ?_
  refine (frameForm_mfderiv_of_gram_eq_one R.proj hgram (hf.mdifferentiableAt (by simp)) v).trans ?_
  exact (congrArg R.proj (hfA q v)).trans (R.proj_deriv _)

end ChernSimons.Universal
