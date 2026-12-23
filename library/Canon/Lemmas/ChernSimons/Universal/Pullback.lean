/-
Every connection is pulled back from the isometric frames of `ℓ²`.
-/
import Canon.Lemmas.ChernSimons.Universal.PullbackFrame
import Canon.Lemmas.Gauge.UniversalConnection.Local

/-!
# Every connection is pulled back from the isometric frames

For a framing representation of `G`, every connection on a smooth principal `G`-bundle over a
finite-dimensional second countable manifold, of any dimension and possibly with corners, is
`p (f^* df)` for an equivariant map `f` to the isometric maps `ℂ^n → ℓ²`: the local rows of the
primitives are glued by functions whose squares sum to one.

## Main results

* `ChernSimons.Universal.exists_isometricMap`: the map `f`, with `f^* df = deriv ∘ A`.
-/

open Bundle MulOpposite Set ContinuousLinearMap
open scoped Manifold ContDiff ComplexConjugate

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

/-- The matrices of a framing representation in the standard basis. -/
def FrameRep.matrix (R : FrameRep I G) : G →* Matrix (Fin R.n) (Fin R.n) ℂ :=
  ((Matrix.toEuclideanCLM (n := Fin R.n) (𝕜 := ℂ)).symm : _ →* _).comp R.rep

/-- The entries of the matrices of a framing representation. -/
theorem FrameRep.matrix_apply (R : FrameRep I G) (g : G) (b c : Fin R.n) :
    R.matrix g b c = (R.rep g (EuclideanSpace.single c (1 : ℂ))) b := by
  obtain ⟨M, hM⟩ : ∃ M, Matrix.toEuclideanCLM (n := Fin R.n) (𝕜 := ℂ) M = R.rep g :=
    EquivLike.surjective _ _
  rw [show R.matrix g = M from
    (Matrix.toEuclideanCLM (n := Fin R.n) (𝕜 := ℂ)).symm_apply_eq.2 hM.symm, ← hM]
  simp

/-- **Every connection is pulled back.** Over a finite-dimensional second countable manifold, for
every connection `A` on a smooth principal bundle some smooth equivariant map `f` to the isometric
maps `ℂ^n → ℓ²` has `f^* df = deriv ∘ A`. -/
theorem exists_isometricMap (R : FrameRep I G) {hQ : Q.IsSmooth IX I IQ}
    {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
    (hA : Q.IsConnection I IQ hQ A) :
    ∃ f : Q.E → (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo),
      ContMDiff IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) ∞ f ∧
      (∀ q, gram (f q) = 1) ∧ (∀ (g : G) q, f (op g • q) = f q ∘L R.rep g) ∧
      ∀ q v, adjoint (f q) ∘L
        (@id (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo)
          (mfderiv IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) f q v)) =
        R.deriv (A q v) := by
  let ev : Fin R.n → Fin R.n →
      (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) →L[ℝ] ℂ := fun b c =>
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin R.n => ℂ) b).comp
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin R.n))
        (EuclideanSpace.single c (1 : ℂ)))).restrictScalars ℝ
  have hev : ∀ b c, (fun g => R.matrix g b c) = ev b c ∘ R.rep := fun b c =>
    funext fun g => by simp [ev, R.matrix_apply]
  have hρu : ∀ g, star (R.matrix g) * R.matrix g = 1 := fun g => by
    refine (EquivLike.injective (Matrix.toEuclideanCLM (n := Fin R.n) (𝕜 := ℂ))) ?_
    simp [FrameRep.matrix, map_mul, map_star, R.star_mul_self]
  refine exists_isometricMap_of_local R hQ.contMDiff_proj A fun x => ?_
  obtain ⟨U, hU, hxU, m, u, hu, hum, hgram, hd⟩ := UniversalConnection.exists_local_frames hA
    (fun b c => hev b c ▸ (ev b c).contMDiff.comp R.contMDiff_rep) hρu x
  refine ⟨U, hU, hxU, m, u, hu, fun g q hq j c => ?_,
    fun q hq b c => (hgram q hq b c).trans Matrix.one_apply, fun q hq v b c => ?_⟩
  · simp [hum j g q hq, Matrix.vecMul, dotProduct, R.matrix_apply]
  · refine (hd q hq v b c).trans ?_
    rw [hev, (HasMFDerivAt.comp (1 : G) (ev b c).hasMFDerivAt R.hasMFDerivAt_rep).mfderiv]
    simp [ev]
    rfl

end ChernSimons.Universal
