/-
From local rows to a frame pulling the universal connection back.
-/
import Canon.Lemmas.ChernSimons.Universal.PullbackGlue
import Canon.Lemmas.ChernSimons.Universal.Representation
import Canon.Topology.FiberBundle.Principal

/-!
# From local rows to a frame that pulls the universal connection back

Glued rows are the values on the standard basis of isometric maps `ℂ^n → ℓ²`. For rows that
transform by the matrices of a framing representation and whose derivative has the entries of the
differential of the representation on a connection form, the maps are equivariant and satisfy
`f^* df = deriv ∘ A`.

## Main results

* `ChernSimons.Universal.exists_isometricMap_of_local`: the isometric equivariant map of a cover
  by local rows.
-/

open Bundle MulOpposite Set ContinuousLinearMap
open scoped Manifold ContDiff ComplexConjugate InnerProductSpace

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

/-- The sequence of coordinate vectors of `ℓ²` is orthonormal. -/
theorem orthonormal_single : Orthonormal ℂ fun i : ℕ => (lp.single 2 i (1 : ℂ) : EllTwo) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply]

/-- **Local rows give an isometric equivariant map** `f : Q → (ℂ^n →L ℓ²)` with `f^* df` the
differential of the representation on `A`. -/
theorem exists_isometricMap_of_local (R : FrameRep I G) (hπ : ContMDiff IQ IX ∞ Q.proj)
    (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G)
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ (k : ℕ) (u : Fin k → Q.E → Fin R.n → ℂ),
        (∀ j c, ContMDiffOn IQ 𝓘(ℝ, ℂ) ∞ (fun q ↦ u j q c) (Q.proj ⁻¹' U)) ∧
        (∀ (g : G) q, Q.proj q ∈ U → ∀ j c, u j (op g • q) c =
          ∑ b, u j q b * (R.rep g (EuclideanSpace.single c (1 : ℂ))) b) ∧
        (∀ q, Q.proj q ∈ U → ∀ b c, ∑ j, conj (u j q b) * u j q c = if b = c then 1 else 0) ∧
        ∀ q, Q.proj q ∈ U → ∀ (v : TangentSpace IQ q) (b c : Fin R.n),
          ∑ j, conj (u j q b) * @id ℂ (mfderiv IQ 𝓘(ℝ, ℂ) (fun p ↦ u j p c) q v) =
            (R.deriv (A q v) (EuclideanSpace.single c (1 : ℂ))) b) :
    ∃ f : Q.E → (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo),
      ContMDiff IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) ∞ f ∧
      (∀ q, gram (f q) = 1) ∧ (∀ (g : G) q, f (op g • q) = f q ∘L R.rep g) ∧
      ∀ q v, adjoint (f q) ∘L
        (@id (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo)
          (mfderiv IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) f q v)) =
        R.deriv (A q v) := by
  classical
  obtain ⟨F, hF, hFσ, hFg, hFd⟩ := exists_frame_of_local_rows hπ (fun (g : G) q ↦ op g • q)
    (fun g q ↦ Q.proj_smul _ q)
    (fun g => Matrix.of fun b c => (R.rep g (EuclideanSpace.single c (1 : ℂ))) b)
    (fun q v => Matrix.of fun b c => (R.deriv (A q v) (EuclideanSpace.single c (1 : ℂ))) b)
    hloc orthonormal_single
  let n := R.n
  let B : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℂ
  let L : (Fin n → EllTwo) →L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EllTwo) :=
    ∑ c, ((smulRightL ℂ (EuclideanSpace ℂ (Fin n)) EllTwo
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) c)).restrictScalars ℝ).comp
        (ContinuousLinearMap.proj c)
  have hL : ∀ (w : Fin n → EllTwo) (x : EuclideanSpace ℂ (Fin n)), L w x = ∑ c, x c • w c := by
    intro w x
    simp [L]
  have hLs : ∀ (w : Fin n → EllTwo) c, L w (EuclideanSpace.single c (1 : ℂ)) = w c := by
    intro w c
    simp [hL, PiLp.single_apply, ite_smul]
  have hadj : ∀ (w w' : Fin n → EllTwo) (b c : Fin n),
      ((adjoint (L w) ∘L L w') (EuclideanSpace.single c (1 : ℂ))) b = ⟪w b, w' c⟫_ℂ := by
    intro w w' b c
    rw [← hLs w b, ← hLs w' c, ← adjoint_inner_right]
    simp [EuclideanSpace.inner_single_left]
  have hext : ∀ T T' : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ b c, T (EuclideanSpace.single c (1 : ℂ)) b = T' (EuclideanSpace.single c (1 : ℂ)) b) →
        T = T' := fun T T' h => by
    refine ext_on (s := range B) ?_ ?_
    · rw [← OrthonormalBasis.coe_toBasis, B.toBasis.span_eq]
      exact dense_univ
    · rintro - ⟨c, rfl⟩
      exact PiLp.ext fun b => by simpa [B, EuclideanSpace.basisFun_apply] using h b c
  refine ⟨fun q => L (F q), L.contMDiff.comp hF, fun q => hext _ _ fun b c => ?_,
    fun g q => ?_, fun q v => ?_⟩
  · rw [gram, hadj, hFg]
    simp [PiLp.single_apply]
  · refine ContinuousLinearMap.ext fun x => ?_
    simp only [coe_comp, Function.comp_apply, hL, hFσ, Finset.smul_sum, smul_smul,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    conv_rhs => rw [← B.sum_repr x, map_sum]
    simp [B, EuclideanSpace.basisFun_apply]
  · have hd : MDifferentiableAt IQ 𝓘(ℝ, Fin n → EllTwo) F q := hF.mdifferentiableAt (by simp)
    have hc : ∀ c, (@id (Fin n → EllTwo) (mfderiv IQ 𝓘(ℝ, Fin n → EllTwo) F q v)) c =
        @id EllTwo (mfderiv IQ 𝓘(ℝ, EllTwo) (fun p => F p c) q v) := fun c => by
      have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => EllTwo)
        c).hasMFDerivAt.comp q hd.hasMFDerivAt).mfderiv
      exact (congrArg (fun T : EQ →L[ℝ] EllTwo => T v) h).symm
    have hLd := (L.hasMFDerivAt.comp q hd.hasMFDerivAt).mfderiv
    rw [show (fun p => L (F p)) = L ∘ F from rfl, hLd]
    refine hext _ _ fun b c => ?_
    refine (hadj (F q) (@id (Fin n → EllTwo) (mfderiv IQ 𝓘(ℝ, Fin n → EllTwo) F q v)) b c).trans ?_
    rw [hc, hFd]
    rfl

end ChernSimons.Universal
