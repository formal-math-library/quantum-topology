/-
The form on a four-manifold that pulls back to the square of the curvature of a connection.
-/
import Canon.Geometry.Manifold.ChernSimons.Functional
import Canon.Lemmas.FurtherTheory.ChernSimons.ChernWeilForm
import Canon.Lemmas.Gauge.CurvatureEquivariant
import Mathlib.Algebra.Lie.Killing

/-!
# The square of the curvature descends to the base

Let `κ` be a symmetric bilinear form on the Lie algebra of a Lie group that the adjoint action
preserves. For a connection on a smooth principal bundle over a four-manifold the four-form
`κ (F ∧ F)` on the total space is the Chern–Weil form of `κ`, so it is the pullback of a smooth
form on the base, and `PrincipalBundle.curvatureSquareForm` is that form. The form used for the
instanton number is one of these: it is a quarter of the Killing form.

## Main definitions

* `ChernSimons.CurvatureSquare.invariantForm`: the bilinear form as an invariant form of degree
  two.

## Main results

* `ChernSimons.CurvatureSquare.curvatureSquareForm_apply`: the form on the base pulls back to the
  square of the curvature.
* `ChernSimons.CurvatureSquare.isSmoothForm_curvatureSquareForm`: it is smooth.
* `ChernSimons.CurvatureSquare.isSymm_instantonPairing`,
  `ChernSimons.CurvatureSquare.instantonPairing_adjoint`: both apply to the instanton number.
-/

open scoped Manifold ContDiff Real

noncomputable section

namespace ChernSimons.CurvatureSquare

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] (e : Module.Basis (Fin 3) ℝ L)
  (he : ⁅e 0, e 1⁆ = e 2 ∧ ⁅e 1, e 2⁆ = e 0 ∧ ⁅e 2, e 0⁆ = e 1)

include he in
/-- The Killing form is minus twice the form for which a cyclic basis is orthonormal. -/
theorem killingForm_eq_toDual (a b : L) : killingForm ℝ L a b = -2 * e.toDual a b := by
  have h10 : ⁅e 1, e 0⁆ = -e 2 := by rw [← lie_skew, he.1]
  have h21 : ⁅e 2, e 1⁆ = -e 0 := by rw [← lie_skew, he.2.1]
  have h02 : ⁅e 0, e 2⁆ = -e 1 := by rw [← lie_skew, he.2.2]
  have h : killingForm ℝ L = (-2 : ℝ) • e.toDual := by
    refine e.ext fun i => e.ext fun j => ?_
    rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ e, Matrix.trace,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, he.1, he.2.1, he.2.2, h10, h21, h02,
        Module.Basis.toDual_apply] <;> norm_num
  rw [h]
  rfl

include he in
/-- An automorphism of the Lie algebra preserves the form for which a cyclic basis is
orthonormal. -/
theorem toDual_lieEquiv (φ : L ≃ₗ⁅ℝ⁆ L) (a b : L) : e.toDual (φ a) (φ b) = e.toDual a b := by
  have h := LieAlgebra.killingForm_of_equiv_apply φ a b
  rw [killingForm_eq_toDual e he, killingForm_eq_toDual e he] at h
  linarith

end Lie

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- A symmetric bilinear form on the Lie algebra that `Ad` preserves, as an invariant form. -/
def invariantForm (κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hs : κ.IsSymm)
    (hκ : ∀ (g : G) (a b : GroupLieAlgebra I G),
      κ (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = κ a b) :
    LieGroup.InvariantQuadraticForm I G :=
  ⟨{ toFun := fun v => κ (v 0) (v 1)
     map_update_add' := fun v i a b => by
      fin_cases i <;> simp [Function.update]
     map_update_smul' := fun v i c a => by
      fin_cases i <;> simp [Function.update] }, fun σ v => by
    rcases (by decide : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1) σ with rfl | rfl
    · rfl
    · exact hs.eq (v 1) (v 0), fun g v => hκ g (v 0) (v 1)⟩

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The form of the instanton number is symmetric. -/
theorem isSymm_instantonPairing (e : Module.Basis (Fin 3) ℝ (GroupLieAlgebra I G)) :
    (PrincipalBundle.instantonPairing e).IsSymm :=
  ⟨fun a b => congrArg (-(1 / 2 : ℝ) * ·) (LinearMap.congr_fun₂
    (e.ext fun i => e.ext fun j => by simp [Module.Basis.toDual_apply, eq_comm] :
      e.toDual = e.toDual.flip) a b)⟩

/-- **The adjoint action preserves the form of the instanton number.** -/
theorem instantonPairing_adjoint (e : Module.Basis (Fin 3) ℝ (GroupLieAlgebra I G))
    (he : ⁅e 0, e 1⁆ = e 2 ∧ ⁅e 1, e 2⁆ = e 0 ∧ ⁅e 2, e 0⁆ = e 1) (g : G)
    (a b : GroupLieAlgebra I G) :
    PrincipalBundle.instantonPairing e (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) =
      PrincipalBundle.instantonPairing e a b := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (show minSmoothness ℝ 3 ≤ ∞ by simpa using ENat.LEInfty.out (m := 3))
  have one : LieGroup.adjoint I G 1 = ContinuousLinearMap.id ℝ _ := by
    unfold LieGroup.adjoint
    rw [show (fun h : G => 1 * h * 1⁻¹) = id from funext fun h => by simp, mfderiv_id]
  have inv : ∀ (h k : G) (v : GroupLieAlgebra I G), h * k = 1 →
      LieGroup.adjoint I G h (LieGroup.adjoint I G k v) = v := fun h k v hk => by
    rw [← LieGroup.adjoint_mul_apply, hk, one]
    rfl
  let φ : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G :=
    { toFun := LieGroup.adjoint I G g
      map_add' := map_add _
      map_smul' := map_smul _
      map_lie' := LieGroup.adjoint_lie I g _ _
      invFun := LieGroup.adjoint I G g⁻¹
      left_inv := fun v => inv _ _ v (inv_mul_cancel g)
      right_inv := fun v => inv _ _ v (mul_inv_cancel g) }
  exact congrArg (-(1 / 2) * ·) (toDual_lieEquiv e he φ a b)

variable {H₄ : Type} [TopologicalSpace H₄] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H₄}
  {X : Type} [TopologicalSpace X] [ChartedSpace H₄ X] [IsManifold J ∞ X]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle.{0} G X} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth J I I'}
  {κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} (hs : κ.IsSymm)
  (hκ : ∀ (g : G) (a b : GroupLieAlgebra I G),
    κ (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = κ a b)
  (Θ : P.connections I I' hP)

/-- The square of the curvature is the Chern–Weil form of the invariant form. -/
theorem curvatureSquare_eq (p : P.E) (w : Fin 4 → TangentSpace I' p) :
    P.curvatureSquare I J I' (fun a b => κ a b) Θ p w =
      LieGroup.invariantForms.chernWeilForm I I' (invariantForm κ hs hκ) Θ.1 p w := by
  have h := FurtherTheory.ChernWeil.chernWeilForm_apply (p := 2) (J := I') (X := P.E)
    (invariantForm κ hs hκ) Θ.1 p w
  refine Eq.trans ?_ h.symm
  rw [PrincipalBundle.curvatureSquare, PrincipalBundle.wedgeSquare, div_eq_inv_mul]
  exact congrArg₂ (· * ·) (by norm_num) (Finset.sum_congr rfl fun σ _ => rfl)

include hs hκ in
/-- **The square of the curvature descends**: some smooth four-form on the base pulls back to it. -/
theorem exists_pullback_eq :
    ∃ Ω : (x : X) → TangentSpace J x [⋀^Fin 4]→L[ℝ] ℝ, Manifold.IsSmoothForm J Ω ∧
      ∀ (p : P.E) (w : Fin 4 → TangentSpace I' p),
        P.curvatureSquare I J I' (fun a b => κ a b) Θ p w =
          Ω (P.proj p) fun i => mfderiv I' J P.proj p (w i) := by
  obtain ⟨Ω, hΩ, h⟩ := FurtherTheory.ChernWeil.exists_baseForm Θ.2 (invariantForm κ hs hκ)
  refine ⟨Ω, hΩ, fun p w => (curvatureSquare_eq hs hκ Θ p w).trans ?_⟩
  exact (DFunLike.congr_fun (congrFun h p) w).symm.trans (Manifold.pullback_apply _ _ _ _)

include hs hκ in
/-- **The form on the base pulls back to the square of the curvature.** -/
theorem curvatureSquareForm_apply (p : P.E) (w : Fin 4 → TangentSpace I' p) :
    P.curvatureSquareForm I J I' κ Θ (P.proj p) (fun i => mfderiv I' J P.proj p (w i)) =
      P.curvatureSquare I J I' (fun a b => κ a b) Θ p w := by
  obtain ⟨Ω, -, h⟩ := exists_pullback_eq hs hκ Θ
  exact (Classical.epsilon_spec (p := fun η : TangentSpace J (P.proj p) [⋀^Fin 4]→L[ℝ] ℝ =>
    ∀ q : P.E, P.proj q = P.proj p → ∀ w : Fin 4 → TangentSpace I' q,
      P.curvatureSquare I J I' (fun a b => κ a b) Θ q w = η fun i =>
        (mfderiv I' J P.proj q (w i) : EuclideanSpace ℝ (Fin 4)))
    ⟨Ω (P.proj p), fun q hq w => by
      have e : ∀ x y : X, x = y → ∀ v : Fin 4 → EuclideanSpace ℝ (Fin 4),
          (show EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→L[ℝ] ℝ from Ω x) v =
            (show EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→L[ℝ] ℝ from Ω y) v := by
        rintro x _ rfl v
        rfl
      exact (h q w).trans (e _ _ hq _)⟩ p rfl w).symm

include hs hκ in
/-- It is smooth. -/
theorem isSmoothForm_curvatureSquareForm :
    Manifold.IsSmoothForm J (P.curvatureSquareForm I J I' κ Θ) := by
  obtain ⟨Ω, hΩ, h⟩ := exists_pullback_eq hs hκ Θ
  convert hΩ using 1
  funext x
  obtain ⟨p, rfl⟩ := P.surjective_proj x
  refine ContinuousAlternatingMap.ext fun v => ?_
  choose w hw using fun i => hP.surjective_mfderiv_proj p (v i)
  have := (curvatureSquareForm_apply hs hκ Θ p w).trans (h p w)
  simpa only [hw] using this

end ChernSimons.CurvatureSquare

end
