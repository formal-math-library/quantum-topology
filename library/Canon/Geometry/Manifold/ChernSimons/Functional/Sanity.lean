import Canon.Geometry.Manifold.ChernSimons.Connection.Sanity
import Canon.Geometry.Manifold.ChernSimons.Functional
import Canon.Geometry.Manifold.ChernSimons.Functional.Witnesses.BallFilling
import Canon.Manifold.Integral.Sanity
import Canon.Lemmas.Analysis.AlternatingExterior
import Canon.Lemmas.ChernSimons.CircleLevel.NormalisedForm
import Canon.Lemmas.Geometry.Manifold.LieGroup.RotationGroup
import Canon.Manifold.OrientedBoundary.Sanity
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Tests for parallel transport, the functional of a bounding four-manifold and the instanton number

The zero form is transported by the constant path at the identity and by no other constant path.

The extension of a connection exists for the product bundle of a finite group over `S³`, the
boundary of the four-ball, and not for a four-manifold without boundary.  When a section of the
bundle extends over the filling, the class is the integral of the Chern–Simons form of the
connection; for the circle every class in `ℝ/ℤ` is the class of a connection of `S³`.

For the instanton number: the four-form is the one whose pull-back is the wedge square of the
curvature; on `ℝ⁴ × ℝˣ` the connection `x₀ dx₁ + x₂ dx₃` has the form `2 dx₀∧dx₁∧dx₂∧dx₃`; the
normalisation is fixed on the flat torus; the form with `e` orthonormal is minus one half of the
Killing form, so
the number does not depend on the basis; it is `-1/4` times the first Pontryagin number, changes
sign with the orientation, vanishes on flat connections and is `-1/2` for a bundle of `SO(3)` over
the four-torus.
-/

noncomputable section

namespace PrincipalBundle.ChernSimonsViaBoundingSanity

open MeasureTheory MulOpposite
open scoped Manifold ContDiff Real

universe u v w

section Transport

/-- The zero form is transported by the constant path at the identity. -/
theorem isParallelTransport_zero_one :
    LieGroup.IsParallelTransport 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (G := ℝˣ) (M := ℝ) (fun _ ↦ 0) id
      (fun _ ↦ 1) := by
  refine ⟨rfl, fun t ↦ ?_⟩
  have h0 : (1 : ℝ →L[ℝ] ℝ).smulRight
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((1 : ℝˣ) * ·) 1 0 : ℝ) = 0 := by
    rw [map_zero]
    exact ContinuousLinearMap.smulRight_zero _
  exact (hasMFDerivAt_const (1 : ℝˣ) t).congr_mfderiv h0.symm

/-- Non-example: transport starts at the identity, so the constant path `-1` transports nothing. -/
theorem not_isParallelTransport_zero_neg_one :
    ¬ LieGroup.IsParallelTransport 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (G := ℝˣ) (M := ℝ) (fun _ ↦ 0) id
      (fun _ ↦ -1) := fun h ↦ by
  have h1 := congrArg Units.val h.apply_zero
  norm_num at h1

end Transport

section General

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type w} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {oM : Manifold.Orientation (𝓡 3) M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) I I'} {A : P.connections I I' hP}

omit [CompactSpace G] [CompactSpace M] [T2Space M] in
/-- The points of `M` are boundary points of the bounding manifold. -/
theorem isBoundaryPoint_incl (B : BoundingExtension.{u, v} I oM A) (x : M) :
    B.incl x ∈ (𝓡∂ 4).boundary B.X :=
  B.isBoundary.2.2.1 ▸ Set.mem_range_self x

omit [CompactSpace G] [CompactSpace M] [T2Space M] in
/-- Non-example: a four-manifold without boundary bounds no non-empty three-manifold, so it
carries no extension. -/
theorem not_boundaryless [Nonempty M] (B : BoundingExtension.{u, v} I oM A) :
    (𝓡∂ 4).boundary B.X ≠ ∅ := fun h ↦ by
  obtain ⟨x⟩ := ‹Nonempty M›
  exact (h ▸ isBoundaryPoint_incl B x : B.incl x ∈ (∅ : Set B.X))

omit [CompactSpace G] [CompactSpace M] [T2Space M] in
/-- The extended connection restricts to `A`, through a map of bundles over the inclusion. -/
theorem connection_restricts (B : BoundingExtension.{u, v} I oM A) (p : P.E)
    (w : TangentSpace I' p) :
    B.bundle.proj (B.lift p) = B.incl (P.proj p) ∧
      (B.connection : ∀ q : B.bundle.E, TangentSpace ((𝓡∂ 4).prod I) q →L[ℝ] GroupLieAlgebra I G)
        (B.lift p) (mfderiv I' ((𝓡∂ 4).prod I) B.lift p w) =
      (A : ∀ q : P.E, TangentSpace I' q →L[ℝ] GroupLieAlgebra I G) p w :=
  ⟨B.proj_lift p, B.connection_lift p w⟩

variable {κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} (hκ : IsNormalisedForm.{v} I κ)

/-- At level `0` the class is `0`. -/
theorem level_zero (B : BoundingExtension.{u, v} I oM A) :
    chernSimonsViaBounding κ hκ 0 B = 0 := by
  simp [chernSimonsViaBounding]

/-- The class is additive in the level. -/
theorem level_add (k l : ℤ) (B : BoundingExtension.{u, v} I oM A) :
    chernSimonsViaBounding κ hκ (k + l) B =
      chernSimonsViaBounding κ hκ k B + chernSimonsViaBounding κ hκ l B := by
  simp only [chernSimonsViaBounding, ← AddCircle.coe_add]
  congr 1
  push_cast
  ring

/-- An integral characteristic number gives the class `0`. -/
theorem eq_zero_of_integral (k n : ℤ) (B : BoundingExtension.{u, v} I oM A)
    (h : Manifold.integral (𝓡∂ 4) B.orientation
      (B.bundle.curvatureSquareForm I (𝓡∂ 4) ((𝓡∂ 4).prod I) κ B.connection) =
        8 * π ^ 2 * n) :
    chernSimonsViaBounding κ hκ k B = 0 := by
  rw [chernSimonsViaBounding, characteristicNumber, h, AddCircle.coe_eq_zero_iff]
  refine ⟨k * n, ?_⟩
  rw [zsmul_eq_mul, mul_one]
  push_cast
  field_simp

/-- A characteristic number one half gives, at level `1`, the class of `1/2`, which is not `0`. -/
theorem eq_half_of_integral (B : BoundingExtension.{u, v} I oM A)
    (h : Manifold.integral (𝓡∂ 4) B.orientation
      (B.bundle.curvatureSquareForm I (𝓡∂ 4) ((𝓡∂ 4).prod I) κ B.connection) = 4 * π ^ 2) :
    chernSimonsViaBounding κ hκ 1 B = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧
      chernSimonsViaBounding κ hκ 1 B ≠ 0 := by
  have h1 : chernSimonsViaBounding κ hκ 1 B = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [chernSimonsViaBounding, characteristicNumber, h]
    congr 1
    push_cast
    field_simp
    ring
  refine ⟨h1, fun h0 ↦ ?_⟩
  rw [h1, AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨n, hn⟩ := h0
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
  omega

omit [CompactSpace G] in
/-- The descended four-form pulls back to `κ (F ∧ F)` wherever some form does. -/
theorem curvatureSquareForm_spec {X : Type v} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (Q : PrincipalBundle.{v} G X) [ChartedSpace (ModelProd (EuclideanHalfSpace 4) H) Q.E]
    [IsManifold ((𝓡∂ 4).prod I) ∞ Q.E] {hQ : Q.IsSmooth (𝓡∂ 4) I ((𝓡∂ 4).prod I)}
    (Θ : Q.connections I ((𝓡∂ 4).prod I) hQ) (κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (x : X) (η : TangentSpace (𝓡∂ 4) x [⋀^Fin 4]→L[ℝ] ℝ)
    (hη : ∀ p : Q.E, Q.proj p = x → ∀ w : Fin 4 → TangentSpace ((𝓡∂ 4).prod I) p,
      Q.curvatureSquare I (𝓡∂ 4) ((𝓡∂ 4).prod I) (fun a b ↦ κ a b) Θ p w = η fun i ↦
        (mfderiv ((𝓡∂ 4).prod I) (𝓡∂ 4) Q.proj p (w i) : EuclideanSpace ℝ (Fin 4))) :
    Q.curvatureSquareForm I (𝓡∂ 4) ((𝓡∂ 4).prod I) κ Θ x = η := by
  have hs : ∀ p : Q.E, Q.proj p = x → ∀ w : Fin 4 → TangentSpace ((𝓡∂ 4).prod I) p,
      Q.curvatureSquare I (𝓡∂ 4) ((𝓡∂ 4).prod I) (fun a b ↦ κ a b) Θ p w =
        Q.curvatureSquareForm I (𝓡∂ 4) ((𝓡∂ 4).prod I) κ Θ x fun i ↦
          (mfderiv ((𝓡∂ 4).prod I) (𝓡∂ 4) Q.proj p (w i) : EuclideanSpace ℝ (Fin 4)) :=
    Classical.epsilon_spec (p := fun η : TangentSpace (𝓡∂ 4) x [⋀^Fin 4]→L[ℝ] ℝ ↦
      ∀ p : Q.E, Q.proj p = x → ∀ w : Fin 4 → TangentSpace ((𝓡∂ 4).prod I) p,
        Q.curvatureSquare I (𝓡∂ 4) ((𝓡∂ 4).prod I) (fun a b ↦ κ a b) Θ p w = η fun i ↦
          (mfderiv ((𝓡∂ 4).prod I) (𝓡∂ 4) Q.proj p (w i) : EuclideanSpace ℝ (Fin 4))) ⟨η, hη⟩
  obtain ⟨e, hb, -⟩ := Q.exists_trivialization x
  set p := e.toOpenPartialHomeomorph.symm (x, (1 : G)) with hp
  have hpx : Q.proj p = x := e.proj_symm_apply' hb
  refine ContinuousAlternatingMap.ext fun u ↦ ?_
  choose w hw using fun i ↦ IsSmoothSanity.surjective_mfderiv_proj hQ p (u i)
  have hu : (fun i ↦ (mfderiv ((𝓡∂ 4).prod I) (𝓡∂ 4) Q.proj p (w i) :
      EuclideanSpace ℝ (Fin 4))) = u := funext hw
  have := (hs p hpx w).symm.trans (hη p hpx w)
  rw [hu] at this
  exact this

end General

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-- A normalised form is symmetric and invariant. -/
theorem normalisedForm_comm (hκ : IsNormalisedForm.{v} I κ) (g : G) (a b : GroupLieAlgebra I G) :
    κ (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = κ b a :=
  (hκ.adjoint_invariant g a b).trans (hκ.isSymm.eq a b)

/-- Non-example: a form that is not symmetric is not normalised. -/
theorem not_isNormalisedForm_of_ne (a b : GroupLieAlgebra I G) (h : κ a b ≠ κ b a) :
    ¬ IsNormalisedForm.{v} I κ := fun hκ ↦ h (hκ.isSymm.eq a b)

end Forms

/-- Non-example: on the Lie algebra `ℝ²` of the group `(ℝ × ℝ)ˣ` the determinant is an invariant
form with vanishing wedge squares, but it is not symmetric, so it is not normalised. -/
theorem not_isNormalisedForm_det :
    ¬ IsNormalisedForm.{0} 𝓘(ℝ, ℝ × ℝ) (G := (ℝ × ℝ)ˣ)
      ((LinearMap.fst ℝ ℝ ℝ).smulRight (LinearMap.snd ℝ ℝ ℝ) -
        (LinearMap.snd ℝ ℝ ℝ).smulRight (LinearMap.fst ℝ ℝ ℝ) :
          LinearMap.BilinForm ℝ (ℝ × ℝ)) := fun hκ ↦ by
  have h : (1 : ℝ) * 1 - 0 * 0 = 0 * 0 - 1 * 1 :=
    hκ.isSymm.eq ((1, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ)
  norm_num at h

section Instanton

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type w} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {H₄ : Type} [TopologicalSpace H₄] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H₄}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H₄ X] [IsManifold J ∞ X]
  {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type v} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {Q : PrincipalBundle.{u} G X} [ChartedSpace H' Q.E]
  [IsManifold I' ∞ Q.E] {hQ : Q.IsSmooth J I I'}

/-- On any base the descended four-form is the only one that pulls back to `κ (F ∧ F)`. -/
theorem curvatureSquareForm_eq (Θ : Q.connections I I' hQ)
    (κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (x : X)
    (η : TangentSpace J x [⋀^Fin 4]→L[ℝ] ℝ)
    (hη : ∀ p : Q.E, Q.proj p = x → ∀ w : Fin 4 → TangentSpace I' p,
      Q.curvatureSquare I J I' (fun a b ↦ κ a b) Θ p w = η fun i ↦
        (mfderiv I' J Q.proj p (w i) : EuclideanSpace ℝ (Fin 4))) :
    Q.curvatureSquareForm I J I' κ Θ x = η := by
  have hs : ∀ p : Q.E, Q.proj p = x → ∀ w : Fin 4 → TangentSpace I' p,
      Q.curvatureSquare I J I' (fun a b ↦ κ a b) Θ p w =
        Q.curvatureSquareForm I J I' κ Θ x fun i ↦
          (mfderiv I' J Q.proj p (w i) : EuclideanSpace ℝ (Fin 4)) :=
    Classical.epsilon_spec (p := fun η : TangentSpace J x [⋀^Fin 4]→L[ℝ] ℝ ↦
      ∀ p : Q.E, Q.proj p = x → ∀ w : Fin 4 → TangentSpace I' p,
        Q.curvatureSquare I J I' (fun a b ↦ κ a b) Θ p w = η fun i ↦
          (mfderiv I' J Q.proj p (w i) : EuclideanSpace ℝ (Fin 4))) ⟨η, hη⟩
  obtain ⟨t, hb, -⟩ := Q.exists_trivialization x
  set p := t.toOpenPartialHomeomorph.symm (x, (1 : G)) with hp
  have hpx : Q.proj p = x := t.proj_symm_apply' hb
  refine ContinuousAlternatingMap.ext fun u ↦ ?_
  choose w hw using fun i ↦ IsSmoothSanity.surjective_mfderiv_proj hQ p (u i)
  have hu : (fun i ↦ (mfderiv I' J Q.proj p (w i) : EuclideanSpace ℝ (Fin 4))) = u := funext hw
  have := (hs p hpx w).symm.trans (hη p hpx w)
  rw [hu] at this
  exact this

/-- With `[e₀, e₁] = e₂` and its cyclic images, the form for which `e` is orthonormal is minus
one half of the Killing form. -/
theorem toDual_eq_neg_half_killing [CompleteSpace E] (e : Module.Basis (Fin 3) ℝ (GroupLieAlgebra I G))
    (he : ⁅e 0, e 1⁆ = e 2 ∧ ⁅e 1, e 2⁆ = e 0 ∧ ⁅e 2, e 0⁆ = e 1)
    (x y : GroupLieAlgebra I G) :
    e.toDual x y = -(1 / 2) * LinearMap.trace ℝ (GroupLieAlgebra I G)
      (LieAlgebra.ad ℝ (GroupLieAlgebra I G) x ∘ₗ LieAlgebra.ad ℝ (GroupLieAlgebra I G) y) := by
  obtain ⟨h2, h0, h1⟩ := he
  have r2 : ⁅e 1, e 0⁆ = -e 2 := by rw [← lie_skew, h2]
  have r0 : ⁅e 2, e 1⁆ = -e 0 := by rw [← lie_skew, h0]
  have r1 : ⁅e 0, e 2⁆ = -e 1 := by rw [← lie_skew, h1]
  have hb : ∀ a b : Fin 3, e.toDual (e a) (e b) = -(1 / 2) *
      LinearMap.trace ℝ (GroupLieAlgebra I G)
        (LieAlgebra.ad ℝ (GroupLieAlgebra I G) (e a) ∘ₗ
          LieAlgebra.ad ℝ (GroupLieAlgebra I G) (e b)) := by
    intro a b
    rw [Module.Basis.toDual_apply, LinearMap.trace_eq_matrix_trace ℝ e]
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, LinearMap.toMatrix_apply, h0, h1, h2,
        r0, r1, r2] <;> norm_num
  have h : (e.toDual : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) =
      (-(1 / 2) : ℝ) • LieModule.traceForm ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) :=
    LinearMap.BilinForm.ext_basis e fun a b ↦ (hb a b).trans rfl
  exact (LinearMap.congr_fun₂ h x y).trans rfl

variable [T2Space X] [SigmaCompactSpace X] [CompactSpace X] [BoundarylessManifold J X]
  (e : Module.Basis (Fin 3) ℝ (GroupLieAlgebra I G))
  (he : ⁅e 0, e 1⁆ = e 2 ∧ ⁅e 1, e 2⁆ = e 0 ∧ ⁅e 2, e 0⁆ = e 1)

/-- The instanton number is that of one half of the Killing form, the sign changed twice: it is
the same for every basis with the relations of `so(3)`. -/
theorem instantonNumber_eq_of_bases (e' : Module.Basis (Fin 3) ℝ (GroupLieAlgebra I G))
    (he' : ⁅e' 0, e' 1⁆ = e' 2 ∧ ⁅e' 1, e' 2⁆ = e' 0 ∧ ⁅e' 2, e' 0⁆ = e' 1)
    (o : Manifold.Orientation J X) (Θ : Q.connections I I' hQ) :
    Q.instantonNumber I J I' e he o Θ = Q.instantonNumber I J I' e' he' o Θ := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis (R := ℝ) (M := E) e
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h : e.toDual = e'.toDual := LinearMap.ext₂ fun x y ↦
    (toDual_eq_neg_half_killing e he x y).trans (toDual_eq_neg_half_killing e' he' x y).symm
  simp only [instantonNumber, instantonPairing, h]

/-- The instanton number changes sign with the orientation. -/
theorem instantonNumber_neg_orientation (o : Manifold.Orientation J X)
    (Θ : Q.connections I I' hQ) :
    Q.instantonNumber I J I' e he (-o) Θ = -Q.instantonNumber I J I' e he o Θ := by
  simp only [instantonNumber, characteristicNumber, Manifold.integral_neg_orientation]
  ring

/-- A flat connection has instanton number zero. -/
theorem instantonNumber_of_flat (o : Manifold.Orientation J X) (Θ : Q.connections I I' hQ)
    (h : ∀ p v w, LieGroup.curvatureForm I I' Θ.1 p v w = 0) :
    Q.instantonNumber I J I' e he o Θ = 0 := by
  have hF : Q.curvatureSquareForm I J I' (instantonPairing e) Θ = fun _ ↦ 0 := funext fun x ↦
    curvatureSquareForm_eq Θ _ x 0 fun p _ w ↦ by simp [curvatureSquare, wedgeSquare, h]; rfl
  rw [instantonNumber, hF]
  unfold characteristicNumber
  rw [show Manifold.integral J o (fun x : X ↦ (0 : TangentSpace J x [⋀^Fin 4]→L[ℝ] ℝ)) = 0 from
      Manifold.integral_zero J o 4]
  simp

end Instanton

section Values

/-- On the standard basis of `ℝ³` the pairing of the instanton number is `-1/2`: with
`[e_a, e_b] = ε_abc e_c` this gives `q = -(1/16π²) ∫ Σ_a G^a ∧ G^a`. -/
theorem instantonPairing_basisFun :
    instantonPairing (Pi.basisFun ℝ (Fin 3)) (Pi.single 0 1) (Pi.single 0 1) = -(1 / 2) := by
  rw [← Pi.basisFun_apply, instantonPairing, LinearMap.smul_apply, LinearMap.smul_apply,
    Module.Basis.toDual_apply]
  simp

/-- For the standard symplectic two-form `dx₀∧dx₁ + dx₂∧dx₃` the wedge square is twice the volume
form: on the standard frame it is `2`. -/
theorem wedgeSquare_symplectic :
    wedgeSquare (fun a b : ℝ ↦ a * b) (fun i j : Fin 4 ↦
      (((if i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3 then 1 else 0) -
        (if j = 0 ∧ i = 1 ∨ j = 2 ∧ i = 3 then 1 else 0) : ℤ) : ℝ)) id = 2 := by
  have hsum : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
      (((if σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 2 ∧ σ 1 = 3 then 1 else 0) -
        (if σ 1 = 0 ∧ σ 0 = 1 ∨ σ 1 = 2 ∧ σ 0 = 3 then 1 else 0)) *
      ((if σ 2 = 0 ∧ σ 3 = 1 ∨ σ 2 = 2 ∧ σ 3 = 3 then 1 else 0) -
        (if σ 3 = 0 ∧ σ 2 = 1 ∨ σ 3 = 2 ∧ σ 2 = 3 then 1 else 0)))) = 8 := by decide
  have hs := congrArg (fun z : ℤ ↦ (z : ℝ)) hsum
  unfold wedgeSquare
  simp only [id]
  push_cast at hs ⊢
  rw [hs]
  norm_num

/-- The normalisation: on the flat torus `ℝ⁴/ℤ⁴` a constant four-form with value `8π²` on the
standard frame has characteristic number `1`. -/
theorem characteristicNumber_flatTorus
    (c : EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→L[ℝ] ℝ)
    (hc : c (fun i ↦ EuclideanSpace.single i 1) = 8 * π ^ 2) :
    characteristicNumber (𝓡 4) (Manifold.FlatTorus.orientation 4)
      (fun _ : Manifold.FlatTorus 4 ↦ c) = 1 := by
  unfold characteristicNumber
  rw [Manifold.integral_flatTorus_const, hc]
  field_simp

/-- Such a constant form exists: a multiple of the determinant. -/
theorem exists_constForm (r : ℝ) : ∃ c : EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→L[ℝ] ℝ,
    c (fun i ↦ EuclideanSpace.single i 1) = r := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  refine ⟨r • ⟨⟨b.det.toMultilinearMap, MultilinearMap.continuous_of_finiteDimensional_real _⟩,
    fun v i j h hij ↦ b.det.map_eq_zero_of_eq v h hij⟩, ?_⟩
  have : (fun i : Fin 4 ↦ EuclideanSpace.single i (1 : ℝ)) = b := by
    funext i; simp [b]
  rw [this]
  show r * b.det b = r
  rw [b.det_self, mul_one]

/-- Euclidean four-space. -/
abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- The potential `x₀ dx₁ + x₂ dx₃` on `ℝ⁴`. -/
def potential : R4 →L[ℝ] R4 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.proj (1 : Fin 4) : R4 →L[ℝ] ℝ) +
    (EuclideanSpace.proj (2 : Fin 4)).smulRight (EuclideanSpace.proj (3 : Fin 4) : R4 →L[ℝ] ℝ)

/-- The product `F(v₀, v₁) F(v₂, v₃)` for `F = d(potential)`, as a multilinear map. -/
def potentialSquare : MultilinearMap ℝ (fun _ : Fin 4 ↦ R4) ℝ where
  toFun v := (potential (v 0) (v 1) - potential (v 1) (v 0)) *
    (potential (v 2) (v 3) - potential (v 3) (v 2))
  map_update_add' v i x y := by
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals simp [Fin.ext_iff]; ring
  map_update_smul' v i c x := by
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals simp [Fin.ext_iff]; ring

/-- On the trivial bundle `ℝ⁴ × ℝˣ` the connection with potential `x₀ dx₁ + x₂ dx₃`, whose
curvature is `dx₀∧dx₁ + dx₂∧dx₃`, has `F ∧ F = 2 dx₀∧dx₁∧dx₂∧dx₃`. -/
theorem curvatureSquareForm_potential
    (hP : (trivial R4 ℝˣ).IsSmooth 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) (𝓘(ℝ, R4).prod 𝓘(ℝ, ℝ))) (x : R4) :
    (trivial R4 ℝˣ).curvatureSquareForm 𝓘(ℝ, ℝ) 𝓘(ℝ, R4) (𝓘(ℝ, R4).prod 𝓘(ℝ, ℝ))
      (LinearMap.mul ℝ ℝ) (hP := hP)
      ⟨unitsForm potential, ConnectionSanity.isConnection_unitsForm potential.contDiff⟩ x
      (fun i ↦ EuclideanSpace.single i 1) = 2 := by
  let m := MultilinearMap.alternatization potentialSquare
  let η : R4 [⋀^Fin 4]→L[ℝ] ℝ :=
    (1 / 4 : ℝ) • ⟨⟨m.toMultilinearMap, MultilinearMap.continuous_of_finiteDimensional_real _⟩,
      fun v i j h hij ↦ m.map_eq_zero_of_eq v h hij⟩
  have hη : ∀ v : Fin 4 → R4, η v = (∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * potentialSquare (v ∘ σ)) / 4 := fun v ↦ by
    show (1 / 4 : ℝ) * m v = _
    simp only [m, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
      Units.smul_def, zsmul_eq_mul, Function.comp_def]
    ring
  have hF : ∀ (p : (trivial R4 ℝˣ).E) (v w : R4 × ℝ),
      @id ℝ (LieGroup.curvatureForm 𝓘(ℝ, ℝ) (𝓘(ℝ, R4).prod 𝓘(ℝ, ℝ)) (unitsForm potential) p v w) =
        potential v.1 w.1 - potential w.1 v.1 := fun p v w ↦ by
    obtain ⟨b, a⟩ := p
    rw [LieGroup.CurvatureFormSanity.curvatureForm_unitsForm potential.hasFDerivAt a v w]
    have := a.ne_zero
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [curvatureSquareForm_eq ⟨unitsForm potential,
    ConnectionSanity.isConnection_unitsForm potential.contDiff⟩ (LinearMap.mul ℝ ℝ) x η
      fun p _ w ↦ ?_]
  · refine (hη _).trans ?_
    have hc : ∀ i j : Fin 4, potential (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        potential (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
        (((if i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3 then 1 else 0) -
          (if j = 0 ∧ i = 1 ∨ j = 2 ∧ i = 3 then 1 else 0) : ℤ) : ℝ) := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [potential]
    have hsum : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
        (((if σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 2 ∧ σ 1 = 3 then 1 else 0) -
          (if σ 1 = 0 ∧ σ 0 = 1 ∨ σ 1 = 2 ∧ σ 0 = 3 then 1 else 0)) *
        ((if σ 2 = 0 ∧ σ 3 = 1 ∨ σ 2 = 2 ∧ σ 3 = 3 then 1 else 0) -
          (if σ 3 = 0 ∧ σ 2 = 1 ∨ σ 3 = 2 ∧ σ 2 = 3 then 1 else 0)))) = 8 := by decide
    simp only [potentialSquare, MultilinearMap.coe_mk, Function.comp_apply, hc]
    have hs := congrArg (fun z : ℤ ↦ (z : ℝ)) hsum
    push_cast at hs ⊢
    rw [hs]
    norm_num
  · have hproj : ∀ i, (mfderiv (𝓘(ℝ, R4).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, R4) (trivial R4 ℝˣ).proj p (w i) :
        R4) = (w i).1 := fun i ↦
      congrArg (fun L ↦ L (w i)) (mfderiv_fst (I := 𝓘(ℝ, R4)) (I' := 𝓘(ℝ, ℝ)) (x := p))
    refine Eq.trans ?_ (hη _).symm
    simp only [curvatureSquare, wedgeSquare, potentialSquare, MultilinearMap.coe_mk]
    refine congrArg (· / 4) (Finset.sum_congr rfl fun σ _ ↦ ?_)
    congr 1
    exact congrArg₂ (· * ·) ((hF p _ _).trans (by simp only [Function.comp_apply, hproj]))
      ((hF p _ _).trans (by simp only [Function.comp_apply, hproj]))

end Values

section FiniteGroup

/-- The group of order two, with the charts of a discrete space. -/
local instance : ChartedSpace (Fin 0 → ℝ) (Multiplicative (ZMod 2)) :=
  ChartedSpace.ofDiscreteTopology

local instance : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ (Multiplicative (ZMod 2)) := by
  refine isManifold_of_contDiffOn _ _ _ fun _ _ _ _ x _ ↦ ?_
  exact contDiffWithinAt_of_subsingleton

local instance : LieGroup 𝓘(ℝ, Fin 0 → ℝ) ∞ (Multiplicative (ZMod 2)) where
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

/-- The zero connection of the product bundle over `S³` extends to the four-ball, which bounds
it: a bounding extension exists, and its class is `0`. -/
theorem exists_boundingExtension :
    ∃ (P : PrincipalBundle.{0} (Multiplicative (ZMod 2))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (Fin 0 → ℝ)) P.E)
      (_ : IsManifold ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) ∞ P.E)
      (hP : P.IsSmooth (𝓡 3) 𝓘(ℝ, Fin 0 → ℝ) ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)))
      (A : P.connections 𝓘(ℝ, Fin 0 → ℝ) ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) hP),
      Nonempty (BoundingExtension.{0, 0} 𝓘(ℝ, Fin 0 → ℝ) (Manifold.sphereOrientation 3) A) := by
  let P : PrincipalBundle.{0} (Multiplicative (ZMod 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := trivial _ _
  let Q : PrincipalBundle.{0} (Multiplicative (ZMod 2)) (Manifold.ClosedBall 4) := trivial _ _
  let cP : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (Fin 0 → ℝ)) P.E :=
    prodChartedSpace _ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) _ (Multiplicative (ZMod 2))
  let cQ : ChartedSpace (ModelProd (EuclideanHalfSpace 4) (Fin 0 → ℝ)) Q.E :=
    prodChartedSpace _ (Manifold.ClosedBall 4) _ (Multiplicative (ZMod 2))
  have iP : IsManifold ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) ∞ P.E :=
    IsManifold.prod (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Multiplicative (ZMod 2))
  have iQ : IsManifold ((𝓡∂ 4).prod 𝓘(ℝ, Fin 0 → ℝ)) ∞ Q.E :=
    IsManifold.prod (Manifold.ClosedBall 4) (Multiplicative (ZMod 2))
  have hP : P.IsSmooth (𝓡 3) 𝓘(ℝ, Fin 0 → ℝ) ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) :=
    IsSmoothSanity.isSmooth_of_diffeomorph_prod (Diffeomorph.refl _ _ ∞) (fun _ ↦ rfl)
      fun _ _ ↦ rfl
  have hQ : Q.IsSmooth (𝓡∂ 4) 𝓘(ℝ, Fin 0 → ℝ) ((𝓡∂ 4).prod 𝓘(ℝ, Fin 0 → ℝ)) :=
    IsSmoothSanity.isSmooth_of_diffeomorph_prod (Diffeomorph.refl _ _ ∞) (fun _ ↦ rfl)
      fun _ _ ↦ rfl
  have hA : (0 : ∀ p : P.E, TangentSpace ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) p →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, Fin 0 → ℝ) (Multiplicative (ZMod 2))) ∈
      P.connections 𝓘(ℝ, Fin 0 → ℝ) ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) hP :=
    ⟨(contMDiff_const (c := (0 : Fin 0 → ℝ))).congr fun _ ↦ Subsingleton.elim _ _,
      fun _ _ _ ↦ Subsingleton.elim (α := Fin 0 → ℝ) _ _,
      fun _ _ ↦ Subsingleton.elim (α := Fin 0 → ℝ) _ _⟩
  have hΘ : (0 : ∀ p : Q.E, TangentSpace ((𝓡∂ 4).prod 𝓘(ℝ, Fin 0 → ℝ)) p →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, Fin 0 → ℝ) (Multiplicative (ZMod 2))) ∈
      Q.connections 𝓘(ℝ, Fin 0 → ℝ) ((𝓡∂ 4).prod 𝓘(ℝ, Fin 0 → ℝ)) hQ :=
    ⟨(contMDiff_const (c := (0 : Fin 0 → ℝ))).congr fun _ ↦ Subsingleton.elim _ _,
      fun _ _ _ ↦ Subsingleton.elim (α := Fin 0 → ℝ) _ _,
      fun _ _ ↦ Subsingleton.elim (α := Fin 0 → ℝ) _ _⟩
  refine ⟨P, cP, iP, hP, ⟨0, hA⟩, ⟨{
    X := Manifold.ClosedBall 4
    orientation := Manifold.ClosedBall.orientation 4
    incl := Manifold.ClosedBall.sphereInclusion 3
    contMDiff_incl := Manifold.ClosedBall.contMDiff_sphereInclusion 3
    isBoundary := Manifold.Orientation.isBoundary_sphere_closedBall_four
    bundle := Q
    chartedSpaceBundle := cQ
    isManifoldBundle := iQ
    isSmooth := hQ
    lift := fun p ↦ (Manifold.ClosedBall.sphereInclusion 3 (p : _ × Multiplicative (ZMod 2)).1,
      (p : _ × Multiplicative (ZMod 2)).2)
    contMDiff_lift := ((Manifold.ClosedBall.contMDiff_sphereInclusion 3).comp contMDiff_fst).prodMk
      contMDiff_snd
    proj_lift := fun _ ↦ rfl
    lift_smul := fun _ _ ↦ rfl
    connection := ⟨0, hΘ⟩
    connection_lift := fun _ _ ↦ Subsingleton.elim (α := Fin 0 → ℝ) _ _ }⟩⟩

end FiniteGroup

section Torus

open ChernSimons.FormUnique ChernSimons.CurvatureSquare

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-- The connection of a loop on its bundle over the four-torus. -/
abbrev loopConnection (σ : Loop I G) : σ.bundle.connections I (Loop.model I) σ.isSmooth :=
  ⟨σ.connection, σ.isConnection⟩

/-- A loop with velocity `v` in the group turns a bundle over the four-torus, for which
`κ (F ∧ F)` is `2 κ (v, v)` times the volume form: the characteristic number is `κ (v, v) / 4π²`. -/
theorem characteristicNumber_loop (hs : κ.IsSymm) (hκ : ∀ (g : G) (a b : GroupLieAlgebra I G),
      κ (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = κ a b) (σ : Loop I G) :
    characteristicNumber (𝓡 4) (Manifold.FlatTorus.orientation 4)
      (σ.bundle.curvatureSquareForm I (𝓡 4) (Loop.model I) κ (loopConnection σ)) =
      κ σ.velocity σ.velocity / (4 * π ^ 2) := by
  have h : σ.bundle.curvatureSquareForm I (𝓡 4) (Loop.model I) κ (loopConnection σ) =
      κ σ.velocity σ.velocity • CircleLevel.TorusBundle.squareForm := by
    refine funext fun x => curvatureSquareForm_eq _ _ _ _ fun p hp w => ?_
    subst hp
    refine (curvatureSquare_eq hs hκ _ p w).trans ?_
    have h := pullback_velocity_smul σ σ.isConnection σ.contMDiff_section (fun _ => rfl)
      σ.connection_section (invariantForm κ hs hκ)
    exact (DFunLike.congr_fun (congrFun h p) w).symm.trans (Manifold.pullback_apply _ _ _ _)
  have h1 := Manifold.integral_flatTorus_const 4 (κ σ.velocity σ.velocity •
    CircleLevel.TorusBundle.squareForm (Manifold.FlatTorus.proj 0) :
      EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→L[ℝ] ℝ)
  have h2 : CircleLevel.TorusBundle.squareForm (Manifold.FlatTorus.proj 0)
      (fun i => EuclideanSpace.single i 1) = 2 := by
    refine (CircleLevel.TorusBundle.squareForm_apply _ _).trans ?_
    rw [show (Matrix.of fun i j => (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) i) =
      1 from Matrix.ext fun i j => by simp [Matrix.one_apply], Matrix.det_one, mul_one]
  rw [h, characteristicNumber]
  refine (congrArg (· / (8 * π ^ 2)) (h1.trans
    (congrArg (κ σ.velocity σ.velocity * ·) h2))).trans ?_
  ring

variable (e : Module.Basis (Fin 3) ℝ (GroupLieAlgebra I G))
  (he : ⁅e 0, e 1⁆ = e 2 ∧ ⁅e 1, e 2⁆ = e 0 ∧ ⁅e 2, e 0⁆ = e 1)

/-- The instanton number of the bundle of a loop. -/
theorem instantonNumber_loop (σ : Loop I G) :
    σ.bundle.instantonNumber I (𝓡 4) (Loop.model I) e he (Manifold.FlatTorus.orientation 4)
      (loopConnection σ) = -(e.toDual σ.velocity σ.velocity / (8 * π ^ 2)) := by
  refine (characteristicNumber_loop (isSymm_instantonPairing e) (instantonPairing_adjoint e he)
    σ).trans ?_
  simp only [instantonPairing, LinearMap.smul_apply, smul_eq_mul]
  ring

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere
  Quaternion.lieGroup_three_unitSphere

/-- **A bundle with instanton number `-1/2`.** The rotations about an axis, once around, turn a
bundle of `SO(3)` over the four-torus whose first Pontryagin number is `2`. -/
theorem instantonNumber_turnLoop :
    RotationGroup.turnLoop.bundle.instantonNumber (𝓡 3) (𝓡 4) (Loop.model (𝓡 3))
      RotationGroup.basis RotationGroup.lie_basis (Manifold.FlatTorus.orientation 4)
      (loopConnection RotationGroup.turnLoop) = -(1 / 2) := by
  rw [instantonNumber_loop, RotationGroup.velocity_turnLoop]
  simp [Module.Basis.toDual_apply]
  field_simp
  norm_num

end Torus

section Pontryagin

open ChernSimons.CurvatureSquare

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {H₄ : Type} [TopologicalSpace H₄] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H₄}
  {X : Type} [TopologicalSpace X] [ChartedSpace H₄ X] [IsManifold J ∞ X]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {Q : PrincipalBundle.{0} G X} [ChartedSpace H' Q.E]
  [IsManifold I' ∞ Q.E] {hQ : Q.IsSmooth J I I'} (Θ : Q.connections I I' hQ)

/-- The four-form of the instanton number exists: the one on the base pulls back to the square of
the curvature, and it is smooth. -/
theorem isSmoothForm_instanton (e : Module.Basis (Fin 3) ℝ (GroupLieAlgebra I G))
    (he : ⁅e 0, e 1⁆ = e 2 ∧ ⁅e 1, e 2⁆ = e 0 ∧ ⁅e 2, e 0⁆ = e 1) :
    Manifold.IsSmoothForm J (Q.curvatureSquareForm I J I' (instantonPairing e) Θ) ∧
      ∀ (p : Q.E) (w : Fin 4 → TangentSpace I' p),
        Q.curvatureSquareForm I J I' (instantonPairing e) Θ (Q.proj p)
          (fun i => mfderiv I' J Q.proj p (w i)) =
            Q.curvatureSquare I J I' (fun a b => instantonPairing e a b) Θ p w :=
  ⟨isSmoothForm_curvatureSquareForm (isSymm_instantonPairing e) (instantonPairing_adjoint e he) Θ,
    curvatureSquareForm_apply (isSymm_instantonPairing e) (instantonPairing_adjoint e he) Θ⟩

/-- The instanton number is minus a quarter of the first Pontryagin number of the adjoint bundle,
which is `-(1/8π²) ∫ tr (ad F ∧ ad F)`. -/
theorem instantonNumber_eq_killingForm [T2Space X] [SigmaCompactSpace X] [CompactSpace X]
    [BoundarylessManifold J X] (e : Module.Basis (Fin 3) ℝ (GroupLieAlgebra I G))
    (he : ⁅e 0, e 1⁆ = e 2 ∧ ⁅e 1, e 2⁆ = e 0 ∧ ⁅e 2, e 0⁆ = e 1)
    (o : Manifold.Orientation J X) :
    Q.instantonNumber I J I' e he o Θ = -(1 / 4) * -characteristicNumber J o
      (Q.curvatureSquareForm I J I' (killingForm ℝ (GroupLieAlgebra I G)) Θ) := by
  have hK (a b : GroupLieAlgebra I G) :
      killingForm ℝ (GroupLieAlgebra I G) a b = 4 * instantonPairing e a b := by
    rw [killingForm_eq_toDual e he]
    simp only [instantonPairing, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h : Q.curvatureSquareForm I J I' (killingForm ℝ (GroupLieAlgebra I G)) Θ =
      (4 : ℝ) • Q.curvatureSquareForm I J I' (instantonPairing e) Θ := by
    refine funext fun x => curvatureSquareForm_eq Θ _ x _ fun p hp w => ?_
    subst hp
    refine Eq.trans ?_ (congrArg (4 * ·) ((isSmoothForm_instanton Θ e he).2 p w)).symm
    simp only [curvatureSquare, wedgeSquare, hK]
    rw [← mul_div_assoc, Finset.mul_sum]
    refine congrArg (· / 4) (Finset.sum_congr rfl fun σ _ => ?_)
    ring
  have h1 : Manifold.integral J o ((4 : ℝ) • Q.curvatureSquareForm I J I' (instantonPairing e) Θ) =
      4 * Manifold.integral J o (Q.curvatureSquareForm I J I' (instantonPairing e) Θ) :=
    Manifold.integral_smul J o 4 _
  rw [h, instantonNumber, characteristicNumber, characteristicNumber, h1]
  ring

end Pontryagin

section Filling

open ChernSimons.FormUnique ChernSimons.CurvatureSquare

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {oM : Manifold.Orientation (𝓡 3) M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle.{0} G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) I I'} {A : P.connections I I' hP}

/-- **The functional of a trivial bundle.** When a section of the bundle extends over the filling,
the class is the integral over the three-manifold of the Chern–Simons form of the connection, so it
does not depend on the filling. -/
theorem chernSimonsViaBounding_eq_integral (hκ : IsNormalisedForm.{0} I κ) (k : ℤ) {s : M → P.E}
    (hs : ContMDiff (𝓡 3) I' ∞ s) (B : BoundingExtension.{0, 0} I oM A)
    (hB : ∃ t : B.X → B.bundle.E, ContMDiff (𝓡∂ 4) ((𝓡∂ 4).prod I) ∞ t ∧
      (∀ x, B.bundle.proj (t x) = x) ∧ ∀ m, B.lift (s m) = t (B.incl m)) :
    chernSimonsViaBounding κ hκ k B =
      ((k * (Manifold.integral (𝓡 3) oM (Manifold.pullback (𝓡 3) I' s
        (P.chernSimonsForm I I' (k := 1) (invariantForm κ hκ.isSymm hκ.adjoint_invariant) A)) /
          (8 * π ^ 2)) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨t, ht, hproj, hst⟩ := hB
  exact chernSimonsViaBounding_eq_of_section hκ k B ht hproj hs hst

open CircleLevel CircleLevel.TorusBundle

/-- On the Lie algebra of the circle the square of the velocity of the loop once around is
`8 π²`. -/
theorem basicForm_velocity :
    basicForm circleLoop.velocity circleLoop.velocity = 8 * π ^ 2 := by
  have h := characteristicNumber_torusConnection 1
  rw [one_smul, torusConnection, characteristicNumber_loop
    (by simpa using isSymm_smul_basicForm 1) (by simpa using smul_basicForm_adjoint 1)] at h
  field_simp at h
  linarith

/-- A third of the normalised form of the circle is not normalised. -/
theorem not_isNormalisedForm_third : ¬ IsNormalisedForm.{0} (𝓡 1) ((1 / 3 : ℝ) • basicForm) :=
  fun h => by
    obtain ⟨n, hn⟩ := exists_int_of_isNormalisedForm_smul h
    have h3 : (3 * n : ℤ) = 2 := by exact_mod_cast (by linarith : (3 * n : ℝ) = 2)
    omega

/-- **A class that is not zero.** For the circle, the connection `-(x₀ dx₁ + x₂ dx₃) v` of the ball
of radius `r` has at level `k` the class of `k π² r⁴`. -/
theorem chernSimonsViaBounding_ballFilling (k : ℤ) (r : ℝ) :
    chernSimonsViaBounding basicForm isNormalisedForm_basicForm k (circleLoop.ballFilling r) =
      ((k * (π ^ 2 * r ^ 4) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [chernSimonsViaBounding, circleLoop.characteristicNumber_ballFilling
    isNormalisedForm_basicForm.isSymm isNormalisedForm_basicForm.adjoint_invariant,
    basicForm_velocity]
  congr 2
  ring

/-- Every class in `ℝ/ℤ` is the class of a connection of the three-sphere. -/
theorem exists_chernSimonsViaBounding_eq (c : AddCircle (1 : ℝ)) :
    ∃ r, chernSimonsViaBounding basicForm isNormalisedForm_basicForm 1
      (circleLoop.ballFilling r) = c := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ (x : AddCircle (1 : ℝ)) = c :=
    ⟨AddCircle.equivIco 1 0 c, (AddCircle.equivIco 1 0 c).2.1, AddCircle.coe_equivIco⟩
  refine ⟨√√(x / π ^ 2), (chernSimonsViaBounding_ballFilling 1 _).trans (congrArg _ ?_)⟩
  have h : √√(x / π ^ 2) ^ 4 = x / π ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  rw [h]
  push_cast
  field_simp

end Filling

end PrincipalBundle.ChernSimonsViaBoundingSanity

end
