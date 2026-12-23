import Canon.Geometry.Manifold.LieGroup.TangentLieBialgebra
import Canon.Lemmas.LieGroup.TangentLieBialgebraCocycle
import Canon.Lemmas.LieGroup.TangentLieBialgebraInfinitesimal
import Canon.Lemmas.LieGroup.UnitsComplex.TangentLieBialgebra
import Canon.Lemmas.Poisson.PlaneBracket

namespace TangentLieBialgebraSanity

open scoped Manifold ContDiff TensorProduct LieGroup

open LieGroup LieGroup.UnitsComplex

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [LieGroup 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] in
/-- The two functionals of the right-invariant trivialisation exist and are unique: for a smooth
function `φ` and a point `x` exactly one functional on the Lie algebra is `dφ_x ∘ ρ_x`. -/
theorem existsUnique_dual_eq_mfderiv (φ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (x : G) :
    ∃! α : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G), ∀ v, α v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v) :=
  ⟨(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x).toLinearMap ∘ₗ
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1).toLinearMap, fun _ => rfl,
    fun _ hβ => LinearMap.ext fun v => hβ v⟩

omit [CompleteSpace E] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] in
/-- The function `η` of the right-invariant trivialisation is determined by the bracket. -/
theorem eq_of_forall_bracket_eq_dualDistrib [T2Space G] {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯}
    {η η' : G → GroupLieAlgebra 𝓘(ℝ, E) G ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G}
    (h : ∀ (φ ψ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (x : G) (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)),
      (∀ v, α v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      (∀ v, β v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ψ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      P.bracket φ ψ x = TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (η x))
    (h' : ∀ (φ ψ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (x : G) (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)),
      (∀ v, α v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      (∀ v, β v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ψ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      P.bracket φ ψ x = TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (η' x)) : η = η' :=
  funext fun x => sub_eq_zero.1 <| eq_zero_of_forall_dualDistrib_mfderiv_eq_zero x _
    fun φ ψ α β hα hβ => by rw [map_sub, ← h φ ψ x α β hα hβ, ← h' φ ψ x α β hα hβ, sub_self]

/-- The Poisson bracket of a Poisson–Lie group with a tangent Lie bialgebra vanishes at the
identity. -/
theorem bracket_one_eq_zero_of_isTangentLieBialgebra {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯}
    {B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} (h : IsTangentLieBialgebra P B)
    (φ ψ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) : P.bracket φ ψ 1 = 0 :=
  h.bracket_one φ ψ

/-- A Poisson–Lie group has at most one tangent Lie bialgebra. -/
theorem eq_of_isTangentLieBialgebra [T2Space G] {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯}
    {B B' : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} (h : IsTangentLieBialgebra P B)
    (h' : IsTangentLieBialgebra P B') : B = B' :=
  h.eq h'

/-- The cocommutator of the tangent Lie bialgebra is the infinitesimal part of the Poisson
bracket: `d_e{φ, ψ}(X) = ⟨d_eφ ⊗ d_eψ, δ(X)⟩`. -/
theorem mfderiv_bracket_one_of_isTangentLieBialgebra [T2Space G]
    {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯}
    {B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} (h : IsTangentLieBialgebra P B)
    (φ ψ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hα : ∀ v, α v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ 1 v)
    (hβ : ∀ v, β v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ψ 1 v) (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (P.bracket φ ψ) 1 X =
      TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (B.cobracket X) :=
  h.mfderiv_bracket_one φ ψ α β hα hβ X

/-- The function `η` that gives the bracket of a Poisson–Lie group in the right-invariant
trivialisation is a 1-cocycle on the group for the adjoint action:
`η(xy) = η(x) + (Ad_x ⊗ Ad_x) η(y)`, where `Ad_x` is the derivative at the identity of the
conjugation `a ↦ x a x⁻¹`. The identity is stated in its pairings with `α ⊗ β`; the functionals
`α' = α ∘ Ad_x` and `β' = β ∘ Ad_x` pair with `η(y)`. -/
theorem dualDistrib_mul_of_isTangentLieBialgebra [T2Space G]
    {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯}
    {B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} (h : IsTangentLieBialgebra P B)
    {η : G → GroupLieAlgebra 𝓘(ℝ, E) G ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G}
    (hη : ∀ (φ ψ : C^∞⟮𝓘(ℝ, E), G; ℝ⟯) (x : G) (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)),
      (∀ v, α v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      (∀ v, β v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ψ x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => a * x) 1 v)) →
      P.bracket φ ψ x = TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (η x))
    (x y : G) (α β α' β' : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hα : ∀ v, α' v = α (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => x * a * x⁻¹) 1 v))
    (hβ : ∀ v, β' v = β (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => x * a * x⁻¹) 1 v)) :
    TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (η (x * y)) =
      TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (η x) +
        TensorProduct.dualDistrib ℝ _ _ (α' ⊗ₜ β') (η y) :=
  h.dualDistrib_mul hη x y α β α' β' hα hβ

/-- Every Lie group carries the zero bracket, for which it is a Poisson–Lie group whose tangent
Lie bialgebra has the zero cocommutator. -/
theorem exists_isTangentLieBialgebra_bracket_eq_zero :
    ∃ (P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯)
      (B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)),
      P.bracket = 0 ∧ B.cobracket = 0 ∧ IsTangentLieBialgebra P B :=
  ⟨PoissonPlane.zeroBracket ℝ _, LieBialgebra.zero ℝ _, rfl,
    LinearMap.ext fun X => LieBialgebra.zero_cobracket X,
    isTangentLieBialgebra_of_bracket_eq_zero rfl
      (LinearMap.ext fun X => LieBialgebra.zero_cobracket X)⟩

/-- For the zero bracket on a Lie group, a Lie bialgebra structure on the Lie algebra is the
tangent Lie bialgebra exactly when its cocommutator is zero. -/
theorem isTangentLieBialgebra_iff_of_bracket_eq_zero [T2Space G]
    {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯} (hP : P.bracket = 0)
    (B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    IsTangentLieBialgebra P B ↔ B.cobracket = 0 := by
  refine ⟨fun h => ?_, isTangentLieBialgebra_of_bracket_eq_zero hP⟩
  rw [h.eq (isTangentLieBialgebra_of_bracket_eq_zero (B := LieBialgebra.zero ℝ _) hP
    (LinearMap.ext fun X => LieBialgebra.zero_cobracket X))]
  exact LinearMap.ext fun X => LieBialgebra.zero_cobracket X

end General

section UnitsComplex

/-- The group `ℂˣ` carries a Poisson–Lie structure with a nonzero tangent Lie bialgebra: the
bracket `{φ, ψ}(z) = log |z| (dφ_z(z) dψ_z(z i) - dφ_z(z i) dψ_z(z))`, which is given by
`η(z) = log |z| • (1 ⊗ i - i ⊗ 1)` in the right-invariant trivialisation, and the cocommutator
`δ(X) = Re X • (1 ⊗ i - i ⊗ 1)` on the Lie algebra `ℂ`. -/
theorem exists_isTangentLieBialgebra_bracket_eq_log_norm_mul :
    ∃ (P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯)
      (B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ)),
      (∀ (φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (z : ℂˣ) (a b : ℂ →L[ℝ] ℝ),
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z a → HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ z b →
        P.bracket φ ψ z =
          Real.log ‖(z : ℂ)‖ * (a z * b (z * Complex.I) - a (z * Complex.I) * b z)) ∧
      (∀ X : ℂ, B.cobracket X =
        X.re • ((1 : ℂ) ⊗ₜ[ℝ] Complex.I - Complex.I ⊗ₜ[ℝ] (1 : ℂ))) ∧
      IsTangentLieBialgebra P B :=
  ⟨logPoisson, logBialgebra,
    fun _ _ _ _ _ ha hb => weightedPoisson_bracket_apply_of_hasMFDerivAt logNorm ha hb,
    logBialgebra_cobracket, isTangentLieBialgebra_logPoisson⟩

/-- On `ℂˣ` with the bracket `{φ, ψ}(z) = log |z| (dφ_z(z) dψ_z(z i) - dφ_z(z i) dψ_z(z))`, the
cocommutator of a tangent Lie bialgebra is `δ(X) = Re X • (1 ⊗ i - i ⊗ 1)`. -/
theorem cobracket_eq_of_bracket_eq_log_norm_mul {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯}
    {B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ)}
    (hP : ∀ (φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (z : ℂˣ) (a b : ℂ →L[ℝ] ℝ),
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z a → HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ z b →
      P.bracket φ ψ z =
        Real.log ‖(z : ℂ)‖ * (a z * b (z * Complex.I) - a (z * Complex.I) * b z))
    (h : IsTangentLieBialgebra P B) (X : ℂ) :
    B.cobracket X = X.re • ((1 : ℂ) ⊗ₜ[ℝ] Complex.I - Complex.I ⊗ₜ[ℝ] (1 : ℂ)) := by
  have hP' : P = logPoisson := eq_weightedPoisson hP
  rw [hP'] at h
  rw [(isTangentLieBialgebra_logPoisson_iff B).1 h]
  exact logBialgebra_cobracket X

/-- On `ℂˣ` with the bracket `{φ, ψ}(z) = log |z| (dφ_z(z) dψ_z(z i) - dφ_z(z i) dψ_z(z))`, a
Lie bialgebra structure with zero cocommutator is not the tangent Lie bialgebra. -/
theorem not_isTangentLieBialgebra_of_bracket_eq_log_norm_mul_of_cobracket_eq_zero
    {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯}
    {B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ)}
    (hP : ∀ (φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (z : ℂˣ) (a b : ℂ →L[ℝ] ℝ),
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z a → HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ z b →
      P.bracket φ ψ z =
        Real.log ‖(z : ℂ)‖ * (a z * b (z * Complex.I) - a (z * Complex.I) * b z))
    (hB : B.cobracket = 0) : ¬ IsTangentLieBialgebra P B := by
  intro h
  have hP' : P = logPoisson := eq_weightedPoisson hP
  rw [hP'] at h
  rw [(isTangentLieBialgebra_logPoisson_iff B).1 h] at hB
  exact logBialgebra_cobracket_ne_zero hB

/-- The bracket `{φ, ψ}(z) = dφ_z(z) dψ_z(z i) - dφ_z(z i) dψ_z(z)` on `C^∞(ℂˣ)`, with constant
coefficient, is a Poisson bracket that is not compatible with the multiplication, and no Lie
bialgebra is tangent to it. -/
theorem exists_bracket_eq_const_forall_not_isTangentLieBialgebra :
    ∃ P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯,
      (∀ (φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (z : ℂˣ) (a b : ℂ →L[ℝ] ℝ),
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z a → HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ z b →
        P.bracket φ ψ z = a z * b (z * Complex.I) - a (z * Complex.I) * b z) ∧
      ∀ B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ), ¬ IsTangentLieBialgebra P B :=
  ⟨constPoisson, fun _ _ _ _ _ ha hb => constPoisson_bracket_apply_of_hasMFDerivAt ha hb,
    not_isTangentLieBialgebra_constPoisson⟩

end UnitsComplex

end TangentLieBialgebraSanity
