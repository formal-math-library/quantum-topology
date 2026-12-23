import Canon.KZ.ConnectionMonodromy
import Canon.Lemmas.KZ.ConnectionContinuation
import Canon.Lemmas.KZ.ConnectionEquation
import Canon.Lemmas.KZ.MonodromyPuncturedPlane
import Canon.Lemmas.KZ.NonFlatPlane

/-!
# Tests for `GradedCompletion.IsMonodromyRepresentation`

Local solutions and continuations: a solution on the whole manifold is a solution of
`GradedCompletion.IsConnectionSolution`; two local solutions that agree at a point agree near it;
a continuation along a path is determined by its first value; a solution followed along a path
is a continuation, and so is a continuation times a constant on the right.

The monodromy representation: it is unique; it sends the class of the constant loop to `1`; the
continuation of any local solution along a loop `γ` comes back multiplied on the left by the
value at the class of `γ`; for `γ` followed by `δ` the value is the value at `δ` times the value
at `γ`, so that the map is a homomorphism for the product of the fundamental group of Mathlib.

Examples: an equation with a solution on the whole manifold with the value `1` at the base
point, such as `dF = (df c) · F` for a function `f`, has the trivial monodromy representation
and no other; on the real line, with the free algebra on two variables, the constant map `1`
is the monodromy representation of `dF = (dt a) · F`, and the constant map `-1` is not.

The plane without the origin: the equation `dF = (dz / z) a · F` has a monodromy representation
at every base point; it sends the class of a loop with the lift `Γ` through the exponential to
`exp ((Γ 1 - Γ 0) a)`, so the loop once around the origin to `exp (2 π i a)` and the reversed
loop to `exp (-2 π i a)`; for `a ≠ 0` the trivial map is not the monodromy representation. The
tests that follow state these facts for the free algebra on two variables.

The whole plane, with the forms `dx` and `dy` and the two variables `a` and `b`: here
`ω ∧ ω = dx ∧ dy (a b - b a)` is not zero, no solution near a point has the value `1` there, and
no map is the monodromy representation of `dF = (dx a + dy b) · F`.
-/

namespace GradedCompletion

namespace MonodromySanity

open scoped Manifold ContDiff Topology

section General

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜] {p : ℕ}
  {θ : Fin p → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η}}
  {c : Fin p → 𝒜 1}

/-! ### Local solutions -/

/-- A solution on the whole manifold is a solution in the sense of
`GradedCompletion.IsConnectionSolution`. -/
theorem isConnectionSolution_iff_isConnectionSolutionOn_univ {F : X → GradedCompletion 𝒜} :
    IsConnectionSolution I 𝒜 θ c F ↔ IsConnectionSolutionOn I 𝒜 θ c Set.univ F := by
  constructor
  · intro h
    refine ⟨isOpen_univ, fun x _ φ d => ?_⟩
    have h1 := ((h φ d).1 x).hasMFDerivAt
    rw [(h φ d).2 x] at h1
    exact h1
  · intro h φ d
    exact ⟨fun x => (h.2 x (Set.mem_univ x) φ d).mdifferentiableAt,
      fun x => (h.2 x (Set.mem_univ x) φ d).mfderiv⟩

/-- A solution on an open set is a solution on every smaller open set. -/
theorem isConnectionSolutionOn_mono {U V : Set X} {F : X → GradedCompletion 𝒜}
    (hF : IsConnectionSolutionOn I 𝒜 θ c U F) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsConnectionSolutionOn I 𝒜 θ c V F :=
  ⟨hV, fun x hx => hF.2 x (hVU hx)⟩

/-- Two local solutions with the same value at a common point are equal near that point. -/
theorem eventually_eq_of_isConnectionSolutionOn {U V : Set X} {F G : X → GradedCompletion 𝒜}
    (hF : IsConnectionSolutionOn I 𝒜 θ c U F) (hG : IsConnectionSolutionOn I 𝒜 θ c V G) {x : X}
    (hxU : x ∈ U) (hxV : x ∈ V) (h : F x = G x) : ∀ᶠ y in 𝓝 x, F y = G y :=
  eventually_eq_of_hasMFDerivAt (η := fun j => (θ j).1) hF.1 hG.1 hF.2 hG.2 hxU hxV h

/-- A local solution times a constant element on the right is a local solution. -/
theorem isConnectionSolutionOn_mul_const {U : Set X} {F : X → GradedCompletion 𝒜}
    (hF : IsConnectionSolutionOn I 𝒜 θ c U F) (a : GradedCompletion 𝒜) :
    IsConnectionSolutionOn I 𝒜 θ c U fun y => F y * a :=
  ⟨hF.1, fun x hx φ d => hasMFDerivAt_mul_const (η := fun j => (θ j).1) (hF.2 x hx) a φ d⟩

/-! ### Continuations -/

/-- A continuation along a path is determined by its first value. -/
theorem isContinuation_eq_of_zero {x y : X} {γ : Path x y}
    {J K : unitInterval → GradedCompletion 𝒜} (hJ : IsContinuation I 𝒜 θ c γ J)
    (hK : IsContinuation I 𝒜 θ c γ K) (h0 : J 0 = K 0) : J = K :=
  eq_of_forall_exists_eventually_eq (S := IsConnectionSolutionOn I 𝒜 θ c)
    (fun _ _ _ _ _ hF hG hxU hxV h => eventually_eq_of_isConnectionSolutionOn hF hG hxU hxV h)
    (fun _ _ x hF hx φ d => (hF.2 x hx φ d).continuousAt) γ hJ hK h0

/-- A solution on an open set that contains a path, followed along the path, is a
continuation. -/
theorem isContinuation_of_isConnectionSolutionOn {U : Set X} {F : X → GradedCompletion 𝒜}
    (hF : IsConnectionSolutionOn I 𝒜 θ c U F) {x y : X} (γ : Path x y) (hγ : ∀ t, γ t ∈ U) :
    IsContinuation I 𝒜 θ c γ fun t => F (γ t) :=
  fun t => ⟨U, F, hF, hγ t, Filter.Eventually.of_forall fun _ => rfl⟩

/-- A continuation times a constant element on the right is a continuation. -/
theorem isContinuation_mul_const {x y : X} {γ : Path x y}
    {J : unitInterval → GradedCompletion 𝒜} (hJ : IsContinuation I 𝒜 θ c γ J)
    (a : GradedCompletion 𝒜) : IsContinuation I 𝒜 θ c γ fun t => J t * a := by
  intro t
  obtain ⟨U, F, hF, htU, hev⟩ := hJ t
  exact ⟨U, fun y => F y * a, isConnectionSolutionOn_mul_const hF a, htU,
    hev.mono fun s hs => by simp only [hs]⟩

/-- Two continuations along paths that follow each other, the second starting with the last
value of the first, are joined to a continuation along the two paths, one after the other. -/
theorem exists_isContinuation_trans {x y z : X} {γ : Path x y} {δ : Path y z}
    {J K : unitInterval → GradedCompletion 𝒜} (hJ : IsContinuation I 𝒜 θ c γ J)
    (hK : IsContinuation I 𝒜 θ c δ K) (h : J 1 = K 0) :
    ∃ L, IsContinuation I 𝒜 θ c (γ.trans δ) L ∧ L 0 = J 0 ∧ L 1 = K 1 :=
  exists_eventually_eq_trans (S := IsConnectionSolutionOn I 𝒜 θ c)
    (fun _ _ _ _ _ hF hG hxU hxV h => eventually_eq_of_isConnectionSolutionOn hF hG hxU hxV h)
    γ δ hJ hK h

/-! ### The monodromy representation -/

variable {x₀ : X} {ρ ρ' : FundamentalGroup X x₀ → (GradedCompletion 𝒜)ˣ}

/-- The monodromy representation is unique. -/
theorem isMonodromyRepresentation_unique (h : IsMonodromyRepresentation I 𝒜 θ c x₀ ρ)
    (h' : IsMonodromyRepresentation I 𝒜 θ c x₀ ρ') : ρ = ρ' := by
  funext q
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath q)
  obtain ⟨J, hJ, hJ0, hJ1⟩ := h γ
  obtain ⟨K, hK, hK0, hK1⟩ := h' γ
  have hJK := isContinuation_eq_of_zero hJ hK (hJ0.trans hK0.symm)
  apply Units.ext
  exact (hJ1.symm.trans (congrFun hJK 1)).trans hK1

/-- The continuation of any local solution along a loop `γ` comes back multiplied on the left by
the monodromy of `γ`: `a_γ = m_γ · a_0`. -/
theorem isMonodromyRepresentation_continuation_one
    (h : IsMonodromyRepresentation I 𝒜 θ c x₀ ρ) {γ : Path x₀ x₀}
    {J : unitInterval → GradedCompletion 𝒜} (hJ : IsContinuation I 𝒜 θ c γ J) :
    J 1 = (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : GradedCompletion 𝒜) *
      J 0 := by
  obtain ⟨K, hK, hK0, hK1⟩ := h γ
  have hKJ := isContinuation_eq_of_zero (isContinuation_mul_const hK (J 0)) hJ
    (by simp only [hK0, one_mul])
  rw [← hK1]
  exact (congrFun hKJ 1).symm

/-- For an invertible first value `a_0`, the monodromy is `m_γ = a_γ · a_0⁻¹`. -/
theorem isMonodromyRepresentation_eq_mul_inv
    (h : IsMonodromyRepresentation I 𝒜 θ c x₀ ρ) {γ : Path x₀ x₀}
    {J : unitInterval → GradedCompletion 𝒜} (hJ : IsContinuation I 𝒜 θ c γ J)
    (a₀ : (GradedCompletion 𝒜)ˣ) (h0 : J 0 = a₀) :
    (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : GradedCompletion 𝒜) =
      J 1 * ((a₀⁻¹ : (GradedCompletion 𝒜)ˣ) : GradedCompletion 𝒜) := by
  rw [isMonodromyRepresentation_continuation_one h hJ, h0, mul_assoc, Units.mul_inv, mul_one]

/-- The monodromy representation sends the class of the constant loop to `1`. -/
theorem isMonodromyRepresentation_map_one (h : IsMonodromyRepresentation I 𝒜 θ c x₀ ρ) :
    ρ 1 = 1 := by
  obtain ⟨J, hJ, hJ0, hJ1⟩ := h (Path.refl x₀)
  obtain ⟨U, F, hF, htU, hev⟩ := hJ 0
  have hK : IsContinuation I 𝒜 θ c (Path.refl x₀) fun _ => F x₀ :=
    fun t => ⟨U, F, hF, htU, Filter.Eventually.of_forall fun _ => rfl⟩
  have hF0 : J 0 = F x₀ := hev.self_of_nhds
  have hJK := isContinuation_eq_of_zero hJ hK hF0
  apply Units.ext
  have h1 : (ρ 1 : GradedCompletion 𝒜) = J 1 := hJ1.symm
  rw [h1, congrFun hJK 1, ← hF0, hJ0, Units.val_one]

/-- For a loop `γ` followed by a loop `δ`, the monodromy is `m_δ · m_γ`. -/
theorem isMonodromyRepresentation_map_trans (h : IsMonodromyRepresentation I 𝒜 θ c x₀ ρ)
    (γ δ : Path x₀ x₀) :
    ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ))) =
      ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) *
        ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  obtain ⟨J, hJ, hJ0, hJ1⟩ := h γ
  obtain ⟨K, hK, hK0, hK1⟩ := h δ
  obtain ⟨L, hL, hL0, hL1⟩ := exists_isContinuation_trans hJ (isContinuation_mul_const hK (J 1))
    (by simp only [hK0, one_mul])
  have hL' := isMonodromyRepresentation_continuation_one h hL
  apply Units.ext
  rw [Units.val_mul, ← hK1, ← hJ1, ← hL1, hL', hL0, hJ0, mul_one]

/-- The monodromy representation is multiplicative for the product of the fundamental group of
Mathlib, in which `q * q'` is the class of a loop of `q'` followed by a loop of `q`. -/
theorem isMonodromyRepresentation_map_mul (h : IsMonodromyRepresentation I 𝒜 θ c x₀ ρ)
    (q q' : FundamentalGroup X x₀) : ρ (q * q') = ρ q * ρ q' := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath q)
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath q')
  exact isMonodromyRepresentation_map_trans h δ γ

/-- The monodromy representation is a homomorphism of groups from the fundamental group of
Mathlib to the units of the completed algebra. -/
theorem isMonodromyRepresentation_exists_monoidHom
    (h : IsMonodromyRepresentation I 𝒜 θ c x₀ ρ) :
    ∃ f : FundamentalGroup X x₀ →* (GradedCompletion 𝒜)ˣ, ⇑f = ρ :=
  ⟨{ toFun := ρ
     map_one' := isMonodromyRepresentation_map_one h
     map_mul' := isMonodromyRepresentation_map_mul h }, rfl⟩

/-- The monodromy of the reversed loop is the inverse of the monodromy of the loop. -/
theorem isMonodromyRepresentation_map_symm (h : IsMonodromyRepresentation I 𝒜 θ c x₀ ρ)
    (γ : Path x₀ x₀) :
    ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm)) =
      (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))⁻¹ := by
  obtain ⟨f, hf⟩ := isMonodromyRepresentation_exists_monoidHom h
  rw [← hf]
  exact map_inv f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))

/-- An equation with a solution on the whole manifold that has the value `1` at the base point
has the trivial monodromy representation. -/
theorem isMonodromyRepresentation_one_of_isConnectionSolution {F : X → GradedCompletion 𝒜}
    (hF : IsConnectionSolution I 𝒜 θ c F) (h1 : F x₀ = 1) :
    IsMonodromyRepresentation I 𝒜 θ c x₀ fun _ => 1 := by
  intro γ
  refine ⟨fun t => F (γ t),
    isContinuation_of_isConnectionSolutionOn
      (isConnectionSolution_iff_isConnectionSolutionOn_univ.1 hF) γ fun t => Set.mem_univ _,
    ?_, ?_⟩
  · simp only [Path.source, h1]
  · simp only [Path.target, h1, Units.val_one]

/-- An equation with a solution on the whole manifold that has the value `1` at the base point
has no other monodromy representation than the trivial one. -/
theorem isMonodromyRepresentation_iff_of_isConnectionSolution {F : X → GradedCompletion 𝒜}
    (hF : IsConnectionSolution I 𝒜 θ c F) (h1 : F x₀ = 1) :
    IsMonodromyRepresentation I 𝒜 θ c x₀ ρ ↔ ρ = fun _ => 1 :=
  ⟨fun h => isMonodromyRepresentation_unique h
      (isMonodromyRepresentation_one_of_isConnectionSolution hF h1),
    fun h => h ▸ isMonodromyRepresentation_one_of_isConnectionSolution hF h1⟩

/-- The equation `dF = (df a) · F` of a function `f` and an element `a` of degree one has the
solution `exp ((f - f x₀) a)` on the whole manifold. -/
theorem isConnectionSolution_exp_sub (a : 𝒜 1) {f : X → ℂ}
    (θ : Fin 1 → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η})
    (hθ : ∀ x, HasMFDerivAt I 𝓘(ℝ, ℂ) f x ((θ 0).1 x)) (x₀ : X) :
    IsConnectionSolution I 𝒜 θ (fun _ => a)
      fun y => exp ((f y - f x₀) • ofHomogeneous 𝒜 1 a) := by
  refine isConnectionSolution_iff_isConnectionSolutionOn_univ.2 ⟨isOpen_univ, fun x _ φ d => ?_⟩
  have hf : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => f y - f x₀) x ((θ 0).1 x) :=
    ((hθ x).sub (hasMFDerivAt_const (f x₀) x)).congr_mfderiv (sub_zero _)
  exact (hasMFDerivAt_component_exp_smul a hf φ d).congr_mfderiv
    (Fin.sum_univ_one fun j => φ (component 𝒜 d (ofHomogeneous 𝒜 1 a *
      exp ((f x - f x₀) • ofHomogeneous 𝒜 1 a))) • (θ j).1 x).symm

/-- The equation `dF = (df a) · F` of a function `f` on the manifold and an element `a` of degree
one has the trivial monodromy representation and no other: the solution `exp ((f - f x₀) a)` is
defined on the whole manifold. -/
theorem isMonodromyRepresentation_exact_iff (a : 𝒜 1) {f : X → ℂ}
    (θ : Fin 1 → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η})
    (hθ : ∀ x, HasMFDerivAt I 𝓘(ℝ, ℂ) f x ((θ 0).1 x)) :
    IsMonodromyRepresentation I 𝒜 θ (fun _ => a) x₀ ρ ↔ ρ = fun _ => 1 :=
  isMonodromyRepresentation_iff_of_isConnectionSolution (isConnectionSolution_exp_sub a θ hθ x₀)
    (by rw [sub_self, zero_smul, exp_zero])

/-- With no forms at all, the equation is `dF = 0`, and the monodromy representation is the
trivial one. -/
theorem isMonodromyRepresentation_zero_forms_iff
    (θ : Fin 0 → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η})
    (c : Fin 0 → 𝒜 1) :
    IsMonodromyRepresentation I 𝒜 θ c x₀ ρ ↔ ρ = fun _ => 1 := by
  have hF : IsConnectionSolution I 𝒜 θ c fun _ => 1 := by
    refine isConnectionSolution_iff_isConnectionSolutionOn_univ.2
      ⟨isOpen_univ, fun x _ φ d => ?_⟩
    exact (hasMFDerivAt_const _ x).congr_mfderiv
      (Fin.sum_univ_zero fun j => φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * 1)) • (θ j).1 x).symm
  exact isMonodromyRepresentation_iff_of_isConnectionSolution hF rfl

end General

/-! ### The real line -/

section Line

/-- On the real line, with the free algebra on two variables `a` and `b`, the monodromy
representation of the equation `dF = (dt a) · F` is the trivial one, and no other map is: the
solution `exp ((t - x₀) a)` is defined on the whole line. -/
theorem isMonodromyRepresentation_line_iff
    (θ : Fin 1 → {η : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℝ) η})
    (hθ : ∀ t, (θ 0).1 t = Complex.ofRealCLM) (x₀ : ℝ)
    (ρ : FundamentalGroup ℝ x₀ → (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))ˣ) :
    IsMonodromyRepresentation 𝓘(ℝ, ℝ) (FreeAlgebra.gradedPart ℂ (Fin 2)) θ
      (fun _ => FreeAlgebra.gradedι ℂ 0) x₀ ρ ↔ ρ = fun _ => 1 := by
  refine isMonodromyRepresentation_exact_iff (f := fun t : ℝ => (t : ℂ)) _ θ fun t => ?_
  rw [hθ t]
  exact hasMFDerivAt_iff_hasFDerivAt.2 Complex.ofRealCLM.hasFDerivAt

/-- The equation `dF = (dt a) · F` on the real line is an instance: the form `dt` is closed, and
the trivial map is the monodromy representation. -/
theorem exists_isMonodromyRepresentation_line (x₀ : ℝ) :
    ∃ θ : Fin 1 → {η : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℝ) η},
      (∀ t, (θ 0).1 t = Complex.ofRealCLM) ∧
      IsMonodromyRepresentation 𝓘(ℝ, ℝ) (FreeAlgebra.gradedPart ℂ (Fin 2)) θ
        (fun _ => FreeAlgebra.gradedι ℂ 0) x₀ fun _ => 1 :=
  ⟨fun _ => ⟨_, isClosedOneForm_ofRealCLM⟩, fun _ => rfl,
    (isMonodromyRepresentation_line_iff _ (fun _ => rfl) x₀ _).2 rfl⟩

/-- In the completion of the free algebra, `-1` is not `1`. -/
theorem neg_one_ne_one :
    (-1 : (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))ˣ) ≠ 1 := by
  intro h
  have h1 := congrArg (fun u : (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))ˣ =>
    component (FreeAlgebra.gradedPart ℂ (Fin 2)) 0 (u : GradedCompletion _)) h
  simp only [Units.val_neg, Units.val_one, map_neg, component_zero_one] at h1
  have h2 : (2 : ℂ) • (1 : FreeAlgebra ℂ (Fin 2)) = 0 := by
    rw [two_smul]
    exact (eq_neg_iff_add_eq_zero.1 h1.symm)
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact two_ne_zero h3
  · exact one_ne_zero h3

/-- On the real line, the constant map `-1` is not the monodromy representation of the equation
`dF = (dt a) · F`. -/
theorem not_isMonodromyRepresentation_line_neg_one
    (θ : Fin 1 → {η : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℝ) η})
    (hθ : ∀ t, (θ 0).1 t = Complex.ofRealCLM) (x₀ : ℝ) :
    ¬ IsMonodromyRepresentation 𝓘(ℝ, ℝ) (FreeAlgebra.gradedPart ℂ (Fin 2)) θ
      (fun _ => FreeAlgebra.gradedι ℂ 0) x₀
      fun _ => (-1 : (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))ˣ) := by
  intro h
  have h1 := (isMonodromyRepresentation_line_iff θ hθ x₀ _).1 h
  exact neg_one_ne_one (congrFun h1 1)

end Line

/-! ### Open subsets of the plane without the origin -/

section Plane

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {U : TopologicalSpace.Opens ℂ}
  {θ : Fin 1 → {η : (z : U) → TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℂ) η}}
  {x₀ : U} {ρ : FundamentalGroup U x₀ → (GradedCompletion 𝒜)ˣ}

/-- On an open subset of the plane without the origin, for the form `dz / z` and an element `a`
of degree one: along a path `γ` with a continuous lift `Γ` through the exponential, the function
`exp (Γ a) K` is a continuation of solutions of `dF = (dz / z) a · F`. -/
theorem isContinuation_exp_smul_of_exp_eq (hU : ∀ z : U, (z : ℂ) ≠ 0)
    (hθ : ∀ z, (θ 0).1 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) (a : 𝒜 1) {x y : U}
    (γ : Path x y) {Γ : unitInterval → ℂ} (hΓ : Continuous Γ)
    (hexp : ∀ t, Complex.exp (Γ t) = γ t) (K : GradedCompletion 𝒜) :
    IsContinuation 𝓘(ℝ, ℂ) 𝒜 θ (fun _ => a) γ fun t => exp (Γ t • ofHomogeneous 𝒜 1 a) * K :=
  fun t => exists_hasMFDerivAt_of_exp_eq U hU a (η := fun j z => (θ j).1 z) hθ γ hΓ hexp K t

/-- The monodromy of `dF = (dz / z) a · F` on an open subset of the plane without the origin:
the class of a loop `γ` with the continuous lift `Γ` through the exponential is sent to
`exp ((Γ 1 - Γ 0) a)`. The difference `Γ 1 - Γ 0` is `2 π i` times the number of turns of the
loop around the origin. -/
theorem isMonodromyRepresentation_apply_of_exp_eq (hU : ∀ z : U, (z : ℂ) ≠ 0)
    (hθ : ∀ z, (θ 0).1 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) (a : 𝒜 1)
    (h : IsMonodromyRepresentation 𝓘(ℝ, ℂ) 𝒜 θ (fun _ => a) x₀ ρ) (γ : Path x₀ x₀)
    {Γ : unitInterval → ℂ} (hΓ : Continuous Γ) (hexp : ∀ t, Complex.exp (Γ t) = γ t) :
    (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : GradedCompletion 𝒜) =
      exp ((Γ 1 - Γ 0) • ofHomogeneous 𝒜 1 a) := by
  have hK := isContinuation_exp_smul_of_exp_eq hU hθ a γ hΓ hexp
    (exp (-Γ 0 • ofHomogeneous 𝒜 1 a))
  have h1 := isMonodromyRepresentation_continuation_one h hK
  simp only [← exp_add_smul_ofHomogeneous_one] at h1
  rw [add_neg_cancel, zero_smul, exp_zero, mul_one] at h1
  rw [← h1, sub_eq_add_neg]

/-- On every open subset of the plane without the origin, the equation `dF = (dz / z) a · F` has
a monodromy representation, at every base point. -/
theorem exists_isMonodromyRepresentation_of_ne_zero (hU : ∀ z : U, (z : ℂ) ≠ 0)
    (hθ : ∀ z, (θ 0).1 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) (a : 𝒜 1) (x₀ : U) :
    ∃ ρ : FundamentalGroup U x₀ → (GradedCompletion 𝒜)ˣ,
      IsMonodromyRepresentation 𝓘(ℝ, ℂ) 𝒜 θ (fun _ => a) x₀ ρ := by
  obtain ⟨w, hw⟩ := exists_forall_path_exists_exp_eq U hU x₀
  refine ⟨fun g => (isUnit_exp_smul_ofHomogeneous_one a (w g)).unit, fun γ => ?_⟩
  obtain ⟨Γ, hΓ, hexp, h1⟩ := hw γ
  refine ⟨_, isContinuation_exp_smul_of_exp_eq hU hθ a γ hΓ hexp
    (exp (-Γ 0 • ofHomogeneous 𝒜 1 a)), ?_, ?_⟩
  · rw [← exp_add_smul_ofHomogeneous_one, add_neg_cancel, zero_smul, exp_zero]
  · rw [IsUnit.unit_spec, ← h1, ← exp_add_smul_ofHomogeneous_one, sub_eq_add_neg]

end Plane

/-! ### The plane without the origin -/

section PuncturedPlane

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {θ : Fin 1 → {η : (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) →
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℂ) η}}
  {x₀ : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)}
  {ρ : FundamentalGroup (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) x₀ →
    (GradedCompletion 𝒜)ˣ}

/-- The monodromy around the origin. On the plane without the origin, the monodromy
representation of `dF = (dz / z) a · F` sends the class of the loop `t ↦ x₀ exp (2 π i t)`, once
around the origin in the positive sense, to `exp (2 π i a)`. -/
theorem isMonodromyRepresentation_circle
    (hθ : ∀ z, (θ 0).1 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) (a : 𝒜 1)
    (h : IsMonodromyRepresentation 𝓘(ℝ, ℂ) 𝒜 θ (fun _ => a) x₀ ρ) (γ : Path x₀ x₀)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) = x₀ * Complex.exp (2 * Real.pi * Complex.I * t)) :
    (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : GradedCompletion 𝒜) =
      exp ((2 * Real.pi * Complex.I) • ofHomogeneous 𝒜 1 a) := by
  have hx₀ : (x₀ : ℂ) ≠ 0 := x₀.2
  have h1 := isMonodromyRepresentation_apply_of_exp_eq (fun z => z.2) hθ a h γ
    (Γ := fun t : unitInterval => Complex.log x₀ + 2 * Real.pi * Complex.I * t)
    (by fun_prop) (fun t => by rw [Complex.exp_add, Complex.exp_log hx₀, hγ t])
  rw [h1]
  congr 2
  simp

/-- The monodromy of the loop once around the origin in the negative sense is
`exp (-2 π i a)`. -/
theorem isMonodromyRepresentation_circle_symm
    (hθ : ∀ z, (θ 0).1 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) (a : 𝒜 1)
    (h : IsMonodromyRepresentation 𝓘(ℝ, ℂ) 𝒜 θ (fun _ => a) x₀ ρ) (γ : Path x₀ x₀)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) = x₀ * Complex.exp (2 * Real.pi * Complex.I * t)) :
    (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm)) : GradedCompletion 𝒜) =
      exp (-(2 * Real.pi * Complex.I) • ofHomogeneous 𝒜 1 a) := by
  have hx₀ : (x₀ : ℂ) ≠ 0 := x₀.2
  have h1 := isMonodromyRepresentation_apply_of_exp_eq (fun z => z.2) hθ a h γ.symm
    (Γ := fun t : unitInterval => Complex.log x₀ + 2 * Real.pi * Complex.I * (1 - t))
    (by fun_prop) (fun t => by
      rw [Complex.exp_add, Complex.exp_log hx₀, Path.symm_apply, Function.comp_apply, hγ,
        unitInterval.coe_symm_eq, Complex.ofReal_sub, Complex.ofReal_one])
  rw [h1]
  congr 2
  simp

/-- The equation `dF = (dz / z) a · F` on the plane without the origin is an instance: the form
`dz / z` is closed, the equation has a monodromy representation at every base point, and it
sends the class of the loop once around the origin to `exp (2 π i a)`. -/
theorem exists_isMonodromyRepresentation_puncturedPlane (a : 𝒜 1)
    (x₀ : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) :
    ∃ (θ : Fin 1 → {η : (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) →
        TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℂ) η}) (γ : Path x₀ x₀)
      (ρ : FundamentalGroup (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) x₀ →
        (GradedCompletion 𝒜)ˣ),
      (∀ z, (θ 0).1 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) ∧
      (∀ t : unitInterval, (γ t : ℂ) = x₀ * Complex.exp (2 * Real.pi * Complex.I * t)) ∧
      IsMonodromyRepresentation 𝓘(ℝ, ℂ) 𝒜 θ (fun _ => a) x₀ ρ ∧
      (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : GradedCompletion 𝒜) =
        exp ((2 * Real.pi * Complex.I) • ofHomogeneous 𝒜 1 a) := by
  obtain ⟨γ, hγ⟩ := exists_path_mul_exp x₀
  obtain ⟨ρ, hρ⟩ := exists_isMonodromyRepresentation_of_ne_zero
    (θ := fun _ => ⟨_, isClosedOneForm_mul_inv _ fun z => z.2⟩) (𝒜 := 𝒜) (fun z => z.2)
    (fun _ => rfl) a x₀
  exact ⟨_, γ, ρ, fun _ => rfl, hγ, hρ, isMonodromyRepresentation_circle (fun _ => rfl) a hρ γ hγ⟩

/-- For a nonzero element `a`, the trivial map is not the monodromy representation of the
equation `dF = (dz / z) a · F` on the plane without the origin. -/
theorem not_isMonodromyRepresentation_one_of_ne_zero
    (hθ : ∀ z, (θ 0).1 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) {a : 𝒜 1}
    (ha : (a : A) ≠ 0) :
    ¬ IsMonodromyRepresentation 𝓘(ℝ, ℂ) 𝒜 θ (fun _ => a) x₀ fun _ => 1 := by
  intro h
  obtain ⟨γ, hγ⟩ := exists_path_mul_exp x₀
  have h1 := isMonodromyRepresentation_circle hθ a h γ hγ
  exact exp_two_pi_I_smul_ofHomogeneous_one_ne_one ha h1.symm

end PuncturedPlane

/-! ### The plane without the origin and the free algebra on two variables -/

section FreeAlgebra

/-- On the plane without the origin, with the free algebra on two variables `a` and `b`: the
monodromy representation of `dF = (dz / z) a · F` sends the class of the loop
`t ↦ x₀ exp (2 π i t)` to `exp (2 π i a)`. -/
theorem isMonodromyRepresentation_circle_freeAlgebra
    (θ : Fin 1 → {η : (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) →
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℂ) η})
    (hθ : ∀ z, (θ 0).1 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹)
    (x₀ : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ))
    (ρ : FundamentalGroup (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) x₀ →
      (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))ˣ)
    (h : IsMonodromyRepresentation 𝓘(ℝ, ℂ) (FreeAlgebra.gradedPart ℂ (Fin 2)) θ
      (fun _ => FreeAlgebra.gradedι ℂ 0) x₀ ρ) (γ : Path x₀ x₀)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) = x₀ * Complex.exp (2 * Real.pi * Complex.I * t)) :
    (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :
        GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) =
      exp ((2 * Real.pi * Complex.I) •
        ofHomogeneous (FreeAlgebra.gradedPart ℂ (Fin 2)) 1 (FreeAlgebra.gradedι ℂ 0)) :=
  isMonodromyRepresentation_circle hθ _ h γ hγ

/-- On the plane without the origin, with the free algebra on two variables `a` and `b`: the
equation `dF = (dz / z) a · F` has a monodromy representation, whose value at the class of the
loop `t ↦ x₀ exp (2 π i t)` is `exp (2 π i a)`, which is not `1`. -/
theorem exists_isMonodromyRepresentation_circle_freeAlgebra
    (θ : Fin 1 → {η : (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) →
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℂ) η})
    (hθ : ∀ z, (θ 0).1 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹)
    (x₀ : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) (γ : Path x₀ x₀)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) = x₀ * Complex.exp (2 * Real.pi * Complex.I * t)) :
    ∃ ρ : FundamentalGroup (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) x₀ →
        (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))ˣ,
      IsMonodromyRepresentation 𝓘(ℝ, ℂ) (FreeAlgebra.gradedPart ℂ (Fin 2)) θ
        (fun _ => FreeAlgebra.gradedι ℂ 0) x₀ ρ ∧
      (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :
          GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) =
        exp ((2 * Real.pi * Complex.I) •
          ofHomogeneous (FreeAlgebra.gradedPart ℂ (Fin 2)) 1 (FreeAlgebra.gradedι ℂ 0)) ∧
      ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ≠ 1 := by
  obtain ⟨ρ, hρ⟩ := exists_isMonodromyRepresentation_of_ne_zero
    (𝒜 := FreeAlgebra.gradedPart ℂ (Fin 2)) (fun z => z.2) hθ (FreeAlgebra.gradedι ℂ 0) x₀
  have h1 := isMonodromyRepresentation_circle hθ _ hρ γ hγ
  refine ⟨ρ, hρ, h1, fun h2 => ?_⟩
  rw [h2, Units.val_one] at h1
  exact exp_two_pi_I_smul_ofHomogeneous_one_ne_one (FreeAlgebra.ι_ne_zero (0 : Fin 2)) h1.symm

/-- On the plane without the origin, with the free algebra on two variables `a` and `b`: the
trivial map is not the monodromy representation of `dF = (dz / z) a · F`. -/
theorem not_isMonodromyRepresentation_one_freeAlgebra
    (θ : Fin 1 → {η : (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) →
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℂ) η})
    (hθ : ∀ z, (θ 0).1 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹)
    (x₀ : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) :
    ¬ IsMonodromyRepresentation 𝓘(ℝ, ℂ) (FreeAlgebra.gradedPart ℂ (Fin 2)) θ
      (fun _ => FreeAlgebra.gradedι ℂ 0) x₀ fun _ => 1 :=
  not_isMonodromyRepresentation_one_of_ne_zero hθ (FreeAlgebra.ι_ne_zero (0 : Fin 2))

/-- On the plane without the origin, with the free algebra on two variables `a` and `b`: the
continuation along a loop of any local solution of `dF = (dz / z) a · F` comes back multiplied
on the left by the value of the monodromy representation at the class of the loop. -/
theorem isMonodromyRepresentation_continuation_one_freeAlgebra
    (θ : Fin 1 → {η : (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) →
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℂ) η})
    (x₀ : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ))
    (ρ : FundamentalGroup (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) x₀ →
      (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))ˣ)
    (h : IsMonodromyRepresentation 𝓘(ℝ, ℂ) (FreeAlgebra.gradedPart ℂ (Fin 2)) θ
      (fun _ => FreeAlgebra.gradedι ℂ 0) x₀ ρ) (γ : Path x₀ x₀)
    (J : unitInterval → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))
    (hJ : IsContinuation 𝓘(ℝ, ℂ) (FreeAlgebra.gradedPart ℂ (Fin 2)) θ
      (fun _ => FreeAlgebra.gradedι ℂ 0) γ J) :
    J 1 = (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :
      GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) * J 0 :=
  isMonodromyRepresentation_continuation_one h hJ

end FreeAlgebra

/-! ### The plane: an equation that is not flat -/

section NonFlat

/-- On the plane, with the free algebra on two variables `a` and `b`: the equation
`dF = (dx a + dy b) · F`, for which `ω ∧ ω = dx ∧ dy (a b - b a)` is not zero, has no monodromy
representation. No solution near a point has the value `1` there, so the constant loop has no
continuation that starts with `1`. -/
theorem not_isMonodromyRepresentation_plane_freeAlgebra
    (θ : Fin 2 → {η : (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℂ) η})
    (hθ₀ : ∀ z, (θ 0).1 z = Complex.ofRealCLM.comp Complex.reCLM)
    (hθ₁ : ∀ z, (θ 1).1 z = Complex.ofRealCLM.comp Complex.imCLM) (x₀ : ℂ)
    (ρ : FundamentalGroup ℂ x₀ → (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))ˣ) :
    ¬ IsMonodromyRepresentation 𝓘(ℝ, ℂ) (FreeAlgebra.gradedPart ℂ (Fin 2)) θ
      (fun j => FreeAlgebra.gradedι ℂ j) x₀ ρ := by
  intro h
  obtain ⟨J, hJ, hJ0, -⟩ := h (Path.refl x₀)
  obtain ⟨U, F, hF, hxU, hev⟩ := hJ 0
  have hF1 : F x₀ = 1 := by
    rw [← hJ0]
    exact hev.self_of_nhds.symm
  exact not_hasMFDerivAt_re_im_freeAlgebra hF.1 hxU (η := fun j => (θ j).1) hθ₀ hθ₁ hF1 hF.2

/-- The forms `dx` and `dy` on the plane are closed, and with them the equation
`dF = (dx a + dy b) · F` for the free algebra on two variables `a` and `b` has no monodromy
representation at any point. -/
theorem exists_forall_not_isMonodromyRepresentation_plane_freeAlgebra (x₀ : ℂ) :
    ∃ θ : Fin 2 → {η : (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ // IsClosedOneForm 𝓘(ℝ, ℂ) η},
      (∀ z, (θ 0).1 z = Complex.ofRealCLM.comp Complex.reCLM) ∧
      (∀ z, (θ 1).1 z = Complex.ofRealCLM.comp Complex.imCLM) ∧
      ∀ ρ : FundamentalGroup ℂ x₀ → (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))ˣ,
        ¬ IsMonodromyRepresentation 𝓘(ℝ, ℂ) (FreeAlgebra.gradedPart ℂ (Fin 2)) θ
          (fun j => FreeAlgebra.gradedι ℂ j) x₀ ρ :=
  ⟨![⟨_, isClosedOneForm_const_plane (Complex.ofRealCLM.comp Complex.reCLM)⟩,
      ⟨_, isClosedOneForm_const_plane (Complex.ofRealCLM.comp Complex.imCLM)⟩],
    fun _ => rfl, fun _ => rfl,
    fun ρ => not_isMonodromyRepresentation_plane_freeAlgebra _ (fun _ => rfl) (fun _ => rfl) x₀ ρ⟩

end NonFlat

end MonodromySanity

end GradedCompletion
