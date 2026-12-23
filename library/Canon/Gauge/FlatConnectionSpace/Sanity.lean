import Canon.Gauge.FlatConnectionSpace
import Canon.Geometry.Manifold.ChernSimons.Connection.Sanity

/-!
# Tests for the space of flat connections and its formal tangent spaces

Tests for `PrincipalBundle.flatConnections`, the set `ℱ` of the flat connections of a smooth
principal bundle inside the affine space `𝒜` of its connections, and for
`PrincipalBundle.flatTangentSpace`, the formal tangent space `T_Θ ℱ` of the translations `η` of
`𝒜` with `d_Θ η = 0`.

For every smooth principal bundle:

* `flatConnections_subset_connections`, `flatTangentSpace_subset_direction`: `ℱ ⊂ 𝒜` and
  `T_Θ ℱ ⊂ T_Θ 𝒜`.
* `differentiableWithinAt_formInChart_of_mem_flatConnections`,
  `differentiableWithinAt_formInChart_of_mem_flatTangentSpace`: the chart expressions of the
  elements of `ℱ` and of `T_Θ ℱ` are differentiable, so that no default value of the exterior
  derivative is reached in the two definitions.
* `pullback_mem_flatConnections`: the gauge transformations preserve `ℱ`.
* `curvatureForm_add_smul`, `hasDerivAt_curvatureForm_add_smul`: for a connection `Θ` and a
  translation `η`, the curvature of `Θ + t η` is `Ω(Θ) + t d_Θ η + t² ½[η ∧ η]`, so that `d_Θ` is
  the linearisation of the curvature at `Θ`.
* `mem_flatTangentSpace_iff_hasDerivAt`: `T_Θ ℱ` is the kernel of the linearisation of the
  curvature at `Θ`; `mem_flatTangentSpace_of_forall_add_smul_mem`: it contains the directions of
  the lines through `Θ` that lie in `ℱ`.
* `covariantExtDerivOneForm_add_right`, `covariantExtDerivOneForm_smul_right`,
  `exists_submodule_eq_flatTangentSpace`: `d_Θ` is linear and `T_Θ ℱ` is a linear subspace of the
  space of translations of `𝒜`.

On the trivial bundle `B × Rˣ` of the units of a complete normed algebra `R` over a normed space
`B`, where the connections are the forms `unitsForm A` of the smooth potentials `A` on the base
and the translations are the forms `unitsForm η - unitsForm 0`, which are `(u, w) ↦ a⁻¹ (η b u) a`
at `(b, a)`:

* `covariantExtDerivOneForm_unitsForm`: `d_Θ η̃ = a⁻¹ (dη + A ∧ η + η ∧ A) a`.
* `unitsForm_mem_flatConnections_iff`, `mem_flatConnections_trivialUnits_iff`: `ℱ` consists of
  the forms `unitsForm A` with `dA + A ∧ A = 0`; `unitsForm_zero_mem_flatConnections`: the product
  connection is flat; `unitsForm_const_mem_flatConnections_iff`: a constant potential gives a flat
  connection iff its values commute.
* `unitsForm_sub_mem_flatTangentSpace_iff`, `mem_flatTangentSpace_trivialUnits_iff`: `T_Θ ℱ`
  consists of the translations of the smooth `η` with `dη + A ∧ η + η ∧ A = 0`;
  `unitsForm_const_sub_mem_flatTangentSpace_iff`: the case of constant `A` and `η`.
* `flatConnections_line`: over the line every connection is flat.
* `unitsForm_fst_smul_snd_notMem_flatConnections`, `unitsForm_quaternion_notMem_flatConnections`,
  `zero_notMem_flatConnections`: the connection of `x dy` for `ℝˣ`, the connection of the closed
  form `i dx + j dy` for the non-zero quaternions and the zero form are not in `ℱ`;
  `unitsForm_snd_smul_fst_add_mem_flatConnections`,
  `unitsForm_zero_quaternion_mem_flatConnections`: the connection of `y dx + x dy` and the
  product connection for the non-zero quaternions are.
* `unitsForm_sub_mem_flatTangentSpace_quaternion`,
  `unitsForm_sub_notMem_flatTangentSpace_quaternion`,
  `unitsForm_fst_smul_snd_sub_notMem_flatTangentSpace`,
  `unitsForm_zero_notMem_flatTangentSpace`: the translation of `j (dx + dy)` lies in the formal
  tangent space at the connection of `i (dx + dy)`; the translation of the closed form `j dy`
  does not lie in the one at the connection of `i dx`, nor that of `x dy` in the one at the
  product connection; the product connection, which is not a translation, lies in none.
-/

namespace PrincipalBundle.FlatConnectionSpaceSanity

open scoped Manifold ContDiff Topology Quaternion
open Set Bundle MulOpposite LieGroup
open PrincipalBundle.ConnectionSanity LieGroup.CurvatureFormSanity

universe u

section General

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'}

/-- The flat connections are connections: `ℱ ⊂ 𝒜`. -/
theorem flatConnections_subset_connections :
    P.flatConnections I I' hP ⊆ P.connections I I' hP :=
  fun _ h ↦ h.1

/-- The formal tangent space of `ℱ` lies in the space of translations of `𝒜`, the tangent space
of `𝒜`. -/
theorem flatTangentSpace_subset_direction
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    P.flatTangentSpace I I' hP Θ ⊆ (P.connections I I' hP).direction :=
  fun _ h ↦ h.1

/-- No default value is reached in the curvature of a flat connection: the expression of a flat
connection in the preferred chart at a point is differentiable at that point, so that the `dΘ` of
its curvature there is the exterior derivative. -/
theorem differentiableWithinAt_formInChart_of_mem_flatConnections
    {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Θ ∈ P.flatConnections I I' hP) (p : P.E) :
    DifferentiableWithinAt ℝ (formInChart I I' Θ p) (range I') (extChartAt I' p p) :=
  differentiableWithinAt_formInChart_of_mem_connections hΘ.1 p

/-- No default value is reached in `d_Θ η` for `η` in a formal tangent space of `ℱ`: the
expression of `η` in the preferred chart at a point is differentiable at that point. -/
theorem differentiableWithinAt_formInChart_of_mem_flatTangentSpace
    {Θ η : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hη : η ∈ P.flatTangentSpace I I' hP Θ) (p : P.E) :
    DifferentiableWithinAt ℝ (formInChart I I' η p) (range I') (extChartAt I' p p) :=
  differentiableWithinAt_formInChart_of_mem_direction hη.1 p

/-- The gauge transformations preserve the space of flat connections: the pullback of a flat
connection by a gauge transformation is a flat connection. -/
theorem pullback_mem_flatConnections {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Θ ∈ P.flatConnections I I' hP) (φ : P.GaugeTransformation I') :
    φ.pullback I Θ ∈ P.flatConnections I I' hP :=
  ⟨pullback_mem_connections hΘ.1 φ, fun p v w ↦
    (curvatureForm_gaugeTransformation_pullback hΘ.1 φ p v w).trans (hΘ.2 _ _ _)⟩

omit [LieGroup I ∞ G] [IsManifold I' ∞ P.E] in
/-- The covariant exterior derivative `d_Θ η` is additive in `η`, at a point in whose preferred
chart the two forms are differentiable. -/
theorem covariantExtDerivOneForm_add_right [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G]
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G)
    {η₁ η₂ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G} {p : P.E}
    (h₁ : DifferentiableWithinAt ℝ (formInChart I I' η₁ p) (range I') (extChartAt I' p p))
    (h₂ : DifferentiableWithinAt ℝ (formInChart I I' η₂ p) (range I') (extChartAt I' p p))
    (v w : TangentSpace I' p) :
    covariantExtDerivOneForm I I' Θ (η₁ + η₂) p v w =
      covariantExtDerivOneForm I I' Θ η₁ p v w + covariantExtDerivOneForm I I' Θ η₂ p v w := by
  have hu : UniqueDiffWithinAt ℝ (range I') (extChartAt I' p p) :=
    I'.uniqueDiffOn _ (mem_range_self _)
  have h3 : @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I I' (η₁ + η₂) p) (range I')
      (extChartAt I' p p) ![v, w]) =
      @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I I' η₁ p) (range I')
        (extChartAt I' p p) ![v, w]) +
      @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I I' η₂ p) (range I')
        (extChartAt I' p p) ![v, w]) := by
    rw [formInChart_add, extDerivWithin_add hu h₁ h₂]
    rfl
  have e1 : (η₁ + η₂) p v = η₁ p v + η₂ p v := rfl
  have e2 : (η₁ + η₂) p w = η₁ p w + η₂ p w := rfl
  unfold covariantExtDerivOneForm
  rw [h3, e1, e2, lie_add, lie_add]
  abel

omit [LieGroup I ∞ G] [IsManifold I' ∞ P.E] in
/-- The covariant exterior derivative `d_Θ η` is homogeneous in `η`. -/
theorem covariantExtDerivOneForm_smul_right [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G]
    (Θ η : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (c : ℝ) (p : P.E)
    (v w : TangentSpace I' p) :
    covariantExtDerivOneForm I I' Θ (c • η) p v w =
      c • covariantExtDerivOneForm I I' Θ η p v w := by
  have hu : UniqueDiffWithinAt ℝ (range I') (extChartAt I' p p) :=
    I'.uniqueDiffOn _ (mem_range_self _)
  have h3 : @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I I' (c • η) p) (range I')
      (extChartAt I' p p) ![v, w]) =
      c • @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I I' η p) (range I')
        (extChartAt I' p p) ![v, w]) := by
    rw [formInChart_smul, extDerivWithin_smul c _ hu]
    rfl
  have e1 : (c • η) p v = c • η p v := rfl
  have e2 : (c • η) p w = c • η p w := rfl
  unfold covariantExtDerivOneForm
  rw [h3, e1, e2, lie_smul, lie_smul, smul_add, smul_sub]

variable [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G]
  {Θ η : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}

/-- The curvature along a line of connections.  For a connection `Θ` and a translation `η` of the
space of connections, the curvature of `Θ + t η` is `Ω(Θ) + t d_Θ η + t² ½[η ∧ η]`. -/
theorem curvatureForm_add_smul (hΘ : Θ ∈ P.connections I I' hP)
    (hη : η ∈ (P.connections I I' hP).direction) (t : ℝ) (p : P.E) (v w : TangentSpace I' p) :
    curvatureForm I I' (Θ + t • η) p v w =
      curvatureForm I I' Θ p v w + t • covariantExtDerivOneForm I I' Θ η p v w +
        (t * t) • ⁅η p v, η p w⁆ := by
  have hu : UniqueDiffWithinAt ℝ (range I') (extChartAt I' p p) :=
    I'.uniqueDiffOn _ (mem_range_self _)
  have h1 : extDerivWithin (formInChart I I' (Θ + t • η) p) (range I') (extChartAt I' p p) =
      extDerivWithin (formInChart I I' Θ p) (range I') (extChartAt I' p p) +
        t • extDerivWithin (formInChart I I' η p) (range I') (extChartAt I' p p) := by
    rw [formInChart_add, formInChart_smul, extDerivWithin_add hu
      (differentiableWithinAt_formInChart_of_mem_connections hΘ p)
      ((differentiableWithinAt_formInChart_of_mem_direction hη p).const_smul t),
      extDerivWithin_smul t _ hu]
  have h2 : ⁅(Θ + t • η) p v, (Θ + t • η) p w⁆ =
      ⁅Θ p v, Θ p w⁆ + t • (⁅Θ p v, η p w⁆ - ⁅Θ p w, η p v⁆) + (t * t) • ⁅η p v, η p w⁆ := by
    have e1 : (Θ + t • η) p v = Θ p v + t • η p v := rfl
    have e2 : (Θ + t • η) p w = Θ p w + t • η p w := rfl
    rw [e1, e2, add_lie, lie_add, lie_add, smul_lie, smul_lie, lie_smul, lie_smul, smul_smul,
      ← lie_skew (Θ p w) (η p v), smul_sub, smul_neg]
    abel
  have h3 : @id (GroupLieAlgebra I G) ((extDerivWithin (formInChart I I' Θ p) (range I')
      (extChartAt I' p p) + t • extDerivWithin (formInChart I I' η p) (range I')
      (extChartAt I' p p)) ![v, w]) =
      @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I I' Θ p) (range I')
        (extChartAt I' p p) ![v, w]) +
      t • @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I I' η p) (range I')
        (extChartAt I' p p) ![v, w]) := rfl
  unfold curvatureForm covariantExtDerivOneForm
  rw [h1, h2, h3, smul_add]
  abel

/-- The covariant exterior derivative is the linearisation of the curvature.  For a connection
`Θ` and a translation `η` of the space of connections, the derivative at `t = 0` of the curvature
of `Θ + t η` is `d_Θ η`. -/
theorem hasDerivAt_curvatureForm_add_smul (hΘ : Θ ∈ P.connections I I' hP)
    (hη : η ∈ (P.connections I I' hP).direction) (p : P.E) (v w : TangentSpace I' p) :
    HasDerivAt (fun t : ℝ ↦ @id E (curvatureForm I I' (Θ + t • η) p v w))
      (@id E (covariantExtDerivOneForm I I' Θ η p v w)) 0 := by
  have e : (fun t : ℝ ↦ @id E (curvatureForm I I' (Θ + t • η) p v w)) =
      fun t : ℝ ↦ @id E (curvatureForm I I' Θ p v w) +
        t • @id E (covariantExtDerivOneForm I I' Θ η p v w) +
          (t * t) • @id E (⁅η p v, η p w⁆ : GroupLieAlgebra I G) :=
    funext fun t ↦ curvatureForm_add_smul hΘ hη t p v w
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ ↦ t • @id E (covariantExtDerivOneForm I I' Θ η p v w))
      (@id E (covariantExtDerivOneForm I I' Θ η p v w)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (@id E (covariantExtDerivOneForm I I' Θ η p v w))
  have h2 : HasDerivAt (fun t : ℝ ↦ (t * t) • @id E (⁅η p v, η p w⁆ : GroupLieAlgebra I G))
      0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const
      (@id E (⁅η p v, η p w⁆ : GroupLieAlgebra I G))
  have h3 := ((hasDerivAt_const (0 : ℝ) (@id E (curvatureForm I I' Θ p v w))).add h1).add h2
  rw [zero_add, add_zero] at h3
  exact h3

/-- The formal tangent space of `ℱ` at a connection `Θ` is the kernel of the linearisation at `Θ`
of the curvature: a translation `η` of the space of connections lies in it iff the curvature of
`Θ + t η` has derivative zero at `t = 0`, at every point and on every pair of tangent vectors. -/
theorem mem_flatTangentSpace_iff_hasDerivAt (hΘ : Θ ∈ P.connections I I' hP)
    (η : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    η ∈ P.flatTangentSpace I I' hP Θ ↔ η ∈ (P.connections I I' hP).direction ∧
      ∀ (p : P.E) (v w : TangentSpace I' p),
        HasDerivAt (fun t : ℝ ↦ @id E (curvatureForm I I' (Θ + t • η) p v w)) 0 0 := by
  constructor
  · intro h
    refine ⟨h.1, fun p v w ↦ ?_⟩
    have h1 := hasDerivAt_curvatureForm_add_smul hΘ h.1 p v w
    rw [h.2 p v w] at h1
    exact h1
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p v w ↦ (hasDerivAt_curvatureForm_add_smul hΘ h1 p v w).unique (h2 p v w)⟩

/-- The direction of a line of flat connections through `Θ` lies in the formal tangent space of
`ℱ` at `Θ`. -/
theorem mem_flatTangentSpace_of_forall_add_smul_mem
    (h : ∀ t : ℝ, Θ + t • η ∈ P.flatConnections I I' hP) :
    η ∈ P.flatTangentSpace I I' hP Θ := by
  have h0 : Θ ∈ P.connections I I' hP := by
    have h1 := (h 0).1
    rwa [zero_smul, add_zero] at h1
  have hη : η ∈ (P.connections I I' hP).direction := by
    have h1 := AffineSubspace.vsub_mem_direction (h 1).1 h0
    rwa [one_smul, vsub_eq_sub, add_sub_cancel_left] at h1
  refine (mem_flatTangentSpace_iff_hasDerivAt h0 η).2 ⟨hη, fun p v w ↦ ?_⟩
  have e : (fun t : ℝ ↦ @id E (curvatureForm I I' (Θ + t • η) p v w)) = fun _ ↦ (0 : E) :=
    funext fun t ↦ (h t).2 p v w
  rw [e]
  exact hasDerivAt_const 0 0

/-- The formal tangent space of `ℱ` at `Θ` is a linear subspace of the space of translations of
the space of connections. -/
theorem exists_submodule_eq_flatTangentSpace
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    ∃ W : Submodule ℝ (∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G),
      W ≤ (P.connections I I' hP).direction ∧
        (W : Set (∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G)) =
          P.flatTangentSpace I I' hP Θ :=
  ⟨{ carrier := P.flatTangentSpace I I' hP Θ
     add_mem' := fun {η₁ η₂} h₁ h₂ ↦ ⟨Submodule.add_mem _ h₁.1 h₂.1, fun p v w ↦ by
       rw [covariantExtDerivOneForm_add_right Θ
         (differentiableWithinAt_formInChart_of_mem_direction h₁.1 p)
         (differentiableWithinAt_formInChart_of_mem_direction h₂.1 p), h₁.2, h₂.2, add_zero]⟩
     zero_mem' := ⟨Submodule.zero_mem _, fun p v w ↦ by
       have h := covariantExtDerivOneForm_smul_right Θ 0 0 p v w
       rwa [zero_smul, zero_smul] at h⟩
     smul_mem' := fun c η h ↦ ⟨Submodule.smul_mem _ c h.1, fun p v w ↦ by
       rw [covariantExtDerivOneForm_smul_right, h.2, smul_zero]⟩ },
    fun _ h ↦ h.1, rfl⟩

end General

section TrivialUnits

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The covariant exterior derivative on the trivial bundle of units.  For the connection
`unitsForm A` of a potential `A` and the translation `(u, w) ↦ a⁻¹ (η b u) a` of a one-form `η` on
the base, the difference `unitsForm η - unitsForm 0`, the form `d_Θ η̃` is at `(b, a)` the
covariant exterior derivative `dη + A ∧ η + η ∧ A` on the base carried by `Ad a⁻¹`. -/
theorem covariantExtDerivOneForm_unitsForm (A : B → B →L[ℝ] R) {η : B → B →L[ℝ] R} {b : B}
    {η' : B →L[ℝ] B →L[ℝ] R} (hη : HasFDerivAt η η' b) (a : Rˣ) (v w : B × R) :
    @id R (covariantExtDerivOneForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
      (unitsForm η - unitsForm 0) ((b, a) : (trivial B Rˣ).E) v w) =
      ↑a⁻¹ * (η' v.1 w.1 - η' w.1 v.1 + (A b v.1 * η b w.1 - η b w.1 * A b v.1) -
        (A b w.1 * η b v.1 - η b v.1 * A b w.1)) * a := by
  have h1 : extDerivWithin (formInChart 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
      (unitsForm η - unitsForm 0) ((b, a) : (trivial B Rˣ).E)) (range (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
      (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ((b, a) : (trivial B Rˣ).E) (b, a)) ![v, w] =
      extDeriv (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
        (unitsFormChart η y - unitsFormChart 0 y)) (b, (a : R)) ![v, w] :=
    congrArg (fun ζ : (B × R) [⋀^Fin 2]→L[ℝ] R ↦ ζ ![v, w])
      (extDerivWithin_formInChart_unitsForm_sub η b a)
  have h2 : ∀ x y : B × R, @id R (⁅unitsForm A ((b, a) : (trivial B Rˣ).E) x,
      unitsForm η ((b, a) : (trivial B Rˣ).E) y - unitsForm 0 ((b, a) : (trivial B Rˣ).E) y⁆ :
        GroupLieAlgebra 𝓘(ℝ, R) Rˣ) =
      unitsFormChart A (b, (a : R)) x *
          (unitsFormChart η (b, (a : R)) - unitsFormChart 0 (b, (a : R))) y -
        (unitsFormChart η (b, (a : R)) - unitsFormChart 0 (b, (a : R))) y *
          unitsFormChart A (b, (a : R)) x := by
    intro x y
    rw [Units.lie_eq_mul_sub_mul, unitsFormChart_coe A (b, a), unitsFormChart_coe η (b, a),
      unitsFormChart_coe 0 (b, a)]
    rfl
  exact (congrArg₂ (fun x y : R ↦ x + y) h1
    (congrArg₂ (fun x y : R ↦ x - y) (h2 v w) (h2 w v))).trans
      (extDeriv_unitsFormChart_sub_add A hη a v w)

variable {hP : (trivial B Rˣ).IsSmooth 𝓘(ℝ, B) 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))}

/-- The connection `unitsForm A` of a potential `A` on the trivial bundle of units is flat iff `A`
is smooth with `dA + A ∧ A = 0`: for all vectors `u` and `u'` of the base,
`dA(u, u') + A u * A u' - A u' * A u = 0`. -/
theorem unitsForm_mem_flatConnections_iff (A : B → B →L[ℝ] R) :
    unitsForm A ∈ (trivial B Rˣ).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP ↔
      ContDiff ℝ ∞ A ∧ ∀ b u u' : B, fderiv ℝ A b u u' - fderiv ℝ A b u' u +
        (A b u * A b u' - A b u' * A b u) = 0 := by
  constructor
  · intro h
    have hA : ContDiff ℝ ∞ A := (isConnection_unitsForm_iff A).1 h.1
    refine ⟨hA, fun b u u' ↦ ?_⟩
    have h1 : (↑(1 : Rˣ)⁻¹ : R) * (fderiv ℝ A b u u' - fderiv ℝ A b u' u +
        (A b u * A b u' - A b u' * A b u)) * ↑(1 : Rˣ) = 0 :=
      (curvatureForm_unitsForm ((hA.differentiable (by simp)) b).hasFDerivAt 1
        ((u, 0) : B × R) (u', 0)).symm.trans
        (h.2 ((b, 1) : (trivial B Rˣ).E) ((u, 0) : B × R) (u', 0))
    simpa using h1
  · rintro ⟨hA, h⟩
    refine ⟨isConnection_unitsForm hA, fun p v w ↦ ?_⟩
    have h1 := curvatureForm_unitsForm
      ((hA.differentiable (by simp)) (p : B × Rˣ).1).hasFDerivAt (p : B × Rˣ).2 v w
    rw [h, mul_zero, zero_mul] at h1
    exact h1

/-- The flat connections of the trivial bundle of units are the forms `unitsForm A` of the smooth
potentials `A` on the base with `dA + A ∧ A = 0`. -/
theorem mem_flatConnections_trivialUnits_iff
    (Θ : ∀ p : (trivial B Rˣ).E,
      TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
    Θ ∈ (trivial B Rˣ).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP ↔
      ∃ A : B → B →L[ℝ] R, (ContDiff ℝ ∞ A ∧ ∀ b u u' : B, fderiv ℝ A b u u' - fderiv ℝ A b u' u +
        (A b u * A b u' - A b u' * A b u) = 0) ∧ Θ = unitsForm A := by
  constructor
  · intro h
    obtain ⟨A, -, rfl⟩ := (mem_connections_trivialUnits_iff Θ).1 h.1
    exact ⟨A, (unitsForm_mem_flatConnections_iff A).1 h, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact (unitsForm_mem_flatConnections_iff A).2 hA

/-- The product connection `(u, w) ↦ a⁻¹ w` of the trivial bundle of units is flat, so that the
space of flat connections of the trivial bundle is not empty. -/
theorem unitsForm_zero_mem_flatConnections :
    unitsForm (0 : B → B →L[ℝ] R) ∈
      (trivial B Rˣ).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP := by
  refine (unitsForm_mem_flatConnections_iff 0).2 ⟨contDiff_const, fun b u u' ↦ ?_⟩
  have h : fderiv ℝ (0 : B → B →L[ℝ] R) b = 0 := (hasFDerivAt_const (0 : B →L[ℝ] R) b).fderiv
  simp [h]

/-- The connection of a constant potential `L` is flat iff the values of `L` commute. -/
theorem unitsForm_const_mem_flatConnections_iff (L : B →L[ℝ] R) :
    unitsForm (fun _ : B ↦ L) ∈
      (trivial B Rˣ).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP ↔
      ∀ u u' : B, L u * L u' = L u' * L u := by
  rw [unitsForm_mem_flatConnections_iff]
  have h : ∀ b : B, fderiv ℝ (fun _ : B ↦ L) b = 0 := fun b ↦ (hasFDerivAt_const L b).fderiv
  constructor
  · rintro ⟨-, h1⟩ u u'
    have h2 := h1 0 u u'
    rw [h] at h2
    simpa [sub_eq_zero] using h2
  · intro h1
    refine ⟨contDiff_const, fun b u u' ↦ ?_⟩
    rw [h, h1 u u']
    simp

/-- The translation `(u, w) ↦ a⁻¹ (η b u) a` of a one-form `η` on the base lies in the space of
translations of the connections of the trivial bundle of units iff `η` is smooth. -/
theorem unitsForm_sub_mem_direction_iff (η : B → B →L[ℝ] R) :
    unitsForm η - unitsForm 0 ∈
      ((trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP).direction ↔
      ContDiff ℝ ∞ η := by
  rw [mem_direction_connections_trivialUnits_iff]
  constructor
  · rintro ⟨η₁, h₁, e⟩
    rw [unitsForm_injective (sub_left_injective e)]
    exact h₁
  · exact fun h ↦ ⟨η, h, rfl⟩

/-- The translation `(u, w) ↦ a⁻¹ (η b u) a` of a one-form `η` on the base lies in the formal
tangent space of the flat connections at `unitsForm A` iff `η` is smooth with
`d_A η = dη + A ∧ η + η ∧ A = 0`: for all vectors `u` and `u'` of the base,
`dη(u, u') + ⁅A u, η u'⁆ - ⁅A u', η u⁆ = 0`. -/
theorem unitsForm_sub_mem_flatTangentSpace_iff (A η : B → B →L[ℝ] R) :
    unitsForm η - unitsForm 0 ∈
      (trivial B Rˣ).flatTangentSpace 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP (unitsForm A) ↔
      ContDiff ℝ ∞ η ∧ ∀ b u u' : B, fderiv ℝ η b u u' - fderiv ℝ η b u' u +
        (A b u * η b u' - η b u' * A b u) - (A b u' * η b u - η b u * A b u') = 0 := by
  constructor
  · intro h
    have hη : ContDiff ℝ ∞ η := (unitsForm_sub_mem_direction_iff η).1 h.1
    refine ⟨hη, fun b u u' ↦ ?_⟩
    have h1 : (↑(1 : Rˣ)⁻¹ : R) * (fderiv ℝ η b u u' - fderiv ℝ η b u' u +
        (A b u * η b u' - η b u' * A b u) - (A b u' * η b u - η b u * A b u')) * ↑(1 : Rˣ) = 0 :=
      (covariantExtDerivOneForm_unitsForm A ((hη.differentiable (by simp)) b).hasFDerivAt 1
        ((u, 0) : B × R) (u', 0)).symm.trans
        (h.2 ((b, 1) : (trivial B Rˣ).E) ((u, 0) : B × R) (u', 0))
    simpa using h1
  · rintro ⟨hη, h⟩
    refine ⟨(unitsForm_sub_mem_direction_iff η).2 hη, fun p v w ↦ ?_⟩
    have h1 := covariantExtDerivOneForm_unitsForm A
      ((hη.differentiable (by simp)) (p : B × Rˣ).1).hasFDerivAt (p : B × Rˣ).2 v w
    rw [h, mul_zero, zero_mul] at h1
    exact h1

/-- The formal tangent space of the flat connections of the trivial bundle of units at
`unitsForm A` consists of the translations `(u, w) ↦ a⁻¹ (η b u) a` of the smooth one-forms `η` on
the base with `d_A η = 0`. -/
theorem mem_flatTangentSpace_trivialUnits_iff (A : B → B →L[ℝ] R)
    (Φ : ∀ p : (trivial B Rˣ).E,
      TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
    Φ ∈ (trivial B Rˣ).flatTangentSpace 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP (unitsForm A) ↔
      ∃ η : B → B →L[ℝ] R, (ContDiff ℝ ∞ η ∧ ∀ b u u' : B,
        fderiv ℝ η b u u' - fderiv ℝ η b u' u + (A b u * η b u' - η b u' * A b u) -
          (A b u' * η b u - η b u * A b u') = 0) ∧ Φ = unitsForm η - unitsForm 0 := by
  constructor
  · intro h
    obtain ⟨η, -, rfl⟩ := (mem_direction_connections_trivialUnits_iff Φ).1 h.1
    exact ⟨η, (unitsForm_sub_mem_flatTangentSpace_iff A η).1 h, rfl⟩
  · rintro ⟨η, hη, rfl⟩
    exact (unitsForm_sub_mem_flatTangentSpace_iff A η).2 hη

/-- For constant potentials `L` and `K`, the translation of `K` lies in the formal tangent space
at the connection of `L` iff `⁅L u, K u'⁆ = ⁅L u', K u⁆` for all vectors `u` and `u'`. -/
theorem unitsForm_const_sub_mem_flatTangentSpace_iff (L K : B →L[ℝ] R) :
    unitsForm (fun _ : B ↦ K) - unitsForm 0 ∈
      (trivial B Rˣ).flatTangentSpace 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP
        (unitsForm fun _ : B ↦ L) ↔
      ∀ u u' : B, L u * K u' - K u' * L u = L u' * K u - K u * L u' := by
  rw [unitsForm_sub_mem_flatTangentSpace_iff]
  have h : ∀ b : B, fderiv ℝ (fun _ : B ↦ K) b = 0 := fun b ↦ (hasFDerivAt_const K b).fderiv
  constructor
  · rintro ⟨-, h1⟩ u u'
    have h2 := h1 0 u u'
    rw [h] at h2
    simpa [sub_eq_zero] using h2
  · intro h1
    refine ⟨contDiff_const, fun b u u' ↦ ?_⟩
    rw [h, h1 u u']
    simp

end TrivialUnits

section Examples

/-- Over the line every connection of the trivial bundle of units is flat: there `ℱ = 𝒜`. -/
theorem flatConnections_line {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (hP : (trivial ℝ Rˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, R) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, R))) :
    (trivial ℝ Rˣ).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, R)) hP =
      {Θ | Θ ∈ (trivial ℝ Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, R)) hP} := by
  refine Set.Subset.antisymm flatConnections_subset_connections fun Θ hΘ ↦ ?_
  obtain ⟨A, hA, rfl⟩ := (mem_connections_trivialUnits_iff Θ).1 hΘ
  refine (unitsForm_mem_flatConnections_iff A).2 ⟨hA, fun b u u' ↦ ?_⟩
  have hu : u = u • (1 : ℝ) := by simp
  have hu' : u' = u' • (1 : ℝ) := by simp
  rw [hu, hu']
  simp only [map_smul, smul_apply, smul_mul_smul_comm, smul_smul, mul_comm u' u, sub_self,
    add_zero]

/-- The connection of the potential `x dy` on the plane, for the abelian group `ℝˣ`, is not flat:
its curvature is `dx ∧ dy`. -/
theorem unitsForm_fst_smul_snd_notMem_flatConnections
    (hP : (trivial (ℝ × ℝ) ℝˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) :
    unitsForm (fun b : ℝ × ℝ ↦ b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) ∉
      (trivial (ℝ × ℝ) ℝˣ).flatConnections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP := by
  intro h
  have h1 := ((unitsForm_mem_flatConnections_iff _).1 h).2 0 (1, 0) (0, 1)
  have hd : fderiv ℝ (fun b : ℝ × ℝ ↦ b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    (hasFDerivAt_fst.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)).fderiv
  rw [hd] at h1
  simp at h1

/-- The connection of the closed potential `y dx + x dy` on the plane, for the abelian group
`ℝˣ`, is flat. -/
theorem unitsForm_snd_smul_fst_add_mem_flatConnections
    (hP : (trivial (ℝ × ℝ) ℝˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) :
    unitsForm (fun b : ℝ × ℝ ↦ b.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) ∈
      (trivial (ℝ × ℝ) ℝˣ).flatConnections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP := by
  refine (unitsForm_mem_flatConnections_iff _).2
    ⟨(contDiff_snd.smul contDiff_const).add (contDiff_fst.smul contDiff_const),
      fun b u u' ↦ ?_⟩
  have hd : fderiv ℝ (fun b : ℝ × ℝ ↦ b.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) b =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    ((hasFDerivAt_snd.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (hasFDerivAt_fst.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).fderiv
  rw [hd]
  simp
  ring

/-- The connection of the constant potential `i dx + j dy` on the plane, for the group of the
non-zero quaternions, is not flat although the potential is closed: `⁅i, j⁆ = 2 k`. -/
theorem unitsForm_quaternion_notMem_flatConnections
    (hP : (trivial (ℝ × ℝ) (ℍ[ℝ])ˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ])
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℍ[ℝ]))) :
    unitsForm (fun _ : ℝ × ℝ ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 1 0 0) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 0 1 0)) ∉
      (trivial (ℝ × ℝ) (ℍ[ℝ])ˣ).flatConnections 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℍ[ℝ])) hP := by
  intro h
  have h1 := congrArg QuaternionAlgebra.imK
    ((unitsForm_const_mem_flatConnections_iff _).1 h (1, 0) (0, 1))
  simp at h1
  norm_num at h1

/-- The product connection of the trivial bundle `ℝ × ℍˣ` of the non-zero quaternions, whose
values do not commute, is flat. -/
theorem unitsForm_zero_quaternion_mem_flatConnections
    (hP : (trivial ℝ (ℍ[ℝ])ˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℍ[ℝ]))) :
    unitsForm (0 : ℝ → ℝ →L[ℝ] ℍ[ℝ]) ∈
      (trivial ℝ (ℍ[ℝ])ˣ).flatConnections 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℍ[ℝ])) hP :=
  unitsForm_zero_mem_flatConnections

/-- The zero form is not a flat connection, although its curvature vanishes: it is not a
connection. -/
theorem zero_notMem_flatConnections
    (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) :
    (0 : ∀ p : (trivial ℝ ℝˣ).E,
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ∉
        (trivial ℝ ℝˣ).flatConnections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP :=
  fun h ↦ zero_notMem_connections hP h.1

/-- For the group of the non-zero quaternions, the translation of the constant form
`j (dx + dy)` lies in the formal tangent space at the connection of `i (dx + dy)`:
`⁅i, j⁆ (dx + dy) ∧ (dx + dy) = 0`. -/
theorem unitsForm_sub_mem_flatTangentSpace_quaternion
    (hP : (trivial (ℝ × ℝ) (ℍ[ℝ])ˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ])
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℍ[ℝ]))) :
    unitsForm (fun _ : ℝ × ℝ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ +
        ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 0 1 0)) - unitsForm 0 ∈
      (trivial (ℝ × ℝ) (ℍ[ℝ])ˣ).flatTangentSpace 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℍ[ℝ])) hP
        (unitsForm fun _ : ℝ × ℝ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ +
          ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 1 0 0)) := by
  refine (unitsForm_const_sub_mem_flatTangentSpace_iff _ _).2 fun u u' ↦ ?_
  ext <;> simp
  ring

/-- For the group of the non-zero quaternions, the translation of the closed constant form
`j dy` does not lie in the formal tangent space at the flat connection of `i dx`:
`d_Θ η = ⁅i, j⁆ dx ∧ dy` is not zero. -/
theorem unitsForm_sub_notMem_flatTangentSpace_quaternion
    (hP : (trivial (ℝ × ℝ) (ℍ[ℝ])ˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ])
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℍ[ℝ]))) :
    unitsForm (fun _ : ℝ × ℝ ↦
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 0 1 0)) - unitsForm 0 ∉
      (trivial (ℝ × ℝ) (ℍ[ℝ])ˣ).flatTangentSpace 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℍ[ℝ])) hP
        (unitsForm fun _ : ℝ × ℝ ↦
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 1 0 0)) := by
  intro h
  have h1 := congrArg QuaternionAlgebra.imK
    ((unitsForm_const_sub_mem_flatTangentSpace_iff _ _).1 h (1, 0) (0, 1))
  simp at h1

/-- For the abelian group `ℝˣ`, the translation of the form `x dy`, which is not closed, does not
lie in the formal tangent space at the product connection. -/
theorem unitsForm_fst_smul_snd_sub_notMem_flatTangentSpace
    (hP : (trivial (ℝ × ℝ) ℝˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) :
    unitsForm (fun b : ℝ × ℝ ↦ b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) - unitsForm 0 ∉
      (trivial (ℝ × ℝ) ℝˣ).flatTangentSpace 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP
        (unitsForm 0) := by
  intro h
  have h1 := ((unitsForm_sub_mem_flatTangentSpace_iff _ _).1 h).2 0 (1, 0) (0, 1)
  have hd : fderiv ℝ (fun b : ℝ × ℝ ↦ b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    (hasFDerivAt_fst.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)).fderiv
  rw [hd] at h1
  simp at h1

/-- The product connection of `ℝ × ℝˣ`, a closed form that is not a translation of the space of
connections, does not lie in the formal tangent space at itself. -/
theorem unitsForm_zero_notMem_flatTangentSpace
    (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) :
    unitsForm (0 : ℝ → ℝ →L[ℝ] ℝ) ∉
      (trivial ℝ ℝˣ).flatTangentSpace 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP (unitsForm 0) := by
  intro h
  obtain ⟨A, -, e⟩ := (mem_direction_connections_trivialUnits_iff _).1 h.1
  have h1 : unitsFormAt (0 : ℝ → ℝ →L[ℝ] ℝ) ((0, 1) : ℝ × ℝˣ) ((0, 1) : ℝ × ℝ) =
      unitsFormAt A ((0, 1) : ℝ × ℝˣ) ((0, 1) : ℝ × ℝ) -
        unitsFormAt (0 : ℝ → ℝ →L[ℝ] ℝ) ((0, 1) : ℝ × ℝˣ) ((0, 1) : ℝ × ℝ) :=
    congrArg (fun Φ : ∀ p : (trivial ℝ ℝˣ).E,
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ ↦
        @id ℝ (Φ ((0, 1) : ℝ × ℝˣ) ((0, 1) : ℝ × ℝ))) e
  simp [unitsFormAt_apply] at h1

end Examples

end PrincipalBundle.FlatConnectionSpaceSanity
