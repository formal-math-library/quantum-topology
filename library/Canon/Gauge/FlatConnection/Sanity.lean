import Canon.Gauge.FlatConnection
import Canon.Gauge.FlatConnectionSpace.Sanity
import Canon.Gauge.Connection.Sanity

/-!
# Tests for flat connections

Tests for `Gauge.IsFlatConnection`, the flat connections of a smooth principal bundle.

For every smooth principal bundle:

* `isFlatConnection_iff_mem_flatConnections`, `mem_flatConnections_iff_exists_isFlatConnection`:
  the flat connections are the elements of `PrincipalBundle.flatConnections`;
* `differentiableWithinAt_formInChart_connection`: the `dΘ` of the curvature of a connection is an
  exterior derivative, no default value is reached;
* `isFlatConnection_pullback`, `isFlatConnection_iff_of_gaugeClasses_mk_eq`: flatness is invariant
  under gauge transformations;
* `curvatureForm_pullback_eq_zero_of_isFlatConnection`: the pull-back `A` of a flat connection by
  a section satisfies `dA + ½[A ∧ A] = 0`;
* `isFlatConnection_of_subsingleton`: every connection is flat when the group has dimension zero.

For the trivial bundle `B × Rˣ` of the units of a complete normed algebra `R` over a normed space
`B`, where a connection is given by a potential `A`, a one-form on `B` with values in `R`:

* `isFlatConnection_unitsForm_iff`, `isFlatConnection_iff_of_forall_apply_eq`,
  `isFlatConnection_trivialUnits_iff`: the connection is flat iff `dA + A ∧ A = 0`, the formula of
  the source, and `A` is the pull-back of the connection by the unit section;
* `isFlatConnection_unitsForm_zero`, `isFlatConnection_unitsForm_const_iff`,
  `isFlatConnection_unitsForm_iff_of_commute`: the product connection is flat, a constant
  potential is flat iff its values commute, a potential with commuting values iff it is closed;
* `isFlatConnection_unitsForm_gauge_iff`, `isFlatConnection_unitsForm_pure_gauge`: the potentials
  `A` and `g⁻¹ A g + g⁻¹ dg` are flat together, and `g⁻¹ dg` is flat.

Examples:

* `isFlatConnection_of_line`: every connection over the line is flat;
* `not_isFlatConnection_unitsForm_fst_smul_snd`, `not_isFlatConnection_unitsForm_sq_smul_snd`,
  `curvatureForm_unitsForm_sq_smul_snd`: the potentials `x dy` and `x² dy` on the plane are not
  flat, the curvature of the second being zero at the points of the line `x = 0` only;
* `isFlatConnection_unitsForm_snd_smul_fst_add`: the closed potential `y dx + x dy` is flat;
* `not_isFlatConnection_unitsForm_quaternion`, `isFlatConnection_unitsForm_zero_quaternion`: for
  the unit quaternions the constant potential `i dx + j dy` is not flat, though closed;
* `isFlatConnection_unitsForm_heisenberg`, `exists_mul_eq_zero_and_mul_eq`: a flat connection
  with `dA ≠ 0`, for which `dA` and `A ∧ A` cancel.

Comparison with the connections of `Gauge.Connection` on a trivial bundle over a normed space:

* `exists_unitsForm_mem_connections`, `isFlat_iff_isFlatConnection_unitsForm`: such a connection
  is flat in the sense of `Gauge.Connection.IsFlat` iff the connection of its potential is flat.
-/

namespace Gauge.FlatConnectionSanity

open scoped Manifold ContDiff Topology Quaternion
open Set Bundle MulOpposite LieGroup PrincipalBundle
open PrincipalBundle.ConnectionSanity LieGroup.CurvatureFormSanity
open PrincipalBundle.FlatConnectionSpaceSanity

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

/-- The flat connections are the elements of the space of flat connections of the bundle. -/
theorem isFlatConnection_iff_mem_flatConnections (Θ : P.connections I I' hP) :
    IsFlatConnection Θ ↔
      (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) ∈ P.flatConnections I I' hP :=
  ⟨fun h ↦ ⟨Θ.2, h⟩, fun h ↦ h.2⟩

/-- A one-form on the total space lies in the space of flat connections iff it is a connection
and, as a connection, is flat. -/
theorem mem_flatConnections_iff_exists_isFlatConnection
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    Θ ∈ P.flatConnections I I' hP ↔
      ∃ h : Θ ∈ P.connections I I' hP,
        IsFlatConnection (⟨Θ, h⟩ : P.connections I I' hP) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h, h'⟩ ↦ ⟨h, h'⟩⟩

/-- No default value is reached in the curvature of a connection: the expression of a connection
in the preferred chart at a point is differentiable there, so that the `dΘ` of its curvature is
the exterior derivative. -/
theorem differentiableWithinAt_formInChart_connection (Θ : P.connections I I' hP) (p : P.E) :
    DifferentiableWithinAt ℝ (formInChart I I'
      (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) p) (range I')
      (extChartAt I' p p) :=
  differentiableWithinAt_formInChart_of_mem_connections Θ.2 p

/-- Flatness is invariant under gauge transformations: the pull-back of a flat connection by a
gauge transformation is a flat connection. -/
theorem isFlatConnection_pullback {Θ : P.connections I I' hP} (hΘ : IsFlatConnection Θ)
    (φ : P.GaugeTransformation I') :
    IsFlatConnection (⟨φ.pullback I Θ, pullback_mem_connections Θ.2 φ⟩ :
      P.connections I I' hP) :=
  fun p v w ↦ (curvatureForm_gaugeTransformation_pullback Θ.2 φ p v w).trans (hΘ _ _ _)

/-- Flatness is a property of the gauge equivalence class of a connection. -/
theorem isFlatConnection_iff_of_gaugeClasses_mk_eq {Θ Θ' : P.connections I I' hP}
    (h : gaugeClasses.mk Θ = gaugeClasses.mk Θ') :
    IsFlatConnection Θ ↔ IsFlatConnection Θ' :=
  ⟨fun hΘ ↦ curvatureForm_eq_zero_of_gaugeClasses_mk_eq h hΘ,
    fun hΘ ↦ curvatureForm_eq_zero_of_gaugeClasses_mk_eq h.symm hΘ⟩

/-- The pull-back of a flat connection to another manifold has curvature zero: for a map `s` of
class `C²` from a manifold `X` to the total space, in particular for a section of the bundle over
an open subset `X` of the base, the one-form `A = s^*Θ` on `X` with values in the Lie algebra
satisfies `dA + ½[A ∧ A] = 0` at every point of `X`. -/
theorem curvatureForm_pullback_eq_zero_of_isFlatConnection
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
    {J : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold J 1 X] [IsManifold J ∞ X] {Θ : P.connections I I' hP} (hΘ : IsFlatConnection Θ)
    {s : X → P.E}
    (hs : ContMDiff J I' 2 s) (x : X) (v w : TangentSpace J x) :
    curvatureForm I J (fun y ↦
      (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (s y) ∘L mfderiv J I' s y)
      x v w = 0 :=
  (curvatureForm_pullback_of_contMDiff hs Θ.2.contMDiff x v w).trans (hΘ _ _ _)

/-- For a group of dimension zero, as for a covering with its group of deck transformations,
every connection is flat: the Lie algebra is zero. -/
theorem isFlatConnection_of_subsingleton [Subsingleton E] (Θ : P.connections I I' hP) :
    IsFlatConnection Θ :=
  fun _ _ _ ↦ Subsingleton.elim (α := E) _ _

end General

section TrivialUnits

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {hP : (trivial B Rˣ).IsSmooth 𝓘(ℝ, B) 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))}

/-- The formula of the source.  On the trivial bundle `B × Rˣ` of the units of a complete normed
algebra `R`, a group of matrices when `R` is an algebra of matrices, the connection
`(u, w) ↦ a⁻¹ w + a⁻¹ (A b u) a` of a potential `A`, a one-form on the base with values in `R`, is
flat iff `F = dA + A ∧ A` vanishes at every point of the base:
`dA(u, u') + A u * A u' - A u' * A u = 0` for all vectors `u` and `u'`. -/
theorem isFlatConnection_unitsForm_iff {A : B → B →L[ℝ] R}
    (h : unitsForm A ∈ (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) :
    IsFlatConnection (⟨unitsForm A, h⟩ :
      (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) ↔
      ∀ b u u' : B, fderiv ℝ A b u u' - fderiv ℝ A b u' u +
        (A b u * A b u' - A b u' * A b u) = 0 :=
  (isFlatConnection_iff_mem_flatConnections _).trans
    ((unitsForm_mem_flatConnections_iff A).trans
      (and_iff_right ((isConnection_unitsForm_iff A).1 h)))

/-- The connection as a one-form on the base.  A connection `Θ` of the trivial bundle of units is
flat iff its pull-back `A` by the unit section `b ↦ (b, 1)`, the one-form `u ↦ Θ (b, 1) (u, 0)` on
the base with values in the Lie algebra `R`, satisfies `dA + A ∧ A = 0` at every point of the
base. -/
theorem isFlatConnection_iff_of_forall_apply_eq
    (Θ : (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) {A : B → B →L[ℝ] R}
    (hA : ∀ b u : B, A b u = @id R ((Θ : ∀ p : (trivial B Rˣ).E,
      TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ)
        ((b, 1) : B × Rˣ) ((u, 0) : B × R))) :
    IsFlatConnection Θ ↔ ∀ b u u' : B, fderiv ℝ A b u u' - fderiv ℝ A b u' u +
      (A b u * A b u' - A b u' * A b u) = 0 := by
  obtain ⟨Θ, hΘ⟩ := Θ
  obtain ⟨A', -, rfl⟩ := (mem_connections_trivialUnits_iff Θ).1 hΘ
  have e : A = A' := funext fun b ↦ ContinuousLinearMap.ext fun u ↦
    (hA b u).trans (unitsForm_one_apply A' b u)
  subst e
  exact isFlatConnection_unitsForm_iff hΘ

/-- The flat connections of the trivial bundle of units are the connections of the smooth
potentials `A` on the base with `dA + A ∧ A = 0`. -/
theorem isFlatConnection_trivialUnits_iff
    (Θ : (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) :
    IsFlatConnection Θ ↔
      ∃ A : B → B →L[ℝ] R, (ContDiff ℝ ∞ A ∧ ∀ b u u' : B, fderiv ℝ A b u u' - fderiv ℝ A b u' u +
        (A b u * A b u' - A b u' * A b u) = 0) ∧
        (Θ : ∀ p : (trivial B Rˣ).E,
          TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ) = unitsForm A :=
  (isFlatConnection_iff_mem_flatConnections Θ).trans (mem_flatConnections_trivialUnits_iff _)

/-- The product connection `(u, w) ↦ a⁻¹ w` of the trivial bundle of units, whose potential is
zero, is flat. -/
theorem isFlatConnection_unitsForm_zero
    (h : unitsForm (0 : B → B →L[ℝ] R) ∈
      (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) :
    IsFlatConnection (⟨unitsForm 0, h⟩ :
      (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) :=
  (isFlatConnection_iff_mem_flatConnections _).2 unitsForm_zero_mem_flatConnections

/-- The connection of a constant potential `L` is flat iff the values of `L` commute. -/
theorem isFlatConnection_unitsForm_const_iff {L : B →L[ℝ] R}
    (h : unitsForm (fun _ : B ↦ L) ∈
      (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) :
    IsFlatConnection (⟨unitsForm fun _ : B ↦ L, h⟩ :
      (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) ↔
      ∀ u u' : B, L u * L u' = L u' * L u :=
  (isFlatConnection_iff_mem_flatConnections _).trans (unitsForm_const_mem_flatConnections_iff L)

/-- When the values of the potential commute with each other, as they do for an abelian group,
the connection is flat iff the potential is closed: `dA(u, u') = 0`. -/
theorem isFlatConnection_unitsForm_iff_of_commute {A : B → B →L[ℝ] R}
    (hc : ∀ b u u' : B, A b u * A b u' = A b u' * A b u)
    (h : unitsForm A ∈ (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) :
    IsFlatConnection (⟨unitsForm A, h⟩ :
      (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) ↔
      ∀ b u u' : B, fderiv ℝ A b u u' = fderiv ℝ A b u' u := by
  rw [isFlatConnection_unitsForm_iff]
  refine forall_congr' fun b ↦ forall_congr' fun u ↦ forall_congr' fun u' ↦ ?_
  rw [hc b u u', sub_self, add_zero, sub_eq_zero]

/-- Flatness in the source's classical form of gauge invariance: for a smooth map `g` from the
base to the group, the connection with potential `g⁻¹ A g + g⁻¹ dg` is flat iff the connection
with potential `A` is. -/
theorem isFlatConnection_unitsForm_gauge_iff {A A' : B → B →L[ℝ] R} (hA : ContDiff ℝ ∞ A)
    (hA' : ContDiff ℝ ∞ A') {g : B → Rˣ} (hg : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, R) ∞ g)
    (h : ∀ b u : B, A' b u =
      ↑(g b)⁻¹ * A b u * ↑(g b) + ↑(g b)⁻¹ * fderiv ℝ (fun x : B ↦ (g x : R)) b u) :
    IsFlatConnection (⟨unitsForm A, isConnection_unitsForm hA⟩ :
        (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) ↔
      IsFlatConnection (⟨unitsForm A', isConnection_unitsForm hA'⟩ :
        (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) :=
  isFlatConnection_iff_of_gaugeClasses_mk_eq
    ((gaugeClasses_mk_unitsForm_eq_iff hA hA').2 ⟨g, hg, h⟩)

/-- A connection that is pure gauge is flat: for a smooth map `g` from the base to the group, the
connection with potential `g⁻¹ dg` is flat. -/
theorem isFlatConnection_unitsForm_pure_gauge {A : B → B →L[ℝ] R} (hA : ContDiff ℝ ∞ A)
    {g : B → Rˣ} (hg : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, R) ∞ g)
    (h : ∀ b u : B, A b u = ↑(g b)⁻¹ * fderiv ℝ (fun x : B ↦ (g x : R)) b u) :
    IsFlatConnection (⟨unitsForm A, isConnection_unitsForm hA⟩ :
      (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) :=
  (isFlatConnection_unitsForm_gauge_iff (A := 0) contDiff_const hA hg fun b u ↦ by
    simp [h b u]).1 (isFlatConnection_unitsForm_zero _)

end TrivialUnits

section Examples

/-- Over the line every connection of the trivial bundle of units is flat: there are no two-forms
on the base other than zero. -/
theorem isFlatConnection_of_line {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {hP : (trivial ℝ Rˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, R) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, R))}
    (Θ : (trivial ℝ Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, R)) hP) :
    IsFlatConnection Θ := by
  rw [isFlatConnection_iff_mem_flatConnections, flatConnections_line]
  exact Θ.2

/-- The trivial bundle `ℝ² × ℝˣ` over the plane is a smooth principal bundle, the form of the
potential `x dy` is a connection of it, and this connection, for the abelian group `ℝˣ`, is not
flat: its curvature is `dx ∧ dy`. -/
theorem not_isFlatConnection_unitsForm_fst_smul_snd :
    ∃ (hP : (trivial (ℝ × ℝ) ℝˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (h : unitsForm (fun b : ℝ × ℝ ↦ b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) ∈
        (trivial (ℝ × ℝ) ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP),
      ¬ IsFlatConnection (⟨unitsForm fun b : ℝ × ℝ ↦ b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ, h⟩ :
        (trivial (ℝ × ℝ) ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP) :=
  ⟨isSmooth_trivialUnits (ℝ × ℝ) ℝ, isConnection_unitsForm (contDiff_fst.smul contDiff_const),
    fun hf ↦ unitsForm_fst_smul_snd_notMem_flatConnections _
      ((isFlatConnection_iff_mem_flatConnections _).1 hf)⟩

/-- The curvature has to vanish at every point.  The connection of the potential `x² dy` on the
plane, for the group `ℝˣ`, is not flat: its curvature is `2 x dx ∧ dy`. -/
theorem not_isFlatConnection_unitsForm_sq_smul_snd :
    ∃ (hP : (trivial (ℝ × ℝ) ℝˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (h : unitsForm (fun b : ℝ × ℝ ↦ b.1 ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ) ∈
        (trivial (ℝ × ℝ) ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP),
      ¬ IsFlatConnection (⟨unitsForm fun b : ℝ × ℝ ↦ b.1 ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ, h⟩ :
        (trivial (ℝ × ℝ) ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP) := by
  refine ⟨isSmooth_trivialUnits (ℝ × ℝ) ℝ,
    isConnection_unitsForm ((contDiff_fst.pow 2).smul contDiff_const), fun hf ↦ ?_⟩
  have h1 := (isFlatConnection_unitsForm_iff _).1 hf (1, 0) (1, 0) (0, 1)
  have hd : fderiv ℝ (fun b : ℝ × ℝ ↦ b.1 ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) =
      ((2 • (1 : ℝ) ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    ((hasFDerivAt_fst.pow 2).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)).fderiv
  rw [hd] at h1
  simp at h1

/-- The curvature of the connection of the potential `x² dy` vanishes at the points over the line
`x = 0` of the plane, so that the last test is about the other points. -/
theorem curvatureForm_unitsForm_sq_smul_snd (y : ℝ) (a : ℝˣ) (v w : (ℝ × ℝ) × ℝ) :
    curvatureForm 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (unitsForm fun b : ℝ × ℝ ↦ b.1 ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((((0 : ℝ), y), a) : (trivial (ℝ × ℝ) ℝˣ).E) v w = 0 := by
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), y))).pow 2).smul_const
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h1 := curvatureForm_unitsForm hd a v w
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_zero, zero_smul,
    ContinuousLinearMap.smulRight_apply, zero_apply, sub_self, zero_add, mul_comm, mul_zero,
    Nat.add_one_sub_one, pow_one] at h1
  exact h1

/-- The connection of the closed potential `y dx + x dy` on the plane, for the abelian group
`ℝˣ`, is flat. -/
theorem isFlatConnection_unitsForm_snd_smul_fst_add :
    ∃ (hP : (trivial (ℝ × ℝ) ℝˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (h : unitsForm (fun b : ℝ × ℝ ↦ b.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) ∈
        (trivial (ℝ × ℝ) ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP),
      IsFlatConnection (⟨unitsForm fun b : ℝ × ℝ ↦ b.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ, h⟩ :
        (trivial (ℝ × ℝ) ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP) :=
  ⟨isSmooth_trivialUnits (ℝ × ℝ) ℝ,
    isConnection_unitsForm
      ((contDiff_snd.smul contDiff_const).add (contDiff_fst.smul contDiff_const)),
    (isFlatConnection_iff_mem_flatConnections _).2
      (unitsForm_snd_smul_fst_add_mem_flatConnections _)⟩

/-- The connection of the constant potential `i dx + j dy` on the plane, for the group of the
non-zero quaternions, is not flat although the potential is closed: `A ∧ A` is the commutator
`⁅i, j⁆ = 2 k` times `dx ∧ dy`. -/
theorem not_isFlatConnection_unitsForm_quaternion :
    ∃ (hP : (trivial (ℝ × ℝ) (ℍ[ℝ])ˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ])
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℍ[ℝ])))
      (h : unitsForm (fun _ : ℝ × ℝ ↦
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 1 0 0) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 0 1 0)) ∈
        (trivial (ℝ × ℝ) (ℍ[ℝ])ˣ).connections 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℍ[ℝ])) hP),
      ¬ IsFlatConnection (⟨unitsForm fun _ : ℝ × ℝ ↦
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 1 0 0) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 0 1 0), h⟩ :
        (trivial (ℝ × ℝ) (ℍ[ℝ])ˣ).connections 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℍ[ℝ])) hP) :=
  ⟨isSmooth_trivialUnits (ℝ × ℝ) ℍ[ℝ], isConnection_unitsForm contDiff_const,
    fun hf ↦ unitsForm_quaternion_notMem_flatConnections _
      ((isFlatConnection_iff_mem_flatConnections _).1 hf)⟩

/-- The product connection of the trivial bundle `ℝ × ℍˣ` of the non-zero quaternions, a group
that is not abelian, is flat. -/
theorem isFlatConnection_unitsForm_zero_quaternion :
    ∃ (hP : (trivial ℝ (ℍ[ℝ])ˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℍ[ℝ])))
      (h : unitsForm (0 : ℝ → ℝ →L[ℝ] ℍ[ℝ]) ∈
        (trivial ℝ (ℍ[ℝ])ˣ).connections 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℍ[ℝ])) hP),
      IsFlatConnection (⟨unitsForm 0, h⟩ :
        (trivial ℝ (ℍ[ℝ])ˣ).connections 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℍ[ℝ])) hP) :=
  ⟨isSmooth_trivialUnits ℝ ℍ[ℝ], isConnection_unitsForm contDiff_const,
    isFlatConnection_unitsForm_zero _⟩

/-- A flat connection neither of whose two curvature terms vanishes.  For elements `N` and `Q`
of the algebra with `N Q = 0` and `Q N = N`, the form of the potential `N dx + (Q + x N) dy` on
the plane is a connection, and it is flat: `dA = N dx ∧ dy` and
`A ∧ A = (N Q - Q N) dx ∧ dy = -N dx ∧ dy` cancel. -/
theorem isFlatConnection_unitsForm_heisenberg {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {N Q : R} (hNQ : N * Q = 0) (hQN : Q * N = N) :
    ∃ (hP : (trivial (ℝ × ℝ) Rˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, R) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, R)))
      (h : unitsForm (fun b : ℝ × ℝ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight N +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q +
            b.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight N) ∈
        (trivial (ℝ × ℝ) Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, R)) hP),
      IsFlatConnection (⟨unitsForm fun b : ℝ × ℝ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight N +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q +
            b.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight N, h⟩ :
        (trivial (ℝ × ℝ) Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, R)) hP) := by
  refine ⟨isSmooth_trivialUnits (ℝ × ℝ) R,
    isConnection_unitsForm (contDiff_const.add (contDiff_fst.smul contDiff_const)),
    (isFlatConnection_unitsForm_iff _).2 fun b u u' ↦ ?_⟩
  have hd : fderiv ℝ (fun b : ℝ × ℝ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight N +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q +
        b.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight N) b =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight N) := by
    have h1 : fderiv ℝ (fun b : ℝ × ℝ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight N +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q +
          b.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight N) b =
        0 + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight N) :=
      ((hasFDerivAt_const ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight N +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q) b).add
          (hasFDerivAt_fst.smul_const ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight N))).fderiv
    rw [zero_add] at h1
    exact h1
  rw [hd]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hNQ, hQN, smul_zero]
  module

/-- The hypotheses of the last test are met in the algebra of the linear maps of the plane, the
algebra of real `2 × 2` matrices: by the maps `N (x, y) = (y, 0)` and `Q (x, y) = (x, 0)`, with
`N` not zero. -/
theorem exists_mul_eq_zero_and_mul_eq :
    ∃ N Q : ℝ × ℝ →L[ℝ] ℝ × ℝ, N ≠ 0 ∧ N * Q = 0 ∧ Q * N = N := by
  refine ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0, (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0,
    fun h ↦ ?_, ?_, ?_⟩
  · have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ (L (0, 1)).1) h
    simp at h1
  · ext <;> simp [ContinuousLinearMap.mul_def]
  · ext <;> simp [ContinuousLinearMap.mul_def]

end Examples

section Potential

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {G : Submonoid R}
  {hP : (trivial B Rˣ).IsSmooth 𝓘(ℝ, B) 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))}

/-- A connection on the trivial bundle over a normed space in the sense of `Gauge.Connection`, a
smooth one-form `A` on the base with values in the Lie algebra of a group of matrices inside the
algebra `R`, is the potential of a connection of the trivial principal bundle of the units of
`R`. -/
theorem exists_unitsForm_mem_connections (A : Connection 𝓘(ℝ, B) B G) :
    ∃ a : B → B →L[ℝ] R, (∀ b u : B, a b u = A b ![u]) ∧
      unitsForm a ∈ (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP := by
  have hsm : ContDiff ℝ ∞ (fun y : B ↦ (show B [⋀^Fin 1]→L[ℝ] R from A y)) :=
    (Manifold.isSmoothForm_self_iff (E := B) (V := R) (k := 1) A.toFun).1 A.smooth'
  refine ⟨fun b ↦ (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := B) (F := R)
    (0 : Fin 1)).symm (A b), fun b u ↦ ?_, isConnection_unitsForm
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := B) (F := R)
        (0 : Fin 1)).symm.contDiff.comp hsm)⟩
  have hu : (fun _ : Fin 1 ↦ u) = ![u] := by
    funext j
    fin_cases j
    rfl
  exact congrArg (fun m : Fin 1 → B ↦ A b m) hu

/-- The flat connections of this file give back those of `Gauge.Connection.IsFlat`: a connection
`A` on the trivial bundle over a normed space in the sense of `Gauge.Connection` is flat in that
sense iff the connection of the principal bundle of units with potential `A` is flat. -/
theorem isFlat_iff_isFlatConnection_unitsForm (A : Connection 𝓘(ℝ, B) B G) {a : B → B →L[ℝ] R}
    (ha : ∀ b u : B, a b u = A b ![u])
    (h : unitsForm a ∈ (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) :
    A.IsFlat ↔ IsFlatConnection (⟨unitsForm a, h⟩ :
      (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) := by
  rw [ConnectionSanity.isFlat_normedSpace_iff, isFlatConnection_unitsForm_iff]
  have hsm : ContDiff ℝ ∞ a := (isConnection_unitsForm_iff a).1 h
  have key : ∀ x u v : B, fderiv ℝ (fun y : B ↦ A y ![v]) x u = fderiv ℝ a x u v := by
    intro x u v
    have e : (fun y : B ↦ A y ![v]) = fun y ↦ a y v := funext fun y ↦ (ha y v).symm
    have hd : DifferentiableAt ℝ a x := (hsm.differentiable (by simp)).differentiableAt
    rw [e]
    exact congrArg (fun L : B →L[ℝ] R ↦ L u)
      ((ContinuousLinearMap.apply ℝ R v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  refine forall_congr' fun x ↦ forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
  rw [key, key, ← ha, ← ha]

end Potential

end Gauge.FlatConnectionSanity
