/-
Tests for the universal connection of a principal bundle.
-/
import Canon.Geometry.Manifold.ChernSimons.UniversalConnection
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Lemmas.Gauge.TrivialUnitsBundle

/-!
# Tests for the universal connection

For a smooth principal `G`-bundle `P → M` with space of connections `𝒜_P`:

* `universalConnection_zero_left`, `universalConnection_zero_right`,
  `eq_universalConnection`: the universal connection restricts to `Θ` on the slice `{Θ} × P`
  and to zero on the slice `𝒜_P × {p}`, and it is the only one-form on `𝒜_P × P` that does.
* `universalConnection_smul`, `universalConnection_orbit`: it is a connection on the principal
  bundle `𝒜_P × P → 𝒜_P × M`, on which `G` acts through the factor `P`: it is equivariant and
  it restricts to the Maurer–Cartan form on the fibres.
* `universalConnection_vadd`: moving the point along a vector `a` of `𝒜_P` changes the value
  on `(b, v)` by `a_p (v)`; so the form depends on the point of `𝒜_P`.
* `universalConnection_lineMap`, `universalConnectionSegment_eq`: its pull-back to the segment
  joining two connections `Θ₀`, `Θ₁`, which is the form that is integrated to the Chern–Simons
  form of the pair, is `(1 - s) Θ₀ + s Θ₁` at time `s` and has no component along the
  segment.
* `universalConnection_eq`: it is the universal form of the library's Chern–Simons
  construction for the affine space of connections of `P`.

On the trivial bundle `B × Rˣ` of the units of a complete normed algebra `R` over a normed
space `B`, whose connections are the forms `(u, w) ↦ a⁻¹ w + a⁻¹ (A b u) a` at `(b, a)` for the
smooth one-forms `A` on `B` with values in `R`:

* `universalConnection_unitsForm`: the value at `(A, (b, a))` on `(A', (u, w))` is
  `a⁻¹ w + a⁻¹ (A b u) a`;
* `universalConnection_line`: for `B = R = ℝ` and `A = x dx` the value at `(2, 3)` on
  `(5, 7)` is `37 / 3`;
* `universalConnection_line_one_zero`: on the vector `(1, 0)` at the point `(1, 1)` the value
  is `1` at the connection `x dx` and `0` at the product connection; so the universal
  connection is not the pull-back of one connection from `P` to `𝒜_P × P`, which is also a
  connection on `𝒜_P × P` that vanishes on the slices `𝒜_P × {p}`.
-/

namespace PrincipalBundle.UniversalConnectionSanity

open Bundle MulOpposite Set
open scoped Manifold ContDiff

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

/-- The universal connection restricts to `Θ` on the slice `{Θ} × P`. -/
theorem universalConnection_zero_left (Θ : P.connections I I' hP) (p : P.E)
    (v : TangentSpace I' p) : universalConnection I I' P hP Θ p (0, v) = Θ.1 p v :=
  rfl

/-- The universal connection restricts to zero on the slice `𝒜_P × {p}`. -/
theorem universalConnection_zero_right (Θ : P.connections I I' hP) (p : P.E)
    (a : (P.connections I I' hP).direction) : universalConnection I I' P hP Θ p (a, 0) = 0 :=
  map_zero (Θ.1 p)

/-- The two restrictions determine the universal connection: a one-form on `𝒜_P × P` that
restricts to `Θ` on every slice `{Θ} × P` and to zero on every slice `𝒜_P × {p}` is the
universal connection. -/
theorem eq_universalConnection
    (Ξ : ∀ (_ : P.connections I I' hP) (p : P.E),
      (P.connections I I' hP).direction × TangentSpace I' p →ₗ[ℝ] GroupLieAlgebra I G)
    (h₁ : ∀ (Θ : P.connections I I' hP) (p : P.E) (v : TangentSpace I' p),
      Ξ Θ p (0, v) = Θ.1 p v)
    (h₂ : ∀ (Θ : P.connections I I' hP) (p : P.E) (a : (P.connections I I' hP).direction),
      Ξ Θ p (a, 0) = 0) :
    Ξ = universalConnection I I' P hP := by
  funext Θ p
  refine LinearMap.ext fun x => ?_
  have hx : x = (x.1, 0) + (0, x.2) := by
    rw [Prod.mk_add_mk, add_zero, zero_add]
  rw [hx, map_add, map_add, h₁, h₂, universalConnection_zero_left,
    universalConnection_zero_right]

/-- The universal connection is equivariant for the action of `G` on `𝒜_P × P` through the
second factor, whose derivative is `(a, v) ↦ (a, v · g)`: its pull-back by the action of `g`
is its composite with `Ad g⁻¹`. -/
theorem universalConnection_smul (Θ : P.connections I I' hP) (g : G) (p : P.E)
    (a : (P.connections I I' hP).direction) (v : TangentSpace I' p) :
    universalConnection I I' P hP Θ (op g • p)
        (a, mfderiv I' I' (fun q : P.E ↦ op g • q) p v) =
      LieGroup.adjoint I G g⁻¹ (universalConnection I I' P hP Θ p (a, v)) :=
  Θ.2.equivariant g p v

/-- The universal connection restricts to the Maurer–Cartan form on the fibres of
`𝒜_P × P → 𝒜_P × M`: it takes the derivative at `1` of the orbit map `g ↦ (Θ, p · g)`, on a
vector `ξ` of the Lie algebra, to `ξ`. -/
theorem universalConnection_orbit (Θ : P.connections I I' hP) (p : P.E)
    (ξ : GroupLieAlgebra I G) :
    universalConnection I I' P hP Θ p (0, mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) = ξ :=
  Θ.2.vertical p ξ

/-- Moving the point of `𝒜_P` along a vector `a` changes the value of the universal
connection on `(b, v)` by `a_p (v)`. -/
theorem universalConnection_vadd (Θ : P.connections I I' hP)
    (a b : (P.connections I I' hP).direction) (p : P.E) (v : TangentSpace I' p) :
    universalConnection I I' P hP
        ⟨a.1 +ᵥ Θ.1, AffineSubspace.vadd_mem_of_mem_direction a.2 Θ.2⟩ p (b, v) =
      a.1 p v + universalConnection I I' P hP Θ p (b, v) :=
  rfl

/-- On the segment from `Θ₀` to `Θ₁` in `𝒜_P`, at the point `(1 - s) Θ₀ + s Θ₁`, the universal
connection takes the vector `(τ (Θ₁ - Θ₀), v)` to `(1 - s) Θ₀ (v) + s Θ₁ (v)`: its pull-back
to `[0, 1] × P` is the connection `(1 - s) Θ₀ + s Θ₁` at time `s`, with no component along
the segment. -/
theorem universalConnection_lineMap (Θ₀ Θ₁ : P.connections I I' hP) (s τ : ℝ) (p : P.E)
    (v : TangentSpace I' p) :
    universalConnection I I' P hP
        ⟨AffineMap.lineMap Θ₀.1 Θ₁.1 s, AffineMap.lineMap_mem s Θ₀.2 Θ₁.2⟩ p
        (τ • ⟨Θ₁.1 -ᵥ Θ₀.1, AffineSubspace.vsub_mem_direction Θ₁.2 Θ₀.2⟩, v) =
      (1 - s) • Θ₀.1 p v + s • Θ₁.1 p v := by
  show (AffineMap.lineMap Θ₀.1 Θ₁.1 s :
    ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) p v = _
  rw [AffineMap.lineMap_apply_module]
  rfl

/-- The form on `ℝ × P` that the library integrates over `[0, 1]` to the Chern–Simons form of
a pair of connections is the pull-back of the universal connection along
`(s, p) ↦ ((1 - s) Θ₀ + s Θ₁, p)`. -/
theorem universalConnectionSegment_eq (Θ₀ Θ₁ : P.connections I I' hP) (y : ℝ × P.E)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod I') y) :
    LieGroup.universalConnectionSegment Θ₀ Θ₁ y u =
      universalConnection I I' P hP
        ⟨AffineMap.lineMap Θ₀.1 Θ₁.1 y.1, AffineMap.lineMap_mem y.1 Θ₀.2 Θ₁.2⟩ y.2
        ((show ℝ × E' from u).1 •
          ⟨Θ₁.1 -ᵥ Θ₀.1, AffineSubspace.vsub_mem_direction Θ₁.2 Θ₀.2⟩, (show ℝ × E' from u).2) :=
  rfl

/-- The universal connection of a principal bundle is the universal form of the library's
Chern–Simons construction, for the affine space of connections of the bundle. -/
theorem universalConnection_eq :
    universalConnection I I' P hP = LieGroup.universalConnection I I' (P.connections I I' hP) :=
  rfl

end General

section TrivialUnits

variable (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
  (R : Type u) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The trivial bundle `B × Rˣ` of the units of a complete normed algebra `R` over a normed space
`B` is a smooth principal bundle: its projection, its trivialisation over the whole base and the
action of the units are smooth. -/
theorem isSmooth_trivial :
    (trivial B Rˣ).IsSmooth 𝓘(ℝ, B) 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) :=
  ⟨contMDiff_proj_trivialUnits B R, exists_trivialization_trivialUnits B R,
    contMDiff_smul_trivialUnits B R⟩

variable {B R}

/-- On the trivial bundle `B × Rˣ` the universal connection, at the connection
`(u, w) ↦ a⁻¹ w + a⁻¹ (A b u) a` of a smooth one-form `A` on `B` and at the point `(b, a)`,
takes the vector `(A', (u, w))` to `a⁻¹ w + a⁻¹ (A b u) a`. -/
theorem universalConnection_unitsForm {A : B → B →L[ℝ] R} (hA : ContDiff ℝ ∞ A)
    (p : (trivial B Rˣ).E)
    (a : ((trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
      (isSmooth_trivial B R)).direction)
    (v : B × R) :
    universalConnection 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (trivial B Rˣ) (isSmooth_trivial B R)
        ⟨unitsForm A, ⟨contMDiff_unitsForm hA, unitsForm_smul A, unitsForm_orbit A⟩⟩ p (a, v) =
      (((p : B × Rˣ).2⁻¹ : Rˣ) : R) * v.2 +
        (((p : B × Rˣ).2⁻¹ : Rˣ) : R) * (A (p : B × Rˣ).1 v.1 * ((p : B × Rˣ).2 : R)) :=
  unitsFormAt_apply A p v

end TrivialUnits

section Line

/-- The one-form `x dx` on the line, with values in the Lie algebra `ℝ` of `ℝˣ`. -/
def lineForm (b : ℝ) : ℝ →L[ℝ] ℝ :=
  b • ContinuousLinearMap.id ℝ ℝ

theorem contDiff_lineForm : ContDiff ℝ ∞ lineForm :=
  contDiff_id.smul contDiff_const

/-- The point `(b, a)` of the total space `ℝ × ℝˣ` of the trivial bundle over the line. -/
def linePoint (b : ℝ) (a : ℝˣ) : (trivial ℝ ℝˣ).E :=
  (b, a)

/-- On the trivial bundle `ℝ × ℝˣ` over the line, at the connection of the form `x dx` and at
the point `(2, 3)`, the universal connection takes the vector `(a, (5, 7))` to
`3⁻¹ * 7 + 3⁻¹ * (2 * 5) * 3 = 37 / 3`. -/
theorem universalConnection_line
    (a : ((trivial ℝ ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (isSmooth_trivial ℝ ℝ)).direction) :
    universalConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (trivial ℝ ℝˣ) (isSmooth_trivial ℝ ℝ)
        ⟨unitsForm lineForm, ⟨contMDiff_unitsForm contDiff_lineForm, unitsForm_smul lineForm,
          unitsForm_orbit lineForm⟩⟩
        (linePoint 2 (Units.mk0 3 (by norm_num))) (a, ((5, 7) : ℝ × ℝ)) = (37 / 3 : ℝ) := by
  refine (universalConnection_unitsForm contDiff_lineForm _ a _).trans ?_
  simp only [linePoint, lineForm, Units.val_inv_eq_inv_val, Units.val_mk0,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  exact (by norm_num : ((3 : ℝ)⁻¹ * 7 + 3⁻¹ * (2 * 5 * 3) : ℝ) = 37 / 3)

/-- The universal connection depends on the point of `𝒜_P`: on the vector `(a, (1, 0))` at the
point `(1, 1)` of `ℝ × ℝˣ` it takes the value `1` at the connection of the form `x dx` and the
value `0` at the product connection.  So it is not the pull-back of the product connection from
`P` to `𝒜_P × P`, which is also a connection on `𝒜_P × P` that vanishes on the slices
`𝒜_P × {p}`. -/
theorem universalConnection_line_one_zero
    (a : ((trivial ℝ ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (isSmooth_trivial ℝ ℝ)).direction) :
    universalConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (trivial ℝ ℝˣ) (isSmooth_trivial ℝ ℝ)
        ⟨unitsForm lineForm, ⟨contMDiff_unitsForm contDiff_lineForm, unitsForm_smul lineForm,
          unitsForm_orbit lineForm⟩⟩ (linePoint 1 1) (a, ((1, 0) : ℝ × ℝ)) = (1 : ℝ) ∧
      universalConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (trivial ℝ ℝˣ) (isSmooth_trivial ℝ ℝ)
        ⟨unitsForm 0, ⟨contMDiff_unitsForm contDiff_const, unitsForm_smul 0,
          unitsForm_orbit 0⟩⟩ (linePoint 1 1) (a, ((1, 0) : ℝ × ℝ)) = (0 : ℝ) := by
  constructor
  · refine (universalConnection_unitsForm contDiff_lineForm _ a _).trans ?_
    simp only [linePoint, lineForm, inv_one, Units.val_one, one_mul, mul_one, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, zero_add]
    rfl
  · refine (universalConnection_unitsForm contDiff_const _ a _).trans ?_
    simp only [linePoint, inv_one, Units.val_one, one_mul, mul_one, zero_add]
    rfl

end Line

end PrincipalBundle.UniversalConnectionSanity
