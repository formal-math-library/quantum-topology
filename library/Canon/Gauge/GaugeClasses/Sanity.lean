/-
Tests of `Gauge.GaugeClasses`: when two connections give the same point, the class of the trivial
connection, flatness, trivial groups, and classes over the three-sphere and the flat three-torus.
-/
import Canon.Gauge.GaugeClasses
import Canon.Gauge.GaugeEquivalence.Sanity
import Canon.Gauge.SUConnection.Sanity

/-!
# Tests for the space of gauge equivalence classes of connections

Points of `F_X`: every point is the class of a connection; two connections give the same point
exactly when they are gauge equivalent in the sense of `Gauge.GaugeEquivalent`, that is, when
some smooth map `g` from `X` to `SU(n)` satisfies `A' = g⁻¹ A g + g⁻¹ dg`, the inverse of a
unitary matrix being its conjugate transpose.  The class of the trivial connection consists of
the connections `g⁻¹ dg`.  Conjugating a connection by a constant matrix of `SU(n)` does not
change its class.  Flatness is a property of the class.  For `n ≤ 1`, outside the range of the
source, the group is trivial and `F_X` is a point.

The three-sphere, the unit sphere of `ℝ⁴`, with `SU(2)`: the connection `J dx₁` is not the
trivial connection and gives the same point of `F_X`; the connection `J dx₁ + K dx₂` gives another
point, so that `F_X` is neither the set of connections nor a point.

The flat three-torus `ℝ³ / ℤ³` with `SU(2)`: the flat connection `J dx₀` and the trivial
connection give two points of `F_X`, while `2π J dx₀` gives the point of the trivial connection.
-/

namespace Gauge.GaugeClassesSanity

open Matrix Metric
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {n : ℕ}

/-- Every point of `F_X` is the class of a connection. -/
theorem exists_mk_eq (c : GaugeClasses I X n) :
    ∃ A : Connection I X (specialUnitaryGroup (Fin n) ℂ), GaugeClasses.mk A = c :=
  Quot.exists_rep c

/-- Link.  Two connections give the same point of `F_X` exactly when they are gauge equivalent in
the sense of `Gauge.GaugeEquivalent`. -/
theorem mk_eq_mk_iff_gaugeEquivalent (A A' : Connection I X (specialUnitaryGroup (Fin n) ℂ)) :
    GaugeClasses.mk A = GaugeClasses.mk A' ↔ GaugeEquivalent A A' :=
  ⟨fun h => GaugeEquivalenceSanity.equivalence_gaugeEquivalent_specialUnitaryGroup.eqvGen_iff.1
    (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- The inverse of a matrix of `SU(n)` is its conjugate transpose. -/
theorem inverse_eq_conjTranspose {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin n) ℂ) : Ring.inverse U = Uᴴ :=
  Ring.inverse_unit (⟨U, star U, Matrix.mem_unitaryGroup_iff.mp hU.1,
    Matrix.mem_unitaryGroup_iff'.mp hU.1⟩ : (Matrix (Fin n) (Fin n) ℂ)ˣ)

/-- Two connections `A` and `A'` give the same point of `F_X` exactly when there is a smooth map
`g` from `X` to `SU(n)` with `A' = g⁻¹ A g + g⁻¹ dg`; the inverse of the unitary matrix `g x` is
its conjugate transpose. -/
theorem mk_eq_mk_iff (A A' : Connection I X (specialUnitaryGroup (Fin n) ℂ)) :
    GaugeClasses.mk A = GaugeClasses.mk A' ↔
      ∃ g : X → Matrix (Fin n) (Fin n) ℂ,
        ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ g ∧
        (∀ x : X, g x ∈ specialUnitaryGroup (Fin n) ℂ) ∧
        ∀ (x : X) (v : TangentSpace I x), A' x ![v] = (g x)ᴴ * A x ![v] * g x +
          (g x)ᴴ * NormedSpace.fromTangentSpace (g x)
            (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x v) := by
  rw [mk_eq_mk_iff_gaugeEquivalent]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.toFun, g.smooth', g.mem', fun x v => ?_⟩
    rw [← inverse_eq_conjTranspose (g.mem' x)]
    exact hg x v
  · rintro ⟨g, hg, hmem, h⟩
    refine ⟨⟨g, hg, hmem, fun x => (isUnit_and_inverse_mem_specialUnitaryGroup (hmem x)).1,
      fun x => (isUnit_and_inverse_mem_specialUnitaryGroup (hmem x)).2⟩, fun x v => ?_⟩
    change A' x ![v] = Ring.inverse (g x) * A x ![v] * g x + Ring.inverse (g x) *
      NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x v)
    rw [inverse_eq_conjTranspose (hmem x)]
    exact h x v

/-- The class of the trivial connection consists of the connections `g⁻¹ dg`, for the smooth maps
`g` from `X` to `SU(n)`. -/
theorem mk_trivial_eq_mk_iff (A : Connection I X (specialUnitaryGroup (Fin n) ℂ)) :
    GaugeClasses.mk (Connection.trivial I X (specialUnitaryGroup (Fin n) ℂ)) = GaugeClasses.mk A ↔
      ∃ g : X → Matrix (Fin n) (Fin n) ℂ,
        ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ g ∧
        (∀ x : X, g x ∈ specialUnitaryGroup (Fin n) ℂ) ∧
        ∀ (x : X) (v : TangentSpace I x), A x ![v] =
          (g x)ᴴ * NormedSpace.fromTangentSpace (g x)
            (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x v) := by
  rw [mk_eq_mk_iff]
  refine exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun x v => ?_
  have h0 : Connection.trivial I X (specialUnitaryGroup (Fin n) ℂ) x ![v] = 0 := rfl
  rw [h0, mul_zero, zero_mul, zero_add]

/-- Conjugating a connection by a constant matrix `a` of `SU(n)` does not change its class: if
`A' = a⁻¹ A a` then `A` and `A'` give the same point of `F_X`. -/
theorem mk_eq_mk_of_conj {a : Matrix (Fin n) (Fin n) ℂ} (ha : a ∈ specialUnitaryGroup (Fin n) ℂ)
    {A A' : Connection I X (specialUnitaryGroup (Fin n) ℂ)}
    (h : ∀ (x : X) (v : TangentSpace I x), A' x ![v] = aᴴ * A x ![v] * a) :
    GaugeClasses.mk A = GaugeClasses.mk A' := by
  rw [mk_eq_mk_iff_gaugeEquivalent]
  obtain ⟨g, hg⟩ := GaugeEquivalenceSanity.exists_gaugeTransformation_const (I := I) (M := X) ha
    (isUnit_and_inverse_mem_specialUnitaryGroup ha).1
    (isUnit_and_inverse_mem_specialUnitaryGroup ha).2
  refine ⟨g, (GaugeEquivalenceSanity.carries_const_iff g hg A A').2 fun x v => ?_⟩
  rw [inverse_eq_conjTranspose ha]
  exact h x v

/-- Flatness is a property of the class: there is a property of the points of `F_X` that holds at
the class of `A` exactly when `A` is flat. -/
theorem exists_forall_mk_iff_isFlat :
    ∃ P : GaugeClasses I X n → Prop,
      ∀ A : Connection I X (specialUnitaryGroup (Fin n) ℂ), P (GaugeClasses.mk A) ↔ A.IsFlat :=
  ⟨Quot.lift (fun A : Connection I X (specialUnitaryGroup (Fin n) ℂ) => A.IsFlat) fun _ _ h =>
    propext (GaugeEquivalenceSanity.isFlat_iff_of_gaugeEquivalent_specialUnitaryGroup h),
    fun _ => Iff.rfl⟩

/-- For `n ≤ 1`, outside the range `n ≥ 2` of the source, the group `SU(n)` is trivial, the only
connection is the trivial one, and `F_X` is a point. -/
theorem nonempty_unique_gaugeClasses_of_le_one (hn : n ≤ 1) :
    Nonempty (Unique (GaugeClasses I X n)) := by
  have key : ∀ A A' : Connection I X (specialUnitaryGroup (Fin n) ℂ), A = A' := by
    intro A A'
    refine Connection.ext_apply fun x v => ?_
    interval_cases n
    · exact Subsingleton.elim _ _
    · rw [SUConnectionSanity.eq_zero_of_isSUConnection_one
          (SUConnectionSanity.isSUConnection_toFun A) x v,
        SUConnectionSanity.eq_zero_of_isSUConnection_one
          (SUConnectionSanity.isSUConnection_toFun A') x v]
  refine ⟨⟨⟨GaugeClasses.mk (Connection.trivial I X _)⟩, fun c => ?_⟩⟩
  obtain ⟨A, rfl⟩ := exists_mk_eq c
  rw [key A (Connection.trivial I X _)]
  rfl

end General

/-! ### The three-sphere -/

/-- On the unit sphere of `ℝ⁴`, a closed oriented three-manifold, the `SU(2)`-connection `J dx₁`
is not the trivial connection and gives the same point of `F_X`: the map from connections to
their classes is not injective.  Here `J` is the diagonal matrix of entries `i`, `-i`. -/
theorem exists_ne_trivial_mk_eq_sphere :
    ∃ A : Connection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ),
      (∀ x v, A x ![v] = mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      A ≠ Connection.trivial (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ) ∧
      GaugeClasses.mk (Connection.trivial (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ)) = GaugeClasses.mk A := by
  obtain ⟨A, hA, hne, h⟩ := GaugeEquivalenceSanity.exists_gaugeEquivalent_trivial_sphere
  exact ⟨A, hA, hne, (mk_eq_mk_iff_gaugeEquivalent _ _).2 h⟩

/-- On the unit sphere of `ℝ⁴` the `SU(2)`-connection `J dx₁ + K dx₂`, which is not flat, and the
trivial connection give two points of `F_X`.  Here `J` is the diagonal matrix of entries `i`,
`-i` and `K` is the rotation matrix. -/
theorem exists_mk_trivial_ne_mk_sphere :
    ∃ A : Connection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ),
      (∀ x v, A x ![v] =
        mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
            (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 2 •
            (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      GaugeClasses.mk (Connection.trivial (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ)) ≠ GaugeClasses.mk A := by
  obtain ⟨A, hA, h⟩ := GaugeEquivalenceSanity.exists_connection_sphere_not_gaugeEquivalent_trivial
  exact ⟨A, hA, fun e => h ((mk_eq_mk_iff_gaugeEquivalent _ _).1 e)⟩

/-- For the three-sphere and `SU(2)` the space `F_X` has more than one point. -/
theorem nontrivial_gaugeClasses_sphere :
    Nontrivial (GaugeClasses (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) := by
  obtain ⟨A, -, h⟩ := exists_mk_trivial_ne_mk_sphere
  exact ⟨⟨_, _, h⟩⟩

/-! ### The flat three-torus -/

/-- On the flat three-torus `ℝ³ / ℤ³`, a closed oriented three-manifold, the flat
`SU(2)`-connection `J dx₀` and the trivial connection give two points of `F_X`: two flat
connections need not have the same class.  Here `J` is the diagonal matrix of entries `i`,
`-i`. -/
theorem exists_isFlat_mk_trivial_ne_mk_flatTorus :
    ∃ A : Connection (𝓡 3) (Manifold.FlatTorus 3) (specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : Manifold.FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
        A q ![v] = v 0 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      A.IsFlat ∧
      GaugeClasses.mk (Connection.trivial (𝓡 3) (Manifold.FlatTorus 3)
        (specialUnitaryGroup (Fin 2) ℂ)) ≠ GaugeClasses.mk A := by
  obtain ⟨A, hA, hflat, h⟩ :=
    GaugeEquivalenceSanity.exists_connection_flatTorus_isFlat_not_gaugeEquivalent_trivial
  exact ⟨A, hA, hflat, fun e => h ((mk_eq_mk_iff_gaugeEquivalent _ _).1 e)⟩

/-- On the flat three-torus the `SU(2)`-connection `2π J dx₀` gives the point of `F_X` of the
trivial connection, through the gauge transformation `cos (2π x₀) + sin (2π x₀) J`, while
`J dx₀` does not. -/
theorem exists_mk_trivial_eq_mk_flatTorus :
    ∃ A : Connection (𝓡 3) (Manifold.FlatTorus 3) (specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : Manifold.FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] =
        (2 * Real.pi * v 0) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      GaugeClasses.mk (Connection.trivial (𝓡 3) (Manifold.FlatTorus 3)
        (specialUnitaryGroup (Fin 2) ℂ)) = GaugeClasses.mk A := by
  obtain ⟨A, hA, h⟩ := GaugeEquivalenceSanity.exists_gaugeEquivalent_trivial_flatTorus
  exact ⟨A, hA, (mk_eq_mk_iff_gaugeEquivalent _ _).2 h⟩

end

end Gauge.GaugeClassesSanity
