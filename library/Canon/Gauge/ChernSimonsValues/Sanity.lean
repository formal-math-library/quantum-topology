/-
Tests for the Chern–Simons values of flat connections.
-/
import Canon.Gauge.ChernSimonsValues
import Canon.Gauge.ChernSimons.Sanity
import Canon.Gauge.DynkinIndex.Sanity
import Canon.Gauge.SimpleGroup.Sanity
import Canon.Gauge.ChernSimonsValues.Witnesses.AlgHom
import Canon.Gauge.ChernSimonsValues.Witnesses.CompactSl2
import Canon.Gauge.ChernSimonsValues.Witnesses.Unitarian
import Canon.Lemmas.Gauge.ChernSimons.Classes
import Canon.Lemmas.Gauge.ChernSimons.Values
import Canon.Lemmas.Gauge.ChernSimonsBasicForm
import Canon.Lemmas.Gauge.DynkinIndexValues
import Canon.Lemmas.Gauge.ChernSimons.CylinderBoundary

/-!
# Tests for `Gauge.flatChernSimonsValues`

* The basic form: `Gauge.flatChernSimonsValues.basic` is the functional of the trace of matrices
  divided by the Dynkin index; it is the trace functional for `SU(m)`, whose index is `1`, and
  for a group of index `0`, such as `U(1)`; it vanishes on the trivial connection, changes sign
  with the orientation and is real for a compact group and for a group of unitary matrices.
* The basic form does not depend on the matrices: the `SO(3)`-connection on the torus that is
  the image of `t (I dx₀ + J dx₁ + K dx₂)` under the adjoint representation has
  `CS = -4 t³ / π²` for the trace of matrices and `-t³ / π²` in the basic form, the value of
  the `SU(2)`-connection.
* The classes on flat connections for any group of matrices,
  `Gauge.flatChernSimonsValues.ofGroup`: they contain `0`; the class of a real number `x` is
  one of them exactly when the functional of some flat connection is `x` plus an integer; for a
  compact group of matrices, and for a group of unitary matrices, the functional is a real
  number, so that every flat connection gives a class; for `SU(m)` they correspond to the
  classes in `ℂ / ℤ` of the trace functional; for a group whose Lie algebra is commutative the
  only one is `0`, although the functional is not zero on all connections, so that only flat
  connections count; for `SU(2)` over `ℝ³`, which is not compact, they are all of `ℝ / ℤ`.
* The values, `Gauge.flatChernSimonsValues`: for a compact, simple, simply connected group and a
  closed manifold of dimension three they are these classes, those of the functional of all the flat connections, and `0` is one of
  them; the Dynkin index `j` of such a group is at least `1`, so that the values are the classes
  of the real numbers `CS(A) / j`, with `CS(A)` the functional of the trace of matrices;
  for `SU(2)` they are the classes in `ℝ / ℤ` of the real numbers
  `1 / (8 π²) ∫ trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`, `A` flat, and correspond to the classes
  of these numbers in `ℂ / ℤ`; for any other group, such as `U(1)`, whose Lie algebra is
  commutative, and `SO(3)`, which is not simply connected, the set is empty, and so it is for
  `ℝ³`, for the cylinder over the torus and in other dimensions.
* The same group given by other matrices: an injective homomorphism `D` of matrix algebras
  which multiplies traces by `κ > 0` carries a compact, simple, simply connected group `G` to
  one of `κ` times its Dynkin index, multiplies the trace functional by `κ` and keeps the
  values; `SU(2)` given by the matrices `diag (g, g)` has index `2` and the values of `SU(2)`;
  a conjugate `S G S⁻¹` has the index and the values of `G`.
* Closed three-manifolds: on the three-sphere two gauge equivalent flat `SU(2)`-connections
  have the functionals `x` and `x + 1`, two numbers and one value; on real projective
  three-space the class `1 / 2` is a value of `SU(2)` for every orientation, so that the set of
  values is not `{0}`; there the flat connection of `SU(2)` given by the matrices `diag (g, g)`
  has the trace functional `1` or `-1`, and `1 / 2` or `-1 / 2` in the basic form.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The functional in the basic form is the functional of the trace of matrices divided by the
Dynkin index, when the index is not zero. -/
theorem flatChernSimonsValues_basic_of_dynkinIndex_ne_zero (o : Manifold.Orientation I M)
    (A : Connection I M G) (hG : dynkinIndex G ≠ 0) :
    flatChernSimonsValues.basic o A = chernSimons o A / dynkinIndex G := by
  unfold flatChernSimonsValues.basic
  rw [if_neg hG]

/-- Convention: for a group of Dynkin index `0`, such as a torus, the functional in the basic
form is the functional computed with the trace of matrices. -/
theorem flatChernSimonsValues_basic_of_dynkinIndex_eq_zero (o : Manifold.Orientation I M)
    (A : Connection I M G) (hG : dynkinIndex G = 0) :
    flatChernSimonsValues.basic o A = chernSimons o A := by
  unfold flatChernSimonsValues.basic
  rw [if_pos hG]

/-- **The basic form of `SU(m)` is the trace.**  For `SU(m)`, `m ≥ 2`, whose Dynkin index is
`1`, the functional in the basic form is the functional computed with the trace of matrices. -/
theorem flatChernSimonsValues_basic_specialUnitaryGroup {m : ℕ} (hm : 2 ≤ m)
    (o : Manifold.Orientation I M) (A : Connection I M (Matrix.specialUnitaryGroup (Fin m) ℂ)) :
    flatChernSimonsValues.basic o A = chernSimons o A := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have h1 := DynkinIndexSanity.dynkinIndex_specialUnitaryGroup (Fin m)
  rw [flatChernSimonsValues_basic_of_dynkinIndex_ne_zero o A (by rw [h1]; exact one_ne_zero), h1,
    Complex.ofReal_one, div_one]

/-- The trace functional is the Dynkin index times the functional in the basic form, when the
index is not zero. -/
theorem dynkinIndex_mul_flatChernSimonsValues_basic (o : Manifold.Orientation I M)
    (A : Connection I M G) (hG : dynkinIndex G ≠ 0) :
    (dynkinIndex G : ℂ) * flatChernSimonsValues.basic o A = chernSimons o A := by
  rw [flatChernSimonsValues_basic_of_dynkinIndex_ne_zero o A hG, mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.mpr hG

/-- The functional in the basic form vanishes whenever the functional of the trace does. -/
theorem flatChernSimonsValues_basic_eq_zero (o : Manifold.Orientation I M) (A : Connection I M G)
    (h : chernSimons o A = 0) : flatChernSimonsValues.basic o A = 0 := by
  unfold flatChernSimonsValues.basic
  split_ifs
  · exact h
  · rw [h, zero_div]

/-- The functional in the basic form vanishes on the trivial connection. -/
theorem flatChernSimonsValues_basic_trivial (o : Manifold.Orientation I M) :
    flatChernSimonsValues.basic o (Connection.trivial I M G) = 0 :=
  flatChernSimonsValues_basic_eq_zero o _ (chernSimons_trivial o)

/-- Reversing the orientation changes the sign of the functional in the basic form. -/
theorem flatChernSimonsValues_basic_neg_orientation (o : Manifold.Orientation I M)
    (A : Connection I M G) :
    flatChernSimonsValues.basic (-o) A = -flatChernSimonsValues.basic o A := by
  unfold flatChernSimonsValues.basic
  split_ifs
  · exact chernSimons_neg_orientation o A
  · rw [chernSimons_neg_orientation, neg_div]

/-- For a group of unitary matrices, such as `SU(n)`, the functional in the basic form is a
real number. -/
theorem flatChernSimonsValues_basic_mem_range_ofReal (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (o : Manifold.Orientation I M) (A : Connection I M G) :
    ∃ r : ℝ, flatChernSimonsValues.basic o A = r := by
  unfold flatChernSimonsValues.basic
  rw [chernSimons_eq_ofReal_of_le_unitaryGroup hG o A]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, (Complex.ofReal_div _ _).symm⟩

/-- **Compact groups.**  For a compact group of matrices the functional in the basic form is a
real number: the group preserves a positive definite Hermitian form, for which the matrices of
its Lie algebra are skew-Hermitian. -/
theorem flatChernSimonsValues_basic_mem_range_ofReal_of_isCompact
    (hG : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (o : Manifold.Orientation I M)
    (A : Connection I M G) : ∃ r : ℝ, flatChernSimonsValues.basic o A = r := by
  obtain ⟨r, hr⟩ := chernSimons_mem_range_ofReal_of_isCompact hG o A
  unfold flatChernSimonsValues.basic
  rw [hr]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, (Complex.ofReal_div _ _).symm⟩

end Basic

section Torus

open Manifold

/-- **An `SO(3)`-connection on the three-torus.**  The rotation group `SO(3)`, of Dynkin index
`4`, has a connection `A = t (X₀ dx₀ + X₁ dx₁ + X₂ dx₂)` on the flat torus whose value on `v` is
the infinitesimal rotation with coordinates `2 t v`.  It is the image of the `SU(2)`-connection
`t (I dx₀ + J dx₁ + K dx₂)` under the adjoint representation, in the basis `I`, `J`, `K`. -/
theorem exists_connection_flatTorus_rotationGroup (t : ℝ) :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)),
      ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
        A q ![v] = t •
          !![0, -(2 * (v 2 : ℂ)), 2 * (v 1 : ℂ);
            2 * (v 2 : ℂ), 0, -(2 * (v 0 : ℂ));
            -(2 * (v 1 : ℂ)), 2 * (v 0 : ℂ), 0] :=
  ⟨Connection.flatTorusLinear (t • so3Linear)
    (fun v => smul_mem_lieAlgebra (so3Linear_mem_lieAlgebra v) t),
    fun _ v => congrArg (t • ·) (so3Linear_apply_eq v)⟩

/-- The matrices of the `SO(3)`-connection are the images of those of the `SU(2)`-connection
under a homomorphism of Lie algebras: the commutator of the matrices `a I + b J + c K` of two
vectors `u`, `v` and the commutator of their infinitesimal rotations, with coordinates `2 u`
and `2 v`, are the matrix and the infinitesimal rotation of one vector, twice the vector product
of `u` and `v`. -/
theorem exists_commutator_su2Linear_so3Linear (u v : EuclideanSpace ℝ (Fin 3)) :
    ∃ w : EuclideanSpace ℝ (Fin 3),
      su2Linear u * su2Linear v - su2Linear v * su2Linear u = su2Linear w ∧
      so3Linear u * so3Linear v - so3Linear v * so3Linear u = so3Linear w := by
  refine ⟨!₂[2 * (u 1 * v 2 - u 2 * v 1), 2 * (u 2 * v 0 - u 0 * v 2),
    2 * (u 0 * v 1 - u 1 * v 0)], ?_, ?_⟩
  · simp only [su2Linear_apply]
    rw [su2Mat_commutator]
    simp
  · simp only [so3Linear_apply]
    rw [so3Mat_commutator]
    congr 1 <;> simp <;> ring

/-- **The basic form of `SO(3)` is a quarter of the trace.**  For the `SO(3)`-connection on the
flat torus whose value on `v` is the infinitesimal rotation with coordinates `2 t v`, the
functional computed with the trace of matrices is `-4 t ^ 3 / π²`, and the functional in the
basic form is `-t ^ 3 / π²`. -/
theorem flatChernSimonsValues_basic_flatTorus_rotationGroup (t : ℝ)
    (A : Connection (𝓡 3) (FlatTorus 3) ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = t •
        !![0, -(2 * (v 2 : ℂ)), 2 * (v 1 : ℂ);
          2 * (v 2 : ℂ), 0, -(2 * (v 0 : ℂ));
          -(2 * (v 1 : ℂ)), 2 * (v 0 : ℂ), 0]) :
    chernSimons (FlatTorus.orientation 3) A = ((-(4 * t ^ 3 / Real.pi ^ 2) : ℝ) : ℂ) ∧
      flatChernSimonsValues.basic (FlatTorus.orientation 3) A =
        ((-(t ^ 3 / Real.pi ^ 2) : ℝ) : ℂ) := by
  have hΛ : ∀ v, (t • so3Linear) v ∈ lieAlgebra ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) :=
    fun v => smul_mem_lieAlgebra (so3Linear_mem_lieAlgebra v) t
  have hAe : A = Connection.flatTorusLinear (t • so3Linear) hΛ :=
    Connection.ext_of_apply fun q v =>
      (hA q v).trans (congrArg (t • ·) (so3Linear_apply_eq v)).symm
  have h1 : chernSimons (FlatTorus.orientation 3) A = ((-(4 * t ^ 3 / Real.pi ^ 2) : ℝ) : ℂ) := by
    rw [hAe, chernSimons_flatTorusLinear_so3]
  refine ⟨h1, ?_⟩
  rw [flatChernSimonsValues_basic_of_dynkinIndex_ne_zero _ _
    (by rw [dynkinIndex_map_specialOrthogonalGroup_three]; norm_num), h1,
    dynkinIndex_map_specialOrthogonalGroup_three]
  push_cast
  ring

/-- **The basic form does not depend on the representation.**  The `SU(2)`-connection
`t (I dx₀ + J dx₁ + K dx₂)` on the flat torus and its image under the adjoint representation,
an `SO(3)`-connection, have the same functional in the basic form, while the functional
computed with the trace of matrices is four times as large for the second. -/
theorem flatChernSimonsValues_basic_flatTorus_rotationGroup_eq (t : ℝ)
    (A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = t •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)])
    (B : Connection (𝓡 3) (FlatTorus 3) ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)))
    (hB : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      B q ![v] = t •
        !![0, -(2 * (v 2 : ℂ)), 2 * (v 1 : ℂ);
          2 * (v 2 : ℂ), 0, -(2 * (v 0 : ℂ));
          -(2 * (v 1 : ℂ)), 2 * (v 0 : ℂ), 0]) :
    flatChernSimonsValues.basic (FlatTorus.orientation 3) B =
        flatChernSimonsValues.basic (FlatTorus.orientation 3) A ∧
      chernSimons (FlatTorus.orientation 3) B = 4 * chernSimons (FlatTorus.orientation 3) A := by
  rw [flatChernSimonsValues_basic_specialUnitaryGroup le_rfl, chernSimons_flatTorus_su2 t A hA,
    (flatChernSimonsValues_basic_flatTorus_rotationGroup t B hB).1,
    (flatChernSimonsValues_basic_flatTorus_rotationGroup t B hB).2]
  refine ⟨rfl, ?_⟩
  push_cast
  ring

end Torus

section Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ}

/-- The class `0`, that of the trivial connection, is a class of the Chern–Simons functional on
flat connections, for every group of matrices. -/
theorem zero_mem_flatChernSimonsValues_ofGroup (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
    (0 : AddCircle (1 : ℝ)) ∈ flatChernSimonsValues.ofGroup o G :=
  ⟨Connection.trivial I M G, 0, ConnectionSanity.isFlat_trivial, by
    rw [flatChernSimonsValues_basic_trivial, Complex.ofReal_zero], rfl⟩

/-- **Classes modulo the integers.**  The class of a real number `x` in `ℝ / ℤ` is a class of
the Chern–Simons functional on flat connections exactly when the functional of some flat
connection, in the basic form, is `x` plus an integer. -/
theorem coe_mem_flatChernSimonsValues_ofGroup_iff (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) (x : ℝ) :
    (x : AddCircle (1 : ℝ)) ∈ flatChernSimonsValues.ofGroup o G ↔
      ∃ (A : Connection I M G) (k : ℤ), A.IsFlat ∧ flatChernSimonsValues.basic o A = x + k := by
  constructor
  · rintro ⟨A, y, hA, hy, hyx⟩
    obtain ⟨k, hk⟩ := (coe_eq_coe_iff_exists_int y x).1 hyx
    refine ⟨A, -k, hA, ?_⟩
    rw [hy, hk]
    push_cast
    ring
  · rintro ⟨A, k, hA, hk⟩
    refine ⟨A, x + k, hA, ?_, (coe_eq_coe_iff_exists_int _ _).2 ⟨-k, ?_⟩⟩
    · rw [hk]
      push_cast
      rfl
    · push_cast
      ring

/-- **Groups of unitary matrices.**  For a group of unitary matrices, such as `SU(n)`, the
functional of every connection is a real number, so that every flat connection gives a class:
the classes are those in `ℝ / ℤ` of the functional, in the basic form, of the flat
connections. -/
theorem flatChernSimonsValues_ofGroup_of_le_unitaryGroup (o : Manifold.Orientation I M)
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) :
    flatChernSimonsValues.ofGroup o G =
      {c | ∃ A : Connection I M G, A.IsFlat ∧
        ((flatChernSimonsValues.basic o A).re : AddCircle (1 : ℝ)) = c} := by
  ext c
  constructor
  · rintro ⟨A, x, hA, hx, rfl⟩
    exact ⟨A, hA, by rw [hx, Complex.ofReal_re]⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨r, hr⟩ := flatChernSimonsValues_basic_mem_range_ofReal hG o A
    exact ⟨A, r, hA, hr, by rw [hr, Complex.ofReal_re]⟩

/-- **Compact groups.**  For a compact group of matrices the functional of every connection is
a real number, so that every flat connection gives a class: the classes are those in `ℝ / ℤ` of
the functional, in the basic form, of the flat connections. -/
theorem flatChernSimonsValues_ofGroup_of_isCompact (o : Manifold.Orientation I M)
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (hG : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) :
    flatChernSimonsValues.ofGroup o G =
      {c | ∃ A : Connection I M G, A.IsFlat ∧
        ((flatChernSimonsValues.basic o A).re : AddCircle (1 : ℝ)) = c} := by
  ext c
  constructor
  · rintro ⟨A, x, hA, hx, rfl⟩
    exact ⟨A, hA, by rw [hx, Complex.ofReal_re]⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨r, hr⟩ := flatChernSimonsValues_basic_mem_range_ofReal_of_isCompact hG o A
    exact ⟨A, r, hA, hr, by rw [hr, Complex.ofReal_re]⟩

/-- **The trace functional of `SU(m)`.**  For `SU(m)`, `m ≥ 2`, the basic form is the trace of
matrices: the classes are those in `ℝ / ℤ` of the real numbers
`1 / (8 π²) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`, for the flat connections `A`. -/
theorem flatChernSimonsValues_ofGroup_specialUnitaryGroup {m : ℕ} (hm : 2 ≤ m)
    (o : Manifold.Orientation I M) :
    flatChernSimonsValues.ofGroup o (Matrix.specialUnitaryGroup (Fin m) ℂ) =
      {c | ∃ A : Connection I M (Matrix.specialUnitaryGroup (Fin m) ℂ), A.IsFlat ∧
        ((chernSimons o A).re : AddCircle (1 : ℝ)) = c} := by
  rw [flatChernSimonsValues_ofGroup_of_le_unitaryGroup o
    Matrix.specialUnitaryGroup_le_unitaryGroup]
  ext c
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, hA, by rw [flatChernSimonsValues_basic_specialUnitaryGroup hm]⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, hA, by rw [flatChernSimonsValues_basic_specialUnitaryGroup hm]⟩

/-- For `SU(m)`, `m ≥ 2`, the classes correspond to those in `ℂ / ℤ` of the complex functional
formed with the trace of matrices: the class of a real number `x` in `ℝ / ℤ` is a class on flat
connections exactly when the class of `x` in `ℂ / ℤ` is that of the functional of a flat
connection. -/
theorem coe_mem_flatChernSimonsValues_ofGroup_specialUnitaryGroup_iff {m : ℕ} (hm : 2 ≤ m)
    (o : Manifold.Orientation I M) (x : ℝ) :
    (x : AddCircle (1 : ℝ)) ∈
        flatChernSimonsValues.ofGroup o (Matrix.specialUnitaryGroup (Fin m) ℂ) ↔
      ∃ A : Connection I M (Matrix.specialUnitaryGroup (Fin m) ℂ), A.IsFlat ∧
        (chernSimons o A : AddCircle (1 : ℂ)) = ((x : ℂ) : AddCircle (1 : ℂ)) := by
  constructor
  · rintro ⟨A, y, hA, hy, hyx⟩
    rw [flatChernSimonsValues_basic_specialUnitaryGroup hm] at hy
    exact ⟨A, hA, (coe_eq_coe_ofReal_iff _ _).2 ⟨y, hy, hyx⟩⟩
  · rintro ⟨A, hA, h⟩
    obtain ⟨y, hy, hyx⟩ := (coe_eq_coe_ofReal_iff _ _).1 h
    exact ⟨A, y, hA, by rw [flatChernSimonsValues_basic_specialUnitaryGroup hm, hy], hyx⟩

/-- For a group whose Lie algebra is commutative, such as a torus, the Chern–Simons functional
vanishes on all flat connections. -/
theorem flatChernSimonsValues_ofGroup_of_commute (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
    (hG : ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, X * Y = Y * X) :
    flatChernSimonsValues.ofGroup o G = {0} := by
  ext c
  constructor
  · rintro ⟨A, x, hA, hx, rfl⟩
    rw [flatChernSimonsValues_basic_eq_zero o A (chernSimons_of_isFlat_of_commute o hA fun x u v =>
      hG _ (A.mem_lieAlgebra' x ![u]) _ (A.mem_lieAlgebra' x ![v]))] at hx
    rw [Complex.ofReal_eq_zero.1 hx.symm]
    rfl
  · rintro rfl
    exact zero_mem_flatChernSimonsValues_ofGroup o G

/-- For a group of complex numbers, such as `U(1)`, the only class of the Chern–Simons
functional on flat connections is `0`. -/
theorem flatChernSimonsValues_ofGroup_fin_one (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin 1) (Fin 1) ℂ)) : flatChernSimonsValues.ofGroup o G = {0} :=
  flatChernSimonsValues_ofGroup_of_commute o G fun X _ Y _ => mul_comm_of_fin_one X Y

/-- Reversing the orientation replaces the classes of the Chern–Simons functional on flat
connections by their negatives. -/
theorem flatChernSimonsValues_ofGroup_neg_orientation (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
    flatChernSimonsValues.ofGroup (-o) G = {c | -c ∈ flatChernSimonsValues.ofGroup o G} := by
  ext c
  constructor
  · rintro ⟨A, x, hA, hx, rfl⟩
    refine ⟨A, -x, hA, ?_, by rw [AddCircle.coe_neg]⟩
    rw [flatChernSimonsValues_basic_neg_orientation] at hx
    rw [Complex.ofReal_neg, ← hx, neg_neg]
  · rintro ⟨A, x, hA, hx, h⟩
    refine ⟨A, -x, hA, ?_, ?_⟩
    · rw [flatChernSimonsValues_basic_neg_orientation, hx, Complex.ofReal_neg]
    · rw [AddCircle.coe_neg, h, neg_neg]

/-- Convention: on a manifold whose dimension is not three the only class is `0`. -/
theorem flatChernSimonsValues_ofGroup_of_finrank_ne (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) (h : Module.finrank ℝ E ≠ 3) :
    flatChernSimonsValues.ofGroup o G = {0} := by
  ext c
  constructor
  · rintro ⟨A, x, -, hx, rfl⟩
    rw [flatChernSimonsValues_basic_eq_zero o A (chernSimons_of_finrank_ne o A h)] at hx
    rw [Complex.ofReal_eq_zero.1 hx.symm]
    rfl
  · rintro rfl
    exact zero_mem_flatChernSimonsValues_ofGroup o G

/-- A larger group with the same Dynkin index has more flat connections, hence more classes;
for instance `U(m)` has all the classes of `SU(m)`. -/
theorem flatChernSimonsValues_ofGroup_mono (o : Manifold.Orientation I M)
    {G G' : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (h : G ≤ G')
    (hj : dynkinIndex G = dynkinIndex G') :
    flatChernSimonsValues.ofGroup o G ⊆ flatChernSimonsValues.ofGroup o G' := by
  rintro c ⟨A, x, hA, hx, rfl⟩
  refine ⟨⟨A.toFun, A.smooth', fun x v t => h (A.mem_lieAlgebra' x v t)⟩, x, hA, ?_, rfl⟩
  rw [← hx]
  unfold flatChernSimonsValues.basic
  rw [hj]
  rfl

/-- Only flat connections count: over `ℝ³` there is a `U(1)`-connection whose Chern–Simons
functional is `1 / 2`, both with the trace of matrices and, the Dynkin index of `U(1)` being
`0`, in the form used for the values; the class of `1 / 2` is not a class on flat
connections. -/
theorem exists_connection_not_mem_flatChernSimonsValues_ofGroup :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.unitaryGroup (Fin 1) ℂ),
      chernSimons (Manifold.Orientation.euclidean 3) A = 1 / 2 ∧
      flatChernSimonsValues.basic (Manifold.Orientation.euclidean 3) A = 1 / 2 ∧
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∉
        flatChernSimonsValues.ofGroup (Manifold.Orientation.euclidean 3)
          (Matrix.unitaryGroup (Fin 1) ℂ) := by
  obtain ⟨A, hval⟩ := exists_connection_unitaryGroup_one_chernSimons_eq_half
  have hbasic : flatChernSimonsValues.basic (Manifold.Orientation.euclidean 3) A = 1 / 2 := by
    rw [flatChernSimonsValues_basic_of_dynkinIndex_eq_zero _ _
      dynkinIndex_unitaryGroup_fin_one, hval]
  refine ⟨A, hval, hbasic, ?_⟩
  rw [flatChernSimonsValues_ofGroup_fin_one, Set.mem_singleton_iff]
  exact coe_one_half_ne_zero

/-- **A group that is not abelian.**  Over `ℝ³`, which is not compact, every class in `ℝ / ℤ`
is a class of the Chern–Simons functional on flat `SU(2)`-connections: a flat connection need
not have an integral value there. -/
theorem flatChernSimonsValues_ofGroup_euclidean_specialUnitaryGroup :
    flatChernSimonsValues.ofGroup (Manifold.Orientation.euclidean 3)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨A, hA, hc⟩ := exists_connection_isFlat_chernSimons_eq t
  exact ⟨A, t, hA, by rw [flatChernSimonsValues_basic_specialUnitaryGroup le_rfl, hc], rfl⟩

end Values

section Notion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ}

/-- For a compact, simple, simply connected group and a closed manifold of dimension three the
values are the classes of the functional in the basic form on the flat connections. -/
theorem flatChernSimonsValues_eq_ofGroup (o : Manifold.Orientation I M)
    (hM : CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3)
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : IsCompactSimplyConnectedSimple G) :
    flatChernSimonsValues o G = flatChernSimonsValues.ofGroup o G :=
  Set.ext fun _ => (and_iff_right hG).trans (and_iff_right hM)

/-- Convention: for a manifold that is not a closed manifold of dimension three the set of
values is empty. -/
theorem flatChernSimonsValues_eq_empty_of_not_closed (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
    (hM : ¬ (CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3)) :
    flatChernSimonsValues o G = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => hM h.2.1

/-- Convention: for a group of matrices that is not a compact, simple, simply connected Lie
group the set of values is empty. -/
theorem flatChernSimonsValues_eq_empty (o : Manifold.Orientation I M)
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : ¬ IsCompactSimplyConnectedSimple G) :
    flatChernSimonsValues o G = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => hG h.1

/-- **The distinguished value.**  The class `0`, the value of the trivial connection, is a value
exactly when the group is a compact, simple, simply connected Lie group and the manifold is
closed of dimension three. -/
theorem zero_mem_flatChernSimonsValues_iff (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
    (0 : AddCircle (1 : ℝ)) ∈ flatChernSimonsValues o G ↔ IsCompactSimplyConnectedSimple G ∧
      CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3 :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, zero_mem_flatChernSimonsValues_ofGroup o G⟩⟩

/-- Over a closed manifold of dimension three the set of values is empty only for a group that is
not a compact, simple, simply connected Lie group. -/
theorem flatChernSimonsValues_eq_empty_iff (o : Manifold.Orientation I M)
    (hM : CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
    flatChernSimonsValues o G = ∅ ↔ ¬ IsCompactSimplyConnectedSimple G :=
  ⟨fun h hG => Set.notMem_empty _ (h ▸ (zero_mem_flatChernSimonsValues_iff o G).2 ⟨hG, hM⟩),
    flatChernSimonsValues_eq_empty o⟩

/-- **The source's values for `SU(2)`.**  The group `SU(2)` is compact, simple and simply
connected, its basic form is the trace of matrices, and its Chern–Simons functional is a real
number: the values are the classes in `ℝ / ℤ` of the real numbers
`1 / (8 π²) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`, for the flat `SU(2)`-connections `A`. -/
theorem flatChernSimonsValues_specialUnitaryGroup_two (o : Manifold.Orientation I M)
    (hM : CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3) :
    flatChernSimonsValues o (Matrix.specialUnitaryGroup (Fin 2) ℂ) =
      {c | ∃ A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat ∧
        ((chernSimons o A).re : AddCircle (1 : ℝ)) = c} := by
  rw [flatChernSimonsValues_eq_ofGroup o hM
    SimpleGroupSanity.isCompactSimplyConnectedSimple_specialUnitaryGroup_two,
    flatChernSimonsValues_ofGroup_specialUnitaryGroup le_rfl]

/-- For `SU(2)` the values correspond to the classes in `ℂ / ℤ` of the complex functional formed
with the trace of matrices: the class of a real number `x` in `ℝ / ℤ` is a value exactly when
the class of `x` in `ℂ / ℤ` is that of the functional of a flat connection. -/
theorem coe_mem_flatChernSimonsValues_specialUnitaryGroup_two_iff
    (o : Manifold.Orientation I M)
    (hM : CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3) (x : ℝ) :
    (x : AddCircle (1 : ℝ)) ∈ flatChernSimonsValues o (Matrix.specialUnitaryGroup (Fin 2) ℂ) ↔
      ∃ A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat ∧
        (chernSimons o A : AddCircle (1 : ℂ)) = ((x : ℂ) : AddCircle (1 : ℂ)) := by
  rw [flatChernSimonsValues_eq_ofGroup o hM
    SimpleGroupSanity.isCompactSimplyConnectedSimple_specialUnitaryGroup_two,
    coe_mem_flatChernSimonsValues_ofGroup_specialUnitaryGroup_iff le_rfl]

/-- **The source's values for `SU(m)`.**  For `SU(m)`, `m ≥ 2`, a compact, simple, simply
connected group, the values are the classes in `ℝ / ℤ` of the real numbers
`1 / (8 π²) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`, for the flat connections `A`, and they
correspond to the classes of these numbers in `ℂ / ℤ`. -/
theorem flatChernSimonsValues_specialUnitaryGroup {m : ℕ} (hm : 2 ≤ m)
    (hG : IsCompactSimplyConnectedSimple (Matrix.specialUnitaryGroup (Fin m) ℂ))
    (o : Manifold.Orientation I M)
    (hM : CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3) :
    flatChernSimonsValues o (Matrix.specialUnitaryGroup (Fin m) ℂ) =
        {c | ∃ A : Connection I M (Matrix.specialUnitaryGroup (Fin m) ℂ), A.IsFlat ∧
          ((chernSimons o A).re : AddCircle (1 : ℝ)) = c} ∧
      ∀ x : ℝ, (x : AddCircle (1 : ℝ)) ∈
          flatChernSimonsValues o (Matrix.specialUnitaryGroup (Fin m) ℂ) ↔
        ∃ A : Connection I M (Matrix.specialUnitaryGroup (Fin m) ℂ), A.IsFlat ∧
          (chernSimons o A : AddCircle (1 : ℂ)) = ((x : ℂ) : AddCircle (1 : ℂ)) := by
  rw [flatChernSimonsValues_eq_ofGroup o hM hG]
  exact ⟨flatChernSimonsValues_ofGroup_specialUnitaryGroup hm o,
    coe_mem_flatChernSimonsValues_ofGroup_specialUnitaryGroup_iff hm o⟩

/-- The circle group `U(1)` has no Chern–Simons values: its Lie algebra is commutative, so that
it is not simple. -/
theorem flatChernSimonsValues_unitaryGroup_one (o : Manifold.Orientation I M) :
    flatChernSimonsValues o (Matrix.unitaryGroup (Fin 1) ℂ) = ∅ :=
  flatChernSimonsValues_eq_empty o
    SimpleGroupSanity.not_isCompactSimplyConnectedSimple_unitaryGroup_one

/-- The rotation group `SO(3)` has no Chern–Simons values: it is compact and simple, and it is
not simply connected. -/
theorem flatChernSimonsValues_rotationGroup (o : Manifold.Orientation I M) :
    flatChernSimonsValues o ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) =
        ∅ :=
  flatChernSimonsValues_eq_empty o
    SimpleGroupSanity.not_isCompactSimplyConnectedSimple_specialOrthogonalGroup_three

/-- Reversing the orientation replaces the values of the Chern–Simons functional on flat
connections by their negatives. -/
theorem flatChernSimonsValues_neg_orientation (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
    flatChernSimonsValues (-o) G = {c | -c ∈ flatChernSimonsValues o G} := by
  ext c
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [flatChernSimonsValues_ofGroup_neg_orientation]
  rfl

/-- Convention: on a manifold whose dimension is not three there are no values; the classes of
the functional would reduce to `0` there. -/
theorem flatChernSimonsValues_of_finrank_ne (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) (h : Module.finrank ℝ E ≠ 3) :
    flatChernSimonsValues o G = ∅ ∧ flatChernSimonsValues.ofGroup o G = {0} :=
  ⟨flatChernSimonsValues_eq_empty_of_not_closed o G fun hM => h hM.2.2,
    flatChernSimonsValues_ofGroup_of_finrank_ne o G h⟩

/-- **Every flat connection has a value.**  The functional of every connection of a compact,
simple, simply connected group of matrices is a real number, and the values are the classes in
`ℝ / ℤ` of the functional, in the basic form, of all the flat connections. -/
theorem flatChernSimonsValues_eq (o : Manifold.Orientation I M)
    (hM : CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3)
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : IsCompactSimplyConnectedSimple G) :
    (∀ A : Connection I M G, ∃ r : ℝ, flatChernSimonsValues.basic o A = r) ∧
      flatChernSimonsValues o G =
        {c | ∃ A : Connection I M G, A.IsFlat ∧
          ((flatChernSimonsValues.basic o A).re : AddCircle (1 : ℝ)) = c} := by
  refine ⟨flatChernSimonsValues_basic_mem_range_ofReal_of_isCompact hG.isCompact o, ?_⟩
  rw [flatChernSimonsValues_eq_ofGroup o hM hG,
    flatChernSimonsValues_ofGroup_of_isCompact o hG.isCompact]

/-- **The Dynkin index of a compact, simple, simply connected group is at least `1`.**  The
complexified Lie algebra of such a group contains an `sl₂`-triple, so that the convention for
the index `0` never applies to it: the functional in the basic form of every connection is the
functional of the trace of matrices divided by the index. -/
theorem flatChernSimonsValues_basic_eq_div (o : Manifold.Orientation I M)
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : IsCompactSimplyConnectedSimple G)
    (A : Connection I M G) :
    1 ≤ dynkinIndex G ∧
      flatChernSimonsValues.basic o A = chernSimons o A / dynkinIndex G := by
  have h1 := one_le_dynkinIndex_of_isCompact hG.isCompact hG.exists_mul_ne_mul
  exact ⟨h1, flatChernSimonsValues_basic_of_dynkinIndex_ne_zero o A
    (zero_lt_one.trans_le h1).ne'⟩

/-- **The values in terms of the trace of matrices.**  For a compact, simple, simply connected
group `G` the values are the classes in `ℝ / ℤ` of the real numbers `CS(A) / j`, where `A` runs
through the flat connections, `CS(A)` is the functional of the trace of matrices, a real number,
and `j ≥ 1` is the Dynkin index of `G`. -/
theorem flatChernSimonsValues_eq_setOf_div (o : Manifold.Orientation I M)
    (hM : CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3)
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : IsCompactSimplyConnectedSimple G) :
    flatChernSimonsValues o G =
      {c | ∃ A : Connection I M G, A.IsFlat ∧
        (((chernSimons o A).re / dynkinIndex G : ℝ) : AddCircle (1 : ℝ)) = c} := by
  rw [(flatChernSimonsValues_eq o hM hG).2]
  ext c
  refine exists_congr fun A => and_congr_right fun _ => ?_
  rw [(flatChernSimonsValues_basic_eq_div o hG A).2, Complex.div_ofReal_re]

/-- **A manifold that is not compact.**  Over `ℝ³` every class in `ℝ / ℤ` is the class of the
functional of a flat `SU(2)`-connection: the functional has no meaning modulo the integers
there, and the set of values is empty. -/
theorem flatChernSimonsValues_euclidean_specialUnitaryGroup :
    flatChernSimonsValues (Manifold.Orientation.euclidean 3)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ) = ∅ ∧
      flatChernSimonsValues.ofGroup (Manifold.Orientation.euclidean 3)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ) = Set.univ :=
  ⟨flatChernSimonsValues_eq_empty_of_not_closed _ _
      fun hM => @not_compactSpace_iff.2 inferInstance hM.1,
    flatChernSimonsValues_ofGroup_euclidean_specialUnitaryGroup⟩

/-- **A compact manifold with boundary.**  The cylinder `[0, 1] × T²` is no closed manifold, and
it has no Chern–Simons values. -/
theorem flatChernSimonsValues_cylinder (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
    flatChernSimonsValues (BordismB.cylinder BordismB.flatTorus).orientation G = ∅ :=
  flatChernSimonsValues_eq_empty_of_not_closed _ _ fun hM =>
    haveI : Nonempty BordismB.flatTorus.carrier := ⟨(0 : Manifold.FlatTorus 2)⟩
    BordismB.boundary_cylinder_ne_empty _ hM.2.1

end Notion

section Representation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n m : ℕ}

/-- **The same group given by other matrices: the trace functional.**  Let `D` be an injective
homomorphism of algebras from the `n × n` to the `m × m` complex matrices which multiplies
traces by `κ`, such as `X ↦ diag (X, X)` with `κ = 2`.  A connection `A` of a group `G` gives
the connection `D ∘ A` of the group `D(G)`, which is flat exactly when `A` is, and whose
Chern–Simons functional, computed with the trace of matrices, is `κ` times that of `A`: the
functional of the trace depends on the matrices by which the group is given. -/
theorem exists_connection_map_algHom
    (D : Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ) (hD : Function.Injective D)
    {κ : ℝ} (hκ : ∀ X, (D X).trace = κ * X.trace) (o : Manifold.Orientation I M)
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (A : Connection I M G) :
    ∃ B : Connection I M (G.map D),
      (∀ (x : M) (v : Fin 1 → TangentSpace I x), B x v = D (A x v)) ∧
        (B.IsFlat ↔ A.IsFlat) ∧ chernSimons o B = κ * chernSimons o A :=
  ⟨A.mapAlgHom hD, fun _ _ => rfl, Connection.isFlat_mapAlgHom_iff hD A,
    chernSimons_mapAlgHom hD hκ o A⟩

/-- **The values do not depend on the matrices by which the group is given.**  Let `D` be an
injective homomorphism of algebras from the `n × n` to the `m × m` complex matrices which
multiplies traces by `κ > 0`, and let `G` be a compact, simple, simply connected group of
`n × n` matrices whose Dynkin index is not zero.  The group `D(G)` of `m × m` matrices is
compact, simple and simply connected, its Dynkin index is `κ` times that of `G`, and its
Chern–Simons values are those of `G`. -/
theorem flatChernSimonsValues_map_algHom
    (D : Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ) (hD : Function.Injective D)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : ∀ X, (D X).trace = κ * X.trace)
    (o : Manifold.Orientation I M) {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (hG : IsCompactSimplyConnectedSimple G) (hj : dynkinIndex G ≠ 0) :
    IsCompactSimplyConnectedSimple (G.map D) ∧ dynkinIndex (G.map D) = κ * dynkinIndex G ∧
      flatChernSimonsValues o (G.map D) = flatChernSimonsValues o G := by
  refine ⟨hG.map_algHom hD, dynkinIndex_map_algHom hD hκ0 hκ G, ?_⟩
  refine Set.ext fun c => ?_
  simp only [flatChernSimonsValues, Set.mem_ofPred_eq, hG, hG.map_algHom hD, true_and,
    flatChernSimonsValues_ofGroup_map_algHom hD hκ0 hκ o G hj]

/-- **`SU(2)` given by block diagonal matrices.**  The group of the matrices `diag (g, g)`, for
`g` in `SU(2)`, is a compact, simple, simply connected group of `4 × 4` matrices, of Dynkin
index `2`, and its Chern–Simons values are those of `SU(2)`. -/
theorem exists_algHom_fromBlocks_flatChernSimonsValues (o : Manifold.Orientation I M) :
    ∃ D : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      (∀ X, D X = Matrix.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) finSumFinEquiv
        (Matrix.fromBlocks X 0 0 X)) ∧
      IsCompactSimplyConnectedSimple ((Matrix.specialUnitaryGroup (Fin 2) ℂ).map D) ∧
      dynkinIndex ((Matrix.specialUnitaryGroup (Fin 2) ℂ).map D) = 2 ∧
      flatChernSimonsValues o ((Matrix.specialUnitaryGroup (Fin 2) ℂ).map D) =
        flatChernSimonsValues o (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  have h1 : dynkinIndex (Matrix.specialUnitaryGroup (Fin 2) ℂ) = 1 :=
    DynkinIndexSanity.dynkinIndex_specialUnitaryGroup (Fin 2)
  obtain ⟨hG, hj, hv⟩ := flatChernSimonsValues_map_algHom doubleAlgHom doubleAlgHom_injective
    two_pos trace_doubleAlgHom o
    SimpleGroupSanity.isCompactSimplyConnectedSimple_specialUnitaryGroup_two
    (by rw [h1]; exact one_ne_zero)
  exact ⟨doubleAlgHom, doubleAlgHom_apply, hG, by rw [hj, h1, mul_one], hv⟩

/-- **Conjugate groups.**  Let `S` be an invertible matrix with inverse `T`, and let `G` be a
compact, simple, simply connected group of matrices whose Dynkin index is not zero.  The
conjugate group, of the matrices `S g T` for `g` in `G`, which need not consist of unitary
matrices when `G` does, is compact, simple and simply connected, and it has the Dynkin index
and the Chern–Simons values of `G`. -/
theorem exists_algHom_conj_flatChernSimonsValues {S T : Matrix (Fin n) (Fin n) ℂ}
    (hST : S * T = 1) (hTS : T * S = 1) (o : Manifold.Orientation I M)
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : IsCompactSimplyConnectedSimple G)
    (hj : dynkinIndex G ≠ 0) :
    ∃ D : Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      (∀ X, D X = S * X * T) ∧ IsCompactSimplyConnectedSimple (G.map D) ∧
      dynkinIndex (G.map D) = dynkinIndex G ∧
      flatChernSimonsValues o (G.map D) = flatChernSimonsValues o G := by
  obtain ⟨h1, h2, h3⟩ := flatChernSimonsValues_map_algHom (conjAlgHom hST hTS)
    (conjAlgHom_injective hST hTS) one_pos (trace_conjAlgHom hST hTS) o hG hj
  exact ⟨conjAlgHom hST hTS, conjAlgHom_apply hST hTS, h1, by rw [h2, one_mul], h3⟩

end Representation

section Closed

open Metric
open scoped Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- **Why the values are classes modulo the integers.**  On the three-sphere with the standard
orientation there are two gauge equivalent flat `SU(2)`-connections whose Chern–Simons
functionals are real numbers `x` and `x + 1`.  They are different numbers and define one class
in `ℝ / ℤ`, a value: the reduction modulo the integers makes the value gauge invariant here,
and a reduction modulo a larger period would not. -/
theorem exists_gaugeEquivalent_flatChernSimonsValues_basic_eq_add_one
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
    (ho : IsStandardSphereOrientation o) :
    ∃ (A B : Connection (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (x : ℝ), A.IsFlat ∧ B.IsFlat ∧ GaugeEquivalent A B ∧
        flatChernSimonsValues.basic o A = x ∧
        flatChernSimonsValues.basic o B = (x + 1 : ℝ) ∧
        (x : AddCircle (1 : ℝ)) = ((x + 1 : ℝ) : AddCircle (1 : ℝ)) ∧
        (x : AddCircle (1 : ℝ)) ∈
          flatChernSimonsValues o (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  obtain ⟨A, B, hA, hB, hAB, h1, -, -⟩ := exists_gaugeEquivalent_chernSimons_eq_add_one o ho
  obtain ⟨x, hx⟩ := flatChernSimonsValues_basic_mem_range_ofReal
    Matrix.specialUnitaryGroup_le_unitaryGroup o A
  refine ⟨A, B, x, hA, hB, hAB, hx, ?_, (coe_eq_coe_iff_exists_int _ _).2 ⟨1, by push_cast; ring⟩,
    SimpleGroupSanity.isCompactSimplyConnectedSimple_specialUnitaryGroup_two,
    ⟨inferInstance, ModelWithCorners.Boundaryless.boundary_eq_empty, finrank_euclideanSpace_fin⟩,
    A, x, hA, hx, rfl⟩
  rw [flatChernSimonsValues_basic_specialUnitaryGroup le_rfl, h1,
    ← flatChernSimonsValues_basic_specialUnitaryGroup le_rfl o A, hx]
  push_cast
  rfl

/-- **A closed three-manifold with a value that is not an integer.**  For every orientation of
real projective three-space, the class of `1 / 2` in `ℝ / ℤ` is a value of the Chern–Simons
functional on flat `SU(2)`-connections: it is the value of a connection whose pull-back to the
three-sphere is `x⁻¹ dx`, and whose functional is `1 / 2` or `-1 / 2` according to the
orientation. -/
theorem half_mem_flatChernSimonsValues_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) :
    ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∈
      flatChernSimonsValues o (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  refine ⟨SimpleGroupSanity.isCompactSimplyConnectedSimple_specialUnitaryGroup_two,
    ⟨inferInstance, ModelWithCorners.Boundaryless.boundary_eq_empty, finrank_euclideanSpace_fin⟩,
    ?_⟩
  rcases MaurerCartan.chernSimons_quotientForm_signSubgroup o with h | h
  · exact ⟨_, 1 / 2, MaurerCartan.isFlat_quotientForm _, by
      rw [flatChernSimonsValues_basic_specialUnitaryGroup le_rfl, h]
      norm_num, rfl⟩
  · exact ⟨_, -(1 / 2), MaurerCartan.isFlat_quotientForm _, by
      rw [flatChernSimonsValues_basic_specialUnitaryGroup le_rfl, h]
      norm_num, coe_neg_one_half⟩

/-- On real projective three-space the Chern–Simons functional of flat `SU(2)`-connections has a
non-zero value: the set of values is not `{0}`. -/
theorem flatChernSimonsValues_projectiveSpace_ne
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) :
    flatChernSimonsValues o (Matrix.specialUnitaryGroup (Fin 2) ℂ) ≠ {0} := fun h =>
  coe_one_half_ne_zero
    (Set.mem_singleton_iff.1 (h ▸ half_mem_flatChernSimonsValues_projectiveSpace o))

/-- **A flat class for a group of Dynkin index `2`.**  Give `SU(2)` by the block diagonal
matrices `diag (g, g)`.  On real projective three-space it has a flat connection whose
Chern–Simons functional computed with the trace of matrices is `1` or `-1`, an integer, while
its functional in the basic form is `1 / 2` or `-1 / 2`, and the class of `1 / 2` is a value of
this group: the division by the Dynkin index is needed. -/
theorem exists_connection_fromBlocks_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
      (B : Connection (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)
        ((Matrix.specialUnitaryGroup (Fin 2) ℂ).map D)),
      (∀ X, D X = Matrix.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) finSumFinEquiv
        (Matrix.fromBlocks X 0 0 X)) ∧
      B.IsFlat ∧ (chernSimons o B = 1 ∨ chernSimons o B = -1) ∧
      (flatChernSimonsValues.basic o B = 1 / 2 ∨
        flatChernSimonsValues.basic o B = -(1 / 2)) ∧
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∈
        flatChernSimonsValues o ((Matrix.specialUnitaryGroup (Fin 2) ℂ).map D) := by
  have h1 : dynkinIndex (Matrix.specialUnitaryGroup (Fin 2) ℂ) = 1 :=
    DynkinIndexSanity.dynkinIndex_specialUnitaryGroup (Fin 2)
  have hj : dynkinIndex (Matrix.specialUnitaryGroup (Fin 2) ℂ) ≠ 0 := by
    rw [h1]
    exact one_ne_zero
  have hbasic := flatChernSimonsValues_basic_mapAlgHom doubleAlgHom_injective two_pos
    trace_doubleAlgHom o (MaurerCartan.quotientForm Quaternion.signSubgroup) hj
  rw [flatChernSimonsValues_basic_specialUnitaryGroup le_rfl] at hbasic
  have hcs := chernSimons_mapAlgHom doubleAlgHom_injective trace_doubleAlgHom o
    (MaurerCartan.quotientForm Quaternion.signSubgroup)
  refine ⟨doubleAlgHom, (MaurerCartan.quotientForm Quaternion.signSubgroup).mapAlgHom
    doubleAlgHom_injective, doubleAlgHom_apply,
    (Connection.isFlat_mapAlgHom_iff doubleAlgHom_injective _).2
      (MaurerCartan.isFlat_quotientForm _), ?_, ?_, ?_⟩
  · rcases MaurerCartan.chernSimons_quotientForm_signSubgroup o with h | h
    · left
      rw [hcs, h]
      norm_num
    · right
      rw [hcs, h]
      norm_num
  · rw [hbasic]
    exact MaurerCartan.chernSimons_quotientForm_signSubgroup o
  · rw [(flatChernSimonsValues_map_algHom doubleAlgHom doubleAlgHom_injective two_pos
      trace_doubleAlgHom o
      SimpleGroupSanity.isCompactSimplyConnectedSimple_specialUnitaryGroup_two hj).2.2]
    exact half_mem_flatChernSimonsValues_projectiveSpace o

end Closed

section BasicForm

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The values are the classes of the numbers `1 / (8 π²) ∫_M B (A ∧ dA + (2 / 3) A ∧ A ∧ A)`, for
the invariant form `B` of the complexified Lie algebra `L` in which the long roots have square
length `2`.  The bilinear map `β` of all matrices continues `B`. -/
theorem flatChernSimonsValues_eq_longRootForm (hG : IsCompactSimplyConnectedSimple G)
    (hM : CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) {L : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    [LieAlgebra.IsSimple ℂ L] (hL : L.toSubmodule = Submodule.span ℂ (lieAlgebra G))
    {T : LieSubalgebra ℂ L} {B : LinearMap.BilinForm ℂ L} (hB : T.IsLongRootNormalized B)
    {β : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ}
    (hβ : ∀ X Y : L, β X Y = B X Y) :
    flatChernSimonsValues o G = {c | ∃ (A : Connection I M G) (x : ℝ), A.IsFlat ∧
      1 / (8 * Real.pi ^ 2) * Manifold.integral I o
        (Manifold.wedgeOne I β A.toFun (Manifold.extDeriv I A.toFun) +
          (2 / 3 : ℝ) • Manifold.wedgeOne I β A.toFun
            (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun A.toFun)) = x ∧
      (x : AddCircle (1 : ℝ)) = c} :=
  flatChernSimonsValues_eq_of_isLongRootNormalized hG hM o hL hB hβ

end BasicForm

end Gauge
