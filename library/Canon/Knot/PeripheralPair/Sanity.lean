/-
Tests for meridians and longitudes in the group of a link and for peripheral pairs of knots.
-/
import Canon.Knot.PeripheralPair
import Canon.Knot.Peripheral
import Canon.Knot.PositiveTube
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TrefoilLongitude
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryHomologySphere

/-!
# Tests for `Knot.Tube.meridianClass`, `Knot.Tube.parallelClass`, `Knot.Link.IsMeridian` and
`Knot.IsPeripheralPair`

The tests use the slope class of type `(p, q)` of a tube, `Knot.Tube.slopeClass`, defined here:
the product `μ ^ p * λ ^ q` of powers of the meridian class `μ` and of the parallel class `λ`.

General properties, for a tube of a link in a 3-manifold: the meridian class and the parallel
class are the classes of the loops that run once through the meridian and the parallel of the
tube, these two loops meet in the base point only, the classes commute, the slope class of type
`(p, q)` is the class of the loop that winds `p` times around the meridian and `q` times along
the parallel, for coprime `p` and `q` a simple closed curve,
the meridian bounds a disc, the parallel class of a tube of a knot is null-homologous exactly
when the tube is zero-framed, and then the slope class of type `(p, q)` is homologous to `p`
meridians.  The meridian, the parallel and the longitude of `Knot.IsTube`,
taken for the solid torus of a tube, are the classes defined here, and the meridians of a knot
of the 3-sphere are the conjugates of the meridian of an orientation-preserving tube in the
sense of `Knot.IsPositiveTube`.

In the 3-sphere: meridians and peripheral pairs are stable under conjugation and under change of
base point; the two elements of a peripheral pair commute, the first one is a meridian and the
second one is null-homologous; every knot has a peripheral pair at every base point; the
meridian class of a tube of a knot generates the abelianised group of the knot and has infinite
order there.  The choice of the tube does not matter: two meridians of a component are conjugate,
and two peripheral pairs of a knot are conjugate by one element of the group.  Against the
linking number of the 3-sphere, for every link and every knot: the meridians are the classes
carried from tubes whose meridian circles have linking number `+1` with their components, the
inverse of a meridian of a knot is not a meridian, the parallel class of a tube that preserves
orientation is homologous to as many meridians as the parallel links the knot, and the peripheral
pairs are the pairs carried from tubes whose meridian circle has linking number `+1` and whose
parallel has linking number `0` with the knot.

Values, on the great circle of the 3-sphere and its tubes
`(t, w) ↦ (e^{it}, e^{ikt} w) / √(1 + |w|²)`: the group is infinite cyclic, the meridian class of
each tube is the generator `1`, the parallel class of the tube with `k` twists is `k`, and the
slope class of type `(p, q)` is `p + k q`.  The meridians of the great circle are the elements
equal to `1`, and its peripheral pairs are the pairs `(1, 0)`.  The conjugate tubes, which
reverse the orientation, have meridian class `-1`.  Against the linking number of the 3-sphere:
the meridian circle of each of these tubes has linking number `+1` with the great circle, that of
a conjugate tube `-1`, and the classes of a tube form a peripheral pair exactly when its parallel
has linking number `0` with the great circle.

On the torus knot `T(p, q)`, the classes of the tube twisted `k` times with respect to the
Clifford torus form a peripheral pair exactly for `k = -(p q)`.  The group of the trefoil
`T(2, 3)` is not abelian, and there the two
elements of a peripheral pair must be moved together: for every peripheral pair `(μ, ℓ)` some
conjugate `g ℓ g⁻¹` of the longitude does not commute with `μ`, so `(μ, g ℓ g⁻¹)` is not a
peripheral pair although `(g μ g⁻¹, g ℓ g⁻¹)` is one, and the knot has a meridian that does not
commute with the parallel class of the zero-framed tube.  The boundary torus of every tube of
the trefoil that preserves orientation is incompressible: the slope class of type `(p, q)` is
trivial only for `p = q = 0`, and every peripheral pair generates a free abelian group of rank
two.  The peripheral system of the trefoil is the one that the source computes for the
right-handed trefoil: the group is `⟨x, y | x y x = y x y⟩`, with `x` the meridian and
`x⁻³ y x y⁻¹ x y` the longitude of any given peripheral pair, and the slope class of type
`(-1, 1)` of a zero-framed tube that preserves orientation is `x⁻⁴ y x y⁻¹ x y`.

In surgery: the fundamental group of a manifold obtained from the 3-sphere by oriented Dehn
surgery with coefficient `p / q` along a tube of a knot is the group of the knot modulo the slope
class of type `(p, q)`, and for a zero-framed tube its abelianisation is cyclic of order `|p|`;
the coefficient `1 / 0` gives the 3-sphere back, so the meridian class normally generates the
group of the knot; for the coefficient `-1` on the trefoil the quotient is
`⟨x, y | x y x = y x y, x⁴ = y x y⁻¹ x y⟩`.
-/

namespace Knot

open scoped Manifold ContDiff
open unitInterval Metric

namespace Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The slope class of type `(p, q)` of a tube, for the tests: the product `μ ^ p * λ ^ q` of
powers of the meridian class `μ` and of the parallel class `λ` of the `i`-th component, in the
group of the link at the base point `T i (0, 1)`.  The integers `p` and `q` need not be
coprime. -/
noncomputable def slopeClass (T : Tube L) (i : Fin n) (p q : ℤ) :
    FundamentalGroup L.complement (T.basePoint i) :=
  T.meridianClass i ^ p * T.parallelClass i ^ q

/-- Property. The meridian class of a tube is the class of every loop at the base point that runs
once through the meridian `T.meridian i` of the tube, the boundary of a disc of the solid
torus. -/
theorem meridianClass_eq_of_loop (T : Tube L) (i : Fin n)
    (γ : Path (T.basePoint i) (T.basePoint i))
    (hγ : ∀ s : I, (γ s : M) = T.meridian i 0 (2 * Real.pi * s)) :
    T.meridianClass i = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have h : T.torusLoop i 1 0 = γ := by
    ext s
    rw [hγ s]
    show T i (_, _) = T i (_, _)
    congr 2
    · simp
    · push_cast
      ring_nf
  rw [meridianClass, h]

/-- Property. The parallel class of a tube is the class of every loop at the base point that runs
once through the parallel `T.parallel i` of the tube, the push-off of the component. -/
theorem parallelClass_eq_of_loop (T : Tube L) (i : Fin n)
    (γ : Path (T.basePoint i) (T.basePoint i))
    (hγ : ∀ s : I, (γ s : M) = T.parallel i 0 (2 * Real.pi * s)) :
    T.parallelClass i = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have h : T.torusLoop i 0 1 = γ := by
    ext s
    rw [hγ s]
    show T i (_, _) = T i (_, _)
    congr 2
    · simp
    · simp
  rw [parallelClass, h]

/-- Property. The slope class of type `(p, q)`, the product `μ ^ p * λ ^ q` of powers of the
meridian class and of the parallel class, is the class of every loop at the base point that runs
through the curve `θ ↦ T i (q θ, e^{i p θ})`, `0 ≤ θ ≤ 2π`, on the boundary torus: the curve that
winds `p` times around the meridian and `q` times along the parallel. -/
theorem slopeClass_eq_of_loop (T : Tube L) (i : Fin n) (p q : ℤ)
    (γ : Path (T.basePoint i) (T.basePoint i))
    (hγ : ∀ s : I, (γ s : M) =
      T i (q * (2 * Real.pi * s), Complex.exp (p * (2 * Real.pi * s) * Complex.I))) :
    T.slopeClass i p q = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have h : T.torusLoop i p q = γ := by
    ext s
    rw [hγ s]
    rfl
  rw [← h]
  exact (T.torus_eq_zpow_mul_zpow i (T.torusLoop i) (fun _ _ _ => rfl) p q).symm

/-- Property. The meridian class and the parallel class of a tube commute: both lie on the
boundary torus. -/
theorem commute_meridianClass_parallelClass (T : Tube L) (i : Fin n) :
    Commute (T.meridianClass i) (T.parallelClass i) :=
  T.torus_commute i (T.torusLoop i) (fun _ _ _ => rfl) 1 0 0 1

/-- Property. The meridian and the parallel of a tube meet in one point: the meridian class and
the parallel class are the classes of two loops on the boundary torus, `s ↦ T i (0, e^{2π i s})`
and `s ↦ T i (2π s, 1)`, and a point of the first loop is a point of the second one only at the
ends of both, where they pass through the base point. -/
theorem exists_loops_meridianClass_parallelClass_eq_iff (T : Tube L) (i : Fin n) :
    ∃ γ δ : Path (T.basePoint i) (T.basePoint i),
      T.meridianClass i = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∧
      T.parallelClass i = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) ∧
      (∀ s : I, (γ s : M) = T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) ∧
      (∀ s : I, (δ s : M) = T i (2 * Real.pi * s, 1)) ∧
      ∀ s s' : I, γ s = δ s' ↔ (s = 0 ∨ s = 1) ∧ (s' = 0 ∨ s' = 1) := by
  refine ⟨T.torusLoop i 1 0, T.torusLoop i 0 1, rfl, rfl, fun s => ?_, fun s => ?_,
    fun s s' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · change T i (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
    congr 2
    · simp
    · push_cast
      ring_nf
  · change T i (((1 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
    congr 2
    · simp
    · simp
  · have h' : T i (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) =
        T i (((1 : ℤ) : ℝ) * (2 * Real.pi * s'),
        Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s') * Complex.I)) :=
      congrArg Subtype.val h
    obtain ⟨-, hw, k, hk⟩ := T.injective h'
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    constructor
    · have h1 : Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I) = 1 := by
        rw [hw]
        simp
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
      have hm' : ((s : ℝ) : ℂ) = (m : ℂ) := by
        have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero]
        apply mul_right_cancel₀ hI
        push_cast at hm
        linear_combination hm
      have hm'' : (s : ℝ) = (m : ℝ) := by exact_mod_cast hm'
      have h0 := s.2.1
      have h1' := s.2.2
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := hm'' ▸ h0
      have hm1 : (m : ℝ) ≤ 1 := hm'' ▸ h1'
      have hm0' : (0 : ℤ) ≤ m := by exact_mod_cast hm0
      have hm1' : m ≤ 1 := by exact_mod_cast hm1
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · left
        exact Subtype.ext (by simpa using hm'')
      · right
        exact Subtype.ext (by simpa using hm'')
    · have hk' : (s' : ℝ) = ((-k : ℤ) : ℝ) := by
        push_cast at hk ⊢
        have : (2 * Real.pi) * (s' : ℝ) = (2 * Real.pi) * (-(k : ℝ)) := by linarith
        exact mul_left_cancel₀ hpi.ne' this
      have h0 := s'.2.1
      have h1' := s'.2.2
      have hm0 : (0 : ℝ) ≤ ((-k : ℤ) : ℝ) := hk' ▸ h0
      have hm1 : ((-k : ℤ) : ℝ) ≤ 1 := hk' ▸ h1'
      have hm0' : (0 : ℤ) ≤ -k := by exact_mod_cast hm0
      have hm1' : -k ≤ 1 := by exact_mod_cast hm1
      rcases (by omega : -k = 0 ∨ -k = 1) with h | h
      · left
        exact Subtype.ext (by rw [hk', h]; simp)
      · right
        exact Subtype.ext (by rw [hk', h]; simp)
  · obtain ⟨hs, hs'⟩ := h
    have e1 : T.torusLoop i 1 0 s = T.basePoint i := by
      rcases hs with rfl | rfl
      · exact (T.torusLoop i 1 0).source
      · exact (T.torusLoop i 1 0).target
    have e2 : T.torusLoop i 0 1 s' = T.basePoint i := by
      rcases hs' with rfl | rfl
      · exact (T.torusLoop i 0 1).source
      · exact (T.torusLoop i 0 1).target
    rw [e1, e2]

/-- Property. Slope classes multiply by adding the types, and reversing the signs of `p` and `q`
inverts the slope class: the curve is run through in the other direction. -/
theorem slopeClass_add_and_neg (T : Tube L) (i : Fin n) (p q p' q' : ℤ) :
    T.slopeClass i (p + p') (q + q') = T.slopeClass i p q * T.slopeClass i p' q' ∧
      T.slopeClass i (-p) (-q) = (T.slopeClass i p q)⁻¹ := by
  have hloop : ∀ a b : ℤ, T.slopeClass i a b =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i a b)) :=
    fun a b => T.slopeClass_eq_of_loop i a b (T.torusLoop i a b) fun _ => rfl
  have hadd : ∀ a b a' b' : ℤ,
      T.slopeClass i (a + a') (b + b') = T.slopeClass i a b * T.slopeClass i a' b' := by
    intro a b a' b'
    rw [hloop, hloop, hloop]
    exact T.torus_mul i (T.torusLoop i) (fun _ _ _ => rfl) a b a' b'
  refine ⟨hadd p q p' q', ?_⟩
  rw [eq_inv_iff_mul_eq_one, ← hadd, neg_add_cancel, neg_add_cancel, slopeClass, zpow_zero,
    zpow_zero, mul_one]

/-- Property. For coprime `p` and `q` the slope class of type `(p, q)` is the class of a simple
closed curve on the boundary torus: the loop `s ↦ T i (2π q s, e^{2π i p s})` takes the same
value at two parameters only if they are equal or are the two ends of the loop. -/
theorem exists_loop_slopeClass_injective_of_isCoprime (T : Tube L) (i : Fin n) {p q : ℤ}
    (hpq : IsCoprime p q) :
    ∃ γ : Path (T.basePoint i) (T.basePoint i),
      T.slopeClass i p q = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∧
      (∀ s : I, (γ s : M) =
        T i (q * (2 * Real.pi * s), Complex.exp (p * (2 * Real.pi * s) * Complex.I))) ∧
      ∀ s s' : I, γ s = γ s' ↔ s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
  refine ⟨T.torusLoop i p q, T.slopeClass_eq_of_loop i p q _ fun _ => rfl, fun s => rfl,
    fun s s' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' : T i ((q : ℝ) * (2 * Real.pi * s),
        Complex.exp ((p : ℂ) * (2 * Real.pi * s) * Complex.I)) =
        T i ((q : ℝ) * (2 * Real.pi * s'),
        Complex.exp ((p : ℂ) * (2 * Real.pi * s') * Complex.I)) :=
      congrArg Subtype.val h
    obtain ⟨-, hw, k, hk⟩ := T.injective h'
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
    have hm' : ((p : ℝ) * ((s : ℝ) - s') : ℂ) = (m : ℂ) := by
      have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero]
      apply mul_right_cancel₀ hI
      push_cast
      linear_combination hm
    have hm'' : (p : ℝ) * ((s : ℝ) - s') = (m : ℝ) := by exact_mod_cast hm'
    have hk' : (q : ℝ) * ((s : ℝ) - s') = (k : ℝ) := by
      have : (2 * Real.pi) * ((q : ℝ) * ((s : ℝ) - s')) = (2 * Real.pi) * (k : ℝ) := by
        linarith
      exact mul_left_cancel₀ hpi.ne' this
    obtain ⟨u, v, huv⟩ := hpq
    have hd : (s : ℝ) - s' = ((u * m + v * k : ℤ) : ℝ) := by
      have huv' : (u : ℝ) * p + v * q = 1 := by exact_mod_cast huv
      push_cast
      calc (s : ℝ) - s' = ((u : ℝ) * p + v * q) * ((s : ℝ) - s') := by rw [huv', one_mul]
        _ = u * (p * ((s : ℝ) - s')) + v * (q * ((s : ℝ) - s')) := by ring
        _ = u * m + v * k := by rw [hm'', hk']
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hs0' := s'.2.1
    have hs1' := s'.2.2
    have hlo : ((-1 : ℤ) : ℝ) ≤ ((u * m + v * k : ℤ) : ℝ) := by
      rw [← hd]
      push_cast
      linarith
    have hhi : ((u * m + v * k : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by
      rw [← hd]
      push_cast
      linarith
    have hlo' : (-1 : ℤ) ≤ u * m + v * k := by exact_mod_cast hlo
    have hhi' : u * m + v * k ≤ 1 := by exact_mod_cast hhi
    rcases (by omega : u * m + v * k = 0 ∨ u * m + v * k = 1 ∨ u * m + v * k = -1) with
      h0 | h1 | h1
    · left
      rw [h0] at hd
      exact Subtype.ext (by push_cast at hd; linarith)
    · right
      right
      rw [h1] at hd
      push_cast at hd
      exact ⟨Subtype.ext (by simp only [Set.Icc.coe_one]; linarith),
        Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)⟩
    · right
      left
      rw [h1] at hd
      push_cast at hd
      exact ⟨Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith),
        Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)⟩
  · rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [(T.torusLoop i p q).source, (T.torusLoop i p q).target]
    · rw [(T.torusLoop i p q).source, (T.torusLoop i p q).target]

/-- Property. The meridian class becomes trivial in the fundamental group of the ambient
manifold: the meridian bounds a disc of the solid torus. -/
theorem map_meridianClass (T : Tube L) (i : Fin n) :
    FundamentalGroup.map ⟨((↑) : L.complement → M), continuous_subtype_val⟩ (T.basePoint i)
      (T.meridianClass i) = 1 :=
  T.map_val_meridian_eq_one i (T.torusLoop i 1 0) fun s => by
    show T i (_, _) = T i (_, _)
    congr 2
    · simp
    · simp

/-- Property. A tube of a knot is zero-framed exactly when its parallel class is null-homologous
in the complement of the knot, that is, trivial in the abelianised group of the knot. -/
theorem isZeroFramed_iff_parallelClass {K : Link (𝓡 3) M 1} (T : Tube K) :
    T.IsZeroFramed ↔ Abelianization.of (T.parallelClass 0) = 1 :=
  T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1) fun s => by
    show T 0 (_, _) = T 0 (_, _)
    congr 2
    · simp
    · simp

/-- Property. In the abelianised group of a knot, the slope class of type `(p, q)` of a
zero-framed tube is the `p`-th power of the class of the meridian: the curve of slope `p / q`
with respect to the preferred longitude is homologous to `p` meridians. -/
theorem abelianization_slopeClass {K : Link (𝓡 3) M 1} (T : Tube K) (hz : T.IsZeroFramed)
    (p q : ℤ) :
    Abelianization.of (T.slopeClass 0 p q) = Abelianization.of (T.meridianClass 0) ^ p := by
  rw [slopeClass, map_mul, map_zpow, map_zpow,
    T.isZeroFramed_iff_parallelClass.1 hz, one_zpow, mul_one]

section SolidTorus

variable {K : Link (𝓡 3) M 1}

/-- Property. The solid torus `(v, w) ↦ T 0 (arg v, w)` of a tube `T` of a knot is a tube of the
image of the knot in the sense of `Knot.IsTube`; its meridian at the point `(1, 1)` of the torus
has the base point of `T`, and it is the meridian class of `T`. -/
theorem meridian_solidTorusMap (T : Tube K)
    (h : IsTube K.carrier fun x : Circle × closedBall (0 : ℂ) 1 => T.solidTorusMap 0 (x.2, x.1))
    (hb : h.boundaryTorus (1, 1) = T.basePoint 0) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl (T.basePoint 0)).cast hb rfl)
      (h.meridian (1, 1)) = T.meridianClass 0 := by
  refine FundamentalGroup.fundamentalGroupMulEquivOfPath_cast_refl hb
    ((torusMeridianLoop (1, 1)).map h.boundaryTorus.continuous) (T.torusLoop 0 1 0) fun s => ?_
  apply Subtype.ext
  show T 0 (Complex.arg ((1 : Circle) : ℂ), ((1 * Circle.exp (2 * Real.pi * s) : Circle) : ℂ)) =
    T 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I))
  congr 2
  · simp
  · simp

/-- Property. The parallel, in the sense of `Knot.IsTube`, of the solid torus of a tube `T` of a
knot at the point `(1, 1)` of the torus is the parallel class of `T`. -/
theorem parallel_solidTorusMap (T : Tube K)
    (h : IsTube K.carrier fun x : Circle × closedBall (0 : ℂ) 1 => T.solidTorusMap 0 (x.2, x.1))
    (hb : h.boundaryTorus (1, 1) = T.basePoint 0) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl (T.basePoint 0)).cast hb rfl)
      (h.parallel (1, 1)) = T.parallelClass 0 := by
  refine FundamentalGroup.fundamentalGroupMulEquivOfPath_cast_refl hb
    ((torusParallelLoop (1, 1)).map h.boundaryTorus.continuous) (T.torusLoop 0 0 1) fun s => ?_
  apply Subtype.ext
  show T 0 (Complex.arg ((1 * Circle.exp (2 * Real.pi * s) : Circle) : ℂ), ((1 : Circle) : ℂ)) =
    T 0 (((1 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I))
  rw [one_mul, T.apply_arg_exp]
  congr 2
  · simp
  · simp

/-- Property. For a zero-framed tube `T` of a knot whose meridian class has infinite order in the
abelianised group of the knot, the longitude, in the sense of `Knot.IsTube`, of the solid torus
of `T` at the point `(1, 1)` of the torus is the parallel class of `T`. -/
theorem longitude_solidTorusMap (T : Tube K) (hz : T.IsZeroFramed)
    (hinf : ∀ n : ℤ, Abelianization.of (T.meridianClass 0 ^ n) = 1 → n = 0)
    (h : IsTube K.carrier fun x : Circle × closedBall (0 : ℂ) 1 => T.solidTorusMap 0 (x.2, x.1))
    (hb : h.boundaryTorus (1, 1) = T.basePoint 0) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl (T.basePoint 0)).cast hb rfl)
      (h.longitude (1, 1)) = T.parallelClass 0 := by
  have hl := T.isZeroFramed_iff_parallelClass.1 hz
  let e : FundamentalGroup ↥(K.carrierᶜ) (h.boundaryTorus (1, 1)) ≃*
      FundamentalGroup K.complement (T.basePoint 0) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl (T.basePoint 0)).cast hb rfl)
  have hm : e (h.meridian (1, 1)) = T.meridianClass 0 := T.meridian_solidTorusMap h hb
  have hp : e (h.parallel (1, 1)) = T.parallelClass 0 := T.parallel_solidTorusMap h hb
  have key : ∀ n : ℤ, Abelianization.of (h.parallel (1, 1) * h.meridian (1, 1) ^ n) = 1 ↔
      n = 0 := by
    intro n
    rw [← MulEquiv.map_eq_one_iff e.abelianizationCongr, abelianizationCongr_of, map_mul,
      map_zpow, hm, hp, map_mul, hl, one_mul]
    exact ⟨hinf n, fun hn => by rw [hn, zpow_zero, map_one]⟩
  have hn : ∃! n : ℤ, Abelianization.of (h.parallel (1, 1) * h.meridian (1, 1) ^ n) = 1 :=
    ⟨0, (key 0).2 rfl, fun n hn => (key n).1 hn⟩
  have h0 : Classical.choose hn.exists = 0 := (key _).1 (Classical.choose_spec hn.exists)
  have h1 : h.longitude (1, 1) = h.parallel (1, 1) := by
    rw [IsTube.longitude, dif_pos hn, h0, zpow_zero, mul_one]
  show e (h.longitude (1, 1)) = T.parallelClass 0
  rw [h1, hp]

end SolidTorus

end Tube

section Sphere

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Property. The meridian class of a tube that preserves orientation is a meridian. -/
theorem Tube.isMeridian_meridianClass (T : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin n) :
    L.IsMeridian i (T.meridianClass i) :=
  ⟨T, hT, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩

/-- Property. Moving the base point along a path of the complement carries meridians to
meridians. -/
theorem Link.IsMeridian.transport {i : Fin n} {x y : L.complement}
    {g : FundamentalGroup L.complement x} (h : L.IsMeridian i g) (δ : Path x y) :
    L.IsMeridian i (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) := by
  obtain ⟨T, hT, γ, rfl⟩ := h
  exact ⟨T, hT, γ.trans δ, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans γ δ _⟩

/-- Property. A conjugate of a meridian is a meridian of the same component. -/
theorem Link.IsMeridian.conj {i : Fin n} {x : L.complement}
    {g : FundamentalGroup L.complement x} (h : L.IsMeridian i g)
    (a : FundamentalGroup L.complement x) : L.IsMeridian i (a * g * a⁻¹) := by
  induction a using Quotient.inductionOn with
  | _ l =>
    have h' := h.transport l
    rwa [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply] at h'

/-- Property. The loop of the meridian class runs through the points `T i (0, e^{2πis})`, and the
loop of the parallel class through the points `T i (2πs, 1)`. -/
theorem Tube.coe_torusLoop_basis (T : Tube L) (i : Fin n) :
    (∀ s : I, (T.torusLoop i 1 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) ∧
    ∀ s : I, (T.torusLoop i 0 1 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (2 * Real.pi * s, 1) := by
  constructor <;> intro s
  · show T i (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
    simp
  · show T i (((1 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
    simp

/-- Property. The meridian class does not depend on the tube, and the parallel class depends on
it only through the framing number: for two tubes of a link of the 3-sphere that preserve
orientation, with framing numbers `a` and `a'` on the `i`-th component, one change of base point
carries the meridian class of the second to that of the first and the parallel class of the
second to the parallel class of the first times the `(a' - a)`-th power of the meridian class. -/
theorem Tube.exists_path_meridianClass_parallelClass (T T' : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin n) {a a' : ℤ}
    (ha : T.HasFraming i a) (ha' : T'.HasFraming i a') :
    ∃ γ : Path (T'.basePoint i) (T.basePoint i),
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T'.meridianClass i) = T.meridianClass i ∧
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T'.parallelClass i) =
          T.parallelClass i * T.meridianClass i ^ (a' - a) :=
  T.exists_path_meridian_parallel_sphere T' hT hT' i ha ha' (T.torusLoop i 1 0)
    (T.torusLoop i 0 1) (T'.torusLoop i 1 0) (T'.torusLoop i 0 1) (T.coe_torusLoop_basis i).1
    (T.coe_torusLoop_basis i).2 (T'.coe_torusLoop_basis i).1 (T'.coe_torusLoop_basis i).2

/-- Property. The meridian does not depend on the tube: two meridians of one component of a link
of the 3-sphere, at one base point, are conjugate in the group of the link. -/
theorem Link.IsMeridian.isConj {i : Fin n} {x : L.complement}
    {g g' : FundamentalGroup L.complement x} (h : L.IsMeridian i g) (h' : L.IsMeridian i g') :
    IsConj g g' := by
  obtain ⟨T, hT, γ, rfl⟩ := h
  obtain ⟨T', hT', γ', rfl⟩ := h'
  obtain ⟨k, δ, hδ, -⟩ := T'.exists_path_meridian_parallel T hT' hT i (T'.torusLoop i 1 0)
    (T'.torusLoop i 0 1) (T.torusLoop i 1 0) (T.torusLoop i 0 1) (T'.coe_torusLoop_basis i).1
    (T'.coe_torusLoop_basis i).2 (T.coe_torusLoop_basis i).1 (T.coe_torusLoop_basis i).2
  rw [isConj_iff]
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.symm.trans (δ.trans γ'))), ?_⟩
  have h1 : FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.symm.trans (δ.trans γ'))
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass i)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ' (T'.meridianClass i) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    exact congrArg _ hδ
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop] at h1
  exact h1

/-- Property. The meridian class and the parallel class of a zero-framed tube of a knot that
preserves orientation form a peripheral pair. -/
theorem Tube.isPeripheralPair (T : Tube K) (hz : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    IsPeripheralPair K (T.meridianClass 0) (T.parallelClass 0) :=
  ⟨T, hz, hT, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩

/-- Property. The meridian and the longitude of a peripheral pair commute. -/
theorem IsPeripheralPair.commute {x : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (h : IsPeripheralPair K μ ℓ) : Commute μ ℓ := by
  obtain ⟨T, -, -, γ, rfl, rfl⟩ := h
  exact (T.commute_meridianClass_parallelClass 0).map
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)

/-- Property. The first element of a peripheral pair is a meridian of the knot. -/
theorem IsPeripheralPair.isMeridian {x : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (h : IsPeripheralPair K μ ℓ) : K.IsMeridian 0 μ := by
  obtain ⟨T, -, hT, γ, rfl, -⟩ := h
  exact ⟨T, hT, γ, rfl⟩

/-- Property. The longitude of a peripheral pair is null-homologous in the complement of the
knot: it is trivial in the abelianised group of the knot. -/
theorem IsPeripheralPair.abelianization_of_longitude {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (h : IsPeripheralPair K μ ℓ) :
    Abelianization.of ℓ = 1 := by
  obtain ⟨T, hz, -, γ, -, rfl⟩ := h
  rw [← abelianizationCongr_of, MulEquiv.map_eq_one_iff]
  exact T.isZeroFramed_iff_parallelClass.1 hz

/-- Property. Moving the base point along a path of the complement carries peripheral pairs to
peripheral pairs. -/
theorem IsPeripheralPair.transport {x y : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (h : IsPeripheralPair K μ ℓ) (δ : Path x y) :
    IsPeripheralPair K (FundamentalGroup.fundamentalGroupMulEquivOfPath δ μ)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath δ ℓ) := by
  obtain ⟨T, hz, hT, γ, rfl, rfl⟩ := h
  exact ⟨T, hz, hT, γ.trans δ, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans γ δ _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_trans γ δ _⟩

/-- Property. Conjugating the two elements of a peripheral pair by the same element of the group
gives a peripheral pair. -/
theorem IsPeripheralPair.conj {x : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (h : IsPeripheralPair K μ ℓ) (a : FundamentalGroup K.complement x) :
    IsPeripheralPair K (a * μ * a⁻¹) (a * ℓ * a⁻¹) := by
  induction a using Quotient.inductionOn with
  | _ l =>
    have h' := h.transport l
    rwa [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply,
      MulAut.conj_apply] at h'

/-- Property. The peripheral pair does not depend on the tube: two peripheral pairs of a knot of
the 3-sphere, at one base point, are conjugate by one element of the group of the knot. -/
theorem IsPeripheralPair.exists_conj {x : K.complement}
    {μ ℓ μ' ℓ' : FundamentalGroup K.complement x} (h : IsPeripheralPair K μ ℓ)
    (h' : IsPeripheralPair K μ' ℓ') :
    ∃ g : FundamentalGroup K.complement x, g * μ * g⁻¹ = μ' ∧ g * ℓ * g⁻¹ = ℓ' := by
  obtain ⟨T, hz, hT, γ, rfl, rfl⟩ := h
  obtain ⟨T', hz', hT', γ', rfl, rfl⟩ := h'
  obtain ⟨δ, hδ1, hδ2⟩ := T'.exists_path_meridian_parallel_of_isZeroFramed T hT' hT hz' hz 0
    (T'.torusLoop 0 1 0) (T'.torusLoop 0 0 1) (T.torusLoop 0 1 0) (T.torusLoop 0 0 1)
    (T'.coe_torusLoop_basis 0).1 (T'.coe_torusLoop_basis 0).2 (T.coe_torusLoop_basis 0).1
    (T.coe_torusLoop_basis 0).2
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.symm.trans (δ.trans γ'))), ?_, ?_⟩
  · have h1 : FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.symm.trans (δ.trans γ'))
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass 0)) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ' (T'.meridianClass 0) := by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
      exact congrArg _ hδ1
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop] at h1
    exact h1
  · have h1 : FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.symm.trans (δ.trans γ'))
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.parallelClass 0)) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ' (T'.parallelClass 0) := by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
      exact congrArg _ hδ2
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop] at h1
    exact h1

/-- Property. The meridian class of a tube of a knot in the 3-sphere generates the abelianised
group of the knot. -/
theorem Tube.zpowers_abelianization_meridianClass (T : Tube K) :
    Subgroup.zpowers (Abelianization.of (T.meridianClass 0)) = ⊤ := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let h : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ := Homeomorph.setCongr (Tube.coe_complement_knot K)
  let e : FundamentalGroup K.complement (T.basePoint 0) ≃*
      FundamentalGroup ↥(Set.range (K 0))ᶜ (h (T.basePoint 0)) :=
    MulEquiv.ofBijective (FundamentalGroup.map (h : C(K.complement, ↥(Set.range (K 0))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective h _)
  have he : e (T.meridianClass 0) = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((T.torusLoop 0 1 0).map h.continuous)) := rfl
  have h1 := T.zpowers_abelianization_meridian 0 ((T.torusLoop 0 1 0).map h.continuous)
    fun s => by
      show T 0 (_, _) = T 0 (_, _)
      congr 2
      · simp
      · simp
  refine eq_top_iff.2 fun a _ => ?_
  have h2 : e.abelianizationCongr a ∈ Subgroup.zpowers (Abelianization.of
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((T.torusLoop 0 1 0).map h.continuous)))) := by
    rw [h1]
    trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h2
  refine Subgroup.mem_zpowers_iff.2 ⟨k, e.abelianizationCongr.injective ?_⟩
  rw [map_zpow, abelianizationCongr_of, he, hk]

/-- Property. The meridian class of a tube of a knot in the 3-sphere has infinite order in the
abelianised group of the knot, which is thus infinite cyclic, generated by the meridian. -/
theorem Tube.abelianization_meridianClass_zpow_eq_one_iff (T : Tube K) (k : ℤ) :
    Abelianization.of (T.meridianClass 0) ^ k = 1 ↔ k = 0 := by
  refine ⟨fun hk => ?_, fun hk => by rw [hk, zpow_zero]⟩
  let h : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ := Homeomorph.setCongr (Tube.coe_complement_knot K)
  let e : FundamentalGroup K.complement (T.basePoint 0) ≃*
      FundamentalGroup ↥(Set.range (K 0))ᶜ (h (T.basePoint 0)) :=
    MulEquiv.ofBijective (FundamentalGroup.map (h : C(K.complement, ↥(Set.range (K 0))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective h _)
  have he : e (T.meridianClass 0) = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((T.torusLoop 0 1 0).map h.continuous)) := rfl
  have h1 := T.abelianization_meridian_zpow_injective_sphere 0
    ((T.torusLoop 0 1 0).map h.continuous) fun s => by
      show T 0 (_, _) = T 0 (_, _)
      congr 2
      · simp
      · simp
  apply h1
  show Abelianization.of _ ^ k = Abelianization.of _ ^ (0 : ℤ)
  rw [zpow_zero, ← he, ← abelianizationCongr_of, ← map_zpow, hk, map_one]

/-- Property. For a zero-framed tube of a knot in the 3-sphere, the slope class of type `(p, q)`
is null-homologous in the complement of the knot exactly when `p = 0`. -/
theorem Tube.abelianization_slopeClass_eq_one_iff (T : Tube K) (hz : T.IsZeroFramed) (p q : ℤ) :
    Abelianization.of (T.slopeClass 0 p q) = 1 ↔ p = 0 := by
  rw [T.abelianization_slopeClass hz, T.abelianization_meridianClass_zpow_eq_one_iff]

/-- Property. The orientation of meridians by linking numbers: an element of the group of a link
in the 3-sphere is a meridian of the `i`-th component exactly when it is carried along a path
from the meridian class of a tube each of whose meridian circles `t ↦ T j (0, e^{it})` has
linking number `+1` with its component. -/
theorem Link.isMeridian_iff_sphereLinkingNumber {i : Fin n} {x : L.complement}
    {g : FundamentalGroup L.complement x} :
    L.IsMeridian i g ↔ ∃ T : Tube L,
      (∀ (j : Fin n) (P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
        (∀ t, P 0 t = L j t) → (∀ t, P 1 t = T j (0, Complex.exp (t * Complex.I))) →
          P.sphereLinkingNumber 0 1 = 1) ∧
      ∃ γ : Path (T.basePoint i) x,
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass i) = g := by
  have key : ∀ T : Tube L, T.PreservesOrientation (Manifold.sphereOrientation 3) ↔
      ∀ (j : Fin n) (P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
        (∀ t, P 0 t = L j t) → (∀ t, P 1 t = T j (0, Complex.exp (t * Complex.I))) →
          P.sphereLinkingNumber 0 1 = 1 := by
    intro T
    rw [T.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
    constructor
    · intro h j P h0 h1
      have hP : P = T.meridianPair j := by
        refine Link.ext fun a t => ?_
        revert a
        exact Fin.forall_fin_two.2 ⟨h0 t, h1 t⟩
      rw [hP]
      exact h j
    · intro h j
      exact h j (T.meridianPair j) (fun _ => rfl) (fun _ => rfl)
  simp only [← key]
  rfl

/-- Property. The parallel class against the linking number: for a tube `T` of a knot in the
3-sphere that preserves orientation, the parallel class is homologous to `lk` meridians, where
`lk` is the linking number of the knot with the parallel `t ↦ T 0 (t, 1)` of the tube. -/
theorem Tube.abelianization_parallelClass (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (h0 : ∀ t, P 0 t = K 0 t)
    (h1 : ∀ t, P 1 t = T 0 (t, 1)) :
    Abelianization.of (T.parallelClass 0) =
      Abelianization.of (T.meridianClass 0) ^ P.sphereLinkingNumber 0 1 := by
  have hP : P = T.corePair 0 := by
    refine Link.ext fun a t => ?_
    revert a
    refine Fin.forall_fin_two.2 ⟨by rw [h0 t, Tube.corePair_zero], ?_⟩
    rw [h1 t, Tube.corePair_one]
    rfl
  subst hP
  let h : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ := Homeomorph.setCongr (Tube.coe_complement_knot K)
  let e : FundamentalGroup K.complement (T.basePoint 0) ≃*
      FundamentalGroup ↥(Set.range (K 0))ᶜ (h (T.basePoint 0)) :=
    MulEquiv.ofBijective (FundamentalGroup.map (h : C(K.complement, ↥(Set.range (K 0))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective h _)
  apply e.abelianizationCongr.injective
  rw [map_zpow, abelianizationCongr_of, abelianizationCongr_of]
  exact T.abelianization_parallel_eq_meridian_zpow_sphereLinkingNumber 0
    ((Tube.preservesOrientation_sphere_iff T).1 hT 0 (0, 0))
    ((T.torusLoop 0 0 1).map h.continuous) ((T.torusLoop 0 1 0).map h.continuous)
    (T.coe_torusLoop_basis 0).2 (T.coe_torusLoop_basis 0).1

/-- Property. The parallel class of a tube `T` of a knot in the 3-sphere is null-homologous in
the complement of the knot exactly when the parallel `t ↦ T 0 (t, 1)` of the tube has linking
number `0` with the knot. -/
theorem Tube.abelianization_parallelClass_eq_one_iff (T : Tube K)
    (P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (h0 : ∀ t, P 0 t = K 0 t)
    (h1 : ∀ t, P 1 t = T 0 (t, 1)) :
    Abelianization.of (T.parallelClass 0) = 1 ↔ P.sphereLinkingNumber 0 1 = 0 := by
  have hP : P = T.corePair 0 := by
    refine Link.ext fun a t => ?_
    revert a
    refine Fin.forall_fin_two.2 ⟨by rw [h0 t, Tube.corePair_zero], ?_⟩
    rw [h1 t, Tube.corePair_one]
    rfl
  subst hP
  let h : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ := Homeomorph.setCongr (Tube.coe_complement_knot K)
  let e : FundamentalGroup K.complement (T.basePoint 0) ≃*
      FundamentalGroup ↥(Set.range (K 0))ᶜ (h (T.basePoint 0)) :=
    MulEquiv.ofBijective (FundamentalGroup.map (h : C(K.complement, ↥(Set.range (K 0))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective h _)
  rw [← T.abelianization_parallel_eq_one_iff 0 ((T.torusLoop 0 0 1).map h.continuous)
    (T.coe_torusLoop_basis 0).2, ← MulEquiv.map_eq_one_iff e.abelianizationCongr,
    abelianizationCongr_of]
  rfl

/-- Property. The peripheral pair by linking numbers, as in the sources: a pair of elements of
the group of a knot in the 3-sphere is a peripheral pair exactly when it is carried along one
path from the meridian class and the parallel class of a tube `T` whose meridian circle
`t ↦ T 0 (0, e^{it})` has linking number `+1` with the knot and whose parallel `t ↦ T 0 (t, 1)`
has linking number `0` with the knot. -/
theorem isPeripheralPair_iff_sphereLinkingNumber {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} :
    IsPeripheralPair K μ ℓ ↔ ∃ T : Tube K,
      (∀ P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2, (∀ t, P 0 t = K 0 t) →
        (∀ t, P 1 t = T 0 (0, Complex.exp (t * Complex.I))) → P.sphereLinkingNumber 0 1 = 1) ∧
      (∀ P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2, (∀ t, P 0 t = K 0 t) →
        (∀ t, P 1 t = T 0 (t, 1)) → P.sphereLinkingNumber 0 1 = 0) ∧
      ∃ γ : Path (T.basePoint 0) x,
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass 0) = μ ∧
          FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.parallelClass 0) = ℓ := by
  have hm : ∀ T : Tube K, T.PreservesOrientation (Manifold.sphereOrientation 3) ↔
      ∀ P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2, (∀ t, P 0 t = K 0 t) →
        (∀ t, P 1 t = T 0 (0, Complex.exp (t * Complex.I))) → P.sphereLinkingNumber 0 1 = 1 := by
    intro T
    rw [T.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
    constructor
    · intro h P h0 h1
      have hP : P = T.meridianPair 0 := by
        refine Link.ext fun a t => ?_
        revert a
        exact Fin.forall_fin_two.2 ⟨h0 t, h1 t⟩
      rw [hP]
      exact h 0
    · intro h j
      rw [Subsingleton.elim j 0]
      exact h (T.meridianPair 0) (fun _ => rfl) (fun _ => rfl)
  have hl : ∀ T : Tube K, T.IsZeroFramed ↔
      ∀ P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2, (∀ t, P 0 t = K 0 t) →
        (∀ t, P 1 t = T 0 (t, 1)) → P.sphereLinkingNumber 0 1 = 0 := by
    intro T
    rw [T.isZeroFramed_iff_parallelClass]
    constructor
    · intro h P h0 h1
      exact (T.abelianization_parallelClass_eq_one_iff P h0 h1).1 h
    · intro h
      have h1 : ∀ t, T.corePair 0 1 t = T 0 (t, 1) := fun t => by
        rw [Tube.corePair_one]
        rfl
      exact (T.abelianization_parallelClass_eq_one_iff (T.corePair 0)
        (fun t => Tube.corePair_zero T 0 t) h1).2
          (h (T.corePair 0) (fun t => Tube.corePair_zero T 0 t) h1)
  simp only [← hm, ← hl]
  constructor
  · rintro ⟨T, hz, hT, γ, h1, h2⟩
    exact ⟨T, hT, hz, γ, h1, h2⟩
  · rintro ⟨T, hT, hz, γ, h1, h2⟩
    exact ⟨T, hz, hT, γ, h1, h2⟩

/-- Property. The inverse of a meridian of a knot in the 3-sphere is not a meridian: the
orientation of the meridian is part of the notion. -/
theorem Link.IsMeridian.not_inv {x : K.complement} {g : FundamentalGroup K.complement x}
    (h : K.IsMeridian 0 g) : ¬ K.IsMeridian 0 g⁻¹ := by
  intro h'
  obtain ⟨a, ha⟩ := isConj_iff.1 (h.isConj h')
  obtain ⟨T, -, γ, rfl⟩ := h
  have h1 : Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (T.meridianClass 0)) ^ (2 : ℤ) = 1 := by
    have h2 := congrArg Abelianization.of ha
    rw [map_mul, map_mul, map_inv, map_inv, mul_comm, inv_mul_cancel_left] at h2
    rw [zpow_two, mul_eq_one_iff_eq_inv]
    exact h2
  rw [← abelianizationCongr_of, ← map_zpow, MulEquiv.map_eq_one_iff,
    T.abelianization_meridianClass_zpow_eq_one_iff] at h1
  norm_num at h1

/-- Property. For a zero-framed tube `T` of a knot in the 3-sphere that preserves orientation,
the meridian and the longitude, in the sense of `Knot.IsTube`, of the solid torus
`(v, w) ↦ T 0 (arg v, w)` of `T` form a peripheral pair of the knot. -/
theorem Tube.isPeripheralPair_meridian_longitude (T : Tube K) (hz : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (h : IsTube K.carrier fun x : Circle × closedBall (0 : ℂ) 1 => T.solidTorusMap 0 (x.2, x.1)) :
    IsPeripheralPair K (x := h.boundaryTorus (1, 1)) (h.meridian (1, 1)) (h.longitude (1, 1)) := by
  have hb : h.boundaryTorus (1, 1) = T.basePoint 0 := by
    apply Subtype.ext
    show T 0 (Complex.arg ((1 : Circle) : ℂ), ((1 : Circle) : ℂ)) = T 0 (0, 1)
    simp
  have hm := T.meridian_solidTorusMap h hb
  have hl := T.longitude_solidTorusMap hz
    (fun n hn => (T.abelianization_meridianClass_zpow_eq_one_iff n).1 (by rwa [map_zpow] at hn))
    h hb
  refine ⟨T, hz, ho, ((Path.refl (T.basePoint 0)).cast hb rfl).symm, ?_, ?_⟩
  · rw [← hm]
    exact FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply _ _
  · rw [← hl]
    exact FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply _ _

/-- Property. The use of the slope class in surgery. If a 3-manifold `M` is obtained from the
3-sphere by oriented Dehn surgery with coefficient `p / q` along a tube `T` of a knot, then the
curve of slope `p / q` on the boundary torus bounds a disc of `M`, and the fundamental group of
`M`, at some base point, is the group of the knot modulo the normal closure of the slope class of
type `(p, q)`.  If `T` is zero-framed, the abelianised fundamental group of `M`, its first
homology group, is cyclic of order `|p|`, and infinite cyclic for `p = 0`. -/
theorem Tube.exists_mulEquiv_quotient_normalClosure_slopeClass {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (T : Tube K)
    {p q : Fin 1 → ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) :
    ∃ x : M, Nonempty (FundamentalGroup M x ≃*
        FundamentalGroup K.complement (T.basePoint 0) ⧸
          Subgroup.normalClosure {T.slopeClass 0 (p 0) (q 0)}) ∧
      (T.IsZeroFramed →
        Nonempty (Abelianization (FundamentalGroup M x) ≃* Multiplicative (ZMod (p 0).natAbs))) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hKpc : IsPathConnected (K.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [Tube.coe_complement_knot]
    exact T.isPathConnected_compl_range 0
  have : PathConnectedSpace K.complement := isPathConnected_iff_pathConnectedSpace.1 hKpc
  obtain ⟨x, ⟨E⟩⟩ := hs.exists_mulEquiv_quotient_normalClosure (T.torusLoop 0 (p 0) (q 0))
    (fun t => rfl)
  rw [← T.slopeClass_eq_of_loop 0 (p 0) (q 0) _ fun _ => rfl] at E
  refine ⟨x, ⟨E⟩, fun hz => ?_⟩
  have h := hs.nonempty_abelianization_mulEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hz 0) x
  rwa [mul_zero, add_zero] at h

/-- Value. The slope `1 / 0`, the trivial surgery: oriented Dehn surgery with coefficient `1 / 0`
along a tube `T` of a knot in the 3-sphere that preserves orientation gives the 3-sphere back.
The 3-sphere is simply connected, so the slope class of type `(1, 0)`, the meridian class,
normally generates the group of the knot. -/
theorem Tube.normalClosure_slopeClass_one_zero (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1) (fun _ => 0)
        (Manifold.sphereOrientation 3) ∧
      Subgroup.normalClosure {T.slopeClass 0 1 0} = ⊤ := by
  have hs := Manifold3.isOrientedDehnSurgery_one_zero (Manifold.sphereOrientation 3) T hT
  refine ⟨hs, ?_⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨x, ⟨E⟩, -⟩ := T.exists_mulEquiv_quotient_normalClosure_slopeClass hs
  have h1 : Subsingleton (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x) :=
    inferInstance
  have h2 : Subsingleton (FundamentalGroup K.complement (T.basePoint 0) ⧸
      Subgroup.normalClosure {T.slopeClass 0 1 0}) := E.symm.subsingleton
  exact QuotientGroup.subgroup_eq_top_of_subsingleton _ h2

/-- Property. Link with the meridian of an orientation-preserving tube in the sense of
`Knot.IsPositiveTube`. If the solid torus `(z, w) ↦ T 0 (arg z, w)` of a tube `T` of a knot in
the 3-sphere is an orientation-preserving tube of the knot, then the meridians of the knot at the
base point of the meridian of that tube are exactly the conjugates of that meridian. -/
theorem isMeridian_iff_isConj_meridian_of_isPositiveTube (T : Tube K)
    (h : IsPositiveTube K.carrier fun p : Circle × closedBall (0 : ℂ) 1 =>
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))
    (g : FundamentalGroup K.complement (h.isTube.boundaryTorus (1, 1))) :
    K.IsMeridian 0 g ↔ IsConj g (h.meridian (1, 1)) := by
  have hT : T.PreservesOrientation (Manifold.sphereOrientation 3) := by
    rw [Tube.preservesOrientation_sphere_iff_cone]
    intro i u hu0 hu1
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine (h.isOrientationPreservingAt u hu0 hu1).congr ?_
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 4) | v 2 ^ 2 + v 3 ^ 2 < 1} :=
      isOpen_lt ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous).pow 2)) continuous_const
    filter_upwards [hopen.mem_nhds hu1] with v hv
    have h1 : ‖(⟨v 2, v 3⟩ : ℂ)‖ ≤ 1 := by
      rw [← Real.sqrt_one, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      rw [Complex.normSq_mk]
      nlinarith
    have h2 : ((discPoint ⟨v 2, v 3⟩ : closedBall (0 : ℂ) 1) : ℂ) = ⟨v 2, v 3⟩ := by
      show (⟨v 2, v 3⟩ : ℂ) / ((max 1 ‖(⟨v 2, v 3⟩ : ℂ)‖ : ℝ) : ℂ) = ⟨v 2, v 3⟩
      rw [max_eq_left h1, Complex.ofReal_one, div_one]
    rw [solidTorusCone, if_pos (le_of_lt hv)]
    show v 0 • (T 0 (Complex.arg (Circle.exp (v 1) : ℂ),
      ((discPoint ⟨v 2, v 3⟩ : closedBall (0 : ℂ) 1) : ℂ)) : EuclideanSpace ℝ (Fin 4)) =
      v 0 • (T 0 (v 1, ⟨v 2, v 3⟩) : EuclideanSpace ℝ (Fin 4))
    rw [h2, T.apply_arg_exp]
  have hb : h.isTube.boundaryTorus (1, 1) = T.basePoint 0 := by
    apply Subtype.ext
    show T 0 (Complex.arg ((1 : Circle) : ℂ), ((1 : Circle) : ℂ)) = T 0 (0, 1)
    simp
  have hm : K.IsMeridian 0 (h.meridian (1, 1)) := by
    have hm := T.meridian_solidTorusMap h.isTube hb
    refine ⟨T, hT, ((Path.refl (T.basePoint 0)).cast hb rfl).symm, ?_⟩
    rw [← hm]
    exact FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply _ _
  exact ⟨fun hg => hg.isConj hm, fun hg => by
    obtain ⟨a, rfl⟩ := isConj_iff.1 hg.symm
    exact hm.conj a⟩

/-- Property. Every knot in the 3-sphere has a peripheral pair at every base point of its
complement. -/
theorem exists_isPeripheralPair (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : K.complement) : ∃ μ ℓ : FundamentalGroup K.complement x, IsPeripheralPair K μ ℓ := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T, hz, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  have hpc : IsPathConnected (K.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [Tube.coe_complement_knot]
    exact T.isPathConnected_compl_range 0
  obtain ⟨γ⟩ := (hpc.joinedIn _ (T.basePoint 0).2 _ x.2).joined_subtype
  exact ⟨_, _, (T.isPeripheralPair hz ho).transport γ⟩

/-- Property. Every component of a link in the 3-sphere has a meridian. -/
theorem exists_isMeridian (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (i : Fin n) : ∃ (x : L.complement) (g : FundamentalGroup L.complement x), L.IsMeridian i g := by
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  exact ⟨_, _, T, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩

end Sphere

namespace SphereTube

/-- Value. In the group of the great circle of the 3-sphere, identified with the integers, the
meridian class of the tube with `k` twists is the generator `1`. -/
theorem groupEquiv_meridianClass_tube (k : ℤ) :
    groupEquiv ((tube k).basePoint 0) ((tube k).meridianClass 0) = Multiplicative.ofAdd 1 := by
  have h : groupEquiv ((tube k).basePoint 0) ((tube k).meridianClass 0) =
      Multiplicative.ofAdd (1 + k * 0) :=
    groupEquiv_tubeLoop k 1 0 ((tube k).torusLoop 0 1 0) fun _ => rfl
  simpa using h

/-- Value. In the group of the great circle, the parallel class of the tube with `k` twists is
the integer `k`: the parallel winds `k` times around the circle. -/
theorem groupEquiv_parallelClass_tube (k : ℤ) :
    groupEquiv ((tube k).basePoint 0) ((tube k).parallelClass 0) = Multiplicative.ofAdd k := by
  have h : groupEquiv ((tube k).basePoint 0) ((tube k).parallelClass 0) =
      Multiplicative.ofAdd (0 + k * 1) :=
    groupEquiv_tubeLoop k 0 1 ((tube k).torusLoop 0 0 1) fun _ => rfl
  simpa using h

/-- Value. In the group of the great circle, the slope class of type `(p, q)` of the tube with
`k` twists is the integer `p + k q`. -/
theorem groupEquiv_slopeClass_tube (k p q : ℤ) :
    groupEquiv ((tube k).basePoint 0) ((tube k).slopeClass 0 p q) =
      Multiplicative.ofAdd (p + k * q) := by
  rw [(tube k).slopeClass_eq_of_loop 0 p q ((tube k).torusLoop 0 p q) fun _ => rfl]
  exact groupEquiv_tubeLoop k p q ((tube k).torusLoop 0 p q) fun _ => rfl

/-- Value. The meridian class of the conjugate `(t, w) ↦ tube k (t, conj w)` of the tube with `k`
twists is the integer `-1`: its meridian runs clockwise around the great circle. -/
theorem groupEquiv_meridianClass_conj_tube (k : ℤ) :
    groupEquiv ((tube k).conj.basePoint 0) ((tube k).conj.meridianClass 0) =
      Multiplicative.ofAdd (-1) := by
  have h : groupEquiv ((tube k).conj.basePoint 0) ((tube k).conj.meridianClass 0) =
      Multiplicative.ofAdd (-1 + k * 0) :=
    groupEquiv_conj_tubeLoop k 1 0 ((tube k).conj.torusLoop 0 1 0) fun _ => rfl
  simpa using h

/-- Value. The parallel class of the conjugate of the tube with `k` twists is the integer `k`,
as for the tube itself: conjugation does not move the parallel. -/
theorem groupEquiv_parallelClass_conj_tube (k : ℤ) :
    groupEquiv ((tube k).conj.basePoint 0) ((tube k).conj.parallelClass 0) =
      Multiplicative.ofAdd k := by
  have h : groupEquiv ((tube k).conj.basePoint 0) ((tube k).conj.parallelClass 0) =
      Multiplicative.ofAdd (-0 + k * 1) :=
    groupEquiv_conj_tubeLoop k 0 1 ((tube k).conj.torusLoop 0 0 1) fun _ => rfl
  simpa using h

/-- Non-example. The parallel class of the standard tube of the great circle is not its meridian
class. -/
theorem parallelClass_tube_zero_ne_meridianClass :
    (tube 0).parallelClass 0 ≠ (tube 0).meridianClass 0 := by
  intro h
  have h1 := congrArg (groupEquiv _) h
  rw [groupEquiv_parallelClass_tube, groupEquiv_meridianClass_tube] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- Value. The meridian class of a tube of the great circle has infinite order. -/
theorem meridianClass_tube_zpow_eq_one_iff (k m : ℤ) :
    (tube k).meridianClass 0 ^ m = 1 ↔ m = 0 := by
  rw [← MulEquiv.map_eq_one_iff (groupEquiv _), map_zpow, groupEquiv_meridianClass_tube,
    ← ofAdd_zsmul, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  simp

/-- Value. The slope class of type `(p, q)` of the standard tube of the great circle is trivial
exactly when `p = 0`: the curves that bound in the complement are the multiples of the parallel,
which is the longitude. -/
theorem slopeClass_tube_zero_eq_one_iff (p q : ℤ) : (tube 0).slopeClass 0 p q = 1 ↔ p = 0 := by
  rw [← MulEquiv.map_eq_one_iff (groupEquiv _), groupEquiv_slopeClass_tube, ← ofAdd_zero,
    Multiplicative.ofAdd.injective.eq_iff]
  simp

/-- Value. The meridians of the great circle of the 3-sphere, at any base point, are the elements
of the group whose integer is `1`: the meridian turns once around the circle in the positive
sense. -/
theorem isMeridian_greatCircle_iff {x : greatCircle.complement}
    (g : FundamentalGroup greatCircle.complement x) :
    greatCircle.IsMeridian 0 g ↔ groupEquiv x g = Multiplicative.ofAdd 1 := by
  constructor
  · rintro ⟨T, hT, γ, rfl⟩
    rw [groupEquiv_transport]
    refine groupEquiv_meridian_of_preservesOrientation T hT (T.torusLoop 0 1 0) fun s => ?_
    show T 0 (_, _) = T 0 (_, _)
    congr 2
    · simp
    · simp
  · intro hg
    have hpos : (tube 0).PreservesOrientation (Manifold.sphereOrientation 3) :=
      (Tube.preservesOrientation_sphere_iff _).2 fun i y => frameDet_tube_pos 0 i y
    refine ⟨tube 0, hpos, PathConnectedSpace.somePath _ x, ?_⟩
    apply (groupEquiv x).injective
    rw [groupEquiv_transport, groupEquiv_meridianClass_tube, hg]

/-- Example. The meridian class of each tube `(t, w) ↦ (e^{it}, e^{ikt} w) / √(1 + |w|²)` of the
great circle is a meridian of the great circle. -/
theorem isMeridian_meridianClass_tube (k : ℤ) :
    greatCircle.IsMeridian 0 ((tube k).meridianClass 0) :=
  (isMeridian_greatCircle_iff _).2 (groupEquiv_meridianClass_tube k)

/-- Non-example. The trivial element of the group of the great circle is not a meridian. -/
theorem not_isMeridian_one (x : greatCircle.complement) :
    ¬ greatCircle.IsMeridian 0 (1 : FundamentalGroup greatCircle.complement x) := by
  rw [isMeridian_greatCircle_iff, map_one]
  exact fun h => absurd (congrArg Multiplicative.toAdd h) (by decide)

/-- Non-example. The parallel class of the standard tube of the great circle is not a
meridian. -/
theorem not_isMeridian_parallelClass_tube_zero :
    ¬ greatCircle.IsMeridian 0 ((tube 0).parallelClass 0) := by
  rw [isMeridian_greatCircle_iff, groupEquiv_parallelClass_tube]
  exact fun h => absurd (congrArg Multiplicative.toAdd h) (by decide)

/-- Non-example. The meridian class of the conjugate of a tube of the great circle, which turns
around the circle in the negative sense, is not a meridian: the conjugate tube reverses the
orientation. -/
theorem not_isMeridian_meridianClass_conj_tube (k : ℤ) :
    ¬ greatCircle.IsMeridian 0 ((tube k).conj.meridianClass 0) := by
  rw [isMeridian_greatCircle_iff, groupEquiv_meridianClass_conj_tube]
  exact fun h => absurd (congrArg Multiplicative.toAdd h) (by decide)

/-- Value. The orientation of a meridian, against the linking number: a loop that runs once
through the second component of the link `(tube k).meridianPair 0`, the meridian circle of the
tube, is a meridian of the great circle, and this circle has linking number `+1` with the first
component, the great circle. -/
theorem isMeridian_of_meridianPair_tube (k : ℤ)
    (γ : Path ((tube k).basePoint 0) ((tube k).basePoint 0))
    (hγ : ∀ s : I, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      (tube k).meridianPair 0 1 (2 * Real.pi * s)) :
    greatCircle.IsMeridian 0 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∧
      ((tube k).meridianPair 0).sphereLinkingNumber 0 1 = 1 := by
  refine ⟨?_, sphereLinkingNumber_meridianPair_tube k⟩
  rw [← Tube.meridianClass_eq_of_loop (tube k) 0 γ hγ]
  exact isMeridian_meridianClass_tube k

/-- Non-example. A loop that runs once through the meridian circle of the conjugate of a tube of
the great circle is not a meridian, and this circle has linking number `-1` with the great
circle. -/
theorem not_isMeridian_of_meridianPair_conj_tube (k : ℤ)
    (γ : Path ((tube k).conj.basePoint 0) ((tube k).conj.basePoint 0))
    (hγ : ∀ s : I, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      (tube k).conj.meridianPair 0 1 (2 * Real.pi * s)) :
    ¬ greatCircle.IsMeridian 0 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∧
      ((tube k).conj.meridianPair 0).sphereLinkingNumber 0 1 = -1 := by
  refine ⟨?_, sphereLinkingNumber_meridianPair_conj_tube k⟩
  rw [← Tube.meridianClass_eq_of_loop (tube k).conj 0 γ hγ]
  exact not_isMeridian_meridianClass_conj_tube k

/-- Value. The peripheral pairs of the great circle of the 3-sphere, at any base point, are the
pairs of the element whose integer is `1` and the trivial element: the longitude of the unknot
is trivial. -/
theorem isPeripheralPair_greatCircle_iff {x : greatCircle.complement}
    (μ ℓ : FundamentalGroup greatCircle.complement x) :
    IsPeripheralPair greatCircle μ ℓ ↔ groupEquiv x μ = Multiplicative.ofAdd 1 ∧ ℓ = 1 := by
  constructor
  · rintro ⟨T, hz, hT, γ, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [groupEquiv_transport]
      refine groupEquiv_meridian_of_preservesOrientation T hT (T.torusLoop 0 1 0) fun s => ?_
      show T 0 (_, _) = T 0 (_, _)
      congr 2
      · simp
      · simp
    · rw [MulEquiv.map_eq_one_iff, ← MulEquiv.map_eq_one_iff (groupEquiv _)]
      refine groupEquiv_parallel_of_isZeroFramed T hz (T.torusLoop 0 0 1) fun s => ?_
      show T 0 (_, _) = T 0 (_, _)
      congr 2
      · simp
      · simp
  · rintro ⟨hμ, rfl⟩
    have hpos : (tube 0).PreservesOrientation (Manifold.sphereOrientation 3) :=
      (Tube.preservesOrientation_sphere_iff _).2 fun i y => frameDet_tube_pos 0 i y
    refine ⟨tube 0, (tube_isZeroFramed_iff 0).2 rfl, hpos, PathConnectedSpace.somePath _ x,
      ?_, ?_⟩
    · apply (groupEquiv x).injective
      rw [groupEquiv_transport, groupEquiv_meridianClass_tube, hμ]
    · apply (groupEquiv x).injective
      rw [groupEquiv_transport, groupEquiv_parallelClass_tube, map_one]
      rfl

/-- Value. The meridian class and the parallel class of the tube with `k` twists form a
peripheral pair exactly when `k = 0`: the parallel of a twisted tube is a longitude, but not the
preferred one. -/
theorem isPeripheralPair_tube_iff (k : ℤ) :
    IsPeripheralPair greatCircle ((tube k).meridianClass 0) ((tube k).parallelClass 0) ↔
      k = 0 := by
  rw [isPeripheralPair_greatCircle_iff, ← MulEquiv.map_eq_one_iff (groupEquiv _),
    groupEquiv_parallelClass_tube, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  exact ⟨fun h => h.2, fun h => ⟨groupEquiv_meridianClass_tube k, h⟩⟩

/-- Value. The preferred longitude, against the linking number: the meridian class and the
parallel class of the tube with `k` twists form a peripheral pair exactly when the parallel, the
second component of the link `(tube k).corePair 0`, has linking number `0` with the great
circle. -/
theorem isPeripheralPair_tube_iff_sphereLinkingNumber (k : ℤ) :
    IsPeripheralPair greatCircle ((tube k).meridianClass 0) ((tube k).parallelClass 0) ↔
      ((tube k).corePair 0).sphereLinkingNumber 0 1 = 0 := by
  rw [isPeripheralPair_tube_iff, sphereLinkingNumber_corePair_tube]

/-- Non-example. The meridian class and the parallel class of the tube with one twist do not
form a peripheral pair: this parallel links the great circle once. -/
theorem not_isPeripheralPair_tube_one :
    ¬ IsPeripheralPair greatCircle ((tube 1).meridianClass 0) ((tube 1).parallelClass 0) := by
  rw [isPeripheralPair_tube_iff]
  decide

/-- Non-example. The meridian class and the parallel class of the conjugate of the standard
tube do not form a peripheral pair: the meridian has the wrong orientation. -/
theorem not_isPeripheralPair_conj_tube :
    ¬ IsPeripheralPair greatCircle ((tube 0).conj.meridianClass 0)
      ((tube 0).conj.parallelClass 0) := by
  rw [isPeripheralPair_greatCircle_iff, groupEquiv_meridianClass_conj_tube]
  exact fun h => absurd (congrArg Multiplicative.toAdd h.1) (by decide)

/-- Non-example. The pair of the parallel class and the meridian class of the standard tube, in
this order, is not a peripheral pair: the meridian comes first. -/
theorem not_isPeripheralPair_swap :
    ¬ IsPeripheralPair greatCircle ((tube 0).parallelClass 0) ((tube 0).meridianClass 0) := by
  rw [isPeripheralPair_greatCircle_iff, groupEquiv_parallelClass_tube]
  exact fun h => absurd (congrArg Multiplicative.toAdd h.1) (by decide)

/-- Non-example. The pair of trivial elements is not a peripheral pair of the great circle. -/
theorem not_isPeripheralPair_one_one (x : greatCircle.complement) :
    ¬ IsPeripheralPair greatCircle (1 : FundamentalGroup greatCircle.complement x) 1 := fun h =>
  not_isMeridian_one x h.isMeridian

/-- Property. The great circle has exactly one peripheral pair at each base point of its
complement. -/
theorem existsUnique_isPeripheralPair_greatCircle (x : greatCircle.complement) :
    ∃! μℓ : FundamentalGroup greatCircle.complement x × FundamentalGroup greatCircle.complement x,
      IsPeripheralPair greatCircle μℓ.1 μℓ.2 := by
  refine ⟨((groupEquiv x).symm (Multiplicative.ofAdd 1), 1), ?_, ?_⟩
  · exact (isPeripheralPair_greatCircle_iff _ _).2 ⟨MulEquiv.apply_symm_apply _ _, rfl⟩
  · rintro ⟨μ, ℓ⟩ h
    rw [Prod.mk.injEq, MulEquiv.eq_symm_apply]
    exact (isPeripheralPair_greatCircle_iff μ ℓ).1 h

/-- Value, in coordinates. Let `T` be the tube of the great circle `t ↦ (cos t, sin t, 0, 0)` of
the 3-sphere with `T (t, w) = (cos t, sin t, Re (e^{ikt} w), Im (e^{ikt} w)) / √(1 + |w|²)`.  The
group of the great circle is infinite cyclic, by an isomorphism that sends the meridian class of
`T` to `1`, its parallel class to `k` and its slope class of type `(p, q)` to `p + k q`; the
meridian class is a meridian, and the two classes form a peripheral pair exactly when `k = 0`. -/
theorem exists_mulEquiv_of_tube_eq (k : ℤ) (T : Tube greatCircle)
    (hT : ∀ (t : ℝ) (w : ℂ), ((T 0 (t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = (√(1 + ‖w‖ ^ 2))⁻¹ • !₂[Real.cos t, Real.sin t,
          (Complex.exp (k * t * Complex.I) * w).re, (Complex.exp (k * t * Complex.I) * w).im]) :
    (∀ t : ℝ, ((greatCircle 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) ∧
      ∃ e : FundamentalGroup greatCircle.complement (T.basePoint 0) ≃* Multiplicative ℤ,
        e (T.meridianClass 0) = Multiplicative.ofAdd 1 ∧
        e (T.parallelClass 0) = Multiplicative.ofAdd k ∧
        (∀ p q : ℤ, e (T.slopeClass 0 p q) = Multiplicative.ofAdd (p + k * q)) ∧
        greatCircle.IsMeridian 0 (T.meridianClass 0) ∧
        (IsPeripheralPair greatCircle (T.meridianClass 0) (T.parallelClass 0) ↔ k = 0) := by
  have hTk : T = tube k := by
    obtain ⟨f, h1, h2, h3, h4, h5⟩ := T
    have hf : f = fun _ => tubeMap k := by
      funext i p
      rw [Subsingleton.elim i 0]
      exact Subtype.ext (hT p.1 p.2)
    subst hf
    rfl
  subst hTk
  exact ⟨coe_greatCircle 0, groupEquiv _, groupEquiv_meridianClass_tube k,
    groupEquiv_parallelClass_tube k, groupEquiv_slopeClass_tube k, isMeridian_meridianClass_tube k,
    isPeripheralPair_tube_iff k⟩

end SphereTube

namespace TorusKnotTube

/-- Value. For the torus knot `T(p, q)` in the 3-sphere and its tube twisted `k` times with
respect to the Clifford torus, the meridian class and the parallel class form a peripheral pair
exactly when `k = -(p q)`: the Clifford torus frames the knot by `p q`, and the preferred
longitude undoes this. -/
theorem isPeripheralPair_tube_iff (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    IsPeripheralPair (torusKnot p q h) ((tube p q h k).meridianClass 0)
      ((tube p q h k).parallelClass 0) ↔ k = -(p * q) := by
  constructor
  · intro hk
    exact (isZeroFramed_tube_iff p q h k).1
      ((tube p q h k).isZeroFramed_iff_parallelClass.2 hk.abelianization_of_longitude)
  · rintro rfl
    exact (tube p q h (-(p * q))).isPeripheralPair (isZeroFramed_tube p q h)
      (preservesOrientation_tube p q h _)

/-- Example. For the trefoil knot `T(2, 3)` the meridian class and the parallel class of the
tube twisted `-6` times with respect to the Clifford torus form a peripheral pair. -/
theorem isPeripheralPair_tube_trefoil :
    IsPeripheralPair (torusKnot 2 3 (by decide)) ((tube 2 3 (by decide) (-6)).meridianClass 0)
      ((tube 2 3 (by decide) (-6)).parallelClass 0) :=
  (isPeripheralPair_tube_iff 2 3 (by decide) (-6)).2 (by norm_num)

/-- Non-example. For the trefoil knot `T(2, 3)` the parallel class of the untwisted tube, a
push-off of the knot in the Clifford torus, is not the longitude of a peripheral pair: it links
the knot six times. -/
theorem not_isPeripheralPair_tube_trefoil_zero :
    ¬ IsPeripheralPair (torusKnot 2 3 (by decide)) ((tube 2 3 (by decide) 0).meridianClass 0)
      ((tube 2 3 (by decide) 0).parallelClass 0) := by
  rw [isPeripheralPair_tube_iff]
  norm_num

/-- Failing example. On the trefoil knot `T(2, 3)` the longitude is not central: the meridian
class `μ` of the zero-framed tube commutes with its parallel class `ℓ`, but not with some
conjugate `g ℓ g⁻¹` of it.  In particular the group of the trefoil is not abelian. -/
theorem exists_not_commute_meridianClass_conj_parallelClass_trefoil :
    ∃ g : FundamentalGroup (torusKnot 2 3 (by decide)).complement
        ((tube 2 3 _ (-6)).basePoint 0),
      ¬ Commute ((tube 2 3 _ (-6)).meridianClass 0)
        (g * (tube 2 3 _ (-6)).parallelClass 0 * g⁻¹) := by
  let hh : (torusKnot 2 3 (by decide)).complement ≃ₜ
      ↥(Set.range (torusKnot 2 3 (by decide) 0))ᶜ :=
    Homeomorph.setCongr (Tube.coe_complement_knot _)
  obtain ⟨g', hg'⟩ := exists_not_commute_conj_parallel_two_three (by decide)
    (((tube 2 3 (by decide) (-6)).torusLoop 0 1 0).map hh.continuous)
    (((tube 2 3 (by decide) (-6)).torusLoop 0 0 1).map hh.continuous)
    (fun s => by
      show (((tube 2 3 (by decide) (-6)) 0 (_, _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_tube]
      congr 2
      · simp
      · simp)
    (fun s => by
      show (((tube 2 3 (by decide) (-6)) 0 (_, _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_tube]
      congr 2
      · simp
      · simp)
  obtain ⟨g, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective hh _).2 g'
  refine ⟨g, fun hc => hg' ?_⟩
  have hc' := hc.map (FundamentalGroup.map (hh : C((torusKnot 2 3 _).complement,
    ↥(Set.range (torusKnot 2 3 _ 0))ᶜ)) _)
  rw [map_mul, map_mul, map_inv] at hc'
  exact hc'

/-- Failing example. The two elements of a peripheral pair are carried by one path.  For every
peripheral pair `(μ, ℓ)` of the trefoil knot there is an element `g` of the group of the knot
such that `(μ, g ℓ g⁻¹)` is not a peripheral pair, although `μ` is the meridian of one
peripheral pair and `g ℓ g⁻¹` the longitude of another, `(g μ g⁻¹, g ℓ g⁻¹)`: the longitude is
not central. -/
theorem exists_not_isPeripheralPair_conj_trefoil
    {x : (torusKnot 2 3 (by decide)).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 _).complement x}
    (h : IsPeripheralPair (torusKnot 2 3 _) μ ℓ) :
    ∃ g, IsPeripheralPair (torusKnot 2 3 _) (g * μ * g⁻¹) (g * ℓ * g⁻¹) ∧
      ¬ Commute μ (g * ℓ * g⁻¹) ∧ ¬ IsPeripheralPair (torusKnot 2 3 _) μ (g * ℓ * g⁻¹) := by
  have hpc : IsPathConnected ((torusKnot 2 3 (by decide)).complement :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    rw [Tube.coe_complement_knot]
    exact (tube 2 3 (by decide) (-6)).isPathConnected_compl_range 0
  obtain ⟨γ⟩ := (hpc.joinedIn _ ((tube 2 3 (by decide) (-6)).basePoint 0).2 _ x.2).joined_subtype
  obtain ⟨a, ha1, ha2⟩ := (isPeripheralPair_tube_trefoil.transport γ).exists_conj h
  obtain ⟨g₀, hg₀⟩ := exists_not_commute_meridianClass_conj_parallelClass_trefoil
  -- carry the element found at the base point of the tube to `x`, and then to the pair `(μ, ℓ)`
  set τ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ with hτ
  have hg₁ : ¬ Commute (τ ((tube 2 3 (by decide) (-6)).meridianClass 0))
      (τ g₀ * τ ((tube 2 3 (by decide) (-6)).parallelClass 0) * (τ g₀)⁻¹) := by
    intro hc
    apply hg₀
    have hc' := hc.map τ.symm.toMonoidHom
    simpa only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, MulEquiv.symm_apply_apply] using hc'
  have key : ∀ {G : Type} [Group G] (m l a c : G), ¬ Commute m (c * l * c⁻¹) →
      ¬ Commute (a * m * a⁻¹) ((a * c * a⁻¹) * (a * l * a⁻¹) * (a * c * a⁻¹)⁻¹) := by
    intro G _ m l a c hn hc
    apply hn
    have h' := (Commute.conj_iff a⁻¹).2 hc
    simpa only [inv_inv, mul_assoc, mul_inv_rev, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      using h'
  have hg₂ := key _ _ a (τ g₀) hg₁
  rw [ha1, ha2] at hg₂
  exact ⟨_, h.conj _, hg₂, fun h' => hg₂ h'.commute⟩

/-- Value. A knot has many meridians at one base point: on the trefoil knot some meridian does
not commute with the parallel class of the zero-framed tube, unlike the meridian class of that
tube. -/
theorem exists_isMeridian_not_commute_parallelClass_trefoil :
    ∃ μ : FundamentalGroup (torusKnot 2 3 (by decide)).complement
        ((tube 2 3 _ (-6)).basePoint 0),
      (torusKnot 2 3 _).IsMeridian 0 μ ∧ ¬ Commute μ ((tube 2 3 _ (-6)).parallelClass 0) := by
  obtain ⟨g, hg⟩ := exists_not_commute_meridianClass_conj_parallelClass_trefoil
  refine ⟨g⁻¹ * (tube 2 3 _ (-6)).meridianClass 0 * g⁻¹⁻¹,
    (isPeripheralPair_tube_trefoil.isMeridian).conj g⁻¹, fun hc => hg ?_⟩
  have key : ∀ {G : Type} [Group G] (a b c : G), Commute (c⁻¹ * a * c⁻¹⁻¹) b →
      Commute a (c * b * c⁻¹) := fun a b c h => by
    have h' := (Commute.conj_iff c).2 h
    simpa only [inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using h'
  exact key _ _ _ hc

/-- Value. The boundary torus of a tube of the trefoil knot `T(2, 3)` is incompressible, as for
every non-trivial knot: the slope class of type `(p, q)` of each of these tubes is trivial only
for `p = q = 0`.  On the great circle the slope class of type `(0, 1)` of the untwisted tube is
trivial. -/
theorem slopeClass_tube_trefoil_eq_one_iff (k p q : ℤ) :
    (tube 2 3 (by decide) k).slopeClass 0 p q = 1 ↔ p = 0 ∧ q = 0 := by
  let hh : (torusKnot 2 3 (by decide)).complement ≃ₜ
      ↥(Set.range (torusKnot 2 3 (by decide) 0))ᶜ :=
    Homeomorph.setCongr (Tube.coe_complement_knot _)
  rw [← fromPath_torusLoop_eq_one_iff_two_three (by decide) k p q
    (((tube 2 3 (by decide) k).torusLoop 0 p q).map hh.continuous) (fun s => by
      show (((tube 2 3 (by decide) k) 0 (_, _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_tube])]
  have he : FundamentalGroup.map (hh : C((torusKnot 2 3 (by decide)).complement,
        ↥(Set.range (torusKnot 2 3 (by decide) 0))ᶜ)) _
        ((tube 2 3 (by decide) k).slopeClass 0 p q) = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk
            (((tube 2 3 (by decide) k).torusLoop 0 p q).map hh.continuous)) := by
    rw [(tube 2 3 (by decide) k).slopeClass_eq_of_loop 0 p q
      ((tube 2 3 (by decide) k).torusLoop 0 p q) fun _ => rfl]
    rfl
  rw [← he, map_eq_one_iff _ (FundamentalGroup.map_homeomorph_bijective hh _).1]

/-- Value. The boundary torus of every tube of the trefoil knot that preserves orientation is
incompressible: the meridian class `μ` and the parallel class `λ` of the tube generate a free
abelian group of rank two, that is, the slope class `μ ^ p * λ ^ q` of type `(p, q)` is trivial
only for `p = q = 0`. -/
theorem slopeClass_trefoil_eq_one_iff (T : Tube (torusKnot 2 3 (by decide)))
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (p q : ℤ) :
    T.slopeClass 0 p q = 1 ↔ p = 0 ∧ q = 0 := by
  obtain ⟨k, δ, hδ1, hδ2⟩ := (tube 2 3 (by decide) 0).exists_path_meridian_parallel T
    (preservesOrientation_tube 2 3 (by decide) 0) hT 0
    ((tube 2 3 (by decide) 0).torusLoop 0 1 0) ((tube 2 3 (by decide) 0).torusLoop 0 0 1)
    (T.torusLoop 0 1 0) (T.torusLoop 0 0 1)
    ((tube 2 3 (by decide) 0).coe_torusLoop_basis 0).1
    ((tube 2 3 (by decide) 0).coe_torusLoop_basis 0).2
    (T.coe_torusLoop_basis 0).1 (T.coe_torusLoop_basis 0).2
  have hc := (tube 2 3 (by decide) 0).commute_meridianClass_parallelClass 0
  have hμ : FundamentalGroup.fundamentalGroupMulEquivOfPath δ (T.meridianClass 0) =
      (tube 2 3 (by decide) 0).meridianClass 0 := hδ1
  have hℓ : FundamentalGroup.fundamentalGroupMulEquivOfPath δ (T.parallelClass 0) =
      (tube 2 3 _ 0).parallelClass 0 * (tube 2 3 _ 0).meridianClass 0 ^ k :=
    hδ2
  have h1 : FundamentalGroup.fundamentalGroupMulEquivOfPath δ (T.slopeClass 0 p q) =
      (tube 2 3 (by decide) 0).slopeClass 0 (p + k * q) q := by
    rw [Tube.slopeClass, Tube.slopeClass, map_mul, map_zpow,
      map_zpow, hμ, hℓ, (hc.symm.zpow_right k).mul_zpow, ← zpow_mul, zpow_add, mul_assoc,
      (hc.zpow_zpow (k * q) q).eq]
  rw [← MulEquiv.map_eq_one_iff (FundamentalGroup.fundamentalGroupMulEquivOfPath δ), h1,
    slopeClass_tube_trefoil_eq_one_iff]
  constructor
  · rintro ⟨h2, rfl⟩
    exact ⟨by simpa using h2, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp, rfl⟩

/-- Value. Every peripheral pair `(μ, ℓ)` of the trefoil knot, at every base point, generates a
free abelian group of rank two: `μ ^ p * ℓ ^ q = 1` only for `p = q = 0`. -/
theorem zpow_mul_zpow_eq_one_iff_of_isPeripheralPair_trefoil
    {x : (torusKnot 2 3 (by decide)).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 _).complement x}
    (h : IsPeripheralPair (torusKnot 2 3 _) μ ℓ) (p q : ℤ) :
    μ ^ p * ℓ ^ q = 1 ↔ p = 0 ∧ q = 0 := by
  have hpc : IsPathConnected ((torusKnot 2 3 (by decide)).complement :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    rw [Tube.coe_complement_knot]
    exact (tube 2 3 (by decide) (-6)).isPathConnected_compl_range 0
  obtain ⟨γ⟩ := (hpc.joinedIn _ ((tube 2 3 (by decide) (-6)).basePoint 0).2 _ x.2).joined_subtype
  obtain ⟨g, hg1, hg2⟩ := h.exists_conj (isPeripheralPair_tube_trefoil.transport γ)
  rw [← slopeClass_trefoil_eq_one_iff (tube 2 3 (by decide) (-6))
      (preservesOrientation_tube 2 3 (by decide) _) p q, Tube.slopeClass,
    ← MulEquiv.map_eq_one_iff (FundamentalGroup.fundamentalGroupMulEquivOfPath γ), map_mul,
    map_zpow, map_zpow, ← hg1, ← hg2, ← MulAut.conj_apply, ← MulAut.conj_apply, ← map_zpow,
    ← map_zpow, ← map_mul, MulEquiv.map_eq_one_iff]

/-- Value. The peripheral system of the trefoil knot `T(2, 3)`, the right-handed trefoil, as the
source computes it: for every peripheral pair `(μ, ℓ)`, at every base point, the group of the
knot has the presentation `⟨x, y | x y x = y x y⟩` with `μ = x` and `ℓ = x⁻³ y x y⁻¹ x y`.  The
presentation is stated by its universal property: two elements `X`, `Y` of a group with
`X Y X = Y X Y` are the images of `x`, `y` under exactly one homomorphism. -/
theorem exists_braid_presentation_of_isPeripheralPair_trefoil
    {x₀ : (torusKnot 2 3 (by decide)).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 _).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 _) μ ℓ) :
    ∃ x y : FundamentalGroup (torusKnot 2 3 _).complement x₀,
      x * y * x = y * x * y ∧
      (∀ (H : Type) [Group H] (X Y : H), X * Y * X = Y * X * Y →
        ∃! f : FundamentalGroup (torusKnot 2 3 _).complement x₀ →* H, f x = X ∧ f y = Y) ∧
      μ = x ∧ ℓ = x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y := by
  have hpc : IsPathConnected ((torusKnot 2 3 (by decide)).complement :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    rw [Tube.coe_complement_knot]
    exact (tube 2 3 (by decide) (-6)).isPathConnected_compl_range 0
  obtain ⟨γ⟩ := (hpc.joinedIn _ ((tube 2 3 (by decide) (-6)).basePoint 0).2 _ x₀.2).joined_subtype
  obtain ⟨g, hg1, hg2⟩ := (isPeripheralPair_tube_trefoil.transport γ).exists_conj h
  let hh : (torusKnot 2 3 (by decide)).complement ≃ₜ
      ↥(Set.range (torusKnot 2 3 (by decide) 0))ᶜ :=
    Homeomorph.setCongr (Tube.coe_complement_knot _)
  let e : FundamentalGroup (torusKnot 2 3 (by decide)).complement
      ((tube 2 3 _ (-6)).basePoint 0) ≃*
      FundamentalGroup ↥(Set.range (torusKnot 2 3 _ 0))ᶜ (hh ((tube 2 3 _ (-6)).basePoint 0)) :=
    MulEquiv.ofBijective (FundamentalGroup.map (hh : C((torusKnot 2 3 _).complement,
      ↥(Set.range (torusKnot 2 3 _ 0))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective hh _)
  have h0 := exists_braid_generators_two_three (by decide)
    (((tube 2 3 (by decide) (-6)).torusLoop 0 1 0).map hh.continuous)
    (((tube 2 3 (by decide) (-6)).torusLoop 0 0 1).map hh.continuous)
    (fun s => by
      show (((tube 2 3 (by decide) (-6)) 0 (_, _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_tube]
      congr 2
      · simp
      · simp)
    (fun s => by
      show (((tube 2 3 (by decide) (-6)) 0 (_, _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_tube]
      congr 2
      · simp
      · simp)
  exact TrefoilMeridian.exists_braid_generators_map (MulAut.conj g) hg1 hg2
    (TrefoilMeridian.exists_braid_generators_map
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ) rfl rfl
      (TrefoilMeridian.exists_braid_generators_map e.symm
        (e.symm_apply_apply ((tube 2 3 _ (-6)).meridianClass 0))
        (e.symm_apply_apply ((tube 2 3 _ (-6)).parallelClass 0)) h0))

/-- Value. The curve of the surgery with coefficient `-1` on the right-handed trefoil: for
every zero-framed tube of the trefoil knot `T(2, 3)` that preserves orientation, the group of the
knot has the presentation `⟨x, y | x y x = y x y⟩` in which the meridian class is `x`, the
parallel class, the preferred longitude, is `x⁻³ y x y⁻¹ x y`, and the slope class of type
`(-1, 1)` is `x⁻⁴ y x y⁻¹ x y`. -/
theorem exists_braid_presentation_trefoil (T : Tube (torusKnot 2 3 (by decide)))
    (hz : T.IsZeroFramed) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ x y : FundamentalGroup (torusKnot 2 3 _).complement (T.basePoint 0),
      x * y * x = y * x * y ∧
      (∀ (H : Type) [Group H] (X Y : H), X * Y * X = Y * X * Y →
        ∃! f : FundamentalGroup (torusKnot 2 3 _).complement (T.basePoint 0) →* H,
          f x = X ∧ f y = Y) ∧
      T.meridianClass 0 = x ∧ T.parallelClass 0 = x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y ∧
      T.slopeClass 0 (-1) 1 = x ^ (-4 : ℤ) * y * x * y⁻¹ * x * y := by
  obtain ⟨x, y, hxy, hu, hμ, hℓ⟩ :=
    exists_braid_presentation_of_isPeripheralPair_trefoil (T.isPeripheralPair hz hT)
  refine ⟨x, y, hxy, hu, hμ, hℓ, ?_⟩
  rw [Tube.slopeClass, hℓ, hμ, zpow_one]
  simp only [← mul_assoc]
  rw [← zpow_add]
  norm_num

/-- Value. The group of the surgery with coefficient `-1` on the right-handed trefoil, as the
source computes it: for a zero-framed tube of the trefoil knot `T(2, 3)` that preserves
orientation, the group of the knot modulo the normal closure of the slope class of type
`(-1, 1)` has the presentation `⟨x, y | x y x = y x y, x⁴ = y x y⁻¹ x y⟩`, stated by its
universal property. -/
theorem exists_presentation_quotient_slopeClass_trefoil (T : Tube (torusKnot 2 3 (by decide)))
    (hz : T.IsZeroFramed) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ x y : FundamentalGroup (torusKnot 2 3 _).complement (T.basePoint 0) ⧸
        Subgroup.normalClosure {T.slopeClass 0 (-1) 1},
      x * y * x = y * x * y ∧ x ^ 4 = y * x * y⁻¹ * x * y ∧
      ∀ (H : Type) [Group H] (X Y : H), X * Y * X = Y * X * Y → X ^ 4 = Y * X * Y⁻¹ * X * Y →
        ∃! f : (FundamentalGroup (torusKnot 2 3 _).complement (T.basePoint 0) ⧸
          Subgroup.normalClosure {T.slopeClass 0 (-1) 1}) →* H, f x = X ∧ f y = Y := by
  obtain ⟨x₀, y₀, hxy, hu, -, -, hJ⟩ := exists_braid_presentation_trefoil T hz hT
  -- the quotient of a group presented by `x y x = y x y` by the normal closure of `x⁻⁴ y x y⁻¹ x y`
  have gen : ∀ {G : Type} [Group G] (x₀ y₀ J : G), x₀ * y₀ * x₀ = y₀ * x₀ * y₀ →
      (∀ (H : Type) [Group H] (X Y : H), X * Y * X = Y * X * Y →
        ∃! f : G →* H, f x₀ = X ∧ f y₀ = Y) →
      J = x₀ ^ (-4 : ℤ) * y₀ * x₀ * y₀⁻¹ * x₀ * y₀ →
      ∃ x y : G ⧸ Subgroup.normalClosure {J},
        x * y * x = y * x * y ∧ x ^ 4 = y * x * y⁻¹ * x * y ∧
        ∀ (H : Type) [Group H] (X Y : H), X * Y * X = Y * X * Y →
          X ^ 4 = Y * X * Y⁻¹ * X * Y →
          ∃! f : (G ⧸ Subgroup.normalClosure {J}) →* H, f x = X ∧ f y = Y := by
    intro G _ x₀ y₀ J hxy hu hJ
    have key : ∀ {G' : Type} [Group G'] (a b : G'), a ^ (-4 : ℤ) * b * a * b⁻¹ * a * b = 1 ↔
        a ^ 4 = b * a * b⁻¹ * a * b := by
      intro G' _ a b
      rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, zpow_neg, inv_mul_eq_one]
      simp only [mul_assoc]
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    have hJN : (QuotientGroup.mk' (Subgroup.normalClosure {J})) J = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_singleton _))
    refine ⟨QuotientGroup.mk' _ x₀, QuotientGroup.mk' _ y₀, ?_, ?_, ?_⟩
    · rw [← map_mul, ← map_mul, hxy, map_mul, map_mul]
    · rw [← key, ← hJN, hJ]
      simp only [map_mul, map_zpow, map_inv]
    · intro H _ X Y hXY hX4
      obtain ⟨f₀, ⟨hf₀x, hf₀y⟩, hf₀⟩ := hu H X Y hXY
      have hker : Subgroup.normalClosure {J} ≤ f₀.ker := by
        refine Subgroup.normalClosure_le_normal ?_
        rintro g rfl
        rw [SetLike.mem_coe, MonoidHom.mem_ker, hJ]
        simp only [map_mul, map_zpow, map_inv, hf₀x, hf₀y]
        exact (key X Y).2 hX4
      refine ⟨QuotientGroup.lift _ f₀ hker, ⟨hf₀x, hf₀y⟩, ?_⟩
      rintro f' ⟨h1, h2⟩
      have h3 := hf₀ (f'.comp (QuotientGroup.mk' _)) ⟨h1, h2⟩
      refine QuotientGroup.monoidHom_ext _ ?_
      rw [h3]
      rfl
  exact gen x₀ y₀ _ hxy hu hJ

end TorusKnotTube

end Knot
