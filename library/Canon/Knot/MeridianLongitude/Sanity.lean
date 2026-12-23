/-
Tests for the meridian and the longitude of a knot.
-/
import Canon.Knot.MeridianLongitude
import Canon.Lemmas.Knot.PeripheralCircles
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.GreatCircleCircles
import Canon.Lemmas.Knot.ExteriorParallel
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.TubeShear
import Canon.Manifold3.HomologySphere.Sanity

/-!
# Tests for `Knot.IsMeridianLongitude`

For a tube `T` of a knot the meridian circle and the parallel circle of `T` are a meridian and a
longitude of the knot exactly when `T` is zero-framed.  A meridian bounds a disc of the
neighbourhood that meets the knot once; a longitude is a parallel copy of the knot that is
null-homologous in the complement of the knot; the two curves lie on the boundary of the
neighbourhood, where the circles of one tube meet in one point and other pairs meet more often:
beside every longitude there is a meridian that meets it in three points.  In an integral
homology sphere every solid torus around a knot has a meridian and a longitude on its boundary;
in the 3-sphere any two longitudes are isotopic and so are any two meridians, a longitude is never a meridian, and a parallel circle that also winds around the knot
is not a longitude.  For the great circle `t ↦ (e^{it}, 0)` and its neighbourhood `|z₂|² ≤ 1/2`
the circles `{(1, w) / √2}` and `{(z, 1) / √2}` of the Clifford torus are a meridian and a
longitude, and the diagonal circle `{(z, z) / √2}` is not a longitude.
-/

namespace Knot

open scoped Manifold ContDiff
open Metric unitInterval

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1} {N m l : Set M}

/-! ### The coordinate circles of a tube -/

/-- The meridian circle and the parallel circle of a tube are a meridian and a longitude of the
knot, on the boundary of the solid torus of the tube, exactly when the tube is zero-framed. -/
theorem isMeridianLongitude_closedTube_iff [T2Space M] (T : Tube K) :
    IsMeridianLongitude K T.closedTube (T.meridian 0).carrier (T.parallel 0).carrier ↔
      T.IsZeroFramed := by
  constructor
  · rintro ⟨-, T', -, -, hz, -, hl⟩ i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (T.parallelHomology_eq_one_iff_of_carrier_eq T' 0 hl.symm).2 (hz 0)
  · exact fun h => ⟨T, T, rfl, rfl, h, rfl, rfl⟩

/-! ### The three demands -/

/-- The meridian bounds a disc in the neighbourhood: an embedded disc of `N` with boundary `m`
that meets the knot in one point, its centre. -/
theorem IsMeridianLongitude.exists_disc (h : IsMeridianLongitude K N m l) :
    ∃ D : ℂ → M, Continuous D ∧ Function.Injective D ∧ D '' closedBall 0 1 ⊆ N ∧
      D '' sphere 0 1 = m ∧ ∀ w, D w ∈ Set.range (K 0) ↔ w = 0 := by
  obtain ⟨T, T', rfl, -, -, rfl, rfl⟩ := h
  exact ⟨fun w => T 0 (0, w), T.continuous_apply_zero 0, T.injective_apply_zero 0,
    T.image_apply_zero_subset_closedTube 0, T.image_apply_zero_sphere 0,
    T.apply_zero_mem_range_iff 0⟩

/-- The two curves lie on the boundary of the neighbourhood. -/
theorem IsMeridianLongitude.subset_frontier [T2Space M] (h : IsMeridianLongitude K N m l) :
    m ⊆ frontier N ∧ l ⊆ frontier N := by
  obtain ⟨T, T', rfl, hT', -, rfl, rfl⟩ := h
  constructor
  · rw [T.frontier_closedTube]
    exact (T.carrier_meridian_subset_boundaryTorus 0).trans (Set.subset_iUnion _ 0)
  · rw [← hT', T'.frontier_closedTube]
    exact (T'.carrier_parallel_subset_boundaryTorus 0).trans (Set.subset_iUnion _ 0)

/-- The boundary of the neighbourhood is the boundary of the closure of its complement, the
space `X` of the source. -/
theorem IsMeridianLongitude.frontier_closure_compl [T2Space M]
    (h : IsMeridianLongitude K N m l) : frontier (closure Nᶜ) = frontier N := by
  obtain ⟨T, -, rfl, -⟩ := h
  rw [T.closure_compl_closedTube, T.frontier_exterior, T.frontier_closedTube]

/-- The meridian circle and the parallel circle of one zero-framed tube are a meridian and a
longitude with exactly one common point. -/
theorem existsUnique_mem_of_isZeroFramed (T : Tube K) (hT : T.IsZeroFramed) :
    IsMeridianLongitude K T.closedTube (T.meridian 0).carrier (T.parallel 0).carrier ∧
      ∃! p, p ∈ (T.meridian 0).carrier ∧ p ∈ (T.parallel 0).carrier := by
  have hi := T.carrier_meridian_inter_carrier_parallel 0
  refine ⟨⟨T, T, rfl, rfl, hT, rfl, rfl⟩, T 0 (0, 1), ?_, fun p hp => ?_⟩
  · have : T 0 (0, 1) ∈ (T.meridian 0).carrier ∩ (T.parallel 0).carrier := by
      rw [hi]
      rfl
    exact this
  · have : p ∈ (T.meridian 0).carrier ∩ (T.parallel 0).carrier := hp
    rw [hi] at this
    exact this

/-- Only the algebraic intersection number is prescribed: beside every longitude there is a
meridian which meets it in at least three points. -/
theorem IsMeridianLongitude.exists_three_common_points (h : IsMeridianLongitude K N m l) :
    ∃ m', IsMeridianLongitude K N m' l ∧
      ∃ p q r : M, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ∀ x ∈ ({p, q, r} : Set M), x ∈ m' ∧ x ∈ l := by
  obtain ⟨-, T', -, hN, hz, -, rfl⟩ := h
  exact ⟨(T'.shear.meridian 0).carrier,
    ⟨T'.shear, T', T'.closedTube_shear.trans hN, hN, hz, rfl, rfl⟩,
    T'.exists_three_mem_meridian_shear 0⟩

/-- The longitude is null-homologous in the complement of the knot: it is the image of a loop of
the complement without double points that is trivial in the abelianised fundamental group. -/
theorem IsMeridianLongitude.exists_loop_eq_one (h : IsMeridianLongitude K N m l) :
    ∃ (b : ↥(Set.range (K 0))ᶜ) (γ : Path b b),
      Set.range (fun s => (γ s : M)) = l ∧ Set.InjOn γ {s : I | (s : ℝ) < 1} ∧
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  obtain ⟨-, T, -, rfl, hz, -, rfl⟩ := h
  refine ⟨T.framingBase 0, T.parallelLoop 0, T.range_apply_two_pi_mul_one 0, ?_, hz 0⟩
  · intro s hs s' hs' e
    have e' : T 0 (2 * Real.pi * s, 1) = T 0 (2 * Real.pi * s', 1) := congrArg Subtype.val e
    obtain ⟨k, hk⟩ := T.exists_int_of_apply_eq e'
    have h1 : (s : ℝ) - s' = k := by
      have h2 : 2 * Real.pi * ((s : ℝ) - s') = 2 * Real.pi * k := by linarith
      exact mul_left_cancel₀ Real.two_pi_pos.ne' h2
    have hs1 : (s : ℝ) < 1 := hs
    have hs1' : (s' : ℝ) < 1 := hs'
    have hk0 : k = 0 := by
      have h3 : (k : ℝ) < 1 := by linarith [s'.2.1]
      have h4 : (-1 : ℝ) < k := by linarith [s.2.1]
      have h5 : k < 1 := by exact_mod_cast h3
      have h6 : -1 < k := by exact_mod_cast h4
      omega
    rw [hk0, Int.cast_zero, sub_eq_zero] at h1
    exact Subtype.ext h1

/-- The longitude is null-homologous in the space `X` of the source, the closure of the complement
of the neighbourhood: it is the image of a loop of `X` that is trivial in the abelianised
fundamental group of `X`. -/
theorem IsMeridianLongitude.exists_loop_closure_compl_eq_one [T2Space M]
    (h : IsMeridianLongitude K N m l) :
    ∃ (b : ↥(closure Nᶜ)) (γ : Path b b), Set.range (fun s => (γ s : M)) = l ∧
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  obtain ⟨-, T, -, rfl, hz, -, rfl⟩ := h
  have key : ∀ S : Set M, S = T.exterior → ∃ (b : ↥S) (γ : Path b b),
      Set.range (fun s => (γ s : M)) = (T.parallel 0).carrier ∧
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
    rintro S rfl
    exact ⟨_, T.exteriorParallelLoop 0, T.range_apply_two_pi_mul_one 0,
      T.abelianization_of_exterior_eq_one hz _ fun _ => rfl⟩
  exact key _ T.closure_compl_closedTube

/-- The longitude is a parallel copy of the knot: it is the image of a knot that is isotopic to
`K`. -/
theorem IsMeridianLongitude.exists_isotopicB_carrier_eq (h : IsMeridianLongitude K N m l) :
    ∃ P : Link (𝓡 3) M 1, P.carrier = l ∧ K.IsotopicB P := by
  obtain ⟨-, T, -, rfl, -, -, rfl⟩ := h
  refine ⟨T.parallel 0, rfl, ?_⟩
  have hK : K.component 0 = K := by
    ext i t
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  have hP : T.torusKnot 0 0 1 1 one_ne_zero isCoprime_one_right = T.parallel 0 := by
    ext i t
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Tube.torusKnot_apply]
    show T 0 (((1 : ℤ) : ℝ) * t, 1 * Complex.exp ((((0 : ℤ) : ℝ) * t : ℝ) * Complex.I)) =
      T 0 (t, 1)
    simp
  have key := T.component_isotopic_torusKnot_one 0 0 1 one_ne_zero
  rwa [hK, hP] at key

/-! ### Dependence on the data -/

/-- No pair of curves is a meridian and a longitude on the boundary of the empty set. -/
theorem not_isMeridianLongitude_empty : ¬ IsMeridianLongitude K ∅ m l := by
  rintro ⟨T, -, hN, -⟩
  have h : T 0 (0, 0) ∈ T.closedTube :=
    Set.mem_iUnion.2 ⟨0, (0, 0), ⟨Set.mem_univ _, by simp⟩, rfl⟩
  rw [hN] at h
  exact h

/-- The meridian and the longitude of a knot do not depend on the direction of the knot. -/
theorem isMeridianLongitude_reverse_iff :
    IsMeridianLongitude K.reverse N m l ↔ IsMeridianLongitude K N m l := by
  have key : ∀ K' : Link (𝓡 3) M 1, IsMeridianLongitude K' N m l →
      IsMeridianLongitude K'.reverse N m l := by
    rintro K' ⟨T, T', rfl, hT', hz, rfl, rfl⟩
    exact ⟨T.rev, T'.rev, T.closedTube_rev, T'.closedTube_rev.trans hT',
      T'.isZeroFramed_rev_iff.2 hz, T.carrier_meridian_rev 0, T'.carrier_parallel_rev 0⟩
  refine ⟨fun h => ?_, key K⟩
  have h' := key _ h
  rwa [Link.reverse_reverse] at h'

/-- In an integral homology sphere every solid torus of a tube of a knot has a meridian and a
longitude on its boundary. -/
theorem exists_isMeridianLongitude_closedTube_of_isIntegralHomologySphere
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (T : Tube K) :
    ∃ m l, IsMeridianLongitude K T.closedTube m l := by
  have := hM.2.1
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨k, hk⟩ := T.exists_twist_abelianization_parallel_eq_one_of_subsingleton_abelianization
    hM.subsingleton_abelianization
  exact ⟨_, _, T.twist k, T.twist k, T.closedTube_twist k, T.closedTube_twist k,
    fun i => hk i _ ((T.twist k).parallelLoop i) fun _ => rfl, rfl, rfl⟩

/-- In a simply connected 3-manifold, compact or not, every solid torus of a tube of a knot has a
meridian and a longitude on its boundary. -/
theorem exists_isMeridianLongitude_closedTube [T2Space M] [SimplyConnectedSpace M]
    (T : Tube K) : ∃ m l, IsMeridianLongitude K T.closedTube m l := by
  obtain ⟨k, hk⟩ := T.exists_isZeroFramed_twist
  exact ⟨_, _, T.twist k, T.twist k, T.closedTube_twist k, T.closedTube_twist k, hk, rfl, rfl⟩

end General

section Sphere

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {N N' m m' l l' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-! ### Knots in the 3-sphere: existence and uniqueness -/

/-- Every knot in the 3-sphere has a meridian and a longitude. -/
theorem exists_isMeridianLongitude_sphere
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ N m l, IsMeridianLongitude K N m l := by
  obtain ⟨T, hT⟩ := Tube.exists_isZeroFramed_sphere K
  exact ⟨_, _, _, T, T, rfl, rfl, hT, rfl, rfl⟩

/-- The neighbourhood of a knot in the 3-sphere that carries a meridian and a longitude is not
the whole sphere. -/
theorem not_isMeridianLongitude_univ : ¬ IsMeridianLongitude K Set.univ m l := by
  rintro ⟨T, -, hN, -⟩
  have h := T.frontier_closedTube
  rw [hN, frontier_univ] at h
  have hp : T 0 (0, 1) ∈ ⋃ i, T.boundaryTorus i :=
    Set.mem_iUnion.2 ⟨0, (0, 1), ⟨Set.mem_univ _, mem_sphere_zero_iff_norm.2 norm_one⟩, rfl⟩
  rw [← h] at hp
  exact hp

/-- A loop that runs once around the meridian generates the first homology of the complement of
the knot, which is infinite cyclic. -/
theorem IsMeridianLongitude.exists_loop_zpowers_eq_top (h : IsMeridianLongitude K N m l) :
    ∃ (b : ↥(Set.range (K 0))ᶜ) (γ : Path b b),
      Set.range (fun s => (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = m ∧
      Subgroup.zpowers
        (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = ⊤ ∧
      Function.Injective fun k : ℤ =>
        Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ^ k := by
  obtain ⟨T, -, rfl, -, -, rfl, -⟩ := h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact ⟨T.framingBase 0, T.meridianLoop 0, T.range_apply_zero_exp 0,
    T.zpowers_meridianHomology 0, T.meridianHomology_zpow_injective_sphere 0⟩

/-- A longitude of a knot in the 3-sphere is not a meridian of the knot. -/
theorem IsMeridianLongitude.not_isMeridianLongitude_left (h : IsMeridianLongitude K N m l) :
    ¬ IsMeridianLongitude K N' l l' := by
  obtain ⟨-, T, -, -, hz, -, rfl⟩ := h
  rintro ⟨T', -, -, -, -, hm, -⟩
  have h1 := (T.meridianHomology_eq_one_iff_of_carrier_eq T' 0 hm).2 (hz 0)
  have h2 := T'.meridianHomology_zpow_injective_sphere 0
    (show (fun k : ℤ => T'.meridianHomology 0 ^ k) 1 = (fun k : ℤ => T'.meridianHomology 0 ^ k) 0
      by simp [h1])
  exact one_ne_zero h2

/-- A meridian of a knot in the 3-sphere is not a longitude of the knot. -/
theorem IsMeridianLongitude.not_isMeridianLongitude_right (h : IsMeridianLongitude K N m l) :
    ¬ IsMeridianLongitude K N' m' m := by
  obtain ⟨T, -, -, -, -, rfl, -⟩ := h
  rintro ⟨-, T', -, -, hz', -, hl⟩
  have h1 := (T'.meridianHomology_eq_one_iff_of_carrier_eq T 0 hl.symm).2 (hz' 0)
  have h2 := T.meridianHomology_zpow_injective_sphere 0
    (show (fun k : ℤ => T.meridianHomology 0 ^ k) 1 = (fun k : ℤ => T.meridianHomology 0 ^ k) 0
      by simp [h1])
  exact one_ne_zero h2

/-- On the boundary of the solid torus of a zero-framed tube of a knot in the 3-sphere, the
parallel circle of a twist of the tube is a longitude only for the trivial twist: a curve that
runs once along the knot and also winds around it is not a longitude. -/
theorem isMeridianLongitude_twist_iff (T : Tube K) (hT : T.IsZeroFramed) (k : Fin 1 → ℤ) :
    IsMeridianLongitude K T.closedTube (T.meridian 0).carrier ((T.twist k).parallel 0).carrier ↔
      k 0 = 0 := by
  have h0 : ((T.twist k).meridian 0).carrier = (T.meridian 0).carrier :=
    T.carrier_meridian_twist k 0
  rw [← T.closedTube_twist k, ← h0, isMeridianLongitude_closedTube_iff]
  obtain ⟨k₀, -, huniq⟩ := T.existsUnique_isZeroFramed_twist_sphere
  have hzero : (T.twist fun _ => 0).IsZeroFramed := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ((T.twist fun _ => 0).parallelHomology_eq_one_iff_of_carrier_eq T 0
      (T.carrier_parallel_twist_of_eq_zero rfl)).2 (hT 0)
  constructor
  · intro h
    rw [huniq k h, ← huniq _ hzero]
  · intro h i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ((T.twist k).parallelHomology_eq_one_iff_of_carrier_eq T 0
      (T.carrier_parallel_twist_of_eq_zero h)).2 (hT 0)

/-- **Uniqueness.**  Any two longitudes of a knot in the 3-sphere are isotopic, and so are any
two meridians: they are the images of isotopic knots. -/
theorem IsMeridianLongitude.exists_isotopicB (h : IsMeridianLongitude K N m l)
    (h' : IsMeridianLongitude K N' m' l') :
    (∃ P P' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      P.carrier = l ∧ P'.carrier = l' ∧ P.IsotopicB P') ∧
    ∃ Q Q' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Q.carrier = m ∧ Q'.carrier = m' ∧ Q.IsotopicB Q' := by
  obtain ⟨R, S, -, -, hz, rfl, rfl⟩ := h
  obtain ⟨R', S', -, -, hz', rfl, rfl⟩ := h'
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨k, hk⟩ := R.exists_isZeroFramed_twist
  obtain ⟨k', hk'⟩ := R'.exists_isZeroFramed_twist
  have key : ∀ T : Tube K, T.IsZeroFramed → ∃ U : Tube K,
      U.PreservesOrientation (Manifold.sphereOrientation 3) ∧ U.parallelHomology 0 = 1 ∧
      (U.parallel 0).carrier = (T.parallel 0).carrier ∧
      (U.meridian 0).carrier = (T.meridian 0).carrier := fun T hT => by
    obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
    exact ⟨T.conjOn c, hc, ((T.conjOn c).parallelHomology_eq_one_iff_of_carrier_eq T 0
      (T.carrier_parallel_conjOn c 0)).2 (hT 0), T.carrier_parallel_conjOn c 0,
      T.carrier_meridian_conjOn c 0⟩
  obtain ⟨A, hA, hA1, hAl, -⟩ := key S hz
  obtain ⟨A', hA', hA1', hAl', -⟩ := key S' hz'
  obtain ⟨B, hB, hB1, -, hBm⟩ := key _ hk
  obtain ⟨B', hB', hB1', -, hBm'⟩ := key _ hk'
  refine ⟨⟨A.parallel 0, A'.parallel 0, hAl, hAl', ?_⟩,
    ⟨B.meridian 0, B'.meridian 0, hBm.trans (R.carrier_meridian_twist k 0),
      hBm'.trans (R'.carrier_meridian_twist k' 0), ?_⟩⟩
  · exact A'.isotopic_of_parallelHomology_eq_one_of_preservesOrientation
      A 0 hA1' hA1 hA' hA (c := fun t => (t, 1)) (contDiff_id.prodMk contDiff_const)
      (fun _ => rfl) fun _ => rfl
  · exact B'.isotopic_of_parallelHomology_eq_one_of_preservesOrientation
      B 0 hB1' hB1 hB' hB (c := fun θ : ℝ => (0, Complex.exp (θ * Complex.I)))
      (contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))
      (fun _ => rfl) fun _ => rfl

/-! ### The peripheral pairs of the knot group -/

/-- The circles of a zero-framed tube of a knot in the 3-sphere, which are a meridian and a
longitude, are the images of two loops of the complement of the knot, at one base point, whose
classes are a peripheral pair of the group of the knot. -/
theorem exists_isPeripheralPair_of_isZeroFramed (T : Tube K) (hz : T.IsZeroFramed) :
    ∃ (x : K.complement) (a b : Path x x),
      IsMeridianLongitude K T.closedTube
        (Set.range fun s => ((a s : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (Set.range fun s => ((b s : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      IsPeripheralPair K (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b)) := by
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  have hz' : (T.conjOn c).IsZeroFramed := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ((T.conjOn c).parallelHomology_eq_one_iff_of_carrier_eq T 0
      (T.carrier_parallel_conjOn c 0)).2 (hz 0)
  refine ⟨(T.conjOn c).basePoint 0, (T.conjOn c).torusLoop 0 1 0, (T.conjOn c).torusLoop 0 0 1,
    ⟨T, T, rfl, rfl, hz, ?_, ?_⟩, T.conjOn c, hz', hc, Path.refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  · rw [← T.carrier_meridian_conjOn c 0, ← (T.conjOn c).range_apply_zero_exp 0]
    exact congrArg Set.range (funext fun s => ((T.conjOn c).coe_torusLoop_one_zero 0 s).symm)
  · rw [← T.carrier_parallel_conjOn c 0, ← (T.conjOn c).range_apply_two_pi_mul_one 0]
    exact congrArg Set.range (funext fun s => ((T.conjOn c).coe_torusLoop_zero_one 0 s).symm)

/-! ### The great circle -/

/-- On the `k` times twisted standard tube `(t, w) ↦ (e^{it}, e^{ikt} w) / √(1 + |w|²)` of the
great circle `t ↦ (e^{it}, 0)` of the 3-sphere, the meridian circle and the parallel circle are
a meridian and a longitude of the great circle exactly for `k = 0`. -/
theorem isMeridianLongitude_greatCircle_iff (k : ℤ) :
    IsMeridianLongitude SphereTube.greatCircle (SphereTube.tube k).closedTube
      ((SphereTube.tube k).meridian 0).carrier ((SphereTube.tube k).parallel 0).carrier ↔
      k = 0 :=
  (isMeridianLongitude_closedTube_iff _).trans (SphereTube.tube_isZeroFramed_iff k)

/-- **The great circle.**  For the great circle `t ↦ (e^{it}, 0)` of the 3-sphere, with the
neighbourhood of the points `(z₁, z₂)` with `|z₂|² ≤ 1/2`, whose boundary is the Clifford torus,
the circle `{(1, w) / √2 : |w| = 1}` is a meridian and the circle `{(z, 1) / √2 : |z| = 1}` is a
longitude. -/
theorem isMeridianLongitude_greatCircle :
    IsMeridianLongitude SphereTube.greatCircle
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 1 / √2 ∧ x.1 1 = 0}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 1 / √2 ∧ x.1 3 = 0} :=
  ⟨SphereTube.tube 0, SphereTube.tube 0, SphereTube.closedTube_tube_zero,
    SphereTube.closedTube_tube_zero, (SphereTube.tube_isZeroFramed_iff 0).2 rfl,
    SphereTube.carrier_meridian_tube 0, SphereTube.carrier_parallel_tube_zero⟩

/-- On the boundary of the neighbourhood `|z₂|² ≤ 1/2` of the great circle, some meridian meets
the longitude `{(z, 1) / √2}` in at least three points. -/
theorem exists_three_common_points_greatCircle :
    ∃ m', IsMeridianLongitude SphereTube.greatCircle
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2} m'
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 1 / √2 ∧ x.1 3 = 0} ∧
      ∃ p q r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        ∀ x ∈ ({p, q, r} : Set _),
          x ∈ m' ∧ x ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 1 / √2 ∧ x.1 3 = 0} :=
  isMeridianLongitude_greatCircle.exists_three_common_points

/-- The diagonal circle `{(z, z) / √2 : |z| = 1}` of the Clifford torus, which runs once along
the great circle and once around it, is not a longitude of the great circle, on the boundary of
any neighbourhood and with any meridian. -/
theorem not_isMeridianLongitude_greatCircle_diagonal :
    ¬ IsMeridianLongitude SphereTube.greatCircle N m
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = x.1 0 ∧ x.1 3 = x.1 1} := by
  rintro ⟨-, T, -, -, hz, -, hl⟩
  rw [← SphereTube.carrier_parallel_tube_one] at hl
  have h1 := ((SphereTube.tube 1).parallelHomology_eq_one_iff_of_carrier_eq T 0 hl.symm).2 (hz 0)
  have h2 : (SphereTube.tube 1).IsZeroFramed := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h1
  exact one_ne_zero ((SphereTube.tube_isZeroFramed_iff 1).1 h2)

end Sphere

end Knot
