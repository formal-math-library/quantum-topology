/-
Tests for framings of tubes.
-/
import Canon.Knot.Framing
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Lemmas.ComplementaryLemmas.TubeField.SelfLinking
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Kirby.HopfTubeWinding
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.SphereTubeWinding
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TrefoilLongitude
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.Knot.TubeUniqueIsotopy
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryHomologySphere
import Canon.Published3.Knot.ZeroFramed

/-!
# Tests for `Knot.Tube.IsZeroFramed` and `Knot.Tube.HasFraming`

General properties: a tube is zero-framed exactly when it has framing `0` on every component, two
framings of a component differ by a multiple of the order of the meridian, the loops that enter the
definitions run through the parallel and the meridian of the tube, and the classes of these two
loops commute in the fundamental group of the complement of the component; the parallel of a
zero-framed tube is moreover a product of commutators there.  Twisting a tube `k` times adds `k`
to its framing, and the conjugate tube has the opposite framing.  In the 3-sphere every tube has a
framing and exactly one zero-framed twist: the preferred longitude exists and is unique.  For a
knot, the tube is zero-framed exactly when its parallel is null-homologous in the knot complement.
In the 3-sphere and in Euclidean 3-space a tube is zero-framed exactly when each component has
linking number `0` with its parallel, and the framing of a positively oriented tube is the linking
number of the component with its parallel.  In Euclidean 3-space the tube is zero-framed exactly
when the link is 0-framed by the field of the tube.

Independence of the choices: the point `1` of the disc may be replaced by any non-zero point; two
tubes of a link differ by a twist; in the 3-sphere a tube is zero-framed exactly when its parallels
can be moved to the parallels of a given zero-framed tube in the complement of the components; and a
diffeomorphism carries zero-framed tubes to zero-framed tubes.  In a general 3-manifold only
components that are null-homologous in the manifold have zero-framed tubes.  Surgery along a
zero-framed tube of a knot of the 3-sphere with coefficient `1 / 0` gives the 3-sphere back, and
with coefficient `p / q` it can give the 3-sphere only if `p = ± 1`; it has first homology group
`ℤ / p`, which is infinite cyclic for the `0`-surgery, and it is an integral homology sphere
exactly when `p = ± 1`.  For a tube with framing `k` the surgery with coefficient `p / q` is an
integral homology sphere exactly when `p + q k = ± 1`, so that a tube which preserves the
orientation is zero-framed exactly when its surgeries with coefficients `1` and `-1` are integral
homology spheres.

Values on the great circle of the 3-sphere and its tubes
`(t, w) ↦ (e^{it}, e^{ikt} w) / √(1 + |w|²)`, which twist `k` times around the circle: in the
first homology of the complement of the great circle the meridian has infinite order and the
parallel of the tube with `k` twists is `k` times the meridian.  So this tube has framing `k` and
no other framing, the standard tube (`k = 0`) is zero-framed and the twisted ones are not; the
framing is the linking number of the great circle with the parallel.  The torus knot `T(p, q)` is
the curve of type `(p, q)` on the boundary torus of the zero-framed tube, and of no twisted one.

Values on the trefoil `T(2, 3)`: its tube that twists `k` times relative to the Clifford torus has
framing `6 + k`, so the tube along the Clifford torus has framing `6` and is not zero-framed.  The
tube that twists `-6` times is zero-framed, although its parallel, the preferred longitude of the
trefoil, is not null-homotopic in the complement of the knot.

Values on a link with two components, the complex Hopf link of the great circles
`t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})`: the tube `Kirby.hopfTube k` has framing `k` on the first
component and `0` on the second, each read in the complement of that component alone, and it is
zero-framed exactly for `k = 0`.
-/

namespace Knot

open scoped Manifold ContDiff

open unitInterval

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- Property. A tube is zero-framed exactly when it has framing `0` on every component. -/
theorem isZeroFramed_iff_hasFraming_zero (T : Tube L) :
    T.IsZeroFramed ↔ ∀ i, T.HasFraming i 0 := by
  simp [IsZeroFramed, HasFraming]

/-- Property. The loop of the parallel runs once through the parallel of the tube: its point at
the time `s` is the point of `T.parallel i` at the parameter `2πs`. -/
theorem coe_parallelLoop (T : Tube L) (i : Fin n) (s : I) :
    ((T.parallelLoop i s : ↥(Set.range (L i))ᶜ) : M) = T.parallel i 0 (2 * Real.pi * s) :=
  rfl

/-- Property. The loop of the meridian runs once through the meridian of the tube: its point at
the time `s` is the point of `T.meridian i` at the parameter `2πs`. -/
theorem coe_meridianLoop (T : Tube L) (i : Fin n) (s : I) :
    ((T.meridianLoop i s : ↥(Set.range (L i))ᶜ) : M) = T.meridian i 0 (2 * Real.pi * s) := by
  show T i (0, Complex.exp (2 * Real.pi * s * Complex.I)) =
    T i (0, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
  push_cast
  rfl

/-- Property. The parallel and the meridian of a tube commute in the fundamental group of the
complement of the component: both are loops on the boundary torus of the tube, the image of
the plane under the doubly periodic map `(u, v) ↦ T i (2πu, e^{2πiv})`. -/
theorem commute_parallelLoop_meridianLoop (T : Tube L) (i : Fin n) :
    Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop i))) := by
  let F : ℝ × ℝ → ↥(Set.range (L i))ᶜ := fun p =>
    ⟨T i (2 * Real.pi * p.1, Complex.exp (2 * Real.pi * p.2 * Complex.I)),
      T.apply_notMem_range i _ (Complex.exp_ne_zero _)⟩
  have hF : Continuous F :=
    Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _
  have h₁ : ∀ u v, F (u + 1, v) = F (u, v) := fun u v => by
    apply Subtype.ext
    show T i (2 * Real.pi * (u + 1), _) = T i (2 * Real.pi * u, _)
    rw [mul_add, mul_one, T.periodic]
  have h₂ : ∀ u v, F (u, v + 1) = F (u, v) := fun u v => by
    apply Subtype.ext
    show T i (_, Complex.exp (2 * Real.pi * ((v + 1 : ℝ) : ℂ) * Complex.I)) =
      T i (_, Complex.exp (2 * Real.pi * (v : ℂ) * Complex.I))
    have h : (2 * Real.pi * ((v + 1 : ℝ) : ℂ) * Complex.I : ℂ) =
        2 * Real.pi * (v : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hy : F (0, 0) = T.framingBase i := by
    apply Subtype.ext
    simp [F, framingBase]
  have hp : T.parallelLoop i = FundamentalGroup.gridLoop hF h₁ h₂ hy 1 0 := by
    ext s
    rw [FundamentalGroup.gridLoop_apply]
    show T i (2 * Real.pi * s, 1) = T i (2 * Real.pi * (0 + s * ((1 : ℤ) : ℝ)),
      Complex.exp (2 * Real.pi * ((0 + s * ((0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I))
    simp
  have hm : T.meridianLoop i = FundamentalGroup.gridLoop hF h₁ h₂ hy 0 1 := by
    ext s
    rw [FundamentalGroup.gridLoop_apply]
    show T i (0, Complex.exp (2 * Real.pi * s * Complex.I)) =
      T i (2 * Real.pi * (0 + s * ((0 : ℤ) : ℝ)),
        Complex.exp (2 * Real.pi * ((0 + s * ((1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I))
    simp
  rw [hp, hm]
  exact FundamentalGroup.gridLoop_commute hF h₁ h₂ hy 1 0 0 1

/-- Property. The preferred longitude and the meridian: for a zero-framed tube, the class of the
parallel in the fundamental group of the complement of the component commutes with the class of
the meridian, both being loops on the boundary torus, and it is a product of commutators. -/
theorem IsZeroFramed.commute_and_mem_commutator {T : Tube L} (hT : T.IsZeroFramed) (i : Fin n) :
    Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop i))) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)) ∈
        commutator (FundamentalGroup _ (T.framingBase i)) := by
  refine ⟨T.commute_parallelLoop_meridianLoop i, ?_⟩
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  exact hT i

/-- Property. If a tube has framing `k` on a component, then it has framing `k'` on that
component exactly when `k - k'` times the meridian is null-homologous in the complement of the
component. -/
theorem HasFraming.hasFraming_iff {T : Tube L} {i : Fin n} {k : ℤ} (h : T.HasFraming i k)
    (k' : ℤ) : T.HasFraming i k' ↔ T.meridianHomology i ^ (k - k') = 1 := by
  unfold HasFraming at h ⊢
  rw [h, zpow_sub, mul_inv_eq_one]

/-- Property. A tube whose parallel is null-homotopic in the complement of each component is
zero-framed. -/
theorem isZeroFramed_of_parallelLoop_homotopic_refl (T : Tube L)
    (h : ∀ i, (T.parallelLoop i).Homotopic (Path.refl (T.framingBase i))) : T.IsZeroFramed := by
  intro i
  unfold parallelHomology
  have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)) = 1 :=
    Quotient.sound (h i)
  rw [h1, map_one]

/-- Degenerate case. A tube of the empty link is zero-framed: there is no component to check. -/
theorem isZeroFramed_of_fin_zero {L : Link (𝓡 3) M 0} (T : Tube L) : T.IsZeroFramed :=
  fun i => i.elim0

/-- Property. Twisting a tube `k i` times around the `i`-th component, by
`(t, w) ↦ T i (t, e^{i k_i t} w)`, adds `k i` to its framing on that component. -/
theorem HasFraming.twist {T : Tube L} {i : Fin n} {a : ℤ} (h : T.HasFraming i a)
    (k : Fin n → ℤ) : (T.twist k).HasFraming i (a + k i) :=
  (T.hasFraming_twist_iff k i a).2 h

/-- Property. The conjugate tube `(t, w) ↦ T i (t, conj w)` has the same base point on each
boundary torus. -/
theorem framingBase_conj (T : Tube L) (i : Fin n) : T.conj.framingBase i = T.framingBase i := by
  apply Subtype.ext
  simp [framingBase]

/-- Property. The conjugate tube has the same parallel. -/
theorem parallelLoop_conj (T : Tube L) (i : Fin n) :
    (T.conj.parallelLoop i).cast (T.framingBase_conj i).symm (T.framingBase_conj i).symm =
      T.parallelLoop i := by
  ext s
  show T i (2 * Real.pi * s, (starRingEnd ℂ) 1) = T i (2 * Real.pi * s, 1)
  rw [map_one]

/-- Property. The meridian of the conjugate tube is the meridian of the tube, run backwards. -/
theorem meridianLoop_conj (T : Tube L) (i : Fin n) :
    (T.conj.meridianLoop i).cast (T.framingBase_conj i).symm (T.framingBase_conj i).symm =
      (T.meridianLoop i).symm := by
  ext s
  show T i (0, (starRingEnd ℂ) (Complex.exp (2 * Real.pi * s * Complex.I))) =
    T i (0, Complex.exp (2 * Real.pi * (σ s : ℝ) * Complex.I))
  rw [← Complex.exp_conj]
  congr 2
  have h : (2 * Real.pi * ((σ s : ℝ) : ℂ) * Complex.I) =
      (starRingEnd ℂ) (2 * Real.pi * (s : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, unitInterval.coe_symm_eq]
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Property. The conjugate tube `(t, w) ↦ T i (t, conj w)` has the opposite framing: the framing
is measured against the meridian of the tube, and the meridian of the conjugate tube runs the
other way. -/
theorem hasFraming_conj_iff (T : Tube L) (i : Fin n) (k : ℤ) :
    T.conj.HasFraming i k ↔ T.HasFraming i (-k) := by
  unfold HasFraming parallelHomology meridianHomology
  rw [← abelianization_eq_zpow_cast_iff (T.framingBase_conj i).symm, parallelLoop_conj,
    meridianLoop_conj, Path.Homotopic.Quotient.mk_symm, ← FundamentalGroup.inv_def, map_inv,
    inv_zpow, zpow_neg]

/-- Property. A tube is zero-framed exactly when its conjugate is: the two tubes have the same
parallels. -/
theorem conj_isZeroFramed_iff (T : Tube L) : T.conj.IsZeroFramed ↔ T.IsZeroFramed := by
  simp only [isZeroFramed_iff_hasFraming_zero, hasFraming_conj_iff, neg_zero]

/-- Property. A tube of a knot is zero-framed exactly when its parallel is null-homologous in the
knot complement: the class of a loop of the complement that runs once along the parallel
`s ↦ T 0 (2πs, 1)` is trivial in the abelianised group of the knot. -/
theorem isZeroFramed_iff_of_knot [T2Space M] {K : Link (𝓡 3) M 1} (T : Tube K)
    {y : K.complement} (γ : Path y y) (hγ : ∀ s : I, (γ s : M) = T 0 (2 * Real.pi * s, 1)) :
    T.IsZeroFramed ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 :=
  T.isZeroFramed_iff_abelianization_of_eq_one γ hγ

/-- Property. In the 3-sphere every tube has a framing on each component: the meridian generates
the first homology of the complement of the component. -/
theorem exists_hasFraming_sphere
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
    (i : Fin n) : ∃ k : ℤ, T.HasFraming i k :=
  haveI : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  T.exists_hasFraming i

/-- Property. In the 3-sphere every tube has exactly one zero-framed twist: the preferred
longitude of each component exists and is unique. -/
theorem existsUnique_twist_isZeroFramed_sphere
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) :
    ∃! k : Fin n → ℤ, (T.twist k).IsZeroFramed :=
  T.existsUnique_isZeroFramed_twist_sphere

/-- Property. The preferred longitude does not depend on the tube.  Let `A` be a zero-framed
tube of a link of the 3-sphere.  Another tube `B` of the link is zero-framed exactly when, for
each component, the parallel of `B` is joined to the parallel of `A` by a smooth family of knots
none of which meets the component. -/
theorem IsZeroFramed.isZeroFramed_iff_parallel_sphere
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Tube L}
    (hA : A.IsZeroFramed) (B : Tube L) :
    B.IsZeroFramed ↔ ∀ i, ∃ F : ℝ → Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 j p.2) ∧
        F 0 = B.parallel i ∧ F 1 = A.parallel i ∧ ∀ u t, F u 0 t ∉ Set.range (L i) := by
  refine forall_congr' fun i => ⟨fun hB => ?_, fun ⟨F, hF, h0, h1, hoff⟩ => ?_⟩
  · obtain ⟨-, -, k, ε, -, -, -, -, hfr, key⟩ := A.exists_twist_isotopicOff B i
    -- the two tubes do not differ by a twist
    have hk : k = 0 := by
      have h1 : (A.twist fun _ => k).HasFraming i (-k + k) := by
        unfold HasFraming
        rw [neg_add_cancel, zpow_zero]
        exact (hfr (fun _ => k) rfl).1 hB
      have h2 : A.HasFraming i (-k) := (A.hasFraming_twist_iff (fun _ => k) i (-k)).1 h1
      exact neg_eq_zero.1 (h2.unique_sphere ((A.isZeroFramed_iff_forall_hasFraming_zero).1 hA i))
    subst hk
    obtain ⟨D', hD', F, hF, h0, h1, hoff⟩ := key (fun t => (t, 1))
      (contDiff_id.prodMk contDiff_const) (B.parallel i) (fun t => rfl)
    have hDA : D' = A.parallel i := Link.ext fun j t => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [hD']
      show A i (t, _) = A i (t, 1)
      cases ε <;> simp
    exact ⟨F, hF, h0, h1.trans hDA, fun u t hx =>
      hoff u 0 t ⟨hx, fun t' h0 => absurd h0 one_ne_zero⟩⟩
  · exact (B.parallelHomology_eq_one_iff_of_isSmoothFamily A i F hF hoff
      (fun t => by rw [h0]; rfl) (fun t => by rw [h1]; rfl)).2 (hA i)

/-- Property. The preferred longitude of the sources, for every tube of every link of the
3-sphere: a tube is zero-framed exactly when each component has linking number `0` with its
parallel, the linking number of the two components of `T.corePair i`. -/
theorem isZeroFramed_iff_sphereLinkingNumber_corePair
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) :
    T.IsZeroFramed ↔ ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = 0 :=
  forall_congr' fun i => T.abelianization_parallel_eq_one_iff i (T.parallelLoop i) fun _ => rfl

/-- Property. For a tube of a link of the 3-sphere that preserves the orientation of the sphere,
the framing of a component is its linking number with the parallel of the tube, the linking
number of the two components of `T.corePair i`. -/
theorem hasFraming_iff_sphereLinkingNumber_corePair
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin n) (k : ℤ) :
    T.HasFraming i k ↔ (T.corePair i).sphereLinkingNumber 0 1 = k :=
  T.abelianization_eq_meridian_zpow_iff_of_frameDet_pos i
    ((preservesOrientation_sphere_iff T).1 hT i (0, 0)) (T.parallelLoop i) (T.meridianLoop i)
    (fun _ => rfl) (fun _ => rfl) k

/-- Property. The point `1` of the disc is no choice: for every non-zero `c`, a tube is
zero-framed exactly when each curve `t ↦ T i (t, c)` is null-homologous in the complement of its
component, the class of a loop `γ i` of that complement with `γ i s = T i (2πs, c)` being
trivial in the abelianised fundamental group. -/
theorem isZeroFramed_iff_of_pushOff (T : Tube L) {c : ℂ} (hc : c ≠ 0)
    {y : ∀ i, ↥(Set.range (L i))ᶜ} (γ : ∀ i, Path (y i) (y i))
    (hγ : ∀ i (s : I), ((γ i s : ↥(Set.range (L i))ᶜ) : M) = T i (2 * Real.pi * s, c)) :
    T.IsZeroFramed ↔ ∀ i,
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) = 1 := by
  refine forall_congr' fun i => ?_
  -- the free homotopy that moves the point `1` of the disc to `c` off the origin
  let K : C(I × I, ↥(Set.range (L i))ᶜ) :=
    ⟨fun p => ⟨T i (2 * Real.pi * p.2, Complex.exp (p.1 * Complex.log c)),
        T.apply_notMem_range i _ (Complex.exp_ne_zero _)⟩,
      Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _⟩
  have hK : ∀ r, K (r, 0) = K (r, 1) := fun r => Subtype.ext (by
    show T i (2 * Real.pi * ((0 : I) : ℝ), _) = T i (2 * Real.pi * ((1 : I) : ℝ), _)
    have h := T.periodic i 0 (Complex.exp (r * Complex.log c))
    simpa using h.symm)
  have hy : y i = K (1, 0) := Subtype.ext (by
    have h := hγ i 0
    rw [(γ i).source] at h
    rw [h]
    show T i (2 * Real.pi * ((0 : I) : ℝ), c) =
      T i (2 * Real.pi * ((0 : I) : ℝ), Complex.exp (((1 : I) : ℝ) * Complex.log c))
    simp [Complex.exp_log hc])
  let δ : Path (T.framingBase i) (y i) :=
    { toFun := fun r => K (r, 0)
      continuous_toFun := K.continuous.comp (continuous_id.prodMk continuous_const)
      source' := Subtype.ext (by
        show T i (2 * Real.pi * ((0 : I) : ℝ), Complex.exp (((0 : I) : ℝ) * Complex.log c)) =
          T i (0, 1)
        simp)
      target' := hy.symm }
  have key := FundamentalGroup.transport_of_freeHomotopy K hK (T.parallelLoop i) (γ i) δ
    (fun s => Subtype.ext (by
      show T i (2 * Real.pi * s, 1) =
        T i (2 * Real.pi * s, Complex.exp (((0 : I) : ℝ) * Complex.log c))
      simp))
    (fun s => Subtype.ext (by
      rw [hγ i s]
      show T i (2 * Real.pi * s, c) =
        T i (2 * Real.pi * s, Complex.exp (((1 : I) : ℝ) * Complex.log c))
      simp [Complex.exp_log hc]))
    (fun r => rfl)
  show Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (T.parallelLoop i))) = 1 ↔ _
  rw [← key, abelianization_mulEquivOfPath_eq_one_iff]

/-- Property. Zero-framed tubes are carried to zero-framed tubes by diffeomorphisms: the image
of a tube under a diffeomorphism of 3-manifolds, a tube of the image link, is zero-framed exactly
when the tube is. -/
theorem mapDiffeo_isZeroFramed_iff {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') :
    (T.mapDiffeo Φ).IsZeroFramed ↔ T.IsZeroFramed :=
  T.isZeroFramed_mapDiffeo_iff Φ

/-- Property. Two tubes of the same link differ by a twist, as far as the framing is concerned:
for tubes `A` and `B` of a link there are integers `k i` such that `B` is zero-framed exactly
when the tube `A` twisted `k i` times around the `i`-th component is. -/
theorem exists_twist_isZeroFramed_iff (A B : Tube L) :
    ∃ k : Fin n → ℤ, B.IsZeroFramed ↔ (A.twist k).IsZeroFramed := by
  have h : ∀ i, ∃ k : ℤ, ∀ k' : Fin n → ℤ, k' i = k →
      (B.parallelHomology i = 1 ↔ (A.twist k').parallelHomology i = 1) := fun i => by
    obtain ⟨-, -, k, -, -, -, -, -, h, -⟩ := A.exists_twist_isotopicOff B i
    exact ⟨k, h⟩
  choose k hk using h
  exact ⟨k, forall_congr' fun i => hk i k rfl⟩

/-- Property. Only null-homologous components have zero-framed tubes: if a tube of a link is
zero-framed, then each component of the link is null-homologous in the ambient manifold, the
class of a loop `γ` with `γ s = L i (2πs)` being trivial in the abelianised fundamental group of
the manifold. -/
theorem IsZeroFramed.abelianization_component_eq_one {T : Tube L} (hT : T.IsZeroFramed)
    (i : Fin n) {x : M} (γ : Path x x) (hγ : ∀ s : I, γ s = L i (2 * Real.pi * s)) :
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  let ι : C(↥(Set.range (L i))ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the parallel is null-homologous in the manifold
  have h1 : Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((T.parallelLoop i).map ι.continuous))) = 1 := by
    have h := congrArg (Abelianization.map (FundamentalGroup.map ι (T.framingBase i))) (hT i)
    rw [map_one] at h
    exact h
  -- the parallel is pushed onto the component through the discs of the tube
  let K : C(I × I, M) :=
    ⟨fun p => T i (2 * Real.pi * p.2, ((1 - (p.1 : ℝ) : ℝ) : ℂ)),
      (T.contMDiff i).continuous.comp (by fun_prop)⟩
  have hK : ∀ r, K (r, 0) = K (r, 1) := fun r => by
    show T i (2 * Real.pi * ((0 : I) : ℝ), _) = T i (2 * Real.pi * ((1 : I) : ℝ), _)
    have h := T.periodic i 0 ((1 - (r : ℝ) : ℝ) : ℂ)
    simpa using h.symm
  have hx : x = K (1, 0) := by
    have h := hγ 0
    rw [γ.source] at h
    rw [h]
    show L i (2 * Real.pi * ((0 : I) : ℝ)) =
      T i (2 * Real.pi * ((0 : I) : ℝ), ((1 - ((1 : I) : ℝ) : ℝ) : ℂ))
    simp [T.core]
  let δ : Path (ι (T.framingBase i)) x :=
    { toFun := fun r => K (r, 0)
      continuous_toFun := K.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by
        show T i (2 * Real.pi * ((0 : I) : ℝ), ((1 - ((0 : I) : ℝ) : ℝ) : ℂ)) = T i (0, 1)
        simp
      target' := hx.symm }
  have key := FundamentalGroup.transport_of_freeHomotopy K hK
    ((T.parallelLoop i).map ι.continuous) γ δ
    (fun s => by
      show T i (2 * Real.pi * s, 1) = T i (2 * Real.pi * s, ((1 - ((0 : I) : ℝ) : ℝ) : ℂ))
      simp)
    (fun s => by
      rw [hγ s]
      show L i (2 * Real.pi * s) = T i (2 * Real.pi * s, ((1 - ((1 : I) : ℝ) : ℝ) : ℂ))
      simp [T.core])
    (fun r => rfl)
  rw [← key, abelianization_mulEquivOfPath_eq_one_iff]
  exact h1

/-- Value. The surgeries along a zero-framed tube of a knot of the 3-sphere that give the
3-sphere back: the surgery with coefficient `1 / 0 = ∞`, the trivial surgery, does, and if the
surgery with coefficient `p / q` does, then `p = ± 1`.  So the `0`-surgery, along the preferred
longitude itself, never gives the 3-sphere. -/
theorem IsZeroFramed.isDehnSurgery_sphere
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    (hT : T.IsZeroFramed) :
    Manifold3.IsDehnSurgery T (fun _ => 1) (fun _ => 0)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      ∀ p q : Fin 1 → ℤ, Manifold3.IsDehnSurgery T p q
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → p 0 = 1 ∨ p 0 = -1 := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  refine ⟨Manifold3.isDehnSurgery_one_zero T, fun p q h => ?_⟩
  have h1 := h.eq_one_or_eq_neg_one_of_simplyConnectedSpace
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0)
  rwa [mul_zero, add_zero] at h1

/-- Value. Surgery with coefficient `± 1 / q` along a zero-framed tube of a knot in a compact
simply connected 3-manifold, for instance the 3-sphere, gives an integral homology sphere. -/
theorem IsZeroFramed.isIntegralHomologySphere_of_isOrientedDehnSurgery.{u}
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [SimplyConnectedSpace Y]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oY : Manifold.Orientation (𝓡 3) Y} {K : Link (𝓡 3) Y 1}
    {T : Tube K} (hT : T.IsZeroFramed) {p q : Fin 1 → ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : Manifold3.IsOrientedDehnSurgery oY T p q oM) (hp : p 0 = 1 ∨ p 0 = -1) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M :=
  hs.isIntegralHomologySphere hT hp

/-- Property. The framing number decides which surgeries are homology spheres: for a tube of a
knot of the 3-sphere whose parallel is homologous to `k` times its meridian in the knot
complement, the surgery with coefficient `p / q` along the tube is an integral homology sphere
exactly when `p + q k` is `1` or `-1`. -/
theorem isIntegralHomologySphere_surgery_iff_of_hasFraming
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} {p q : Fin 1 → ℤ} {k : ℤ}
    (hk : T.HasFraming 0 k) (hs : Manifold3.IsOrientedDehnSurgery o T p q oN) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N ↔ p 0 + q 0 * k = 1 ∨ p 0 + q 0 * k = -1 :=
  hs.isIntegralHomologySphere_iff hk

/-- Value. The first homology of the surgeries along the preferred longitude: for a zero-framed
tube of a knot of the 3-sphere, the first singular homology group with integer coefficients of
the surgery with coefficient `p / q` is cyclic of order `|p|`.  Here `ZMod 0` is the group of
the integers. -/
theorem IsZeroFramed.nonempty_homologyOne_addEquiv_zmod.{u}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    (hT : T.IsZeroFramed)
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} {p q : Fin 1 → ℤ}
    (hs : Manifold3.IsOrientedDehnSurgery o T p q oN) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)) ≃+ ZMod (p 0).natAbs) := by
  have h := hs.nonempty_homologyOne_addEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0)
  rwa [mul_zero, add_zero] at h

/-- Value. The `0`-surgery along a zero-framed tube of a knot of the 3-sphere, which glues the
meridian of the new solid torus to the preferred longitude, has infinite cyclic first homology
group. -/
theorem IsZeroFramed.nonempty_homologyOne_addEquiv_int.{u}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    (hT : T.IsZeroFramed)
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} {q : Fin 1 → ℤ}
    (hs : Manifold3.IsOrientedDehnSurgery o T (fun _ => 0) q oN) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)) ≃+ ℤ) :=
  hT.nonempty_homologyOne_addEquiv_zmod hs

/-- Value. Surgery with coefficient `p / q` along a zero-framed tube of a knot of the 3-sphere
is an integral homology sphere exactly when `p` is `1` or `-1`. -/
theorem IsZeroFramed.isIntegralHomologySphere_surgery_iff.{u}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    (hT : T.IsZeroFramed)
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} {p q : Fin 1 → ℤ}
    (hs : Manifold3.IsOrientedDehnSurgery o T p q oN) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N ↔ p 0 = 1 ∨ p 0 = -1 :=
  hs.isIntegralHomologySphere_iff_of_isZeroFramed hT

/-- Characterisation through surgery. A tube of a knot of the 3-sphere that preserves the
orientation is zero-framed exactly when the surgeries along it with the coefficients `1 / 1` and
`1 / (-1)` are integral homology spheres: for a tube with framing `k` the first homology of
these two surgeries has order `|1 + k|` and `|1 - k|`. -/
theorem isZeroFramed_iff_forall_surgery_isIntegralHomologySphere
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    T.IsZeroFramed ↔ ∀ m : ℤ, m = 1 ∨ m = -1 → ∀ (N : Type) [TopologicalSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (oN : Manifold.Orientation (𝓡 3) N),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1) (fun _ => m)
        oN → Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
  constructor
  · intro h0 m _ N _ _ _ oN hs
    exact (hs.isIntegralHomologySphere_iff_of_isZeroFramed h0).2 (Or.inl rfl)
  · intro h
    obtain ⟨k, hk, -⟩ := T.existsUnique_hasFraming_sphere 0
    have key : ∀ m : ℤ, m = 1 ∨ m = -1 → 1 + m * k = 1 ∨ 1 + m * k = -1 := by
      intro m hm
      have hdet : ∀ i : Fin 1, (fun _ : Fin 1 => (1 : ℤ)) i * (fun _ : Fin 1 => (1 : ℤ)) i -
          (fun _ : Fin 1 => m) i * (fun _ : Fin 1 => (0 : ℤ)) i = 1 := fun _ => by simp
      obtain ⟨oN, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        hT hdet
      exact (hs.isIntegralHomologySphere_iff hk).1 (h m hm _ oN hs)
    have h1 := key 1 (Or.inl rfl)
    have h2 := key (-1) (Or.inr rfl)
    have hk0 : k = 0 := by omega
    rw [T.isZeroFramed_iff_forall_hasFraming_zero, Fin.forall_fin_one, ← hk0]
    exact hk

section Euclidean

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Property. In Euclidean 3-space a tube has framing `k` on the `i`-th component exactly when
the Gauss linking integral of the component with the parallel is `k` times that of the component
with the meridian, which is `4π` when the frame of the tube is positively oriented and `-4π`
otherwise. -/
theorem hasFraming_iff_linkingIntegral (T : Tube L) (i : Fin n) (k : ℤ) :
    T.HasFraming i k ↔ linkingIntegral (L i) (T.parallel i 0) =
      4 * Real.pi * Real.sign (T.coreFrameDet i) * k :=
  T.abelianization_eq_meridian_zpow_iff i (((T.parallel i).contDiff 0).of_le ENat.LEInfty.out)
    (fun u t h => T.apply_notMem_range i t one_ne_zero ⟨u, h⟩) (T.parallelLoop i)
    (T.meridianLoop i) (fun _ => rfl) (fun _ => rfl) k

/-- Property. A tube in Euclidean 3-space is zero-framed exactly when each component has Gauss
linking integral `0` with its parallel. -/
theorem isZeroFramed_iff_linkingIntegral (T : Tube L) :
    T.IsZeroFramed ↔ ∀ i, linkingIntegral (L i) (T.parallel i 0) = 0 := by
  rw [isZeroFramed_iff_hasFraming_zero]
  refine forall_congr' fun i => ?_
  rw [hasFraming_iff_linkingIntegral, Int.cast_zero, mul_zero]

/-- Property. The link with 0-framed links with a field: a tube in Euclidean 3-space is zero-framed
exactly when its link is 0-framed by the field of the tube, the velocity at which the curves
`s ↦ T i (t, s)` leave the component. -/
theorem isZeroFramed_iff_isZeroFramed_framedLink (T : Tube L) :
    T.IsZeroFramed ↔
      Published3.FramedLink.IsZeroFramed (ComplementaryLemmas.TubeField.framedLink T) := by
  rw [isZeroFramed_iff_linkingIntegral]
  refine forall_congr' fun i => ?_
  rw [ComplementaryLemmas.TubeField.isSelfLinkingNumber_component_iff, Int.cast_zero, mul_zero]

/-- Property. The preferred longitude of the sources: a tube in Euclidean 3-space is zero-framed
exactly when each component has linking number `0` with its parallel, the linking number of the
two components of `T.corePair i`. -/
theorem isZeroFramed_iff_linkingNumber_corePair (T : Tube L) :
    T.IsZeroFramed ↔ ∀ i, (T.corePair i).linkingNumber 0 1 = 0 := by
  rw [isZeroFramed_iff_linkingIntegral]
  refine forall_congr' fun i => ?_
  have h0 : T.corePair i 0 = L i := funext fun t => T.corePair_zero i t
  have h1 : T.corePair i 1 = T.parallel i 0 := funext fun t => T.corePair_one i t
  have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
  obtain ⟨m, hm⟩ := exists_int_linkingIntegral ((L.contDiff i).of_le ENat.LEInfty.out)
    (((T.parallel i).contDiff 0).of_le ENat.LEInfty.out) (L.periodic i)
    ((T.parallel i).periodic 0) (fun u t h => T.apply_notMem_range i t one_ne_zero ⟨u, h⟩)
  rw [Link.linkingNumber_of_ne _ (by decide : (0 : Fin 2) ≠ 1), h0, h1, hm,
    mul_div_cancel_left₀ _ hpos.ne', round_intCast]
  constructor
  · intro h
    have h2 : (m : ℝ) = 0 := (mul_eq_zero.1 h).resolve_left hpos.ne'
    exact_mod_cast h2
  · intro h
    rw [h, Int.cast_zero, mul_zero]

/-- Property. For a tube in Euclidean 3-space whose frame is positively oriented, the framing of
a component is its linking number with the parallel of the tube, the linking number of the two
components of `T.corePair i`. -/
theorem hasFraming_iff_linkingNumber_corePair (T : Tube L) (i : Fin n)
    (hT : 0 < T.coreFrameDet i) (k : ℤ) :
    T.HasFraming i k ↔ (T.corePair i).linkingNumber 0 1 = k := by
  have h0 : T.corePair i 0 = L i := funext fun t => T.corePair_zero i t
  have h1 : T.corePair i 1 = T.parallel i 0 := funext fun t => T.corePair_one i t
  have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
  rw [hasFraming_iff_linkingIntegral, Real.sign_of_pos hT, mul_one,
    Link.linkingNumber_of_ne _ (by decide : (0 : Fin 2) ≠ 1), h0, h1]
  constructor
  · intro h
    rw [h, mul_div_cancel_left₀ _ hpos.ne', round_intCast]
  · intro h
    obtain ⟨m, hm⟩ := exists_int_linkingIntegral ((L.contDiff i).of_le ENat.LEInfty.out)
      (((T.parallel i).contDiff 0).of_le ENat.LEInfty.out) (L.periodic i)
      ((T.parallel i).periodic 0) (fun u t h => T.apply_notMem_range i t one_ne_zero ⟨u, h⟩)
    rw [hm, mul_div_cancel_left₀ _ hpos.ne', round_intCast] at h
    rw [hm, h]

end Euclidean

end Tube

namespace SphereTube

/-- Value. In the first homology of the complement of the great circle of the 3-sphere, the
parallel of the tube with `k` twists is `k` times the meridian. -/
theorem parallelHomology_tube (k : ℤ) (i : Fin 1) :
    (tube k).parallelHomology i = (tube k).meridianHomology i ^ k := by
  unfold Tube.parallelHomology Tube.meridianHomology
  rw [← map_zpow, abelianization_of_eq_iff (range_greatCircle i), map_zpow,
    groupEquivOfEq_parallel k (range_greatCircle i) _ (fun _ => rfl),
    groupEquivOfEq_meridian k (range_greatCircle i) _ (fun _ => rfl), ← ofAdd_zsmul]
  simp

/-- Value. In the first homology of the complement of the great circle of the 3-sphere, the
meridian of a tube has infinite order. -/
theorem meridianHomology_tube_zpow_eq_one_iff (k n : ℤ) (i : Fin 1) :
    (tube k).meridianHomology i ^ n = 1 ↔ n = 0 := by
  unfold Tube.meridianHomology
  rw [← map_zpow, ← map_one Abelianization.of, abelianization_of_eq_iff (range_greatCircle i),
    map_zpow, map_one, groupEquivOfEq_meridian k (range_greatCircle i) _ (fun _ => rfl),
    ← ofAdd_zsmul, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  simp

/-- Value. The tube of the great circle of the 3-sphere that twists `k` times around the circle
has framing `k` and no other framing. -/
theorem hasFraming_tube_iff (k n : ℤ) (i : Fin 1) : (tube k).HasFraming i n ↔ n = k := by
  rw [(show (tube k).HasFraming i k from parallelHomology_tube k i).hasFraming_iff,
    meridianHomology_tube_zpow_eq_one_iff, sub_eq_zero, eq_comm]

/-- Example. The tube of the great circle of the 3-sphere with two twists has framing `2`. -/
theorem hasFraming_tube_two : (tube 2).HasFraming 0 2 :=
  (hasFraming_tube_iff 2 2 0).2 rfl

/-- Example. The tube of the great circle of the 3-sphere with one twist in the negative
direction has framing `-1`. -/
theorem hasFraming_tube_neg_one : (tube (-1)).HasFraming 0 (-1) :=
  (hasFraming_tube_iff (-1) (-1) 0).2 rfl

/-- Non-example. The tube with one twist does not have framing `0`. -/
theorem not_hasFraming_tube_one_zero : ¬ (tube 1).HasFraming 0 0 := by
  rw [hasFraming_tube_iff]
  decide

/-- Non-example. The tube with one twist does not have framing `-1`: the sign of the framing is
that of the twist. -/
theorem not_hasFraming_tube_one_neg_one : ¬ (tube 1).HasFraming 0 (-1) := by
  rw [hasFraming_tube_iff]
  decide

/-- Property. The framing of a tube of the great circle of the 3-sphere is unique. -/
theorem hasFraming_tube_unique {k n n' : ℤ} {i : Fin 1} (h : (tube k).HasFraming i n)
    (h' : (tube k).HasFraming i n') : n = n' :=
  ((hasFraming_tube_iff k n i).1 h).trans ((hasFraming_tube_iff k n' i).1 h').symm

/-- Value. The tube of the great circle with `k` twists is zero-framed exactly when `k = 0`. -/
theorem isZeroFramed_tube_iff (k : ℤ) : (tube k).IsZeroFramed ↔ k = 0 := by
  rw [Tube.isZeroFramed_iff_hasFraming_zero]
  constructor
  · intro h
    exact ((hasFraming_tube_iff k 0 0).1 (h 0)).symm
  · rintro rfl i
    exact (hasFraming_tube_iff 0 0 i).2 rfl

/-- Example. The standard tube `(t, w) ↦ (e^{it}, w) / √(1 + |w|²)` of the great circle of the
3-sphere is zero-framed. -/
theorem isZeroFramed_tube_zero : (tube 0).IsZeroFramed :=
  (isZeroFramed_tube_iff 0).2 rfl

/-- Non-example. The tube of the great circle with one twist is not zero-framed. -/
theorem not_isZeroFramed_tube_one : ¬ (tube 1).IsZeroFramed := by
  rw [isZeroFramed_tube_iff]
  decide

/-- Non-example. The tube of the great circle with one twist in the negative direction is not
zero-framed. -/
theorem not_isZeroFramed_tube_neg_one : ¬ (tube (-1)).IsZeroFramed := by
  rw [isZeroFramed_tube_iff]
  decide

/-- Value. The conjugate of the tube of the great circle with `k` twists has framing `-k` and no
other framing. -/
theorem hasFraming_conj_tube_iff (k n : ℤ) (i : Fin 1) :
    (tube k).conj.HasFraming i n ↔ n = -k := by
  rw [Tube.hasFraming_conj_iff, hasFraming_tube_iff, neg_eq_iff_eq_neg]

/-- Value. The framing of the tube of the great circle with `k` twists is the linking number of
the great circle with the parallel of the tube. -/
theorem hasFraming_tube_iff_sphereLinkingNumber (k n : ℤ) :
    (tube k).HasFraming 0 n ↔ ((tube k).corePair 0).sphereLinkingNumber 0 1 = n := by
  rw [hasFraming_tube_iff, sphereLinkingNumber_corePair_tube, eq_comm]

/-- Example. The torus knot `T(p, q)`, `q ≠ 0`, is the `(p, q)`-cable of the zero-framed unknot
and of no other framing of it: the torus knot is the curve `t ↦ T 0 (q t, e^{ipt})` on the
boundary torus of the tube `T` of the great circle with `k` twists, which runs `q` times along
the great circle and turns `p` times around it, exactly when this tube is zero-framed. -/
theorem torusKnot_apply_eq_tube_iff_isZeroFramed (p q : ℤ) (h : Int.gcd p q = 1) (hq : q ≠ 0)
    (k : ℤ) :
    (∀ t : ℝ, torusKnot p q h 0 t =
        tube k 0 ((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))) ↔
      (tube k).IsZeroFramed := by
  rw [isZeroFramed_tube_iff]
  constructor
  · intro hk
    by_contra hk0
    have hkq : ((k : ℝ) * q) ≠ 0 := mul_ne_zero (by exact_mod_cast hk0) (by exact_mod_cast hq)
    -- at the time `t = π / (k q)` the twisted tube has turned the point half way around
    have ht := hk (Real.pi / (k * q))
    rw [torusKnot_apply_eq_tube] at ht
    have h4 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) ht
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h4
    have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h4
    change tubeFun 0 _ 2 = tubeFun k _ 2 at h2
    change tubeFun 0 _ 3 = tubeFun k _ 3 at h3
    rw [tubeFun_apply_two, tubeFun_apply_two] at h2
    rw [tubeFun_apply_three, tubeFun_apply_three] at h3
    have hρ := (rho_pos ((q : ℝ) * (Real.pi / (k * q)),
      Complex.exp (((p : ℝ) * (Real.pi / (k * q)) : ℝ) * Complex.I))).ne'
    have e : twist 0 ((q : ℝ) * (Real.pi / (k * q)),
          Complex.exp (((p : ℝ) * (Real.pi / (k * q)) : ℝ) * Complex.I)) =
        twist k ((q : ℝ) * (Real.pi / (k * q)),
          Complex.exp (((p : ℝ) * (Real.pi / (k * q)) : ℝ) * Complex.I)) :=
      Complex.ext (mul_left_cancel₀ (inv_ne_zero hρ) h2) (mul_left_cancel₀ (inv_ne_zero hρ) h3)
    have harg : ((k : ℂ) * (((q : ℝ) * (Real.pi / (k * q)) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      have hr : (k : ℝ) * ((q : ℝ) * (Real.pi / (k * q))) = Real.pi := by
        field_simp
      have hc : ((k : ℂ) * (((q : ℝ) * (Real.pi / (k * q)) : ℝ) : ℂ)) = (Real.pi : ℂ) := by
        exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hr
      rw [hc]
    simp only [twist, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul] at e
    rw [harg, Complex.exp_pi_mul_I] at e
    have hne := Complex.exp_ne_zero (((p : ℝ) * (Real.pi / (k * q)) : ℝ) * Complex.I)
    have : (2 : ℂ) * Complex.exp (((p : ℝ) * (Real.pi / (k * q)) : ℝ) * Complex.I) = 0 := by
      linear_combination e
    exact hne ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  · rintro rfl t
    exact torusKnot_apply_eq_tube p q h t

end SphereTube

namespace TorusKnotTube

/-- Value. The tube of the trefoil `T(2, 3)` that twists `k` times relative to the Clifford torus
has framing `6 + k` and no other framing: the Clifford torus frames the torus knot `T(p, q)` by
`p q`. -/
theorem hasFraming_tube_two_three_iff (k m : ℤ) :
    (tube 2 3 (by decide) k).HasFraming 0 m ↔ m = 6 + k := by
  rw [hasFraming_tube_iff]
  norm_num

/-- Value. The tube of the trefoil `T(2, 3)` that twists `k` times relative to the Clifford torus
is zero-framed exactly when `k = -6`. -/
theorem isZeroFramed_tube_two_three_iff (k : ℤ) :
    (tube 2 3 (by decide) k).IsZeroFramed ↔ k = -6 := by
  rw [isZeroFramed_tube_iff]
  norm_num

/-- Example. The tube of the trefoil `T(2, 3)` along the Clifford torus has framing `6`. -/
theorem hasFraming_tube_two_three : (tube 2 3 (by decide) 0).HasFraming 0 6 :=
  (hasFraming_tube_two_three_iff 0 6).2 (by norm_num)

/-- Non-example. The tube of the trefoil `T(2, 3)` along the Clifford torus is not
zero-framed. -/
theorem not_isZeroFramed_tube_two_three : ¬ (tube 2 3 (by decide) 0).IsZeroFramed := by
  rw [isZeroFramed_tube_two_three_iff]
  norm_num

/-- Example. The tube of the trefoil `T(2, 3)` that twists `-6` times relative to the Clifford
torus is zero-framed. -/
theorem isZeroFramed_tube_two_three : (tube 2 3 (by decide) (-6)).IsZeroFramed :=
  (isZeroFramed_tube_two_three_iff (-6)).2 rfl

/-- Example. Zero-framed is weaker than a null-homotopic parallel: the tube of the trefoil
`T(2, 3)` that twists `-6` times is zero-framed, but its parallel, the preferred longitude of the
trefoil, is not null-homotopic in the complement of the knot.  So the converse of
`Knot.Tube.isZeroFramed_of_parallelLoop_homotopic_refl` fails. -/
theorem isZeroFramed_tube_two_three_and_not_homotopic_refl :
    (tube 2 3 (by decide) (-6)).IsZeroFramed ∧
      ¬ ((tube 2 3 (by decide) (-6)).parallelLoop 0).Homotopic (Path.refl _) :=
  ⟨isZeroFramed_tube_two_three, fun hh =>
    fromPath_parallel_two_three_ne_one (by decide) (-6) _ (fun _ => rfl) (Quotient.sound hh)⟩

end TorusKnotTube

end Knot

namespace Kirby

open unitInterval Knot Knot.SphereTube

/-- Value. A link with two components: in the tube `hopfTube k` of the complex Hopf link, whose
first solid torus twists `k` times around the great circle `t ↦ (e^{it}, 0)`, the first component
has framing `k` and no other framing.  The framing is read in the complement of the first
component alone, where its parallel `t ↦ (e^{it}, e^{ikt}) / √2` is `k` times the meridian, though
this parallel also winds once around the second component. -/
theorem hasFraming_hopfTube_zero_iff (k n : ℤ) : (hopfTube k).HasFraming 0 n ↔ n = k := by
  have hp := groupEquivOfEq_parallel k range_complexHopf_zero ((hopfTube k).parallelLoop 0)
    fun s => hopfTube_zero_apply_of_norm_eq_one k _ norm_one
  have hm := groupEquivOfEq_meridian k range_complexHopf_zero ((hopfTube k).meridianLoop 0)
    fun s => hopfTube_zero_apply_of_norm_eq_one k _ (by
      rw [show (2 * Real.pi * (s : ℂ) * Complex.I) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _)
  unfold Tube.HasFraming Tube.parallelHomology Tube.meridianHomology
  rw [← map_zpow, abelianization_of_eq_iff range_complexHopf_zero, map_zpow, hp, hm,
    ← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff]
  simp [eq_comm]

/-- Value. In the tube `hopfTube k` of the complex Hopf link the second component
`t ↦ (0, e^{it})` has framing `0` and no other framing: its parallel does not wind around it. -/
theorem hasFraming_hopfTube_one_iff (k n : ℤ) : (hopfTube k).HasFraming 1 n ↔ n = 0 := by
  have hp := coWinding_hopfTube_one k (subset_refl _) ((hopfTube k).parallelLoop 1)
    (fun s => 2 * Real.pi * s) ⟨fun _ => 0, continuous_const⟩ (fun s => by
      show hopfTube k 1 (2 * Real.pi * s, 1) = _
      simp) 0 (by simp)
  have hm := coWinding_hopfTube_one k (subset_refl _) ((hopfTube k).meridianLoop 1)
    (fun _ => 0) ⟨fun s => 2 * Real.pi * s, by fun_prop⟩ (fun s => by
      show hopfTube k 1 (0, Complex.exp (2 * Real.pi * s * Complex.I)) =
        hopfTube k 1 (0, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
      push_cast
      rfl) 1 (by simp)
  unfold Tube.HasFraming Tube.parallelHomology Tube.meridianHomology
  rw [← map_zpow, abelianization_of_eq_iff_of_injective _ (coWinding_injective _), map_zpow, hp,
    hm, ← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff]
  simp [eq_comm]

/-- Value. The tube `hopfTube k` of the complex Hopf link is zero-framed exactly when `k = 0`:
each parallel is then null-homologous in the complement of its own component. -/
theorem isZeroFramed_hopfTube_iff (k : ℤ) : (hopfTube k).IsZeroFramed ↔ k = 0 := by
  rw [Tube.isZeroFramed_iff_hasFraming_zero, Fin.forall_fin_two, hasFraming_hopfTube_zero_iff,
    hasFraming_hopfTube_one_iff]
  simp [eq_comm]

/-- Example. The untwisted tube of the complex Hopf link is zero-framed, although the parallel of
each component winds once around the other component and so is not null-homologous in the
complement of the whole link. -/
theorem isZeroFramed_hopfTube_zero : (hopfTube 0).IsZeroFramed :=
  (isZeroFramed_hopfTube_iff 0).2 rfl

/-- Non-example. The tube of the complex Hopf link whose first solid torus twists once is not
zero-framed. -/
theorem not_isZeroFramed_hopfTube_one : ¬ (hopfTube 1).IsZeroFramed := by
  rw [isZeroFramed_hopfTube_iff]
  decide

end Kirby
