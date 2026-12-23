/-
The dual of an integral surgery that gives the 3-sphere, with its slope.
-/
import Canon.Lemmas.FloerApplications.LensSpace.DualKnot.LiftSign
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# The dual knot

If an integral surgery on a lifted knot of `L(p, q)` gives the 3-sphere, then the core of the new
solid torus is a knot of the 3-sphere on which an integral surgery gives `L(p, q)` back, and the
slope is `1` modulo `p` times the sign with which it is a multiple of `p`.

## Main results

* `FarFloer.LensDual.exists_dual_data`: the dual knot, with surgery data whose new solid torus is
  the tube of the lifted knot run backwards.
* `FarFloer.LensDual.isOrientedDehnSurgery_rev`: the surgery relation of such data.
-/

open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensDual

open LensBerge (Projection zc wc S3)

/-- A map of the complement turns no times along the parallel of a zero-framed tube. -/
theorem hasTurns_parallel_of_isZeroFramed {C : Knot.Link (𝓡 3) S3 1} {T : Knot.Tube C}
    (hT : T.IsZeroFramed) (u : C(↥C.complement, Circle)) :
    Circle.HasTurns (fun τ => C.extendOne u (T 0 (2 * π * τ, 1))) 0 := by
  have hmem : ∀ x : S3, x ∈ (range (C 0))ᶜ → x ∈ C.complement := fun x hx => by
    rw [Knot.Link.mem_complement]
    intro k t ht
    rw [Subsingleton.elim k 0] at ht
    exact hx ⟨t, ht⟩
  let G : C(↥(range (C 0))ᶜ, Circle) := ⟨fun x => C.extendOne u x,
    C.continuous_extendOne_comp u continuous_subtype_val fun x => hmem x x.2⟩
  obtain ⟨N, hN⟩ := Circle.exists_hasTurns (f := fun τ => C.extendOne u (T 0 (2 * π * τ, 1)))
    (C.continuous_extendOne_comp u ((T.contMDiff 0).continuous.comp (by fun_prop))
      fun τ => T.mem_complement 0 _ one_ne_zero)
    fun τ => by rw [mul_add, mul_one, T.periodic]
  let φ : FundamentalGroup ↥(range (C 0))ᶜ (T.framingBase 0) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (G (T.framingBase 0))).toMonoidHom.comp
      (FundamentalGroup.map G (T.framingBase 0))
  have h1 : φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop 0))) = 1 := by
    rw [← Abelianization.lift_apply_of φ]
    exact (congrArg _ (hT 0)).trans (map_one _)
  have h2 : φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop 0))) =
      Multiplicative.ofAdd N :=
    hN.fundamentalGroupEquiv_eq ((T.parallelLoop 0).map G.continuous) fun _ => rfl
  have h3 : Multiplicative.ofAdd N = Multiplicative.ofAdd (0 : ℤ) :=
    (h2.symm.trans h1).trans ofAdd_zero.symm
  rwa [Multiplicative.ofAdd.injective h3] at hN

variable {p : ℕ} {q : ℤ} {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] [T2Space L] {oL : Manifold.Orientation (𝓡 3) L}
  (π' : Projection p q oL) {K : Knot.Link (𝓡 3) L 1} {T : Knot.Tube K} {F : ℝ × ℂ → S3}
  {i j : ℤ}

/-- **The dual knot, with data.**  A surgery with slope `n` on a lifted knot of `L(p, q)` that
gives the sphere is undone by a surgery with a slope `m` on the new core `C`, whose new solid torus
is the tube of the knot run backwards; `m = ε p` forces `ε ≡ 1` modulo `p`. -/
theorem exists_dual_data (hp : 0 < p) (hij : (p : ℤ) ∣ q * i ^ 2 + 1)
    (hj : (p : ℤ) ∣ j - q * i)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ F) (hlift : ∀ z, π' (F z) = T 0 z)
    (hper : ∀ θ w, F (θ + 2 * π, w) = rot p q i (F (θ, w)))
    (hT : T.PreservesOrientation oL) {r B : ℝ → ℝ} (hr : ∀ θ, 0 < r θ) (hBc : Continuous B)
    (hB : ∀ θ, B (θ + 2 * π) = B θ + 2 * π * j / p)
    (hwc : ∀ θ, wc (F (θ, 0) : S3) = r θ * (Circle.exp (B θ) : ℂ))
    {e : K.complement → S3} {h : ℝ × ℂ → S3} (n : ℤ) (he : Topology.IsOpenEmbedding e)
    (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (heo : ∃ oU : Manifold.Orientation (𝓡 3) K.complement,
      oU.Preserves oL Subtype.val ∧ oU.Preserves (Manifold.sphereOrientation 3) e)
    (hhs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h)
    (hho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3) h)
    (hcov : range e ∪ range h = univ)
    (hglue : ∀ (y : K.complement) (t v θ : ℝ),
      (y : L) = T 0 (θ, Complex.exp ((v : ℂ) + ((n * θ - t : ℝ) : ℂ) * Complex.I)) →
        e y = h (t, Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ (C : Knot.Link (𝓡 3) S3 1) (T'' : Knot.Tube C) (m r' s' : ℤ) (e' : C.complement → L),
      (∀ t, C 0 t = h (t, 0)) ∧ T''.IsZeroFramed ∧
      T''.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      Topology.IsOpenEmbedding e' ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ e' ∧
      (∃ oU : Manifold.Orientation (𝓡 3) C.complement,
        oU.Preserves (Manifold.sphereOrientation 3) Subtype.val ∧ oU.Preserves oL e') ∧
      range e' ∪ range (T.rev 0) = univ ∧ s' * m - r' = 1 ∧
      (∀ (y : C.complement) (t v θ : ℝ),
        (y : S3) = T'' 0 (θ + s' * t,
          Complex.exp ((v : ℂ) + ((m * θ + r' * t : ℝ) : ℂ) * Complex.I)) →
        e' y = T.rev 0 (t, Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I))) ∧
      ∀ ε : ℤ, m = ε * p → (p : ℤ) ∣ ε - 1 := by
  classical
  have hglue' : ∀ (a : Fin 1) (y : K.complement) (t v θ : ℝ),
      (y : L) = T a (((![1] : Fin 1 → ℤ) a : ℝ) * θ + ((![0] : Fin 1 → ℤ) a : ℝ) * t,
        Complex.exp ((v : ℂ) + ((((![n] : Fin 1 → ℤ) a : ℝ) * θ +
          ((![-1] : Fin 1 → ℤ) a : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = (fun _ : Fin 1 => h) a (t, Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) :=
    fun a y t v θ hy => hglue y t v θ (by
      rw [hy, Subsingleton.elim a 0]
      simp [sub_eq_add_neg])
  have hdet : ∀ a : Fin 1, (![0] : Fin 1 → ℤ) a * (![n] : Fin 1 → ℤ) a -
      (![1] : Fin 1 → ℤ) a * (![-1] : Fin 1 → ℤ) a = 1 := fun a => by simp
  have hcov' : (range e ∪ ⋃ _ : Fin 1, range h) = univ := by rw [iUnion_const, hcov]
  obtain ⟨C, T', e', hT', he', hes', heo', hcov'', hinv, hglue''⟩ :=
    Manifold3.SurgeryData.exists_dual (T := T) (h := fun _ : Fin 1 => h) he hes heo (fun _ => hhs)
      (fun _ x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho x)) hcov' hdet hglue'
  have hC : ∀ t, C 0 t = h (t, 0) := fun t => by rw [← T'.core, hT']
  have hr' := Manifold3.SurgeryData.range_eq_complement (T := T) (h := fun _ : Fin 1 => h)
    he.isInducing (fun _ => hhs.continuous) hcov' hglue' (K := C)
    fun a t => by rw [Subsingleton.elim a 0]; exact hC t
  have hT'o : T'.PreservesOrientation (Manifold.sphereOrientation 3) := fun a => by
    rw [show T' a = h from funext (hT' a)]
    exact hho
  obtain ⟨u, -, hm⟩ := C.exists_circle_map_complement
  let g : L → Circle := fun x =>
    if hx : x ∈ K.complement then C.extendOne u (e ⟨x, hx⟩) else 1
  have hg0 : ∀ x : K.complement, g x = C.extendOne u (e x) := fun x => dif_pos x.2
  have hg : Continuous fun x : K.complement => g x :=
    (C.continuous_extendOne_comp u he.continuous fun x => by
      show e x ∈ (C.complement : Set S3)
      rw [← hr']
      exact mem_range_self x).congr fun x => (hg0 x).symm
  -- the torus
  have hkey : ∀ t θ : ℝ, g (T 0 (θ, Complex.exp (((n * θ - t : ℝ) : ℂ) * Complex.I))) =
      C.extendOne u (T' 0 (t, Complex.exp ((θ : ℂ) * Complex.I))) := fun t θ => by
    rw [hT' 0, show Complex.exp (((n * θ - t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((0 : ℝ) : ℂ) + ((n * θ - t : ℝ) : ℂ) * Complex.I) by simp]
    rw [hg0 ⟨_, T.mem_complement 0 θ (Complex.exp_ne_zero _)⟩,
      hglue _ t 0 θ rfl]
    simp
  let H : ℝ → ℝ → Circle := fun x y =>
    g (T 0 (2 * π * y, Complex.exp (2 * π * x * Complex.I)))
  have hH : Continuous fun v : ℝ × ℝ => H v.1 v.2 :=
    hg.comp (f := fun v : ℝ × ℝ => (⟨T 0 (2 * π * v.2, Complex.exp (2 * π * v.1 * Complex.I)),
        T.mem_complement 0 _ (Complex.exp_ne_zero _)⟩ : K.complement))
      (((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _)
  have hx : ∀ x y, H (x + 1) y = H x y := fun x y => by simp only [H, exp_two_pi_add_one]
  have hy : ∀ x y, H x (y + 1) = H x y := fun x y => by
    simp only [H, mul_add, mul_one, T.periodic]
  obtain ⟨a, ha⟩ := Circle.exists_hasTurns (f := fun τ => H τ 0)
    (hH.comp (f := fun τ => (τ, (0 : ℝ))) (by fun_prop)) fun τ => hx τ 0
  obtain ⟨b, hb⟩ := Circle.exists_hasTurns (f := fun τ => H 0 τ)
    (hH.comp (f := fun τ => ((0 : ℝ), τ)) (by fun_prop)) fun τ => hy 0 τ
  have hmer : n * a + b = 1 := by
    have h1 := hasTurns_torus hH hx hy ha hb n 1
    rw [one_mul] at h1
    refine h1.unique ?_
    convert hasTurns_meridian hT'o hm using 2 with τ
    show g _ = _
    rw [show (2 : ℂ) * π * τ = ((2 * π * τ : ℝ) : ℂ) by push_cast; ring, ← hkey 0 (2 * π * τ)]
    congr 5
    · simp
    · push_cast
      ring
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨k', hk'⟩ := T'.exists_isZeroFramed_twist
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, k' = fun _ => k :=
    ⟨k' 0, funext fun a => congrArg k' (Subsingleton.elim a 0)⟩
  have hpar : (k * n - 1) * a + k * b = 0 := by
    refine (hasTurns_torus hH hx hy ha hb (k * n - 1) k).unique ?_
    convert hasTurns_parallel_of_isZeroFramed hk' u using 2 with τ
    show g _ = _
    rw [show (1 : ℂ) = Complex.exp (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) by simp,
      Knot.Tube.twist_apply_exp]
    simp only [Complex.ofReal_zero, zero_add]
    rw [← hkey (2 * π * τ) (k * (2 * π * τ))]
    congr 3
    · ring
    · congr 1
      push_cast
      ring
  have hka : k = a := by linear_combination (-k) * hmer + hpar
  refine ⟨C, T'.twist fun _ => k, -k, -(1 - k * n), -n, e', hC, hk',
    fun a => (Knot.Tube.twist_preserves_iff _).2 (hT'o a), he', hes', heo', ?_, by ring,
    fun y t v θ hy => ?_, fun ε hε => ?_⟩
  · refine eq_univ_of_forall fun x => (hcov''.symm.subset (mem_univ x)).imp_right fun hx => ?_
    obtain ⟨a, z, rfl⟩ := mem_iUnion.1 hx
    obtain rfl : a = 0 := Subsingleton.elim a 0
    exact ⟨(-z.1, (starRingEnd ℂ) z.2), by simp⟩
  · have h1 := (Manifold3.SurgeryData.glue_twist_iff T' (fun _ => k) (fun _ => -k) (fun _ => 1)
        (fun _ => -(1 - k * n)) (fun _ => -n) (e := e') (h := fun a => T.rev a)).2
      fun a y t v θ hy => by
        obtain rfl : a = 0 := Subsingleton.elim a 0
        rw [hglue'' 0 y (-t) v (-θ) (hy.trans ?_)]
        · rw [Knot.Tube.rev_apply, ← Complex.exp_conj]
          simp
        · refine congrArg (T' 0) (Prod.ext ?_ (congrArg Complex.exp ?_))
          · simp
          · simp
            ring
    refine h1 0 y t v θ (hy.trans ?_)
    simp
  · have hb' := dvd_turns_add π' hp hij hj hF hlift hper hT hr hBc hB hwc hg (a := a) (b := b)
      (ε := -ε) (by simpa [H] using ha) (by simpa [H] using hb)
      (by rw [← hka]; linear_combination -hε)
    rw [show b = 1 + n * ε * p by
      rw [show a = -(ε * p) by rw [← hka]; linear_combination -hε] at hmer
      linear_combination hmer] at hb'
    obtain ⟨c, hc⟩ := hb'
    exact ⟨n * ε - c, by linear_combination -hc⟩

/-- Data whose new solid torus is a tube of a knot of `L` run backwards give the surgery
relation. -/
theorem isOrientedDehnSurgery_rev (hT : T.PreservesOrientation oL) {C : Knot.Link (𝓡 3) S3 1}
    {T'' : Knot.Tube C} (ho : T''.PreservesOrientation (Manifold.sphereOrientation 3)) {m r s : ℤ}
    {e : C.complement → L} (he : Topology.IsOpenEmbedding e) (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (heo : ∃ oU : Manifold.Orientation (𝓡 3) C.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val ∧ oU.Preserves oL e)
    (hcov : range e ∪ range (T.rev 0) = univ) (hdet : s * m - r = 1)
    (hglue : ∀ (y : C.complement) (t v θ : ℝ),
      (y : S3) = T'' 0 (θ + s * t,
        Complex.exp ((v : ℂ) + ((m * θ + r * t : ℝ) : ℂ) * Complex.I)) →
      e y = T.rev 0 (t, Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I))) :
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T'' ![m] ![1] oL := by
  refine ⟨inferInstance, ho, e, fun a => T.rev a, ![r], ![s], he, hes, heo,
    fun a => T.rev.contMDiff_self a, fun a => Knot.Tube.rev_preserves (hT a), ?_,
    fun a => ?_, fun a y t v θ hy => ?_⟩
  · refine eq_univ_of_forall fun x => (hcov.symm.subset (mem_univ x)).imp_right fun hx => ?_
    exact mem_iUnion.2 ⟨0, hx⟩
  · obtain rfl : a = 0 := Subsingleton.elim a 0
    simpa using hdet
  · obtain rfl : a = 0 := Subsingleton.elim a 0
    exact hglue y t v θ (hy.trans (by simp))

end FarFloer.LensDual

end
