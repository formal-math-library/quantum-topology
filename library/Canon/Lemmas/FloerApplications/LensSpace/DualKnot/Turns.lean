/-
Turns of circle valued maps on knot complements along closed curves.
-/
import Canon.Lemmas.Knot.PeriodicFixedCircle
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.CircleWinding
import Canon.Lemmas.Topology.CircleClass

/-!
# Turns on knot complements

Let `u` be a map of the complement of a knot of the 3-sphere to the circle that winds once along
the meridians.  Every map `g` of the complement to the circle that turns `A` times along a
meridian is `u ^ A` times the exponential of a real function, so it turns `A` times as often as
`u` along every closed curve.

## Main results

* `FarFloer.LensDual.hasTurns_meridian`: `u` turns once along the meridian of a positive tube.
* `FarFloer.LensDual.exists_lift_zpow`: the real function.
* `FarFloer.LensDual.hasTurns_of_lift`: the turns of `g` along a closed curve.
* `FarFloer.LensDual.hasTurns_torus`: the turns along the straight curves of a torus.
-/

open Set Metric unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensDual

/-- A curve of period one run one period later. -/
theorem exp_two_pi_add_one (τ : ℝ) :
    Complex.exp (2 * Real.pi * ((τ + 1 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * τ * Complex.I) := by
  rw [show (2 * Real.pi * ((τ + 1 : ℝ) : ℂ) * Complex.I : ℂ) =
    2 * Real.pi * τ * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- A function that grows by `c` over each period grows by `m c` over `m` periods. -/
theorem apply_add_intCast {f : ℝ → ℝ} {c : ℝ} (h : ∀ x, f (x + 1) = f x + c) (m : ℤ) (x : ℝ) :
    f (x + m) = f x + m * c := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h, ih]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have h1 := h (x + (-k - 1))
    rw [show x + (-(k : ℝ) - 1) + 1 = x + -k by ring, ih] at h1
    linarith

/-- **Turns along the straight curves of a torus.**  If a family on the torus turns `a` times
along the first circle and `b` times along the second, it turns `k a + l b` times along the
straight curve of degrees `(k, l)`. -/
theorem hasTurns_torus {H : ℝ → ℝ → Circle} (hH : Continuous fun v : ℝ × ℝ => H v.1 v.2)
    (hx : ∀ x y, H (x + 1) y = H x y) (hy : ∀ x y, H x (y + 1) = H x y) {a b : ℤ}
    (ha : Circle.HasTurns (fun τ => H τ 0) a) (hb : Circle.HasTurns (fun τ => H 0 τ) b)
    (k l : ℤ) : Circle.HasTurns (fun τ => H (k * τ) (l * τ)) (k * a + l * b) := by
  obtain ⟨D, hD⟩ := Circle.exists_lift_plane ⟨fun v : ℝ × ℝ => H v.1 v.2, hH⟩
  replace hD : ∀ v : ℝ × ℝ, Circle.exp (D v) = H v.1 v.2 := hD
  obtain ⟨a', ha'⟩ := Circle.exists_lift_sub_const (D := fun v : ℝ × ℝ => D (v.1 + 1, v.2))
    (D' := D) (by fun_prop) D.continuous fun v => by rw [hD, hD]; exact hx _ _
  obtain ⟨b', hb'⟩ := Circle.exists_lift_sub_const (D := fun v : ℝ × ℝ => D (v.1, v.2 + 1))
    (D' := D) (by fun_prop) D.continuous fun v => by rw [hD, hD]; exact hy _ _
  obtain rfl : a = a' := ha.unique
    ⟨⟨fun τ => D (τ, 0), by fun_prop⟩, fun τ => hD (τ, 0), fun τ => ha' (τ, 0)⟩
  obtain rfl : b = b' := hb.unique
    ⟨⟨fun τ => D (0, τ), by fun_prop⟩, fun τ => hD (0, τ), fun τ => hb' (0, τ)⟩
  refine ⟨⟨fun τ => D (k * τ, l * τ), by fun_prop⟩, fun τ => hD (k * τ, l * τ), fun τ => ?_⟩
  show D (k * (τ + 1), l * (τ + 1)) = D (k * τ, l * τ) + _
  rw [mul_add, mul_add, mul_one, mul_one,
    apply_add_intCast (f := fun x => D (x, l * τ + l)) (fun x => ha' (x, _)) k,
    apply_add_intCast (f := fun y => D (k * τ, y)) (fun y => hb' (_, y)) l]
  push_cast
  ring

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The meridian of a positive tube, as a curve of period one. -/
theorem continuous_meridianCurve (T : Knot.Tube K) :
    Continuous fun τ : ℝ => T 0 (0, Complex.exp (2 * Real.pi * τ * Complex.I)) :=
  (T.contMDiff 0).continuous.comp (by fun_prop)

/-- A map that winds once along the meridians turns once along the meridian of a positive
tube. -/
theorem hasTurns_meridian {T : Knot.Tube K}
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) {u : C(↥K.complement, Circle)}
    (hm : ∀ (x : K.complement) (g : FundamentalGroup K.complement x), K.IsMeridian 0 g →
      Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x g) = Multiplicative.ofAdd 1) :
    Circle.HasTurns
      (fun τ => K.extendOne u (T 0 (0, Complex.exp (2 * Real.pi * τ * Complex.I)))) 1 := by
  obtain ⟨q, hq⟩ := Circle.exists_hasTurns
    (f := fun τ => K.extendOne u (T 0 (0, Complex.exp (2 * Real.pi * τ * Complex.I))))
    (K.continuous_extendOne_comp u (continuous_meridianCurve T)
      fun τ => T.mem_complement 0 0 (Complex.exp_ne_zero _))
    fun τ => by simp only [exp_two_pi_add_one]
  have hmer : K.IsMeridian 0 (T.meridianClass 0) :=
    ⟨T, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  have h1 : Circle.fundamentalGroupEquiv (u (T.basePoint 0))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((T.torusLoop 0 1 0).map u.continuous))) = Multiplicative.ofAdd q := by
    refine hq.fundamentalGroupEquiv_eq _ fun t => ?_
    show u (T.torusLoop 0 1 0 t) = _
    rw [← K.extendOne_coe u]
    refine congrArg (K.extendOne u) ?_
    show T 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * t),
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * t) * Complex.I)) = _
    simp
  have h2 := hm _ _ hmer
  have h3 : Multiplicative.ofAdd q = Multiplicative.ofAdd (1 : ℤ) := h1.symm.trans h2
  rwa [Multiplicative.ofAdd.injective h3] at hq

/-- A circle valued map on the complement is `u ^ A` times an exponential, for `A` its turns
along one meridian. -/
theorem exists_lift_zpow {T : Knot.Tube K}
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) {u : C(↥K.complement, Circle)}
    (hm : ∀ (x : K.complement) (g : FundamentalGroup K.complement x), K.IsMeridian 0 g →
      Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x g) = Multiplicative.ofAdd 1)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Circle}
    (hg : Continuous fun x : K.complement => g x) {A : ℤ}
    (hA : Circle.HasTurns (fun τ => g (T 0 (0, Complex.exp (2 * Real.pi * τ * Complex.I)))) A) :
    ∃ f : C(↥K.complement, ℝ), ∀ x : K.complement, g x = u x ^ A * Circle.exp (f x) := by
  have := K.pathConnectedSpace_complement_sphere
  have : LocallyPathConnectedSpace ↥K.complement :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) ↥K.complement
  let q : C(↥K.complement, Circle) :=
    ⟨fun x => g x * (u x ^ A)⁻¹, hg.mul ((u.continuous.zpow A).inv)⟩
  set b := T.basePoint 0
  let w : FundamentalGroup K.complement b →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (q b)).toMonoidHom.comp (FundamentalGroup.map q b)
  -- the turns of `q` along the meridian
  have hq0 : w (T.meridianClass 0) = 1 := by
    obtain ⟨D, hD, hDA⟩ := hA
    obtain ⟨D', hD', hDu⟩ := hasTurns_meridian ho hm
    have h0 : Circle.HasTurns
        (fun τ => q ⟨_, T.mem_complement 0 0 (Complex.exp_ne_zero
          (2 * Real.pi * τ * Complex.I))⟩) 0 := by
      refine ⟨⟨fun τ => D τ - A * D' τ, by fun_prop⟩, fun τ => ?_, fun τ => ?_⟩
      · show Circle.exp (D τ - A * D' τ) = g _ * (u _ ^ A)⁻¹
        rw [Circle.exp_sub, hD, show (A : ℝ) * D' τ = A • D' τ from (zsmul_eq_mul _ _).symm,
          Circle.exp_zsmul, hD', ← K.extendOne_coe u, div_eq_mul_inv]
      · show D (τ + 1) - A * D' (τ + 1) = D τ - A * D' τ + _
        rw [hDA, hDu]
        push_cast
        ring
    refine (h0.fundamentalGroupEquiv_eq ((T.torusLoop 0 1 0).map q.continuous) fun t => ?_).trans
      ofAdd_zero
    show q (T.torusLoop 0 1 0 t) = _
    refine congrArg q (Subtype.ext ?_)
    show T 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * t),
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * t) * Complex.I)) = _
    simp
  have hall : ∀ α, FundamentalGroup.map q b α = 1 := by
    intro α
    obtain ⟨ψ, -, hker, hψ⟩ := K.exists_monoidHom_meridian b
    have hmer : K.IsMeridian 0 (T.meridianClass 0) :=
      ⟨T, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
    set j : ℤ := Multiplicative.toAdd (ψ α) 0 with hj
    have hψα : ψ α = ψ (T.meridianClass 0 ^ j) := by
      rw [map_zpow, hψ 0 _ hmer]
      apply Multiplicative.toAdd.injective
      funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [toAdd_zpow]
      simp [hj]
    have hmem : α * (T.meridianClass 0 ^ j)⁻¹ ∈ commutator (FundamentalGroup K.complement b) := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hψα, mul_inv_cancel]
    have h1 : w (α * (T.meridianClass 0 ^ j)⁻¹) = 1 :=
      MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker w hmem)
    rw [map_mul, map_inv, map_zpow, hq0, one_zpow, inv_one, mul_one] at h1
    exact (Circle.fundamentalGroupEquiv (q b)).injective (h1.trans (map_one _).symm)
  obtain ⟨f, hf⟩ := Circle.exists_lift_of_forall_map_eq_one q b hall
  refine ⟨f, fun x => ?_⟩
  rw [hf x]
  show g x = u x ^ A * (g x * (u x ^ A)⁻¹)
  rw [mul_comm (g _), ← mul_assoc, mul_inv_cancel, one_mul]

/-- A closed curve along which `u` turns `N` times is one along which `u ^ A` times an
exponential turns `A N` times. -/
theorem hasTurns_of_lift {u : C(↥K.complement, Circle)} {f : C(↥K.complement, ℝ)} {A N : ℤ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Circle}
    (hg : ∀ x : K.complement, g x = u x ^ A * Circle.exp (f x))
    {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hγ : Continuous γ)
    (hper : ∀ τ, γ (τ + 1) = γ τ) (hγK : ∀ τ, γ τ ∈ K.complement)
    (hN : Circle.HasTurns (fun τ => K.extendOne u (γ τ)) N) :
    Circle.HasTurns (fun τ => g (γ τ)) (A * N) := by
  obtain ⟨D, hD, hDN⟩ := hN
  refine ⟨⟨fun τ => A * D τ + f ⟨γ τ, hγK τ⟩, by fun_prop⟩, fun τ => ?_, fun τ => ?_⟩
  · show Circle.exp (A * D τ + f _) = g (γ τ)
    rw [Circle.exp_add, show (A : ℝ) * D τ = A • D τ from (zsmul_eq_mul _ _).symm,
      Circle.exp_zsmul, hD, hg ⟨γ τ, hγK τ⟩]
    exact congrArg (fun z => z ^ A * _) (K.extendOne_coe u ⟨γ τ, hγK τ⟩)
  · show A * D (τ + 1) + f ⟨γ (τ + 1), hγK _⟩ = A * D τ + f ⟨γ τ, hγK τ⟩ + _
    rw [hDN, show (⟨γ (τ + 1), hγK _⟩ : K.complement) = ⟨γ τ, hγK τ⟩ from Subtype.ext (hper τ)]
    push_cast
    ring

end FarFloer.LensDual

end
