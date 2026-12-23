/-
The longitude of the sphere, and the winding of the positive loops around its poles.
-/
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.CGP.PuncturedDisc
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Euclidean

/-!
# The longitude of the sphere

The sphere `S²` of space is turned around its first axis, which meets it at the two poles
`(1, 0, 0)` and `(-1, 0, 0)`.  On the sphere minus these poles the longitude, the direction of
the part `(x₁, x₂)` of a point `(x₀, x₁, x₂)`, is a map to the circle.  A loop that runs once, in
the positive sense, along the boundary of a disc around the pole `(1, 0, 0)` winds once
counterclockwise in longitude; around the pole `(-1, 0, 0)` it winds once clockwise; around any
other point, not at all.

## Main definitions and results

* `CGP.rightPole`, `CGP.leftPole`: the poles `(1, 0, 0)` and `(-1, 0, 0)` of `S²`;
  `CGP.topPole`, `CGP.bottomPole`: its points `(0, 0, 1)` and `(0, 0, -1)`.
* `CGP.longitude P hR hL`: the longitude, on the complement of a set `P` containing the poles.
* `CGP.winding_longitude_right`, `CGP.winding_longitude_left`, `CGP.winding_longitude_of_ne`:
  the winding number in longitude of a positive loop around a point.
* `CGP.polarClass P hR hL T hT a`: the class of the complement of `P`, relative to `T`, that takes
  the value `a` on the loops winding once counterclockwise in longitude, with its values
  `CGP.evalLoop_polarClass_right`, `CGP.evalLoop_polarClass_left`, `CGP.evalLoop_polarClass_of_ne`
  on positive loops.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace CGP

/-- The part `x₁ + i x₂` of a point `(x₀, x₁, x₂)` of space across the first axis. -/
def transverse : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (1 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight Complex.I

theorem transverse_apply (x : EuclideanSpace ℝ (Fin 3)) : transverse x = ⟨x 1, x 2⟩ := by
  apply Complex.ext <;> simp [transverse]

/-- The pole `(1, 0, 0)` of the sphere. -/
def rightPole : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The pole `(-1, 0, 0)` of the sphere. -/
def leftPole : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨EuclideanSpace.single 0 (-1), by simp⟩

/-- The top `(0, 0, 1)` of the sphere. -/
def topPole : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The bottom `(0, 0, -1)` of the sphere. -/
def bottomPole : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨EuclideanSpace.single 2 (-1), by simp⟩

theorem rightPole_ne_leftPole : rightPole ≠ leftPole := fun h => by
  have h0 := congrArg (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 0) h
  simp [rightPole, leftPole] at h0
  linarith

theorem topPole_ne_rightPole : topPole ≠ rightPole := fun h => by
  have h0 := congrArg (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 0) h
  simp [topPole, rightPole] at h0

theorem topPole_ne_leftPole : topPole ≠ leftPole := fun h => by
  have h0 := congrArg (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 0) h
  simp [topPole, leftPole] at h0

theorem bottomPole_ne_rightPole : bottomPole ≠ rightPole := fun h => by
  have h0 := congrArg (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 0) h
  simp [bottomPole, rightPole] at h0

theorem bottomPole_ne_leftPole : bottomPole ≠ leftPole := fun h => by
  have h0 := congrArg (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 0) h
  simp [bottomPole, leftPole] at h0

theorem bottomPole_ne_topPole : bottomPole ≠ topPole := fun h => by
  have h0 := congrArg (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 2) h
  simp [bottomPole, topPole] at h0
  linarith

/-- The points of the sphere with no part across the first axis are the two poles. -/
theorem transverse_eq_zero_iff (x : (ClosedOrientedManifold.sphere 2).carrier) :
    transverse x.1 = 0 ↔ x = rightPole ∨ x = leftPole := by
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq x.1
    rw [hx, Fin.sum_univ_three] at h
    linarith
  rw [transverse_apply]
  constructor
  · intro h
    have h1 : x.1 1 = 0 := congrArg Complex.re h
    have h2 : x.1 2 = 0 := congrArg Complex.im h
    have h0 : x.1 0 = 1 ∨ x.1 0 = -1 := by
      rw [h1, h2] at hsq
      have h3 : (x.1 0 - 1) * (x.1 0 + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h3 with h | h
      · left; linarith
      · right; linarith
    rcases h0 with h0 | h0
    · left
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [rightPole, h0, h1, h2]
    · right
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [leftPole, h0, h1, h2]
  · rintro (rfl | rfl) <;> apply Complex.ext <;> simp [rightPole, leftPole]

/-- The longitude of the sphere, on the complement of a set `P` that contains the two poles: the
point `(x₀, x₁, x₂)` goes to the point `(x₁ + i x₂) / |x₁ + i x₂|` of the unit circle. -/
def longitude (P : Set (ClosedOrientedManifold.sphere 2).carrier) (hR : rightPole ∈ P)
    (hL : leftPole ∈ P) : C(↥Pᶜ, Circle) :=
  Circle.unitVectorMap (fun x : ↥Pᶜ => transverse x.1.1)
    (transverse.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
    (fun x h => x.2 (by
      rcases (transverse_eq_zero_iff x.1).1 h with h | h
      · rw [h]; exact hR
      · rw [h]; exact hL))

/-- The longitude of the bottom `(0, 0, -1)` of the sphere is `-i`. -/
theorem longitude_bottomPole (P : Set (ClosedOrientedManifold.sphere 2).carrier)
    (hR : rightPole ∈ P) (hL : leftPole ∈ P) (h : bottomPole ∈ Pᶜ) :
    (longitude P hR hL ⟨bottomPole, h⟩ : ℂ) = -Complex.I := by
  have h1 : transverse bottomPole.1 = -Complex.I := by
    apply Complex.ext <;> simp [transverse, bottomPole]
  change transverse bottomPole.1 / (‖transverse bottomPole.1‖ : ℂ) = -Complex.I
  rw [h1]
  simp

/-- The longitude of the top `(0, 0, 1)` of the sphere is `i`. -/
theorem longitude_topPole (P : Set (ClosedOrientedManifold.sphere 2).carrier)
    (hR : rightPole ∈ P) (hL : leftPole ∈ P) (h : topPole ∈ Pᶜ) :
    (longitude P hR hL ⟨topPole, h⟩ : ℂ) = Complex.I := by
  have h1 : transverse topPole.1 = Complex.I := by
    apply Complex.ext <;> simp [transverse, topPole]
  change transverse topPole.1 / (‖transverse topPole.1‖ : ℂ) = Complex.I
  rw [h1]
  simp

variable {P : Set (ClosedOrientedManifold.sphere 2).carrier}
  {e : EuclideanSpace ℝ (Fin 2) → (ClosedOrientedManifold.sphere 2).carrier}

/-- The determinant of a pole followed by two vectors of space is, up to the sign of the pole,
the determinant of the parts of the two vectors across the first axis. -/
theorem det_cons_pole {q : (ClosedOrientedManifold.sphere 2).carrier}
    (hq : q = rightPole ∨ q = leftPole) (u v : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (Fin.cons q.1 ![u, v]) =
      q.1 0 * (u 1 * v 2 - u 2 * v 1) := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  rcases hq with rfl | rfl <;>
    simp [Module.Basis.toMatrix_apply, rightPole, leftPole] <;> ring

/-- A disc of the sphere around a pole, which meets a set `P` containing the poles only at its
centre, read through the projection across the first axis: a continuous map `h` of the complex
line which vanishes in the closed unit disc only at the origin and is differentiable at the
origin. -/
theorem exists_transverse_disc (hR : rightPole ∈ P) (hL : leftPole ∈ P)
    (he : Topology.IsOpenEmbedding e) (hes : ContMDiff (𝓡 2) (𝓡 2) ∞ e)
    {q : (ClosedOrientedManifold.sphere 2).carrier} (hq : q = rightPole ∨ q = leftPole)
    (he0 : e 0 = q) (heP : e '' Metric.closedBall 0 1 ∩ P = {q}) :
    ∃ (h : ℂ → ℂ) (A : ℂ →L[ℝ] ℂ), Continuous h ∧ h 0 = 0 ∧
      (∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0) ∧ HasFDerivAt h A 0 ∧
      (∀ w, h w = transverse (e (toPlane w)).1) ∧
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (Fin.cons (e 0).1 fun j : Fin 2 =>
          fderiv ℝ (fun y => (e y).1) 0 (EuclideanSpace.single j (1 : ℝ))) =
        q.1 0 * ((A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hsm : ContDiff ℝ ∞ (fun y => (e y).1) :=
    contMDiff_iff_contDiff.1
      ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (2 + 1))) (n := 2)).comp hes)
  have hD : HasFDerivAt (fun y => (e y).1) (fderiv ℝ (fun y => (e y).1) 0) (toPlane 0) := by
    rw [map_zero]
    exact (hsm.differentiable (by norm_num) 0).hasFDerivAt
  refine ⟨fun w => transverse (e (toPlane w)).1,
    transverse.comp ((fderiv ℝ (fun y => (e y).1) 0).comp
      (toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))),
    transverse.continuous.comp (hsm.continuous.comp toPlane.continuous), ?_, ?_, ?_,
    fun w => rfl, ?_⟩
  · change transverse (e (toPlane 0)).1 = 0
    rw [map_zero, he0, transverse_eq_zero_iff]
    exact hq
  · intro w hw hw1 h0
    have hmem : e (toPlane w) ∈ e '' Metric.closedBall 0 1 ∩ P := by
      refine ⟨⟨toPlane w, ?_, rfl⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_toPlane]
        exact hw1
      · rcases (transverse_eq_zero_iff _).1 h0 with h | h
        · rw [h]; exact hR
        · rw [h]; exact hL
    rw [heP] at hmem
    have h1 : toPlane w = 0 := he.injective ((Set.mem_singleton_iff.1 hmem).trans he0.symm)
    exact hw (toPlane.injective (h1.trans (map_zero toPlane).symm))
  · exact transverse.hasFDerivAt.comp 0 (hD.comp 0 toPlane.hasFDerivAt)
  · have h1 : (fun j : Fin 2 => fderiv ℝ (fun y => (e y).1) 0 (EuclideanSpace.single j (1 : ℝ))) =
        ![fderiv ℝ (fun y => (e y).1) 0 (toPlane 1), fderiv ℝ (fun y => (e y).1) 0
          (toPlane Complex.I)] := by
      funext j
      fin_cases j
      · change _ = fderiv ℝ (fun y => (e y).1) 0 (toPlane 1)
        congr 1
        ext i
        fin_cases i <;> simp [toPlane_apply]
      · change _ = fderiv ℝ (fun y => (e y).1) 0 (toPlane Complex.I)
        congr 1
        ext i
        fin_cases i <;> simp [toPlane_apply]
    rw [h1, he0, det_cons_pole hq]
    simp [transverse_apply]

/-- The part across the first axis of the point of a loop on the boundary of a disc is a
positive multiple of its longitude. -/
theorem exists_pos_mul_longitude (hR : rightPole ∈ P) (hL : leftPole ∈ P) {y : ↥Pᶜ}
    (γ : Path y y)
    (hγ : ∀ t : unitInterval, (γ t : (ClosedOrientedManifold.sphere 2).carrier) =
      e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
    {h : ℂ → ℂ} (hh : ∀ w, h w = transverse (e (toPlane w)).1) (s : unitInterval) :
    ∃ c : ℝ, 0 < c ∧ h (Complex.exp (2 * Real.pi * s * Complex.I)) =
      c * ((γ.map (longitude P hR hL).continuous) s : ℂ) := by
  rw [hh, toPlane_exp, ← hγ s]
  have hne : transverse (γ s).1.1 ≠ 0 := fun h0 => (γ s).2 (by
    rcases (transverse_eq_zero_iff _).1 h0 with h | h
    · rw [h]; exact hR
    · rw [h]; exact hL)
  exact ⟨‖transverse (γ s).1.1‖, norm_pos_iff.2 hne, Circle.norm_mul_unitVector _ hne⟩

/-- **Around the pole `(1, 0, 0)` a positive loop winds once counterclockwise in longitude.**
Let `γ` be a loop of the complement of `P` which runs once, in the positive sense, along the
boundary of a disc around this pole that contains no other point of `P`.  Then the longitude of
`γ` is a loop of the circle of winding number `1`. -/
theorem winding_longitude_right (hR : rightPole ∈ P) (hL : leftPole ∈ P) {y : ↥Pᶜ}
    {γ : Path y y}
    (hγ : ∃ e : EuclideanSpace ℝ (Fin 2) → (ClosedOrientedManifold.sphere 2).carrier,
      Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
      (Manifold.Orientation.euclidean 2).Preserves
        (ClosedOrientedManifold.sphere 2).orientation e ∧ e 0 = rightPole ∧
      e '' Metric.closedBall 0 1 ∩ P = {rightPole} ∧
      ∀ t : unitInterval, (γ t : (ClosedOrientedManifold.sphere 2).carrier) =
        e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map (longitude P hR hL).continuous))) =
        Multiplicative.ofAdd 1 := by
  obtain ⟨e, he, hes, heo, he0, heP, heγ⟩ := hγ
  obtain ⟨h, A, hc, h0, hne, hA, hh, hdet⟩ :=
    exists_transverse_disc hR hL he hes (Or.inl rfl) he0 heP
  have hpos := (Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (hes.mdifferentiableAt (by norm_num))).1 (heo 0)
  have h2 : rightPole.1 0 = 1 := by simp [rightPole]
  rw [h2, one_mul] at hdet
  exact Circle.winding_of_hasFDerivAt_pos hc h0 hne hA (hdet ▸ hpos) _
    (exists_pos_mul_longitude hR hL γ heγ hh)

/-- **Around the pole `(-1, 0, 0)` a positive loop winds once clockwise in longitude.** -/
theorem winding_longitude_left (hR : rightPole ∈ P) (hL : leftPole ∈ P) {y : ↥Pᶜ}
    {γ : Path y y}
    (hγ : ∃ e : EuclideanSpace ℝ (Fin 2) → (ClosedOrientedManifold.sphere 2).carrier,
      Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
      (Manifold.Orientation.euclidean 2).Preserves
        (ClosedOrientedManifold.sphere 2).orientation e ∧ e 0 = leftPole ∧
      e '' Metric.closedBall 0 1 ∩ P = {leftPole} ∧
      ∀ t : unitInterval, (γ t : (ClosedOrientedManifold.sphere 2).carrier) =
        e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map (longitude P hR hL).continuous))) =
        Multiplicative.ofAdd (-1) := by
  obtain ⟨e, he, hes, heo, he0, heP, heγ⟩ := hγ
  obtain ⟨h, A, hc, h0, hne, hA, hh, hdet⟩ :=
    exists_transverse_disc hR hL he hes (Or.inr rfl) he0 heP
  have hpos := (Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (hes.mdifferentiableAt (by norm_num))).1 (heo 0)
  have h2 : leftPole.1 0 = -1 := by simp [leftPole]
  rw [h2] at hdet
  have hneg : (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re < 0 := by
    have h3 := hdet ▸ hpos
    linarith
  exact Circle.winding_of_hasFDerivAt_neg hc h0 hne hA hneg _
    (exists_pos_mul_longitude hR hL γ heγ hh)

/-- **Around a point other than the poles a positive loop does not wind in longitude**: the
boundary of a disc that contains no pole has a longitude of winding number `0`. -/
theorem winding_longitude_of_ne (hR : rightPole ∈ P) (hL : leftPole ∈ P)
    {x : (ClosedOrientedManifold.sphere 2).carrier} (hxR : x ≠ rightPole) (hxL : x ≠ leftPole)
    {y : ↥Pᶜ} {γ : Path y y}
    (hγ : ∃ e : EuclideanSpace ℝ (Fin 2) → (ClosedOrientedManifold.sphere 2).carrier,
      Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
      (Manifold.Orientation.euclidean 2).Preserves
        (ClosedOrientedManifold.sphere 2).orientation e ∧ e 0 = x ∧
      e '' Metric.closedBall 0 1 ∩ P = {x} ∧
      ∀ t : unitInterval, (γ t : (ClosedOrientedManifold.sphere 2).carrier) =
        e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map (longitude P hR hL).continuous))) =
        Multiplicative.ofAdd 0 := by
  obtain ⟨e, he, -, -, -, heP, heγ⟩ := hγ
  have hne : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      transverse (e w).1 ≠ 0 := by
    intro w hw h0
    have hpole := (transverse_eq_zero_iff _).1 h0
    have hmem : e w ∈ e '' Metric.closedBall 0 1 ∩ P := by
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      rcases hpole with h | h
      · rw [h]; exact hR
      · rw [h]; exact hL
    rw [heP] at hmem
    rcases hpole with h | h
    · exact hxR ((Set.mem_singleton_iff.1 hmem).symm.trans h)
    · exact hxL ((Set.mem_singleton_iff.1 hmem).symm.trans h)
  let u : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2) := fun p =>
    (p.1 : ℝ) • !₂[Real.cos (2 * Real.pi * p.2), Real.sin (2 * Real.pi * p.2)]
  have hu : Continuous u := by
    refine (continuous_subtype_val.comp continuous_fst).smul
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact Real.continuous_cos.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
    · exact Real.continuous_sin.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hu1 : ∀ p, u p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro p
    have hn : ‖(!₂[Real.cos (2 * Real.pi * p.2), Real.sin (2 * Real.pi * p.2)] :
        EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.cos_sq_add_sin_sq]
    rw [mem_closedBall_zero_iff, norm_smul, hn, mul_one, Real.norm_eq_abs,
      abs_of_nonneg p.1.2.1]
    exact p.1.2.2
  let K : C(unitInterval × unitInterval, Circle) :=
    Circle.unitVectorMap (fun p => transverse (e (u p)).1)
      (transverse.continuous.comp
        (continuous_subtype_val.comp (he.continuous.comp hu)))
      (fun p => hne _ (hu1 p))
  have hKu : ∀ p p', u p = u p' → K p = K p' := fun p p' h =>
    Circle.unitVector_congr (by rw [h]) (hne _ (hu1 p)) (hne _ (hu1 p'))
  have hK : ∀ r, K (r, 0) = K (r, 1) := fun r => hKu _ _ (by simp [u])
  have key := Circle.fundamentalGroupEquiv_eq_of_freeHomotopy K hK (Path.refl (K (0, 0)))
    (γ.map (longitude P hR hL).continuous)
    (fun s => hKu (0, 0) (0, s) (by simp [u]))
    (fun s => by
      have h1 : u (1, s) = !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)] := by
        simp [u]
      have h2 : transverse (γ s).1.1 = transverse (e (u (1, s))).1 := by rw [h1, ← heγ s]
      exact Circle.unitVector_congr h2 (h2 ▸ hne _ (hu1 (1, s))) (hne _ (hu1 (1, s))))
  rw [← key]
  exact map_one _

section Class

universe v

variable {A : Type v} [AddCommGroup A]

/-- The class, relative to a subset `T` with at most one point, of the complement of a set `P`
of points of the sphere containing the two poles, which takes the value `a` on the loops that
wind once counterclockwise in longitude: the pull-back along the longitude of the class of the
circle of value `a`. -/
def polarClass (P : Set (ClosedOrientedManifold.sphere 2).carrier) (hR : rightPole ∈ P)
    (hL : leftPole ∈ P) (T : Set ↥Pᶜ) (hT : T.Subsingleton) (a : A) :
    AlgebraicTopology.relativeCohomology ℤ ↥Pᶜ A T 1 :=
  AlgebraicTopology.windingClass ℤ (longitude P hR hL) T hT a

variable (hR : rightPole ∈ P) (hL : leftPole ∈ P) (T : Set ↥Pᶜ) (hT : T.Subsingleton) (a : A)

/-- The polar class takes the value `a` on every positive loop around the pole `(1, 0, 0)`. -/
theorem evalLoop_polarClass_right {y : ↥Pᶜ} {γ : Path y y}
    (hγ : ∃ e : EuclideanSpace ℝ (Fin 2) → (ClosedOrientedManifold.sphere 2).carrier,
      Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
      (Manifold.Orientation.euclidean 2).Preserves
        (ClosedOrientedManifold.sphere 2).orientation e ∧ e 0 = rightPole ∧
      e '' Metric.closedBall 0 1 ∩ P = {rightPole} ∧
      ∀ t : unitInterval, (γ t : (ClosedOrientedManifold.sphere 2).carrier) =
        e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) :
    AlgebraicTopology.relativeCohomology.evalLoop ℤ A T γ (polarClass P hR hL T hT a) = a := by
  rw [polarClass, AlgebraicTopology.evalLoop_windingClass, winding_longitude_right hR hL hγ]
  exact one_zsmul a

/-- The polar class takes the value `-a` on every positive loop around the pole `(-1, 0, 0)`. -/
theorem evalLoop_polarClass_left {y : ↥Pᶜ} {γ : Path y y}
    (hγ : ∃ e : EuclideanSpace ℝ (Fin 2) → (ClosedOrientedManifold.sphere 2).carrier,
      Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
      (Manifold.Orientation.euclidean 2).Preserves
        (ClosedOrientedManifold.sphere 2).orientation e ∧ e 0 = leftPole ∧
      e '' Metric.closedBall 0 1 ∩ P = {leftPole} ∧
      ∀ t : unitInterval, (γ t : (ClosedOrientedManifold.sphere 2).carrier) =
        e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) :
    AlgebraicTopology.relativeCohomology.evalLoop ℤ A T γ (polarClass P hR hL T hT a) = -a := by
  rw [polarClass, AlgebraicTopology.evalLoop_windingClass, winding_longitude_left hR hL hγ]
  exact neg_one_zsmul a

/-- The polar class vanishes on every positive loop around a point other than the poles. -/
theorem evalLoop_polarClass_of_ne {x : (ClosedOrientedManifold.sphere 2).carrier}
    (hxR : x ≠ rightPole) (hxL : x ≠ leftPole) {y : ↥Pᶜ} {γ : Path y y}
    (hγ : ∃ e : EuclideanSpace ℝ (Fin 2) → (ClosedOrientedManifold.sphere 2).carrier,
      Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
      (Manifold.Orientation.euclidean 2).Preserves
        (ClosedOrientedManifold.sphere 2).orientation e ∧ e 0 = x ∧
      e '' Metric.closedBall 0 1 ∩ P = {x} ∧
      ∀ t : unitInterval, (γ t : (ClosedOrientedManifold.sphere 2).carrier) =
        e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) :
    AlgebraicTopology.relativeCohomology.evalLoop ℤ A T γ (polarClass P hR hL T hT a) = 0 := by
  rw [polarClass, AlgebraicTopology.evalLoop_windingClass,
    winding_longitude_of_ne hR hL hxR hxL hγ]
  exact zero_zsmul a

end Class

end CGP
