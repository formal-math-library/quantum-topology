/-
The meridian circle and the Hopf link added to a link in a 3-manifold.
-/
import Canon.InstantonFloer.ArcLink
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.InstantonFloer.Meridian

/-!
# The meridian circle at a basepoint, and the Hopf link in a ball

Reduced singular instanton homology of a link `K` with a basepoint is the instanton homology of
the link `K ⊔ L`, where `L` is a meridian circle of `K` at the basepoint, together with an arc
joining `K` to `L`; the unreduced variant uses `K ⊔ H` for a Hopf link `H` in a ball away from
`K`.  This file builds the two links with their arcs, in any 3-manifold.

## Main definitions

* `Knot.Link.snoc`: a link with one more component, placed last.
* `SingularInstanton.MeridianDisk K i t v`: the disks centred at the point `K i t` of the link
  `K` that meet `K` only there, across `K`, and whose radius along the real axis leaves the
  centre with velocity `v`.
* `SingularInstanton.MeridianDisk.arcLink`: the link `K ⊔ L` with the radius as its arc, where `L`
  is the boundary circle of the disk.
* `SingularInstanton.HopfBall K`: the embedded closed balls that miss `K`.
* `SingularInstanton.HopfBall.arcLink`: the link `K ⊔ U ⊔ L` with its arc, where `U` is the
  standard circle of the ball and `L` the boundary of the standard meridian disk of `U`.

## Orientations

The two constructions are made for unoriented links: the parametrization of a component is a
means of presenting it, and a disk and its mirror image give the same unoriented link with the
same arc.  When `K` and `M` are oriented, one direction of `L` is distinguished, the one with
linking number `1` with `K` near the basepoint; it is chosen in
`Canon.InstantonFloer.OrientedMeridian`.  In a Hopf ball both circles come with the ball, and they
are parametrized so that their linking number is `1` in the coordinates of the ball.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The link `L` together with a knot `C` that does not meet it: the components of `L` keep
their labels and `C` becomes the last component. -/
def snoc (L : Link I M n) (C : Link I M 1) (h : ∀ i s t, L i s ≠ C 0 t) : Link I M (n + 1) where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun := Fin.snoc (α := fun _ => ℝ → M) (fun i => L i) (C 0)
  contMDiff' j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]
      exact C.contMDiff 0
    · rw [Fin.snoc_castSucc]
      exact L.contMDiff i
  periodic' j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]
      exact C.periodic 0
    · rw [Fin.snoc_castSucc]
      exact L.periodic i
  mfderiv_ne_zero' j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]
      exact C.mfderiv_ne_zero 0
    · rw [Fin.snoc_castSucc]
      exact L.mfderiv_ne_zero i
  injective' j j' := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · refine Fin.lastCases ?_ (fun i' => ?_) j'
      · intro s t hst
        rw [Fin.snoc_last] at hst
        exact ⟨rfl, (C.injective hst).2⟩
      · intro s t hst
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hst
        exact absurd hst.symm (h i' t s)
    · refine Fin.lastCases ?_ (fun i' => ?_) j'
      · intro s t hst
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hst
        exact absurd hst (h i s t)
      · intro s t hst
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hst
        obtain ⟨rfl, hk⟩ := L.injective hst
        exact ⟨rfl, hk⟩

/-- The old components of a link with one more component. -/
@[simp] theorem snoc_castSucc (L : Link I M n) (C : Link I M 1) (h : ∀ i s t, L i s ≠ C 0 t)
    (i : Fin n) : L.snoc C h i.castSucc = L i := by
  show Fin.snoc (α := fun _ => ℝ → M) (fun i => L i) (C 0) i.castSucc = L i
  rw [Fin.snoc_castSucc]

/-- The new component of a link with one more component. -/
@[simp] theorem snoc_last (L : Link I M n) (C : Link I M 1) (h : ∀ i s t, L i s ≠ C 0 t) :
    L.snoc C h (Fin.last n) = C 0 := by
  show Fin.snoc (α := fun _ => ℝ → M) (fun i => L i) (C 0) (Fin.last n) = C 0
  rw [Fin.snoc_last]

end Link

end Knot

namespace SingularInstanton

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A meridian disk of the link `K` in the 3-manifold `M` at the basepoint `x = K i t` with
normal vector `v`: a smooth map `D : ℂ → M` that embeds the closed unit disk, with centre
`D 0 = x`, such that the disk meets `K` only at its centre, the velocity of `K` at `x` is not
tangent to the disk, and the radius `s ↦ D s` along the positive real axis leaves the centre with
velocity `v`.  The boundary circle `θ ↦ D (e^{iθ})` is the meridian circle `L` of the source and
the radius from `D 0` to `D 1` is its arc `ω`.

Neither `M` nor the disk is oriented: the disk composed with complex conjugation is again a meridian
disk at the same basepoint with the same normal vector, with the opposite direction of its boundary.

See more: kronheimer-mrowka-unknot-detector p.53
Convention: disk parametrized, smooth on ℂ, constrained on the closed unit disk only; unoriented, pp.52–53 giving no direction (p.57's: `orientedArcLink`), so both crossing signs allowed; `M` has no metric, so a normal vector is `v` not tangent to `K`, crossing, not orthogonality, is asked; none for other `v`. -/
structure MeridianDisk (K : Knot.Link (𝓡 3) M n) (i : Fin n) (t : ℝ)
    (v : TangentSpace (𝓡 3) (K i t)) where
  /-- The parametrization of the disk by the closed unit disk of `ℂ`. -/
  toFun : ℂ → M
  /-- The parametrization is smooth. -/
  contMDiff' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ toFun
  /-- On the closed unit disk the differential of the parametrization is injective. -/
  mfderiv_injective' (w : ℂ) (hw : ‖w‖ ≤ 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) toFun w)
  /-- The parametrization is injective on the closed unit disk. -/
  injOn' : Set.InjOn toFun (Metric.closedBall 0 1)
  /-- The centre of the disk is the basepoint. -/
  apply_zero' : toFun 0 = K i t
  /-- The disk meets the link only at its centre. -/
  eq_zero_of_apply_eq' (w : ℂ) (hw : ‖w‖ ≤ 1) (j : Fin n) (s : ℝ) (h : toFun w = K j s) : w = 0
  /-- The velocity of the link at the basepoint is not tangent to the disk. -/
  mfderiv_ne' (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) toFun 0 w ≠ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)
  /-- The radius along the positive real axis leaves the centre with velocity `v`. -/
  mfderiv_one' : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) toFun 0 (1 : ℂ) = v

namespace MeridianDisk

variable {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

instance : CoeFun (MeridianDisk K i t v) (fun _ => ℂ → M) := ⟨toFun⟩

/-- The parametrization of a meridian disk is smooth. -/
theorem contMDiff (D : MeridianDisk K i t v) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ D := D.contMDiff'

/-- The parametrization of a meridian disk is differentiable. -/
theorem mdifferentiableAt (D : MeridianDisk K i t v) (w : ℂ) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) D w := (D.contMDiff.mdifferentiable (by simp)) w

/-- On the closed unit disk the differential of a meridian disk is injective. -/
theorem mfderiv_injective (D : MeridianDisk K i t v) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D w) := D.mfderiv_injective' w hw

/-- A meridian disk is injective on the closed unit disk. -/
theorem injOn (D : MeridianDisk K i t v) : Set.InjOn D (Metric.closedBall 0 1) := D.injOn'

/-- The centre of a meridian disk is the basepoint. -/
theorem apply_zero (D : MeridianDisk K i t v) : D 0 = K i t := D.apply_zero'

/-- A meridian disk meets the link only at its centre. -/
theorem eq_zero_of_apply_eq (D : MeridianDisk K i t v) {w : ℂ} (hw : ‖w‖ ≤ 1) {j : Fin n}
    {s : ℝ} (h : D w = K j s) : w = 0 := D.eq_zero_of_apply_eq' w hw j s h

/-- The velocity of the link at the basepoint is not tangent to a meridian disk. -/
theorem mfderiv_ne (D : MeridianDisk K i t v) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 w ≠ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ) := D.mfderiv_ne' w

/-- The radius of a meridian disk along the positive real axis leaves the centre with the given
normal vector. -/
theorem mfderiv_one (D : MeridianDisk K i t v) : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 (1 : ℂ) = v :=
  D.mfderiv_one'

/-- The boundary circle of a meridian disk, the meridian circle of the link at the basepoint, as
a knot: `θ ↦ D (e^{iθ})`. -/
def circle (D : MeridianDisk K i t v) : Knot.Link (𝓡 3) M 1 where
  isManifold := K.isManifold
  t2Space := K.t2Space
  toFun _ θ := D (Complex.exp (θ * Complex.I))
  contMDiff' _ := D.contMDiff.comp Knot.Tube.contDiff_cexp_mul_I.contMDiff
  periodic' _ θ := by
    have e : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [e]
  mfderiv_ne_zero' _ θ :=
    Knot.Link.mfderiv_comp_curve_ne_zero (D.mdifferentiableAt _)
      (Knot.Tube.hasDerivAt_cexp_mul_I θ) (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)
      (D.mfderiv_injective (Complex.norm_exp_ofReal_mul_I θ).le)
  injective' _ _ s t e := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have h1 : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) :=
      D.injOn (by simp [Complex.norm_exp_ofReal_mul_I]) (by simp [Complex.norm_exp_ofReal_mul_I]) e
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨k, ?_⟩
    have h2 : ((s - t : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hk
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2

/-- The points of the boundary circle of a meridian disk. -/
@[simp] theorem circle_apply (D : MeridianDisk K i t v) (j : Fin 1) (θ : ℝ) :
    D.circle j θ = D (Complex.exp (θ * Complex.I)) := rfl

/-- The boundary circle of a meridian disk does not meet the link. -/
theorem apply_ne_circle (D : MeridianDisk K i t v) (j : Fin n) (s θ : ℝ) :
    K j s ≠ D.circle 0 θ := by
  intro e
  have h0 := D.eq_zero_of_apply_eq (Complex.norm_exp_ofReal_mul_I θ).le e.symm
  exact Complex.exp_ne_zero _ h0

/-- The velocity of the radius `s ↦ D s` of a meridian disk. -/
theorem mfderiv_radius_apply_one (D : MeridianDisk K i t v) (s : ℝ) {w : ℂ} (hw : (s : ℂ) = w) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => D (s : ℂ)) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D w (1 : ℂ) := by
  subst hw
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by
    simpa using (hasDerivAt_id s).ofReal_comp
  exact Knot.Link.mfderiv_comp_curve_apply_one (D.mdifferentiableAt _) hc

/-- The velocity of the boundary circle of a meridian disk. -/
theorem mfderiv_circle_apply_one (D : MeridianDisk K i t v) (θ : ℝ) {w : ℂ}
    (hw : Complex.exp (θ * Complex.I) = w) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (D.circle 0) θ (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D w (w * Complex.I) := by
  subst hw
  exact Knot.Link.mfderiv_comp_curve_apply_one (D.mdifferentiableAt _)
    (Knot.Tube.hasDerivAt_cexp_mul_I θ)

/-- The link `K♮ = K ⊔ L` with its arc `ω`, for a meridian disk `D` of the link `K` at a
basepoint: the components of `K` keep their labels, the last component is the boundary circle
`L : θ ↦ D (e^{iθ})` of the disk, and the arc is the radius `ω : s ↦ D s`, `0 ≤ s ≤ 1`, which
runs from the basepoint on `K` to the point `D 1` of `L` and leaves the basepoint with the given
normal vector.  The link is an unoriented one, presented by parametrized circles: the mirror image
of the disk in its real axis gives the same circles and the same arc.

See more: kronheimer-mrowka-unknot-detector p.53
See more: kronheimer-mrowka-unknot-detector p.54
See more: kronheimer-mrowka-unknot-detector p.53
Convention: the source's standard disk in a tubular neighbourhood is any meridian disk `D` at the basepoint, an argument; `K♮` is unoriented (pp.52–53), so the last component's direction, counterclockwise in `D`'s parameter, means nothing; p.57's oriented `K♮` is `orientedArcLink`. -/
def arcLink (D : MeridianDisk K i t v) : ArcLink M (n + 1) where
  link := K.snoc D.circle D.apply_ne_circle
  arc s := D (s : ℂ)
  contMDiff_arc := D.contMDiff.comp Complex.ofRealCLM.contDiff.contMDiff
  mfderiv_arc_ne_zero s hs := by
    have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    refine Knot.Link.mfderiv_comp_curve_ne_zero (D.mdifferentiableAt _) hc one_ne_zero
      (D.mfderiv_injective ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hs.1], hs.2⟩
  injOn_arc s hs s' hs' e := by
    have h1 : ∀ r ∈ Set.Icc (0 : ℝ) 1, (r : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro r hr
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hr.1], hr.2⟩
    exact Complex.ofReal_injective (D.injOn (h1 s hs) (h1 s' hs') e)
  arc_ne_link s hs j θ := by
    have hs1 : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.1], hs.2.le⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Knot.Link.snoc_last]
      intro e
      have h1 : (s : ℂ) = Complex.exp (θ * Complex.I) :=
        D.injOn (mem_closedBall_zero_iff.2 hs1)
          (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I θ).le) e
      have h2 : ‖(s : ℂ)‖ = 1 := by rw [h1, Complex.norm_exp_ofReal_mul_I]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1] at h2
      exact hs.2.ne h2
    · rw [Knot.Link.snoc_castSucc]
      intro e
      have h1 := D.eq_zero_of_apply_eq hs1 e
      exact hs.1.ne' (Complex.ofReal_eq_zero.1 h1)
  exists_ends := by
    refine ⟨i.castSucc, Fin.last n, t, 0, (Fin.castSucc_lt_last i).ne, ?_, ?_, ?_, ?_⟩
    · rw [Knot.Link.snoc_castSucc, Complex.ofReal_zero]
      exact D.apply_zero
    · rw [Knot.Link.snoc_last]
      simp
    · intro c
      rw [Knot.Link.snoc_castSucc, D.mfderiv_radius_apply_one 0 Complex.ofReal_zero]
      exact Knot.Link.apply_one_ne_smul_of_forall_ne (F := EuclideanSpace ℝ (Fin 3))
        (φ := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0) (D.mfderiv_injective (w := 0) (by simp))
        (fun r => D.mfderiv_ne r) c
    · intro c
      rw [Knot.Link.snoc_last, D.mfderiv_radius_apply_one 1 Complex.ofReal_one,
        D.mfderiv_circle_apply_one 0 (w := 1) (by simp), one_mul]
      exact Knot.Link.apply_one_ne_smul_apply_I (F := EuclideanSpace ℝ (Fin 3))
        (φ := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 1) (D.mfderiv_injective (w := 1) (by simp)) c

/-- The components of `K` in the link `K ⊔ L` of a meridian disk. -/
@[simp] theorem arcLink_link_castSucc (D : MeridianDisk K i t v) (j : Fin n) :
    D.arcLink.link j.castSucc = K j :=
  Knot.Link.snoc_castSucc K D.circle D.apply_ne_circle j

/-- The last component of the link `K ⊔ L` of a meridian disk is the boundary circle of the
disk. -/
@[simp] theorem arcLink_link_last (D : MeridianDisk K i t v) :
    D.arcLink.link (Fin.last n) = D.circle 0 :=
  Knot.Link.snoc_last K D.circle D.apply_ne_circle

/-- The arc of the link `K ⊔ L` of a meridian disk is the radius of the disk. -/
@[simp] theorem arcLink_arc (D : MeridianDisk K i t v) (s : ℝ) : D.arcLink.arc s = D (s : ℂ) :=
  rfl

end MeridianDisk

/-- The standard circle of the unit ball of `ℝ³`: the circle of radius `1/4` around the origin in
the plane `z = 0`, `θ ↦ (cos θ / 4, sin θ / 4, 0)`. -/
def ballCircle (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos θ / 4, Real.sin θ / 4, 0]

/-- The standard meridian disk of the standard circle of the unit ball of `ℝ³`: the disk of
radius `1/4` around the point `(1/4, 0, 0)` in the plane `y = 0`,
`w ↦ ((1 + Re w) / 4, 0, -Im w / 4)`.  The sign makes the standard circle cross the disk
positively: the velocities of the disk in the directions `1` and `i` and that of the circle form a
positive basis of `ℝ³`, so the boundary of the disk has linking number `1` with the circle. -/
def ballDisk (w : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[(1 + w.re) / 4, 0, -w.im / 4]

/-- The standard circle of the unit ball is a smooth curve. -/
theorem contDiff_ballCircle : ContDiff ℝ ∞ ballCircle := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.div_const 4
  · exact Real.contDiff_sin.div_const 4
  · exact contDiff_const

/-- The standard circle of the unit ball has period `2π`. -/
theorem periodic_ballCircle : Function.Periodic ballCircle (2 * Real.pi) := by
  intro θ
  simp only [ballCircle, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the standard circle of the unit ball at `θ` is
`(-sin θ / 4, cos θ / 4, 0)`. -/
theorem hasDerivAt_ballCircle (θ : ℝ) :
    HasDerivAt ballCircle
      (!₂[-Real.sin θ / 4, Real.cos θ / 4, 0] : EuclideanSpace ℝ (Fin 3)) θ := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos θ).div_const 4
  · exact (Real.hasDerivAt_sin θ).div_const 4
  · exact hasDerivAt_const θ (0 : ℝ)

/-- The velocity of the standard circle of the unit ball vanishes nowhere. -/
theorem ballCircle_velocity_ne_zero (θ : ℝ) :
    (!₂[-Real.sin θ / 4, Real.cos θ / 4, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  simp at h0 h1
  have := Real.sin_sq_add_cos_sq θ
  rw [h0, h1] at this
  norm_num at this

/-- The standard circle lies in the closed ball of radius `1/2`. -/
theorem norm_ballCircle_le_half (θ : ℝ) : ‖ballCircle θ‖ ≤ 1 / 2 := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  simp only [ballCircle, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The standard circle lies in the closed unit ball. -/
theorem norm_ballCircle (θ : ℝ) : ‖ballCircle θ‖ ≤ 1 :=
  (norm_ballCircle_le_half θ).trans (by norm_num)

/-- The standard circle of the unit ball is injective modulo its period. -/
theorem ballCircle_injective {s t : ℝ} (h : ballCircle s = ballCircle t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  simp [ballCircle] at h0 h1
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1

/-- The linear part `w ↦ (Re w / 4, 0, -Im w / 4)` of the standard meridian disk, which is its
derivative at every point. -/
def ballDiskLinear : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w.re / 4, 0, -w.im / 4]
      map_add' := fun w w' => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c w => by
        ext i
        fin_cases i <;> simp <;> ring }

/-- The values of the linear part of the standard meridian disk. -/
theorem ballDiskLinear_apply (w : ℂ) : ballDiskLinear w = !₂[w.re / 4, 0, -w.im / 4] := rfl

/-- The standard meridian disk is its centre plus its linear part. -/
theorem ballDisk_eq (w : ℂ) : ballDisk w = ballDisk 0 + ballDiskLinear w := by
  ext i
  fin_cases i <;> simp [ballDisk, ballDiskLinear_apply, add_div]

/-- The derivative of the standard meridian disk is its linear part. -/
theorem hasFDerivAt_ballDisk (w : ℂ) : HasFDerivAt ballDisk ballDiskLinear w := by
  have h : ballDisk = fun w => ballDisk 0 + ballDiskLinear w := funext ballDisk_eq
  rw [h]
  exact ballDiskLinear.hasFDerivAt.const_add _

/-- The standard meridian disk is a smooth map. -/
theorem contDiff_ballDisk : ContDiff ℝ ∞ ballDisk := by
  have h : ballDisk = fun w => ballDisk 0 + ballDiskLinear w := funext ballDisk_eq
  rw [h]
  exact contDiff_const.add ballDiskLinear.contDiff

/-- The linear part of the standard meridian disk is injective. -/
theorem ballDiskLinear_injective : Function.Injective ballDiskLinear := by
  intro w w' h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [ballDiskLinear_apply] at h0 h2
  exact Complex.ext h0 h2

/-- The standard meridian disk is injective. -/
theorem ballDisk_injective : Function.Injective ballDisk := by
  intro w w' h
  rw [ballDisk_eq w, ballDisk_eq w'] at h
  exact ballDiskLinear_injective (add_left_cancel h)

/-- The standard meridian disk lies in the closed ball of radius `1/2`. -/
theorem norm_ballDisk_le_half {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖ballDisk w‖ ≤ 1 / 2 := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  simp only [ballDisk, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  have h1 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have h2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    nlinarith
  have h3 : w.re ≤ 1 := by nlinarith [sq_nonneg w.im, sq_nonneg (w.re - 1)]
  nlinarith [sq_nonneg w.im]

/-- The standard meridian disk lies in the closed unit ball. -/
theorem norm_ballDisk {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖ballDisk w‖ ≤ 1 :=
  (norm_ballDisk_le_half hw).trans (by norm_num)

/-- The centre of the standard meridian disk is the point `(1/4, 0, 0)` of the standard
circle. -/
theorem ballDisk_zero : ballDisk 0 = ballCircle 0 := by
  ext i
  fin_cases i <;> simp [ballDisk, ballCircle]

/-- The boundary of the standard meridian disk is the circle
`θ ↦ ((1 + cos θ) / 4, 0, -sin θ / 4)`. -/
theorem ballDisk_exp (θ : ℝ) :
    ballDisk (Complex.exp (θ * Complex.I)) = !₂[(1 + Real.cos θ) / 4, 0, -Real.sin θ / 4] := by
  simp [ballDisk, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The standard meridian disk meets the standard circle only at its centre. -/
theorem eq_zero_of_ballDisk_eq_ballCircle {w : ℂ} (hw : ‖w‖ ≤ 1) {θ : ℝ}
    (h : ballDisk w = ballCircle θ) : w = 0 := by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [ballDisk, ballCircle] at h0 h1 h2
  have hs : Real.sin θ = 0 := by linarith
  have hc : Real.cos θ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [hs] at this
    nlinarith
  have hre : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have h3 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [Complex.sq_norm, Complex.normSq_apply] at h3
    nlinarith
  have hr : w.re = 0 := by
    have h4 : (1 + w.re) ^ 2 = 1 := by rw [h0]; exact hc
    nlinarith [sq_nonneg w.im]
  exact Complex.ext hr h2


/-- A ball in the 3-manifold `M` away from the link `K`: a smooth map `B : ℝ³ → M` that embeds
the closed unit ball, the image of which does not meet `K`.  In such a ball lies the unknotted
circle `U`, the image of the round circle of radius `1/4` around the origin in the plane `z = 0`.

See more: kronheimer-mrowka-unknot-detector p.55
Convention: the ball is given with its parametrization by the closed unit ball of `ℝ³`, which is smooth on all of `ℝ³` and constrained on the closed unit ball only. -/
structure HopfBall (K : Knot.Link (𝓡 3) M n) where
  /-- The parametrization of the ball by the closed unit ball of `ℝ³`. -/
  toFun : EuclideanSpace ℝ (Fin 3) → M
  /-- The parametrization is smooth. -/
  contMDiff' : ContMDiff (𝓡 3) (𝓡 3) ∞ toFun
  /-- On the closed unit ball the differential of the parametrization is injective. -/
  mfderiv_injective' (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ ≤ 1) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) toFun p)
  /-- The parametrization is injective on the closed unit ball. -/
  injOn' : Set.InjOn toFun (Metric.closedBall 0 1)
  /-- The ball does not meet the link. -/
  apply_ne' (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ ≤ 1) (j : Fin n) (s : ℝ) : toFun p ≠ K j s

namespace HopfBall

variable {K : Knot.Link (𝓡 3) M n}

instance : CoeFun (HopfBall K) (fun _ => EuclideanSpace ℝ (Fin 3) → M) := ⟨toFun⟩

/-- The parametrization of a ball is smooth. -/
theorem contMDiff (B : HopfBall K) : ContMDiff (𝓡 3) (𝓡 3) ∞ B := B.contMDiff'

/-- The parametrization of a ball is differentiable. -/
theorem mdifferentiableAt (B : HopfBall K) (p : EuclideanSpace ℝ (Fin 3)) :
    MDifferentiableAt (𝓡 3) (𝓡 3) B p := (B.contMDiff.mdifferentiable (by simp)) p

/-- On the closed unit ball the differential of the parametrization of a ball is injective. -/
theorem mfderiv_injective (B : HopfBall K) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) B p) := B.mfderiv_injective' p hp

/-- The parametrization of a ball is injective on the closed unit ball. -/
theorem injOn (B : HopfBall K) : Set.InjOn B (Metric.closedBall 0 1) := B.injOn'

/-- A ball away from a link does not meet the link. -/
theorem apply_ne (B : HopfBall K) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) (j : Fin n)
    (s : ℝ) : B p ≠ K j s := B.apply_ne' p hp j s

/-- The unknotted circle `U` in a ball: the image of the standard circle, as a knot. -/
def unknot (B : HopfBall K) : Knot.Link (𝓡 3) M 1 where
  isManifold := K.isManifold
  t2Space := K.t2Space
  toFun _ θ := B (ballCircle θ)
  contMDiff' _ := B.contMDiff.comp contDiff_ballCircle.contMDiff
  periodic' _ θ := by
    show B (ballCircle (θ + 2 * Real.pi)) = B (ballCircle θ)
    rw [periodic_ballCircle θ]
  mfderiv_ne_zero' _ θ :=
    Knot.Link.mfderiv_comp_curve_ne_zero (B.mdifferentiableAt _) (hasDerivAt_ballCircle θ)
      (ballCircle_velocity_ne_zero θ) (B.mfderiv_injective (norm_ballCircle θ))
  injective' _ _ s t e :=
    ⟨Subsingleton.elim _ _, ballCircle_injective
      (B.injOn (mem_closedBall_zero_iff.2 (norm_ballCircle s))
        (mem_closedBall_zero_iff.2 (norm_ballCircle t)) e)⟩

/-- The points of the unknotted circle in a ball. -/
@[simp] theorem unknot_apply (B : HopfBall K) (j : Fin 1) (θ : ℝ) :
    B.unknot j θ = B (ballCircle θ) := rfl

/-- The unknotted circle in a ball away from a link does not meet the link. -/
theorem apply_ne_unknot (B : HopfBall K) (j : Fin n) (s θ : ℝ) : K j s ≠ B.unknot 0 θ :=
  (B.apply_ne ((norm_ballCircle_le_half θ).trans (by norm_num)) j s).symm

/-- The link `K ⊔ U`: the link `K` with the unknotted circle of a ball away from it as last
component. -/
def link (B : HopfBall K) : Knot.Link (𝓡 3) M (n + 1) := K.snoc B.unknot B.apply_ne_unknot

/-- The components of `K` in the link `K ⊔ U`. -/
@[simp] theorem link_castSucc (B : HopfBall K) (j : Fin n) : B.link j.castSucc = K j :=
  Knot.Link.snoc_castSucc _ _ _ _

/-- The last component of the link `K ⊔ U`. -/
@[simp] theorem link_last (B : HopfBall K) : B.link (Fin.last n) = B.unknot 0 :=
  Knot.Link.snoc_last _ _ _

/-- The normal vector to the unknotted circle `U` of a ball at its basepoint `B (1/4, 0, 0)`: the
velocity at the centre of the radius of the standard meridian disk, which points away from the
centre of the ball. -/
def normal (B : HopfBall K) : TangentSpace (𝓡 3) (B.link (Fin.last n) 0) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => B (ballDisk w)) 0 (1 : ℂ)

/-- The differential of the standard meridian disk in a ball. -/
theorem mfderiv_comp_ballDisk (B : HopfBall K) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => B (ballDisk w)) w =
      (mfderiv (𝓡 3) (𝓡 3) B (ballDisk w)).comp ballDiskLinear := by
  exact Knot.Link.mfderiv_comp_map_of_hasFDerivAt (B.mdifferentiableAt _)
    (hasFDerivAt_ballDisk w)

/-- The differential of the standard meridian disk in a ball, applied to a vector. -/
theorem mfderiv_comp_ballDisk_apply (B : HopfBall K) (w₀ w : ℂ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ballDisk w₀ = p) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => B (ballDisk w)) w₀ w =
      mfderiv (𝓡 3) (𝓡 3) B p (ballDiskLinear w) := by
  subst hp
  rw [B.mfderiv_comp_ballDisk w₀]
  rfl

/-- The velocity of the unknotted circle in a ball. -/
theorem mfderiv_unknot_apply_one (B : HopfBall K) (θ : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ballCircle θ = p) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (B.unknot 0) θ (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) B p
        (!₂[-Real.sin θ / 4, Real.cos θ / 4, 0] : EuclideanSpace ℝ (Fin 3)) := by
  subst hp
  exact Knot.Link.mfderiv_comp_curve_apply_one (B.mdifferentiableAt _) (hasDerivAt_ballCircle θ)

/-- The standard meridian disk of the unknotted circle in a ball, at the basepoint
`B (1/4, 0, 0)`. -/
def meridianDisk (B : HopfBall K) : MeridianDisk B.link (Fin.last n) 0 B.normal where
  toFun w := B (ballDisk w)
  contMDiff' := B.contMDiff.comp contDiff_ballDisk.contMDiff
  mfderiv_injective' w hw := by
    rw [B.mfderiv_comp_ballDisk w]
    exact (B.mfderiv_injective (norm_ballDisk hw)).comp ballDiskLinear_injective
  injOn' w hw w' hw' e :=
    ballDisk_injective
      (B.injOn (mem_closedBall_zero_iff.2 (norm_ballDisk (mem_closedBall_zero_iff.1 hw)))
        (mem_closedBall_zero_iff.2 (norm_ballDisk (mem_closedBall_zero_iff.1 hw'))) e)
  apply_zero' := by
    rw [link_last, unknot_apply, ballDisk_zero]
  eq_zero_of_apply_eq' w hw j s := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro e
      have e' : B (ballDisk w) = B (ballCircle s) := by
        rw [e, link_last, unknot_apply]
      exact eq_zero_of_ballDisk_eq_ballCircle hw
        (B.injOn (mem_closedBall_zero_iff.2 (norm_ballDisk hw))
          (mem_closedBall_zero_iff.2 (norm_ballCircle s)) e')
    · intro e
      have e' : B (ballDisk w) = K j s := by
        rw [e, link_castSucc]
      exact absurd e' (B.apply_ne ((norm_ballDisk_le_half hw).trans (by norm_num)) j s)
  mfderiv_ne' w := by
    rw [link_last, B.mfderiv_comp_ballDisk_apply 0 w ballDisk_zero,
      B.mfderiv_unknot_apply_one 0 rfl]
    intro e
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1)
      (B.mfderiv_injective (norm_ballCircle 0) e)
    simp [ballDiskLinear_apply] at h1
  mfderiv_one' := rfl

/-- The link `K♯ = K ⊔ H` with its arc, for a ball `B` away from the link `K`: the link `K ⊔ U`
with the meridian circle `L` of `U` at its basepoint added, by the construction
`MeridianDisk.arcLink`.  The components of `K` keep their labels; the next component is the
unknotted circle `U : θ ↦ B (cos θ / 4, sin θ / 4, 0)`, the last one is
`L : θ ↦ B ((1 + cos θ) / 4, 0, -sin θ / 4)`, and the arc is `s ↦ B ((1 + s) / 4, 0, 0)`,
`0 ≤ s ≤ 1`, from the basepoint `B (1/4, 0, 0)` on `U` to `L`.  The circles `U` and `L` form a
Hopf link `H` in the ball, with linking number `1` in the coordinates of the ball.

See more: kronheimer-mrowka-unknot-detector p.55
See more: kronheimer-mrowka-unknot-detector p.55
Convention: ball: the argument `B`; `U`: image of the radius-1/4 circle in z = 0, basepoint `B (1/4,0,0)`, normal away from the centre, disk: the round one in y = 0; order K, U, L; `H` unoriented on p.55; `L` has linking number 1 with `U` in ball coordinates, p.57's sign when `B` preserves orientation. -/
def arcLink (B : HopfBall K) : ArcLink M (n + 2) := B.meridianDisk.arcLink

end HopfBall

end SingularInstanton
