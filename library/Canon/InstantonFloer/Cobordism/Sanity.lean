/-
Tests for the data on a cobordism of links with an arc in the 3-sphere and for its almost
complex structures.
-/
import Canon.InstantonFloer.Cobordism
import Canon.InstantonFloer.Cobordism.Witnesses.FigureEight
import Canon.InstantonFloer.Cobordism.Witnesses.OrthogonalStructure
import Canon.InstantonFloer.CobordismOperator.Sanity
import Canon.InstantonFloer.Homology.Sanity
import Canon.InstantonFloer.TangentField.Sanity
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.InstantonFloer.EndOperator
import Canon.Lemmas.InstantonFloer.HopfDisc
import Canon.Lemmas.InstantonFloer.HopfPoint
import Canon.Lemmas.InstantonFloer.HopfOrthogonal
import Canon.Lemmas.InstantonFloer.Holonomy
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.MovingTorus
import Canon.Lemmas.InstantonFloer.PointCylinder
import Canon.Lemmas.InstantonFloer.PointInterval
import Canon.Lemmas.InstantonFloer.ProductCobordism
import Canon.Lemmas.InstantonFloer.RampInstanton
import Canon.Lemmas.InstantonFloer.SphereCylinder
import Canon.Lemmas.InstantonFloer.SurfaceEquation
import Canon.Lemmas.FurtherNotions.SaddleCobordism.Exists
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubePairs
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for `SingularInstanton.CobordismData` and `SingularInstanton.AlmostComplexStructure`

* The differential of a function on `ℝ × S³` is linear in the tangent vector, with the values
  `∂ζ/∂t` on `∂/∂t` and `e_k(ζ)` on the frame vector `e_k`; two values at the time zero.
* Surfaces: the cylinder over a link and the empty set are surfaces, `ℝ × S³` is not; a surface
  lies in `ℝ × S³`.
* Sheets: the cylinder over the arc is a sheet for the cylinder over the link; it is not one
  for the empty surface, since its boundary has to lie on the surface; a line is not a sheet, nor is
  an open square, which is not closed, and the cylinder over the link is not a sheet for itself.
  Sheets have tangent planes, so the cylinder over a figure eight, which crosses itself, is none.
* Orbifold metrics: positive away from the surface; the product of a cone metric is one and the
  round product metric is not, the cone angle being `π`.
* Model connections: the holonomy sees the `dt` part; the model of auxiliary data, constant in
  the time, is one, and the trivial connection is not, since its holonomy around the sheet is
  `1` and not `-1`; nor is a connection that is not smooth; near the surface and the sheet the
  components of the curvature commute with each other and with their covariant derivatives, and
  their lengths have limits.
* Data on a cobordism: the product cobordism of auxiliary data is an instance; so is the cobordism
  with one saddle from the Hopf link with one circle beside it to the Hopf link with two circles,
  as in a skein triangle, but not in the opposite direction; the slices of the complement are those
  of the two links on the two ends; the sheet and the surface cannot be empty; the metric is
  unbounded near each point of the surface, also between the ends, and so it is not round; the
  secondary perturbations are gauge invariant, and so a component of the connection is none.
* Regular moduli spaces: over the empty set all are regular; over the line over one point the
  zero connection solves the equations and its operator is not onto, so that moduli space is
  not regular.  Over a bounded interval of that line the moduli space without perturbation is
  regular, though the operator has a kernel; a perturbation whose derivative at the solution
  jumps in the time makes it fail, though it vanishes at the model connection.  The values of
  the operator at a connection with brackets and a linear perturbation, and the self-dual parts
  of an anti-self-dual and a self-dual 2-form.  Over the whole of `ℝ × S³` the zero connection
  is a solution that is not regular; so is a solution with curvature that joins two different
  connections of the ends, and with these exchanged there is no solution and the moduli space is
  regular; between the ends of the product cobordism the operator is that of a path of
  connections on the open complement of the link and the arc.
* Almost complex structures: every vector field that is tangent to a link gives one on the product
  cobordism of the link, and the cobordisms made of saddles between the resolutions of a diagram
  have one; a torus in one slice is a complex curve; positive multiples of the fields have the same
  structures, `J(∂/∂t)` may have a multiple of `∂/∂t` besides the field, but there is no structure
  from a field to its opposite; no tangent vector is an eigenvector;
  the structure that carries `∂/∂t` to `e₂` and `e₃` to `e₁` does not preserve the cylinder over the
  Hopf link, and the empty surface is excluded.
* The orthogonal structure that belongs to an almost complex structure: for all data on a cobordism
  it is an almost complex structure and an isometry off the surface, and smooth there; between the
  ends it is the isometry in the polar decomposition; it is the same if the structure is orthogonal;
  its values for a metric for which it is not, and for the field `e₁` and the cone metric of the
  Hopf link; far out on the ends it depends on the vector fields only.
-/

noncomputable section

namespace SingularInstanton

namespace CobordismSanity

open scoped Quaternion ContDiff ComplexConjugate Topology
open Metric Filter

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-! ### The differential of a function on the cylinder -/

section Deriv

variable (ζ : ℝ → ℍ[ℝ] → ℂ) (p : ℝ × ℍ[ℝ])

/-- The differential of a function on the cylinder is additive in the tangent vector. -/
theorem surfaceDeriv_add (w w' : Fin 4 → ℝ) :
    surfaceDeriv ζ p (w + w') = surfaceDeriv ζ p w + surfaceDeriv ζ p w' := by
  simp only [surfaceDeriv, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- The differential of a function on the cylinder is homogeneous in the tangent vector. -/
theorem surfaceDeriv_smul (r : ℝ) (w : Fin 4 → ℝ) :
    surfaceDeriv ζ p (r • w) = r • surfaceDeriv ζ p w := by
  simp only [surfaceDeriv, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, Finset.smul_sum]

/-- On the vector `∂/∂t` the differential is the derivative in the time. -/
theorem surfaceDeriv_single_zero :
    surfaceDeriv ζ p (Pi.single 0 1) = deriv (fun s => ζ s p.2) p.1 := by
  simp [surfaceDeriv, Fin.succ_ne_zero]

/-- On the frame vector `e_k` of the sphere the differential is the derivative along `e_k`. -/
theorem surfaceDeriv_single_succ (k : Fin 3) :
    surfaceDeriv ζ p (Pi.single k.succ 1) = frameDeriv k (ζ p.1) p.2 := by
  simp [surfaceDeriv, Pi.single_apply, (Fin.succ_ne_zero _).symm, Finset.sum_ite_eq']

/-- At the time zero the function `t + 1` has the derivative `1` along `∂/∂t`. -/
theorem surfaceDeriv_time :
    surfaceDeriv (fun s _ => (s : ℂ) + 1) (0, (1 : ℍ[ℝ])) (Pi.single 0 1) = 1 := by
  rw [surfaceDeriv_single_zero]
  exact ((hasDerivAt_id (0 : ℝ)).ofReal_comp.add_const 1).deriv

/-- At the point `(0, 1)` the function `z₁ z₂` has the derivative `1` along `e₂` and `i` along
`e₃`. -/
theorem surfaceDeriv_hopfFn :
    surfaceDeriv (fun _ => hopfFn) (0, (1 : ℍ[ℝ])) (Pi.single 2 1) = 1 ∧
      surfaceDeriv (fun _ => hopfFn) (0, (1 : ℍ[ℝ])) (Pi.single 3 1) = Complex.I := by
  have e1 : coordOne 1 = 1 := by rw [coordOne_apply]; rfl
  have e2 : coordTwo 1 = 0 := by rw [coordTwo_apply]; rfl
  refine ⟨?_, ?_⟩
  · rw [show (2 : Fin 4) = Fin.succ 1 from rfl, surfaceDeriv_single_succ, frameDeriv_hopfFn_one]
    simp [e1, e2]
  · rw [show (3 : Fin 4) = Fin.succ 2 from rfl, surfaceDeriv_single_succ, frameDeriv_hopfFn_two]
    simp [e1, e2]

end Deriv

/-! ### Surfaces -/

/-- The zero function is no defining function at a point of `ℝ × S³`: its differential is not
onto there. -/
theorem not_isSurfaceFunctionOn_zero (S U : Set (ℝ × ℍ[ℝ])) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hU : (t, x) ∈ U) : ¬IsSurfaceFunctionOn S U fun _ _ => 0 := fun h => by
  obtain ⟨w, hw⟩ := h.2.2.2 _ ⟨(h.2.2.1 t x hx hU).mp rfl, hU⟩ 1
  simp [surfaceDeriv, frameDeriv] at hw

/-- The empty set is a surface. -/
theorem isSurface_empty : IsSurface ∅ :=
  ⟨fun p hp => absurd hp (Set.notMem_empty p), fun _ _ _ =>
    ⟨Set.univ, fun _ _ => 1, trivial, isOpen_univ, contDiffOn_const,
      fun _ _ _ _ => iff_of_false one_ne_zero (Set.notMem_empty _), fun p hp => absurd hp.1
        (Set.notMem_empty p)⟩⟩

/-- A surface lies in `ℝ × S³`. -/
theorem norm_eq_one_of_isSurface {S : Set (ℝ × ℍ[ℝ])} (h : IsSurface S) {p : ℝ × ℍ[ℝ]}
    (hp : p ∈ S) : ‖p.2‖ = 1 :=
  h.1 p hp

/-- What fails: all of `ℝ × S³` is not a surface, since a function that vanishes near a point
has differential zero there. -/
theorem not_isSurface_sphereCylinder : ¬IsSurface {p : ℝ × ℍ[ℝ] | ‖p.2‖ = 1} := by
  rintro ⟨-, h⟩
  obtain ⟨U, ζ, hU, ho, -, hz, hsurj⟩ := h 0 1 norm_one
  obtain ⟨c, hc⟩ := hsurj _ ⟨norm_one (α := ℍ[ℝ]), hU⟩ 1
  have h0 : deriv (fun s => ζ s 1) (0 : ℝ) = 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (ho.mem_nhds hU)] with s hs using (hz s 1 norm_one hs).2 norm_one
  have hk : ∀ k, frameDeriv k (ζ 0) (1 : ℍ[ℝ]) = 0 := fun k => by
    have hn : ∀ s : ℝ, ‖(1 : ℍ[ℝ]) * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k)‖ = 1 :=
      fun s => by rw [norm_frameCurve, norm_one]
    have hc : ContinuousAt (fun s : ℝ =>
        ((0 : ℝ), (1 : ℍ[ℝ]) * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k))) 0 :=
      continuousAt_const.prodMk (hasDerivAt_frameCurve 1 (imUnit k)).continuousAt
    refine ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hc.preimage_mem_nhds (ho.mem_nhds (by rw [frameCurve_zero]; exact hU))]
      with s hs using (hz 0 _ (hn s) hs).2 (hn s)
  simp [surfaceDeriv, h0, hk] at hc

/-- The cylinder over the Hopf link of two great circles is a surface. -/
theorem isSurface_greatHopf : IsSurface greatHopf.linkCylinder :=
  ArcLink.isSurface_linkCylinder isDefiningFunction_hopfFn

/-! ### Sheets -/

/-- The half square lies to the right of its edge: it contains `(1/2, 0)` and not `(-1/2, 0)`. -/
theorem mem_halfSquare :
    ((1 / 2, 0) : ℝ × ℝ) ∈ halfSquare 1 ∧ ((-(1 / 2), 0) : ℝ × ℝ) ∉ halfSquare 1 := by
  refine ⟨⟨?_, by norm_num⟩, fun h => ?_⟩
  · rw [mem_ball_zero_iff, Prod.norm_def]
    norm_num
  · have := h.2
    norm_num at this

/-- A linear map of the plane into `ℝ × ℍ` with values in the line `ℝ × 0` is not injective. -/
theorem not_injective_of_snd_eq_zero {L : ℝ × ℝ →L[ℝ] ℝ × ℍ[ℝ]} (h : ∀ v, (L v).2 = 0) :
    ¬Function.Injective L := fun hL => by
  have hinj : Function.Injective ((LinearMap.fst ℝ ℝ ℍ[ℝ]).comp L.toLinearMap) := fun v w e =>
    hL (Prod.ext e ((h v).trans (h w).symm))
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- The cylinder over the arc of the Hopf link is a sheet for the cylinder over the link. -/
theorem isSheet_greatHopf : IsSheet greatHopf.linkCylinder greatHopf.arcCylinder :=
  greatHopf.isSheet_arcCylinder

/-- What fails: the line over a point is not a sheet, since it is no surface. -/
theorem not_isSheet_line : ¬IsSheet greatHopf.linkCylinder {p : ℝ × ℍ[ℝ] | p.2 = 1} := by
  rintro ⟨-, -, h⟩
  obtain ⟨φ, U, ε, hε, ho, hpU, hφ, hφ0, hinj, -, hcase⟩ := h ((0 : ℝ), (1 : ℍ[ℝ])) rfl
  have hmap : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), φ v ∈ U :=
    hφ.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds (hφ0 ▸ hpU))
  have hF : HasFDerivAt φ (fderiv ℝ φ 0) 0 := ((hφ.differentiable (by simp)) 0).hasFDerivAt
  rcases hcase with ⟨himg, -⟩ | ⟨himg, hedge, -⟩
  · have he : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), (φ v).2 = 1 := by
      filter_upwards [hmap, ball_mem_nhds _ hε] with v hv hb
      have hm : φ v ∈ φ '' ball 0 ε ∩ U := ⟨⟨v, hb, rfl⟩, hv⟩
      rw [← himg] at hm
      exact hm.1
    have h2 : HasFDerivAt (fun v => (φ v).2) (0 : ℝ × ℝ →L[ℝ] ℍ[ℝ]) 0 :=
      (hasFDerivAt_const (1 : ℍ[ℝ]) _).congr_of_eventuallyEq he
    have h3 := (hF.snd).unique h2
    have hz : ∀ v, (fderiv ℝ φ 0 v).2 = 0 := fun v => by
      simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℍ[ℝ] => L v) h3
    exact not_injective_of_snd_eq_zero hz hinj
  · -- a half square has only its edge on the surface, and the whole line lies on it
    have hcont : Continuous fun h : ℝ => ((h, 0) : ℝ × ℝ) := continuous_id.prodMk continuous_const
    obtain ⟨h, ⟨hb, hh'⟩, hh⟩ := (((hcont.tendsto' 0 0 rfl).eventually
      (((eventually_mem_set (s := ball (0 : ℝ × ℝ) ε)).2 (ball_mem_nhds _ hε)).and
        hmap)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioi 0) |>.exists
    have hpos : (0 : ℝ) < h := hh
    have hm : φ (h, 0) ∈ φ '' halfSquare ε ∩ U :=
      ⟨⟨(h, 0), ⟨hb, hpos.le⟩, rfl⟩, hh'⟩
    rw [← himg] at hm
    have hS : φ (h, 0) ∈ greatHopf.linkCylinder :=
      ⟨0, 0, (hm.1 : (φ (h, 0)).2 = 1).trans (by
        rw [greatHopf_link_apply, greatCircle_zero]
        ext <;> simp [toQuaternion])⟩
    exact hpos.ne' ((hedge (h, 0) ⟨hb, hpos.le⟩).1 hS)

/-- What fails: the cylinder over the arc is not a sheet for the empty surface, since the
boundary of a sheet lies on the surface. -/
theorem not_isSheet_empty_arcCylinder : ¬IsSheet ∅ greatHopf.arcCylinder := by
  rintro ⟨-, -, h⟩
  have hq : toQuaternion (greatArc 0) = 1 := by
    rw [toQuaternion_greatArc]
    ext <;> simp
  obtain ⟨φ, U, ε, hε, ho, hpU, hφ, hφ0, hinj, -, hcase⟩ :=
    h ((0 : ℝ), (1 : ℍ[ℝ])) ⟨0, by simp, by rw [greatHopf_arcCoe, hq]⟩
  rcases hcase with ⟨himg, -⟩ | ⟨-, hedge, -⟩
  · have hmem : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∃ s ∈ Set.Icc (0 : ℝ) 1,
        (φ v).2 = toQuaternion (greatArc s) := by
      filter_upwards [hφ.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds (hφ0 ▸ hpU)),
        ball_mem_nhds _ hε] with v hv hb
      have hm : φ v ∈ φ '' ball 0 ε ∩ U := ⟨⟨v, hb, rfl⟩, hv⟩
      rw [← himg] at hm
      obtain ⟨s, hs, hs'⟩ := hm.1
      exact ⟨s, hs, by simpa [greatHopf_arcCoe] using hs'⟩
    have hF : HasFDerivAt φ (fderiv ℝ φ 0) 0 := ((hφ.differentiable (by simp)) 0).hasFDerivAt
    have hd : ∀ (L : ℍ[ℝ] →L[ℝ] ℝ), IsLocalExtr (fun v => L (φ v).2) 0 →
        ∀ v, L (fderiv ℝ φ 0 v).2 = 0 := fun L hL v => by
      have h1 := hL.hasFDerivAt_eq_zero (L.hasFDerivAt.comp (0 : ℝ × ℝ) hF.snd)
      simpa using congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l v) h1
    have hbase : (φ 0).2 = 1 := by rw [hφ0]
    have h0 : ∀ v, (fderiv ℝ φ 0 v).2 = 0 := fun v => by
      set C : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.toContinuousLinearMap
      have hC : ∀ (q : ℍ[ℝ]) i, C q i = ![q.re, q.imI, q.imJ, q.imK] i := fun _ _ => rfl
      have hp : ∀ i, C (fderiv ℝ φ 0 v).2 i = 0 := fun i => by
        refine hd ((EuclideanSpace.proj i).comp C) ?_ v
        fin_cases i
        · refine Or.inr ?_
          filter_upwards [hmem] with u ⟨s, _, hs⟩
          show C (φ u).2 0 ≤ C (φ 0).2 0
          rw [hC, hC, hs, hbase, toQuaternion_greatArc]
          simp [Real.cos_le_one]
        · refine Or.inl ?_
          filter_upwards [hmem] with u ⟨s, _, hs⟩
          show C (φ 0).2 1 ≤ C (φ u).2 1
          rw [hC, hC, hs, hbase, toQuaternion_greatArc]
          simp
        · refine Or.inl ?_
          filter_upwards [hmem] with u ⟨s, hs01, hs⟩
          show C (φ 0).2 2 ≤ C (φ u).2 2
          rw [hC, hC, hs, hbase, toQuaternion_greatArc]
          simp only [Quaternion.imJ_one, Matrix.cons_val]
          refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;>
            nlinarith [Real.pi_pos, hs01.1, hs01.2]
        · refine Or.inl ?_
          filter_upwards [hmem] with u ⟨s, _, hs⟩
          show C (φ 0).2 3 ≤ C (φ u).2 3
          rw [hC, hC, hs, hbase, toQuaternion_greatArc]
          simp
      ext
      · exact hp 0
      · exact hp 1
      · exact hp 2
      · exact hp 3
    exact not_injective_of_snd_eq_zero h0 hinj
  · exact Set.notMem_empty _ ((hedge 0 ⟨mem_ball_self hε, le_refl (0 : ℝ)⟩).2 rfl)

/-- What fails: the surface is not a sheet for itself, since a sheet meets it only in its
boundary and in isolated points. -/
theorem not_isSheet_linkCylinder :
    ¬IsSheet greatHopf.linkCylinder greatHopf.linkCylinder := by
  rintro ⟨-, -, h⟩
  set q := toQuaternion (greatHopf.link 0 0)
  have hmemS : ∀ t : ℝ, (t, q) ∈ greatHopf.linkCylinder := fun _ => ⟨0, 0, rfl⟩
  obtain ⟨φ, U, ε, hε, ho, hpU, hφ, hφ0, -, -, hcase⟩ := h ((0 : ℝ), q) (hmemS 0)
  rcases hcase with ⟨-, hint⟩ | ⟨himg, hedge, -⟩
  · obtain ⟨t, ht, ht0⟩ := ((((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds).eventually (ho.mem_nhds hpU)).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ ({0}ᶜ : Set ℝ)) |>.exists
    have hm : (t, q) ∈ greatHopf.linkCylinder ∩ greatHopf.linkCylinder ∩ U :=
      ⟨⟨hmemS t, hmemS t⟩, ht⟩
    rw [(hint (hmemS 0)).1] at hm
    exact ht0 (congrArg Prod.fst hm)
  · have hcont : Continuous fun h : ℝ => φ (h, 0) :=
      hφ.continuous.comp (continuous_id.prodMk continuous_const)
    have hball : ∀ᶠ h in 𝓝 (0 : ℝ), ((h, 0) : ℝ × ℝ) ∈ ball 0 ε :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (ball_mem_nhds _ hε)
    have hU : ∀ᶠ h in 𝓝 (0 : ℝ), φ (h, 0) ∈ U :=
      hcont.continuousAt.preimage_mem_nhds (ho.mem_nhds (by rwa [Prod.mk_zero_zero, hφ0]))
    obtain ⟨h, ⟨hb, hh'⟩, hh⟩ := ((hball.and hU).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioi 0) |>.exists
    have hpos : (0 : ℝ) < h := hh
    have hm : φ (h, 0) ∈ φ '' halfSquare ε ∩ U :=
      ⟨⟨(h, 0), ⟨hb, hpos.le⟩, rfl⟩, hh'⟩
    rw [← himg] at hm
    exact hpos.ne' ((hedge (h, 0) ⟨hb, hpos.le⟩).1 hm.1)

/-- What fails: the open square `{(t, cos s + i sin s) : |t|, |s| < 1}` is not a sheet, since it is
not closed in `ℝ × S³`. -/
theorem not_isSheet_openSquare : ¬IsSheet ∅ ((fun v : ℝ × ℝ =>
    (v.1, Real.cos v.2 • (1 : ℍ[ℝ]) + Real.sin v.2 • imUnit 0)) '' ball 0 1) := by
  rintro ⟨h, -⟩
  have h1 := h.mem_of_tendsto (f := fun s : ℝ => ((s, 1) : ℝ × ℍ[ℝ])) (b := 𝓝[<] 1) (x := (1, 1))
    ((Continuous.prodMk_left (1 : ℍ[ℝ])).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  · obtain ⟨v, hv, e⟩ := h1
    have h2 := (norm_fst_le v).trans_lt (mem_ball_zero_iff.1 hv)
    rw [show v.1 = 1 from congrArg Prod.fst e, norm_one] at h2
    exact h2.false
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact ⟨(s, 0), by simp [Prod.norm_def, abs_of_pos hs.1, hs.2], by simp⟩

/-- **The tangent planes of a sheet.**  The velocities of all curves on a sheet through one of its
points lie in a plane. -/
theorem exists_tangentPlane {S R : Set (ℝ × ℍ[ℝ])} (h : IsSheet S R) {p : ℝ × ℍ[ℝ]} (hp : p ∈ R) :
    ∃ T : Submodule ℝ (ℝ × ℍ[ℝ]), Module.finrank ℝ T = 2 ∧
      ∀ (γ : ℝ → ℝ × ℍ[ℝ]) (w : ℝ × ℍ[ℝ]) (s₀ : ℝ), γ s₀ = p → (∀ s, γ s ∈ R) →
        HasDerivAt γ w s₀ → w ∈ T := by
  obtain ⟨φ, U, ε, hε, ho, hpU, hφ, hφ0, hinj, hInj, hcase⟩ := h.2.2 p hp
  have hRU : R ∩ U ⊆ φ '' closedBall 0 ε := by
    rcases hcase with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.trans_subset (Set.inter_subset_left.trans (Set.image_mono ball_subset_closedBall))
    · exact h.trans_subset (Set.inter_subset_left.trans
        (Set.image_mono (Set.inter_subset_left.trans ball_subset_closedBall)))
  have hF : HasFDerivAt φ (fderiv ℝ φ 0) 0 := (hφ.differentiable (by simp) 0).hasFDerivAt
  set L := fderiv ℝ φ 0
  refine ⟨LinearMap.range L.toLinearMap, (LinearMap.finrank_range_of_inj hinj).trans (by simp),
    fun γ w s₀ h0 hγ hd => ?_⟩
  -- the parameters of the points of the curve
  have h1 : ∀ᶠ s in 𝓝 s₀, ∃ v ∈ closedBall (0 : ℝ × ℝ) ε, φ v = γ s := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds (ho.mem_nhds (h0 ▸ hpU))] with s hs
    exact hRU ⟨hγ s, hs⟩
  obtain ⟨v, hv⟩ := h1.choice
  have hφv : ∀ᶠ s in 𝓝 s₀, φ (v s) = γ s := hv.mono fun s h => h.2
  have h2 : Tendsto v (𝓝 s₀) (𝓝 0) := by
    refine (isCompact_closedBall 0 ε).tendsto_nhds_of_unique_mapClusterPt
      (hv.mono fun s h => h.1) fun x hx hc => hInj hx (mem_closedBall_self hε.le) ?_
    have h3 : MapClusterPt (φ x) (𝓝 s₀) (φ ∘ v) := hc.continuousAt_comp hφ.continuous.continuousAt
    have h4 : Tendsto (φ ∘ v) (𝓝 s₀) (𝓝 (φ 0)) :=
      (tendsto_congr' hφv).2 (hφ0 ▸ h0 ▸ hd.continuousAt.tendsto)
    exact eq_of_nhds_neBot (h3.neBot.mono (inf_le_inf_left _ h4))
  -- the parameters move at most as fast as the points
  obtain ⟨K, -, hK⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hL : (fun x : ℝ × ℝ => x - 0) =O[𝓝 0] fun x => L (x - 0) :=
    .of_bound K (.of_forall fun x => L.bound_of_antilipschitz hK _)
  have h3 : (fun s => v s - 0) =O[𝓝 s₀] fun s => s - s₀ := by
    have h4 := hL.trans (hF.isLittleO.trans_isBigO hL).right_isBigO_add
    simp only [sub_add_cancel] at h4
    exact (h4.comp_tendsto h2).trans (hd.isBigO_sub.congr'
      (hφv.mono fun s h => by simp [h, h0, hφ0]) .rfl)
  have h4 : HasDerivAt (fun s => φ (v s) - φ 0 - L (v s - 0)) 0 s₀ := by
    have hv0 : v s₀ = 0 := hInj hv.self_of_nhds.1 (mem_closedBall_self hε.le)
      (hv.self_of_nhds.2.trans (h0.trans hφ0.symm))
    refine .of_isLittleO (((hF.isLittleO.comp_tendsto h2).trans_isBigO h3).congr_left fun s => ?_)
    simp [hv0]
  have h5 : HasDerivAt (fun s => L (v s)) w s₀ := by
    have h6 := ((hd.congr_of_eventuallyEq hφv).sub_const (φ 0)).fun_sub h4
    simpa using h6
  have h6 := range_deriv_subset_closure_span_image (fun s => L (v s)) dense_univ ⟨s₀, h5.deriv⟩
  have h7 := Submodule.closed_of_finiteDimensional (LinearMap.range L.toLinearMap)
  refine h7.closure_subset_iff.2 (Submodule.span_le.2 ?_) h6
  rintro _ ⟨s, -, rfl⟩
  exact ⟨v s, rfl⟩

/-- **Sheets do not cross themselves**: the cylinder over a figure eight is not one.  Through its
double line run two branches with different tangent planes. -/
theorem not_isSheet_figureEight : ¬IsSheet ∅ {p : ℝ × ℍ[ℝ] | ∃ s, p.2 = FigureEight.curve s} := by
  intro h
  have e0 : FigureEight.curve 0 = 1 := by ext <;> simp [FigureEight.curve]
  have e1 : FigureEight.curve Real.pi = 1 := by ext <;> simp [FigureEight.curve]
  obtain ⟨T, hT, hγ⟩ := exists_tangentPlane h (p := (0, 1)) ⟨0, e0.symm⟩
  have h0 : ((1, 0) : ℝ × ℍ[ℝ]) ∈ T := hγ (fun s => (s, 1)) _ 0 rfl (fun s => ⟨0, e0.symm⟩)
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have h1 (s : ℝ) (hs : FigureEight.curve s = 1) :
      ((0, FigureEight.velocity s) : ℝ × ℍ[ℝ]) ∈ T :=
    hγ (fun r => (0, FigureEight.curve r)) _ s (Prod.ext rfl hs) (fun r => ⟨r, rfl⟩)
      ((hasDerivAt_const _ _).prodMk (FigureEight.hasDerivAt_curve s))
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℍ[ℝ] := Fintype.linearCombination ℝ
    ![((1, 0) : ℝ × ℍ[ℝ]), (0, FigureEight.velocity 0), (0, FigureEight.velocity Real.pi)]
  have hf : LinearMap.range f ≤ T := by
    rw [Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    exacts [h0, h1 0 e0, h1 _ e1]
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun c hc => ?_
    have h2 := congrArg Prod.fst hc
    have h3 := congrArg (fun q : ℝ × ℍ[ℝ] => q.2.imI) hc
    have h4 := congrArg (fun q : ℝ × ℍ[ℝ] => q.2.imJ) hc
    simp [f, Fintype.linearCombination_apply, Fin.sum_univ_three, FigureEight.velocity] at h2 h3 h4
    change c 1 * 1 + c 2 * 1 = 0 at h3
    change c 1 * 1 + c 2 * -1 = 0 at h4
    ext k
    fin_cases k
    exacts [h2, (by linarith : c 1 = 0), (by linarith : c 2 = 0)]
  have h2 := (LinearMap.finrank_range_of_inj hi).symm.trans_le (Submodule.finrank_mono hf)
  simp [hT] at h2

/-! ### Orbifold metrics -/

/-- Away from the surface an orbifold metric is positive: the Gram matrix is that of a
Riemannian metric there. -/
theorem isOrbifoldMetricAlong_pos {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}
    (h : IsOrbifoldMetricAlong S G) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t, x) ∉ S)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) : 0 < ∑ μ, ∑ ν, G t x μ ν * c μ * c ν := by
  obtain ⟨U, ζ, Q, hU, hζ, -, -, h3, h4⟩ := h.2 t x hx
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = ζ t x :=
    ⟨_, Complex.cpow_nat_inv_pow (ζ t x) (by norm_num : (2 : ℕ) ≠ 0)⟩
  have hw0 : w ≠ 0 := fun h0 => hS ((hζ.2.2.1 t x hx hU).1 (by rw [← hw, h0]; simp))
  rw [h3 t x w ⟨hx, hU, hw⟩ hw0 c]
  refine h4 t x w ⟨hx, hU, hw⟩ c _ ?_ (Or.inl hc)
  field_simp

/-- The double cover is symmetric under the change of sheets `w ↦ -w`. -/
theorem neg_mem_doubleCover {U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {t : ℝ} {x : ℍ[ℝ]} {w : ℂ}
    (h : (t, x, w) ∈ doubleCover U ζ) : (t, x, -w) ∈ doubleCover U ζ :=
  ⟨h.1, h.2.1, by rw [neg_sq]; exact h.2.2⟩

/-- The product of the line and the cone metric of the Hopf link is an orbifold metric along
the cylinder over the link. -/
theorem isOrbifoldMetricAlong_greatHopf :
    IsOrbifoldMetricAlong greatHopf.linkCylinder fun _ x => productGram (coneMetric hopfFn x) :=
  HomologySanity.isOrbifoldMetric_coneMetric_hopfFn.cylinder

/-- An orbifold metric is unbounded near each point of the surface, in the slice of that point: in
the coordinates of the double cover the metric of cone angle `π` is the smooth one. -/
theorem frequently_lt_of_isOrbifoldMetricAlong {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}
    (h : IsOrbifoldMetricAlong S G) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hp : (t, x) ∈ S) (C : ℝ) :
    ∃ᶠ y in 𝓝 x, ‖y‖ = 1 ∧ (t, y) ∉ S ∧ ∃ μ, C < G t y μ μ := by
  rw [Filter.Frequently]
  intro hC
  push Not at hC
  obtain ⟨U, ζ, Q, hU, hζ, hQ, hhom, hgram, hpos⟩ := h.2 t x hx
  have hζ0 : ζ t x = 0 := (hζ.2.2.1 t x hx hU).2 hp
  -- a frame direction in which the defining function is not stationary
  obtain ⟨a, ha⟩ : ∃ a, frameDeriv a (ζ t) x ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨c, hc⟩ := hζ.2.2.2 _ ⟨hp, hU⟩ 1
    obtain ⟨c', hc'⟩ := hζ.2.2.2 _ ⟨hp, hU⟩ Complex.I
    simp only [surfaceDeriv, hall, smul_zero, Finset.sum_const_zero, add_zero,
      Complex.real_smul] at hc hc'
    have e1 := congrArg Complex.re hc
    have e2 := congrArg Complex.im hc
    have e3 := congrArg Complex.im hc'
    simp at e1 e2 e3
    rcases e2 with h0 | h0 <;> simp [h0] at e1 e3
  set γ : ℝ → ℍ[ℝ] := fun s => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a) with hγ
  have hγ1 : ∀ s, ‖γ s‖ = 1 := fun s => by rw [hγ, norm_frameCurve, hx]
  have hγ0 : γ 0 = x := frameCurve_zero x _
  have hγs : ContDiff ℝ ∞ γ :=
    contDiff_const.mul ((Real.contDiff_cos.smul contDiff_const).add
      (Real.contDiff_sin.smul contDiff_const))
  set φ : ℝ → ℂ := fun s => ζ t (γ s) with hφ
  set W : Set ℝ := {s | (t, γ s) ∈ U}
  have hW : IsOpen W := hζ.1.preimage (continuous_const.prodMk hγs.continuous)
  have h0W : (0 : ℝ) ∈ W := by
    show (t, γ 0) ∈ U
    rwa [hγ0]
  have hφs : ContDiffOn ℝ ∞ φ W := by
    refine (hζ.2.1.comp ((contDiff_const (c := t)).prodMk hγs).contDiffOn
      fun s hs => ?_).congr fun s _ => ?_
    · refine ⟨fun h0 => ?_, ?_⟩
      · have h1 := hγ1 s
        rw [show γ s = 0 from h0, norm_zero] at h1
        exact zero_ne_one h1
      · show (t, ‖γ s‖⁻¹ • γ s) ∈ U
        rw [hγ1 s, inv_one, one_smul]
        exact hs
    · simp [hφ, hγ1 s]
  have hderiv : ∀ s, frameDeriv a (ζ t) (γ s) = deriv φ s := fun s => by
    have h1 : (fun τ : ℝ => ζ t (γ s * (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit a))) =
        fun τ => φ (s + τ) := by
      funext τ
      simp only [hφ, hγ, frameCurve_mul]
    rw [frameDeriv, h1, deriv_comp_const_add, add_zero]
  have hφ0 : φ 0 = 0 := by simp only [hφ, hγ0, hζ0]
  have hφ' : deriv φ 0 ≠ 0 := by
    rw [← hderiv 0, hγ0]
    exact ha
  have hdc : ContinuousAt (deriv φ) 0 :=
    (hφs.continuousOn_deriv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds h0W)
  have hφd : HasDerivAt φ (deriv φ 0) 0 :=
    ((hφs.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)).hasDerivAt
  -- a square root of the function along the curve, and the scaled lifts of the frame vector
  set w : ℝ → ℂ := fun s => φ s ^ (((2 : ℕ) : ℂ)⁻¹)
  have hw2 : ∀ s, w s ^ 2 = φ s := fun s => Complex.cpow_nat_inv_pow _ two_ne_zero
  have hwn : ∀ s, ‖w s‖ = Real.sqrt ‖φ s‖ := fun s => by
    rw [← hw2 s, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  have hwt : Tendsto (fun s => ‖w s‖) (𝓝 0) (𝓝 0) := by
    have h2 := (Real.continuous_sqrt.continuousAt.comp hφd.continuousAt.norm).tendsto
    simp only [Function.comp_def, hφ0, norm_zero, Real.sqrt_zero] at h2
    simpa only [hwn] using h2
  set z : ℝ → ℂ := fun s => ‖w s‖ • (deriv φ s / (2 * w s)) with hz
  set U' : Ultrafilter ℝ := Ultrafilter.of (𝓝[≠] (0 : ℝ))
  have hU' : (U' : Filter ℝ) ≤ 𝓝[≠] (0 : ℝ) := Ultrafilter.of_le _
  have hU0 : (U' : Filter ℝ) ≤ 𝓝 0 := hU'.trans nhdsWithin_le_nhds
  have hgood : ∀ᶠ s in (U' : Filter ℝ), s ∈ W ∧ w s ≠ 0 := by
    filter_upwards [hU0 (hW.mem_nhds h0W), hU' (hφd.eventually_ne (c := 0) hφ')] with s hs hne
    exact ⟨hs, fun h0 => hne (by simp [← hw2 s, h0])⟩
  have hzn : ∀ᶠ s in (U' : Filter ℝ), ‖z s‖ = ‖deriv φ s‖ / 2 := by
    filter_upwards [hgood] with s hs
    have h1 : ‖w s‖ ≠ 0 := norm_ne_zero_iff.2 hs.2
    rw [hz, norm_smul, norm_norm, norm_div, norm_mul, Complex.norm_ofNat]
    field_simp
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : ℂ) (‖deriv φ 0‖ / 2 + 1)).ultrafilter_le_nhds
    (U'.map z) (le_principal_iff.2 ((hzn.and ((hdc.norm.tendsto.eventually
        (gt_mem_nhds (show ‖deriv φ 0‖ < ‖deriv φ 0‖ + 2 by linarith))).filter_mono hU0)).mono
      fun s hs => by
        rw [mem_closedBall_zero_iff, hs.1]
        linarith [hs.2]))
  have hz₀' : Tendsto z U' (𝓝 z₀) := hz₀
  have hz₀0 : z₀ ≠ 0 := fun h0 => by
    have h1 : ‖z₀‖ = ‖deriv φ 0‖ / 2 :=
      tendsto_nhds_unique (hz₀'.norm.congr' hzn)
        ((hdc.norm.tendsto.div_const 2).mono_left hU0)
    rw [h0, norm_zero] at h1
    exact hφ' (norm_eq_zero.1 (by linarith))
  set P : ℝ → (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) := fun s =>
    ((t, γ s, w s), ((0 : ℝ), ‖w s‖ • (γ s * imUnit a), z s))
  have hγt : Tendsto γ U' (𝓝 x) := by
    have := (hγs.continuous.tendsto 0).mono_left hU0
    rwa [hγ0] at this
  have hP : Tendsto P U' (𝓝 ((t, x, 0), ((0 : ℝ), (0 : ℍ[ℝ]), z₀))) := by
    have h2 : Tendsto w U' (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.2 hwt).mono_left hU0
    have h3 : Tendsto (fun s => ‖w s‖ • (γ s * imUnit a)) U' (𝓝 0) := by
      have := (hwt.mono_left hU0).smul (hγt.mul_const (imUnit a))
      rwa [zero_smul] at this
    exact (tendsto_const_nhds.prodMk_nhds (hγt.prodMk_nhds h2)).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (h3.prodMk_nhds hz₀'))
  have hval : ∀ᶠ s in (U' : Filter ℝ), Q (P s) ∈ Set.Icc 0 (‖w s‖ ^ 2 * |C|) := by
    filter_upwards [hgood, hγt.eventually hC] with s hs hCs
    have hS : (t, γ s) ∉ S := fun h0 =>
      hs.2 (pow_eq_zero_iff two_ne_zero |>.1 ((hw2 s).trans ((hζ.2.2.1 t _ (hγ1 s) hs.1).2 h0)))
    have h1 := hgram t (γ s) (w s) ⟨hγ1 s, hs.1, hw2 s⟩ hs.2 (Pi.single a.succ 1)
    have h3 := isOrbifoldMetricAlong_pos h (hγ1 s) hS (c := Pi.single a.succ 1) (by simp)
    have h4 : ∑ μ, ∑ ν, G t (γ s) μ ν * (Pi.single a.succ (1 : ℝ) : Fin 4 → ℝ) μ *
        (Pi.single a.succ (1 : ℝ) : Fin 4 → ℝ) ν = G t (γ s) a.succ a.succ := by
      simp [Pi.single_apply]
    rw [surfaceDeriv_single_succ, hderiv, h4] at h1
    rw [h4] at h3
    have h2 : P s = ((t, γ s, w s), ‖w s‖ • liftVector (γ s) (Pi.single a.succ 1)
        (deriv φ s / (2 * w s))) := by
      simp [P, liftVector, hz, Pi.single_apply, (Fin.succ_ne_zero _).symm, Finset.sum_ite_eq']
    rw [h2, hhom, ← h1]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left ((hCs (hγ1 s) hS a.succ).trans (le_abs_self C))
      (by positivity)⟩
  have hlim : Q ((t, x, 0), ((0 : ℝ), (0 : ℍ[ℝ]), z₀)) = 0 :=
    tendsto_nhds_unique ((hQ.continuous.tendsto _).comp hP) (squeeze_zero'
      (hval.mono fun _ hs => hs.1) (hval.mono fun _ hs => hs.2)
      (by simpa using ((hwt.pow 2).mono_left hU0).mul_const |C|))
  have hfin := hpos t x 0 ⟨hx, hU, by rw [hζ0]; simp⟩ 0 z₀ (by simp [surfaceDeriv]) (Or.inr hz₀0)
  simp [liftVector, hlim] at hfin

/-- What fails: the round product metric is not an orbifold metric along a surface that is not
empty. -/
theorem not_isOrbifoldMetricAlong_one {S : Set (ℝ × ℍ[ℝ])} {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hp : (t, x) ∈ S) : ¬IsOrbifoldMetricAlong S 1 := fun h => by
  obtain ⟨y, -, -, μ, hμ⟩ := (frequently_lt_of_isOrbifoldMetricAlong h hx hp 1).exists
  simp at hμ

/-! ### Model connections -/

/-- The holonomy sees the `dt` part of a connection: for `A = x₁ (i / 2) dt` around the loop
`τ ↦ (cos τ, cos τ + sin τ i)` the transport equation is `u' = sin²τ (i / 2) u`, and the
holonomy is `exp(π i / 2) = i`. -/
theorem holonomyCylinder_dt :
    holonomyCylinder (fun _ => ((fun x => (x.imI / 2) • imUnit 0), (0 : Form)))
      (fun τ => (Real.cos τ, Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0)) = imUnit 0 := by
  set A : PairPath := fun _ => ((fun x => (x.imI / 2) • imUnit 0), (0 : Form))
  set γ : ℝ → ℝ × ℍ[ℝ] :=
    fun τ => (Real.cos τ, Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0)
  have hα : ∀ τ, alongCurveCylinder A γ τ = (-(Real.sin τ ^ 2 / 2)) • imUnit 0 := fun τ => by
    have hI : (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0).imI = Real.sin τ := by
      simp [show (imUnit 0).imI = 1 from rfl]
    simp only [alongCurveCylinder, A, γ, alongCurve_zero, add_zero, Real.deriv_cos, hI, smul_smul]
    congr 1
    ring
  set u : ℝ → ℍ[ℝ] := fun τ => Real.cos ((τ - Real.sin τ * Real.cos τ) / 4) • (1 : ℍ[ℝ]) +
    Real.sin ((τ - Real.sin τ * Real.cos τ) / 4) • imUnit 0
  have hu : IsTransportCylinder A γ (2 * Real.pi) u := by
    refine ⟨by simp [u], fun τ _ => ?_⟩
    have hψ : HasDerivAt (fun τ => (τ - Real.sin τ * Real.cos τ) / 4) (Real.sin τ ^ 2 / 2) τ := by
      refine (((hasDerivAt_id τ).sub ((Real.hasDerivAt_sin τ).mul
        (Real.hasDerivAt_cos τ))).div_const 4).congr_deriv ?_
      linear_combination (-(1 / 4) : ℝ) * Real.sin_sq_add_cos_sq τ
    refine (((hasDerivAt_cos_add_sin (imUnit 0) _).scomp τ hψ).congr_deriv ?_).hasDerivWithinAt
    rw [hα]
    simp only [u, neg_smul, neg_neg, smul_add, mul_add, smul_mul_smul_comm, mul_one,
      imUnit_mul_self]
    module
  have huniq : ∀ v, IsTransportCylinder A γ (2 * Real.pi) v →
      v (2 * Real.pi) = u (2 * Real.pi) := fun v hv =>
    eqOn_of_hasDerivWithinAt_neg_mul (α := alongCurveCylinder A γ) (K := 1)
      (fun τ _ => by
        rw [hα, norm_smul, norm_imUnit, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg
          (by positivity)]
        linarith [Real.sin_sq_le_one τ])
      hv.2 hu.2 (hv.1.trans hu.1.symm) ⟨by positivity, le_rfl⟩
  have hend : u (2 * Real.pi) = imUnit 0 := by
    have e : (2 * Real.pi - Real.sin (2 * Real.pi) * Real.cos (2 * Real.pi)) / 4 = Real.pi / 2 := by
      rw [Real.sin_two_pi]
      ring
    simp only [u, e]
    simp
  have h : ∃! v, ∃ u', IsTransportCylinder A γ (2 * Real.pi) u' ∧ u' (2 * Real.pi) = v :=
    ⟨_, ⟨u, hu, rfl⟩, fun v ⟨u', hu', e⟩ => e ▸ huniq u' hu'⟩
  rw [holonomyCylinder, dif_pos h, ← hend]
  exact h.unique h.choose_spec.1 ⟨u, hu, rfl⟩

/-- Along the curve `τ ↦ (τ + 1, 1)` the value of `i dt` is `i`. -/
theorem alongCurveCylinder_time :
    alongCurveCylinder (fun _ => ((fun _ => imUnit 0), (0 : Form)))
      (fun τ => (τ + 1, (1 : ℍ[ℝ]))) 0 = imUnit 0 := by
  simp [alongCurveCylinder, alongCurve_zero]

/-- The holonomy sees the interval `[0, 2π]` only: along a curve whose time is `τ / 4` except
for a jump at the single instant `5π / 2` the connection `i dt` has holonomy `exp(-π i / 2) = -i`,
although the equation of transport has no solution up to that instant. -/
theorem holonomyCylinder_interval :
    holonomyCylinder (fun _ => ((fun _ => imUnit 0), (0 : Form)))
      (fun τ => (if τ = 5 * Real.pi / 2 then 0 else τ / 4, (1 : ℍ[ℝ]))) = -imUnit 0 := by
  set A : PairPath := fun _ => ((fun _ => imUnit 0), (0 : Form))
  set γ : ℝ → ℝ × ℍ[ℝ] := fun τ => (if τ = 5 * Real.pi / 2 then 0 else τ / 4, (1 : ℍ[ℝ]))
  have hα : ∀ τ ∈ Set.Icc 0 (2 * Real.pi),
      alongCurveCylinder A γ τ = (1 / 4 : ℝ) • imUnit 0 := fun τ hτ => by
    have hd : deriv (fun s => (γ s).1) τ = 1 / 4 := by
      refine (((hasDerivAt_id τ).div_const 4).congr_of_eventuallyEq ?_).deriv
      filter_upwards [eventually_ne_nhds (show τ ≠ 5 * Real.pi / 2 by
        have := hτ.2; intro e; linarith [Real.pi_pos])] with s hs
      simp [γ, hs]
    rw [alongCurveCylinder, hd]
    simp [A, alongCurve_zero]
  have h2π : (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  set u : ℝ → ℍ[ℝ] := fun τ =>
    Real.cos (1 / 4 * τ) • (1 : ℍ[ℝ]) - Real.sin (1 / 4 * τ) • imUnit 0
  have hu : IsTransportCylinder A γ (2 * Real.pi) u := by
    refine ⟨by simp [u], fun τ hτ => ?_⟩
    rw [hα τ hτ]
    exact (hasDerivAt_cos_sub_sin (imUnit_mul_self 0) (1 / 4) τ).hasDerivWithinAt
  have hend : u (2 * Real.pi) = -imUnit 0 := by
    simp only [u, show (1 / 4 : ℝ) * (2 * Real.pi) = Real.pi / 2 by ring]
    simp
  have h : ∃! v, ∃ u', IsTransportCylinder A γ (2 * Real.pi) u' ∧ u' (2 * Real.pi) = v :=
    ⟨_, ⟨u, hu, rfl⟩, fun v ⟨u', hu', e⟩ => e ▸
      eqOn_of_hasDerivWithinAt_neg_mul (α := alongCurveCylinder A γ) (K := 1 / 4)
        (fun τ hτ => by
          rw [hα τ (Set.Ico_subset_Icc_self hτ), norm_smul, norm_imUnit]
          norm_num)
        hu'.2 hu.2 (hu'.1.trans hu.1.symm) h2π⟩
  rw [holonomyCylinder, dif_pos h, ← hend]
  exact h.unique h.choose_spec.1 ⟨u, hu, rfl⟩

/-- Only `ℝ × S³` matters: the trivial connection is a model connection for a sheet that lies
off it. -/
theorem isSingularModelAlong_off_sphere :
    IsSingularModelAlong ∅ {((0 : ℝ), (2 : ℍ[ℝ]))} fun _ => ((0 : ℍ[ℝ] → ℍ[ℝ]), (0 : Form)) := by
  refine ⟨⟨(contDiffOn_const (c := (0 : ℍ[ℝ]))).congr fun q _ => by simp [restrict],
    fun a => (contDiffOn_const (c := (0 : ℍ[ℝ]))).congr fun q _ => by simp [restrict],
    fun t x => ⟨by simp [restrict], fun _ => by simp [restrict],
      fun a => ⟨by simp [restrict], fun _ => by simp [restrict]⟩⟩⟩,
    fun p _ => ⟨Set.univ, fun _ _ => imUnit 0, 0, 0, isOpen_univ, trivial, contDiffOn_const,
      fun k => ⟨contDiffOn_const, contDiffOn_const⟩, fun t x _ _ =>
        ⟨re_imUnit 0, norm_imUnit 0, fun k =>
          ⟨by simp [curvatureElectric, covDeriv, frameDeriv, Ring.lie_def],
            by simpa using curvatureForm_zero k x⟩, fun ⟨k, hk⟩ => by simp at hk⟩⟩,
    fun δ _ hd => ⟨fun h => absurd h (Set.notMem_empty _), fun h _ _ => ?_⟩⟩
  have h1 := (hd 0 (by simp)).1
  rw [Set.mem_singleton_iff.1 h] at h1
  have h2 : ‖(2 : ℍ[ℝ])‖ = 2 := by
    rw [show (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) by ext <;> rfl, Quaternion.norm_coe]
    norm_num
  linarith

/-- What fails: the trivial connection is not a model connection for the cylinder over the two
circles as a closed sheet without surface: around it the holonomy has to be `-1`. -/
theorem not_isSingularModelAlong_circles :
    ¬IsSingularModelAlong ∅ greatHopf.linkCylinder
      fun _ => ((0 : ℍ[ℝ] → ℍ[ℝ]), (0 : Form)) := by
  rintro ⟨-, -, h⟩
  have h0 : (((0 : ℝ), linkDisc 1 0) : ℝ × ℍ[ℝ]) ∈ greatHopf.linkCylinder :=
    ⟨0, Real.pi / 2, linkDisc_zero 1⟩
  have hlim := (h (fun y => ((0 : ℝ), linkDisc 1 y))
    (contDiff_const.prodMk (contDiff_stereoDisc _ _ _ _))
    (fun y hy => ⟨norm_linkDisc _ y, fun hy0 hm =>
      linkDisc_notMem_singularSet one_pos le_rfl hy hy0 (Or.inl
        (hm.resolve_left (Set.notMem_empty _)))⟩)).2 h0 (Set.notMem_empty _)
    (fun φ hφ hφ0 hR hinj => ?_)
  · simp only [holonomyCylinder_const, holonomyAround_zero_form] at hlim
    have h3 := congrArg (fun q : ℍ[ℝ] => q.re) (tendsto_nhds_unique hlim tendsto_const_nhds)
    norm_num at h3
  · -- near the centre the circles are the first circle, orthogonal to the disc
    have hF : HasFDerivAt φ (fderiv ℝ φ 0) 0 := ((hφ.differentiable (by simp)) 0).hasFDerivAt
    set C : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.toContinuousLinearMap
    have hC : ∀ (q : ℍ[ℝ]) i, C q i = ![q.re, q.imI, q.imJ, q.imK] i := fun _ _ => rfl
    have hne : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), C (φ v).2 1 ≠ 0 := by
      refine ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp
        (C.continuous.comp (continuous_snd.comp hφ.continuous))).continuousAt.eventually_ne ?_
      show C (φ 0).2 1 ≠ 0
      rw [hC, show (φ 0).2 = imUnit 0 by rw [hφ0]; simp [linkDisc]]
      simp [show (imUnit 0).imI = 1 from rfl]
    have hz : ∀ i : Fin 4, (∀ s, C (toQuaternion (greatCircle 0 s)) i = 0) →
        ∀ v, C (fderiv ℝ φ 0 v).2 i = 0 := fun i hi v => by
      have he : (fun v => C (φ v).2 i) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [hR, hne] with v ⟨j, s, hs⟩ hv
        rw [greatHopf_link_apply] at hs
        fin_cases j
        · rw [hs]
          exact hi s
        · exact absurd (by rw [hs, hC]; simp [greatCircle_one, toQuaternion]) hv
      have h1 := ((((EuclideanSpace.proj (𝕜 := ℝ) i).comp C).hasFDerivAt).comp (0 : ℝ × ℝ)
        hF.snd).unique ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq he)
      simpa using congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l v) h1
    have hJ : ∀ v, (fderiv ℝ φ 0 v).2.imJ = 0 := fun v => by
      simpa [hC] using hz 2 (fun s => by rw [hC, greatCircle_zero]; rfl) v
    have hK : ∀ v, (fderiv ℝ φ 0 v).2.imK = 0 := fun v => by
      simpa [hC] using hz 3 (fun s => by rw [hC, greatCircle_zero]; rfl) v
    rintro ⟨y, v⟩ ⟨y', v'⟩ e
    have hdisc : ∀ y, fderiv ℝ (fun y => ((0 : ℝ), linkDisc 1 y)) 0 y =
        (0, y 0 • imUnit 1 + y 1 • imUnit 2) := fun y => by
      have hd : DifferentiableAt ℝ (linkDisc 1) 0 :=
        (contDiff_stereoDisc _ _ _ _).differentiable (by simp) 0
      rw [(hasFDerivAt_const (0 : ℝ) _).prodMk hd.hasFDerivAt |>.fderiv]
      refine Prod.ext rfl ?_
      show fderiv ℝ (linkDisc 1) 0 y = _
      rw [linkDisc, fderiv_stereoDisc_zero]
      simp
    simp only [hdisc] at e
    have e0 : y 0 = y' 0 := by
      have := congrArg (fun q : ℝ × ℍ[ℝ] => q.2.imJ) e
      simpa [hJ, show (imUnit 1).imJ = 1 from rfl, show (imUnit 2).imJ = 0 from rfl] using this
    have e1 : y 1 = y' 1 := by
      have := congrArg (fun q : ℝ × ℍ[ℝ] => q.2.imK) e
      simpa [hK, show (imUnit 1).imK = 0 from rfl, show (imUnit 2).imK = 1 from rfl] using this
    obtain rfl : y = y' := by
      ext i
      fin_cases i
      · exact e0
      · exact e1
    exact Prod.ext rfl (hinj (add_left_cancel e))

/-- The model connection of auxiliary data, constant in the time, is a model connection along
the two cylinders. -/
theorem isSingularModelAlong_cylinder {M : Form} (a : AuxData Γ M) {ζ : ℍ[ℝ] → ℂ}
    (hζ : IsDefiningFunction Γ ζ) :
    IsSingularModelAlong Γ.linkCylinder Γ.arcCylinder fun _ => ((0 : ℍ[ℝ] → ℍ[ℝ]), M) :=
  (HomologySanity.isSingularModel_model a).cylinder hζ

/-- What fails: the trivial connection is not a model connection along the cylinders of the Hopf
link, since its holonomy around the sheet is `1` and not `-1`. -/
theorem not_isSingularModelAlong_zero :
    ¬IsSingularModelAlong greatHopf.linkCylinder greatHopf.arcCylinder
      fun _ => ((0 : ℍ[ℝ] → ℍ[ℝ]), (0 : Form)) := by
  rintro ⟨-, -, h⟩
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (((0 : ℝ), arcDisc (1 / 2) 1 0) : ℝ × ℍ[ℝ]) ∈ greatHopf.arcCylinder :=
    ⟨1 / 2, Set.Ioo_subset_Icc_self hs, arcDisc_zero _ _⟩
  have h1 : (((0 : ℝ), arcDisc (1 / 2) 1 0) : ℝ × ℍ[ℝ]) ∉ greatHopf.linkCylinder := by
    rintro ⟨i, θ, e⟩
    simp only [arcDisc_zero] at e
    rw [toQuaternion_eq_symm, toQuaternion_eq_symm] at e
    exact greatHopf.arcCoe_ne_link hs i θ
      (Quaternion.linearIsometryEquivTuple.symm.injective e)
  have hlim := (h (fun y => ((0 : ℝ), arcDisc (1 / 2) 1 y))
    (contDiff_const.prodMk (contDiff_stereoDisc _ _ _ _))
    (fun y hy => ⟨norm_arcDisc _ _ y, fun hy0 hm =>
      arcDisc_notMem_singularSet hs one_pos le_rfl hy hy0
        ((ArcLink.mem_cylinders_iff greatHopf _).1 hm)⟩)).2 h0 h1 (fun φ hφ hφ0 hR hinj => ?_)
  · simp only [holonomyCylinder_const, holonomyAround_zero_form] at hlim
    have h2 := tendsto_nhds_unique hlim tendsto_const_nhds
    have h3 := congrArg (fun q : ℍ[ℝ] => q.re) h2
    norm_num at h3
  · -- a surface in the sheet through the centre of the disc is orthogonal to the disc
    have hF : HasFDerivAt φ (fderiv ℝ φ 0) 0 := ((hφ.differentiable (by simp)) 0).hasFDerivAt
    set C : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.toContinuousLinearMap
    have hC : ∀ (q : ℍ[ℝ]) i, C q i = ![q.re, q.imI, q.imJ, q.imK] i := fun _ _ => rfl
    have hz : ∀ i : Fin 4, (∀ s, C (toQuaternion (greatArc s)) i = 0) →
        ∀ v, C (fderiv ℝ φ 0 v).2 i = 0 := fun i hi v => by
      have he : (fun v => C (φ v).2 i) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [hR] with v ⟨s, _, hs'⟩
        rw [hs']
        exact hi s
      have h1 := ((((EuclideanSpace.proj (𝕜 := ℝ) i).comp C).hasFDerivAt).comp (0 : ℝ × ℝ)
        hF.snd).unique ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq he)
      simpa using congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l v) h1
    have hI : ∀ v, (fderiv ℝ φ 0 v).2.imI = 0 := fun v => by
      simpa [hC] using hz 1 (fun s => by rw [hC, toQuaternion_greatArc]; rfl) v
    have hK : ∀ v, (fderiv ℝ φ 0 v).2.imK = 0 := fun v => by
      simpa [hC] using hz 3 (fun s => by rw [hC, toQuaternion_greatArc]; rfl) v
    rintro ⟨y, v⟩ ⟨y', v'⟩ e
    have hdisc : ∀ y, fderiv ℝ (fun y => ((0 : ℝ), arcDisc (1 / 2) 1 y)) 0 y =
        (0, y 0 • imUnit 0 + y 1 • imUnit 2) := fun y => by
      have hd : DifferentiableAt ℝ (arcDisc (1 / 2) 1) 0 :=
        (contDiff_stereoDisc _ _ _ _).differentiable (by simp) 0
      rw [(hasFDerivAt_const (0 : ℝ) _).prodMk hd.hasFDerivAt |>.fderiv]
      refine Prod.ext rfl ?_
      show fderiv ℝ (arcDisc (1 / 2) 1) 0 y = _
      rw [arcDisc, fderiv_stereoDisc_zero]
      simp
    simp only [hdisc] at e
    have e0 : y 0 = y' 0 := by
      have := congrArg (fun q : ℝ × ℍ[ℝ] => q.2.imI) e
      simpa [hI, show (imUnit 0).imI = 1 from rfl, show (imUnit 2).imI = 0 from rfl] using this
    have e1 : y 1 = y' 1 := by
      have := congrArg (fun q : ℝ × ℍ[ℝ] => q.2.imK) e
      simpa [hK, show (imUnit 0).imK = 0 from rfl, show (imUnit 2).imK = 1 from rfl] using this
    obtain rfl : y = y' := by
      ext i
      fin_cases i
      · exact e0
      · exact e1
    exact Prod.ext rfl (hinj (add_left_cancel e))

/-- Near the surface and the sheet the curvature of a model connection is abelian: at each point
the components of its electric and of its magnetic part commute with each other. -/
theorem commute_curvature_of_isSingularModelAlong {S R : Set (ℝ × ℍ[ℝ])} {A : PairPath}
    (hA : IsSingularModelAlong S R A) {p : ℝ × ℍ[ℝ]} (hp : p ∈ S ∪ R) :
    ∀ᶠ q in 𝓝 p, q.2 ∈ sliceComplement S R q.1 → ∀ k l,
      Commute (curvatureForm (A q.1).2 k q.2) (curvatureForm (A q.1).2 l q.2) ∧
        Commute (curvatureElectric A q.1 k q.2) (curvatureElectric A q.1 l q.2) ∧
          Commute (curvatureElectric A q.1 k q.2) (curvatureForm (A q.1).2 l q.2) := by
  obtain ⟨U, n, E, β, hU, hpU, -, -, h⟩ := hA.2.1 p hp
  filter_upwards [hU.mem_nhds hpU] with q hq hx k l
  have hF := (h q.1 q.2 hx hq).2.2.1
  have hn : ∀ a b : ℝ, Commute (a • n q.1 q.2) (b • n q.1 q.2) := fun a b =>
    ((Commute.refl _).smul_left a).smul_right b
  rw [(hF k).1, (hF k).2, (hF l).1, (hF l).2]
  exact ⟨hn _ _, hn _ _, hn _ _⟩

/-- What fails: the connection `|t| i dt` is no model connection, even for the empty surface and
the empty sheet, since it is not smooth at the time `0`. -/
theorem not_isSingularModelAlong_abs :
    ¬IsSingularModelAlong ∅ ∅ fun t => (fun _ => |t| • imUnit 0, (0 : Form)) := by
  rintro ⟨⟨h, -⟩, -⟩
  have hm : ∀ t : ℝ, (1 : ℍ[ℝ]) ∈ sliceComplement ∅ ∅ t := fun t => ⟨norm_one, id, id⟩
  have h1 := h.comp (contDiff_id.prodMk contDiff_const).contDiffOn (s := Set.univ)
    (g := _) (f := fun t : ℝ => ((t, 1) : ℝ × ℍ[ℝ])) fun t _ => by simpa using hm t
  have h2 : ContDiff ℝ ∞ fun t : ℝ => |t| • imUnit 0 := contDiffOn_univ.1 <| h1.congr fun t _ => by
    simp [restrict, hm]
  refine not_differentiableAt_abs_zero ?_
  have h3 := (h2.inner ℝ (contDiff_const (c := imUnit 0))).differentiable (by simp) 0
  simpa only [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_imUnit, one_pow, mul_one]
    using h3

/-- The curvature of a model connection extends continuously to the surface and the sheet up to
its direction: the lengths of its components have limits there. -/
theorem exists_tendsto_curvature_of_isSingularModelAlong {S R : Set (ℝ × ℍ[ℝ])} {A : PairPath}
    (hA : IsSingularModelAlong S R A) {p : ℝ × ℍ[ℝ]} (hp : p ∈ S ∪ R) (hp1 : ‖p.2‖ = 1)
    (k : Fin 3) :
    ∃ l m, Tendsto (fun q : ℝ × ℍ[ℝ] =>
        (‖curvatureElectric A q.1 k q.2‖, ‖curvatureForm (A q.1).2 k q.2‖))
      (𝓝[{q | q.2 ∈ sliceComplement S R q.1}] p) (𝓝 (l, m)) := by
  obtain ⟨U, n, E, β, hU, hpU, -, hsm, h⟩ := hA.2.1 p hp
  refine ⟨|E k p.1 p.2|, |β k p.1 p.2|, ?_⟩
  have hc : ∀ f : ℝ → ℍ[ℝ] → ℝ, ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2))
      (overCylinder U) → Tendsto (fun q : ℝ × ℍ[ℝ] => |f q.1 q.2|)
        (𝓝[{q | q.2 ∈ sliceComplement S R q.1}] p) (𝓝 |f p.1 p.2|) := fun f hf => by
    have h1 := (hf.continuousOn.continuousAt ((isOpen_overCylinder hU).mem_nhds
      ⟨norm_ne_zero_iff.1 (hp1.trans_ne one_ne_zero), by
        rwa [toCylinder_of_norm_eq_one hp1]⟩)).abs.tendsto
    simp only [hp1, inv_one, one_smul] at h1
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [hq.1, inv_one, one_smul]
  refine ((hc _ (hsm k).1).prodMk_nhds (hc _ (hsm k).2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hpU)] with q hq hqU
  obtain ⟨-, hn, hF, -⟩ := h q.1 q.2 hq hqU
  rw [(hF k).1, (hF k).2, norm_smul, norm_smul, hn, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- A model connection is reducible near the surface and the sheet, where it is curved: along each
tangent vector `w` the covariant derivative of a component of the curvature commutes with this
component. -/
theorem commute_surfaceDeriv_of_isSingularModelAlong {S R : Set (ℝ × ℍ[ℝ])} {A : PairPath}
    (hA : IsSingularModelAlong S R A) (hS : IsClosed S) (hR : IsClosed R) {p : ℝ × ℍ[ℝ]}
    (hp : p ∈ S ∪ R) :
    ∀ᶠ q in 𝓝 p, q.2 ∈ sliceComplement S R q.1 → ∀ (k : Fin 3) (w : Fin 4 → ℝ),
      ∀ F ∈ ({fun t => curvatureElectric A t k, fun t => curvatureForm (A t).2 k} :
        Set (ℝ → ℍ[ℝ] → ℍ[ℝ])), Commute (F q.1 q.2) (surfaceDeriv F q w +
          ⁅w 0 • (A q.1).1 q.2 + ∑ j, w j.succ • (A q.1).2 j q.2, F q.1 q.2⁆) := by
  obtain ⟨U, n, E, β, hU, hpU, hn, hsm, h⟩ := hA.2.1 p hp
  have hV : IsOpen (overCylinder (U ∩ (Sᶜ ∩ Rᶜ))) :=
    isOpen_overCylinder (hU.inter (hS.isOpen_compl.inter hR.isOpen_compl))
  filter_upwards [hU.mem_nhds hpU] with q hq hx k w
  have hq1 : ‖q.2‖ = 1 := hx.1
  have hqV : overCylinder (U ∩ (Sᶜ ∩ Rᶜ)) ∈ 𝓝 q := hV.mem_nhds
    ⟨norm_ne_zero_iff.1 (hq1.trans_ne one_ne_zero), by
      rw [toCylinder_of_norm_eq_one hq1]; exact ⟨hq, hx.2⟩⟩
  have hmem : ∀ r ∈ overCylinder (U ∩ (Sᶜ ∩ Rᶜ)), ‖r.2‖⁻¹ • r.2 ∈ sliceComplement S R r.1 :=
    fun r hr => ⟨norm_toCylinder hr.1, hr.2.2⟩
  have hnq : DifferentiableAt ℝ (fun r : ℝ × ℍ[ℝ] => n r.1 (‖r.2‖⁻¹ • r.2)) q :=
    ((hn.mono fun r hr => ⟨hr.2.1, hmem r hr⟩).contDiffAt hqV).differentiableAt (by simp)
  obtain ⟨-, -, hF, hpar⟩ := h q.1 q.2 hx hq
  have key : ∀ (F : ℝ → ℍ[ℝ] → ℍ[ℝ]) (f : ℝ → ℍ[ℝ] → ℝ),
      ContDiffOn ℝ ∞ (fun r : ℝ × ℍ[ℝ] => f r.1 (‖r.2‖⁻¹ • r.2)) (overCylinder U) →
      (∀ t, ∀ x ∈ sliceComplement S R t, (t, x) ∈ U → F t x = f t x • n t x) →
      (f q.1 q.2 ≠ 0 → deriv (fun s => n s q.2) q.1 + ⁅(A q.1).1 q.2, n q.1 q.2⁆ = 0 ∧
        ∀ j, covDeriv (A q.1).2 (n q.1) j q.2 = 0) →
      Commute (F q.1 q.2) (surfaceDeriv F q w +
        ⁅w 0 • (A q.1).1 q.2 + ∑ j, w j.succ • (A q.1).2 j q.2, F q.1 q.2⁆) := by
    intro F f hf hFf h0
    have hfq : DifferentiableAt ℝ (fun r : ℝ × ℍ[ℝ] => f r.1 (‖r.2‖⁻¹ • r.2)) q :=
      (hf.contDiffAt (Filter.mem_of_superset hqV fun r hr => ⟨hr.1, hr.2.1⟩)).differentiableAt
        (by simp)
    have he : (fun r : ℝ × ℍ[ℝ] => F r.1 (‖r.2‖⁻¹ • r.2)) =ᶠ[𝓝 q]
        fun r => f r.1 (‖r.2‖⁻¹ • r.2) • n r.1 (‖r.2‖⁻¹ • r.2) := by
      filter_upwards [hqV] with r hr using hFf _ _ (hmem r hr) hr.2.1
    by_cases hf0 : f q.1 q.2 = 0
    · rw [hFf _ _ hx hq, hf0, zero_smul]
      exact Commute.zero_left _
    obtain ⟨h1, h2⟩ := h0 hf0
    have h3 : surfaceDeriv n q w +
        ⁅w 0 • (A q.1).1 q.2 + ∑ j, w j.succ • (A q.1).2 j q.2, n q.1 q.2⁆ = 0 := by
      have e : surfaceDeriv n q w +
          ⁅w 0 • (A q.1).1 q.2 + ∑ j, w j.succ • (A q.1).2 j q.2, n q.1 q.2⁆ =
          w 0 • (deriv (fun s => n s q.2) q.1 + ⁅(A q.1).1 q.2, n q.1 q.2⁆) +
            ∑ j : Fin 3, w j.succ • covDeriv (A q.1).2 (n q.1) j q.2 := by
        simp only [surfaceDeriv, covDeriv, Ring.lie_def, smul_add, smul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
          mul_smul_comm]
        abel
      rw [e, h1, smul_zero, zero_add]
      exact Finset.sum_eq_zero fun j _ => by rw [h2 j, smul_zero]
    have h4 : surfaceDeriv F q w = f q.1 q.2 • surfaceDeriv n q w +
        surfaceDeriv f q w • n q.1 q.2 := by
      rw [surfaceDeriv_eq_fderiv hq1 ((hfq.smul hnq).congr_of_eventuallyEq he),
        surfaceDeriv_eq_fderiv hq1 hnq, surfaceDeriv_eq_fderiv hq1 hfq, he.fderiv_eq,
        fderiv_fun_smul hfq hnq]
      simp [hq1]
    have h5 : surfaceDeriv F q w +
        ⁅w 0 • (A q.1).1 q.2 + ∑ j, w j.succ • (A q.1).2 j q.2, F q.1 q.2⁆ =
        surfaceDeriv f q w • n q.1 q.2 := by
      rw [h4, hFf _ _ hx hq, Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub,
        ← Ring.lie_def, add_right_comm, ← smul_add, h3, smul_zero, zero_add]
    rw [h5, hFf _ _ hx hq]
    exact ((Commute.refl _).smul_left _).smul_right _
  rintro F (rfl | rfl)
  · exact key _ (E k) (hsm k).1 (fun t x hx' hU' => ((h t x hx' hU').2.2.1 k).1)
      fun h0 => hpar ⟨k, Or.inl h0⟩
  · exact key _ (β k) (hsm k).2 (fun t x hx' hU' => ((h t x hx' hU').2.2.1 k).2)
      fun h0 => hpar ⟨k, Or.inr h0⟩

/-! ### Data on a cobordism -/

section Data

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
  {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} (c : CobordismData S a₁ a₀)

include c

/-- On the incoming end the sheet is the cylinder over the first arc. -/
theorem sheet_iff_of_nonpos {t : ℝ} (ht : t ≤ 0) {x : ℍ[ℝ]} :
    (t, x) ∈ c.sheet ↔ ∃ s ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ₁.arcCoe s) :=
  Set.ext_iff.1 (c.sheet_ends.1 t ht) x

/-- On the outgoing end the sheet is the cylinder over the second arc. -/
theorem sheet_iff_of_one_le {t : ℝ} (ht : 1 ≤ t) {x : ℍ[ℝ]} :
    (t, x) ∈ c.sheet ↔ ∃ s ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ₀.arcCoe s) :=
  Set.ext_iff.1 (c.sheet_ends.2 t ht) x

/-- On the incoming end the slices of the complement of the surface and the sheet are the
complement of the first link and its arc. -/
theorem complement_of_nonpos {t : ℝ} (ht : t ≤ 0) : c.complement t = Γ₁.complement := by
  ext x
  simp only [sliceComplement, ArcLink.complement, ArcLink.singularSet, Set.mem_ofPred_eq,
    c.mem_iff_of_nonpos t ht, sheet_iff_of_nonpos c ht, not_or]

/-- On the outgoing end the slices of the complement of the surface and the sheet are the
complement of the second link and its arc. -/
theorem complement_of_one_le {t : ℝ} (ht : 1 ≤ t) : c.complement t = Γ₀.complement := by
  ext x
  simp only [sliceComplement, ArcLink.complement, ArcLink.singularSet, Set.mem_ofPred_eq,
    c.mem_iff_of_one_le t ht, sheet_iff_of_one_le c ht, not_or]

/-- On the ends the two ends of the arc lie on the surface and on the sheet, and its midpoint
lies on the sheet and not on the surface. -/
theorem arc_mem_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    ((t, toQuaternion (Γ₁.arcCoe 0)) ∈ S ∧ (t, toQuaternion (Γ₁.arcCoe 1)) ∈ S) ∧
      (t, toQuaternion (Γ₁.arcCoe 0)) ∈ c.sheet ∧
      (t, toQuaternion (Γ₁.arcCoe (1 / 2))) ∈ c.sheet ∧
      (t, toQuaternion (Γ₁.arcCoe (1 / 2))) ∉ S := by
  obtain ⟨i, j, s, u, -, hi, hj, -⟩ := Γ₁.exists_ends
  refine ⟨⟨(c.mem_iff_of_nonpos t ht _).2 ⟨i, s, ?_⟩, (c.mem_iff_of_nonpos t ht _).2 ⟨j, u, ?_⟩⟩,
    (sheet_iff_of_nonpos c ht).2 ⟨0, by simp, rfl⟩,
    (sheet_iff_of_nonpos c ht).2 ⟨1 / 2, by norm_num, rfl⟩, fun h => ?_⟩
  · rw [ArcLink.arcCoe, hi]
  · rw [ArcLink.arcCoe, hj]
  · obtain ⟨k, θ, hk⟩ := (c.mem_iff_of_nonpos t ht _).1 h
    rw [toQuaternion_eq_symm, toQuaternion_eq_symm] at hk
    exact Γ₁.arcCoe_ne_link (s := 1 / 2) ⟨by norm_num, by norm_num⟩ k θ
      (Quaternion.linearIsometryEquivTuple.symm.injective hk)

/-- The surface of the data lies in `ℝ × S³`. -/
theorem norm_eq_one {p : ℝ × ℍ[ℝ]} (hp : p ∈ S) : ‖p.2‖ = 1 :=
  c.isSurface.1 p hp

/-- The metric is positive away from the surface and the sheet. -/
theorem metric_pos {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ c.complement t) {w : Fin 4 → ℝ} (hw : w ≠ 0) :
    0 < ∑ μ, ∑ ν, c.metric t x μ ν * w μ * w ν :=
  isOrbifoldMetricAlong_pos c.isOrbifoldMetricAlong hx.1 hx.2.1 hw

/-- The metric is symmetric away from the surface and the sheet. -/
theorem metric_isSymm {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ c.complement t) : (c.metric t x).IsSymm :=
  c.isOrbifoldMetricAlong.1 t x hx.1 hx.2.1

/-- Far on the incoming end the perturbation term is the gradient of the perturbation of the
first link. -/
theorem perturbation_of_le_neg_one {t : ℝ} (ht : t ≤ -1) (B : Form) :
    c.perturbation t B = starTwo a₁.metric (variation Γ₁.complement a₁.perturbation B) := by
  rw [CobordismData.perturbation, endPerturbation, if_pos (by linarith), endCutoff, endBump,
    Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * -t) (by linarith), mul_zero, one_smul,
    zero_smul, add_zero]

/-- Between the two ends there is no perturbation. -/
theorem perturbation_of_mem_Ioo {t : ℝ} (ht : 0 < t) (ht' : t < 1) (B : Form) :
    c.perturbation t B = 0 := by
  rw [CobordismData.perturbation, endPerturbation, if_neg (by linarith), if_neg (by linarith)]

/-- In the middle of the two collars only the secondary perturbations act. -/
theorem perturbation_neg_half_and_three_halves (B : Form) :
    c.perturbation (-(1 / 2)) B = starTwo a₁.metric (variation Γ₁.complement c.secondary₁ B) ∧
      c.perturbation (3 / 2) B = starTwo a₀.metric (variation Γ₀.complement c.secondary₀ B) := by
  have h0 : endCutoff (1 / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h1 : endBump (1 / 2) = 1 := by
    rw [endBump, Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num), one_mul]
  constructor
  · rw [CobordismData.perturbation, endPerturbation, if_pos (by norm_num), neg_neg, h0, h1,
      zero_smul, zero_add, one_smul]
  · rw [CobordismData.perturbation, endPerturbation, if_neg (by norm_num), if_pos (by norm_num),
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, h0, h1, zero_smul, zero_add, one_smul]

/-- A moduli space without solutions is regular, and a regular one lets `D_A` reach every
right-hand side at each of its solutions. -/
theorem isRegularModuliSpace_iff_forall_target (β₁ β₀ : Form) :
    IsRegularModuliSpace c β₁ β₀ ↔ ∀ A,
      IsCobordismInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A →
        ∀ w ∈ cobordismTargets c.complement c.metric, ∃ u ∈ cobordismSections c.complement c.metric
          c.perturbation c.model, cobordismOperator c.complement c.metric c.perturbation A u = w :=
  Iff.rfl

variable {c} in
/-- A moduli space without solutions is regular. -/
theorem isRegularModuliSpace_of_forall_not {β₁ β₀ : Form}
    (h : ∀ A, ¬IsCobordismInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A) :
    IsRegularModuliSpace c β₁ β₀ := fun A hA => (h A hA).elim

/-- Data without critical points on the incoming end are regular. -/
theorem isRegular_of_criticalSet_eq_empty
    (h : criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation = ∅) : c.IsRegular :=
  fun β₁ hβ => absurd (h ▸ hβ) (Set.notMem_empty β₁)

omit c

/-- Over the empty set every moduli space is regular. -/
theorem isRegularModuliSpace_empty (G : Gram4) (P : ℝ → Form → Form) (A₀ : PairPath)
    (M₁ M₀ β₁ β₀ : Form) :
    IsSurjectiveAtSolutions (fun _ => ∅) G P A₀ M₁ M₀ β₁ β₀ := fun A _ w hw => by
  have hz : w = 0 := funext fun t =>
    Prod.ext (funext fun x => (hw.1.2.2 t x).2.1 (Set.notMem_empty x))
      (funext fun a => funext fun x => ((hw.1.2.2 t x).2.2 a).2 (Set.notMem_empty x))
  have hop : cobordismOperator (fun _ => ∅) G P A 0 = 0 := by
    funext t
    refine Prod.ext ?_ (funext fun a => ?_) <;> simp [cobordismOperator, restrict] <;> rfl
  have hop₀ : cobordismOperator (fun _ => ∅) G P A₀ 0 = 0 := by
    funext t
    refine Prod.ext ?_ (funext fun a => ?_) <;> simp [cobordismOperator, restrict] <;> rfl
  refine ⟨0, ⟨CobordismOperatorSanity.isSmoothSection_zero _,
    ⟨1, one_pos, 0, fun t x hx => hx.elim⟩, ?_⟩, hop.trans hz.symm⟩
  rw [hop₀]
  exact CobordismOperatorSanity.zero_mem_cobordismTargets _ G

/-- What fails: the moduli space of the line over one point that contains the zero connection is
not regular, since a bump is no derivative of a decaying function, while every moduli space without
solutions is regular. -/
theorem not_isRegularModuliSpace_point :
    ¬IsSurjectiveAtSolutions (fun _ => {(1 : ℍ[ℝ])}) (fun _ _ => 1) 0 0 0 0 0 0 ∧
      ∀ {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
        {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
        {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀}
        {β₁ β₀ : Form}, (∀ A, ¬IsCobordismInstanton c.complement c.metric c.perturbation c.model
          M₁ M₀ β₁ β₀ A) → IsRegularModuliSpace c β₁ β₀ := by
  refine ⟨fun h => ?_, isRegularModuliSpace_of_forall_not⟩
  obtain ⟨w, hw, hne⟩ := PointCylinder.exists_target_forall_ne
  obtain ⟨u, hu, e⟩ := h 0 PointCylinder.isCobordismInstanton_and_kernel.1 hw
  exact hne u hu e

/-- What holds: over the interval `(0, 1)` of the line over one point, without perturbation, the
zero connection solves the equations and the moduli space is regular, though the operator has a
kernel: regularity asks the operator to be onto.  Without solutions nothing is asked. -/
theorem isRegularModuliSpace_interval :
    (IsCobordismInstanton PointCylinder.intervalSlices (fun _ _ => 1) 0 0 0 0 0 0 0 ∧
      IsSurjectiveAtSolutions PointCylinder.intervalSlices (fun _ _ => 1) 0 0 0 0 0 0 ∧
      ∃ u ∈ cobordismSections PointCylinder.intervalSlices (fun _ _ => 1) 0 0, u ≠ 0 ∧
        cobordismOperator PointCylinder.intervalSlices (fun _ _ => 1) 0 0 u = 0) ∧
      ∀ {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
        {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
        {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀}
        {β₁ β₀ : Form}, (∀ A, ¬IsCobordismInstanton c.complement c.metric c.perturbation c.model
          M₁ M₀ β₁ β₀ A) → IsRegularModuliSpace c β₁ β₀ := by
  refine ⟨⟨⟨?_, fun t k x _ => ?_⟩, fun A hA => ?_, PointCylinder.exists_kernel_interval⟩,
    isRegularModuliSpace_of_forall_not⟩
  · have he : (fun t => restrict (PointCylinder.intervalSlices t)
        ((0 : PairPath) t - reference 0 0 0 0 0 t)) = 0 := by
      funext t
      refine Prod.ext ?_ (funext fun a => ?_) <;> simp [restrict, reference]
    have hz := CobordismOperatorSanity.zero_mem_cobordismTargets PointCylinder.intervalSlices
      fun _ _ => 1
    rw [he]
    refine ⟨hz.1, ⟨1, one_pos, 0, fun t x _ => by simp [formNorm]⟩, ?_⟩
    rw [PointCylinder.cobordismOperator_zero_round]
    exact hz
  · simp [PointCylinder.selfDualPart_round, curvatureElectric, curvatureForm, covDeriv,
      frameDeriv]
  · have h0 : PointCylinder.constConnection 0 = 0 := rfl
    have h := PointCylinder.surjOn_interval (P := 0) 0
      (fun _ _ _ _ => by simp) (A := A) (by rw [h0]; exact hA.1)
    rwa [h0] at h

/-- What fails: a perturbation whose derivative vanishes at the model connection, and at the zero
connection, a solution, is the identity before the time `1/2` and zero after it.  Its operator at
the solution is not onto: regularity concerns the linearisation at each solution, with the
derivative of the perturbation.  Without solutions nothing is asked. -/
theorem not_isRegularModuliSpace_jump :
    ¬IsSurjectiveAtSolutions PointCylinder.intervalSlices (fun _ _ => 1)
      PointCylinder.jumpPerturbation (PointCylinder.constConnection PointCylinder.unitValue)
      0 0 0 0 ∧
      ∀ {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
        {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
        {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀}
        {β₁ β₀ : Form}, (∀ A, ¬IsCobordismInstanton c.complement c.metric c.perturbation c.model
          M₁ M₀ β₁ β₀ A) → IsRegularModuliSpace c β₁ β₀ := by
  refine ⟨fun h => ?_, isRegularModuliSpace_of_forall_not⟩
  obtain ⟨w, hw, hne⟩ := PointCylinder.exists_target_jump
  obtain ⟨u, hu, e⟩ := h 0 PointCylinder.isCobordismInstanton_jump hw
  exact hne u hu.1 e

/-- What fails: over the whole slices of `ℝ × S³` with the round metric and no perturbation the
moduli space that contains the zero connection is not regular: the parallel sections are in the
cokernel of its operator, which has a divergence along the sphere. -/
theorem not_isRegularModuliSpace_sphere :
    ¬IsSurjectiveAtSolutions SphereCylinder.slices (fun _ _ => 1) 0 0 0 0 0 0 := fun h => by
  obtain ⟨w, hw, hne⟩ := SphereCylinder.exists_target_forall_ne (A := 0) (A₀ := 0) (P := 0)
    (fun _ _ _ => rfl) fun _ _ _ _ => ⟨0, by simp⟩
  obtain ⟨u, hu, e⟩ := h 0 SphereCylinder.isCobordismInstanton_zero hw
  exact hne u hu e

/-- What fails: the connection `σ(2t) i θ₀` over `ℝ × S³` is a solution with curvature, from the
connection `0` to the connection `i θ₀`, of the equations with the perturbation term of
`RampInstanton.perturbation`, and its moduli space is not regular, since the operator there is not
onto.  It solves neither the equations with the other sign of that term nor those with the other
sign of the magnetic part; and a moduli space without solutions would be regular. -/
theorem not_isRegularModuliSpace_ramp :
    (IsCobordismInstanton SphereCylinder.slices (fun _ _ => 1) RampInstanton.perturbation 0 0 0 0
        RampInstanton.coordForm RampInstanton.connection ∧
      ¬IsSurjectiveAtSolutions SphereCylinder.slices (fun _ _ => 1) RampInstanton.perturbation 0 0 0
        0 RampInstanton.coordForm) ∧
      ∀ {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
        {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
        {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀}
        {β₁ β₀ : Form}, (∀ A, ¬IsCobordismInstanton c.complement c.metric c.perturbation c.model
          M₁ M₀ β₁ β₀ A) → IsRegularModuliSpace c β₁ β₀ := by
  refine ⟨⟨RampInstanton.isCobordismInstanton_connection, fun h => ?_⟩,
    isRegularModuliSpace_of_forall_not⟩
  obtain ⟨w, hw, hne⟩ := SphereCylinder.exists_target_forall_ne (A := RampInstanton.connection)
    (A₀ := 0) (P := RampInstanton.perturbation) (fun _ _ _ => rfl) fun t k x _ =>
      ⟨if k = 0 then RampInstanton.ramp t else 0, by
        by_cases hk : k = 0 <;> simp [RampInstanton.connection, RampInstanton.coordForm, hk]⟩
  obtain ⟨u, hu, e⟩ := h _ RampInstanton.isCobordismInstanton_connection hw
  exact hne u hu e

/-- What holds: with the two ends exchanged there is no solution, since the solutions have the
slices of the ramp, which do not tend to `i θ₀` for `t → -∞`; so that moduli space is regular, as
every moduli space without solutions is.  Only connections with the prescribed limits enter. -/
theorem isRegularModuliSpace_reversed :
    IsSurjectiveAtSolutions SphereCylinder.slices (fun _ _ => 1) RampInstanton.perturbation 0 0 0
        RampInstanton.coordForm 0 ∧
      ∀ {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
        {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
        {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀}
        {β₁ β₀ : Form}, (∀ A, ¬IsCobordismInstanton c.complement c.metric c.perturbation c.model
          M₁ M₀ β₁ β₀ A) → IsRegularModuliSpace c β₁ β₀ :=
  ⟨fun A hA => absurd hA.1.2.1 (RampInstanton.not_isDecaying_reversed hA.1.1 fun t k x hx => by
    simpa [PointCylinder.selfDualPart_round] using hA.2 t k x (mem_sphere_zero_iff_norm.2 hx)),
    isRegularModuliSpace_of_forall_not⟩

/-- Between the ends of the product cobordism the operator that regularity asks to be onto is,
on the open complement of the link and the arc, the operator `d/dt + K_β` of the constant path of
connections without perturbation. -/
theorem cobordismOperator_productCobordism_middle {M : Form} (a : AuxData Γ M) (β : Form)
    (u : PairPath) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    cobordismOperator a.productCobordism.complement a.productCobordism.metric
        a.productCobordism.perturbation (fun _ => (0, β)) u t =
      linearizedOperator Γ.complement a.metric (fun _ => 0) (fun _ => β) u t := by
  have hv : ∀ B : Form, variation Γ.complement (fun _ => 0) B = 0 := fun B =>
    variation_zero Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter B
  have hP : ∀ B : Form, a.productCobordism.perturbation t B =
      starTwo a.metric (variation Γ.complement (fun _ => 0) B) := fun B => by
    rw [perturbation_of_mem_Ioo _ ht.1 ht.2, hv, starTwo_zero]
  rw [linearizedOperator, ← EndFraming.cobordismOperator_end (g := a.metric)
    (G := fun x => productGram (a.metric x)) Γ.isOpen_complement_cylinder (fun x hx => hx.1)
    (fun x hx => (HomologySanity.metric_posDef a hx).1)
    (fun x hx => (HomologySanity.metric_posDef a hx).det_pos) (fun x _ => rfl) β u
    (fun r x _ b => by simp [hv])]
  simp only [cobordismOperator, hP]
  rw [a.complement_productCobordism]
  rfl

/-- The values of the linearised operator at the point `1` on the form `j dt + j θ₀`, constant in
the time, at the connection `i dt` with the perturbation term `B ↦ 3 B`, for the round metric:
the brackets give `[i, j] = 2 k` in both parts, the curl `-2 j` and the perturbation `3 j`. -/
theorem cobordismOperator_values :
    let u : PairPath := PointCylinder.intervalSection fun _ =>
      (imUnit 1, fun a => if a = 0 then imUnit 1 else 0)
    let v := cobordismOperator PointCylinder.intervalSlices (fun _ _ => 1)
      (fun _ B => (3 : ℝ) • B) (fun _ => (fun _ => imUnit 0, 0)) u (1 / 2)
    v.1 1 = (2 : ℝ) • imUnit 2 ∧ v.2 0 1 = (2 : ℝ) • imUnit 2 + imUnit 1 := by
  intro u v
  have hh : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hsec : IsSmoothSection PointCylinder.intervalSlices u :=
    PointCylinder.isSmoothSection_intervalSection contDiffOn_const fun s _ => by
      refine Prod.ext ?_ (funext fun a => ?_)
      · ext <;> simp [PointCylinder.imPart, re_imUnit]
      · fin_cases a <;> ext <;> simp [PointCylinder.imPart, re_imUnit]
  have h := PointCylinder.pointValues_cobordismOperator (fun _ B => (3 : ℝ) • B)
    (fun _ => (fun _ => imUnit 0, 0)) hsec hh
  rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ =>
      ((imUnit 1, fun a => if a = 0 then imUnit 1 else 0) : PointCylinder.PointValue)) <| by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with r hr
      using PointCylinder.pointValues_intervalSection _ hr, deriv_const,
    PointCylinder.pointValues_intervalSection _ hh, PointCylinder.pointOperator_apply] at h
  have hP : ∀ b : ℍ[ℝ], deriv (fun s : ℝ => (3 : ℝ) • s • b) 0 = (3 : ℝ) • b := fun b => by
    have hd : HasDerivAt (fun s : ℝ => s • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
    rw [deriv_fun_const_smul_field, hd.deriv]
  have hl : ⁅imUnit 0, imUnit 1⁆ = (2 : ℝ) • imUnit 2 := lie_imUnit 2
  clear hsec
  refine ⟨(congrArg Prod.fst h).trans ?_, (congrFun (congrArg Prod.snd h) 0).trans ?_⟩
  · simp only [PointCylinder.pointValues]
    simp [hl, Ring.lie_def]
  · simp only [PointCylinder.pointValues]
    simp [u, PointCylinder.intervalSection, restrict, PointCylinder.intervalSlices, hP, hl]
    simp [Set.indicator, Ring.lie_def]
    norm_num
    module

/-- For the round metric the operator keeps twice the self-dual part: it kills the anti-self-dual
2-form with the electric part `i θ₀` and doubles the self-dual one. -/
theorem selfDualPart_values :
    selfDualPart (fun _ _ => 1) (fun _ _ _ => imUnit 0) (fun _ _ _ => -imUnit 0) 0 0 1 = 0 ∧
      selfDualPart (fun _ _ => 1) (fun _ _ _ => imUnit 0) (fun _ _ _ => imUnit 0) 0 0 1 =
        (2 : ℝ) • imUnit 0 := by
  simp [PointCylinder.selfDualPart_round, two_smul]

/-- An example with a saddle: the surface that joins one circle in a small sphere beside the Hopf
link to two circles there carries data on a cobordism, for suitable auxiliary data of the two
links. -/
theorem exists_cobordismData_saddle :
    ∃ (M₁ M₀ : Form) (a₁ : AuxData FurtherNotions.SaddleCobordism.oneRing M₁)
      (a₀ : AuxData FurtherNotions.SaddleCobordism.twoRings M₀),
      Nonempty (CobordismData FurtherNotions.SaddleCobordism.saddle a₁ a₀) :=
  FurtherNotions.SaddleCobordism.exists_cobordismData

/-- What fails: in the opposite direction, from two circles to one, this surface carries no data. -/
theorem isEmpty_cobordismData_saddle {M₁ M₀ : Form}
    (a₁ : AuxData FurtherNotions.SaddleCobordism.twoRings M₁)
    (a₀ : AuxData FurtherNotions.SaddleCobordism.oneRing M₀) :
    IsEmpty (CobordismData FurtherNotions.SaddleCobordism.saddle a₁ a₀) := ⟨fun c => by
  obtain ⟨x, -, h1, h2⟩ := FurtherNotions.SaddleCobordism.exists_mem_oneRing
  obtain ⟨i, θ, h⟩ := (c.mem_iff_of_nonpos 0 le_rfl x).1
    ((Set.ext_iff.1 (FurtherNotions.SaddleCobordism.preimage_saddle_of_nonpos le_rfl) x).2 h1)
  exact h2 i θ h⟩

/-- What fails: there are no data whose surface is empty. -/
theorem isEmpty_cobordismData_empty : IsEmpty (CobordismData ∅ a₁ a₀) :=
  ⟨fun c => Set.notMem_empty _ (arc_mem_of_nonpos c le_rfl).1.1⟩

/-- What fails: the sheet of the data is not empty. -/
theorem sheet_ne_empty (c : CobordismData S a₁ a₀) : c.sheet ≠ ∅ := fun h =>
  Set.notMem_empty ((0 : ℝ), toQuaternion (Γ₁.arcCoe 0)) (h ▸ (arc_mem_of_nonpos c le_rfl).2.1)

/-- Near each point of the surface, also between the ends, the metric of the data is unbounded,
since its cone angle there is `π` and not `2π`. -/
theorem frequently_lt_metric (c : CobordismData S a₁ a₀) {t : ℝ} {x : ℍ[ℝ]} (hp : (t, x) ∈ S)
    (C : ℝ) : ∃ᶠ y in 𝓝 x, ‖y‖ = 1 ∧ (t, y) ∉ S ∧ ∃ μ, C < c.metric t y μ μ :=
  frequently_lt_of_isOrbifoldMetricAlong c.isOrbifoldMetricAlong (norm_eq_one c hp) hp C

/-- What fails: the metric of the data is not the round product metric. -/
theorem metric_ne_one (c : CobordismData S a₁ a₀) : c.metric ≠ 1 := fun h => by
  have h0 := (arc_mem_of_nonpos c (le_refl (0 : ℝ))).1.1
  exact not_isOrbifoldMetricAlong_one (norm_eq_one c h0) h0 (h ▸ c.isOrbifoldMetricAlong)

/-- **The secondary perturbations** are invariant under gauge transformations. -/
theorem secondary_gaugeTransform (c : CobordismData S a₁ a₀) (B : Form) :
    (∀ g ∈ gaugeGroup Γ₁.complement, c.secondary₁ (gaugeTransform g B) = c.secondary₁ B) ∧
      ∀ g ∈ gaugeGroup Γ₀.complement, c.secondary₀ (gaugeTransform g B) = c.secondary₀ B :=
  ⟨fun _ hg => c.isHolonomyPerturbation₁.gaugeTransform_eq
      Γ₁.isClosed_singularSet.isOpen_compl Γ₁.complement_eq_inter hg B,
    fun _ hg => c.isHolonomyPerturbation₀.gaugeTransform_eq
      Γ₀.isClosed_singularSet.isOpen_compl Γ₀.complement_eq_inter hg B⟩

/-- What fails: a component of the connection at a point is no secondary perturbation, since the
gauge transformation `j` changes the sign of the component along `i`. -/
theorem secondary_ne_imI (c : CobordismData S a₁ a₀) (x : ℍ[ℝ]) :
    c.secondary₁ ≠ (fun B => (B 0 x).imI) ∧ c.secondary₀ ≠ fun B => (B 0 x).imI := by
  have hg (V : Set ℍ[ℝ]) : (fun _ => imUnit 1) ∈ gaugeGroup V :=
    ⟨contDiffOn_const, fun _ _ => norm_imUnit 1⟩
  have e : (gaugeTransform (fun _ => imUnit 1) (fun _ _ => imUnit 0) 0 x).imI = -1 := by
    have h1 : (imUnit 1)⁻¹ = -imUnit 1 :=
      inv_eq_of_mul_eq_one_right (by rw [mul_neg, imUnit_mul_self, neg_neg])
    have h2 : frameDeriv 0 (fun _ : ℍ[ℝ] => imUnit 1) x = 0 := by simp [frameDeriv]
    rw [gaugeTransform, h1, h2, mul_zero, add_zero, neg_mul, neg_mul, Quaternion.imI_neg]
    simp only [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    simp [imUnit]
  have e' : (imUnit 0).imI ≠ -1 := by
    rw [show (imUnit 0).imI = 1 from rfl]
    norm_num
  obtain ⟨h₁, h₀⟩ := secondary_gaugeTransform c fun _ _ => imUnit 0
  exact ⟨fun h => e' <| (congrFun h _).symm.trans <| (h₁ _ (hg _)).symm.trans <|
      (congrFun h _).trans e,
    fun h => e' <| (congrFun h _).symm.trans <| (h₀ _ (hg _)).symm.trans <|
      (congrFun h _).trans e⟩

end Data

/-- The laws of the product cobordism: its sheet, metric and model are the cylinders of those
of the link, with no secondary perturbations. -/
theorem productCobordism_laws {M : Form} (a : AuxData Γ M) :
    ∃ c : CobordismData Γ.linkCylinder a a, c.sheet = Γ.arcCylinder ∧
      c.secondary₁ = (fun _ => 0) ∧ ∀ t x, c.metric t x = productGram (a.metric x) ∧
        (c.model t).2 = M :=
  ⟨a.productCobordism, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-! ### The parts of the data -/

/-- **Sheets.**  The sheet of the data is a sheet for the surface.  For the cylinder over the Hopf
link the cylinder over the arc is one, and the surface itself is not.  In the definition the half
square lies to the right of its edge. -/
theorem isSheet_sheet :
    (∀ {M : Form} {a : AuxData greatHopf M} (c : CobordismData greatHopf.linkCylinder a a),
        IsSheet greatHopf.linkCylinder c.sheet) ∧
      (IsSheet greatHopf.linkCylinder greatHopf.arcCylinder ∧
        ¬IsSheet greatHopf.linkCylinder greatHopf.linkCylinder) ∧
      ((1 / 2, 0) : ℝ × ℝ) ∈ halfSquare 1 ∧ ((-(1 / 2), 0) : ℝ × ℝ) ∉ halfSquare 1 :=
  ⟨fun c => c.isSheet, ⟨isSheet_greatHopf, not_isSheet_linkCylinder⟩, mem_halfSquare⟩

/-- **Metrics.**  The metric of the data is an orbifold metric along the surface.  For the cylinder
over the Hopf link the product of the line and the cone metric of angle `π` is one, and the round
metric is not.  The double cover on which such a metric is smooth has the symmetry `w ↦ -w`. -/
theorem isOrbifoldMetricAlong_metric :
    (∀ {M : Form} {a : AuxData greatHopf M} (c : CobordismData greatHopf.linkCylinder a a),
        IsOrbifoldMetricAlong greatHopf.linkCylinder c.metric) ∧
      (IsOrbifoldMetricAlong greatHopf.linkCylinder (fun _ x => productGram (coneMetric hopfFn x)) ∧
        ¬IsOrbifoldMetricAlong greatHopf.linkCylinder 1) ∧
      ∀ (U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ) (t : ℝ) (x : ℍ[ℝ]) (w : ℂ),
        (t, x, w) ∈ doubleCover U ζ → (t, x, -w) ∈ doubleCover U ζ :=
  ⟨fun c => c.isOrbifoldMetricAlong, ⟨isOrbifoldMetricAlong_greatHopf,
    not_isOrbifoldMetricAlong_one (ArcLink.norm_link (Γ := greatHopf) 0 0)
      (⟨0, 0, rfl⟩ : ((0 : ℝ), _) ∈ greatHopf.linkCylinder)⟩, fun _ _ _ _ _ => neg_mem_doubleCover⟩

/-- **Model connections.**  The model connection of the data is one for the surface and the sheet.
The trivial connection is none for the cylinders of the Hopf link and its arc, nor for the cylinder
over the link as a closed sheet, around which the holonomy has to be `-1`; but only sheets in
`ℝ × S³` matter. -/
theorem isSingularModelAlong_model :
    (∀ {M : Form} {a : AuxData greatHopf M} (c : CobordismData greatHopf.linkCylinder a a),
        IsSingularModelAlong greatHopf.linkCylinder c.sheet c.model) ∧
      (¬IsSingularModelAlong greatHopf.linkCylinder greatHopf.arcCylinder (fun _ => (0, 0)) ∧
        ¬IsSingularModelAlong ∅ greatHopf.linkCylinder fun _ => (0, 0)) ∧
      IsSingularModelAlong ∅ {((0 : ℝ), (2 : ℍ[ℝ]))} fun _ => (0, 0) :=
  ⟨fun c => c.isSingularModelAlong, ⟨not_isSingularModelAlong_zero,
    not_isSingularModelAlong_circles⟩, isSingularModelAlong_off_sphere⟩

/-- **Holonomy.**  On the incoming end the holonomy of the model connection around a closed curve
off the link and the arc is that of the model connection of the link.  In general it sees the `dt`
part of a connection, and the curve on `[0, 2π]` only. -/
theorem holonomyCylinder_model :
    (∀ {M : Form} {a : AuxData greatHopf M} (c : CobordismData greatHopf.linkCylinder a a)
        (t : ℝ) (γ : ℝ → ℍ[ℝ]), t ≤ 0 → (∀ τ, γ τ ∈ greatHopf.complement) →
          holonomyCylinder c.model (fun τ => (t, γ τ)) = holonomyAround M γ) ∧
      alongCurveCylinder (fun _ => ((fun _ => imUnit 0), (0 : Form)))
        (fun τ => (τ + 1, (1 : ℍ[ℝ]))) 0 = imUnit 0 ∧
      holonomyCylinder (fun _ => ((fun _ => imUnit 0), (0 : Form)))
        (fun τ => (if τ = 5 * Real.pi / 2 then 0 else τ / 4, (1 : ℍ[ℝ]))) = -imUnit 0 := by
  refine ⟨fun {M a} c t γ ht hγ => ?_, alongCurveCylinder_time, holonomyCylinder_interval⟩
  have h : alongCurveCylinder c.model (fun τ => (t, γ τ)) = alongCurve M γ := by
    funext τ
    simp [alongCurveCylinder, alongCurve, (c.model_ends.1 t ht _ (hγ τ)).2]
  have hT : IsTransportCylinder c.model (fun τ => (t, γ τ)) (2 * Real.pi) =
      IsTransport M γ (2 * Real.pi) := by
    funext u
    rw [IsTransportCylinder, IsTransport, h]
  rw [holonomyCylinder, holonomyAround, transport, hT]

/-! ### Almost complex structures -/

open FurtherProofs.SingularCube (turnMatrix turnMatrix_mul_self transpose_mul_turnMatrix
  CubeGeometry edgeTime)

/-- The complex structure of the plane pairs `∂/∂t` with `e₁` and `e₂` with `e₃` and induces
the orientation of the frame; its opposite in one of the two pairs reverses it. -/
theorem isPositive_frame :
    IsPositive !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] ∧
      ¬IsPositive !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] := by
  refine ⟨fun w => ?_, fun h => ?_⟩
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, dotProduct]
    nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
  · have h1 := h (Pi.single 2 1)
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] at h1
    norm_num at h1

/-- **Product cobordisms.**  Every vector field that is tangent to a link and has no zeros is the
field of an almost complex structure on the product cobordism of the link: `∂/∂t` is carried to the
field divided by its length for the round metric. -/
theorem exists_structure_linkCylinder {ζ : ℍ[ℝ] → ℂ} (h : IsDefiningFunction Γ ζ)
    (J : TangentField Γ.link) :
    ∃ j : AlmostComplexStructure Γ.linkCylinder J J, ∀ t x, j.toFun t x 0 0 = 0 ∧
      ∀ k : Fin 3, j.toFun t x k.succ 0 = (Real.sqrt (∑ l, J.toFun l x ^ 2))⁻¹ * J.toFun k x :=
  ⟨J.cylinderStructure (ArcLink.isSurface_linkCylinder h), fun _ _ => ⟨rfl, fun k => by
    fin_cases k <;> rfl⟩⟩

/-- On the product cobordism of the Hopf link of two great circles the field `e₁` has the structure
that pairs `∂/∂t` with `e₁` and `e₂` with `e₃`. -/
theorem exists_structure_greatHopf : ∃ (v : TangentField greatLink)
    (j : AlmostComplexStructure {p : ℝ × ℍ[ℝ] | ∃ i θ, p.2 = toQuaternion (greatLink i θ)} v v),
    v.toFun = sphereField 0 ∧ ∀ t x, ‖x‖ = 1 →
      j.toFun t x = !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
  refine ⟨TangentFieldSanity.hopfField, TangentField.cylinderStructure (Γ := greatHopf) _
    isSurface_greatHopf, TangentFieldSanity.hopfField_toFun, fun t x hx => ?_⟩
  have e : TangentFieldSanity.hopfField.unitComponents x = ![1, 0, 0] := by
    ext k
    fin_cases k <;> simp [TangentField.unitComponents, TangentFieldSanity.hopfField_toFun,
      sphereField, hx, frameField]
  show turnMatrix (TangentFieldSanity.hopfField.unitComponents x) = _
  rw [e]
  simp [turnMatrix]

/-- Multiples of `∂/∂t` do not count: on the same cobordism the field `e₁` also has a structure that
carries `∂/∂t` to `∂/∂t + e₁`. -/
theorem exists_structure_time : ∃ (v : TangentField greatLink)
    (j : AlmostComplexStructure {p : ℝ × ℍ[ℝ] | ∃ i θ, p.2 = toQuaternion (greatLink i θ)} v v),
    v.toFun = sphereField 0 ∧ ∀ t x, ‖x‖ = 1 →
      j.toFun t x = !![1, -2, 0, 0; 1, -1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
  have hS : IsSurface greatHopf.linkCylinder := isSurface_greatHopf
  have hv : TangentField.toFun (K := greatHopf.link) TangentFieldSanity.hopfField =
    sphereField 0 := TangentFieldSanity.hopfField_toFun
  refine ⟨TangentFieldSanity.hopfField,
    { toFun := fun _ _ => !![1, -2, 0, 0; 1, -1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
      surface_ends := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      isAlmostComplex := hS.isAlmostComplex (fun _ _ => contDiffOn_const) (fun _ _ _ => ?_)
        (fun _ _ _ w => ?_) fun p hp => ?_
      invariant := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      field₁ := fun x hx => ⟨1, one_pos, fun k => ?_⟩
      field₀ := fun x hx => ⟨1, one_pos, fun k => ?_⟩ }, hv, fun _ _ _ => rfl⟩
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, dotProduct]
    nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
  · obtain ⟨U, ζ, hU, hζ⟩ := hS.2 p.1 p.2 (hS.1 p hp)
    refine ⟨U, ζ, hU, hζ, fun c hc => ?_⟩
    have hx := hS.1 p hp
    obtain ⟨a, b, rfl⟩ := TangentField.exists_eq_of_surfaceDeriv_eq_zero (Γ := greatHopf)
      TangentFieldSanity.hopfField hζ hx hp hU hc
    convert TangentField.surfaceDeriv_eq_zero (Γ := greatHopf) TangentFieldSanity.hopfField hζ hp hU
      (a - 2 * b) (a - b) using 2
    ext μ
    fin_cases μ <;> simp [hv, sphereField, hx, frameField, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, sub_eq_add_neg]
  · fin_cases k <;> simp [TangentFieldSanity.hopfField_toFun, sphereField, hx, frameField]
  · fin_cases k <;> simp [TangentFieldSanity.hopfField_toFun, sphereField, hx, frameField]

/-- **A structure that turns.**  Between the empty links there is an almost complex structure from
the field `e₁` to the field `e₂`: at the time zero `∂/∂t` goes to `e₁` and at the time one to `e₂`.
-/
theorem exists_structure_turning : ∃ (J₁ J₀ : TangentField emptyLink)
    (j : AlmostComplexStructure ∅ J₁ J₀), J₁.toFun = sphereField 0 ∧ J₀.toFun = sphereField 1 ∧
      ∀ x, (j.toFun 0 x 1 0 = 1 ∧ j.toFun 0 x 2 0 = 0) ∧ j.toFun 1 x 1 0 = 0 ∧
        j.toFun 1 x 2 0 = 1 := by
  have hJ (b : Fin 3) : ∃ J : TangentField emptyLink, J.toFun = sphereField b :=
    (TangentFieldSanity.existsUnique_toFun_eq (K := emptyLink) (sphereField b)
      (smoothOn_sphereField b) (fun q hq => ⟨b, by simp [sphereField, hq, frameField]⟩)
      (fun i => i.elim0) fun a q hq => sphereField_eq_zero b a hq).exists
  obtain ⟨J₁, h₁⟩ := hJ 0
  obtain ⟨J₀, h₀⟩ := hJ 1
  let n (t : ℝ) : Fin 3 → ℝ := ![Real.cos (Real.pi / 2 * Real.smoothTransition t),
    Real.sin (Real.pi / 2 * Real.smoothTransition t), 0]
  have hn (t) : n t ⬝ᵥ n t = 1 := by
    simp [n, dotProduct, Fin.sum_univ_three, ← sq]
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => Real.pi / 2 * Real.smoothTransition p.1 :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)
  have hc (k) : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => n p.1 k := by
    fin_cases k
    exacts [Real.contDiff_cos.comp hθ, Real.contDiff_sin.comp hθ, contDiff_const]
  have h0 {t : ℝ} (ht : t ≤ 0) : n t = ![1, 0, 0] := by
    simp [n, Real.smoothTransition.zero_of_nonpos ht]
  have h1 {t : ℝ} (ht : 1 ≤ t) : n t = ![0, 1, 0] := by
    simp [n, Real.smoothTransition.one_of_one_le ht]
  refine ⟨J₁, J₀, ⟨fun t _ => turnMatrix (n t), ?_,
    isSurface_empty.isAlmostComplex (fun μ ν => ContDiff.contDiffOn ?_) (fun t x _ =>
      turnMatrix_mul_self (hn t)) (fun t x _ => ?_) fun p hp => hp.elim,
    ⟨fun t ht x _ => congrArg _ ((h0 ht).trans (h0 le_rfl).symm), fun t ht x _ =>
      congrArg _ ((h1 ht).trans (h1 le_rfl).symm)⟩,
    fun x hx => ⟨1, one_pos, fun k => ?_⟩, fun x hx => ⟨1, one_pos, fun k => ?_⟩⟩, h₁, h₀,
    fun x => by simp [h0 le_rfl, h1 le_rfl, turnMatrix]⟩
  · constructor <;> exact fun t _ => by ext x; simp [emptyLink]
  · fin_cases μ <;> fin_cases ν <;> simp only [turnMatrix] <;>
      first
        | exact contDiff_const
        | exact hc 0
        | exact hc 1
        | exact hc 2
        | exact (hc 0).neg
        | exact (hc 1).neg
        | exact (hc 2).neg
  · exact isPositive_turnMatrix (hn t)
  · rw [h0 le_rfl, h₁]
    fin_cases k <;> simp [turnMatrix, sphereField, hx, frameField]
  · rw [h1 le_rfl, h₀]
    fin_cases k <;> simp [turnMatrix, sphereField, hx, frameField]

/-- **Saddles.**  In the cube of resolutions of a link diagram the surface between two vertices,
with one saddle at each crossing where they differ, is a complex curve of an almost complex
structure on the cobordism between the resolutions. -/
theorem nonempty_structure_saddles {P : Diagram.PD} {o : P.Orientation}
    (G : CubeGeometry P o) {v u : P.Crossing → ZMod 3}
    (h : ∀ i, v i = 0 ∧ u i = 0 ∨ v i = 1 ∧ u i ≠ 2) (hv : ∀ i, v i ≠ 2) (hu : ∀ i, u i ≠ 2) :
    Nonempty (AlmostComplexStructure
      (G.tubes.surface (edgeTime v u)) (G.field hv) (G.field hu)) :=
  ⟨G.almostComplexStructure h hv hu rfl⟩

section Structure

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
  {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}

/-- Only the directions of the fields count: a structure for two fields is one for their positive
multiples. -/
theorem exists_structure_scale (j : AlmostComplexStructure S J₁ J₀) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) : ∃ j' : AlmostComplexStructure S (TangentFieldSanity.scale J₁ r hr.ne')
      (TangentFieldSanity.scale J₀ s hs.ne'), j'.toFun = j.toFun := by
  refine ⟨{ j with field₁ := fun x hx => ?_, field₀ := fun x hx => ?_ }, rfl⟩
  · obtain ⟨c, hc, h⟩ := j.field₁ x hx
    refine ⟨c / r, div_pos hc hr, fun k => ?_⟩
    rw [h, TangentFieldSanity.scale_toFun]
    field_simp
  · obtain ⟨c, hc, h⟩ := j.field₀ x hx
    refine ⟨c / s, div_pos hc hs, fun k => ?_⟩
    rw [h, TangentFieldSanity.scale_toFun]
    field_simp

variable (j : AlmostComplexStructure S J₁ J₀)

include j in
/-- The surface of an almost complex structure on a cobordism is a cylinder over the two links on
the two ends. -/
theorem mem_surface_iff (x : ℍ[ℝ]) :
    ((∀ t : ℝ, t ≤ 0 → ((t, x) ∈ S ↔ ∃ i θ, x = toQuaternion (Γ₁.link i θ))) ∧
      ∀ t : ℝ, 1 ≤ t → ((t, x) ∈ S ↔ ∃ i θ, x = toQuaternion (Γ₀.link i θ))) :=
  ⟨fun t ht => Set.ext_iff.1 (j.surface_ends.1 t ht) x,
    fun t ht => Set.ext_iff.1 (j.surface_ends.2 t ht) x⟩

/-- An almost complex structure has no real eigenvector: no tangent vector is carried to a
multiple of itself. -/
theorem mulVec_ne_smul {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) {w : Fin 4 → ℝ} (hw : w ≠ 0) (c : ℝ) :
    (j.toFun t x).mulVec w ≠ c • w := fun h => hw <| by
  have h1 := congrArg ((j.toFun t x).mulVec) h
  rw [Matrix.mulVec_mulVec, j.isAlmostComplex.mul_self t x hx, Matrix.neg_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, h, smul_smul] at h1
  funext i
  have h2 := congrFun h1 i
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h2
  show w i = 0
  nlinarith [mul_self_nonneg c, mul_self_nonneg (w i)]

/-- The structure is continuous, also along the surface. -/
theorem continuous_toFun {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (μ ν : Fin 4) :
    Continuous fun t => j.toFun t x μ ν := by
  have h0 : x ≠ 0 := fun h => by simp [h] at hx
  have h := ((j.isAlmostComplex.contDiffOn μ ν).continuousOn.comp_continuous
    (f := fun t : ℝ => (t, x)) (by fun_prop) fun _ => h0)
  simpa [Function.comp_def, hx] using h

/-- The surface is a complex curve: where `w` is tangent to it, so is `J w`. -/
theorem exists_tangent {t : ℝ} {x : ℍ[ℝ]} (hp : (t, x) ∈ S) :
    ∃ U ζ, (t, x) ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧ ∀ w, surfaceDeriv ζ (t, x) w = 0 →
      surfaceDeriv ζ (t, x) ((j.toFun t x).mulVec w) = 0 := by
  obtain ⟨U, ζ, hU, hζ⟩ := j.isAlmostComplex.isSurface.2 t x (j.isAlmostComplex.isSurface.1 _ hp)
  exact ⟨U, ζ, hU, hζ, j.isAlmostComplex.tangent U ζ hζ _ ⟨hp, hU⟩⟩

end Structure

/-- **Directions.**  What fails: the cylinder over a link has no structure from a field to its
opposite, as the two ends would direct the link in opposite ways. -/
theorem isEmpty_structure_neg (J : TangentField Γ.link) :
    IsEmpty (AlmostComplexStructure Γ.linkCylinder J
      (TangentFieldSanity.scale J (-1) (neg_ne_zero.2 one_ne_zero))) := by
  refine ⟨fun j => ?_⟩
  obtain ⟨i, -⟩ := Γ.exists_ends
  have hx : ‖toQuaternion (Γ.link i 0)‖ = 1 := ArcLink.norm_link i 0
  obtain ⟨k, hk⟩ := J.exists_ne_zero _ hx
  obtain ⟨r, hr, h0⟩ := j.field₁ _ hx
  obtain ⟨s, hs, h1⟩ := j.field₀ _ hx
  have hc := (continuous_toFun j hx k.succ 0).mul_const (J.toFun k (toQuaternion (Γ.link i 0)))
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ by
      rw [h0, h1, TangentFieldSanity.scale_toFun]
      exact ⟨by nlinarith [mul_self_pos.2 hk], by nlinarith [mul_self_pos.2 hk]⟩)
  have hp : (t, toQuaternion (Γ.link i 0)) ∈ Γ.linkCylinder := ⟨i, 0, rfl⟩
  obtain ⟨U, ζ, hU, hζ, h⟩ := exists_tangent j hp
  have e : (Matrix.vecCons 1 fun k => 0 * J.toFun k (toQuaternion (Γ.link i 0))) =
      (Pi.single 0 1 : Fin 4 → ℝ) := by
    ext μ
    refine Fin.cases ?_ (fun k => ?_) μ <;> simp
  obtain ⟨a, b, hab⟩ := J.exists_eq_of_surfaceDeriv_eq_zero hζ hx hp hU
    (h _ (J.surfaceDeriv_eq_zero hζ hp hU 1 0))
  rw [e, Matrix.mulVec_single_one] at hab
  have h2 := congrFun hab k.succ
  simp only [Matrix.col_apply, Matrix.cons_val_succ] at h2
  have hb : b = 0 := by
    rw [(mul_eq_zero.1 ht).resolve_right hk] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_right hk
  refine mulVec_ne_smul j (t := t) hx (w := Pi.single 0 1) (by simp) a ?_
  rw [Matrix.mulVec_single_one, hab, hb]
  ext μ
  refine Fin.cases ?_ (fun k => ?_) μ <;> simp

/-- What fails: the structure that carries `∂/∂t` to `e₂` and `e₃` to `e₁` is translation invariant,
but the cylinder over the Hopf link is not a complex curve. -/
theorem not_isAlmostComplex_frame :
    ¬IsAlmostComplex {p : ℝ × ℍ[ℝ] | ∃ i θ, p.2 = toQuaternion (greatLink i θ)}
      fun _ _ => !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0] := fun h => by
  have hx : ‖toQuaternion (greatHopf.link 0 0)‖ = 1 := ArcLink.norm_link 0 0
  have hp : ((0 : ℝ), toQuaternion (greatHopf.link 0 0)) ∈ greatHopf.linkCylinder := ⟨0, 0, rfl⟩
  obtain ⟨U, ζ, hU, hζ⟩ := h.isSurface.2 _ _ hx
  let J : TangentField greatHopf.link := TangentFieldSanity.hopfField
  have e : (Matrix.vecCons 1 fun k => 0 * J.toFun k (toQuaternion (greatHopf.link 0 0))) =
      (Pi.single 0 1 : Fin 4 → ℝ) := by
    ext μ
    refine Fin.cases ?_ (fun k => ?_) μ <;> simp
  obtain ⟨a, b, hab⟩ := J.exists_eq_of_surfaceDeriv_eq_zero hζ hx hp hU
    (h.tangent U ζ hζ _ ⟨hp, hU⟩ _ (J.surfaceDeriv_eq_zero hζ hp hU 1 0))
  have h3 : J.toFun 1 (toQuaternion (greatHopf.link 0 0)) = 0 := by
    show TangentFieldSanity.hopfField.toFun 1 _ = 0
    simp [TangentFieldSanity.hopfField_toFun, sphereField, frameField]
  rw [e, Matrix.mulVec_single_one] at hab
  have h2 : (1 : ℝ) = b * J.toFun 1 (toQuaternion (greatHopf.link 0 0)) := congrFun hab 2
  rw [h3, mul_zero] at h2
  exact one_ne_zero h2

/-- **A closed complex curve.**  The torus `x₀² + x₁² = x₂² + x₃²` in the slice of `ℝ × S³` at the
time `1/2` is a complex curve of an almost complex structure. -/
theorem exists_isAlmostComplex_torus : ∃ J : Gram4, IsAlmostComplex
    {p : ℝ × ℍ[ℝ] | ‖p.2‖ = 1 ∧ p.1 = 1 / 2 ∧
      p.2.re ^ 2 + p.2.imI ^ 2 = p.2.imJ ^ 2 + p.2.imK ^ 2} J := by
  refine ⟨MovingTorus.torusJ, ?_⟩
  convert MovingTorus.isAlmostComplex_structure 0 using 1
  ext p
  simp only [MovingTorus.torus, MovingTorus.height, Set.mem_ofPred_eq, zero_add]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

/-- **Surfaces.**  The surface of an almost complex structure lies in `ℝ × S³`, and the structure
preserves its tangent vectors, on which the differential of a defining function vanishes.  The
differential of the function `t + 1` is `1` on `∂/∂t`, also at the time zero. -/
theorem surface_of_isAlmostComplex :
    (∀ {S : Set (ℝ × ℍ[ℝ])} {J : Gram4}, IsAlmostComplex S J → ∀ p ∈ S, ‖p.2‖ = 1 ∧
        ∃ U ζ, p ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧ ∀ w, surfaceDeriv ζ p w = 0 →
          surfaceDeriv ζ p ((J p.1 p.2).mulVec w) = 0) ∧
      surfaceDeriv (fun s _ => (s : ℂ) + 1) (0, (1 : ℍ[ℝ])) (Pi.single 0 1) = 1 := by
  refine ⟨fun {S J} h p hp => ?_, surfaceDeriv_time⟩
  have h1 := h.isSurface.1 p hp
  obtain ⟨U, ζ, hU, hζ⟩ := h.isSurface.2 p.1 p.2 h1
  exact ⟨h1, U, ζ, hU, hζ, h.tangent U ζ hζ p ⟨hp, hU⟩⟩

/-- **Orientation.**  The structure that pairs `∂/∂t` with `e₁` and `e₂` with `e₃` is an almost
complex structure, with the empty surface.  What fails: its opposite on the second pair reverses the
orientation. -/
theorem isAlmostComplex_empty :
    IsAlmostComplex ∅ (fun _ _ => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]) ∧
      ¬IsAlmostComplex ∅ fun _ _ => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] := by
  refine ⟨isSurface_empty.isAlmostComplex (fun _ _ => contDiffOn_const) (fun t x _ => ?_)
    (fun t x _ => isPositive_frame.1) fun p hp => hp.elim, fun h =>
      isPositive_frame.2 (h.isPositive 0 1 norm_one)⟩
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The square of a number with the sign of the number is differentiable. -/
theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [hasDerivAt_iff_tendsto_slope_zero, abs_zero, mul_zero, sub_zero, zero_add]
    refine ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [smul_eq_mul, inv_mul_cancel_left₀ hs]
  · refine ((hasDerivAt_id t).mul (hasDerivAt_abs ht)).congr_deriv ?_
    rw [one_mul, id, self_mul_sign, two_mul]

/-- What fails: the structure that carries `∂/∂t` to `exp (t |t|) e₁` and `e₂` to `e₃` has no second
derivative at the time zero, and so it is not smooth. -/
theorem not_isAlmostComplex_exp : ¬IsAlmostComplex ∅ fun t _ =>
    !![0, -Real.exp (-(t * |t|)), 0, 0; Real.exp (t * |t|), 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] :=
  fun h => by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.exp (t * |t|) :=
    contDiffOn_univ.1 ((h.contDiffOn 1 0).comp (f := fun t : ℝ => (t, (1 : ℍ[ℝ])))
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => one_ne_zero)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => t * |t| := by
    simpa using h1.log fun t => Real.exp_ne_zero _
  have h3 := (contDiff_infty_iff_deriv.1 h2).2.differentiable (by simp) 0
  rw [funext fun t => (hasDerivAt_mul_abs t).deriv] at h3
  exact not_differentiableAt_abs_zero (by simpa using h3.const_mul (1 / 2))

/-- **The orientation does not depend on the vector.**  An almost complex structure `J` on `ℝ × S³`
has no negative basis `(v, J v, w, J w)`. -/
theorem det_nonneg_of_isAlmostComplex {S : Set (ℝ × ℍ[ℝ])} {J : Gram4} (h : IsAlmostComplex S J)
    (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (v w : Fin 4 → ℝ) :
    0 ≤ (Matrix.of ![v, (J t x).mulVec v, w, (J t x).mulVec w]).det :=
  (h.isPositive t x hx).det_nonneg (h.mul_self t x hx) v w

/-- What fails: the whole of `ℝ × S³` is not a surface, and so no almost complex submanifold in this
sense. -/
theorem not_isAlmostComplex_sphereCylinder (J : Gram4) :
    ¬IsAlmostComplex {p : ℝ × ℍ[ℝ] | ‖p.2‖ = 1} J :=
  fun h => not_isSurface_sphereCylinder h.isSurface

/-- What fails: no almost complex structure on a cobordism from the Hopf link has the empty
surface. -/
theorem isEmpty_structure_empty (J : TangentField greatLink) :
    IsEmpty (AlmostComplexStructure ∅ J J) :=
  ⟨fun j => ((Set.ext_iff.1 (j.surface_ends.1 0 le_rfl) (toQuaternion (greatLink 0 0))).2
    ⟨0, 0, rfl⟩ : ((0 : ℝ), _) ∈ (∅ : Set (ℝ × ℍ[ℝ])))⟩

/-- What fails: between empty links the cylinder over the great circle `z₂ = 0` carries no almost
complex structure of a cobordism, although a translation invariant structure preserves it: a
cobordism has on each end the cylinder over the link of that end. -/
theorem isEmpty_structure_circle (J : TangentField emptyLink) :
    IsEmpty (AlmostComplexStructure {p : ℝ × ℍ[ℝ] | ‖p.2‖ = 1 ∧ coordTwo p.2 = 0} J J) := by
  refine ⟨fun j => ?_⟩
  have h : (1 : ℍ[ℝ]) ∈ Prod.mk (0 : ℝ) ⁻¹' {p : ℝ × ℍ[ℝ] | ‖p.2‖ = 1 ∧ coordTwo p.2 = 0} :=
    ⟨norm_one, by rw [coordTwo_apply]; rfl⟩
  obtain ⟨i, -⟩ := (Set.ext_iff.1 (j.surface_ends.1 0 le_rfl) 1).1 h
  exact i.elim0

/-! ### The orthogonal structure that belongs to an almost complex structure -/

/-- For the round metric the structure that carries `∂/∂t` to a unit vector `v` of the sphere and
turns the plane orthogonal to `v` by a right angle is orthogonal, and is its own orthogonal part. -/
theorem orthogonalPart_turn (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    orthogonalPart 1 !![0, -v 0, -v 1, -v 2; v 0, 0, -v 2, v 1; v 1, v 2, 0, -v 0;
        v 2, -v 1, v 0, 0] =
      !![0, -v 0, -v 1, -v 2; v 0, 0, -v 2, v 1; v 1, v 2, 0, -v 0; v 2, -v 1, v 0, 0] := by
  have h : v ⬝ᵥ v = 1 := by
    rw [← hv]
    simp only [dotProduct, Fin.sum_univ_three, sq]
  exact orthogonalPart_eq Matrix.PosDef.one (turnMatrix_mul_self h) (isPositive_turnMatrix h)
    ((congrArg (· * turnMatrix v) (Matrix.mul_one _)).trans (transpose_mul_turnMatrix h))

/-- For the metric in which `e₁` has the length two the structure `∂/∂t ↦ e₁`, `e₂ ↦ e₃` is not
orthogonal, and its orthogonal part is `∂/∂t ↦ e₁ / 2`, `e₂ ↦ e₃`. -/
theorem orthogonalPart_diagonal :
    orthogonalPart (Matrix.diagonal ![1, 4, 1, 1])
        !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] =
      !![0, -2, 0, 0; 1 / 2, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
  have hd : Real.sqrt (Matrix.diagonal ![(1 : ℝ), 4, 1, 1]).det = 2 := by
    rw [Matrix.det_diagonal, show ∏ i, ![(1 : ℝ), 4, 1, 1] i = 2 ^ 2 by
      simp [Fin.prod_univ_succ]; norm_num, Real.sqrt_sq zero_le_two]
  have hi : (Matrix.diagonal ![(1 : ℝ), 4, 1, 1])⁻¹ = Matrix.diagonal ![1, 1 / 4, 1, 1] :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      fin_cases i <;> simp)
  refine orthogonalPart_eq_of_selfDualEnd (s := 9 / 2) (by norm_num) ?_ ?_
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · rw [selfDualEnd, hd, hi]
    ext μ ν
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    fin_cases μ <;> fin_cases ν <;> simp [dualMatrix] <;> norm_num

/-- Far out on the ends the orthogonal structure depends on the vector field of the end only. -/
theorem orthogonalStructure_ends (J G : Gram4) (v₁ v₀ : Fin 3 → ℍ[ℝ] → ℝ) (x : ℍ[ℝ]) :
    (∀ t ≤ -1, orthogonalStructure J G 0 1 v₁ v₀ t x = orthogonalPart (G t x) (timeTo (v₁ · x))) ∧
      ∀ t, 2 ≤ t → orthogonalStructure J G 0 1 v₁ v₀ t x =
        orthogonalPart (G t x) (timeTo (v₀ · x)) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [orthogonalStructure, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 0 - t),
      Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]
    simp
  · rw [orthogonalStructure, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1),
      Real.smoothTransition.zero_of_nonpos (by linarith : 0 - t ≤ 0)]
    simp

section Orthogonal

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
  {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} (c : CobordismData S a₁ a₀)
  {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} (j : AlmostComplexStructure S J₁ J₀)

/-- An almost complex structure that is orthogonal for the metric of the data is the orthogonal
structure that belongs to it. -/
theorem orthogonal_eq (hj : j.IsOrthogonal c.metric) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hS : (t, x) ∉ S) : j.orthogonal c.metric t x = j.toFun t x :=
  hj.orthogonal_eq hx hS

/-- **The orthogonal structure.**  For all data on a cobordism and each almost complex structure,
the orthogonal structure that belongs to it is, off the surface, an almost complex structure which
induces the orientation, and an isometry of the orbifold metric. -/
theorem orthogonal_isometry {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t, x) ∉ S) :
    j.orthogonal c.metric t x * j.orthogonal c.metric t x = -1 ∧
      IsPositive (j.orthogonal c.metric t x) ∧
      (j.orthogonal c.metric t x).transpose * c.metric t x * j.orthogonal c.metric t x =
        c.metric t x :=
  j.orthogonal_isometry c hx hS

/-- The orthogonal structure is smooth off the surface. -/
theorem contDiffOn_orthogonal (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => j.orthogonal c.metric p.1 (‖p.2‖⁻¹ • p.2) μ ν)
      {p | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1} :=
  j.contDiffOn_orthogonal c μ ν

/-- **The polar decomposition.**  Between the ends an almost complex structure is the orthogonal
structure that belongs to it times a positive self-adjoint endomorphism. -/
theorem exists_eq_orthogonal_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hS : (t, x) ∉ S) :
    ∃ H, j.toFun t x = j.orthogonal c.metric t x * H ∧ (c.metric t x * H).PosDef := by
  have e : j.orthogonal c.metric t x = orthogonalPart (c.metric t x) (j.toFun t x) := by
    rw [AlmostComplexStructure.orthogonal, orthogonalStructure,
      Real.smoothTransition.zero_of_nonpos (by linarith : 0 - t ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]
    simp
  rw [e]
  exact exists_polar (c.isOrbifoldMetricAlong.posDef hx hS) (j.isAlmostComplex.mul_self t x hx)
    (j.isAlmostComplex.isPositive t x hx)

end Orthogonal

/-- For auxiliary data of the Hopf link with the cone metric the structure of the field `e₁` is not
orthogonal; the orthogonal structure that belongs to it turns the planes orthogonal to the field by
a right angle for the cone metric, and is continuous on the orbifold. -/
theorem exists_structure_productCobordism {M : Form} (a : AuxData greatHopf M)
    (ha : a.metric = coneMetric hopfFn) :
    ∃ j : AlmostComplexStructure greatHopf.linkCylinder TangentFieldSanity.hopfField
      TangentFieldSanity.hopfField, j.IsOrthogonalPart a.productCobordism hopfJ :=
  ⟨_, TangentField.isOrthogonalPart_hopfJ ha TangentFieldSanity.hopfField_toFun⟩

/-- A property at the two ends does not constrain the middle: a step between the values `0` and
`1` is `0` on the incoming end and `1` on the outgoing one, and not the other way round. -/
theorem holdsAtEnds_step :
    HoldsAtEnds (fun t : ℝ => if t < 1 / 2 then 0 else 1) (· = (0 : ℕ)) (· = 1) ∧
      ¬HoldsAtEnds (fun t : ℝ => if t < 1 / 2 then 0 else 1) (· = (1 : ℕ)) (· = 0) := by
  refine ⟨⟨fun t ht => if_pos (by linarith), fun t ht => if_neg (by linarith)⟩, fun h => ?_⟩
  have h0 := h.1 0 le_rfl
  norm_num at h0

end CobordismSanity

end SingularInstanton

end
