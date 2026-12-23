/-
A tube end of a hyperbolic structure has lifted holonomies.
-/
import Canon.Lemmas.DehnSurgeryCompleteness.AxisIsometry
import Canon.Lemmas.DehnSurgeryCompleteness.TubeEnd
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspDeformationTube

/-!
# The lifted holonomies of a tube end

Near an end of a 3-manifold let the developing map of a hyperbolic structure cover a deleted
neighbourhood of a geodesic which the holonomies of the end preserve. The section of this covering
over the universal cover of the deleted neighbourhood is injective: otherwise the group of the end,
which is free abelian of rank two, would act on a cylinder by translations. So the generators of
this group lift to isometries of the universal cover, and these are translations along the geodesic
with rotations about it: otherwise their squares would translate one line.

## Main results

* `ComparisonTheorems.CompleteEnd.IsTubeSection.injOn`: the section is injective.
* `ComparisonTheorems.CompleteEnd.exists_isTubeEnd`: a tube end has lifted holonomies.
-/

open Set Topology Filter
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

noncomputable section

namespace ComparisonTheorems.CompleteEnd

/-- The coordinates `point k` of hyperbolic 3-space. -/
def pointHomeomorph (k : SL(2, ℂ)) : ℂ × ℝ ≃ₜ Hyperbolic.UpperHalfSpace where
  toFun := point k
  invFun q := ((k⁻¹ • q).z, Real.log (k⁻¹ • q).t)
  left_inv x := by
    have e : k⁻¹ • point k x = mk x.1 (Real.exp x.2) (Real.exp_pos _) := inv_smul_smul k _
    simp [e]
  right_inv q := (smul_eq_iff_eq_inv_smul k).2
    (Hyperbolic.UpperHalfSpace.ext rfl (Real.exp_log (Hyperbolic.UpperHalfSpace.t_pos _)))
  continuous_toFun := continuous_point k
  continuous_invFun := by
    have h := continuous_coords.comp (moebius k⁻¹).continuous
    exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).log fun q =>
      (Hyperbolic.UpperHalfSpace.t_pos _).ne')

/-- The universal cover of a deleted neighbourhood of a geodesic. -/
theorem isCoveringMapOn_point_exp (k : SL(2, ℂ)) (ρ : ℝ) :
    IsCoveringMapOn (fun x : {x : ℂ × ℝ | x.1.re < ρ + x.2} => point k (Complex.exp x.1.1, x.1.2))
      {q | (k⁻¹ • q).z ≠ 0 ∧ ‖(k⁻¹ • q).z‖ < Real.exp ρ * (k⁻¹ • q).t} := by
  have hT : IsOpen {q : ℂ × ℝ | ‖q.1‖ < Real.exp (ρ + q.2)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have e : {x : ℂ × ℝ | x.1.re < ρ + x.2} =
      (fun q : ℂ × ℝ => (Complex.exp q.1, q.2)) ⁻¹' {q : ℂ × ℝ | ‖q.1‖ < Real.exp (ρ + q.2)} := by
    ext x
    simp [Complex.norm_exp]
  rintro q ⟨hq0, hq⟩
  have hqT : (pointHomeomorph k).symm q ∈ {q : ℂ × ℝ | ‖q.1‖ < Real.exp (ρ + q.2)} := by
    show ‖(k⁻¹ • q).z‖ < Real.exp (ρ + Real.log (k⁻¹ • q).t)
    rwa [Real.exp_add, Real.exp_log (Hyperbolic.UpperHalfSpace.t_pos _)]
  have h := ((((isCoveringMapOn_prodMap_cexp ((pointHomeomorph k).symm q) hq0).restrictPreimage _
    hqT).subtypeVal_comp _ hT).homeomorph_comp (pointHomeomorph k)).comp_homeomorph (.setCongr e)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.to_isEvenlyCovered_preimage

/-- Adding the complex number `c` to the logarithm of the complex coordinate and its real part to
that of the height moves a point by the isometry of complex length `c`. -/
theorem point_exp_add (k : SL(2, ℂ)) (x : ℂ × ℝ) (c : ℂ) :
    point k (Complex.exp (x.1 + c), x.2 + c.re) =
      k • axial c (k⁻¹ • point k (Complex.exp x.1, x.2)) := by
  rw [point, point, inv_smul_smul]
  refine congrArg (k • ·) (Hyperbolic.UpperHalfSpace.ext ?_ ?_)
  · show Complex.exp (x.1 + c) = Complex.exp c * Complex.exp x.1
    rw [Complex.exp_add, mul_comm]
  · show Real.exp (x.2 + c.re) = Real.exp c.re * Real.exp x.2
    rw [Real.exp_add, mul_comm]

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {k : SL(2, ℂ)} {ρ : ℝ}
  {F : ℂ × ℝ → Hyperbolic.UpperHalfSpace}

namespace IsTubeSection

/-- The domain of a section is invariant under the translations along the geodesic and the rotations
about it. -/
theorem add_re_lt {x : ℂ × ℝ} (hx : x.1.re < ρ + x.2) (c : ℂ) :
    (x.1 + c).re < ρ + (x.2 + c.re) := by
  rw [Complex.add_re]
  linarith

/-- The domain of a section is connected. -/
theorem isPreconnected_setOf_re_lt (ρ : ℝ) : IsPreconnected {x : ℂ × ℝ | x.1.re < ρ + x.2} := by
  have h := (convex_halfSpace_lt (f := fun x : ℂ × ℝ => x.1.re - x.2)
    ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add, Complex.add_re]; ring,
      fun c x => by simp [mul_sub]⟩ ρ).isPreconnected
  simpa only [sub_lt_iff_lt_add] using h

/-- The section is continuous on the orbits of the translations along the geodesic and the rotations
about it. -/
theorem continuous_add (h : IsTubeSection P k ρ F) {x : ℂ × ℝ} (hx : x.1.re < ρ + x.2) :
    Continuous fun c : ℂ => F (x.1 + c, x.2 + c.re) :=
  h.continuousOn.comp_continuous (by fun_prop) (add_re_lt hx)

/-- The developed points of these orbits. -/
theorem dev_apply_add (h : IsTubeSection P k ρ F) {x : ℂ × ℝ} (hx : x.1.re < ρ + x.2) (c : ℂ) :
    P.dev (F (x.1 + c, x.2 + c.re)) = k • axial c (k⁻¹ • P.dev (F x)) := by
  rw [h.dev_apply x hx, ← point_exp_add]
  exact h.dev_apply (x.1 + c, x.2 + c.re) (add_re_lt hx c)

/-- **The action of the group of the end on the section.** A covering transformation whose holonomy
keeps the geodesic acts on the orbits of the translations along the geodesic and the rotations about
it by affine isometries of the plane. Either the fixed points of the linear part of this isometry
lie on a line, or the holonomy is a translation along the geodesic with a rotation. -/
theorem exists_smul_apply_add (h : IsTubeSection P k ρ F) {γ : S.Γ}
    (hγ : ∀ p : Hyperbolic.UpperHalfSpace, p.z = 0 → (k⁻¹ • P.hol γ (k • p)).z = 0) {x y : ℂ × ℝ}
    (hx : x.1.re < ρ + x.2) (hy : y.1.re < ρ + y.2) (hxy : γ • F x = F y) :
    ∃ (b : ℂ) (ε : ℂ →L[ℝ] ℂ), (∀ c, ε (ε c) = c) ∧
      (∀ c, γ • F (x.1 + c, x.2 + c.re) = F (x.1 + (b + ε c), x.2 + (b + ε c).re)) ∧
      ((∃ L, ∀ p, P.hol γ (k • p) = k • axial L p) ∨
        ∃ w : ℂ, ∀ c, ε c = c → ∃ r : ℝ, c = r * w) := by
  obtain ⟨hr, ε, hεε, hε, hL⟩ :=
    exists_apply_axial_eq (f := moebius k⁻¹ * P.hol γ * moebius k) hγ
  have hq : (moebius k⁻¹ * P.hol γ * moebius k) (k⁻¹ • P.dev (F x)) = k⁻¹ • P.dev (F y) := by
    show k⁻¹ • P.hol γ (k • k⁻¹ • P.dev (F x)) = _
    rw [smul_inv_smul, ← P.dev_apply, ← hxy]
  have hrad : ∀ z : ℂ × ℝ, z.1.re < ρ + z.2 →
      ThickTriangulation.radius (k⁻¹ • P.dev (F z)) = Real.exp (z.1.re - z.2) := fun z hz => by
    rw [h.dev_apply z hz, point, inv_smul_smul, ThickTriangulation.radius, mk_z, mk_t,
      Complex.norm_exp, Real.exp_sub]
  have hb : y.2 = x.2 + (y.1 - x.1).re := by
    have h1 := hr (k⁻¹ • P.dev (F x))
    rw [hq, hrad y hy, hrad x hx, Real.exp_eq_exp] at h1
    rw [Complex.sub_re]
    linarith
  have hadd : ∀ c, (x.1 + (y.1 - x.1 + c), x.2 + (y.1 - x.1 + c).re) = (y.1 + c, y.2 + c.re) :=
    fun c => by
      rw [hb, Complex.add_re]
      exact Prod.ext (by ring) (by ring)
  refine ⟨y.1 - x.1, ε, hεε, fun c => ?_, hL.imp ?_ id⟩
  · simp only [hadd]
    refine eqOn_of_dev_eqOn (P := P) isPreconnected_univ
      (f₁ := fun c : ℂ => γ • F (x.1 + c, x.2 + c.re))
      (f₂ := fun c : ℂ => F (y.1 + ε c, y.2 + (ε c).re)) ?_ ?_ (fun c _ => ?_) (mem_univ 0) ?_
      (mem_univ c)
    · exact (γ.1.continuous.comp (h.continuous_add hx)).continuousOn
    · exact ((h.continuous_add hy).comp ε.continuous).continuousOn
    · have h1 := hε c (k⁻¹ • P.dev (F x))
      rw [hq] at h1
      rw [h.dev_apply_add hy, ← h1, P.dev_apply, h.dev_apply_add hx]
      exact (smul_inv_smul k _).symm
    · simpa using hxy
  · rintro ⟨L, hL⟩
    exact ⟨L, fun p => inv_smul_eq_iff.1 (hL p)⟩

/-- **The section is injective** if the squares of the generators of the group of the end act on an
orbit as translations: otherwise it would be periodic, and this group would act on a cylinder by
translations. -/
theorem injOn (h : IsTubeSection P k ρ F) {m l : S.Γ} (hml : S.IsCuspGenerators m l) {x : ℂ × ℝ}
    (hx : x.1.re < ρ + x.2) {v w : ℂ}
    (hm : ∀ c, m • m • F (x.1 + c, x.2 + c.re) = F (x.1 + (c + v), x.2 + (c + v).re))
    (hl : ∀ c, l • l • F (x.1 + c, x.2 + c.re) = F (x.1 + (c + w), x.2 + (c + w).re)) :
    InjOn F {x | x.1.re < ρ + x.2} := by
  intro y hy y' hy' hyy'
  have h1 := (h.dev_apply y hy).symm.trans ((congrArg P.dev hyy').trans (h.dev_apply y' hy'))
  have h2 := Prod.mk.inj ((pointHomeomorph k).injective h1)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2.1
  by_contra hne
  have hn0 : n ≠ 0 := fun h0 => hne (Prod.ext (by rw [hn, h0]; simp) h2.2)
  have hre : ∀ z : ℂ × ℝ, (z.1 + n * (2 * Real.pi * Complex.I)).re = z.1.re := fun z => by simp
  have hper : ∀ z : ℂ × ℝ, z.1.re < ρ + z.2 →
      F (z.1 + n * (2 * Real.pi * Complex.I), z.2) = F z := fun z hz => by
    refine eqOn_of_dev_eqOn (P := P) (isPreconnected_setOf_re_lt ρ)
      (f₁ := fun z => F (z.1 + n * (2 * Real.pi * Complex.I), z.2)) ?_ h.continuousOn
      (fun z hz => ?_) hy' ?_ hz
    · exact h.continuousOn.comp (by fun_prop) fun z hz => (hre z).trans_lt hz
    · rw [h.dev_apply z hz, h.dev_apply _ ((hre z).trans_lt hz)]
      exact congrArg (fun w => point k (w, z.2)) (Complex.exp_periodic.int_mul n z.1)
    · show F (y'.1 + n * (2 * Real.pi * Complex.I), y'.2) = F y'
      rw [← hyy', ← hn, ← h2.2]
  refine false_of_apply_apply_eq_of_periodic hml (h.continuous_add hx) hm hl
    (θ := n * (2 * Real.pi)) (by positivity) fun c => ?_
  refine Eq.trans (congrArg F (Prod.ext ?_ ?_)) (hper (x.1 + c, x.2 + c.re) (add_re_lt hx c))
  · push_cast
    ring
  · simp

/-- An element of the group of the end does not act on an orbit by an affine isometry whose linear
part has its fixed points on a line: this line would contain the translations that the squares of
the generators induce. -/
theorem false_of_forall_smul_apply_add (h : IsTubeSection P k ρ F) {m l : S.Γ}
    (hml : S.IsCuspGenerators m l) {x : ℂ × ℝ} (hx : x.1.re < ρ + x.2) {v w : ℂ}
    (hm : ∀ c, m • m • F (x.1 + c, x.2 + c.re) = F (x.1 + (c + v), x.2 + (c + v).re))
    (hl : ∀ c, l • l • F (x.1 + c, x.2 + c.re) = F (x.1 + (c + w), x.2 + (c + w).re)) {γ : S.Γ}
    (hγm : Commute γ m) (hγl : Commute γ l) {b : ℂ} {ε : ℂ →L[ℝ] ℂ}
    (hγ : ∀ c, γ • F (x.1 + c, x.2 + c.re) = F (x.1 + (b + ε c), x.2 + (b + ε c).re)) {u : ℂ}
    (hu : ∀ c, ε c = c → ∃ r : ℝ, c = r * u) : False := by
  have hinj : ∀ {c c' : ℂ}, F (x.1 + c, x.2 + c.re) = F (x.1 + c', x.2 + c'.re) → c = c' :=
    fun {c c'} hcc => add_left_cancel (congrArg Prod.fst
      (h.injOn hml hx hm hl (add_re_lt hx c) (add_re_lt hx c') hcc))
  have key : ∀ {δ : S.Γ} {v : ℂ}, Commute γ δ →
      (∀ c, δ • δ • F (x.1 + c, x.2 + c.re) = F (x.1 + (c + v), x.2 + (c + v).re)) → ε v = v :=
    fun {δ v} hγδ hδ => by
      have h1 : γ • δ • δ • F (x.1 + 0, x.2 + (0 : ℂ).re) =
          δ • δ • γ • F (x.1 + 0, x.2 + (0 : ℂ).re) := by
        simp only [← mul_smul]
        rw [(hγδ.mul_right hγδ).eq, mul_assoc]
      rw [hδ, hγ, hγ, hδ] at h1
      have h2 := hinj h1
      rwa [zero_add, map_zero, add_zero, add_right_inj] at h2
  obtain ⟨r, rfl⟩ := hu v (key hγm hm)
  obtain ⟨s, rfl⟩ := hu w (key hγl hl)
  refine false_of_apply_apply_eq hml (Q := fun t : ℝ => F (x.1 + t * u, x.2 + (t * u : ℂ).re))
    ((h.continuous_add hx).comp (by fun_prop)) (x := r) (y := s) (fun t => ?_) fun t => ?_
  · have h1 := hm (t * u)
    rw [← add_mul, ← Complex.ofReal_add] at h1
    exact h1
  · have h1 := hl (t * u)
    rw [← add_mul, ← Complex.ofReal_add] at h1
    exact h1

/-- A covering transformation whose holonomy is a translation along the geodesic with a rotation
acts on the section as the lift of this isometry. -/
theorem exists_forall_smul_apply (h : IsTubeSection P k ρ F) {γ : S.Γ} {L : ℂ}
    (hL : ∀ p, P.hol γ (k • p) = k • axial L p) {x : ℂ × ℝ} (hx : x.1.re < ρ + x.2) {b : ℂ}
    (hb : γ • F x = F (x.1 + b, x.2 + b.re)) :
    (∀ p, P.hol γ (k • p) = k • axial b p) ∧
      ∀ y : ℂ × ℝ, y.1.re < ρ + y.2 → γ • F y = F (y.1 + b, y.2 + b.re) := by
  have hdev : ∀ y, P.dev (γ • F y) = k • axial L (k⁻¹ • P.dev (F y)) := fun y => by
    rw [P.dev_apply, ← hL, smul_inv_smul]
  have h1 := hdev x
  rw [hb, h.dev_apply_add hx, smul_left_cancel_iff] at h1
  have hz : (k⁻¹ • P.dev (F x)).z ≠ 0 := by
    rw [h.dev_apply x hx, point, inv_smul_smul]
    exact Complex.exp_ne_zero _
  have h2 : Complex.exp b = Complex.exp L := mul_right_cancel₀ hz (congrArg (·.z) h1)
  have h3 : Real.exp b.re = Real.exp L.re :=
    mul_right_cancel₀ (Hyperbolic.UpperHalfSpace.t_pos _).ne' (congrArg (·.t) h1)
  have h4 : ∀ p, axial L p = axial b p := fun p => Hyperbolic.UpperHalfSpace.ext
    (congrArg (· * p.z) h2.symm) (congrArg (· * p.t) h3.symm)
  refine ⟨fun p => by rw [hL, h4], fun y hy => ?_⟩
  refine eqOn_of_dev_eqOn (P := P) (isPreconnected_setOf_re_lt ρ) (f₁ := fun y => γ • F y)
    (f₂ := fun y => F (y.1 + b, y.2 + b.re)) (γ.1.continuous.comp_continuousOn h.continuousOn)
    (h.continuousOn.comp (by fun_prop) fun y hy => add_re_lt hy b) (fun y hy => ?_) hx hb hy
  rw [hdev, h4, h.dev_apply_add hy]

/-- A section develops onto the deleted neighbourhood of the geodesic. -/
theorem range_dev_comp (h : IsTubeSection P k ρ F) :
    (range fun x : {x : ℂ × ℝ | x.1.re < ρ + x.2} => P.dev (F x)) =
      {q | (k⁻¹ • q).z ≠ 0 ∧ ‖(k⁻¹ • q).z‖ < Real.exp ρ * (k⁻¹ • q).t} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    have e : k⁻¹ • P.dev (F x) =
        Hyperbolic.UpperHalfSpace.mk (Complex.exp x.1.1) (Real.exp x.1.2) (Real.exp_pos _) := by
      rw [h.dev_apply x x.2, point, inv_smul_smul]
    rw [mem_ofPred_eq, e, mk_z, mk_t, Complex.norm_exp, ← Real.exp_add, Real.exp_lt_exp]
    exact ⟨Complex.exp_ne_zero _, x.2⟩
  · rintro ⟨h0, hq⟩
    have hx : (Complex.log (k⁻¹ • q).z).re < ρ + Real.log (k⁻¹ • q).t := by
      rw [Complex.log_re, ← Real.exp_lt_exp, Real.exp_log (norm_pos_iff.2 h0), Real.exp_add,
        Real.exp_log (Hyperbolic.UpperHalfSpace.t_pos _)]
      exact hq
    refine ⟨⟨(Complex.log (k⁻¹ • q).z, Real.log (k⁻¹ • q).t), hx⟩, ?_⟩
    refine (h.dev_apply _ hx).trans ((smul_eq_iff_eq_inv_smul k).2
      (Hyperbolic.UpperHalfSpace.ext (Complex.exp_log h0)
        (Real.exp_log (Hyperbolic.UpperHalfSpace.t_pos _))))

/-- An injective section is a homeomorphism onto an open set, which the developing map sends onto
the deleted neighbourhood of the geodesic as a covering map. -/
theorem isOpenEmbedding (h : IsTubeSection P k ρ F) (hF : InjOn F {x | x.1.re < ρ + x.2}) :
    IsOpenEmbedding (fun x : {x : ℂ × ℝ | x.1.re < ρ + x.2} => F x) ∧
      IsCoveringMapOn ((range fun x : {x : ℂ × ℝ | x.1.re < ρ + x.2} => F x).domRestrict P.dev)
        {q | (k⁻¹ • q).z ≠ 0 ∧ ‖(k⁻¹ • q).z‖ < Real.exp ρ * (k⁻¹ • q).t} := by
  have hcov := isCoveringMapOn_point_exp k ρ
  have e : (fun x : {x : ℂ × ℝ | x.1.re < ρ + x.2} => point k (Complex.exp x.1.1, x.1.2)) =
      P.dev ∘ fun x : {x : ℂ × ℝ | x.1.re < ρ + x.2} => F x :=
    funext fun x => (h.dev_apply x x.2).symm
  rw [e] at hcov
  have hemb : IsOpenEmbedding (fun x : {x : ℂ × ℝ | x.1.re < ρ + x.2} => F x) := by
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective (IsLocalHomeomorph.of_comp (g := P.dev)
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 ?_)
      (Checks.MetricCompleteness.isLocalHomeomorph_dev P) h.continuousOn.domRestrict) hF.injective
    exact preimage_eq_univ_iff.2 h.range_dev_comp.subset ▸ hcov.isLocalHomeomorphOn
  exact ⟨hemb, (IsCoveringMapOn.comp_homeomorph_iff hemb.isEmbedding.toHomeomorph).1 hcov⟩

end IsTubeSection

/-- **A tube end has lifted holonomies.** Near a cusp of the complete structure `S`, with generators
`m` and `l`, let the developing map of `P` cover a deleted neighbourhood of a geodesic `A` that the
holonomies of `m` and `l` preserve. Then these holonomies are translations along `A` with rotations
about `A`, and the developing map near the end lifts to the universal cover of this neighbourhood,
so that the angles of rotation are real numbers. -/
theorem exists_isTubeEnd {m l : S.Γ} (h : S.IsCuspGenerators m l)
    {N A : Set Hyperbolic.UpperHalfSpace} {r : ℝ} {g₁ g₂ : SL(2, ℂ)}
    (hNm : (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) '' N = N) (hN2 : horoball g₂ ⊆ N)
    (hN1 : N ⊆ horoball g₁) (hA : IsGeodesicLine A) (hAm : P.hol m '' A = A)
    (hAl : P.hol l '' A = A) (himg : P.dev '' N = Metric.thickening r A \ A)
    (hcov : IsCoveringMapOn (N.domRestrict P.dev) (P.dev '' N)) :
    ∃ u v, P.IsTubeEnd m l u v := by
  obtain ⟨g, z₁, z₂, hz, hm, hl, -⟩ := id h
  have hz₁ : z₁ ≠ 0 := hz.ne_zero 0
  obtain ⟨-, -, T, hT, -, hN⟩ := exists_forall_lt_t hz₁ hm hN2 hN1 hNm
  obtain ⟨k, rfl⟩ := (Geodesic.verticalLine_or_halfCircle_iff A).1 hA
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Hyperbolic.UpperHalfSpace, T < p₀.t :=
    ⟨mk 0 (T + 1) (by linarith), lt_add_one T⟩
  obtain ⟨ρ, F, hF, hFN, ⟨x₀, hx₀, hFx₀⟩, hNρ⟩ := exists_isTubeSection himg hcov (hN p₀ hp₀)
  have hhigh : ∀ p, T < p.t → ∃ x : ℂ × ℝ, x.1.re < ρ + x.2 ∧ F x = g • p := fun p hp =>
    hF.exists_apply_eq_smul hT (fun p hp => hNρ _ (hN p hp)) hp₀ hp ⟨x₀, hx₀, hFx₀⟩
  have hml : Commute m l := Subtype.ext (commute_of_shift hm hl).eq
  have key : ∀ {γ : S.Γ} {b : ℂ},
      (∀ p, (γ : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift b p) →
      P.hol γ '' ((fun p : Hyperbolic.UpperHalfSpace => k • p) '' {p | p.z = 0}) =
        (fun p => k • p) '' {p | p.z = 0} →
      ∃ (b : ℂ) (ε : ℂ →L[ℝ] ℂ), (∀ c, ε (ε c) = c) ∧
        (∀ c, γ • F (x₀.1 + c, x₀.2 + c.re) = F (x₀.1 + (b + ε c), x₀.2 + (b + ε c).re)) ∧
        ((∃ L, ∀ p, P.hol γ (k • p) = k • axial L p) ∨
          ∃ w : ℂ, ∀ c, ε c = c → ∃ r : ℝ, c = r * w) := fun {γ b} hγ hγA => by
    obtain ⟨y, hy, hFy⟩ := hhigh (shift b p₀) hp₀
    refine hF.exists_smul_apply_add (fun p hp => ?_) hx₀ hy
      ((congrArg (γ • ·) hFx₀).trans ((hγ p₀).trans hFy.symm))
    obtain ⟨q, hq, hqp⟩ := hγA.subset (mem_image_of_mem _ (mem_image_of_mem _ hp))
    rw [← hqp]
    exact (congrArg Hyperbolic.UpperHalfSpace.z (inv_smul_smul k q)).trans hq
  obtain ⟨b₁, ε₁, hε₁, hb₁, hL₁⟩ := key hm hAm
  obtain ⟨b₂, ε₂, hε₂, hb₂, hL₂⟩ := key hl hAl
  -- the squares of the generators translate the orbit of `x₀`
  have hsq : ∀ {γ : S.Γ} {b : ℂ} {ε : ℂ →L[ℝ] ℂ}, (∀ c, ε (ε c) = c) →
      (∀ c, γ • F (x₀.1 + c, x₀.2 + c.re) = F (x₀.1 + (b + ε c), x₀.2 + (b + ε c).re)) → ∀ c,
        γ • γ • F (x₀.1 + c, x₀.2 + c.re) =
          F (x₀.1 + (c + (b + ε b)), x₀.2 + (c + (b + ε b)).re) := fun {γ b ε} hε hb c => by
    have e : b + ε (b + ε c) = c + (b + ε b) := by
      rw [map_add, hε]
      ring
    rw [hb, hb, e]
  have hinj := hF.injOn h hx₀ (hsq hε₁ hb₁) (hsq hε₂ hb₂)
  obtain ⟨L₁, hL₁⟩ := hL₁.resolve_right fun ⟨u, hu⟩ => hF.false_of_forall_smul_apply_add h hx₀
    (hsq hε₁ hb₁) (hsq hε₂ hb₂) (Commute.refl m) hml hb₁ hu
  obtain ⟨L₂, hL₂⟩ := hL₂.resolve_right fun ⟨u, hu⟩ => hF.false_of_forall_smul_apply_add h hx₀
    (hsq hε₁ hb₁) (hsq hε₂ hb₂) hml.symm (Commute.refl l) hb₂ hu
  obtain ⟨hm₁, hm₂⟩ := hF.exists_forall_smul_apply hL₁ hx₀ (b := b₁) (by simpa using hb₁ 0)
  obtain ⟨hl₁, hl₂⟩ := hF.exists_forall_smul_apply hL₂ hx₀ (b := b₂) (by simpa using hb₂ 0)
  -- the section is a homeomorphism onto its image
  have hdev : {q | (k⁻¹ • q).z ≠ 0 ∧ ‖(k⁻¹ • q).z‖ < Real.exp ρ * (k⁻¹ • q).t} = P.dev '' N := by
    refine Subset.antisymm ?_ (image_subset_iff.2 hNρ)
    rw [← hF.range_dev_comp]
    exact range_subset_iff.2 fun x => mem_image_of_mem _ (hFN x x.2)
  obtain ⟨hemb, hcov'⟩ := hF.isOpenEmbedding hinj
  obtain ⟨G, hGF⟩ : ∃ G : {x : ℂ × ℝ | x.1.re < ρ + x.2} → Hyperbolic.UpperHalfSpace,
    G = fun x => F x.1 := ⟨_, rfl⟩
  have hGx : ∀ x, G x = F x := congrFun hGF
  rw [← hGF] at hemb hcov'
  obtain ⟨ζ, hζ, hζG⟩ : ∃ ζ : Hyperbolic.UpperHalfSpace → ℂ,
      ContinuousOn ζ (range G) ∧ ∀ x, ζ (G x) = x.1.1 := by
    have hne : Nonempty {x : ℂ × ℝ | x.1.re < ρ + x.2} := ⟨⟨x₀, hx₀⟩⟩
    have hinv := Function.leftInverse_invFun hemb.injective
    refine ⟨fun p => (Function.invFun G p).1.1, continuousOn_iff_continuous_domRestrict.2 ?_,
      fun x => congrArg (·.1.1) (hinv x)⟩
    refine (continuous_fst.comp (continuous_subtype_val.comp
      hemb.isEmbedding.toHomeomorph.symm.continuous)).congr ?_
    rintro ⟨_, x, rfl⟩
    exact congrArg (·.1.1)
      ((hemb.isEmbedding.toHomeomorph.symm_apply_apply x).trans (hinv x).symm)
  have hdev' : P.dev '' range G = P.dev '' N := by
    rw [← hdev, ← hF.range_dev_comp, ← range_comp, hGF]
    rfl
  have hG : ∀ {γ : S.Γ} {b : ℂ},
      (∀ y : ℂ × ℝ, y.1.re < ρ + y.2 → γ • F y = F (y.1 + b, y.2 + b.re)) →
      ∀ x : {x : ℂ × ℝ | x.1.re < ρ + x.2}, (γ : Hyperbolic.UpperHalfSpace ≃ᵢ _) (G x) =
        G ⟨(x.1.1 + b, x.1.2 + b.re), IsTubeSection.add_re_lt x.2 b⟩ := fun {γ b} hγ x => by
    rw [hGx, hGx]
    exact hγ x x.2
  have himage : ∀ {γ : S.Γ} {b : ℂ},
      (∀ y : ℂ × ℝ, y.1.re < ρ + y.2 → γ • F y = F (y.1 + b, y.2 + b.re)) →
      (γ : Hyperbolic.UpperHalfSpace ≃ᵢ _) '' range G = range G := fun {γ b} hγ => by
    refine Subset.antisymm (image_subset_iff.2 (range_subset_iff.2 fun x => ?_))
      (range_subset_iff.2 fun x => ?_)
    · exact ⟨_, (hG hγ x).symm⟩
    · refine ⟨_, mem_range_self ⟨(x.1.1 + -b, x.1.2 + (-b).re), IsTubeSection.add_re_lt x.2 (-b)⟩,
        (hG hγ _).trans (congrArg G (Subtype.ext (Prod.ext ?_ ?_)))⟩
      · exact neg_add_cancel_right _ _
      · simp
  refine ⟨b₁, b₂, g₁, g * dilationMatrix (T + 1) (by linarith), k, r, range G, ζ, ?_,
    (range_subset_iff.2 fun x => ?_).trans hN1, himage hm₂, himage hl₂, hdev'.trans himg, ?_,
    fun p => ⟨hm₁ p, hl₁ p⟩, hζ, ?_, ?_⟩
  · rw [horoball_mul_dilationMatrix]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, hx, hFx⟩ := hhigh p ((lt_add_one T).trans hp)
    exact ⟨⟨x, hx⟩, (hGx _).trans hFx⟩
  · rw [hGx]
    exact hFN x x.2
  · rw [hdev', ← hdev]
    exact hcov'
  · rintro _ ⟨x, rfl⟩
    rw [hζG, hGx, hF.dev_apply x x.2, point, inv_smul_smul]
    rfl
  · rintro _ ⟨x, rfl⟩
    rw [hG hm₂, hG hl₂, hζG, hζG, hζG]
    exact ⟨rfl, rfl⟩

end ComparisonTheorems.CompleteEnd
