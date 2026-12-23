/-
The cells of the canonical decomposition are dual to the vertices of the Ford domain.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.SiteCells.Segment
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CanonicalCells

/-!
# The Ford domain and the canonical decomposition

Neighbourhoods of the cusps of a hyperbolic manifold lift to horoballs. Each of these has a
component of the Ford domain, the convex set of the points that are at least as close to it as to
every other. A vertex of the Ford domain has a dual cell, whose ideal vertices are the centres of
the horoballs nearest to it. These are the cells of the canonical decomposition, which is defined
by a convex hull in the light cone.

## Main results

* `Checks.FordDomain.isCanonicalCell_iff`: the canonical cells are the duals of the vertices of
  the Ford domain.
-/

noncomputable section

open Set Metric Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure
open SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint

namespace Checks.FordDomain

/-- The point `v` is a vertex of the convex set `F`: it does not lie between two other points of
the set. -/
def IsVertexOf (F : Set UpperHalfSpace) (v : UpperHalfSpace) : Prop :=
  v ∈ F ∧ ∀ p ∈ F, ∀ q ∈ F, dist p v + dist v q = dist p q → p = v ∨ q = v

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {k : ℕ}
  (g : Fin k → SL(2, ℂ))

/-- The lifts of the neighbourhoods of the cusps: the translates of the horoballs with coordinates
`g i`. -/
def lifts : Set (Set UpperHalfSpace) := {H | ∃ i, ∃ γ ∈ S.Γ, γ '' horoball (g i) = H}

/-- The component of the Ford domain at `H`: the points at least as close to it as to each
lift. -/
def component (H : Set UpperHalfSpace) : Set UpperHalfSpace :=
  {p | ∀ H' ∈ lifts S g, infDist p H ≤ infDist p H'}

/-- The ideal vertices of the cell dual to the point `v`: the centres of the lifts nearest to
it. -/
def dualVertices (v : UpperHalfSpace) : Set (OnePoint ℂ) :=
  {p | ∃ G, horoball G ∈ lifts S g ∧ v ∈ component S g (horoball G) ∧ moebiusAtInfinity G ∞ = p}

/-- A vector of determinant zero that is orthogonal to a point is zero. -/
theorem eq_zero_of_polar_ofPoint_eq_zero {p : UpperHalfSpace} {y : Space}
    (h : polar (ofPoint p) y = 0) (hq : quad y = 0) : y = 0 := by
  by_contra hy
  have key : ∀ z : Space, z ≠ 0 → polar (ofPoint p) z = 0 → quad z = 0 → ¬0 ≤ z.1 + z.2.1 := by
    intro z hz h0 hz0 hs
    have hn : z.1 * z.2.1 = Complex.normSq z.2.2 := sub_eq_zero.1 hz0
    have hn' := Complex.normSq_nonneg z.2.2
    exact (polar_pos (ofPoint_mem_future p) ⟨by nlinarith, by nlinarith, hz0.ge⟩ hz).ne' h0
  rcases le_total 0 (y.1 + y.2.1) with hs | hs
  · exact key y hy h hq hs
  · refine key (-y) (neg_ne_zero.2 hy) (by rw [map_neg, h, neg_zero])
      (by rw [← neg_one_smul ℝ, quad_smul, hq, mul_zero]) ?_
    rw [Prod.fst_neg, Prod.snd_neg, Prod.fst_neg]
    linarith

/-- The vector of a point between two others is a combination of their vectors. -/
theorem sinh_smul_ofPoint {p v q : UpperHalfSpace} (h : dist p v + dist v q = dist p q) :
    Real.sinh (dist p q) • ofPoint v =
      Real.sinh (dist v q) • ofPoint p + Real.sinh (dist p v) • ofPoint q := by
  have hpv := polar_ofPoint v p
  have hvq := polar_ofPoint v q
  have hpq := polar_ofPoint p q
  have hs := Real.sinh_add (dist p v) (dist v q)
  have hc := Real.cosh_add (dist p v) (dist v q)
  have h1 := Real.cosh_sq (dist p v)
  have h2 := Real.cosh_sq (dist v q)
  rw [dist_comm v p] at hpv
  rw [h] at hs hc
  refine (sub_eq_zero.1 (eq_zero_of_polar_ofPoint_eq_zero (p := v) ?_ ?_)).symm
  · simp only [map_add, map_sub, map_smul, smul_eq_mul, polar_self, quad_ofPoint, hpv, hvq, hs]
    ring
  · refine (mul_eq_zero.1 ((polar_self _).symm.trans ?_)).resolve_left two_ne_zero
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, polar_self, quad_ofPoint,
      polar_comm (ofPoint q) (ofPoint p), polar_comm (ofPoint p) (ofPoint v),
      polar_comm (ofPoint q) (ofPoint v), hpv, hvq, hpq, hs, hc]
    linear_combination
      -2 * Real.sinh (dist v q) ^ 2 * h1 - 2 * Real.sinh (dist p v) ^ 2 * h2

/-- A point whose vector is a combination of the vectors of two others lies between them. -/
theorem dist_add_dist_eq {p v q : UpperHalfSpace} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ofPoint v = a • ofPoint p + b • ofPoint q) : dist p v + dist v q = dist p q := by
  set c := Real.cosh (dist p q) with hc
  have hpq : polar (ofPoint p) (ofPoint q) = 2 * c := polar_ofPoint p q
  have h1 : Real.cosh (dist p v) = a + b * c := by
    have := polar_ofPoint p v
    rw [h, map_add, map_smul, map_smul, polar_self, quad_ofPoint, hpq] at this
    simp only [smul_eq_mul] at this
    linarith
  have h2 : Real.cosh (dist v q) = a * c + b := by
    have := polar_ofPoint v q
    rw [h, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, polar_self, quad_ofPoint, hpq] at this
    simp only [smul_eq_mul] at this
    linarith
  have h3 : a ^ 2 + b ^ 2 + 2 * a * b * c = 1 := by
    have := quad_ofPoint v
    rw [h, quad_add, quad_smul, quad_smul, quad_ofPoint, quad_ofPoint, map_smul, map_smul,
      LinearMap.smul_apply, hpq] at this
    simp only [smul_eq_mul] at this
    linarith
  have hs := Real.sinh_nonneg_iff.2 (dist_nonneg (x := p) (y := q))
  have hs2 := Real.cosh_sq (dist p q)
  have h4 : Real.sinh (dist p v) = b * Real.sinh (dist p q) := by
    refine (pow_left_inj₀ (Real.sinh_nonneg_iff.2 dist_nonneg) (mul_nonneg hb hs) two_ne_zero).1 ?_
    rw [Real.sinh_sq, h1]
    linear_combination b ^ 2 * hs2 + h3
  have h5 : Real.sinh (dist v q) = a * Real.sinh (dist p q) := by
    refine (pow_left_inj₀ (Real.sinh_nonneg_iff.2 dist_nonneg) (mul_nonneg ha hs) two_ne_zero).1 ?_
    rw [Real.sinh_sq, h2]
    linear_combination a ^ 2 * hs2 + h3
  have h6 : Real.cosh (dist p v + dist v q) = c := by
    rw [Real.cosh_add, h1, h2, h4, h5]
    linear_combination c * h3 - a * b * hs2
  have h7 := (Real.cosh_le_cosh.1 h6.le).antisymm (Real.cosh_le_cosh.1 h6.ge)
  rwa [abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg), abs_of_nonneg dist_nonneg] at h7

/-- The distance from a horoball is the logarithm of the value of its vector, or zero. -/
theorem infDist_horoball (G : SL(2, ℂ)) (p : UpperHalfSpace) :
    infDist p (horoball G) = max 0 (Real.log (polar (horoballVector G) (ofPoint p))) := by
  obtain ⟨q, rfl⟩ : ∃ q, G • q = p := ⟨G⁻¹ • p, smul_inv_smul G p⟩
  rw [polar_horoballVector, one_div, Real.log_inv, horoball, infDist_image (isometry_smul _ G)]
  have hne : {r : UpperHalfSpace | 1 < r.t}.Nonempty := ⟨.mk 0 2 two_pos, one_lt_two (α := ℝ)⟩
  refine le_antisymm ?_ ((le_infDist hne).2 fun r hr => max_le dist_nonneg ?_)
  · rcases lt_or_ge 1 q.t with hq | hq
    · rw [infDist_zero_of_mem (s := {r : UpperHalfSpace | 1 < r.t}) hq]
      exact le_max_left _ _
    · refine (le_of_forall_pos_le_add fun ε hε => ?_).trans (le_max_right _ _)
      refine (infDist_le_dist_of_mem (y := .mk q.z (Real.exp ε) (Real.exp_pos ε))
        (Real.one_lt_exp_iff.2 hε)).trans (le_of_eq ?_)
      rw [show dist q (.mk q.z (Real.exp ε) (Real.exp_pos ε)) = _ from
        dist_mk_mk_of_z_eq q.z q.t_pos (Real.exp_pos ε), Real.log_div (Real.exp_pos ε).ne'
        q.t_pos.ne', Real.log_exp, abs_of_nonneg, sub_eq_neg_add]
      linarith [Real.log_nonpos q.t_pos.le hq]
  · have h1 := (neg_abs_le _).trans' (neg_le_neg (UpperHalfSpace.abs_log_t_sub_log_t_le q r))
    linarith [Real.log_pos hr]

variable {S g} {hΓ : S.Γ ≤ orientationPreserving}

/-- The sites are the vectors of the lifts. -/
theorem exists_mem_lifts (u : CuspSite hΓ g) :
    ∃ G, horoball G ∈ lifts S g ∧ u.vec = horoballVector G := by
  obtain ⟨i, A, hA, e⟩ := exists_eq_horoballVector u
  exact ⟨A * g i, ⟨i, _, hA, moebius_image_horoball A (g i)⟩, e⟩

/-- Every lift belongs to a site. -/
theorem exists_vec_eq_horoballVector {G : SL(2, ℂ)} (hG : horoball G ∈ lifts S g) :
    ∃ u : CuspSite hΓ g, u.vec = horoballVector G := by
  obtain ⟨i, γ, hγ, e⟩ := hG
  obtain ⟨A, rfl⟩ := MonoidHom.mem_range.1 (hΓ hγ)
  obtain ⟨u, hu⟩ := exists_vec_eq (hΓ := hΓ) i hγ
  refine ⟨u, hu.trans ?_⟩
  rw [moebius_image_horoball] at e
  rw [← ofMatrix_toMatrix (horoballVector G), ← ofMatrix_toMatrix (horoballVector (A * g i)),
    toMatrix_horoballVector, toMatrix_horoballVector, lightConePoint_eq_of_horoball_eq e]

variable {m l : Fin k → S.Γ} {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b)

include h in
/-- The component at a lift consists of the points at which its site has the least value. -/
theorem mem_component_iff {u : CuspSite hΓ g} {G : SL(2, ℂ)} (hu : u.vec = horoballVector G)
    {p : UpperHalfSpace} : p ∈ component S g (horoball G) ↔
      ∀ w : CuspSite hΓ g, polar u.vec (ofPoint p) ≤ polar w.vec (ofPoint p) := by
  have hpos : ∀ w : CuspSite hΓ g, 0 < polar w.vec (ofPoint p) := fun w =>
    (polar_comm _ _).trans_gt (polar_pos (ofPoint_mem_future p) (vec_cuspSite_mem w).1
      (vec_cuspSite_mem w).2.1)
  constructor
  · intro hp w
    obtain ⟨G', hG', hw⟩ := exists_mem_lifts w
    have := hp _ hG'
    rw [infDist_horoball, infDist_horoball, ← hu, ← hw] at this
    by_contra! hlt
    have hlog := Real.log_lt_log (hpos w) hlt
    have h1 : polar u.vec (ofPoint p) ≤ 1 := by
      by_contra! h1
      have := (le_max_right _ _).trans this
      rcases le_max_iff.1 this with h2 | h2
      · exact (Real.log_pos h1).not_ge h2
      · exact hlog.not_ge h2
    have h2 := one_le_polar_cuspSite h (v := u) (v' := w) fun e => hlt.ne (by rw [e])
    have h3 := polar_le_polar_mul_polar (vec_cuspSite_mem u).1 (vec_cuspSite_mem w).1
      (ofPoint_mem_future p) (quad_ofPoint p)
    nlinarith [hpos w, hpos u]
  · rintro hp H ⟨i, γ, hγ, rfl⟩
    obtain ⟨A, rfl⟩ := MonoidHom.mem_range.1 (hΓ hγ)
    obtain ⟨w, hw⟩ := exists_vec_eq (hΓ := hΓ) i hγ
    rw [moebius_image_horoball, infDist_horoball, infDist_horoball, ← hu, ← hw]
    exact max_le_max le_rfl (Real.log_le_log (hpos u) (hp w))

variable (hk : 0 < k) {x : Space} {v : UpperHalfSpace} {c : ℝ}

/-- The lifts nearest to a point are those of the sites in contact with its vector. -/
theorem mem_component_iff_mem_contact (hc : 0 < c) (hx : c • ofPoint v = x)
    (hs : IsSupport (cuspSites (hΓ := hΓ) hk h) x)
    (hne : (contact (cuspSites (hΓ := hΓ) hk h) x).Nonempty) {u : CuspSite hΓ g} {G : SL(2, ℂ)}
    (hu : u.vec = horoballVector G) :
    v ∈ component S g (horoball G) ↔ u ∈ contact (cuspSites (hΓ := hΓ) hk h) x := by
  have hval : ∀ w : CuspSite hΓ g,
      (cuspSites (hΓ := hΓ) hk h).value w x = c * polar w.vec (ofPoint v) := fun w => by
    rw [← hx, map_smul, smul_eq_mul]
    rfl
  rw [mem_component_iff h hu]
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := hne
    refine le_antisymm ?_ (hs u)
    rw [← mem_contact.1 hw, hval, hval]
    exact mul_le_mul_of_nonneg_left (hv w) hc.le
  · intro hu' w
    have := (mem_contact.1 hu').trans_le (hs w)
    rw [hval, hval] at this
    exact le_of_mul_le_mul_left this hc

/-- The centres of the lifts nearest to a point are the ideal points of the sites in contact with
its vector. -/
theorem dualVertices_eq (hc : 0 < c) (hx : c • ofPoint v = x)
    (hs : IsSupport (cuspSites (hΓ := hΓ) hk h) x)
    (hne : (contact (cuspSites (hΓ := hΓ) hk h) x).Nonempty) :
    dualVertices S g v = cellPoints (hΓ := hΓ) h hk x := by
  ext p
  constructor
  · rintro ⟨G, hG, hv, rfl⟩
    obtain ⟨u, hu⟩ := exists_vec_eq_horoballVector (hΓ := hΓ) hG
    exact ⟨u, (mem_component_iff_mem_contact h hk hc hx hs hne hu).1 hv, cuspPoint_eq hu⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨G, hG, hu'⟩ := exists_mem_lifts u
    exact ⟨G, hG, (mem_component_iff_mem_contact h hk hc hx hs hne hu').2 hu,
      (cuspPoint_eq hu').symm⟩

/-- The vertices of the component at a lift are the points whose sites in contact span. -/
theorem isVertexOf_iff (hc : 0 < c) (hx : c • ofPoint v = x)
    (hs : IsSupport (cuspSites (hΓ := hΓ) hk h) x) {u : CuspSite hΓ g}
    (hu : u ∈ contact (cuspSites (hΓ := hΓ) hk h) x) {G : SL(2, ℂ)}
    (hG : u.vec = horoballVector G) : IsVertexOf (component S g (horoball G)) v ↔
      IsVertex (cuspSites (hΓ := hΓ) hk h) x := by
  constructor
  · rintro ⟨-, hv⟩
    refine ⟨hs, ?_⟩
    by_contra htop
    obtain ⟨φ, hφ, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (R := ℝ) (M := Space)
      (Ne.lt_top htop) inferInstance
    obtain ⟨d, rfl⟩ := exists_polar_eq φ
    have hd0 : d ≠ 0 := fun e => hφ (by rw [e, map_zero])
    have hd : ∀ w ∈ contact (cuspSites (hΓ := hΓ) hk h) x,
        (cuspSites (hΓ := hΓ) hk h).value w d = 0 := fun w hw => (polar_comm _ _).trans
      ((Submodule.mem_bot ℝ).1 (hφW.le (Submodule.mem_map_of_mem
        (Submodule.subset_span ⟨w, hw, rfl⟩))))
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((((hs.eventually_add_smul fun w hw => (hd w hw).ge).and
      (hs.eventually_add_smul (d := -d) fun w hw => by rw [map_neg, hd w hw, neg_zero])).filter_mono
        (nhdsWithin_mono _ Ioi_subset_Ici_self)).and
          (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    have key : ∀ e : Space, (cuspSites (hΓ := hΓ) hk h).value u e = 0 → e ≠ 0 →
        IsSupport (cuspSites (hΓ := hΓ) hk h) (x + t • e) →
        ∃ s : ℝ, 0 < s ∧ ∃ p ∈ component S g (horoball G), s • ofPoint p = x + t • e ∧ p ≠ v := by
      intro e he he0 hs'
      have hu' : u ∈ contact (cuspSites (hΓ := hΓ) hk h) (x + t • e) := by
        rw [mem_contact, map_add, map_smul, he, smul_zero, add_zero]
        exact hu
      have hc' := Real.sqrt_pos.2 hs'.mem_future.2
      have hx' := smul_ofPoint_rayPoint hs'.mem_future
      refine ⟨√(quad (x + t • e)), hc', _,
        (mem_component_iff_mem_contact h hk hc' hx' hs' ⟨u, hu'⟩ hG).2 hu', hx', fun hpv => ?_⟩
      rw [hpv] at hx'
      have h3 := (congrArg ((cuspSites (hΓ := hΓ) hk h).value u) hx').trans (mem_contact.1 hu')
      have h4 := (congrArg ((cuspSites (hΓ := hΓ) hk h).value u) hx).trans (mem_contact.1 hu)
      rw [map_smul, smul_eq_mul] at h3 h4
      rw [mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h4) (h3.trans h4.symm), hx] at hx'
      exact smul_ne_zero ht.ne' he0 (left_eq_add.1 hx')
    obtain ⟨s₁, hs₁, p, hp, hp', hpv⟩ := key d (hd u hu) hd0 h1
    obtain ⟨s₂, hs₂, q, hq, hq', hqv⟩ := key (-d) (by rw [map_neg, hd u hu, neg_zero])
      (neg_ne_zero.2 hd0) h2
    refine (hv p hp q hq (dist_add_dist_eq (a := (2 * c)⁻¹ * s₁) (b := (2 * c)⁻¹ * s₂)
      (by positivity) (by positivity) ?_)).elim hpv hqv
    rw [mul_smul, mul_smul, hp', hq', ← smul_add, smul_neg, add_add_add_comm, add_neg_cancel,
      add_zero, ← two_smul ℝ x, smul_smul, ← hx, smul_smul]
    field_simp
    rw [one_smul]
  · intro hV
    refine ⟨(mem_component_iff_mem_contact h hk hc hx hs ⟨u, hu⟩ hG).2 hu, fun p hp q hq hpq => ?_⟩
    by_contra! hne
    have hb := Real.sinh_pos_iff.2 (dist_pos.2 hne.1)
    have ha := Real.sinh_pos_iff.2 (dist_pos.2 hne.2.symm)
    have hcomb := sinh_smul_ofPoint hpq
    have ht : 0 < polar u.vec (ofPoint p) := (polar_comm _ _).trans_gt
      (polar_pos (ofPoint_mem_future p) (vec_cuspSite_mem u).1 (vec_cuspSite_mem u).2.1)
    have e : x = (polar u.vec (ofPoint p))⁻¹ • ofPoint p := by
      refine hV.eq_of_contact_subset fun w hw => ?_
      have h1 := congrArg (polar w.vec) hcomb
      have h2 := congrArg (polar u.vec) hcomb
      simp only [map_add, map_smul, smul_eq_mul] at h1 h2
      have h3 := (mem_component_iff h hG).1 hp w
      have h4 := (mem_component_iff h hG).1 hq w
      have h5 : polar w.vec (ofPoint v) = polar u.vec (ofPoint v) := by
        refine mul_left_cancel₀ hc.ne' ?_
        rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, hx]
        exact (mem_contact.1 hw).trans (mem_contact.1 hu).symm
      rw [h5] at h1
      rw [mem_contact, map_smul, smul_eq_mul, inv_mul_eq_one₀ ht.ne']
      show _ = polar w.vec (ofPoint p)
      nlinarith
    exact hne.1 ((rayPoint_eq_of_smul_eq hs.mem_future (inv_pos.2 ht) e.symm).symm.trans
      (rayPoint_eq_of_smul_eq hs.mem_future hc hx))

/-- **The canonical cells are the duals of the vertices of the Ford domain.** -/
theorem isCanonicalCell_iff (hS : S.Γ ≤ orientationPreserving) (hg : S.IsEqualVolumeSystem g)
    (P : Set (OnePoint ℂ)) : S.IsCanonicalCell g P ↔
      ∃ H ∈ lifts S g, ∃ v, IsVertexOf (component S g H) v ∧ P = dualVertices S g v := by
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hg
  constructor
  · intro hP
    have hk := pos_of_isCanonicalCell hP
    obtain ⟨x, hx, rfl⟩ := exists_eq_cellPoints hS hP h hk
    have hf := hx.1.mem_future
    have hc : 0 < √(quad x) := Real.sqrt_pos.2 hf.2
    obtain ⟨u, hu⟩ : (contact (cuspSites (hΓ := hS) hk h) x).Nonempty := by
      by_contra! hne
      have := hx.2
      rw [hne, image_empty, Submodule.span_empty] at this
      exact bot_ne_top this
    obtain ⟨G, hG, hu'⟩ := exists_mem_lifts u
    exact ⟨_, hG, rayPoint x hf,
      (isVertexOf_iff h hk hc (smul_ofPoint_rayPoint hf) hx.1 hu hu').2 hx,
      (dualVertices_eq h hk hc (smul_ofPoint_rayPoint hf) hx.1 ⟨u, hu⟩).symm⟩
  · rintro ⟨H, ⟨i, γ, hγ, rfl⟩, v, hv, rfl⟩
    obtain ⟨A, rfl⟩ := MonoidHom.mem_range.1 (hS hγ)
    obtain ⟨u, hu⟩ := exists_vec_eq (hΓ := hS) i hγ
    rw [moebius_image_horoball] at hv
    have hk := Fin.pos i
    set c := polar u.vec (ofPoint v) with hc
    have hc0 : 0 < c := (polar_comm _ _).trans_gt
      (polar_pos (ofPoint_mem_future v) (vec_cuspSite_mem u).1 (vec_cuspSite_mem u).2.1)
    have hval : ∀ w : CuspSite hS g, (cuspSites (hΓ := hS) hk h).value w (c⁻¹ • ofPoint v) =
        c⁻¹ * polar w.vec (ofPoint v) := fun w => by
      rw [map_smul, smul_eq_mul]
      rfl
    have hs : IsSupport (cuspSites (hΓ := hS) hk h) (c⁻¹ • ofPoint v) := fun w => by
      rw [hval, le_inv_mul_iff₀ hc0, mul_one]
      exact (mem_component_iff h hu).1 hv.1 w
    have hu' : u ∈ contact (cuspSites (hΓ := hS) hk h) (c⁻¹ • ofPoint v) :=
      (hval u).trans (inv_mul_cancel₀ hc0.ne')
    exact (isCanonicalCell_iff_exists_isVertex (hΓ := hS) h hk hg _).2
      ⟨_, (isVertexOf_iff h hk (inv_pos.2 hc0) rfl hs hu' hu).1 hv,
        dualVertices_eq h hk (inv_pos.2 hc0) rfl hs ⟨u, hu'⟩⟩

end Checks.FordDomain
