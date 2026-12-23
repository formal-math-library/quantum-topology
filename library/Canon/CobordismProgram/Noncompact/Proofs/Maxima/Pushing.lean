import Canon.CobordismProgram.Noncompact.Proofs.Maxima.MemberChart
import Canon.CobordismGeneral.FramedFunctions.Proofs.ConvexRidge
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pushing functions

For fields spanning the tangents of the members, a pushing function of an open set is a
nonnegative function with compact support there whose second derivatives along the fields sum to
something nonnegative outside a given top part.  The points where some pushing function has a
positive sum are open and closed in each connected part of a member, so this reaches every
compact set of points joined to the top.

## Main definitions

* `CobordismProgram.Maxima.IsPushing`: pushing functions.

## Main results

* `CobordismProgram.Maxima.exists_bump_pushing`: a bump about a neighbouring centre.
* `CobordismProgram.Maxima.exists_pushing`: pushing every point joined to the top.
-/

open Set Filter Canon.Bordism
open CobordismGeneral.FramedFunctions (exists_nonneg_cutoff)
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace CobordismProgram.Maxima

/-- A profile which is zero on nonpositive numbers and so convex on `(0, R]` that its first
derivative times numbers bounded below is dominated by the second. -/
theorem exists_profile {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (A : ℝ) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, 0 ≤ G x) ∧
      (∀ x ≤ 0, G x = 0 ∧ deriv G x = 0 ∧ deriv (deriv G) x = 0) ∧
      ∀ x ∈ Ioc 0 R, ∀ u v, -A ≤ u → δ ≤ v → 0 < deriv G x * u + deriv (deriv G) x * v := by
  set a := 2 * R + (|A| * R ^ 2 + 1) / δ with ha
  have ha0 : 0 < a := by positivity
  let G : ℝ → ℝ := fun x ↦ expNegInvGlue (x / a)
  have hG : ContDiff ℝ ∞ G := expNegInvGlue.contDiff.comp (contDiff_id.div_const a)
  have hG' : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.1 hG).2
  have h0 : EqOn G 0 (Iio 0) := fun x hx ↦
    expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_lt hx) ha0.le)
  have h1 : EqOn (deriv G) 0 (Iio 0) := fun x hx ↦ by
    rw [((eventuallyEq_of_mem (Iio_mem_nhds hx) h0).deriv_eq)]
    simp
  have h2 : EqOn (deriv (deriv G)) 0 (Iio 0) := fun x hx ↦ by
    rw [((eventuallyEq_of_mem (Iio_mem_nhds hx) h1).deriv_eq)]
    simp
  refine ⟨G, hG, fun x ↦ expNegInvGlue.nonneg _, fun x hx ↦ ?_, fun x hx u v hu hv ↦ ?_⟩
  · have hx' : x ∈ closure (Iio (0 : ℝ)) := by rwa [closure_Iio]
    exact ⟨h0.closure hG.continuous continuous_const hx',
      h1.closure hG'.continuous continuous_const hx',
      h2.closure (contDiff_infty_iff_deriv.1 hG').2.continuous continuous_const hx'⟩
  · have hG1 : ∀ y ∈ Ioi (0 : ℝ), G y = Real.exp (-(a * y⁻¹)) := fun y hy ↦ by
      show expNegInvGlue (y / a) = _
      rw [expNegInvGlue, if_neg (not_le.2 (div_pos (mem_Ioi.1 hy) ha0)), inv_div, div_eq_mul_inv]
    have hd1 : ∀ y ∈ Ioi (0 : ℝ),
        deriv G y = Real.exp (-(a * y⁻¹)) * (a * (y⁻¹) ^ 2) := fun y hy ↦ by
      rw [(eventuallyEq_of_mem (Ioi_mem_nhds hy) hG1).deriv_eq]
      have h := ((hasDerivAt_inv (ne_of_gt (mem_Ioi.1 hy))).const_mul a).neg.exp
      refine h.deriv.trans ?_
      simp only [Pi.neg_apply, inv_pow]
      ring
    have hd2 : deriv (deriv G) x =
        Real.exp (-(a * x⁻¹)) * ((a * (x⁻¹) ^ 2) ^ 2 - 2 * a * (x⁻¹) ^ 3) := by
      rw [(eventuallyEq_of_mem (Ioi_mem_nhds hx.1) hd1).deriv_eq]
      have hxne : x ≠ 0 := hx.1.ne'
      have hi := hasDerivAt_inv hxne
      have h := ((hi.const_mul a).neg.exp).mul ((hi.pow 2).const_mul a)
      refine h.deriv.trans ?_
      simp only [Pi.neg_apply, Pi.pow_apply, inv_pow, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      field_simp
      ring
    rw [hd1 x hx.1, hd2]
    set w := x⁻¹ with hw
    have hw0 : 0 < w := inv_pos.2 hx.1
    have hRw : 1 ≤ R * w := by
      rw [hw, ← div_eq_mul_inv, le_div_iff₀ hx.1, one_mul]
      exact hx.2
    have key : |A| < (a * w ^ 2 - 2 * w) * v := by
      have e : δ * (a - 2 * R) = |A| * R ^ 2 + 1 := by
        rw [ha]
        field_simp
        ring
      have h3 : (a - 2 * R) * w ^ 2 ≤ a * w ^ 2 - 2 * w := by nlinarith
      have h4 : 0 ≤ a - 2 * R := by
        rw [ha, add_sub_cancel_left]
        positivity
      have h5 : δ * ((a - 2 * R) * w ^ 2) ≤ (a * w ^ 2 - 2 * w) * v := by
        rw [mul_comm δ]
        exact mul_le_mul h3 hv hδ.le ((mul_nonneg h4 (sq_nonneg w)).trans h3)
      refine lt_of_lt_of_le ?_ h5
      rw [← mul_assoc, e]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hRw 2) (abs_nonneg A),
        pow_pos hw0 2]
    have h6 : 0 < u + (a * w ^ 2 - 2 * w) * v := by linarith [le_abs_self A]
    calc (0 : ℝ) < Real.exp (-(a * w)) * (a * w ^ 2) * (u + (a * w ^ 2 - 2 * w) * v) :=
          mul_pos (mul_pos (Real.exp_pos _) (by positivity)) h6
      _ = _ := by ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type} [TopologicalSpace P]
  {ι : Type} [Fintype ι] {V : ι → E × P → E} {S Ω top : Set (E × P)} {φ ψ : E × P → ℝ}
  {q : E × P} {d : ℕ}

/-- A nonnegative function with compact support in an open set, with nonnegative sum of second
derivatives on the members outside the top part. -/
structure IsPushing (V : ι → E × P → E) (S Ω top : Set (E × P)) (φ : E × P → ℝ) : Prop where
  smooth : IsSmoothAlongFibres φ univ
  nonneg : ∀ p, 0 ≤ φ p
  isCompact_tsupport : IsCompact (tsupport φ)
  tsupport_subset : tsupport φ ⊆ Ω
  secondDeriv_nonneg : ∀ p ∈ S, p ∉ top → 0 ≤ secondDeriv V φ p

omit [TopologicalSpace P] in
/-- The zero function has zero second derivatives. -/
theorem secondDeriv_zero (V : ι → E × P → E) (q : E × P) :
    secondDeriv V (fun _ ↦ 0) q = 0 := by
  have h : ∀ X : E × P → E, fieldDeriv X (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := fun X ↦
    funext fun p ↦ by simp [fieldDeriv, fibreDeriv]
  simp [secondDeriv, h]

/-- The second derivatives vanish off the support. -/
theorem secondDeriv_eq_zero_of_notMem_tsupport (V : ι → E × P → E) (h : q ∉ tsupport φ) :
    secondDeriv V φ q = 0 := by
  rw [secondDeriv_congr V (g := fun _ ↦ 0), secondDeriv_zero]
  filter_upwards [(Continuous.prodMk_left q.2).continuousAt.eventually
    ((isClosed_tsupport φ).isOpen_compl.eventually_mem h)] with e he
  exact image_eq_zero_of_notMem_tsupport he

/-- The zero function pushes. -/
theorem IsPushing.zero : IsPushing V S Ω top fun _ ↦ 0 :=
  ⟨HigherBord.isSmoothAlongFibres_const 0, fun _ ↦ le_rfl,
    isCompact_empty.of_isClosed_subset (isClosed_tsupport _) (by simp [tsupport]),
    by simp [tsupport], fun p _ _ ↦ (secondDeriv_zero V p).ge⟩

/-- Sums of pushing functions push. -/
theorem IsPushing.add (hV : ∀ i, IsSmoothAlongFibres (V i) univ)
    (h : IsPushing V S Ω top φ) (h' : IsPushing V S Ω top ψ) :
    IsPushing V S Ω top (φ + ψ) where
  smooth := h.smooth.add h'.smooth
  nonneg p := add_nonneg (h.nonneg p) (h'.nonneg p)
  isCompact_tsupport := (h.isCompact_tsupport.union h'.isCompact_tsupport).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_add φ ψ)
  tsupport_subset := (tsupport_add φ ψ).trans (union_subset h.tsupport_subset h'.tsupport_subset)
  secondDeriv_nonneg p hp hpt := by
    rw [secondDeriv_add isOpen_univ hV h.smooth h'.smooth (mem_univ p)]
    exact add_nonneg (h.secondDeriv_nonneg p hp hpt) (h'.secondDeriv_nonneg p hp hpt)

/-- A bound for the second derivatives of a pushing function. -/
theorem IsPushing.exists_bound (hV : ∀ i, IsSmoothAlongFibres (V i) univ)
    (h : IsPushing V S Ω top φ) : ∃ M, 0 ≤ M ∧ ∀ p, |secondDeriv V φ p| ≤ M := by
  obtain ⟨M, hM⟩ := h.isCompact_tsupport.exists_bound_of_continuousOn
    ((continuousOn_secondDeriv isOpen_univ hV h.smooth).mono (subset_univ _))
  refine ⟨|M|, abs_nonneg M, fun p ↦ ?_⟩
  by_cases hp : p ∈ tsupport φ
  · exact (hM p hp).trans (le_abs_self M)
  · rw [secondDeriv_eq_zero_of_notMem_tsupport V hp, abs_zero]
    exact abs_nonneg M

/-- Nonnegative multiples of pushing functions have compact supports in the open set. -/
theorem IsPushing.const_mul (hV : ∀ i, IsSmoothAlongFibres (V i) univ)
    (h : IsPushing V S Ω top φ) {c : ℝ} (hc : 0 ≤ c) :
    IsPushing V S Ω top fun p ↦ c * φ p where
  smooth := HigherBord.isSmoothAlongFibres_smul isOpen_univ
    (HigherBord.isSmoothAlongFibres_const c) h.smooth
  nonneg p := mul_nonneg hc (h.nonneg p)
  isCompact_tsupport := h.isCompact_tsupport.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mul_subset_right (f := fun _ ↦ c))
  tsupport_subset := (tsupport_mul_subset_right (f := fun _ ↦ c)).trans h.tsupport_subset
  secondDeriv_nonneg p hp hpt := by
    rw [secondDeriv_param_mul (fun _ ↦ c) isOpen_univ hV h.smooth (mem_univ p)]
    exact mul_nonneg hc (h.secondDeriv_nonneg p hp hpt)

variable [FiniteDimensional ℝ E]

/-- In a member of positive dimension there are other points near each point. -/
theorem exists_ne_mem (hS : IsFibrewiseSubmanifold d S) (hd : 0 < d) (hq : q ∈ S)
    {W : Set (E × P)} (hW : W ∈ 𝓝 q) : ∃ c ∈ W, c ∈ S ∧ c.2 = q.2 ∧ c ≠ q := by
  obtain ⟨T, C, hqC, rfl⟩ := exists_memberChart hS hq
  obtain ⟨hx, -⟩ := C.unique q hqC hq
  have hpos : 0 < Module.finrank ℝ
      (Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)) := by
    rwa [hS.finrank_span_tangentConeAt hq]
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hev := C.eventually_point_mem hqC hq hW
  have hline : Tendsto (fun r : ℝ ↦ (C.proj q.1 + r • v, q.2)) (𝓝[≠] 0) (𝓝 (C.coords q)) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
      continuous_const).tendsto' 0 _ (by simp [MemberChart.coords]) |>.mono_left nhdsWithin_le_nhds
  obtain ⟨r, ⟨hr, hrW⟩, hr0⟩ := ((hline.eventually hev).and self_mem_nhdsWithin).exists
  refine ⟨_, hrW, C.point_mem hr, rfl, fun h ↦ hr0 ?_⟩
  have h' := congrArg (fun c : E × P ↦ C.coords c) h
  simp only [C.coords_point hr] at h'
  simpa [MemberChart.coords, hv] using congrArg Prod.fst h'

variable [T2Space P] [CompactSpace P]

/-- **The bump.** Near a point, for each other centre near it on its member and each
neighbourhood of that centre, some function pushes outside the neighbourhood, and strictly at
the point. -/
theorem exists_bump_pushing (hS : IsFibrewiseSubmanifold d S)
    (hV : ∀ i, IsSmoothAlongFibres (V i) univ) (hT : ∀ i, IsTangentField (V i) S)
    (hΩ : IsOpen Ω)
    (hspan : ∀ p ∈ S, p ∈ Ω → Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) ≤
      Submodule.span ℝ (range fun i ↦ V i p))
    (hq : q ∈ S) (hqΩ : q ∈ Ω) :
    ∃ O, IsOpen O ∧ q ∈ O ∧ ∀ c ∈ O, c ∈ S → c.2 = q.2 → c ≠ q → ∀ N, IsOpen N → c ∈ N →
      ∃ β, IsPushing V S Ω N β ∧ 0 < secondDeriv V β q := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨T, C, hqC, -⟩ := exists_memberChart hS hq
  let te := toEuclidean (E := T)
  let L : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ T)) :=
    (te : T →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ T))).comp C.proj
  let h : EuclideanSpace ℝ (Fin (Module.finrank ℝ T)) × P → T × P :=
    fun x ↦ (te.symm x.1, x.2)
  let π : EuclideanSpace ℝ (Fin (Module.finrank ℝ T)) × P → E × P := fun x ↦ C.point (h x)
  have hh : Continuous h := (te.symm.continuous.comp continuous_fst).prodMk continuous_snd
  have hWΩ : IsOpen (C.window ∩ Ω) := C.isOpen_window.inter hΩ
  have hev : ∀ᶠ x in 𝓝 (L q.1, q.2), h x ∈ C.domain ∧ π x ∈ C.window ∩ Ω :=
    (hh.tendsto' (L q.1, q.2) (C.coords q) (by simp [h, L, MemberChart.coords])).eventually
      (C.eventually_point_mem hqC hq (hWΩ.mem_nhds ⟨hqC, hqΩ⟩))
  obtain ⟨U, hU, J₀, hJ₀, hUJ⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨J, hJ, hJc, hJJ₀⟩ := exists_mem_nhds_isClosed_subset hJ₀
  have hbox : ∀ x ∈ Metric.closedBall (L q.1) r ×ˢ J, h x ∈ C.domain ∧ π x ∈ C.window ∩ Ω :=
    fun x hx ↦ hUJ ⟨hrU hx.1, hJJ₀ hx.2⟩
  have hπc : ∀ {D : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ T)) × P)},
      MapsTo h D C.domain → ContinuousOn π D := fun hD ↦
    C.continuousOn_point.comp hh.continuousOn hD
  have hZ : IsCompact (π '' (Metric.closedBall (L q.1) r ×ˢ J)) :=
    ((isCompact_closedBall _ _).prod hJc.isCompact).image_of_continuousOn
      (hπc fun x hx ↦ (hbox x hx).1)
  obtain ⟨K, hK, hZK, hKW⟩ := exists_compact_between hZ hWΩ
    (image_subset_iff.2 fun x hx ↦ (hbox x hx).2)
  obtain ⟨κ, hκ, hκc, hκW, -, hκ1⟩ := exists_nonneg_cutoff hK hWΩ hKW
  have hπread : ∀ p ∈ C.window, p ∈ S → π (L p.1, p.2) = p := fun p hp hpS ↦ by
    simpa [π, h, L, MemberChart.coords] using C.point_coords hp hpS
  have hLπ : ∀ x, h x ∈ C.domain → L (π x).1 = x.1 := fun x hx ↦ by
    have := congrArg Prod.fst (C.coords_point hx)
    simp only [MemberChart.coords] at this
    simp [π, L, this, h]
  refine ⟨C.window ∩ (fun c ↦ L c.1) ⁻¹' Metric.ball (L q.1) (r / 8),
    C.isOpen_window.inter (Metric.isOpen_ball.preimage (L.continuous.comp continuous_fst)),
    ⟨hqC, Metric.mem_ball_self (by positivity)⟩, fun c ⟨hcC, hca⟩ hcS hcs hne N hN hcN ↦ ?_⟩
  set a := L c.1
  have hac : dist (L q.1) a < r / 8 := by rw [dist_comm]; exact hca
  set N' := N ∩ {q}ᶜ with hN'
  have hcN' : c ∈ N' := ⟨hcN, hne⟩
  have hac' : π (a, q.2) = c := by rw [← hcs]; exact hπread c hcC hcS
  -- a function of the parameter
  have haJ : (a, q.2) ∈ Metric.closedBall (L q.1) r ×ˢ J :=
    ⟨Metric.mem_closedBall.2 (by linarith [Metric.mem_ball.1 hca]), mem_of_mem_nhds hJ⟩
  have hNs : ∀ᶠ s in 𝓝 q.2, s ∈ J ∧ π (a, s) ∈ N' := by
    refine Eventually.and hJ ?_
    have hat : ContinuousAt π (a, q.2) := ((C.continuousOn_point.continuousAt
      (C.isOpen_domain.mem_nhds (hbox _ haJ).1)).comp hh.continuousAt)
    exact ((hat.comp (Continuous.prodMk_right a).continuousAt).preimage_mem_nhds
      ((hN.inter isOpen_compl_singleton).mem_nhds
        (show π (a, q.2) ∈ N' by rw [hac']; exact hcN')))
  obtain ⟨J₁, hJ₁, hJ₁c, hJ₁N⟩ := exists_mem_nhds_isClosed_subset hNs
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl (isClosed_singleton (x := q.2))
    (disjoint_compl_left_iff_subset.2
      (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hJ₁)))
  -- the square of the distance from the centre
  let ρ : E × P → ℝ := fun p ↦ (r / 2) ^ 2 - ‖L p.1 - a‖ ^ 2
  have hρ : IsSmoothAlongFibres ρ univ := IsSmoothAlongFibres.of_contDiff
    (g := fun e ↦ (r / 2) ^ 2 - ‖L e - a‖ ^ 2)
    (contDiff_const.sub ((L.contDiff.sub contDiff_const).norm_sq ℝ))
  let Za := π '' (Metric.closedBall a (r / 2) ×ˢ J₁)
  have hZa : Metric.closedBall a (r / 2) ×ˢ J₁ ⊆ Metric.closedBall (L q.1) r ×ˢ J := fun x hx ↦
    ⟨Metric.mem_closedBall.2 ((dist_triangle x.1 a _).trans
      (by linarith [Metric.mem_closedBall.1 hx.1, Metric.mem_ball.1 hca])), (hJ₁N hx.2).1⟩
  have hZac : IsCompact Za := ((isCompact_closedBall _ _).prod hJ₁c.isCompact).image_of_continuousOn
    (hπc fun x hx ↦ (hbox x (hZa hx)).1)
  have hZaS : ∀ p ∈ Za, p ∈ S ∧ p ∈ C.window ∩ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨C.point_mem (hbox x (hZa hx)).1, (hbox x (hZa hx)).2⟩
  let Zc := (Za ∩ {p | 0 ≤ ρ p}) \ N'
  have hρc : Continuous ρ := continuousOn_univ.1 hρ.continuousOn
  have hZc : IsCompact Zc :=
    (hZac.inter_right (isClosed_le continuous_const hρc)).diff (hN.inter isOpen_compl_singleton)
  have hsq : ∀ p ∈ Zc, 0 < fieldSquare V ρ p := by
    rintro p ⟨⟨⟨x, hx, rfl⟩, -⟩, hpN⟩
    obtain ⟨hpS, hpC, hpΩ⟩ := hZaS _ ⟨x, hx, rfl⟩
    have hxD := (hbox x (hZa hx)).1
    refine (fieldSquare_nonneg V ρ _).lt_of_ne' fun h0 ↦ ?_
    let w : T := te.symm (x.1 - a)
    have hv : fibreDeriv C.sect (C.coords (π x)) w ∈
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, (π x).2) ∈ S} (π x).1) := by
      rw [C.tangent_eq hpC hpS]
      exact ⟨w, rfl⟩
    have hvL : L (fibreDeriv C.sect (C.coords (π x)) w) = x.1 - a := by
      show te (C.proj (fibreDeriv C.sect (C.coords (π x)) w)) = _
      rw [show C.proj (fibreDeriv C.sect (C.coords (π x)) w) = w from
        C.proj_fibreDeriv (C.unique _ hpC hpS).1 w]
      simp [w]
    have hd := (fieldSquare_eq_zero_iff hpS hT (hspan _ hpS hpΩ)).1 h0 _ hv
    have hderiv : fibreDeriv ρ (π x) =
        -(2 • (innerSL ℝ (L (π x).1 - a)).comp L) := by
      refine HasFDerivAt.fderiv ?_
      have := ((L.hasFDerivAt (x := (π x).1)).sub_const a).norm_sq.const_sub ((r / 2) ^ 2)
      exact this
    rw [hderiv] at hd
    simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, hvL,
      hLπ x hxD, innerSL_apply_apply, neg_eq_zero, smul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, inner_self_eq_zero, sub_eq_zero] at hd
    exact hpN (by rw [show x = (a, x.2) from Prod.ext hd rfl]; exact (hJ₁N hx.2).2)
  obtain ⟨δ, hδ, hδle⟩ := hZc.exists_forall_le'
    ((continuousOn_fieldSquare isOpen_univ hV hρ).mono (subset_univ _)) hsq
  obtain ⟨A, hA⟩ := hZc.exists_bound_of_continuousOn
    ((continuousOn_secondDeriv isOpen_univ hV hρ).mono (subset_univ _))
  obtain ⟨G, hG, hG0, hGle, hGpos⟩ := exists_profile (R := (r / 2) ^ 2) (by positivity) hδ A
  let g : E × P → ℝ := fun p ↦ κ p * κ p * G (ρ p)
  have hGρ : IsSmoothAlongFibres (fun p ↦ G (ρ p)) univ :=
    IsSmoothAlongFibres.comp_contDiff hG hρ isOpen_univ
  have hg : IsSmoothAlongFibres g univ := HigherBord.isSmoothAlongFibres_smul isOpen_univ
    (HigherBord.isSmoothAlongFibres_smul isOpen_univ hκ hκ) hGρ
  let β : E × P → ℝ := fun p ↦ θ p.2 * g p
  have hθs : IsSmoothAlongFibres (fun p : E × P ↦ θ p.2) univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun x : E × ℝ ↦ x.2) contDiff_snd θ.continuous _
  have hβ : IsSmoothAlongFibres β univ := HigherBord.isSmoothAlongFibres_smul isOpen_univ hθs hg
  have hoff : ∀ p ∈ S, p ∉ Za → β p = 0 := fun p hpS hpZ ↦ by
    by_contra hne0
    obtain ⟨hθp, hgp⟩ := mul_ne_zero_iff.1 hne0
    obtain ⟨hκp, hGp⟩ := mul_ne_zero_iff.1 hgp
    replace hκp := left_ne_zero_of_mul hκp
    have hpC : p ∈ C.window := (hκW (subset_tsupport _ hκp)).1
    refine hpZ ⟨(L p.1, p.2), ⟨Metric.mem_closedBall.2 ?_, ?_⟩, hπread p hpC hpS⟩
    · have : ‖L p.1 - a‖ ^ 2 < (r / 2) ^ 2 := sub_pos.1 (not_le.1 fun h' ↦ hGp (hGle _ h').1)
      rw [dist_eq_norm]
      exact ((pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this).le
    · by_contra hJp
      exact hθp (hθ0 fun h' ↦ hJp (interior_subset h'))
  have hon : ∀ p ∈ Za, secondDeriv V β p = θ p.2 * (deriv G (ρ p) * secondDeriv V ρ p +
      deriv (deriv G) (ρ p) * fieldSquare V ρ p) := fun p hp ↦ by
    rw [secondDeriv_param_mul (fun s ↦ θ s) isOpen_univ hV hg (mem_univ p)]
    congr 1
    rw [secondDeriv_congr V (g := fun p ↦ G (ρ p)),
      secondDeriv_comp hG isOpen_univ hV hρ (mem_univ p)]
    filter_upwards [(Continuous.prodMk_left p.2).continuousAt.eventually
      (isOpen_interior.eventually_mem (hZK (image_mono hZa hp)))] with e he
    simp [g, hκ1 _ (interior_subset he)]
  have hterm : ∀ p ∈ Za, p ∉ N' → 0 < ρ p → 0 < deriv G (ρ p) * secondDeriv V ρ p +
      deriv (deriv G) (ρ p) * fieldSquare V ρ p := fun p hp hpN hρp ↦ by
    have hpc : p ∈ Zc := ⟨⟨hp, hρp.le⟩, hpN⟩
    exact hGpos _ ⟨hρp, sub_le_self _ (sq_nonneg _)⟩ _ _
      (neg_le_of_abs_le (hA p hpc)) (hδle p hpc)
  have hsupp : tsupport β ⊆ tsupport κ :=
    (tsupport_mul_subset_right (f := fun p : E × P ↦ θ p.2)).trans
      (tsupport_mul_subset_left.trans tsupport_mul_subset_left)
  refine ⟨β, ⟨hβ, fun p ↦ mul_nonneg (hθ p.2).1 (mul_nonneg (mul_self_nonneg _) (hG0 _)),
    hκc.of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans (hκW.trans inter_subset_right), ?_⟩, ?_⟩
  · intro p hpS hpN
    by_cases hpZ : p ∈ Za
    · rw [hon p hpZ]
      refine mul_nonneg (hθ p.2).1 ?_
      rcases le_or_gt (ρ p) 0 with h' | h'
      · simp [(hGle _ h').2.1, (hGle _ h').2.2]
      · exact (hterm p hpZ (fun h'' ↦ hpN h''.1) h').le
    · rw [secondDeriv_eq_of_eventuallyEq isOpen_univ hV hT hβ
        (HigherBord.isSmoothAlongFibres_const 0) (mem_univ p) hpS ?_, secondDeriv_zero]
      filter_upwards [(Continuous.prodMk_left p.2).continuousAt.eventually
        (hZac.isClosed.isOpen_compl.eventually_mem hpZ)] with e he heS
      exact hoff _ heS he
  · have hqZ : q ∈ Za := ⟨(L q.1, q.2),
      ⟨Metric.mem_closedBall.2 (by linarith), mem_of_mem_nhds hJ₁⟩, hπread q hqC hq⟩
    rw [hon q hqZ, show θ q.2 = 1 from hθ1 rfl, one_mul]
    refine hterm q hqZ (fun h' ↦ h'.2 rfl) (sub_pos.2 ?_)
    rw [← dist_eq_norm]
    nlinarith [dist_nonneg (x := L q.1) (y := a)]

/-- **Pushing the points joined to the top.** A compact set of points, each joined inside the open
set in its member to a point of the top part, has a pushing function with positive sum of second
derivatives on it. -/
theorem exists_pushing (hS : IsFibrewiseSubmanifold d S) (hd : 0 < d)
    (hV : ∀ i, IsSmoothAlongFibres (V i) univ) (hT : ∀ i, IsTangentField (V i) S)
    (hΩ : IsOpen Ω)
    (hspan : ∀ p ∈ S, p ∈ Ω → Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) ≤
      Submodule.span ℝ (range fun i ↦ V i p))
    (htop : IsOpen top) {C₀ : Set (E × P)} (hC₀ : IsCompact C₀) (hC₀S : C₀ ⊆ S)
    (hdisj : Disjoint C₀ top)
    (hjoin : ∀ q ∈ C₀, ∃ C : Set E, IsPreconnected C ∧ q.1 ∈ C ∧
      (∀ e ∈ C, (e, q.2) ∈ S ∧ (e, q.2) ∈ Ω) ∧ ∃ e ∈ C, (e, q.2) ∈ top) :
    ∃ φ, IsPushing V S Ω top φ ∧ ∀ p ∈ C₀, 0 < secondDeriv V φ p := by
  have key : ∀ q ∈ C₀, ∃ φ, IsPushing V S Ω top φ ∧ 0 < secondDeriv V φ q := by
    intro q hq
    obtain ⟨C, hC, hqC, hCΩ, e₀, he₀, he₀top⟩ := hjoin q hq
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
    let A : Set C := {e | ∃ φ, IsPushing V S Ω top φ ∧ 0 < secondDeriv V φ (e.1, q.2)}
    have hbase : ∀ e : C, (e.1, q.2) ∈ top → e ∈ A := fun e he ↦ by
      obtain ⟨heS, heΩ⟩ := hCΩ e.1 e.2
      obtain ⟨O, hO, heO, hbump⟩ := exists_bump_pushing hS hV hT hΩ hspan heS heΩ
      obtain ⟨c, hcW, hcS, hcs, hne⟩ :=
        exists_ne_mem hS hd heS ((hO.inter htop).mem_nhds ⟨heO, he⟩)
      exact hbump c hcW.1 hcS hcs hne top htop hcW.2
    have hopen : IsOpen A := by
      refine isOpen_iff_mem_nhds.2 fun e ⟨φ, hφ, hpos⟩ ↦ ?_
      have hc : Continuous fun e : C ↦ secondDeriv V φ (e.1, q.2) :=
        (continuousOn_univ.1 (continuousOn_secondDeriv isOpen_univ hV hφ.smooth)).comp
          (continuous_subtype_val.prodMk continuous_const)
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hpos] with e' he'
      exact ⟨φ, hφ, he'⟩
    have hclosed : IsClosed A := by
      refine isClosed_of_closure_subset fun e he ↦ by_contra fun heA ↦ ?_
      have hetop : (e.1, q.2) ∉ top := fun h ↦ heA (hbase e h)
      obtain ⟨heS, heΩ⟩ := hCΩ e.1 e.2
      obtain ⟨O, hO, heO, hbump⟩ := exists_bump_pushing hS hV hT hΩ hspan heS heΩ
      obtain ⟨c, hcO, φ, hφ, hpos⟩ := mem_closure_iff.1 he _
        (hO.preimage (continuous_subtype_val.prodMk continuous_const)) heO
      set m := secondDeriv V φ (c.1, q.2)
      obtain ⟨β, hβ, hβpos⟩ := hbump _ hcO (hCΩ c.1 c.2).1 rfl
        (fun h ↦ heA (Subtype.ext (congrArg Prod.fst h) ▸ ⟨φ, hφ, hpos⟩))
        {p | m / 2 < secondDeriv V φ p}
        (isOpen_lt continuous_const
          (continuousOn_univ.1 (continuousOn_secondDeriv isOpen_univ hV hφ.smooth)))
        (show m / 2 < secondDeriv V φ (c.1, q.2) by linarith)
      obtain ⟨M, hM0, hM⟩ := hβ.exists_bound hV
      have hc0 : 0 ≤ 2 * M / m := by positivity
      have hmul := hφ.const_mul hV hc0
      have hsd : ∀ p, secondDeriv V (β + fun p ↦ 2 * M / m * φ p) p =
          secondDeriv V β p + 2 * M / m * secondDeriv V φ p := fun p ↦ by
        rw [secondDeriv_add isOpen_univ hV hβ.smooth hmul.smooth (mem_univ p),
          secondDeriv_param_mul (fun _ ↦ 2 * M / m) isOpen_univ hV hφ.smooth (mem_univ p)]
      refine heA ⟨β + fun p ↦ 2 * M / m * φ p, ⟨hβ.smooth.add hmul.smooth,
        fun p ↦ add_nonneg (hβ.nonneg p) (hmul.nonneg p),
        (hβ.isCompact_tsupport.union hmul.isCompact_tsupport).of_isClosed_subset
          (isClosed_tsupport _) (tsupport_add _ _),
        (tsupport_add _ _).trans (union_subset hβ.tsupport_subset hmul.tsupport_subset),
        fun p hp hpt ↦ ?_⟩, ?_⟩
      · rw [hsd]
        have h1 := hφ.secondDeriv_nonneg p hp hpt
        by_cases hpN : m / 2 < secondDeriv V φ p
        · have h2 : 2 * M / m * (m / 2) = M := by field_simp
          nlinarith [abs_le.1 (hM p), mul_le_mul_of_nonneg_left hpN.le hc0]
        · exact add_nonneg (hβ.secondDeriv_nonneg p hp hpN) (mul_nonneg hc0 h1)
      · rw [hsd]
        exact add_pos_of_pos_of_nonneg hβpos
          (mul_nonneg hc0 (hφ.secondDeriv_nonneg _ heS hetop))
    have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨e₀, he₀⟩, hbase _ he₀top⟩
    exact (huniv ▸ mem_univ (⟨q.1, hqC⟩ : C) : (⟨q.1, hqC⟩ : C) ∈ A)
  choose φ hφ hpos using key
  obtain ⟨t, ht⟩ := hC₀.elim_finite_subcover (fun q : C₀ ↦ {p | 0 < secondDeriv V (φ q q.2) p})
    (fun q ↦ isOpen_lt continuous_const
      (continuousOn_univ.1 (continuousOn_secondDeriv isOpen_univ hV (hφ q q.2).smooth)))
    fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hpos p hp⟩
  have hsum : ∀ u : Finset C₀, ∃ φ', IsPushing V S Ω top φ' ∧
      ∀ i ∈ u, ∀ p ∈ C₀, 0 < secondDeriv V (φ i i.2) p → 0 < secondDeriv V φ' p := by
    classical
    intro u
    induction u using Finset.induction with
    | empty => exact ⟨_, IsPushing.zero, by simp⟩
    | insert i u _ ih =>
      obtain ⟨φ', hφ', hi⟩ := ih
      refine ⟨φ i i.2 + φ', (hφ i i.2).add hV hφ', fun j hj p hp hjp ↦ ?_⟩
      rw [secondDeriv_add isOpen_univ hV (hφ i i.2).smooth hφ'.smooth (mem_univ p)]
      have hpt := disjoint_left.1 hdisj hp
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact add_pos_of_pos_of_nonneg hjp (hφ'.secondDeriv_nonneg p (hC₀S hp) hpt)
      · exact add_pos_of_nonneg_of_pos ((hφ i i.2).secondDeriv_nonneg p (hC₀S hp) hpt)
          (hi j hj p hp hjp)
  obtain ⟨φ', hφ', hφ'pos⟩ := hsum t
  refine ⟨φ', hφ', fun p hp ↦ ?_⟩
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (ht hp)
  exact hφ'pos i hi p hp hpi

end CobordismProgram.Maxima
