/-
The fundamental class of the sphere at each point, and the degree of conjugation.
-/
import Canon.Geometry.SkeinCount.Witnesses.ZeroSectionSphere
import Canon.Lemmas.ContactCurves.SkeinScheme.Models.SphereSurface
import Canon.Lemmas.SkeinCount.DiscClass

/-!
# Local classes of the sphere

The class of the identical sphere restricts at every point to the class of each small holomorphic
disc about it, and conjugation sends it to its negative.  Both follow from the generation of the
second homology by that class: a map of the sphere which fixes only `0` is read off at `0`.

## Main results

* `ContactCurves.SkeinScheme.SphereDegree.push_sphereClass_eq_discClass`: the local classes.
* `ContactCurves.SkeinScheme.SphereDegree.sphereClass_conj`: the degree of conjugation.
-/

noncomputable section

open Set Metric Filter Topology AlgebraicTopology JHolomorphic CategoryTheory
open Canon.Models.RiemannSphereOnePoint
open SkeinsOnBranes (Disc.discClass_compl_eq Disc.discClass_eq_of_homotopy)
open scoped Manifold ContDiff

namespace ContactCurves.SkeinScheme.SphereDegree

open JHolomorphic.Sanity SphereSurface
attribute [local instance] SphereSurface.charts SphereSurface.surface

/-- The class of the identical sphere. -/
abbrev fundamental : relativeHomology ℤ (univ : Set (OnePoint ℂ)) ∅ (subset_univ ∅) 2 :=
  sphereClass id

/-- The map induced on classes of the second degree. -/
abbrev push {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (f : C(S, T)) {B : Set S}
    {B' : Set T} (h : MapsTo f B B') :
    relativeHomology ℤ (univ : Set S) B (subset_univ B) 2 →ₗ[ℤ]
      relativeHomology ℤ (univ : Set T) B' (subset_univ B') 2 :=
  (relativeHomology.map ℤ f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) h 2).hom

theorem push_comp {S T U : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) {B : Set S} {B' : Set T} {B'' : Set U} (h : MapsTo f B B')
    (h' : MapsTo g B' B'') (z) : push g h' (push f h z) = push (g.comp f) (h'.comp h) z :=
  (congrArg (fun φ => φ.hom z)
    (relativeHomology.map_comp ℤ f g (subset_univ B) (subset_univ B') (subset_univ B'')
      (mapsTo_univ _ _) h (mapsTo_univ _ _) h' 2)).symm

theorem push_congr {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {f g : C(S, T)}
    (e : f = g) {B : Set S} {B' : Set T} (h : MapsTo f B B') (h' : MapsTo g B B') (z) :
    push f h z = push g h' z := by
  subst e
  rfl

/-- The restriction of a class of the sphere to a point. -/
abbrev restrict (q : OnePoint ℂ) :
    relativeHomology ℤ (univ : Set (OnePoint ℂ)) ∅ (subset_univ ∅) 2 →ₗ[ℤ]
      relativeHomology ℤ (univ : Set (OnePoint ℂ)) ({q}ᶜ : Set (OnePoint ℂ)) (subset_univ _) 2 :=
  push (ContinuousMap.id _) (mapsTo_empty _ _)

/-- The origin of the sphere. -/
abbrev origin : OnePoint ℂ := ((0 : ℂ) : OnePoint ℂ)

/-- The inclusion of the plane. -/
abbrev plane : C(ℂ, OnePoint ℂ) := ⟨OnePoint.some, OnePoint.continuous_coe⟩

theorem mapsTo_plane : MapsTo plane ({0}ᶜ : Set ℂ) ({origin}ᶜ : Set (OnePoint ℂ)) :=
  fun _ hz h => hz (OnePoint.coe_injective h)

theorem mapsTo_circle : MapsTo (fun z : ℂ => z) (sphere (0 : ℂ) 1) ({0}ᶜ : Set ℂ) :=
  fun _ hz => ne_of_mem_sphere hz one_ne_zero

/-- At the origin the fundamental class is that of the unit disc. -/
theorem restrict_origin :
    restrict origin fundamental = discClass ({origin}ᶜ : Set (OnePoint ℂ)) OnePoint.some := by
  refine sphereClass_id_triangle.trans ?_
  rw [← discClass_id]
  exact map_discClass continuousOn_id mapsTo_circle plane mapsTo_plane

/-- Multiples of the local class at the origin are distinct. -/
theorem restrict_smul_injective :
    Function.Injective fun k : ℤ => restrict origin (k • fundamental) := by
  have h := (homologyAlong.bijective_map ℤ (OnePoint.some : ℂ → OnePoint ℂ)
    OnePoint.isOpenEmbedding_coe 0 2).comp triangle_positive_generates.2
  refine (congrArg Function.Injective (funext fun k : ℤ => ?_)).mp h.1
  rw [map_zsmul]
  exact (map_zsmul _ k _).trans (congrArg (k • ·) sphereClass_id_triangle.symm)

/-- A map sending only the origin to the origin is read there on the unit disc. -/
theorem restrict_push (R : C(OnePoint ℂ, OnePoint ℂ)) (h0 : ∀ x, R x = origin → x = origin) :
    restrict origin (push R (mapsTo_empty _ _) fundamental) =
      discClass ({origin}ᶜ : Set (OnePoint ℂ)) fun z => R z := by
  have hR : MapsTo R ({origin}ᶜ : Set (OnePoint ℂ)) ({origin}ᶜ : Set (OnePoint ℂ)) :=
    fun x hx h => hx (h0 x h)
  have hs : MapsTo OnePoint.some (sphere (0 : ℂ) 1) ({origin}ᶜ : Set (OnePoint ℂ)) :=
    mapsTo_plane.comp mapsTo_circle
  rw [restrict, push_comp, push_congr (show (ContinuousMap.id _).comp R =
      R.comp (ContinuousMap.id _) from rfl) _ (hR.comp (mapsTo_empty _ _)),
    ← push_comp (ContinuousMap.id _) R (mapsTo_empty _ _) hR]
  show push R hR (restrict origin fundamental) = _
  rw [restrict_origin]
  exact map_discClass OnePoint.continuous_coe.continuousOn hs R hR

/-- An injective disc about the origin, holomorphic there, has the local class. -/
theorem discClass_origin {φ : ℂ → OnePoint ℂ} (hc : ContinuousOn φ (closedBall 0 1))
    (hinj : InjOn φ (closedBall 0 1)) (h0 : φ 0 = origin) {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (he : ∀ z ∈ ball (0 : ℂ) r, φ z = (g z : OnePoint ℂ))
    (hd : DifferentiableOn ℂ g (ball 0 r)) :
    discClass ({origin}ᶜ : Set (OnePoint ℂ)) φ = restrict origin fundamental := by
  set ε : ℝ := min r 1 / 2 with hεdef
  have hε : 0 < ε := half_pos (lt_min hr one_pos)
  have hεr : ε < r := by linarith [min_le_left r 1]
  have hε1 : ε < 1 := by linarith [min_le_right r 1]
  have hin : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ z ∈ closedBall (0 : ℂ) 1,
      (s : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun s h0' h1 z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0']
    nlinarith [norm_nonneg z]
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, (ε : ℂ) * z ∈ ball (0 : ℂ) r := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith [norm_nonneg z]
  have e1 : discClass ({origin}ᶜ : Set (OnePoint ℂ)) φ =
      discClass ({origin}ᶜ : Set (OnePoint ℂ)) fun z => (g (ε * z) : OnePoint ℂ) := by
    refine Disc.discClass_eq_of_homotopy (fun t z => φ (((1 - t + t * ε : ℝ) : ℂ) * z))
      ?_ ?_ ?_ ?_
    · refine hc.comp (by fun_prop) fun p hp => hin _ ?_ ?_ _ hp.2
      · nlinarith [hp.1.1, hp.1.2]
      · nlinarith [hp.1.1, hp.1.2]
    · intro z _; simp
    · intro z hz
      simpa using he _ (hball z hz)
    · intro t ht z hz h
      have hs : 0 < 1 - t + t * ε := by nlinarith [ht.1, ht.2]
      have hz' := hinj (hin _ hs.le (by nlinarith [ht.1, ht.2]) z (sphere_subset_closedBall hz))
        (mem_closedBall_self zero_le_one) ((mem_singleton_iff.1 h).trans h0.symm)
      rcases mul_eq_zero.1 hz' with h' | h'
      · exact hs.ne' (Complex.ofReal_eq_zero.1 h')
      · exact ne_of_mem_sphere hz one_ne_zero h'
  set f : ℂ → ℂ := fun z => g (ε * z) with hf
  have hf0 : f 0 = 0 := OnePoint.coe_injective (by
    show ((g (ε * 0) : ℂ) : OnePoint ℂ) = origin
    rw [← he _ (hball 0 (mem_closedBall_self zero_le_one)), mul_zero, h0])
  have hfc : ContinuousOn f (closedBall 0 1) :=
    hd.continuousOn.comp (by fun_prop) hball
  have hfi : InjOn f (closedBall 0 1) := fun a ha b hb hab => by
    have := hinj (hin ε hε.le hε1.le a ha) (hin ε hε.le hε1.le b hb)
      ((he _ (hball a ha)).trans ((congrArg OnePoint.some hab).trans (he _ (hball b hb)).symm))
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') this
  have hfd : DifferentiableOn ℂ f (ball 0 1) := by
    refine hd.comp (by fun_prop) fun z hz => hball z (ball_subset_closedBall hz)
  have e2 := Disc.discClass_compl_eq hfc hfi one_pos hfd (by rw [hf0, norm_zero]; exact one_pos)
  rw [hf0] at e2
  have hfs : MapsTo f (sphere 0 1) ({0}ᶜ : Set ℂ) := fun z hz h => by
    have := hfi (sphere_subset_closedBall hz) (mem_closedBall_self zero_le_one)
      ((mem_singleton_iff.1 h).trans hf0.symm)
    exact ne_of_mem_sphere hz one_ne_zero this
  rw [e1, restrict_origin]
  have e3 := congrArg (push plane mapsTo_plane) e2
  rw [map_discClass hfc hfs, map_discClass (u := fun z : ℂ => z) continuousOn_id mapsTo_circle]
    at e3
  exact e3

/-- A map of the sphere that fixes only the origin and is injective and holomorphic near it has
degree one. -/
theorem push_eq_of_fixed (R : C(OnePoint ℂ, OnePoint ℂ)) (hR : Function.Injective R)
    (h0 : R origin = origin) {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (he : ∀ z ∈ ball (0 : ℂ) r, R z = (g z : OnePoint ℂ))
    (hd : DifferentiableOn ℂ g (ball 0 r)) :
    push R (mapsTo_empty _ _) fundamental = fundamental := by
  obtain ⟨k, hk : k • fundamental = _⟩ :=
    bijective_zsmul_sphereClass_id.2 (push R (mapsTo_empty _ _) fundamental)
  have h1 : restrict origin (k • fundamental) = restrict origin fundamental := by
    rw [hk, restrict_push R fun x hx => hR (hx.trans h0.symm)]
    exact discClass_origin (R.continuous.comp OnePoint.continuous_coe).continuousOn
      (fun a _ b _ hab => OnePoint.coe_injective (hR hab)) h0 hr he hd
  obtain rfl : k = 1 := restrict_smul_injective (h1.trans (by simp))
  rw [← hk, one_smul]

/-- The translation by `a`. -/
def translate (a : ℂ) : C(OnePoint ℂ, OnePoint ℂ) :=
  ((Homeomorph.addRight a).onePointCongr : C(OnePoint ℂ, OnePoint ℂ))

theorem translate_coe (a z : ℂ) : translate a (z : OnePoint ℂ) = ((z + a : ℂ) : OnePoint ℂ) := rfl

theorem translate_infty (a : ℂ) : translate a OnePoint.infty = OnePoint.infty := rfl

theorem injective_translate (a : ℂ) : Function.Injective (translate a) :=
  (Homeomorph.addRight a).onePointCongr.injective

/-- The inversion. -/
def invert : C(OnePoint ℂ, OnePoint ℂ) := ⟨sphereInv, continuous_sphereInv⟩

theorem injective_invert : Function.Injective invert :=
  Function.LeftInverse.injective sphereInv_sphereInv

theorem invert_invert : invert.comp invert = ContinuousMap.id _ :=
  ContinuousMap.ext sphereInv_sphereInv

theorem push_push (f g : C(OnePoint ℂ, OnePoint ℂ)) (z) :
    push f (mapsTo_empty _ ∅) (push g (mapsTo_empty _ ∅) z) =
      push (f.comp g) (mapsTo_empty _ ∅) z :=
  push_comp g f (mapsTo_empty _ ∅) (mapsTo_empty _ ∅) z

theorem push_id (z : relativeHomology ℤ (univ : Set (OnePoint ℂ)) ∅ (subset_univ ∅) 2) :
    push (ContinuousMap.id (OnePoint ℂ)) (mapsTo_empty _ ∅) z = z :=
  congrArg (fun φ => φ.hom z) (relativeHomology.map_id ℤ (subset_univ (∅ : Set (OnePoint ℂ)))
    (mapsTo_univ _ _) (mapsTo_empty _ _) 2)

/-- A translation has degree one: conjugated by the inversion it fixes only the origin. -/
theorem push_translate (a : ℂ) :
    push (translate a) (mapsTo_empty _ _) fundamental = fundamental := by
  have h := push_eq_of_fixed (invert.comp ((translate a).comp invert))
    (injective_invert.comp ((injective_translate a).comp injective_invert))
    (by simp [invert, origin, translate_infty]) (g := fun z => z / (1 + a * z))
    (r := (‖a‖ + 1)⁻¹) (by positivity) (fun z hz => ?_) ?_
  · obtain ⟨k, hk : k • fundamental = _⟩ :=
      bijective_zsmul_sphereClass_id.2 (push invert (mapsTo_empty _ _) fundamental)
    rw [← push_push, ← push_push, ← hk, map_zsmul, map_zsmul] at h
    have hkk : push invert (mapsTo_empty _ _) (k • fundamental) = fundamental := by
      rw [hk, push_push, push_congr invert_invert _ (mapsTo_empty _ _), push_id]
    rw [map_zsmul] at hkk
    have h' := congrArg (push invert (mapsTo_empty _ ∅)) h
    rw [map_zsmul, push_push, push_congr invert_invert _ (mapsTo_empty _ _), push_id, ← hk] at h'
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hkk
      have := restrict_smul_injective (a₁ := (1 : ℤ)) (a₂ := 0) (by
        show restrict origin ((1 : ℤ) • fundamental) = restrict origin ((0 : ℤ) • fundamental)
        rw [one_smul, zero_smul, ← hkk])
      exact one_ne_zero this
    obtain ⟨j, hj : j • fundamental = _⟩ :=
      bijective_zsmul_sphereClass_id.2 (push (translate a) (mapsTo_empty _ _) fundamental)
    rw [← hj, smul_smul] at h'
    have : j = 1 := by
      have := bijective_zsmul_sphereClass_id.1 h'
      exact mul_left_cancel₀ hk0 (this.trans (mul_one k).symm)
    rw [← hj, this, one_smul]
  · have hz1 : 1 + a * z ≠ 0 := fun e => by
      rw [mem_ball_zero_iff] at hz
      have hz' := mul_lt_mul_of_pos_right hz (by positivity : (0 : ℝ) < ‖a‖ + 1)
      rw [inv_mul_cancel₀ (by positivity)] at hz'
      have : ‖a * z‖ = 1 := by
        rw [show a * z = -1 by linear_combination e, norm_neg, norm_one]
      rw [norm_mul] at this
      nlinarith [norm_nonneg z]
    by_cases hz0 : z = 0
    · subst hz0
      simp [invert, translate_infty]
    show sphereInv (translate a (sphereInv z)) = _
    have hs : z⁻¹ + a ≠ 0 := fun e => hz1 (by
      have := congrArg (· * z) e
      simpa [add_mul, hz0] using this)
    rw [sphereInv_coe_of_ne hz0, translate_coe, sphereInv_coe_of_ne hs]
    congr 1
    field_simp
  · intro z hz
    have hz1 : 1 + a * z ≠ 0 := fun e => by
      rw [mem_ball_zero_iff] at hz
      have hz' := mul_lt_mul_of_pos_right hz (by positivity : (0 : ℝ) < ‖a‖ + 1)
      rw [inv_mul_cancel₀ (by positivity)] at hz'
      have : ‖a * z‖ = 1 := by
        rw [show a * z = -1 by linear_combination e, norm_neg, norm_one]
      rw [norm_mul] at this
      nlinarith [norm_nonneg z]
    exact ((differentiableAt_fun_id.mul (((differentiableAt_fun_id.const_mul a).const_add
      1).fun_inv hz1)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => div_eq_mul_inv w _)).differentiableWithinAt

/-- The inversion has degree one. -/
theorem push_invert : push invert (mapsTo_empty _ _) fundamental = fundamental := by
  have h := push_eq_of_fixed ((translate (-1)).comp (invert.comp (translate 1)))
    ((injective_translate _).comp (injective_invert.comp (injective_translate _)))
    (by simp [invert, origin, translate_coe, sphereInv_coe_of_ne one_ne_zero])
    (g := fun z => (z + 1)⁻¹ + -1) (r := 1) one_pos (fun z hz => ?_) ?_
  · rw [← push_push, ← push_push, push_translate] at h
    obtain ⟨k, hk : k • fundamental = _⟩ :=
      bijective_zsmul_sphereClass_id.2 (push invert (mapsTo_empty _ _) fundamental)
    rw [← hk, map_zsmul, push_translate] at h
    rw [← hk, h]
  · have hz1 : z + 1 ≠ 0 := fun e => by
      rw [mem_ball_zero_iff, show z = -1 by linear_combination e, norm_neg, norm_one] at hz
      exact lt_irrefl _ hz
    show translate (-1) (sphereInv (translate 1 z)) = _
    rw [translate_coe, sphereInv_coe_of_ne hz1, translate_coe]
  · intro z hz
    have hz1 : z + 1 ≠ 0 := fun e => by
      rw [mem_ball_zero_iff, show z = -1 by linear_combination e, norm_neg, norm_one] at hz
      exact lt_irrefl _ hz
    exact (((differentiableAt_fun_id.add_const (1 : ℂ)).fun_inv hz1).add_const
      (-1 : ℂ)).differentiableWithinAt

/-- **The local classes**: at every point the fundamental class is that of each injective disc
about it which is holomorphic there in the chart. -/
theorem push_sphereClass_eq_discClass (φ : ℂ → OnePoint ℂ) (hc : ContinuousOn φ (closedBall 0 1))
    (hinj : InjOn φ (closedBall 0 1))
    (hd : ∃ r > 0, DifferentiableOn ℂ (EuclideanHalfSpace.toComplex ∘
      chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ) (ball 0 r)) :
    restrict (φ 0) fundamental = discClass ({φ 0}ᶜ : Set (OnePoint ℂ)) φ := by
  set b := index (φ 0) with hb
  set a := coord b (φ 0) with ha
  obtain ⟨h, hinjh, hh, hdeg⟩ : ∃ h : OnePoint ℂ ≃ₜ OnePoint ℂ, Function.Injective h ∧
      (∀ z : ℂ, h z = param b (z + a)) ∧
      push (h : C(OnePoint ℂ, OnePoint ℂ)) (mapsTo_empty _ _) fundamental = fundamental := by
    cases b
    · exact ⟨(Homeomorph.addRight a).onePointCongr, Homeomorph.injective _, fun z => rfl,
        push_translate a⟩
    · refine ⟨(Homeomorph.addRight a).onePointCongr.trans sphereInvHomeomorph,
        Homeomorph.injective _, fun z => rfl, ?_⟩
      rw [push_congr (show (((Homeomorph.addRight a).onePointCongr.trans sphereInvHomeomorph :
          OnePoint ℂ ≃ₜ OnePoint ℂ) : C(OnePoint ℂ, OnePoint ℂ)) = invert.comp (translate a)
          from rfl) _ (mapsTo_empty _ _), ← push_push, push_translate, push_invert]
  have hq : h origin = φ 0 := by
    rw [hh, zero_add, ha, param_coord (SphereSurface.mem_chart_source.1 (mem_source_index _)).1]
  set ψ : ℂ → OnePoint ℂ := fun z => h.symm (φ z) with hψ
  obtain ⟨r, hr, hd⟩ := hd
  have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), φ z ∈ (chart b).source :=
    (hc.continuousAt (closedBall_mem_nhds 0 one_pos)).eventually
      ((chart b).open_source.mem_nhds (mem_source_index _))
  obtain ⟨r', hr', hsub⟩ := Metric.eventually_nhds_iff_ball.1 (hsrc.and (ball_mem_nhds 0 hr))
  have hψ0 : ψ 0 = origin := h.injective (by rw [hψ, h.apply_symm_apply, hq])
  have key : discClass ({origin}ᶜ : Set (OnePoint ℂ)) ψ = restrict origin fundamental := by
    refine discClass_origin (h.symm.continuous.comp_continuousOn hc)
      (h.symm.injective.comp_injOn hinj) hψ0
      (g := fun z => EuclideanHalfSpace.toComplex (chart b (φ z)) - lift - a) hr' (fun z hz => ?_)
      (fun z hz => ?_)
    · refine h.injective ?_
      rw [hψ, h.apply_symm_apply, hh, sub_add_cancel, toComplex_chart (hsub z hz).1,
        add_sub_cancel_right, param_coord (SphereSurface.mem_chart_source.1 (hsub z hz).1).1]
    · exact ((hd.sub_const lift).sub_const a).mono (fun w hw => (hsub w hw).2) z hz
  have hm : MapsTo (h : C(OnePoint ℂ, OnePoint ℂ)) ({origin}ᶜ : Set (OnePoint ℂ))
      ({φ 0}ᶜ : Set (OnePoint ℂ)) := fun x hx e => hx (h.injective ((mem_singleton_iff.1 e).trans
      hq.symm))
  have hs : MapsTo ψ (sphere 0 1) ({origin}ᶜ : Set (OnePoint ℂ)) := fun z hz e => by
    have := hinj (sphere_subset_closedBall hz) (mem_closedBall_self zero_le_one)
      (h.symm.injective ((mem_singleton_iff.1 e).trans hψ0.symm))
    exact ne_of_mem_sphere hz one_ne_zero this
  have e := congrArg (push (h : C(OnePoint ℂ, OnePoint ℂ)) hm) key
  have hψc : ContinuousOn ψ (closedBall 0 1) := h.symm.continuous.comp_continuousOn hc
  rw [map_discClass hψc hs, push_comp] at e
  rw [show discClass ({φ 0}ᶜ : Set (OnePoint ℂ)) φ =
    discClass ({φ 0}ᶜ : Set (OnePoint ℂ)) ((h : C(OnePoint ℂ, OnePoint ℂ)) ∘ ψ) from
    discClass_congr fun z _ => (h.apply_symm_apply (φ z)).symm, e]
  rw [push_congr (show (h : C(OnePoint ℂ, OnePoint ℂ)).comp (ContinuousMap.id _) =
      (ContinuousMap.id _).comp (h : C(OnePoint ℂ, OnePoint ℂ)) from rfl) _
      ((mapsTo_empty _ _).comp (mapsTo_empty (h : C(OnePoint ℂ, OnePoint ℂ)) ∅)),
    ← push_comp _ (ContinuousMap.id _) (mapsTo_empty _ ∅) (mapsTo_empty _ _), hdeg]

/-- The conjugation of the sphere. -/
def conjugate : C(OnePoint ℂ, OnePoint ℂ) :=
  (Complex.conjCLE.toHomeomorph.onePointCongr : C(OnePoint ℂ, OnePoint ℂ))

theorem conjugate_coe (z : ℂ) : conjugate z = ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) := rfl

/-- **Conjugation has degree minus one.** -/
theorem sphereClass_conj : push conjugate (mapsTo_empty _ _) fundamental = -fundamental := by
  obtain ⟨k, hk : k • fundamental = _⟩ :=
    bijective_zsmul_sphereClass_id.2 (push conjugate (mapsTo_empty _ _) fundamental)
  have h0 : conjugate origin = origin := by simp [origin, conjugate_coe]
  have h1 : restrict origin (k • fundamental) = restrict origin ((-1 : ℤ) • fundamental) := by
    rw [hk, restrict_push conjugate fun x hx =>
      (Complex.conjCLE.toHomeomorph.onePointCongr.injective (hx.trans h0.symm)),
      neg_one_zsmul, map_neg]
    have hc : ContinuousOn (fun z : ℂ => starRingEnd ℂ z) (closedBall 0 1) :=
      Complex.continuous_conj.continuousOn
    have hsph : MapsTo (fun z : ℂ => starRingEnd ℂ z) (sphere 0 1) ({0}ᶜ : Set ℂ) := fun z hz => by
      simpa using mapsTo_circle hz
    show discClass _ (plane ∘ fun z : ℂ => starRingEnd ℂ z) = _
    rw [← map_discClass hc hsph plane mapsTo_plane]
    have e : discClass ({0}ᶜ : Set ℂ) (fun z : ℂ => starRingEnd ℂ z) =
        discClass ({0}ᶜ : Set ℂ) fun z : ℂ =>
          Canon.Models.DiscSimplexModel.root 1 * starRingEnd ℂ z := by
      set c : ℂ := Canon.Models.DiscSimplexModel.root 1 with hcdef
      have hc0 : c ≠ 0 := by simp [hcdef, Canon.Models.DiscSimplexModel.root, Complex.ext_iff]
      refine Disc.discClass_eq_of_homotopy
        (fun t z => Complex.exp ((t : ℂ) * Complex.log c) * starRingEnd ℂ z) (by fun_prop) ?_ ?_ ?_
      · intro z _; simp
      · intro z _; simp [Complex.exp_log hc0]
      · intro t _ z hz h'
        simp at h'
        simp [h'] at hz
    rw [e, discClass_reflection, map_neg]
    exact congrArg Neg.neg sphereClass_id_triangle.symm
  obtain rfl : k = -1 := restrict_smul_injective h1
  rw [← hk, neg_one_zsmul]

end ContactCurves.SkeinScheme.SphereDegree
