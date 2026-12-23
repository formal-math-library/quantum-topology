/-
The signed length of an arc as a signed distance of two horocycles.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.Point
import Canon.Lemmas.Teichmuller.FaceSides
import Canon.Lemmas.Teichmuller.Penner.MappingClassTransport
import Canon.Lemmas.Teichmuller.Penner.PennerShearForm

/-!
# The signed distance between two horocycles

Kashaev's number `δ` of an ideal arc is the signed distance between the horocycles about the
punctures at its ends, along the geodesic isotopic to it (formula (3)).  The library reads it off
a lift of the arc, as the time in which the geodesic with the same ends goes from one horocycle to
the other.  Here it is the distance of two sets, the horocycles, when the horoballs are disjoint,
and minus the length of the overlap otherwise, and the geodesic is one in the isotopy class of the
arc; for the edges of an ideal triangulation this geodesic exists.

## Main results

* `Checks.SignedDistance.signedLength_eq_signedDistance`: the signed length of any arc isotopic to
  a geodesic.
* `Checks.SignedDistance.exists_geodesic`: a metric for which all edges are geodesics.
* `Checks.SignedDistance.exists_signedLength_eq`: the two together.
-/

open UpperHalfPlane Topology Filter Set Teichmuller
open scoped MatrixGroups

noncomputable section

namespace Checks.SignedDistance

/-- A far point of a geodesic from infinity is about as far from `z` as its height says. -/
theorem eventually_dist_le {β : ℝ → ℍ} (hβ : Isometry β) (h : Tendsto β atBot atImInfty) (z : ℍ) :
    ∀ᶠ t in atTop, dist z (β (-t)) ≤ t + Real.log (β 0).im - Real.log z.im +
      |z.re - (β 0).re| / ((β 0).im * Real.exp t) := by
  filter_upwards [eventually_ge_atTop (Real.log z.im - Real.log (β 0).im)] with t ht
  obtain ⟨hre, him⟩ := geodesic_re_im hβ h (-t)
  rw [neg_neg] at him
  have h0 := (β 0).im_pos
  let m : ℍ := ⟨⟨z.re, (β (-t)).im⟩, (β (-t)).im_pos⟩
  have hm : m.im = (β (-t)).im := rfl
  refine (dist_triangle z m _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [dist_of_re_eq (show z.re = m.re from rfl), hm, him,
      Real.log_mul h0.ne' (Real.exp_ne_zero t), Real.log_exp, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    ring
  · refine (dist_le_dist_coe_div_sqrt m _).trans (le_of_eq ?_)
    rw [Complex.dist_of_im_eq (show (m : ℂ).im = ((β (-t) : ℍ) : ℂ).im from rfl), hm,
      Real.sqrt_mul_self (β (-t)).im_pos.le, him, Real.dist_eq]
    congr 2
    exact congrArg _ hre

variable {γ : ℝ → ℍ} {g₀ g₁ : SL(2, ℝ)}

/-- The points of two horoballs at the ends of a geodesic are at least as far from each other as
the points of the geodesic of the same depths. -/
theorem add_le_dist (hγ : Isometry γ) (h₀ : Tendsto (fun t => g₀⁻¹ • γ t) atBot atImInfty)
    (h₁ : Tendsto (fun t => g₁⁻¹ • γ t) atTop atImInfty) (δ : ℝ) (z w : ℍ) :
    δ + (Real.log (g₀⁻¹ • z).im - Real.log (g₀⁻¹ • γ 0).im) +
      (Real.log (g₁⁻¹ • w).im - Real.log (g₁⁻¹ • γ δ).im) ≤ dist z w := by
  have hrev : Isometry fun s : ℝ => δ - s := Isometry.of_dist_eq fun s u => dist_sub_left δ s u
  have h₁' : Tendsto (fun s => g₁⁻¹ • γ (δ - s)) atBot atImInfty :=
    h₁.comp (tendsto_atTop_add_const_left _ δ tendsto_neg_atBot_atTop)
  have hz := eventually_dist_le ((isometry_smul ℍ g₀⁻¹).comp hγ) h₀ (g₀⁻¹ • z)
  have hw := eventually_dist_le ((isometry_smul ℍ g₁⁻¹).comp (hγ.comp hrev)) h₁' (g₁⁻¹ • w)
  have hlim : ∀ a b : ℝ, 0 < b → Tendsto (fun t => a / (b * Real.exp t)) atTop (𝓝 0) :=
    fun a b hb => (Real.tendsto_exp_atTop.const_mul_atTop hb).const_div_atTop a
  have hsum := ((hlim |(g₀⁻¹ • z).re - (g₀⁻¹ • γ 0).re| _ (g₀⁻¹ • γ 0).im_pos).add
    (hlim |(g₁⁻¹ • w).re - (g₁⁻¹ • γ δ).re| _ (g₁⁻¹ • γ δ).im_pos)).const_add (dist z w)
  rw [add_zero, add_zero] at hsum
  refine ge_of_tendsto hsum ?_
  filter_upwards [hz, hw, eventually_ge_atTop (-δ / 2)] with t hz hw ht
  simp only [Function.comp_apply, dist_smul, sub_zero, sub_neg_eq_add] at hz hw
  have hγt : dist (γ (-t)) (γ (δ + t)) = δ + 2 * t := by
    rw [hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    ring
  have h1 := dist_triangle4 (γ (-t)) z w (γ (δ + t))
  rw [dist_comm (γ (-t)) z] at h1
  linarith

/-- The open horoball bounded by the lifted horocycle of length `h`. -/
def horoball (g : SL(2, ℝ)) (h : ℝ) : Set ℍ :=
  {z | 1 / h < (g⁻¹ • z).im}

open Classical in
/-- The signed distance between two horocycles along the geodesic `γ` that joins their centres:
their distance when the horoballs are disjoint, and otherwise the length, counted negatively, of
the part of `γ` in both horoballs. -/
def signedDistance (γ : ℝ → ℍ) (g₀ g₁ : SL(2, ℝ)) (h₀ h₁ : ℝ) : ℝ :=
  if Disjoint (horoball g₀ h₀) (horoball g₁ h₁) then
    sInf (image2 dist (liftedHorocycle g₀ h₀) (liftedHorocycle g₁ h₁))
  else -Metric.diam (range γ ∩ (horoball g₀ h₀ ∩ horoball g₁ h₁))

/-- The heights of the points of a geodesic over the two horocycles at its ends. -/
theorem im_geodesic (hγ : Isometry γ) (h₀ : Tendsto (fun t => g₀⁻¹ • γ t) atBot atImInfty)
    (h₁ : Tendsto (fun t => g₁⁻¹ • γ t) atTop atImInfty) (s t : ℝ) :
    (g₀⁻¹ • γ t).im = (g₀⁻¹ • γ s).im * Real.exp (s - t) ∧
      (g₁⁻¹ • γ t).im = (g₁⁻¹ • γ s).im * Real.exp (t - s) := by
  have hadd : Isometry fun u : ℝ => s + u := Isometry.of_dist_eq fun a b => dist_add_left s a b
  have hsub : Isometry fun u : ℝ => s - u := Isometry.of_dist_eq fun a b => dist_sub_left s a b
  have e₀ := (geodesic_re_im ((isometry_smul ℍ g₀⁻¹).comp (hγ.comp hadd))
    (h₀.comp (tendsto_atBot_add_const_left _ s tendsto_id)) (t - s)).2
  have e₁ := (geodesic_re_im ((isometry_smul ℍ g₁⁻¹).comp (hγ.comp hsub))
    (h₁.comp (tendsto_atTop_add_const_left _ s tendsto_neg_atBot_atTop)) (s - t)).2
  simpa using And.intro e₀ e₁

/-- The signed distance along a geodesic is the time between the two crossings. -/
theorem signedDistance_eq (hγ : Isometry γ)
    (h₀ : Tendsto (fun t => g₀⁻¹ • γ t) atBot atImInfty)
    (h₁ : Tendsto (fun t => g₁⁻¹ • γ t) atTop atImInfty) {r₀ r₁ s t : ℝ}
    (hs : γ s ∈ liftedHorocycle g₀ r₀) (ht : γ t ∈ liftedHorocycle g₁ r₁) :
    signedDistance γ g₀ g₁ r₀ r₁ = t - s := by
  rw [mem_liftedHorocycle_iff] at hs ht
  have hr₀ : 0 < 1 / r₀ := hs ▸ (g₀⁻¹ • γ s).im_pos
  have hr₁ : 0 < 1 / r₁ := ht ▸ (g₁⁻¹ • γ t).im_pos
  have hb₀ : ∀ u, γ u ∈ horoball g₀ r₀ ↔ u < s := fun u => by
    rw [horoball, mem_ofPred_eq, (im_geodesic hγ h₀ h₁ s u).1, hs, lt_mul_iff_one_lt_right hr₀,
      Real.one_lt_exp_iff, sub_pos]
  have hb₁ : ∀ u, γ u ∈ horoball g₁ r₁ ↔ t < u := fun u => by
    rw [horoball, mem_ofPred_eq, (im_geodesic hγ h₀ h₁ t u).2, ht, lt_mul_iff_one_lt_right hr₁,
      Real.one_lt_exp_iff, sub_pos]
  have key : ∀ z w : ℍ, t - s + (Real.log (g₀⁻¹ • z).im - Real.log (1 / r₀)) +
      (Real.log (g₁⁻¹ • w).im - Real.log (1 / r₁)) ≤ dist z w := fun z w => by
    have hadd : Isometry fun u : ℝ => u + s := Isometry.of_dist_eq fun a b => dist_add_right a b s
    have h := add_le_dist (hγ.comp hadd) (h₀.comp (tendsto_atBot_add_const_right _ s tendsto_id))
      (h₁.comp (tendsto_atTop_add_const_right _ s tendsto_id)) (t - s) z w
    simpa [hs, ht] using h
  unfold signedDistance
  split_ifs with hd
  · have hst : s ≤ t := le_of_not_gt fun hts => by
      have hm : (s + t) / 2 < s ∧ t < (s + t) / 2 := ⟨by linarith, by linarith⟩
      exact disjoint_left.1 hd ((hb₀ _).2 hm.1) ((hb₁ _).2 hm.2)
    refine IsLeast.csInf_eq ⟨⟨γ s, mem_liftedHorocycle_iff.2 hs, γ t, mem_liftedHorocycle_iff.2 ht,
      ?_⟩, ?_⟩
    · rw [hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    · rintro _ ⟨z, hz, w, hw, rfl⟩
      have h := key z w
      rw [mem_liftedHorocycle_iff.1 hz, mem_liftedHorocycle_iff.1 hw] at h
      linarith
  · have hts : t < s := lt_of_not_ge fun hst => hd (disjoint_left.2 fun z hz hz' => by
      have h := key z z
      rw [dist_self] at h
      have e₀ := Real.log_lt_log hr₀ hz
      have e₁ := Real.log_lt_log hr₁ hz'
      linarith)
    have e : range γ ∩ (horoball g₀ r₀ ∩ horoball g₁ r₁) = γ '' Ioo t s := by
      ext z
      constructor
      · rintro ⟨⟨u, rfl⟩, hu₀, hu₁⟩
        exact ⟨u, ⟨(hb₁ u).1 hu₁, (hb₀ u).1 hu₀⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, rfl⟩, (hb₀ u).2 hu.2, (hb₁ u).2 hu.1⟩
    rw [e, hγ.diam_image, Real.diam_Ioo hts.le, neg_sub]

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {p : ℍ → S} {q₀ q₁ : Puncture ι}

/-- **The signed length is the signed distance between the horocycles along the geodesic isotopic
to the arc.** -/
theorem signedLength_eq_signedDistance (hS : Surface.IsPuncturedSurface ι g n)
    (x : DecoratedSpace ι) {hp : IsFiniteAreaUniformization p}
    (hx : FiniteAreaSpace.mk p hp = x.forget) {A : Set S} (hγ : Isometry γ)
    (he : IsEmbedding (p ∘ γ)) (hA : IsotopyClass.mk (range (p ∘ γ)) = IsotopyClass.mk A)
    (hc₀ : IsCuspCoordinate ι p q₀ g₀) (hc₁ : IsCuspCoordinate ι p q₁ g₁)
    (h₀ : Tendsto (fun t => g₀⁻¹ • γ t) atBot atImInfty)
    (h₁ : Tendsto (fun t => g₁⁻¹ • γ t) atTop atImInfty) :
    x.signedLength A =
      signedDistance γ g₀ g₁ (x.horocycleLength q₀) (x.horocycleLength q₁) := by
  have hr₀ : 0 < 1 / (x.horocycleLength q₀ : ℝ) := one_div_pos.2 (x.horocycleLength q₀).2
  have hr₁ : 0 < 1 / (x.horocycleLength q₁ : ℝ) := one_div_pos.2 (x.horocycleLength q₁).2
  have hi₀ := (g₀⁻¹ • γ 0).im_pos
  have hi₁ := (g₁⁻¹ • γ 0).im_pos
  obtain ⟨s, hs⟩ : ∃ s, γ s ∈ liftedHorocycle g₀ (x.horocycleLength q₀ : ℝ) := by
    refine ⟨-Real.log (1 / x.horocycleLength q₀ / (g₀⁻¹ • γ 0).im), ?_⟩
    rw [mem_liftedHorocycle_iff, (im_geodesic hγ h₀ h₁ 0 _).1, zero_sub, neg_neg,
      Real.exp_log (div_pos hr₀ hi₀), mul_div_cancel₀ _ hi₀.ne']
  obtain ⟨t, ht⟩ : ∃ t, γ t ∈ liftedHorocycle g₁ (x.horocycleLength q₁ : ℝ) := by
    refine ⟨Real.log (1 / x.horocycleLength q₁ / (g₁⁻¹ • γ 0).im), ?_⟩
    rw [mem_liftedHorocycle_iff, (im_geodesic hγ h₀ h₁ 0 _).2, sub_zero,
      Real.exp_log (div_pos hr₁ hi₁), mul_div_cancel₀ _ hi₁.ne']
  have hadd : Isometry fun u : ℝ => u + s := Isometry.of_dist_eq fun a b => dist_add_right a b s
  have hb := h₀.comp (tendsto_atBot_add_const_right _ s tendsto_id)
  have ht' := h₁.comp (tendsto_atTop_add_const_right _ s tendsto_id)
  have hsl : DecoratedSpace.HasSignedLength x (range (p ∘ γ)) (t - s) :=
    ⟨p, hp, ⟨fun u => p (γ (u + s)), he.continuous.comp (continuous_add_const s)⟩,
      ⟨fun u => γ (u + s), hγ.continuous.comp (continuous_add_const s)⟩, fun u => γ (u + s), g₀, g₁,
      q₀, q₁, hx, he.comp (Homeomorph.addRight s).isEmbedding,
      (Homeomorph.addRight s).surjective.range_comp (p ∘ γ), fun _ => rfl, hc₀, hc₁,
      hγ.comp hadd, hb, ht', hb, ht', by simpa using hs, by simpa using ht⟩
  rw [signedDistance_eq hγ h₀ h₁ hs ht, ← DecoratedSpace.signedLength_eq_of_mk_eq hS x hA,
    hsl.signedLength_eq hS]

variable {F E : Type*}

/-- For a metric with shear parameters along an ideal triangulation every edge is a geodesic. -/
theorem exists_geodesic_of_isShearCoordinates (hS : Surface.IsPuncturedSurface ι g n)
    {T : Surface.IdealTriangulation S F E} {r : E → ℝ} (h : IsShearCoordinates T p id r) (e : E) :
    ∃ γ : ℝ → ℍ, Isometry γ ∧ Function.Injective (p ∘ γ) ∧ range (p ∘ γ) = T.edgeSet e := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  obtain ⟨f', k', hne, hs⟩ := exists_side_eq_of_not_isBoundaryEdge T f k fun hb => by
    refine T.not_isBoundarySide_of_isOfType hS.isOfType f k fun r hr => ?_
    exact hb.unique hr rfl
  obtain ⟨J, J', hJ, hJ', hJJ'⟩ := exists_isFaceLift_pair T h.1.2.1 h.1.2.2 hne hs
  obtain ⟨a, ha, -⟩ := h.2.2.2.2.2 f f' k k' hne hs J J' hJ hJ' hJJ'
  have hc : Continuous fun y => a • id (J y) := h.continuous_smul_dev hJ a
  have hside := h.re_smul_dev_eq_zero hne hs hJ hJ' hJJ' ha
  let z : ℝ → ℍ := fun u => ⟨⟨0, Real.exp u⟩, Real.exp_pos u⟩
  have hz : ∀ u, ∃ τ : Ioo (0 : ℝ) 1, J (sidePoint k τ) = a⁻¹ • z u := fun u => by
    obtain ⟨τ, hτ⟩ := ha.exists_sidePoint_eq hc hside (Real.exp_pos u)
    refine ⟨τ, eq_inv_smul_iff.2 (UpperHalfPlane.ext (hτ.trans ?_))⟩
    exact Complex.ext (by simp [z]) (by simp [z, Complex.exp_ofReal_re])
  refine ⟨fun u => a⁻¹ • z u, ?_, fun u v huv => ?_, ?_⟩
  · refine (isometry_smul ℍ a⁻¹).comp (Isometry.of_dist_eq fun u v => ?_)
    rw [dist_of_re_eq (show (z u).re = (z v).re from rfl)]
    exact congrArg₂ dist (Real.log_exp u) (Real.log_exp v)
  · obtain ⟨τ, hτ⟩ := hz u
    obtain ⟨τ', hτ'⟩ := hz v
    simp only [Function.comp_apply] at huv
    rw [← hτ, ← hτ', hJ.2, hJ.2] at huv
    have h1 := T.isSidePoint_faceMap_sideAt f k τ.2.1 τ.2.2
    have h2 := T.isSidePoint_faceMap_sideAt f k τ'.2.1 τ'.2.2
    have e : τ = τ' := Subtype.ext (h1.param_eq (by
      rw [show T.faceMap f ⟨_, _⟩ = _ from huv]; exact h2))
    rw [e, hτ', smul_left_cancel_iff] at hτ
    exact Real.exp_injective (congrArg UpperHalfPlane.im hτ).symm
  · rw [T.edgeSet_side f k]
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨τ, hτ⟩ := hz u
      exact ⟨sidePoint k τ, sidePoint_add_two k τ, by rw [← hJ.2, hτ]; rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Real.log (a • J y).im, ?_⟩
      rw [← hJ.2]
      refine congrArg p (inv_smul_eq_iff.2 (UpperHalfPlane.ext ?_))
      exact Complex.ext (hside y hy).symm (Real.exp_log (a • J y).im_pos)

/-- **The geodesic isotopic to an ideal arc exists.**  Every point of the decorated space has a
metric for which the edges of a given ideal triangulation are geodesics, from cusp to cusp. -/
theorem exists_geodesic (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) (x : DecoratedSpace ι) :
    ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p), FiniteAreaSpace.mk p hp = x.forget ∧
      ∀ e, ∃ (γ : ℝ → ℍ) (g₀ g₁ : SL(2, ℝ)) (q₀ q₁ : Puncture ι), Isometry γ ∧
        IsEmbedding (p ∘ γ) ∧ range (p ∘ γ) = T.edgeSet e ∧ IsCuspCoordinate ι p q₀ g₀ ∧
        IsCuspCoordinate ι p q₁ g₁ ∧ Tendsto (fun t => g₀⁻¹ • γ t) atBot atImInfty ∧
        Tendsto (fun t => g₁⁻¹ • γ t) atTop atImInfty := by
  have := hS.isOfType.t2Space
  obtain ⟨-, hlen, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength hS T
  obtain ⟨x', hx', p, hp, r, hfor, hr, -⟩ := exists_point_isShearCoordinates hS T
    (y := fun e => Real.exp (x.signedLength (T.edgeSet e) / 2)) fun _ => Real.exp_pos _
  obtain rfl : x' = x := Ψ.injective (funext fun e => Subtype.ext (by rw [hΨ, hΨ, hx']))
  refine ⟨p, hp, hfor.symm, fun e => ?_⟩
  obtain ⟨p', hp', a, l, -, c₀, c₁, q₀, q₁, hx, ha, hrange, hl, hc₀, hc₁, -, hl₀, hl₁, -⟩ :=
    (hlen x' e).1
  have hcov := hr.1.2.1
  -- the geodesic runs along the edge in the direction of `a`
  obtain ⟨γ, φ, hγ, hφ⟩ : ∃ (γ : ℝ → ℍ) (φ : ℝ ≃o ℝ), Isometry γ ∧ ∀ t, p (γ t) = a (φ t) := by
    obtain ⟨β, hβ, hinj, hβe⟩ := exists_geodesic_of_isShearCoordinates hS hr e
    have hmem : ∀ t, p (β t) ∈ range a := fun t => by
      rw [hrange, ← hβe]
      exact mem_range_self t
    let φ : ℝ → ℝ := fun t => ha.toHomeomorph.symm ⟨p (β t), hmem t⟩
    have hφ : ∀ t, a (φ t) = p (β t) := fun t =>
      congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply _)
    have hcont : Continuous φ := ha.toHomeomorph.symm.continuous.comp
      ((hcov.continuous.comp hβ.continuous).subtype_mk hmem)
    have hφi : Function.Injective φ := fun s t h => hinj (by
      rw [Function.comp_apply, Function.comp_apply, ← hφ, ← hφ, h])
    have hφs : Function.Surjective φ := fun s => by
      obtain ⟨t, ht⟩ : a s ∈ range (p ∘ β) := by
        rw [hβe, ← hrange]
        exact mem_range_self s
      exact ⟨t, ha.injective ((hφ t).trans ht)⟩
    rcases hcont.strictMono_of_inj hφi with hm | hm
    · exact ⟨β, hm.orderIsoOfSurjective φ hφs, hβ, fun t => (hφ t).symm⟩
    · have hm' : StrictMono fun t => φ (-t) := fun s t hst => hm (neg_lt_neg hst)
      exact ⟨fun t => β (-t), hm'.orderIsoOfSurjective _ (hφs.comp neg_surjective),
        hβ.comp (Isometry.of_dist_eq dist_neg_neg), fun t => (hφ (-t)).symm⟩
  have hpγ : p ∘ γ = a ∘ φ := funext hφ
  -- a lift of the arc for the metric `p`
  obtain ⟨h, f, hh, hf⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 (hx.trans hfor)
  have hfp : ∀ z, p (f z) = h (p' z) := fun z => (congrFun hf z).symm
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
  obtain ⟨k, hk, -, hkeep⟩ := hΔ.exists_lift_of_isotopicB hS (isotopicB_symm_refl hh)
  have hlift : ∀ t, p (k (f (l t))) = a t := fun t => by
    rw [hk, hfp, hl, Homeomorph.symm_apply_apply]
  obtain ⟨d, hd, hd0⟩ := (hΔ.2.2.2 (k (f (l (φ 0)))) (γ 0)).1 (by rw [hlift, hφ])
  have hγl : (fun t => d • k (f (l (φ t)))) = γ :=
    hcov.eq_of_comp_eq ((continuous_const_smul d).comp (k.continuous.comp (f.continuous.comp
      (l.continuous.comp φ.continuous)))) hγ.continuous
      (funext fun t => by simp only [Function.comp_apply, hΔ.apply_smul hd, hlift, hφ]) 0 hd0
  -- the cusps at its ends
  have hend : ∀ {L : Filter ℝ} {c : SL(2, ℝ)} {q : Puncture ι}, Tendsto φ L L →
      IsCuspCoordinate ι p' q c → Tendsto (fun t => c⁻¹ • l t) L atImInfty →
      ∃ c', IsCuspCoordinate ι p q c' ∧ Tendsto (fun t => c'⁻¹ • γ t) L atImInfty := by
    intro L c q hL hc hlc
    obtain ⟨c', hc', him⟩ := hc.exists_of_isometry hS hh f.isometry hfp
    refine ⟨d * c', Skein.RogerYang.Classical.isCuspCoordinate_mul hΔ hd hc', ?_⟩
    have hm : Tendsto (fun t => c'⁻¹ • f (l t)) L atImInfty :=
      atImInfty_basis.tendsto_right_iff.2 fun A _ =>
        (atImInfty_basis.tendsto_right_iff.1 hlc A trivial).mono fun t ht => by
          simpa [him] using ht
    have := tendsto_smul_of_keeps (hkeep q.1 q.2 c' (hc'.isCuspChart hΔ hS hp)) (hm.comp hL)
    simpa [← hγl, mul_smul] using this
  obtain ⟨g₀, hg₀, h₀⟩ := hend φ.tendsto_atBot hc₀ hl₀
  obtain ⟨g₁, hg₁, h₁⟩ := hend φ.tendsto_atTop hc₁ hl₁
  refine ⟨γ, g₀, g₁, q₀, q₁, hγ, ?_, ?_, hg₀, hg₁, h₀, h₁⟩
  · rw [hpγ]
    exact ha.comp φ.toHomeomorph.isEmbedding
  · rw [hpγ, φ.surjective.range_comp, hrange]

/-- **The signed length of an edge**: the edge is isotopic to a geodesic between two punctures,
and its signed length is the signed distance between the horocycles along this geodesic. -/
theorem exists_signedLength_eq (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) (x : DecoratedSpace ι) (e : E) :
    ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p) (γ : ℝ → ℍ) (g₀ g₁ : SL(2, ℝ))
      (q₀ q₁ : Puncture ι), FiniteAreaSpace.mk p hp = x.forget ∧ Isometry γ ∧
      IsEmbedding (p ∘ γ) ∧ IsotopyClass.mk (range (p ∘ γ)) = IsotopyClass.mk (T.edgeSet e) ∧
      IsCuspCoordinate ι p q₀ g₀ ∧ IsCuspCoordinate ι p q₁ g₁ ∧
      x.signedLength (T.edgeSet e) =
        signedDistance γ g₀ g₁ (x.horocycleLength q₀) (x.horocycleLength q₁) := by
  obtain ⟨p, hp, hx, h⟩ := exists_geodesic hS T x
  obtain ⟨γ, g₀, g₁, q₀, q₁, hγ, he, hr, hc₀, hc₁, h₀, h₁⟩ := h e
  have hA := congrArg IsotopyClass.mk hr
  exact ⟨p, hp, γ, g₀, g₁, q₀, q₁, hx, hγ, he, hA, hc₀, hc₁,
    signedLength_eq_signedDistance hS x hx hγ he hA hc₀ hc₁ h₀ h₁⟩

end Checks.SignedDistance
