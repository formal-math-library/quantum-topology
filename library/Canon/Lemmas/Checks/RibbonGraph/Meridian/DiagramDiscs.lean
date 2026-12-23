import Canon.Lemmas.Checks.RibbonGraph.Meridian.SmallCurves
import Canon.Lemmas.RibbonGraph.AnnulusShift
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.RibbonGraph.DiscFrames
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.RibbonGraph.TransverseDisc

/-!
# Small circles around a ribbon of a diagram

All small circles that turn around one ribbon of a ribbon diagram by the right-hand rule are freely
homotopic off the diagram.  The circles may lie in any smooth disc that crosses the ribbon once.

* `Checks.RibbonGraph.homotopicOff_innerDisc`: discs that cross the ribbon at an inner point.
* `Checks.RibbonGraph.homotopicOff_annularDisc`: discs that cross an annulus anywhere.
* `Checks.RibbonGraph.homotopicOff_endDisc`: discs that cross the ribbon at an end attached to a
  coupon.  The coupon then lies on one side of the disc, and the circles move to the other side.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Topology

universe v u

noncomputable section

namespace Checks.RibbonGraph

/-- The third coordinate of a vector, read off from its image under a linear map of space. -/
theorem det3_map (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (a : ℝ × ℝ × ℝ) :
    det3 (L (1, 0, 0)) (L (0, 1, 0)) (L a) =
      a.2.2 * det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) := by
  have h : L a = a.1 • L (1, 0, 0) + a.2.1 • L (0, 1, 0) + a.2.2 • L (0, 0, 1) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext <;> simp
  rw [h, det3_add_right, det3_combination, zero_add, det3_smul_right]

/-- Let a function on the plane vanish at a point of a horizontal side of the unit square, but at no
other point of the square near it.  If it decreases in a direction that points into the square, then
it is nowhere positive on the square near the point. -/
theorem eventually_nonpos {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ} {top : Bool}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hf : HasFDerivAt f f' (x, level top))
    (hfc : ∀ᶠ q in 𝓝 (x, level top), ContinuousAt f q) (h0 : f (x, level top) = 0)
    (hne : ∀ᶠ q in 𝓝 (x, level top), q ∈ unitSquare → f q = 0 → q = (x, level top)) {w : ℝ × ℝ}
    (hw : outward top * w.2 < 0) (hfw : f' w < 0) :
    ∀ᶠ q in 𝓝 (x, level top), q ∈ unitSquare → f q ≤ 0 := by
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hfc.and hne)
  -- a point inside the square at which the function is negative
  obtain ⟨p, hpη, hp1, hp2, hfp⟩ : ∃ p ∈ Metric.ball (x, level top) η, p.1 ∈ Ioo (0 : ℝ) 1 ∧
      p.2 ∈ Ioo (0 : ℝ) 1 ∧ f p < 0 := by
    have h1 : HasDerivAt (fun l : ℝ => f ((x, level top) + l • w)) (f' w) 0 := by
      have h2 : HasDerivAt (fun l : ℝ => (x, level top) + l • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (x, level top)
      refine HasFDerivAt.comp_hasDerivAt (f := fun l : ℝ => (x, level top) + l • w) 0 ?_ h2
      simpa using hf
    have h3 := (hasDerivAt_iff_tendsto_slope_left_right.1 h1).2.eventually_lt_const hfw
    have h4 : Tendsto (fun l : ℝ => (x, level top) + l • w) (𝓝[>] 0) (𝓝 (x, level top)) := by
      refine (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    have h5 : ∀ᶠ l : ℝ in 𝓝[>] 0, ((x, level top) + l • w).1 ∈ Ioo (0 : ℝ) 1 :=
      (continuous_fst.tendsto _).comp h4 |>.eventually (isOpen_Ioo.mem_nhds hx)
    have h6 : ∀ᶠ l : ℝ in 𝓝[>] 0, |l * w.2| < 1 := by
      have h7 : Tendsto (fun l : ℝ => |l * w.2|) (𝓝[>] 0) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      exact h7.eventually_lt_const one_pos
    obtain ⟨l, ⟨⟨⟨h8, h9⟩, h10⟩, h11⟩, hl⟩ := ((((h3.and (h4.eventually
      (Metric.ball_mem_nhds _ hη))).and h5).and h6).and self_mem_nhdsWithin).exists
    refine ⟨_, h9, h10, ?_, ?_⟩
    · have h12 := abs_lt.1 h11
      have h13 := mul_neg_of_pos_of_neg (mem_Ioi.1 hl) hw
      cases top <;> simp only [outward, level, Prod.snd_add, Prod.smul_snd, smul_eq_mul, if_true,
        if_false, Bool.false_eq_true] at h13 ⊢ <;> constructor <;> linarith
    · rw [slope_def_field, zero_smul, add_zero, h0, sub_zero, sub_zero, div_neg_iff] at h8
      exact (h8.resolve_left fun h => h.2.not_gt hl).1
  filter_upwards [Metric.ball_mem_nhds _ hη] with q hq hqS
  by_contra! hfq
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • q + s • p ∈ Metric.ball (x, level top) η ∧
      (1 - s) • q + s • p ∈ unitSquare := fun s hs =>
    ⟨convex_ball _ _ hq hpη (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _),
      ((convex_Icc 0 1).prod (convex_Icc 0 1)) hqS
        ⟨Ioo_subset_Icc_self hp1, Ioo_subset_Icc_self hp2⟩ (sub_nonneg.2 hs.2) hs.1
        (sub_add_cancel _ _)⟩
  have hcont : ContinuousOn (fun s : ℝ => f ((1 - s) • q + s • p)) (Icc 0 1) := fun s hs =>
    ((hball _ (hseg s hs).1).1.comp (f := fun s : ℝ => (1 - s) • q + s • p)
      (by fun_prop)).continuousWithinAt
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hcont (a := 0)
    ⟨by simpa using hfp.le, by simpa using hfq.le⟩
  have h1 := congrArg Prod.snd ((hball _ (hseg s hs).1).2 (hseg s hs).2 hfs)
  have hs0 : 0 < s := hs.1.lt_of_ne fun h => by
    rw [← h] at hfs
    simp at hfs
    exact hfq.ne' hfs
  have h2 := mul_pos hs0 hp2.1
  have h3 := mul_pos hs0 (sub_pos.2 hp2.2)
  have h4 := mul_nonneg (sub_nonneg.2 hs.2) hqS.2.1
  have h5 := mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hqS.2.2)
  cases top <;> simp only [level, Prod.snd_add, Prod.smul_snd, smul_eq_mul, if_true, if_false,
    Bool.false_eq_true] at h1 <;> linarith

/-- A map of space with a right-handed differential at the origin has an inverse near its value
there. -/
theorem exists_localInverse {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : ContDiffAt ℝ 1 G 0)
    (hdet : 0 < det3 (fderiv ℝ G 0 (1, 0, 0)) (fderiv ℝ G 0 (0, 1, 0)) (fderiv ℝ G 0 (0, 0, 1))) :
    ∃ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiffAt ℝ 1 Ψ (G 0) ∧ (∀ᶠ q in 𝓝 0, Ψ (G q) = q) ∧
      ∀ᶠ p in 𝓝 (G 0), G (Ψ p) = p := by
  set L := fderiv ℝ G 0 with hL
  have hsurj : Function.Surjective L := fun q => by
    obtain ⟨x, y, z, rfl⟩ := exists_combination_of_det3_ne_zero hdet.ne' q
    refine ⟨x • (1, 0, 0) + y • (0, 1, 0) + z • (0, 0, 1), ?_⟩
    simp only [map_add, map_smul]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective (f := (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))).2 hsurj
  set A : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj) with hA
  have hA' : HasFDerivAt G (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) 0 := by
    rw [hA, ContinuousLinearEquiv.coe_ofBijective]
    exact (hG.differentiableAt (by simp)).hasFDerivAt
  have hs := hG.hasStrictFDerivAt' hA' (by simp)
  exact ⟨hG.localInverse hA' (by simp), hG.to_localInverse hA' (by simp),
    hs.eventually_left_inverse, hs.eventually_right_inverse⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B) (ρ : Fin D.graph.ribbons) {O : Set (ℝ × ℝ × ℝ)}

/-- The circle of radius `r` around the point `p`, in the plane of the vectors `u` and `v`. -/
def flatCircle (p u v : ℝ × ℝ × ℝ) (r : ℝ) (z : Circle) : ℝ × ℝ × ℝ :=
  p + r • ((z : ℂ).re • u + (z : ℂ).im • v)

/-- Small circles around two inner points of a ribbon of a diagram, each turning around the ribbon
by the right-hand rule, are homotopic off the diagram and inside any open set that contains it. -/
theorem homotopicOff_flatCircle (hO : IsOpen O) (hsub : D.support ⊆ O) {s s' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1) {u v u' v' : ℝ × ℝ × ℝ}
    (h : 0 < det3 u v (outward (D.graph.dir ρ) • deriv (D.strand ρ) s))
    (h' : 0 < det3 u' v' (outward (D.graph.dir ρ) • deriv (D.strand ρ) s')) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOff (O \ D.support)ᶜ (flatCircle (D.strand ρ s) u v r)
      (flatCircle (D.strand ρ s') u' v' r) := by
  refine D.frames_rel ρ (R := fun a b => ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOff (O \ D.support)ᶜ
    (flatCircle (D.strand ρ a.1) a.2.1 a.2.2 r) (flatCircle (D.strand ρ b.1) b.2.1 b.2.2 r))
    (fun a b c _ _ hab hbc => ?_) (fun S U V hS hU hV hI hdet => ?_) hs hs' h h'
  · filter_upwards [hab, hbc] with r h1 h2 using h1.trans h2
  · have hne : ∀ τ, det3 (U τ) (V τ) (deriv (D.strand ρ) (S τ)) ≠ 0 := fun τ h0 => by
      have := hdet τ
      rw [det3_smul_right, h0, mul_zero] at this
      exact lt_irrefl _ this
    filter_upwards [D.eventually_circle_notMem ρ hO (inter_subset_left.trans hsub) hS hU hV hI hne]
      with r hr
    refine HomotopicOff.of_family (H := fun τ => flatCircle (D.strand ρ (S τ)) (U τ) (V τ) r)
      ?_ fun τ z => ?_
    · have := (D.strand_contDiff ρ).continuous
      unfold flatCircle
      fun_prop
    · have h1 := hr τ (z : ℂ).re (z : ℂ).im (by
        have := Circle.normSq_coe z
        rwa [Complex.normSq_apply, ← sq, ← sq] at this)
      rw [notMem_compl_iff, flatCircle, smul_add, smul_smul, smul_smul, ← add_assoc]
      exact h1

/-- The points of a diagram near a point `p` of space have parameters near those of `p`. -/
theorem eventually_mem_support {p : ℝ × ℝ × ℝ} {U : Fin D.graph.ribbons → Set ℝ}
    {W : Fin D.graph.coupons → Set (ℝ × ℝ)}
    (hU : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, D.strand r t = p → U r ∈ 𝓝 t)
    (hW : ∀ c, ∀ q ∈ unitSquare, D.plaque c q = p → W c ∈ 𝓝 q) :
    ∀ᶠ q in 𝓝 p, q ∈ D.support → (∃ r, q ∈ D.strand r '' (Icc 0 1 ∩ U r)) ∨
      ∃ c, q ∈ D.plaque c '' (unitSquare ∩ W c) := by
  have key : ∀ {X : Type} [TopologicalSpace X] {f : X → ℝ × ℝ × ℝ} {S V : Set X}, Continuous f →
      IsCompact S → (∀ x ∈ S, f x = p → V ∈ 𝓝 x) →
      ∀ᶠ q in 𝓝 p, q ∈ f '' S → q ∈ f '' (S ∩ V) := by
    intro X _ f S V hf hS hV
    have h1 : p ∉ f '' (S \ interior V) := by
      rintro ⟨x, ⟨hx, hxV⟩, rfl⟩
      exact hxV (mem_interior_iff_mem_nhds.2 (hV x hx rfl))
    filter_upwards [((hS.diff isOpen_interior).image hf).isClosed.isOpen_compl.mem_nhds h1]
      with q hq
    rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx, interior_subset (by_contra fun h => hq ⟨x, ⟨hx, h⟩, rfl⟩)⟩, rfl⟩
  filter_upwards [eventually_all.2 fun r =>
      key (D.strand_contDiff r).continuous isCompact_Icc (hU r),
    eventually_all.2 fun c =>
      key (D.plaque_contDiff c).continuous (isCompact_Icc.prod isCompact_Icc) (hW c)] with q h1 h2
  rintro (h | h)
  · exact (mem_iUnion.1 h).elim fun r hr => Or.inl ⟨r, h1 r hr⟩
  · exact (mem_iUnion.1 h).elim fun c hc => Or.inr ⟨c, h2 c hc⟩

/-- Near an inner point of a ribbon, the points of the diagram are the points of the ribbon near
that point. -/
theorem eventually_mem_strand (hO : IsOpen O) (hsub : D.support ⊆ O) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {V : Set ℝ} (hV : V ∈ 𝓝 s) :
    ∀ᶠ p in 𝓝 (D.strand ρ s), p ∈ (O \ D.support)ᶜ → p ∈ D.strand ρ '' V := by
  have hs₀ : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have h1 := eventually_mem_support D (p := D.strand ρ s) (U := fun r => {t | r = ρ ∧ t ∈ V})
    (W := fun _ => ∅) (fun r t ht hts => ?_) fun c q hq hqp => ?_
  · filter_upwards [h1, hO.mem_nhds (hsub (.inl (mem_iUnion.2 ⟨ρ, s, hs₀, rfl⟩)))] with p h2 hpO hp
    obtain ⟨r, t, ⟨-, rfl, ht⟩, rfl⟩ | ⟨c, q, ⟨-, hq⟩, -⟩ := h2 (by_contra fun h => hp ⟨hpO, h⟩)
    · exact ⟨t, ht, rfl⟩
    · exact hq.elim
  · obtain ⟨rfl, h2⟩ := D.strand_injective r ρ t s ht hs₀ hts
    obtain rfl : t = s := h2.resolve_right fun h => by
      have h3 : |t - s| < 1 := abs_lt.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
      exact h3.ne h.2
    simpa using hV
  · obtain ⟨e, top, -, he, -⟩ := D.strand_plaque ρ c s q hs₀ hq hqp.symm
    cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]

/-- A small circle around an inner point of a ribbon, in a smooth disc that crosses the ribbon by
the right-hand rule, is homotopic to the circle in the tangent plane of the disc. -/
theorem homotopicOff_disc (hO : IsOpen O) (hsub : D.support ⊆ O) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {g : ℂ → ℝ × ℝ × ℝ} {L : ℂ →L[ℝ] ℝ × ℝ × ℝ} (hg : HasFDerivAt g L 0)
    (hgc : ∀ᶠ ζ in 𝓝 0, ContinuousAt g ζ) (h0 : g 0 = D.strand ρ s)
    (hL : 0 < det3 (L 1) (L Complex.I) (outward (D.graph.dir ρ) • deriv (D.strand ρ) s)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOff (O \ D.support)ᶜ (fun z => g (r * z))
      (flatCircle (D.strand ρ s) (L 1) (L Complex.I) r) := by
  have hLz : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := by
    intro z
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have hγ : HasDerivAt (D.strand ρ) (deriv (D.strand ρ) s) s :=
    ((D.strand_contDiff ρ).differentiable (by simp) s).hasDerivAt
  have hv : deriv (D.strand ρ) s ≠ 0 :=
    (D.framing_independent ρ s (Ioo_subset_Icc_self hs)).ne_zero 0
  have hgerm := homotopicOff_germ hγ hv
    (fun V hV => eventually_mem_strand D ρ hO hsub hs hV) hg hgc h0 fun z a hz => ?_
  · filter_upwards [hgerm] with r hr
    have h1 : flatCircle (D.strand ρ s) (L 1) (L Complex.I) r =
        fun z : Circle => D.strand ρ s + r • L z := funext fun z => by rw [flatCircle, ← hLz]
    rwa [h1]
  · set w := deriv (D.strand ρ) s
    rw [hLz] at hz
    have hd : det3 (L 1) (L Complex.I) w ≠ 0 := fun h => by
      rw [det3_smul_right, h, mul_zero] at hL
      exact lt_irrefl _ hL
    have h1 : (z : ℂ).re * det3 (L 1) (L Complex.I) w = 0 := by
      have h2 : det3 ((z : ℂ).re • L 1 + (z : ℂ).im • L Complex.I) (L Complex.I) w =
          (z : ℂ).re * det3 (L 1) (L Complex.I) w := by
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [← h2, hz]
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have h3 : (z : ℂ).im * det3 (L 1) (L Complex.I) w = 0 := by
      have h2 : det3 (L 1) ((z : ℂ).re • L 1 + (z : ℂ).im • L Complex.I) w =
          (z : ℂ).im * det3 (L 1) (L Complex.I) w := by
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [← h2, hz]
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have h4 : (z : ℂ) = 0 := Complex.ext ((mul_eq_zero.1 h1).resolve_right hd)
      ((mul_eq_zero.1 h3).resolve_right hd)
    exact z.coe_ne_zero h4

/-- The horizontal plane of space as a linear map of the complex plane. -/
def planeL : ℂ →L[ℝ] ℝ × ℝ × ℝ :=
  Complex.reCLM.prod (Complex.imCLM.prod 0)

/-- The small circles in a disc that crosses a ribbon at an inner point from below to above are
homotopic, off the diagram, to the small circles around any inner point of the ribbon that turn by
the right-hand rule. -/
theorem homotopicOff_innerDisc (hO : IsOpen O) (hsub : D.support ⊆ O) {t s : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG0 : G 0 = D.strand ρ t) (hG : ContDiffAt ℝ 1 G 0)
    (hpos : 0 < det3 (fderiv ℝ G 0 (1, 0, 0)) (fderiv ℝ G 0 (0, 1, 0))
      (outward (D.graph.dir ρ) • deriv (D.strand ρ) t)) {u v : ℝ × ℝ × ℝ}
    (huv : 0 < det3 u v (outward (D.graph.dir ρ) • deriv (D.strand ρ) s)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOff (O \ D.support)ᶜ (fun z => G (plane (r * z)))
      (flatCircle (D.strand ρ s) u v r) := by
  have hp0 : planeL 0 = 0 := map_zero _
  have h1 : HasFDerivAt (fun ζ => G (plane ζ)) ((fderiv ℝ G 0).comp planeL) 0 := by
    have h2 : HasFDerivAt G (fderiv ℝ G 0) (planeL 0) := by
      rw [hp0]
      exact (hG.differentiableAt (by simp)).hasFDerivAt
    exact h2.comp 0 planeL.hasFDerivAt
  have h3 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ContinuousAt (fun ζ => G (plane ζ)) ζ := by
    have h4 : Tendsto planeL (𝓝 0) (𝓝 0) := by
      simpa using planeL.continuous.tendsto 0
    filter_upwards [h4.eventually (hG.eventually (by simp))] with ζ hζ
    exact ContinuousAt.comp (f := planeL) hζ.continuousAt planeL.continuous.continuousAt
  have e1 : (fderiv ℝ G 0).comp planeL 1 = fderiv ℝ G 0 (1, 0, 0) := by simp [planeL]
  have e2 : (fderiv ℝ G 0).comp planeL Complex.I = fderiv ℝ G 0 (0, 1, 0) := by simp [planeL]
  rw [← e1, ← e2] at hpos
  filter_upwards [homotopicOff_disc D ρ hO hsub ht h1 h3 hG0 hpos,
    homotopicOff_flatCircle D ρ hO hsub ht hs hpos huv] with r h4 h5 using h4.trans h5

/-- The same for a disc that crosses an annulus at any of its points. -/
theorem homotopicOff_annularDisc (hO : IsOpen O) (hsub : D.support ⊆ O)
    (hρ : D.graph.annular ρ = true) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG0 : G 0 = D.strand ρ t) (hG : ContDiffAt ℝ 1 G 0)
    (hpos : 0 < det3 (fderiv ℝ G 0 (1, 0, 0)) (fderiv ℝ G 0 (0, 1, 0))
      (outward (D.graph.dir ρ) • deriv (D.strand ρ) t)) {u v : ℝ × ℝ × ℝ}
    (huv : 0 < det3 u v (outward (D.graph.dir ρ) • deriv (D.strand ρ) s)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOff (O \ D.support)ᶜ (fun z => G (plane (r * z)))
      (flatCircle (D.strand ρ s) u v r) := by
  have hsh : ∀ σ, (D.shiftAnnulus ρ hρ σ).support = D.support := fun σ => by
    rw [Diagram.support_eq_figure, Diagram.figure_shiftAnnulus, ← Diagram.support_eq_figure]
  have hst : ∀ σ, (D.shiftAnnulus ρ hρ σ).strand ρ = fun x => D.strand ρ (x + σ) := fun σ => by
    funext x
    exact congrArg (D.strand ρ) (if_pos rfl)
  have hd : ∀ σ x, deriv ((D.shiftAnnulus ρ hρ σ).strand ρ) x = deriv (D.strand ρ) (x + σ) := by
    intro σ x
    rw [hst, deriv_comp_add_const]
  -- a frame at an inner point of both diagrams
  obtain ⟨u', v', -, h', -⟩ := D.exists_transverse_disc_at ρ (s₀ := (t + 1) / 3)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ isOpen_univ (mem_univ _)
  have key := homotopicOff_innerDisc (D.shiftAnnulus ρ hρ (t - 1 / 2)) ρ hO
    ((hsh _).trans_subset hsub) (t := 1 / 2) (s := (t + 1) / 3 - (t - 1 / 2))
    ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ (G := G) (u := u') (v := v')
    ?_ hG ?_ ?_
  · rw [hsh, hst] at key
    filter_upwards [key, homotopicOff_flatCircle D ρ hO hsub
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ hs h' huv] with r h1 h2
    refine h1.trans ?_
    simpa using h2
  · rw [hst, hG0]
    simp
  · rw [hd, add_sub_cancel]
    exact hpos
  · rw [hd, sub_add_cancel]
    exact h'

/-- All small circles around an inner point of a ribbon, in one plane, are homotopic off the
diagram. -/
theorem homotopicOff_radius (hO : IsOpen O) (hsub : D.support ⊆ O) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {u v : ℝ × ℝ × ℝ}
    (huv : 0 < det3 u v (outward (D.graph.dir ρ) • deriv (D.strand ρ) s)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, HomotopicOff (O \ D.support)ᶜ
      (flatCircle (D.strand ρ s) u v δ) (flatCircle (D.strand ρ s) u v r) := by
  have hne : det3 u v (deriv (D.strand ρ) s) ≠ 0 := fun h0 => by
    rw [det3_smul_right, h0, mul_zero] at huv
    exact lt_irrefl _ huv
  have h1 := D.eventually_circle_notMem ρ hO (inter_subset_left.trans hsub)
    (S := fun _ => s) (U := fun _ => u) (V := fun _ => v) continuous_const continuous_const
    continuous_const (fun _ => hs) fun _ => hne
  obtain ⟨η, hη, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  filter_upwards [Ioo_mem_nhdsGT hη] with r hr
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ
  have key := HomotopicOff.of_family (B := (O \ D.support)ᶜ)
    (H := fun τ => flatCircle (D.strand ρ s) u v ((1 - (τ : ℝ)) • δ + (τ : ℝ) • r)) ?_ fun τ z => ?_
  · simpa using key
  · unfold flatCircle
    fun_prop
  · have h3 := h2 (convex_Ioo _ _ hδ hr (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel _ _)) 0
      (z : ℂ).re (z : ℂ).im (by
        have := Circle.normSq_coe z
        rwa [Complex.normSq_apply, ← sq, ← sq] at this)
    rw [notMem_compl_iff, flatCircle, smul_add, smul_smul, smul_smul, ← add_assoc]
    exact h3

/-- The square of the outward sign is one. -/
theorem outward_mul_self (e : Bool) : outward e * outward e = 1 := by
  cases e <;> simp [outward]

/-- The small circles in a disc that crosses a ribbon at an end attached to a coupon, and meets the
diagram there only, are homotopic, off the diagram, to the small circles around any inner point of
the ribbon that turn by the right-hand rule. -/
theorem homotopicOff_endDisc (hO : IsOpen O) (hsub : D.support ⊆ O) {e : Bool}
    {c : Fin D.graph.coupons} {top : Bool} (hleg : (ρ, e) ∈ D.graph.legs c top) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG0 : G 0 = D.strand ρ (level e))
    (hG : ContDiffAt ℝ 1 G 0)
    (hdet : 0 < det3 (fderiv ℝ G 0 (1, 0, 0)) (fderiv ℝ G 0 (0, 1, 0)) (fderiv ℝ G 0 (0, 0, 1)))
    (hpos : 0 < det3 (fderiv ℝ G 0 (1, 0, 0)) (fderiv ℝ G 0 (0, 1, 0))
      (outward (D.graph.dir ρ) • deriv (D.strand ρ) (level e)))
    (hmeet : ∀ᶠ ζ in 𝓝 (0 : ℂ), G (plane ζ) ∈ D.support → ζ = 0) {u v : ℝ × ℝ × ℝ}
    (huv : 0 < det3 u v (outward (D.graph.dir ρ) • deriv (D.strand ρ) s)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOff (O \ D.support)ᶜ (fun z => G (plane (r * z)))
      (flatCircle (D.strand ρ s) u v r) := by
  obtain ⟨x, hx, hp, ⟨a, b, hb, hdir⟩, -⟩ := D.exists_isLegAt hleg
  obtain ⟨Ψ, hΨ, hΨG, hGΨ⟩ := exists_localInverse hG hdet
  have hΨ0 : Ψ (G 0) = 0 := hΨG.self_of_nhds
  set M := fderiv ℝ Ψ (G 0) with hM
  have hLM : ∀ w, fderiv ℝ G 0 (M w) = w := by
    have h1 : HasFDerivAt (G ∘ Ψ) ((fderiv ℝ G 0).comp M) (G 0) := by
      refine HasFDerivAt.comp (G 0) ?_ (hΨ.differentiableAt (by simp)).hasFDerivAt
      rw [hΨ0]
      exact (hG.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (G ∘ Ψ) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) (G 0) :=
      (hasFDerivAt_id _).congr_of_eventuallyEq hGΨ
    exact fun w => DFunLike.congr_fun (h1.unique h2) w
  have hcont : ContinuousAt G 0 := hG.continuousAt
  -- the ribbon crosses the disc
  set γ := fun y => Ψ (D.strand ρ y) with hγdef
  set m := (M (deriv (D.strand ρ) (level e))).2.2 with hm
  have hγ : HasStrictDerivAt γ (M (deriv (D.strand ρ) (level e))) (level e) := by
    refine HasStrictFDerivAt.comp_hasStrictDerivAt (level e) ?_
      ((D.strand_contDiff ρ).contDiffAt.hasStrictDerivAt (by simp))
    rw [← hG0]
    exact hΨ.hasStrictFDerivAt (by simp)
  have hγ0 : γ (level e) = 0 := by rw [hγdef, ← hΨ0, hG0]
  have hm0 : m ≠ 0 := by
    intro h0
    rw [det3_smul_right, ← hLM (deriv (D.strand ρ) (level e)), det3_map, ← hm, h0, zero_mul,
      mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hσ0 : -outward e * m ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 fun h => by cases e <;> simp [outward] at h) hm0
  -- near the end, the diagram meets the disc in the end only
  have hzero : ∀ᶠ p in 𝓝 (G 0), p ∈ D.support → (Ψ p).2.2 = 0 → p = G 0 := by
    have h1 : Tendsto (fun p => ((Ψ p).1 + (Ψ p).2.1 * Complex.I : ℂ)) (𝓝 (G 0)) (𝓝 0) := by
      have h2 : ContinuousAt (fun p => ((Ψ p).1 + (Ψ p).2.1 * Complex.I : ℂ)) (G 0) := by
        have := hΨ.continuousAt
        fun_prop
      simpa [ContinuousAt, hΨ0] using h2
    filter_upwards [hGΨ, h1.eventually hmeet] with p h2 h3 hpD hp0
    have h4 : plane ((Ψ p).1 + (Ψ p).2.1 * Complex.I) = Ψ p := by
      ext <;> simp [plane, hp0]
    rw [h4, h2] at h3
    have h5 := h3 hpD
    rw [h5] at h4
    rw [← h2, ← h4]
    exact congrArg G (by ext <;> simp [plane])
  -- the coupon lies on one side of the disc
  set f := fun q => (-outward e * m) * (Ψ (D.plaque c q)).2.2 with hf
  have hpt : D.plaque c (x, level top) = G 0 := hp.symm.trans hG0.symm
  have hplaque : Tendsto (D.plaque c) (𝓝 (x, level top)) (𝓝 (G 0)) := by
    rw [← hpt]
    exact (D.plaque_contDiff c).continuous.tendsto _
  have hnonpos : ∀ᶠ q in 𝓝 (x, level top), q ∈ unitSquare → f q ≤ 0 := by
    have h1 : HasFDerivAt (fun q => Ψ (D.plaque c q))
        (M.comp (fderiv ℝ (D.plaque c) (x, level top))) (x, level top) := by
      refine HasFDerivAt.comp (x, level top) ?_
        ((D.plaque_contDiff c).differentiable (by simp) _).hasFDerivAt
      rw [hpt]
      exact (hΨ.differentiableAt (by simp)).hasFDerivAt
    have h2 : fderiv ℝ (D.plaque c) (x, level top) (-a, -(b * outward top)) =
        outward e • deriv (D.strand ρ) (level e) := by
      rw [Diagram.fderiv_apply_eq_add, neg_smul, neg_smul, ← neg_add, ← hdir, neg_smul, neg_neg]
    refine eventually_nonpos hx (h1.snd.snd.const_mul (-outward e * m)) ?_ ?_ ?_
      (w := (-a, -(b * outward top))) ?_ ?_
    · filter_upwards [hplaque.eventually (hΨ.eventually (by simp))] with q h3
      have h4 : ContinuousAt (fun q => Ψ (D.plaque c q)) q :=
        h3.continuousAt.comp (D.plaque_contDiff c).continuous.continuousAt
      exact continuousAt_const.mul h4.snd.snd
    · simp [hf, hpt, hΨ0]
    · filter_upwards [hplaque.eventually hzero] with q h3 hq h4
      have h5 := h3 (.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)) ((mul_eq_zero.1 h4).resolve_left hσ0)
      exact (D.plaque_injective c c q _ hq (Diagram.mem_unitSquare_level hx top)
        (h5.trans hpt.symm)).2
    · have h3 := outward_mul_self top
      nlinarith
    · have h3 := outward_mul_self e
      have h4 : 0 < m * m := mul_self_pos.2 hm0
      simp only [smul_apply, ContinuousLinearMap.comp_apply, h2, map_smul,
        ContinuousLinearMap.coe_snd', smul_eq_mul, ← hm]
      nlinarith
  -- the ribbon lies on the other side
  have hnonneg : ∀ᶠ y in 𝓝[Ioo 0 1] (level e), 0 ≤ (-outward e * m) * (γ y).2.2 := by
    have h1 : HasDerivAt (fun y => (γ y).2.2) m (level e) := hγ.hasDerivAt.snd.snd
    have h2 := (h1.tendsto_slope.const_mul m).eventually_const_lt (mul_self_pos.2 hm0)
    have h3 : 𝓝[Ioo 0 1] (level e) ≤ 𝓝[≠] (level e) := nhdsWithin_mono _ fun y hy h => by
      rw [mem_singleton_iff.1 h] at hy
      cases e <;> simp [level] at hy
    filter_upwards [h3 h2, self_mem_nhdsWithin] with y h4 hy
    rw [slope_def_field, hγ0, ← mul_div_assoc] at h4
    cases e <;> simp [outward, level, div_pos_iff, hy.1.not_gt, hy.2.not_gt] at h4 ⊢ <;> linarith
  set N : Set (ℝ × ℝ × ℝ) := {q | ContinuousAt G q} with hN
  have hNn : ∀ᶠ q in 𝓝 0, q ∈ N := by
    filter_upwards [hG.eventually (by simp)] with q hq using hq.continuousAt
  set K : Set (ℝ × ℝ × ℝ) := {q | q ∈ N → G q ∈ (O \ D.support)ᶜ} with hK
  have hB : ∀ V ∈ 𝓝 (level e), ∀ᶠ q in 𝓝 0, 0 ≤ (-outward e * m) * q.2.2 → q ∈ K → q ∈ γ '' V := by
    intro V hV
    have h1 := eventually_mem_support D (p := G 0) (U := fun r => {t | r = ρ ∧ t ∈ V})
      (W := fun c' => {q | c' = c ∧ (q ∈ unitSquare → f q ≤ 0)}) (fun r t ht hts => ?_)
      fun c' q hq hqp => ?_
    · filter_upwards [hcont.eventually h1, hcont.eventually hzero, hΨG,
        hcont.eventually (hO.mem_nhds (hsub (hG0 ▸ .inl (mem_iUnion.2
          ⟨ρ, level e, Diagram.level_mem e, rfl⟩)))), hNn] with q h2 h3 h4 hqO hqN hσ hqK
      have hqD : G q ∈ D.support := by_contra fun h => hqK hqN ⟨hqO, h⟩
      obtain ⟨r, t, ⟨-, rfl, ht⟩, htq⟩ | ⟨c', q', ⟨hq', rfl, hfq⟩, hqq⟩ := h2 hqD
      · exact ⟨t, ht, by rw [hγdef, ← h4, ← htq]⟩
      · have h5 : f q' = (-outward e * m) * q.2.2 := by rw [hf, ← h4, ← hqq]
        have h6 := (h5 ▸ hfq hq').antisymm hσ
        have h7 := h3 hqD (by
          rw [h4]
          exact (mul_eq_zero.1 h6).resolve_left hσ0)
        exact ⟨level e, mem_of_mem_nhds hV, by rw [hγ0, ← hΨ0, ← h7, h4]⟩
    · obtain ⟨rfl, h2⟩ := D.strand_injective r ρ t _ ht (Diagram.level_mem e) (hts.trans hG0)
      obtain rfl := h2.resolve_right fun h => D.graph.annular_not_leg _ _ c top h.1 hleg
      simpa using hV
    · obtain ⟨rfl, rfl⟩ := D.plaque_injective c' c q _ hq (Diagram.mem_unitSquare_level hx top)
        (hqp.trans hpt.symm)
      filter_upwards [hnonpos] with q' h2 using ⟨rfl, h2⟩
  filter_upwards [homotopicOff_lift hγ hγ0 hm0 hB, homotopicOff_radius D ρ hO hsub hs huv]
    with r h1 h2
  have hy : ∀ᶠ y in 𝓝 (level e), G (γ y) = D.strand ρ y ∧ ContDiffAt ℝ 1 G (γ y) ∧
      0 < det3 (fderiv ℝ G (γ y) (1, 0, 0)) (fderiv ℝ G (γ y) (0, 1, 0))
        (outward (D.graph.dir ρ) • deriv (D.strand ρ) y) := by
    have h3 : Tendsto (D.strand ρ) (𝓝 (level e)) (𝓝 (G 0)) := by
      rw [hG0]
      exact (D.strand_contDiff ρ).continuous.tendsto _
    have h4 : Tendsto γ (𝓝 (level e)) (𝓝 0) := by
      rw [← hγ0]
      exact hγ.hasDerivAt.continuousAt
    have h5 : ContinuousAt (fun y => fderiv ℝ G (γ y)) (level e) := by
      refine ContinuousAt.comp (f := γ) (g := fderiv ℝ G) ?_ hγ.hasDerivAt.continuousAt
      rw [hγ0]
      exact (hG.fderiv_right (m := 0) (by simp)).continuousAt
    have h6 : ContinuousAt (deriv (D.strand ρ)) (level e) :=
      ((D.strand_contDiff ρ).continuous_deriv (by simp)).continuousAt
    have h7 : ContinuousAt (fun y => det3 (fderiv ℝ G (γ y) (1, 0, 0)) (fderiv ℝ G (γ y) (0, 1, 0))
        (outward (D.graph.dir ρ) • deriv (D.strand ρ) y)) (level e) := by
      unfold det3
      fun_prop
    filter_upwards [h3.eventually hGΨ, h4.eventually (hG.eventually (by simp)),
      h7.eventually (lt_mem_nhds (by simpa only [hγ0] using hpos))] with y h8 h9 h10
      using ⟨h8, h9, h10⟩
  have : (𝓝[Ioo 0 1] (level e)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact Diagram.level_mem e
  obtain ⟨y, ⟨⟨⟨h3, h4, h5⟩, h6⟩, h7⟩, h8⟩ := ((((hy.and h1).filter_mono nhdsWithin_le_nhds).and
    hnonneg).and self_mem_nhdsWithin).exists
  have e1 : fderiv ℝ (fun q => G (γ y + q)) 0 = fderiv ℝ G (γ y) := by
    rw [fderiv_comp_add_left, add_zero]
  have h9 := homotopicOff_innerDisc D ρ hO hsub h8 hs (G := fun q => G (γ y + q))
    (by simpa using h3)
    (ContDiffAt.comp (0 : ℝ × ℝ × ℝ) (f := fun q => γ y + q) (by simpa using h4) (by fun_prop))
    (by rwa [e1]) huv
  obtain ⟨δ, ⟨h10, h11⟩, h12⟩ := (((h6 h7).and h9).and h2).exists
  exact (HomotopicOff.map (φ := G)
    (fun q hq => (Classical.not_imp.1 hq).1.continuousWithinAt)
    (fun q hq => (Classical.not_imp.1 hq).2) h10).trans (h11.trans h12)

end Checks.RibbonGraph
