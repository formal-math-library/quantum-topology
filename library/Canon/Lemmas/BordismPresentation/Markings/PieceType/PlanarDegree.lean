/-
Degrees of circle-valued maps on planar pieces, and the degree of a reflected parametrisation.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.SideModel
import Canon.Lemmas.Topology.CircleMapExtension
import Canon.Lemmas.Topology.PlanarSignConstant

/-!
# Degrees on planar pieces

A circle-valued map on the shrunk standard pair of pants has degrees along the three sides with
sum zero; one on an annulus without a small disc, with degree zero around that disc, has equal
degrees along the two circles.  A homeomorphism of the circle which, read as `w ↦ τ (w/|w|) / |w|`,
preserves orientation at some point has degree `-1`.

## Main results

* `BordismPresentation.Markings.sum_degree_sideModel_eq_zero`
* `BordismPresentation.Markings.degree_eq_of_cutAnnulus`
* `BordismPresentation.Markings.degree_eq_neg_one_of_preserving`
-/

open Set Metric Filter
open scoped Topology ComplexConjugate

noncomputable section

namespace BordismPresentation.Markings

open Surface

/-! ### The shrunk pair of pants -/

/-- The standard pair of pants with the three half collars of width `1/5` removed. -/
def shrunkPants : Set ℂ := {z | ‖z‖ ≤ 5 / 3 ∧ 3 / 5 ≤ ‖z + 1‖ ∧ 3 / 5 ≤ ‖z - 1‖}

/-- The radial push out of the disc of radius `3/5` about `a`. -/
def pushOut (a z : ℂ) : ℂ := a + ((max 1 (3 / 5 / ‖z - a‖) : ℝ) : ℂ) * (z - a)

/-- The radial clamp into the disc of radius `5/3`. -/
def clampIn (z : ℂ) : ℂ := ((min 1 (5 / 3 / ‖z‖) : ℝ) : ℂ) * z

/-- The push moves a point at distance below `3/5` to distance `3/5` and fixes the others. -/
theorem pushOut_cases {a z : ℂ} (hz : z ≠ a) :
    (pushOut a z = z ∧ 3 / 5 ≤ ‖z - a‖) ∨ ‖pushOut a z - a‖ = 3 / 5 := by
  have hpos : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  rcases le_or_gt (3 / 5) ‖z - a‖ with h | h
  · refine Or.inl ⟨?_, h⟩
    rw [pushOut, max_eq_left ((div_le_one hpos).2 h)]
    simp
  · refine Or.inr ?_
    rw [pushOut, max_eq_right ((one_le_div hpos).2 h.le), add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']

/-- The push is continuous away from its centre. -/
theorem continuousOn_pushOut (a : ℂ) : ContinuousOn (pushOut a) {a}ᶜ := by
  unfold pushOut
  refine continuousOn_const.add (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    (continuousOn_id.sub continuousOn_const))
  exact ContinuousOn.sup continuousOn_const (continuousOn_const.div
    (continuousOn_id.sub continuousOn_const).norm fun z hz =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 hz))

/-- The clamp fixes the disc of radius `5/3` and moves the other points to its circle. -/
theorem clampIn_cases (z : ℂ) : (clampIn z = z ∧ ‖z‖ ≤ 5 / 3) ∨ ‖clampIn z‖ = 5 / 3 := by
  rcases le_or_gt ‖z‖ (5 / 3) with h | h
  · refine Or.inl ⟨?_, h⟩
    rcases eq_or_ne z 0 with rfl | h0
    · simp [clampIn]
    rw [clampIn, min_eq_left ((one_le_div (norm_pos_iff.2 h0)).2 h)]
    simp
  · refine Or.inr ?_
    rw [clampIn, min_eq_right ((div_le_one (by linarith)).2 h.le), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith : ‖z‖ ≠ 0)]

/-- The clamp is continuous. -/
theorem continuous_clampIn : Continuous clampIn := by
  have heq : clampIn = fun z : ℂ => ((5 / 3 / max (5 / 3) ‖z‖ : ℝ) : ℂ) * z := by
    funext z
    rcases eq_or_ne z 0 with rfl | h0
    · simp [clampIn]
    rcases le_or_gt ‖z‖ (5 / 3) with h | h
    · rw [clampIn, min_eq_left ((one_le_div (norm_pos_iff.2 h0)).2 h), max_eq_left h,
        div_self (by norm_num)]
    · rw [clampIn, min_eq_right ((div_le_one (by linarith)).2 h.le), max_eq_right h.le]
  rw [heq]
  exact (Complex.continuous_ofReal.comp (continuous_const.div
    (continuous_const.max continuous_norm) fun z =>
      (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 5 / 3)).ne')).mul continuous_id

/-- A retraction of the plane without the two centres onto the shrunk pair of pants. -/
def shrunkRetract (z : ℂ) : ℂ := clampIn (pushOut (-1) (pushOut 1 z))

/-- The push about `1` avoids `-1`. -/
theorem pushOut_one_ne {z : ℂ} (h₁ : z ≠ 1) (h₂ : z ≠ -1) : pushOut 1 z ≠ -1 := by
  intro he
  rcases pushOut_cases h₁ with ⟨h, -⟩ | h
  · exact h₂ (h ▸ he)
  · rw [he] at h
    norm_num at h

/-- The retraction lands in the shrunk pair of pants and fixes it. -/
theorem shrunkRetract_mem {z : ℂ} (h₁ : z ≠ 1) (h₂ : z ≠ -1) :
    shrunkRetract z ∈ shrunkPants := by
  have ha := pushOut_cases h₁
  have hb := pushOut_cases (pushOut_one_ne h₁ h₂)
  rw [sub_neg_eq_add, sub_neg_eq_add] at hb
  rw [shrunkRetract]
  set p := pushOut 1 z
  set q := pushOut (-1) p
  have hp : 3 / 5 ≤ ‖p - 1‖ := ha.elim (fun h => h.1.symm ▸ h.2) fun h => h.ge
  have hq₁ : 3 / 5 ≤ ‖q + 1‖ := hb.elim (fun h => h.1.symm ▸ h.2) fun h => h.ge
  have hq₂ : 3 / 5 ≤ ‖q - 1‖ := by
    rcases hb with ⟨h, -⟩ | h
    · rwa [h]
    · linarith [(norm_bounds q).2.2]
  rcases clampIn_cases q with ⟨h, hq⟩ | h
  · rw [h]
    exact ⟨hq, hq₁, hq₂⟩
  · have hn := norm_bounds (clampIn q)
    exact ⟨h.le, by linarith [hn.1], by linarith [hn.2.1]⟩

/-- The retraction fixes the shrunk pair of pants. -/
theorem shrunkRetract_of_mem {z : ℂ} (hz : z ∈ shrunkPants) : shrunkRetract z = z := by
  obtain ⟨h₀, h₁, h₂⟩ := hz
  have hp : pushOut 1 z = z := by
    rw [pushOut, max_eq_left ((div_le_one (by linarith)).2 h₂)]
    simp
  have hq : pushOut (-1) z = z := by
    rw [pushOut, sub_neg_eq_add, max_eq_left ((div_le_one (by linarith)).2 h₁)]
    simp
  rw [shrunkRetract, hp, hq]
  rcases clampIn_cases z with ⟨h, -⟩ | h
  · exact h
  · rcases eq_or_ne z 0 with rfl | h0
    · simp [clampIn]
    rw [clampIn, min_eq_left ((one_le_div (norm_pos_iff.2 h0)).2 h₀)]
    simp

/-- The retraction is continuous off the two centres. -/
theorem continuousOn_shrunkRetract : ContinuousOn shrunkRetract ({1, -1} : Set ℂ)ᶜ := by
  refine continuous_clampIn.comp_continuousOn ((continuousOn_pushOut (-1)).comp
    ((continuousOn_pushOut 1).mono fun z hz => ?_) fun z hz => ?_)
  · exact fun h => hz (Or.inl h)
  · exact pushOut_one_ne (fun h => hz (Or.inl h)) fun h => hz (Or.inr h)

/-- The circle at radius `6/5` of a side lies in the shrunk pair of pants. -/
theorem sideModel_mem_shrunkPants (k : Fin 3) (z : Circle) :
    sideModel k ((6 / 5 : ℂ) * z) ∈ shrunkPants := by
  have hw : ‖(6 / 5 : ℂ) * z‖ = 6 / 5 := by simp [Circle.norm_coe]
  have hn := norm_bounds (sideModel k ((6 / 5 : ℂ) * z))
  fin_cases k
  · have h0 := norm_sideModel_zero ((6 / 5 : ℂ) * z)
    rw [hw] at h0
    refine ⟨?_, ?_, ?_⟩ <;> simp at hn ⊢ <;> norm_num at h0 <;> linarith
  · have h0 := norm_sideModel_one ((6 / 5 : ℂ) * z)
    rw [hw] at h0
    refine ⟨?_, ?_, ?_⟩ <;> simp at hn h0 ⊢ <;> linarith
  · have h0 := norm_sideModel_two ((6 / 5 : ℂ) * z)
    rw [hw] at h0
    refine ⟨?_, ?_, ?_⟩ <;> simp at hn h0 ⊢ <;> linarith

/-- **The pair of pants.**  On the shrunk pair of pants the degrees of a circle-valued map along
the three sides, each run as its annulus prescribes, have sum zero. -/
theorem sum_degree_sideModel_eq_zero {u : ℂ → Circle} (hu : ContinuousOn u shrunkPants)
    (γ : Fin 3 → C(Circle, Circle)) (hγ : ∀ k z, γ k z = u (sideModel k ((6 / 5 : ℂ) * z))) :
    ∑ k, Circle.degree (γ k) = 0 := by
  set g : ℂ → Circle := fun z => u (shrunkRetract z) with hg_def
  have hg : ContinuousOn g ({1, -1} : Set ℂ)ᶜ :=
    hu.comp continuousOn_shrunkRetract fun z hz =>
      shrunkRetract_mem (fun h => hz (Or.inl h)) fun h => hz (Or.inr h)
  have hsum := Circle.winding_eq_sum (q := 0) (R := 5 / 3) ({1, -1} : Finset ℂ) (g := g)
    (ρ := fun _ => 3 / 5) (by norm_num) (hg.mono fun z hz => by simpa using hz.2)
    (fun _ _ => by norm_num)
    (fun p hp => closedBall_subset_ball' (by
      rcases Finset.mem_insert.1 hp with rfl | hp <;>
        [skip; rw [Finset.mem_singleton.1 hp]] <;> norm_num))
    (fun p hp p' hp' h => by
      rw [mem_closedBall, dist_eq_norm] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hp'
      rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;> first
        | rfl
        | (exfalso; norm_num at h))
  rw [Finset.sum_pair (by norm_num)] at hsum
  have hc : ∀ (a : ℂ) (r : ℝ), (∀ z : Circle, a + r * z ∈ shrunkPants) →
      ∀ z : Circle, g (a + r * z) = u (a + r * z) := fun a r h z => by
    rw [hg_def]
    simp only [shrunkRetract_of_mem (h z)]
  have hwind : ∀ (a : ℂ) (r : ℝ) (δ : C(Circle, Circle)), 0 ≤ r →
      (∀ z : Circle, a + r * z ∈ shrunkPants) → (∀ z : Circle, δ z = u (a + r * z)) →
      Circle.winding g a r = Circle.degree δ := fun a r δ hr hmem hδ => by
    have hne : sphere a r ⊆ ({1, -1} : Set ℂ)ᶜ := fun x hx hx' => by
      obtain ⟨z, rfl⟩ : ∃ z : Circle, a + r * z = x := by
        refine ⟨Jordan.dir (x - a), ?_⟩
        rw [mem_sphere, dist_eq_norm] at hx
        rcases eq_or_ne (x - a) 0 with h | h
        · have : r = 0 := by rw [← hx, h, norm_zero]
          simp [this, sub_eq_zero.1 h]
        · rw [← hx, Jordan.norm_mul_dir h, add_sub_cancel]
      have h := hmem z
      rcases hx' with h' | h' <;> rw [h'] at h <;> norm_num [shrunkPants] at h
    rw [Circle.winding_eq_degree hr (hg.mono hne)]
    exact congrArg Circle.degree (ContinuousMap.ext fun z => (hc a r hmem z).trans (hδ z).symm)
  have h1 := hwind (-1) (3 / 5) (γ 1) (by norm_num)
    (fun z => by simpa [sideModel, mul_div_right_comm, show (6 / 5 : ℂ) / 2 = 3 / 5 by norm_num]
      using sideModel_mem_shrunkPants 1 z)
    (fun z => by
      rw [hγ]
      congr 1
      simp [sideModel]
      ring)
  have h2 := hwind 1 (3 / 5) (γ 2) (by norm_num)
    (fun z => by simpa [sideModel, mul_div_right_comm, show (6 / 5 : ℂ) / 2 = 3 / 5 by norm_num]
      using sideModel_mem_shrunkPants 2 z)
    (fun z => by
      rw [hγ]
      congr 1
      simp [sideModel]
      ring)
  have e0 : ∀ z : Circle, sideModel 0 ((6 / 5 : ℂ) * z⁻¹) = (0 : ℂ) + ((5 / 3 : ℝ) : ℂ) * z := by
    intro z
    have hz := z.coe_ne_zero
    simp [sideModel]
    field_simp
    ring
  have h0 := hwind 0 (5 / 3) ((γ 0).comp ⟨fun z => z ^ (-1 : ℤ), continuous_zpow (-1)⟩)
    (by norm_num)
    (fun z => e0 z ▸ sideModel_mem_shrunkPants 0 z⁻¹)
    (fun z => by
      rw [← e0, ContinuousMap.comp_apply, hγ]
      simp)
  rw [Circle.degree_comp, Circle.degree_zpow] at h0
  rw [h0, h1, h2] at hsum
  rw [Fin.sum_univ_three]
  linarith

/-! ### An annulus without a small disc -/

/-- The annulus `5/6 ≤ |w| ≤ 6/5` without the open disc of radius `1/10` about `I`. -/
def cutAnnulus : Set ℂ := {w | 5 / 6 ≤ ‖w‖ ∧ ‖w‖ ≤ 6 / 5 ∧ 1 / 10 ≤ ‖w - Complex.I‖}

/-- **The annulus.**  A circle-valued map on the cut annulus with degree zero around the hole
has equal degrees along the two circles. -/
theorem degree_eq_of_cutAnnulus {u : ℂ → Circle} (hu : ContinuousOn u cutAnnulus)
    (γi γo γh : C(Circle, Circle)) (hi : ∀ z : Circle, γi z = u ((5 / 6 : ℂ) * z))
    (ho : ∀ z : Circle, γo z = u ((6 / 5 : ℂ) * z))
    (hh : ∀ z : Circle, γh z = u (Complex.I + (1 / 10 : ℂ) * z))
    (h0 : Circle.degree γh = 0) : Circle.degree γi = Circle.degree γo := by
  have hsph : sphere Complex.I (1 / 10) ⊆ cutAnnulus := fun x hx => by
    rw [mem_sphere, dist_eq_norm] at hx
    have h₁ := norm_add_le (x - Complex.I) Complex.I
    have h₂ := norm_sub_le x (x - Complex.I)
    norm_num at h₁ h₂
    exact ⟨by linarith, by linarith, hx.ge⟩
  obtain ⟨G, hG, hGu⟩ := Circle.exists_extension_disc (p := Complex.I) (r := 1 / 10) (g := u)
    (by norm_num) (hu.mono hsph) (by
      rw [Circle.winding_eq_degree (by norm_num) (hu.mono hsph), ← h0]
      congr 1
      ext z
      simp [hh])
  have hAcl : IsClosed cutAnnulus :=
    (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)))
  have hGA : ContinuousOn G cutAnnulus := hu.congr fun x hx => hGu fun h => by
    rw [mem_ball, dist_eq_norm] at h
    linarith [hx.2.2]
  have hGfull : ContinuousOn G (closedBall 0 (6 / 5) \ ball 0 (5 / 6)) := by
    refine (hGA.union_of_isClosed hG hAcl isClosed_closedBall).mono fun x hx => ?_
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hx
    rcases le_or_gt (1 / 10) ‖x - Complex.I‖ with h | h
    · exact Or.inl ⟨hx.2, hx.1, h⟩
    · exact Or.inr (by rw [mem_closedBall, dist_eq_norm]; exact h.le)
  have h := Circle.winding_eq_of_continuousOn_annulus (g := G) (p := 0) (r := 5 / 6) (R := 6 / 5)
    (by norm_num) (by norm_num) hGfull
  have hout : ∀ r : ℝ, r = 5 / 6 ∨ r = 6 / 5 → ∀ z : Circle,
      (0 : ℂ) + r * z ∉ ball Complex.I (1 / 10) := by
    intro r hr z hz
    rw [mem_ball, dist_eq_norm, zero_add] at hz
    have h₁ := abs_norm_sub_norm_le ((r : ℂ) * z) Complex.I
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, Complex.norm_I, mul_one] at h₁
    rcases hr with rfl | rfl <;> norm_num at h₁ hz <;> linarith
  have hside : ∀ (r : ℝ) (δ : C(Circle, Circle)), (r = 5 / 6 ∨ r = 6 / 5) →
      (∀ z : Circle, δ z = u ((r : ℂ) * z)) → Circle.winding G 0 r = Circle.degree δ := by
    intro r δ hr hδ
    have hr0 : 0 ≤ r := by rcases hr with rfl | rfl <;> norm_num
    have hsub : sphere (0 : ℂ) r ⊆ closedBall 0 (6 / 5) \ ball 0 (5 / 6) := fun x hx => by
      rw [mem_sphere] at hx
      rcases hr with rfl | rfl <;> simp [hx] <;> norm_num
    rw [Circle.winding_eq_degree hr0 (hGfull.mono hsub)]
    refine congrArg Circle.degree (ContinuousMap.ext fun z => ?_)
    simp only [ContinuousMap.coe_mk, hδ]
    rw [hGu (hout r hr z), zero_add]
  rw [← hside (5 / 6) γi (Or.inl rfl) fun z => by simp [hi],
    ← hside (6 / 5) γo (Or.inr rfl) fun z => by simp [ho], h]

/-! ### The degree of a reflected parametrisation -/

/-- The radial extension of a homeomorphism of the circle. -/
def radialMap (τ : Circle ≃ₜ Circle) (v : ℂ) : ℂ := (‖v‖ : ℂ) * τ (Jordan.dir v)

/-- The radial extension keeps norms. -/
theorem norm_radialMap (τ : Circle ≃ₜ Circle) (v : ℂ) : ‖radialMap τ v‖ = ‖v‖ := by
  simp [radialMap, Circle.norm_coe]

/-- The radial extension is continuous. -/
theorem continuous_radialMap (τ : Circle ≃ₜ Circle) : Continuous (radialMap τ) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, show radialMap τ 0 = 0 by simp [radialMap]]
    refine squeeze_zero_norm (fun w => (norm_radialMap τ w).le) ?_
    simpa using continuous_norm.tendsto (0 : ℂ)
  · exact (Complex.continuous_ofReal.comp continuous_norm).continuousAt.mul
      (continuous_subtype_val.continuousAt.comp (τ.continuous.continuousAt.comp
        (Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds hv))))

/-- The radial extension is injective. -/
theorem injective_radialMap (τ : Circle ≃ₜ Circle) : Function.Injective (radialMap τ) := by
  intro a b h
  have hn : ‖a‖ = ‖b‖ := by rw [← norm_radialMap τ a, h, norm_radialMap]
  rcases eq_or_ne a 0 with rfl | ha
  · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
  have hb : b ≠ 0 := norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 ha)
  have h' : (τ (Jordan.dir a) : ℂ) = τ (Jordan.dir b) := by
    have h0 : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)
    simpa [radialMap, hn, h0] using h
  rw [← Jordan.norm_mul_dir ha, ← Jordan.norm_mul_dir hb, hn,
    τ.injective (Subtype.ext h')]

/-- **A reflected parametrisation reverses the circle.**  If near `w ≠ 0` a map is
`v ↦ τ (v / |v|) / |v|` and preserves orientation at `w`, then `τ` has degree `-1`. -/
theorem degree_eq_neg_one_of_preserving (τ : Circle ≃ₜ Circle) {R : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0)
    (hR : R =ᶠ[𝓝 w] fun v => (τ (Jordan.dir v) : ℂ) / (‖v‖ : ℂ))
    (h : IsOrientationPreservingAt R w) : Circle.degree (τ : C(Circle, Circle)) = -1 := by
  refine (Circle.degree_homeomorph τ).resolve_left fun h1 => ?_
  have hc : ContinuousOn (radialMap τ) univ := (continuous_radialMap τ).continuousOn
  have hi : InjOn (radialMap τ) univ := (injective_radialMap τ).injOn
  have hd : ∀ u : Circle, radialMap τ ((0 : ℂ) + (1 : ℝ) * u) - radialMap τ 0 =
      ‖radialMap τ ((0 : ℂ) + (1 : ℝ) * u) - radialMap τ 0‖ * (τ : C(Circle, Circle)) u := by
    intro u
    have e : radialMap τ 0 = 0 := by simp [radialMap]
    rw [e, sub_zero, norm_radialMap]
    simp [radialMap, Circle.dir_coe]
  have h0 : IsOrientationPreservingAt (radialMap τ) 0 :=
    Complex.isOrientationPreservingAt_of_homotopic_id_circle one_pos one_lt_two
      (hc.mono (subset_univ _)) (fun y hy he => hy.2 (injective_radialMap τ he)) hd
      (Circle.homotopic_of_degree_eq (by rw [h1, Circle.degree_id]))
  have hw' : IsOrientationPreservingAt (radialMap τ) w := by
    have hA : IsClopen {p : ℂ | IsOrientationPreservingAt (radialMap τ) p} := by
      refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_),
        isOpen_iff_mem_nhds.2 fun p hp => Complex.eventually_isOrientationPreservingAt isOpen_univ
          hc hi (mem_univ p) hp⟩
      have hp' := (Complex.isOrientationPreservingAt_or_conj isOpen_univ hc hi
        (mem_univ p)).resolve_left hp
      refine mem_of_superset (Complex.eventually_isOrientationPreservingAt isOpen_univ
        (Complex.continuous_conj.comp_continuousOn hc)
        (fun a ha b hb e => hi ha hb ((starRingEnd ℂ).injective e)) (mem_univ p) hp') fun q hq hq'
            =>
          Complex.not_isOrientationPreservingAt_conj hq' hq
    exact Set.eq_univ_iff_forall.1 (hA.eq_univ ⟨0, h0⟩) w
  have hne : radialMap τ w ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_radialMap]; simpa using hw)
  have hev : ∀ᶠ y in 𝓝 (radialMap τ w), ContinuousAt (fun z : ℂ => z⁻¹) y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with y hy
    exact continuousAt_inv₀ hy
  have hinv : IsOrientationPreservingAt ((fun z : ℂ => z⁻¹) ∘ radialMap τ) w :=
    IsOrientationPreservingAt.comp (Complex.isOrientationPreservingAt_of_hasDerivAt
      (hasDerivAt_inv hne) (by simp [hne]) hev) hw'
  refine Complex.not_isOrientationPreservingAt_conj h (hinv.congr ?_)
  filter_upwards [hR, isOpen_compl_singleton.mem_nhds hw] with v hv hv0
  rw [hv]
  simp [radialMap, ← Circle.coe_inv_eq_conj, mul_comm, div_eq_mul_inv]

end BordismPresentation.Markings
