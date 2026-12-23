/-
A solid torus attached to a body along a band of its surface.
-/
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.Proofs.BandCylinder
import Canon.Lemmas.FloerLinks.Greene.Recognition.HandleBall

/-!
# A solid torus along a band

A body is the cylinder over a band of its surface, slit across.  If a solid torus is attached along
the band, which runs around its meridian discs, the discs over the slit are no longer needed: cut
along one meridian disc the torus fills the inside of the shell into which the cylinder closes up.
So the sum is again a ball with pairs of discs glued, for the other curves of the body and for the
rim of the meridian disc.  This is how the meridian of a knot on the surface of a handlebody makes
way for a longitude in the surgery along the knot.

## Main results

* `FloerAnalysis.TwoHandleLink.exists_isBallCut_of_homeomorph`: cut balls given on other models of
  the ball.
* `FloerAnalysis.TwoHandleLink.IsBandCylinder.exists_isBallCut`: **the sum is a cut ball.**
-/

open scoped Topology Real unitInterval
open Set Metric Function Topology BorderedFloer.Gluing FloerLinks.Greene

noncomputable section

namespace FloerAnalysis.TwoHandleLink

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cylinder of radius two. -/
private abbrev Wide : Type := closedBall (0 : ℂ) 2 × Icc (-1 : ℝ) 1

/-- A cut ball may be given on any space homeomorphic to the ball. -/
theorem exists_isBallCut_of_homeomorph {X B ι : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (Θ : B ≃ₜ closedBall (0 : E3) 1) {f : B → X} (hf : Continuous f) {F : Set X}
    (hF : F ⊆ range f) {c : ι → Set X} {p : ι × Bool → closedBall (0 : E2) 1 → B}
    (hp : ∀ i, Continuous (p i)) (hpi : ∀ {i j z w}, p i z = p j w → i = j ∧ z = w)
    (hpb : ∀ i z, ‖(Θ (p i z) : E3)‖ = 1) (hglue : ∀ i z, f (p (i, true) z) = f (p (i, false) z))
    (honly : ∀ {x y}, f x = f y → x = y ∨ ∃ i b z, x = p (i, b) z ∧ y = p (i, !b) z)
    (hmem : ∀ {x}, f x ∈ F ↔ ‖(Θ x : E3)‖ = 1 ∧ ∀ i (z : closedBall (0 : E2) 1),
      ‖(z : E2)‖ < 1 → x ≠ p i z)
    (hrim : ∀ i, f '' (p i '' {z | ‖(z : E2)‖ = 1}) = c i.1) :
    ∃ G d, IsBallCut (range f) F c G d := by
  obtain ⟨G, hGc, hG⟩ : ∃ G : E3 → X, ContinuousOn G (closedBall 0 1) ∧ ∀ x, G (Θ x) = f x := by
    classical
    have h : ∀ x : closedBall (0 : E3) 1, (if hx : (x : E3) ∈ closedBall (0 : E3) 1 then
        f (Θ.symm ⟨x, hx⟩) else f (Θ.symm ⟨0, by simp⟩)) = f (Θ.symm x) := fun x => dif_pos x.2
    refine ⟨fun x => if hx : x ∈ closedBall (0 : E3) 1 then f (Θ.symm ⟨x, hx⟩) else
      f (Θ.symm ⟨0, by simp⟩), ?_, fun x => (h _).trans (by rw [Θ.symm_apply_apply])⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hf.comp Θ.symm.continuous).congr fun x => (h x).symm
  obtain ⟨d, hdc, hd⟩ : ∃ d : ι × Bool → E2 → E3, (∀ i, ContinuousOn (d i) (closedBall 0 1)) ∧
      ∀ i (z : closedBall (0 : E2) 1), d i z = Θ (p i z) := by
    classical
    have h : ∀ i (z : closedBall (0 : E2) 1), (if hz : (z : E2) ∈ closedBall (0 : E2) 1 then
        (Θ (p i ⟨z, hz⟩) : E3) else 0) = Θ (p i z) := fun i z => dif_pos z.2
    refine ⟨fun i z => if hz : z ∈ closedBall (0 : E2) 1 then Θ (p i ⟨z, hz⟩) else 0,
      fun i => ?_, h⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (Θ.continuous.comp (hp i))).congr fun z => (h i z).symm
  have hd' : ∀ i {z} (hz : z ∈ closedBall (0 : E2) 1), d i z = Θ (p i ⟨z, hz⟩) := fun i z hz =>
    hd i ⟨z, hz⟩
  have hball : ∀ {x}, x ∈ closedBall (0 : E3) 1 → ∃ y, (Θ y : E3) = x := fun {x} hx =>
    ⟨Θ.symm ⟨x, hx⟩, by simp⟩
  have hΘ : ∀ {x y}, (Θ x : E3) = Θ y → x = y := fun h => Θ.injective (Subtype.ext h)
  refine ⟨G, d, hF, hGc, ?_, hdc, fun i z hz => ?_, fun {i j z w} hz hw h => ?_,
    fun i z hz => ?_, fun {x y} hx hy h => ?_, fun {x} hx => ?_, fun i => ?_⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := hball hx
      exact ⟨y, (hG y).symm⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨_, (Θ y).2, hG y⟩
  · rw [mem_sphere_zero_iff_norm, hd' i hz]
    exact hpb i _
  · rw [hd' i hz, hd' j hw] at h
    exact (hpi (hΘ h)).imp_right fun h => congrArg Subtype.val h
  · rw [hd' _ hz, hd' _ hz, hG, hG, hglue]
  · obtain ⟨x, rfl⟩ := hball hx
    obtain ⟨y, rfl⟩ := hball hy
    rw [hG, hG] at h
    rcases honly h with rfl | ⟨i, b, z, rfl, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨i, b, z, z.2, (hd _ z).symm, (hd _ z).symm⟩
  · obtain ⟨x, rfl⟩ := hball hx
    rw [hG, hmem, mem_sphere_zero_iff_norm]
    refine and_congr_right' ⟨?_, fun H i z hz h => ?_⟩
    · rintro H i ⟨z, hz, h⟩
      rw [hd' i (ball_subset_closedBall hz)] at h
      exact H i ⟨z, ball_subset_closedBall hz⟩ (mem_ball_zero_iff.1 hz) (hΘ h.symm)
    · refine H i ⟨(z : E2), mem_ball_zero_iff.2 hz, ?_⟩
      rw [hd, h]
  · rw [← hrim]
    ext m
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨_, ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩, ?_⟩
      rw [hd' i (sphere_subset_closedBall hz), hG]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩, by rw [hd, hG]⟩

/-- A strictly increasing height that runs over `[-π, 0]` as `-arccos` and goes on to half a turn
more. -/
theorem exists_torusHeight : ∃ S : ℝ → ℝ, Continuous S ∧ StrictMono S ∧
    (∀ x, |x| ≤ 1 → S x = -Real.arccos x) ∧ S 2 = π / 2 ∧ S (-2) = π / 2 - 2 * π := by
  have hπ := Real.pi_pos
  refine ⟨fun x => -Real.arccos x + π / 2 * (x - max (-1) (min x 1)), by fun_prop,
    fun x y h => ?_, fun x hx => ?_, ?_, ?_⟩
  · have h1 : -Real.arccos x ≤ -Real.arccos y := neg_le_neg (Real.antitone_arccos h.le)
    by_cases hy : 1 < y
    · have : x - max (-1) (min x 1) < y - max (-1) (min y 1) := by
        rw [min_eq_right hy.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        rcases le_total x 1 with hx | hx
        · linarith [min_eq_left hx, le_max_right (-1) (min x 1)]
        · linarith [min_eq_right hx, le_max_right (-1) (min x 1)]
      have := mul_lt_mul_of_pos_left this (half_pos hπ)
      dsimp only
      linarith
    by_cases hx : x < -1
    · have : x - max (-1) (min x 1) < y - max (-1) (min y 1) := by
        rw [min_eq_left (by linarith : x ≤ 1), max_eq_left hx.le, min_eq_left (not_lt.1 hy)]
        rcases le_total y (-1) with hy | hy
        · rw [max_eq_left hy]
          linarith
        · rw [max_eq_right hy]
          linarith
      have := mul_lt_mul_of_pos_left this (half_pos hπ)
      dsimp only
      linarith
    rw [not_lt] at hx hy
    have h2 := Real.strictAntiOn_arccos ⟨hx, h.le.trans hy⟩ ⟨hx.trans h.le, hy⟩ h
    dsimp only
    rw [min_eq_left hy, min_eq_left (h.le.trans hy), max_eq_right hx, max_eq_right (hx.trans h.le)]
    linarith
  · obtain ⟨h1, h2⟩ := abs_le.1 hx
    simp [min_eq_left h2, max_eq_right h1]
  · norm_num [Real.arccos_of_one_le]
  · dsimp only
    rw [Real.arccos_of_le_neg_one (by norm_num), min_eq_left (by norm_num : (-2 : ℝ) ≤ 1),
      max_eq_left (by norm_num : (-2 : ℝ) ≤ -1)]
    ring

/-- Radial stretching takes the cylinder `|x| ≤ 1` over the unit disc to the cylinder `|x| ≤ 2` and
fixes the points `(z, x)` with `|x| ≤ ‖z‖`. -/
theorem exists_stretch : ∃ R : ℂ × ℝ ≃ ℂ × ℝ, Continuous R ∧
    (∀ p, max ‖(R p).1‖ (|(R p).2| / 2) = max ‖p.1‖ |p.2|) ∧
    (∀ p, ∃ r : ℝ, 0 < r ∧ R p = r • p) ∧ ∀ p : ℂ × ℝ, |p.2| ≤ ‖p.1‖ → R p = p := by
  set T : ℂ × ℝ → ℝ := fun p => max ‖p.1‖ (|p.2| / 2) with hT
  have hN : ∀ p : ℂ × ℝ, ‖p‖ = max ‖p.1‖ |p.2| := fun p => rfl
  have hTc : Continuous T := by fun_prop
  have hTs : ∀ (r : ℝ) p, 0 ≤ r → T (r • p) = r * T p := fun r p hr => by
    simp only [hT, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hr, smul_eq_mul,
      abs_mul, abs_of_nonneg hr, mul_max_of_nonneg _ _ hr, mul_div_assoc]
  have hT2 : ∀ p, ‖p‖ ≤ 2 * T p := fun p => by
    rw [hN]
    refine max_le ?_ ?_
    · linarith [le_max_left ‖p.1‖ (|p.2| / 2), norm_nonneg p.1]
    · linarith [le_max_right ‖p.1‖ (|p.2| / 2)]
  have hT0 : ∀ p, p ≠ 0 → 0 < T p := fun p hp => by
    linarith [hT2 p, norm_pos_iff.2 hp]
  have h0 : T 0 = 0 := by simp [hT]
  refine ⟨⟨fun p => (‖p‖ / T p) • p, fun p => (T p / ‖p‖) • p, fun p => ?_, fun p => ?_⟩, ?_,
    fun p => ?_, fun p => ?_, fun p hp => ?_⟩
  · by_cases hp : p = 0
    · simp [hp]
    have h1 := (norm_pos_iff.2 hp).ne'
    have h2 := (hT0 p hp).ne'
    simp only
    rw [hTs _ _ (by have := hT0 p hp; positivity), norm_smul, Real.norm_of_nonneg (by
      have := hT0 p hp; positivity), smul_smul]
    convert one_smul ℝ p using 2
    field_simp
  · by_cases hp : p = 0
    · simp [hp]
    have h1 := (norm_pos_iff.2 hp).ne'
    have h2 := (hT0 p hp).ne'
    simp only
    rw [hTs _ _ (by have := hT0 p hp; positivity), norm_smul, Real.norm_of_nonneg (by
      have := hT0 p hp; positivity), smul_smul]
    convert one_smul ℝ p using 2
    field_simp
  · rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p = 0
    · subst hp
      have hb : ∀ p : ℂ × ℝ, ‖(‖p‖ / T p) • p‖ ≤ 2 * ‖p‖ := fun p => by
        by_cases hp : p = 0
        · simp [hp]
        have h2 := hT0 p hp
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).2 (hT2 p)) (norm_nonneg p)
      have : Filter.Tendsto (fun p : ℂ × ℝ => 2 * ‖p‖) (𝓝 0) (𝓝 0) := by
        have h : Continuous fun p : ℂ × ℝ => 2 * ‖p‖ := by fun_prop
        simpa using h.tendsto 0
      show Filter.Tendsto _ _ _
      simpa using squeeze_zero_norm hb this
    · exact (continuous_norm.continuousAt.div hTc.continuousAt (hT0 p hp).ne').smul
        continuousAt_id
  · show T ((‖p‖ / T p) • p) = ‖p‖
    by_cases hp : p = 0
    · simp [hp, h0]
    have h2 := hT0 p hp
    rw [hTs _ _ (by positivity), div_mul_cancel₀ _ h2.ne']
  · by_cases hp : p = 0
    · exact ⟨1, one_pos, by simp [hp]⟩
    · exact ⟨_, div_pos (norm_pos_iff.2 hp) (hT0 p hp), rfl⟩
  · show (‖p‖ / T p) • p = p
    by_cases hp0 : p = 0
    · simp [hp0]
    have : T p = ‖p‖ := by
      rw [hN, max_eq_left hp]
      exact max_eq_left (by linarith [abs_nonneg p.2])
    rw [this, div_self (norm_ne_zero_iff.2 hp0), one_smul]

/-- **The cut solid torus.**  The cylinder `‖z‖ ≤ 1`, `|x| ≤ 1` goes onto the cylinder of the angles
`s` of one turn that ends at `π / 2`; on its side `x` becomes `-arccos x`, and the two ends are the
discs `‖z‖ ≤ 1 / 2` of its top and bottom. -/
theorem exists_cutTorus : ∃ φ : ℂ × ℝ → ℂ × ℝ, Continuous φ ∧ Injective φ ∧
    (∀ p, ‖p‖ ≤ 1 → ‖(φ p).1‖ ≤ 1 ∧ (φ p).2 ∈ Icc (π / 2 - 2 * π) (π / 2)) ∧
    (∀ z s, ‖z‖ ≤ 1 → s ∈ Icc (π / 2 - 2 * π) (π / 2) → ∃ p, ‖p‖ ≤ 1 ∧ φ p = (z, s)) ∧
    (∀ z x, ‖z‖ = 1 → |x| ≤ 1 → φ (z, x) = (z, -Real.arccos x)) ∧
    (∀ z, ‖z‖ ≤ 1 → φ (z / 2, 1) = (z, π / 2) ∧ φ (z / 2, -1) = (z, π / 2 - 2 * π)) ∧
    ∀ p, ‖p‖ ≤ 1 → (‖(φ p).1‖ = 1 ∧ ((φ p).2 ≤ -π ∨ 0 ≤ (φ p).2) ↔ |p.2| = 1 ∧ 1 / 2 ≤ ‖p.1‖) := by
  obtain ⟨S, hSc, hS, hSa, hS2, hS2'⟩ := exists_torusHeight
  obtain ⟨R, hRc, hRn, hRr, hR⟩ := exists_stretch
  have hN : ∀ p : ℂ × ℝ, ‖p‖ = max ‖p.1‖ |p.2| := fun p => rfl
  have hS0 : ∀ x, 0 ≤ S x ↔ 1 ≤ x := fun x => by
    rw [← hS.le_iff_le (a := 1), hSa 1 (by simp), Real.arccos_one, neg_zero]
  have hSπ : ∀ x, S x ≤ -π ↔ x ≤ -1 := fun x => by
    rw [← hS.le_iff_le (b := -1), hSa (-1) (by simp), Real.arccos_neg_one]
  have hend : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ e : ℝ, |e| = 1 → R (z / 2, e) = (z, 2 * e) := fun z hz e he => by
    obtain ⟨r, hr, h⟩ := hRr (z / 2, e)
    have h1 := hRn (z / 2, e)
    simp only [h, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, abs_mul, he, norm_div,
      Complex.norm_ofNat, Real.norm_of_nonneg hr.le, abs_of_pos hr, mul_one] at h1
    rw [max_eq_right (by nlinarith), max_eq_right (by linarith)] at h1
    obtain rfl : r = 2 := by linarith
    rw [h]
    refine Prod.ext ?_ rfl
    show (2 : ℝ) • (z / 2) = z
    rw [Complex.real_smul]
    push_cast
    ring
  refine ⟨fun p => ((R p).1, S (R p).2), by fun_prop, fun p q h => ?_, fun p hp => ?_,
    fun z s hz hs => ?_, fun z x hz hx => ?_, fun z hz => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact R.injective (Prod.ext h1 (hS.injective h2))
  · have h := (hRn p).trans_le ((hN p).symm.trans_le hp)
    have h2 := abs_le.1 (by linarith [(le_max_right _ _).trans h] : |(R p).2| ≤ 2)
    exact ⟨(le_max_left _ _).trans h, hS2' ▸ hS.monotone h2.1, hS2 ▸ hS.monotone h2.2⟩
  · obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2) hSc.continuousOn
      (hS2.symm ▸ hS2'.symm ▸ hs)
    refine ⟨R.symm (z, x), ?_, by simp⟩
    rw [hN, ← hRn, R.apply_symm_apply]
    exact max_le hz (by linarith [abs_le.2 hx])
  · dsimp only
    rw [hR (z, x) (hx.trans hz.ge), hSa x hx]
  · dsimp only
    rw [hend z hz 1 (by simp), hend z hz (-1) (by simp)]
    norm_num [hS2, hS2']
  · obtain ⟨r, hr, h⟩ := hRr p
    have h1 := hRn p
    have hz : ‖p.1‖ ≤ 1 := (le_max_left _ _).trans hp
    have hx : |p.2| ≤ 1 := (le_max_right _ _).trans hp
    have h2 : (S (R p).2 ≤ -π ∨ 0 ≤ S (R p).2) ↔ 1 ≤ |(R p).2| := by
      rw [hS0, hSπ, le_abs, le_neg, or_comm]
    simp only [h2]
    simp only [h, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, abs_mul,
      Real.norm_of_nonneg hr.le, abs_of_pos hr] at h1 ⊢
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : 1 ≤ max ‖p.1‖ |p.2| := h1 ▸ h3 ▸ le_max_left _ _
      have h6 : r * |p.2| / 2 ≤ 1 := (le_max_right _ _).trans (h1.trans_le hp)
      have h7 : |p.2| = 1 := by
        refine le_antisymm hx (not_lt.1 fun hlt => ?_)
        have : 1 ≤ ‖p.1‖ := (le_max_iff.1 h5).resolve_right (not_le.2 hlt)
        have h8 : ‖p.1‖ = 1 := le_antisymm hz this
        rw [h8, mul_one] at h3
        rw [h3, one_mul] at h4
        exact absurd h4 (not_le.2 hlt)
      refine ⟨h7, ?_⟩
      rw [h7] at h6
      nlinarith [norm_nonneg p.1]
    · rintro ⟨h3, h4⟩
      rw [h3, mul_one, max_eq_right hz, max_eq_left (by nlinarith)] at h1
      refine ⟨h1, ?_⟩
      rw [h3]
      nlinarith [norm_nonneg p.1]

/-- Two parameters of a slit band are on one fibre: they agree, or are the two ends. -/
def IsSameAngle (s t : ℝ) : Prop := s = t ∨ (s = 0 ∧ t = 2 * π) ∨ (s = 2 * π ∧ t = 0)

/-- Every angle has a parameter in the rectangle. -/
theorem exists_exp_eq (u : Circle) : ∃ t ∈ Icc (0 : ℝ) (2 * π), Circle.exp t = u := by
  refine ⟨toIcoMod Real.two_pi_pos 0 (u : ℂ).arg, ?_, ?_⟩
  · have := toIcoMod_mem_Ico Real.two_pi_pos 0 (u : ℂ).arg
    exact ⟨this.1, by linarith [this.2]⟩
  · rw [toIcoMod, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq, Circle.exp_arg]

/-- The cylinder over a band, its ends joined, is the shell `1 ≤ ‖z‖ ≤ 2`. -/
theorem exists_shell : ∃ ρ : BandRect × I → Wide, Continuous ρ ∧
    (∀ r, ((ρ r).1 : ℂ) = ((1 + (r.2 : ℝ) : ℝ) : ℂ) * Circle.exp r.1.1.1) ∧
    (∀ r, ((ρ r).2 : ℝ) = r.1.1.2) ∧
    (∀ r r', ρ r = ρ r' → r.2 = r'.2 ∧ r.1.1.2 = r'.1.1.2 ∧ IsSameAngle r.1.1.1 r'.1.1.1) ∧
    ∀ p : Wide, 1 ≤ ‖(p.1 : ℂ)‖ → ∃ r, ρ r = p := by
  have hn : ∀ r : BandRect × I, ‖((1 + (r.2 : ℝ) : ℝ) : ℂ) * Circle.exp r.1.1.1‖ = 1 + r.2 :=
    fun r => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [r.2.2.1])]
  refine ⟨fun r => (⟨((1 + (r.2 : ℝ) : ℝ) : ℂ) * Circle.exp r.1.1.1, by
    rw [mem_closedBall_zero_iff, hn]
    linarith [r.2.2.2]⟩, ⟨r.1.1.2, r.1.2.2⟩), by fun_prop, fun r => rfl, fun r => rfl,
    fun r r' h => ?_, fun p hp => ?_⟩
  · have h1 := congrArg (fun p : Wide => (p.1 : ℂ)) h
    have h2 : r.2 = r'.2 := Subtype.ext (by
      have := congrArg norm h1
      simp only [hn] at this
      linarith)
    refine ⟨h2, congrArg (fun p : Wide => (p.2 : ℝ)) h,
      FloerLinks.Greene.eq_or_ends_of_exp_eq r.1.2.1 r'.1.2.1 (Subtype.ext ?_)⟩
    simp only [h2] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [r'.2.2.1])) h1
  · obtain ⟨t, ht, he⟩ := exists_exp_eq ⟨(p.1 : ℂ) / (‖(p.1 : ℂ)‖ : ℝ),
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)])⟩
    refine ⟨(⟨(t, p.2), ht, p.2.2⟩, ⟨‖(p.1 : ℂ)‖ - 1, by linarith,
      by linarith [mem_closedBall_zero_iff.1 p.1.2]⟩), Prod.ext (Subtype.ext ?_) rfl⟩
    show ((1 + (‖(p.1 : ℂ)‖ - 1) : ℝ) : ℂ) * Circle.exp t = p.1
    rw [he, add_sub_cancel]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith))

variable {Y κ : Type*} [TopologicalSpace Y] {H F : Set Y} {a : ℝ → ℝ → Y} {c : κ → Set Y}
  {Γ : BandRect × I → Y} {q : κ × Bool → closedBall (0 : E2) 1 → BandRect × I}
  {M : Type*} [TopologicalSpace M] {g : Y → M} {v : ℂ × ℝ → M}

/-- The torus, cut open, inside the body on the shell. -/
theorem IsBandCylinder.exists_map (h : IsBandCylinder H F a c Γ q) (hg : ContinuousOn g H)
    (hv : Continuous v) (hglue : ∀ t x, |x| ≤ 1 → g (a t x) = v (Circle.exp t, -Real.arccos x))
    {φ : ℂ × ℝ → ℂ × ℝ} (hφ : Continuous φ)
    (hφa : ∀ z x, ‖z‖ = 1 → |x| ≤ 1 → φ (z, x) = (z, -Real.arccos x))
    {ρ : BandRect × I → Wide} (hρ : Continuous ρ)
    (hρ1 : ∀ r, ((ρ r).1 : ℂ) = ((1 + (r.2 : ℝ) : ℝ) : ℂ) * Circle.exp r.1.1.1)
    (hρ2 : ∀ r, ((ρ r).2 : ℝ) = r.1.1.2)
    (hρe : ∀ r r', ρ r = ρ r' → r.2 = r'.2 ∧ r.1.1.2 = r'.1.1.2 ∧ IsSameAngle r.1.1.1 r'.1.1.1)
    (hρs : ∀ p : Wide, 1 ≤ ‖(p.1 : ℂ)‖ → ∃ r, ρ r = p) :
    ∃ f : Wide → M, Continuous f ∧ (∀ p : Wide, ‖(p.1 : ℂ)‖ ≤ 1 → f p = v (φ (p.1, p.2))) ∧
      ∀ r, f (ρ r) = g (Γ r) := by
  classical
  have hj : ∀ r r', ρ r = ρ r' → Γ r = Γ r' := by
    rintro ⟨r, s⟩ ⟨r', s'⟩ he
    obtain ⟨rfl, h2, h1 | ⟨h1, h1'⟩ | ⟨h1, h1'⟩⟩ := hρe _ _ he
    · obtain rfl : r = r' := Subtype.ext (Prod.ext h1 h2)
      rfl
    · exact h.apply_wall _ _ _ h1 h1' h2
    · exact (h.apply_wall _ _ _ h1' h1 h2.symm).symm
  let f : Wide → M := fun p => if hp : ‖(p.1 : ℂ)‖ ≤ 1 then v (φ (p.1, p.2)) else
    g (Γ (hρs p (le_of_not_ge hp)).choose)
  have hfi : ∀ p : Wide, ‖(p.1 : ℂ)‖ ≤ 1 → f p = v (φ (p.1, p.2)) := fun p hp => dif_pos hp
  have hn : ∀ r, ‖((ρ r).1 : ℂ)‖ = 1 + r.2 := fun r => by
    rw [hρ1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [r.2.2.1])]
  have hfρ : ∀ r, f (ρ r) = g (Γ r) := fun r => by
    by_cases hp : ‖((ρ r).1 : ℂ)‖ ≤ 1
    · obtain ⟨r, s⟩ := r
      obtain rfl : s = 0 := Subtype.ext (le_antisymm (by
        have := hn (r, s)
        rw [Icc.coe_zero]; linarith) s.2.1)
      rw [hfi _ hp, hρ1, hρ2, h.apply_bottom, hglue _ _ (abs_le.2 r.2.2), Icc.coe_zero, add_zero,
        Complex.ofReal_one, one_mul, hφa _ _ (Circle.norm_coe _) (abs_le.2 r.2.2)]
    · exact (dif_neg hp).trans (congrArg g (hj _ _ (hρs (ρ r) (le_of_not_ge hp)).choose_spec))
  refine ⟨f, ?_, hfi, hfρ⟩
  have hin : IsClosed {p : Wide | ‖(p.1 : ℂ)‖ ≤ 1} := isClosed_le (by fun_prop) continuous_const
  have hout : IsClosed {p : Wide | 1 ≤ ‖(p.1 : ℂ)‖} := isClosed_le continuous_const (by fun_prop)
  refine continuousOn_univ.1 (eq_univ_of_forall (fun p : Wide => le_total ‖(p.1 : ℂ)‖ 1) ▸
    ContinuousOn.union_of_isClosed (s := {p : Wide | ‖(p.1 : ℂ)‖ ≤ 1})
      (t := {p : Wide | 1 ≤ ‖(p.1 : ℂ)‖}) ?_ ?_ hin hout)
  · exact (hv.comp (hφ.comp (by fun_prop :
      Continuous fun p : Wide => ((p.1 : ℂ), (p.2 : ℝ))))).continuousOn.congr fun p hp => hfi p hp
  · rw [continuousOn_iff_continuous_domRestrict]
    have : CompactSpace BandRect :=
      isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    have hq : IsQuotientMap fun r => (⟨ρ r, show (1 : ℝ) ≤ ‖((ρ r).1 : ℂ)‖ by
        rw [hn]; linarith [r.2.2.1]⟩ : {p : Wide | 1 ≤ ‖(p.1 : ℂ)‖}) :=
      IsQuotientMap.of_surjective_continuous
        (fun p => (hρs p.1 p.2).imp fun _ hr => Subtype.ext hr) (hρ.subtype_mk _)
    refine hq.continuous_iff.2 ?_
    exact (hg.comp_continuous h.continuous_map fun r => h.range_eq ▸ mem_range_self r).congr
      fun r => (hfρ r).symm

omit [TopologicalSpace M] in
/-- Where the body meets the torus it is at the bottom of the cylinder. -/
theorem IsBandCylinder.bottom_of_meet (h : IsBandCylinder H F a c Γ q)
    (hper : ∀ t x, a (t + 2 * π) x = a t x)
    (hvi : ∀ {z z' s s'}, v (z, s) = v (z', s') ↔ z = z' ∧ ∃ m : ℤ, s - s' = m * (2 * π))
    (hglue : ∀ t x, |x| ≤ 1 → g (a t x) = v (Circle.exp t, -Real.arccos x))
    (hmeet : ∀ y ∈ H, ∀ z s, ‖z‖ ≤ 1 → g y = v (z, s) →
      ∃ t x, |x| ≤ 1 ∧ y = a t x ∧ z = Circle.exp t)
    {r : BandRect × I} {z : ℂ} {s : ℝ} (hz : ‖z‖ ≤ 1) (he : g (Γ r) = v (z, s)) :
    r.2 = 0 ∧ z = Circle.exp r.1.1.1 ∧ ∃ m : ℤ, s + Real.arccos r.1.1.2 = m * (2 * π) := by
  obtain ⟨t, x, hx, hy, rfl⟩ := hmeet _ (h.range_eq ▸ mem_range_self r) z s hz he
  obtain ⟨t', ht', hte⟩ := exists_exp_eq (Circle.exp t)
  have ha : a t' x = a t x := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hte
    have hp : Periodic (a · x) (2 * π) := fun t => hper t x
    show (a · x) t' = _
    rw [hm]
    exact hp.int_mul m t
  have hb : Γ r = Γ (⟨(t', x), ht', abs_le.1 hx⟩, 0) := by rw [hy, h.apply_bottom, ha]
  have hr : r.2 = 0 ∧ r.1.1.2 = x ∧ Circle.exp r.1.1.1 = Circle.exp t := by
    rcases h.eq_or_of_apply_eq hb with rfl | ⟨k, b, w, -, e⟩ | ⟨h2, hx, ht⟩
    · exact ⟨rfl, rfl, hte⟩
    · exact absurd (congrArg Prod.snd e).symm (h.disc_off _ w).1
    · refine ⟨h2, hx, ?_⟩
      rw [← hte]
      rcases ht with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only at h4 <;> rw [h3, h4] <;> simp
  rw [hy, hglue t x hx] at he
  obtain ⟨-, m, hm⟩ := hvi.1 he
  refine ⟨hr.1, by rw [hr.2.2], -m, ?_⟩
  rw [hr.2.1]
  push_cast
  linarith

/-- **A solid torus attached along the band** turns the body into a cut ball again: the pair of
discs over the slit has made way for a meridian disc of the torus. -/
theorem IsBandCylinder.exists_isBallCut (h : IsBandCylinder H F a c Γ q) (hFH : F ⊆ H)
    (hper : ∀ t x, a (t + 2 * π) x = a t x) [T2Space M]
    (hg : ContinuousOn g H) (hgi : InjOn g H) (hv : Continuous v)
    (hvi : ∀ {z z' s s'}, v (z, s) = v (z', s') ↔ z = z' ∧ ∃ m : ℤ, s - s' = m * (2 * π))
    (hglue : ∀ t x, |x| ≤ 1 → g (a t x) = v (Circle.exp t, -Real.arccos x))
    (hmeet : ∀ y ∈ H, ∀ z s, ‖z‖ ≤ 1 → g y = v (z, s) →
      ∃ t x, |x| ≤ 1 ∧ y = a t x ∧ z = Circle.exp t) :
    ∃ G δ, IsBallCut (g '' H ∪ v '' (closedBall 0 1 ×ˢ univ))
      (g '' {y ∈ F | ∀ t x, |x| < 1 → y ≠ a t x} ∪ v '' (sphere 0 1 ×ˢ Icc 0 π))
      (Sum.elim (fun k => g '' c k) fun _ : Unit => v '' (sphere 0 1 ×ˢ {π / 2})) G δ := by
  have hπ := Real.pi_pos
  obtain ⟨φ, hφ, hφi, hφm, hφs, hφa, hφe, hφb⟩ := exists_cutTorus
  obtain ⟨ρ, hρ, hρ1, hρ2, hρe, hρs⟩ := exists_shell
  obtain ⟨f, hf, hfi, hfρ⟩ := h.exists_map hg hv hglue hφ hφa hρ hρ1 hρ2 hρe hρs
  obtain ⟨Θ, hΘ⟩ := FloerLinks.Greene.exists_homeomorph_wideCylinder
  have hn : ∀ r, ‖((ρ r).1 : ℂ)‖ = 1 + r.2 := fun r => by
    rw [hρ1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [r.2.2.1])]
  have hcase : ∀ p : Wide, ‖(p.1 : ℂ)‖ ≤ 1 ∨ ∃ r, ρ r = p ∧ r.2 ≠ 0 := fun p => by
    by_cases hp : ‖(p.1 : ℂ)‖ ≤ 1
    · exact .inl hp
    obtain ⟨r, rfl⟩ := hρs p (le_of_not_ge hp)
    refine .inr ⟨r, rfl, fun h0 => hp ?_⟩
    rw [hn, h0, Icc.coe_zero, add_zero]
  have hunit : ∀ p : Wide, ‖(p.1 : ℂ)‖ ≤ 1 → ‖((p.1 : ℂ), (p.2 : ℝ))‖ ≤ 1 := fun p hp =>
    max_le hp (abs_le.2 p.2.2)
  -- the torus meets the body in the shell only as it should
  have hmix : ∀ (p : Wide) r, ‖(p.1 : ℂ)‖ ≤ 1 → f p = f (ρ r) → p = ρ r := fun p r hp he => by
    rw [hfi p hp, hfρ] at he
    obtain ⟨h1, h2⟩ := hφm _ (hunit p hp)
    obtain ⟨h3, h4, m, hm⟩ := h.bottom_of_meet hper hvi hglue hmeet h1 he.symm
    have h5 := Real.arccos_nonneg r.1.1.2
    have h6 := Real.arccos_le_pi r.1.1.2
    have h7 : (m : ℝ) < 1 := by nlinarith [h2.2]
    have h8 : (-1 : ℝ) < m := by nlinarith [h2.1]
    obtain rfl : m = 0 := by
      have h7' : m < 1 := by exact_mod_cast h7
      have h8' : -1 < m := by exact_mod_cast h8
      omega
    have h9 : φ ((p.1 : ℂ), (p.2 : ℝ)) = φ (Circle.exp r.1.1.1, r.1.1.2) := by
      rw [hφa _ _ (Circle.norm_coe _) (abs_le.2 r.1.2.2)]
      refine Prod.ext h4 ?_
      push_cast at hm
      linarith
    obtain ⟨h10, h11⟩ := Prod.ext_iff.1 (hφi h9)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (h11.trans (hρ2 r).symm))
    rw [hρ1, h3, Icc.coe_zero, add_zero, Complex.ofReal_one, one_mul]
    exact h10
  -- the discs
  set L := Complex.orthonormalBasisOneI.repr
  let e : Bool → Icc (-1 : ℝ) 1 := fun b => if b then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩
  have he : ∀ b, |(e b : ℝ)| = 1 := fun b => by cases b <;> simp [e]
  let w : closedBall (0 : E2) 1 → closedBall (0 : ℂ) 2 := fun z => ⟨L.symm z / 2, by
    rw [mem_closedBall_zero_iff, norm_div, L.symm.norm_map, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 z.2]⟩
  have hw : ∀ z, ‖(w z : ℂ)‖ = ‖(z : E2)‖ / 2 := fun z => by
    show ‖L.symm (z : E2) / 2‖ = _
    rw [norm_div, L.symm.norm_map, Complex.norm_ofNat]
  have hw1 : ∀ z, ‖(w z : ℂ)‖ ≤ 1 := fun z => by
    rw [hw]
    linarith [mem_closedBall_zero_iff.1 z.2]
  have hfw : ∀ b z, f (w z, e b) = v (L.symm z, π / 2) := fun b z => by
    have hz : ‖L.symm (z : E2)‖ ≤ 1 := by
      rw [L.symm.norm_map]
      exact mem_closedBall_zero_iff.1 z.2
    rw [hfi _ (hw1 z)]
    cases b
    · refine (congrArg v (hφe _ hz).2).trans (hvi.2 ⟨rfl, -1, ?_⟩)
      push_cast
      ring
    · exact congrArg v (hφe _ hz).1
  have hρq : ∀ i z r, ρ r = ρ (q i z) → r = q i z := fun i z r hr => by
    obtain ⟨h1, h2, h3 | ⟨-, h3⟩ | ⟨-, h3⟩⟩ := hρe _ _ hr
    · exact Prod.ext (Subtype.ext (Prod.ext h3 h2)) h1
    · exact absurd h3 (h.disc_off i z).2.2
    · exact absurd h3 (h.disc_off i z).2.1
  have hρ0 : ∀ i z, ¬ ‖((ρ (q i z)).1 : ℂ)‖ ≤ 1 := fun i z hle => (h.disc_off i z).1 (Subtype.ext
    (le_antisymm (by rw [hn] at hle; rw [Icc.coe_zero]; linarith) (q i z).2.2.1))
  let P : (κ ⊕ Unit) × Bool → closedBall (0 : E2) 1 → Wide := fun i z =>
    Sum.elim (fun k => ρ (q (k, i.2) z)) (fun _ => (w z, e i.2)) i.1
  have hrange : range f = g '' H ∪ v '' (closedBall 0 1 ×ˢ univ) := by
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨p, rfl⟩
      rcases hcase p with hp | ⟨r, rfl, -⟩
      · exact .inr ⟨_, ⟨mem_closedBall_zero_iff.2 (hφm _ (hunit p hp)).1, mem_univ _⟩,
          (hfi p hp).symm⟩
      · exact .inl ⟨_, h.range_eq ▸ mem_range_self r, (hfρ r).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [← h.range_eq] at hy
      obtain ⟨r, rfl⟩ := hy
      exact ⟨_, hfρ r⟩
    · rintro _ ⟨⟨z, s⟩, ⟨hz, -⟩, rfl⟩
      have hz' := mem_closedBall_zero_iff.1 hz
      have hs := toIocMod_mem_Ioc Real.two_pi_pos (π / 2 - 2 * π) s
      obtain ⟨p, hp, hpe⟩ := hφs z (toIocMod Real.two_pi_pos (π / 2 - 2 * π) s) hz'
        ⟨hs.1.le, by linarith [hs.2]⟩
      have hp1 : ‖p.1‖ ≤ 1 := (le_max_left _ _).trans hp
      refine ⟨(⟨p.1, mem_closedBall_zero_iff.2 (hp1.trans one_le_two)⟩,
        ⟨p.2, abs_le.1 ((le_max_right _ _).trans hp)⟩), ?_⟩
      rw [hfi _ hp1]
      refine (congrArg v hpe).trans (hvi.2 ⟨rfl, -toIocDiv Real.two_pi_pos (π / 2 - 2 * π) s, ?_⟩)
      rw [toIocMod_sub_self, zsmul_eq_mul]
  -- the two ends of the torus
  have hends : ∀ x y : Wide, ‖(x.1 : ℂ)‖ ≤ 1 → ‖(y.1 : ℂ)‖ ≤ 1 →
      (φ (x.1, x.2)).1 = (φ (y.1, y.2)).1 → (φ (x.1, x.2)).2 - (φ (y.1, y.2)).2 = 2 * π →
      ∃ z, x = (w z, e true) ∧ y = (w z, e false) := fun x y hx hy h1 h2 => by
    obtain ⟨hx1, hx2⟩ := hφm _ (hunit x hx)
    obtain ⟨-, hy2⟩ := hφm _ (hunit y hy)
    have h3 : (φ (x.1, x.2)).2 = π / 2 := by linarith [hx2.2, hy2.1]
    have h4 : (φ (y.1, y.2)).2 = π / 2 - 2 * π := by linarith
    have h5 := hφi ((Prod.ext rfl h3 : φ (x.1, x.2) = ((φ (x.1, x.2)).1, π / 2)).trans
      (hφe _ hx1).1.symm)
    have h6 := hφi ((Prod.ext h1.symm h4 :
      φ (y.1, y.2) = ((φ (x.1, x.2)).1, π / 2 - 2 * π)).trans (hφe _ hx1).2.symm)
    refine ⟨⟨L (φ (x.1, x.2)).1, mem_closedBall_zero_iff.2 ((L.norm_map _).trans_le hx1)⟩, ?_, ?_⟩
    · refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Prod.ext_iff.1 h5).2)
      show (x.1 : ℂ) = L.symm (L _) / 2
      rw [L.symm_apply_apply]
      exact (Prod.ext_iff.1 h5).1
    · refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Prod.ext_iff.1 h6).2)
      show (y.1 : ℂ) = L.symm (L _) / 2
      rw [L.symm_apply_apply]
      exact (Prod.ext_iff.1 h6).1
  rw [← hrange]
  refine exists_isBallCut_of_homeomorph Θ hf ?_ (p := P) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hrange]
    exact union_subset_union (image_mono fun y hy => hFH hy.1)
      (image_mono (prod_mono sphere_subset_closedBall (subset_univ _)))
  · rintro ⟨k | u, b⟩
    · exact hρ.comp (h.continuous_disc _)
    · exact (((L.symm.continuous.comp continuous_subtype_val).div_const 2).subtype_mk _).prodMk
        continuous_const
  · rintro ⟨k | u, b⟩ ⟨k' | u', b'⟩ z z' hz
    · obtain ⟨h1, h2⟩ := h.disc_injective (hρq _ _ _ hz)
      simp only [Prod.mk.injEq] at h1
      exact ⟨by rw [h1.1, h1.2], h2⟩
    · exact absurd (hw1 z') (congrArg (fun p : Wide => ‖(p.1 : ℂ)‖) hz ▸ hρ0 _ _)
    · exact absurd (hw1 z) (congrArg (fun p : Wide => ‖(p.1 : ℂ)‖) hz ▸ hρ0 _ _)
    · have h1 := congrArg (fun p : Wide => (p.1 : ℂ)) hz
      have h2 := congrArg (fun p : Wide => (p.2 : ℝ)) hz
      refine ⟨?_, Subtype.ext (L.symm.injective ?_)⟩
      · cases b <;> cases b' <;> first | rfl | (exfalso; revert h2; norm_num [P, e])
      · have h3 : L.symm (z : E2) / 2 = L.symm (z' : E2) / 2 := h1
        linear_combination 2 * h3
  · rintro ⟨k | u, b⟩ z
    · refine (hΘ _).2 ((h.disc_mem (k, b) z).elim (fun h1 => .inr ?_) fun h1 => .inl ?_)
      · show |((ρ _).2 : ℝ)| = 1
        rw [hρ2, h1]
      · show ‖((ρ _).1 : ℂ)‖ = 2
        rw [hn, h1, Icc.coe_one]
        norm_num
    · exact (hΘ _).2 (.inr (he b))
  · rintro (k | u) z
    · exact (hfρ _).trans ((congrArg g (h.apply_disc k z)).trans (hfρ _).symm)
    · exact (hfw true z).trans (hfw false z).symm
  · intro x y hxy
    rcases hcase x with hx | ⟨r, rfl, -⟩ <;> rcases hcase y with hy | ⟨r', rfl, -⟩
    · rw [hfi x hx, hfi y hy] at hxy
      obtain ⟨h1, m, hm⟩ := hvi.1 hxy
      have hx2 := (hφm _ (hunit x hx)).2
      have hy2 := (hφm _ (hunit y hy)).2
      have h2 : (m : ℝ) ≤ 1 := by nlinarith [hx2.2, hy2.1]
      have h3 : (-1 : ℝ) ≤ m := by nlinarith [hx2.1, hy2.2]
      have h2' : m ≤ 1 := by exact_mod_cast h2
      have h3' : -1 ≤ m := by exact_mod_cast h3
      interval_cases m
      · obtain ⟨z, h4, h5⟩ := hends y x hy hx h1.symm (by push_cast at hm; linarith)
        exact .inr ⟨.inr (), false, z, h5, h4⟩
      · obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (hφi (Prod.ext h1 (by push_cast at hm; linarith)))
        exact .inl (Prod.ext (Subtype.ext h4) (Subtype.ext h5))
      · obtain ⟨z, h4, h5⟩ := hends x y hx hy h1 (by push_cast at hm; linarith)
        exact .inr ⟨.inr (), true, z, h4, h5⟩
    · exact .inl (hmix _ _ hx hxy)
    · exact .inl (hmix _ _ hy hxy.symm).symm
    · rw [hfρ, hfρ] at hxy
      rcases h.eq_or_of_apply_eq (hgi (h.range_eq ▸ mem_range_self r)
        (h.range_eq ▸ mem_range_self r') hxy) with rfl | ⟨k, b, z, rfl, rfl⟩ | ⟨h1, h2, h3⟩
      · exact .inl rfl
      · exact .inr ⟨.inl k, b, z, rfl, rfl⟩
      · refine .inl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · rw [hρ1, hρ1, h1]
          rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> simp
        · rw [hρ2, hρ2, h2]
  · intro p
    rw [hΘ]
    rcases hcase p with hp | ⟨r, rfl, hr⟩
    · -- in the torus
      have hA : f p ∈ g '' {y ∈ F | ∀ t x, |x| < 1 → y ≠ a t x} ∪ v '' (sphere 0 1 ×ˢ Icc 0 π) ↔
          |(p.2 : ℝ)| = 1 ∧ 1 / 2 ≤ ‖(p.1 : ℂ)‖ := by
        have hp2 := (hφm _ (hunit p hp)).2
        constructor
        · rintro (⟨y, ⟨hy, hoff⟩, he⟩ | ⟨⟨z, s⟩, ⟨hz, hs⟩, he⟩)
          · obtain ⟨r, rfl⟩ := h.range_eq.ge (hFH hy)
            obtain rfl := hmix p r hp (he.symm.trans (hfρ r).symm)
            obtain ⟨r, s⟩ := r
            obtain rfl : s = 0 := Subtype.ext (le_antisymm (by
              rw [hn] at hp; rw [Icc.coe_zero]; linarith) s.2.1)
            rw [hn, hρ2, Icc.coe_zero]
            refine ⟨(abs_le.2 r.2.2).antisymm (not_lt.1 fun hlt => ?_), by norm_num⟩
            exact hoff _ _ hlt (h.apply_bottom r)
          · rw [hfi p hp] at he
            obtain ⟨h1, m, hm⟩ := hvi.1 he
            refine (hφb _ (hunit p hp)).1 ⟨h1 ▸ mem_sphere_zero_iff_norm.1 hz, ?_⟩
            by_contra! hcon
            have h2 : (m : ℝ) < 1 := by nlinarith [hs.2]
            have h3 : (0 : ℝ) < m := by nlinarith [hs.1]
            have h2' : m < 1 := by exact_mod_cast h2
            have h3' : 0 < m := by exact_mod_cast h3
            omega
        · intro H
          obtain ⟨h1, h2⟩ := (hφb _ (hunit p hp)).2 H
          rw [hfi p hp]
          rcases h2 with h2 | h2
          · refine .inr ⟨((φ (p.1, p.2)).1, (φ (p.1, p.2)).2 + 2 * π),
              ⟨mem_sphere_zero_iff_norm.2 h1, by linarith [hp2.1], by linarith⟩,
              hvi.2 ⟨rfl, 1, by push_cast; ring⟩⟩
          · exact .inr ⟨_, ⟨mem_sphere_zero_iff_norm.2 h1, h2, by linarith [hp2.2]⟩, rfl⟩
      rw [hA]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨.inr h1, ?_⟩
        rintro ⟨k | u, b⟩ z hz he
        · exact hρ0 _ _ (he ▸ hp)
        · have h3 := congrArg (fun p : Wide => ‖(p.1 : ℂ)‖) he
          have h4 : ‖(p.1 : ℂ)‖ = ‖(z : E2)‖ / 2 := h3.trans (hw z)
          linarith
      · rintro ⟨h1, h2⟩
        have h3 : |(p.2 : ℝ)| = 1 := h1.resolve_left (by linarith)
        refine ⟨h3, not_lt.1 fun hlt => ?_⟩
        obtain ⟨b, hb⟩ : ∃ b, p.2 = e b := by
          rcases (abs_eq zero_le_one).1 h3 with h4 | h4
          exacts [⟨true, Subtype.ext h4⟩, ⟨false, Subtype.ext h4⟩]
        have h5 : ‖L (2 * (p.1 : ℂ))‖ < 1 := by
          rw [L.norm_map, norm_mul, Complex.norm_ofNat]
          linarith
        refine h2 (.inr (), b) ⟨_, mem_closedBall_zero_iff.2 h5.le⟩ h5
          (Prod.ext (Subtype.ext ?_) hb)
        show (p.1 : ℂ) = L.symm (L _) / 2
        rw [L.symm_apply_apply]
        ring
    · -- in the shell
      have hoff : ∀ t x, |x| < 1 → Γ r ≠ a t x := fun t x hx he => hr
        (h.bottom_of_meet hper hvi hglue hmeet (Circle.norm_coe _).le
          (he ▸ hglue t x hx.le)).1
      have hA : f (ρ r) ∈ g '' {y ∈ F | ∀ t x, |x| < 1 → y ≠ a t x} ∪
          v '' (sphere 0 1 ×ˢ Icc 0 π) ↔ Γ r ∈ F := by
        rw [hfρ]
        constructor
        · rintro (⟨y, ⟨hy, -⟩, he⟩ | ⟨⟨z, s⟩, ⟨hz, -⟩, he⟩)
          · rwa [← hgi (hFH hy) (h.range_eq ▸ mem_range_self r) he]
          · exact absurd (h.bottom_of_meet hper hvi hglue hmeet
              (mem_sphere_zero_iff_norm.1 hz).le he.symm).1 hr
        · exact fun hF => .inl ⟨_, ⟨hF, hoff⟩, rfl⟩
      rw [hA, h.mem_iff, hn, hρ2]
      refine and_congr ⟨?_, ?_⟩ ⟨?_, fun H i z hz he => H (.inl i.1, i.2) z hz (congrArg ρ he)⟩
      · rintro (h1 | h1 | h1)
        · exact .inr h1
        · exact absurd h1 hr
        · exact .inl (by rw [h1, Icc.coe_one]; norm_num)
      · rintro (h1 | h1)
        · exact .inr (.inr (Subtype.ext (by rw [Icc.coe_one]; linarith)))
        · exact .inl h1
      · rintro H ⟨k | u, b⟩ z hz he
        · exact H (k, b) z hz (hρq _ _ _ he)
        · refine hr (Subtype.ext (le_antisymm ?_ r.2.2.1))
          have h3 := congrArg (fun p : Wide => ‖(p.1 : ℂ)‖) he
          have h4 : ‖((ρ r).1 : ℂ)‖ ≤ 1 := h3.trans_le (hw1 z)
          rw [hn] at h4
          rw [Icc.coe_zero]
          linarith
  · rintro ⟨k | u, b⟩
    · rw [Sum.elim_inl, ← h.rim_eq (k, b)]
      simp only [image_image]
      exact image_congr fun z _ => hfρ _
    · rw [Sum.elim_inr, image_image]
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨(L.symm z, π / 2), ⟨mem_sphere_zero_iff_norm.2 ?_, rfl⟩, (hfw b z).symm⟩
        rw [L.symm.norm_map]
        exact hz
      · rintro _ ⟨⟨z, s⟩, ⟨hz, rfl⟩, rfl⟩
        have hz' : ‖L z‖ = 1 := (L.norm_map z).trans (mem_sphere_zero_iff_norm.1 hz)
        refine ⟨⟨L z, mem_closedBall_zero_iff.2 hz'.le⟩, hz', (hfw b _).trans ?_⟩
        rw [L.symm_apply_apply]

end FloerAnalysis.TwoHandleLink

end
