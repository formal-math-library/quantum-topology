import Canon.Lemmas.DecompositionSpace.NullShrink
import Canon.Lemmas.DecompositionSpace.Quotient
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Cellular sets

A set is cellular if every neighbourhood of it contains a closed cell with the set in its interior.
Cellular sets shrink in null families, so collapsing one does not change the space. By Brown's
lemma, the inverse sets of a map of a closed ball into a space of the same dimension are cellular
when they are finitely many and lie off the bounding sphere.
-/

open Set Metric Topology Filter Module Function

namespace DecompositionSpace

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set is cellular, with cells modelled on `E`, if every open set containing it contains a
closed round ball of some chart with the set inside the open ball. -/
def IsCellular {X : Type*} [TopologicalSpace X] (K : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → K ⊆ U → ∃ (e : OpenPartialHomeomorph X E) (c : E) (r : ℝ),
    closedBall c r ⊆ e.target ∧ K ⊆ e.symm '' ball c r ∧ e.symm '' closedBall c r ⊆ U

variable {E}

omit [NormedSpace ℝ E] in
/-- Cellularity is transported through a chart. -/
theorem IsCellular.symm_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph X Y) {K : Set Y} (hK : IsCellular E K) (hKt : K ⊆ φ.target) :
    IsCellular E (φ.symm '' K) := by
  intro U hU hKU
  obtain ⟨e, c, r, hct, hKb, hbU⟩ := hK (φ.target ∩ φ.symm ⁻¹' U)
    (φ.isOpen_inter_preimage_symm hU) fun y hy => ⟨hKt hy, hKU (mem_image_of_mem _ hy)⟩
  refine ⟨φ.trans e, c, r, fun z hz => ⟨hct hz, (hbU (mem_image_of_mem _ hz)).1⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hKb hy
    exact ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hbU (mem_image_of_mem _ hz)).2

/-- A cellular set in a metric space can be squeezed to any small diameter by a homeomorphism
supported in any given neighbourhood of it. -/
theorem IsCellular.exists_shrink [FiniteDimensional ℝ E] {X : Type*} [MetricSpace X]
    {K : Set X} (hK : IsCellular E K) (hKc : IsCompact K) {U : Set X} (hU : IsOpen U)
    (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, EqOn h id Uᶜ ∧ ∀ x ∈ K, ∀ y ∈ K, dist (h x) (h y) ≤ ε := by
  obtain ⟨e, c, r, hct, hKb, hbU⟩ := hK U hU hKU
  rcases K.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · exact ⟨Homeomorph.refl X, fun _ _ => rfl, by simp⟩
  have hsub : ∀ x ∈ K, x ∈ e.source ∧ e x ∈ ball c r := by
    rintro x hx
    obtain ⟨y, hy, rfl⟩ := hKb hx
    have hy' := hct (ball_subset_closedBall hy)
    exact ⟨e.map_target hy', (e.right_inv hy').symm ▸ hy⟩
  have hr : 0 < r := pos_of_mem_ball (hsub k hk).2
  have hC : IsCompact (closedBall c r) := isCompact_closedBall c r
  obtain ⟨m, hm, hmod⟩ := uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous (e.continuousOn_symm.mono hct)) ε hε
  obtain ⟨ρ, hρ, hρr, hρK⟩ : ∃ ρ, 0 < ρ ∧ ρ < r ∧ ∀ x ∈ K, e x ∈ closedBall c ρ := by
    obtain ⟨x₀, hx₀, hmax⟩ := hKc.exists_isMaxOn ⟨k, hk⟩
      ((continuous_id.dist continuous_const).comp_continuousOn
        (e.continuousOn.mono fun x hx => (hsub x hx).1) :
        ContinuousOn (fun x => dist (e x) c) K)
    exact ⟨max (dist (e x₀) c) (r / 2), lt_max_of_lt_right (half_pos hr),
      max_lt (hsub x₀ hx₀).2 (half_lt_self hr),
      fun x hx => mem_closedBall.mpr ((hmax hx).trans (le_max_left _ _))⟩
  set η := min 1 (m / (3 * r)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨g, hg⟩ := exists_radial_homeomorph (c := c)
    (s := fun x => max η (ramp ρ r ‖x - c‖)) (by fun_prop) hη0 (fun x => le_max_left _ _)
    (fun x t ht0 ht1 => max_le_max le_rfl (ramp_mono hρr.le (by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1)))
  have hgid : EqOn g id (closedBall c r)ᶜ := by
    intro x hx
    have hrx : r ≤ ‖x - c‖ := (le_of_lt (by simpa [dist_eq_norm] using hx))
    simp [hg, ramp_of_ge hρr hrx, hη]
  obtain ⟨H, hH, hHid⟩ := exists_extension_by_id e hC hct g hgid
  refine ⟨H, hHid.mono (compl_subset_compl.mpr hbU), fun x hx y hy => ?_⟩
  have key : ∀ z ∈ K, dist (g (e z)) c ≤ m / 3 ∧ g (e z) ∈ closedBall c r := by
    intro z hz
    have hzρ : ‖e z - c‖ ≤ ρ := by simpa [dist_eq_norm] using hρK z hz
    have hgz : dist (g (e z)) c = η * ‖e z - c‖ := by
      rw [hg, dist_eq_norm, add_sub_cancel_left, norm_smul, ramp_of_le hρr.le hzρ,
        max_eq_left hη0.le, Real.norm_of_nonneg hη0.le]
    have h1 : η * ‖e z - c‖ ≤ η * r := mul_le_mul_of_nonneg_left (hzρ.trans hρr.le) hη0.le
    refine ⟨?_, mem_closedBall.mpr (hgz ▸ h1.trans (mul_le_of_le_one_left hr.le (min_le_left _ _)))⟩
    calc dist (g (e z)) c ≤ η * r := hgz ▸ h1
      _ ≤ m / (3 * r) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
      _ = m / 3 := by field_simp
  rw [hH x (hsub x hx).1, hH y (hsub y hy).1]
  exact (hmod _ (key x hx).2 _ (key y hy).2 (by
    linarith [dist_triangle_right (g (e x)) (g (e y)) c, (key x hx).1, (key y hy).1])).le

variable [FiniteDimensional ℝ E]

/-- A radial squeeze: the identity near `a`, injective, with values near `a`. -/
theorem exists_squeeze {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ h : F → F, Continuous h ∧ Injective h ∧ EqOn h id (closedBall a δ) ∧
      ∀ x, h x ∈ ball a (2 * δ) := by
  set s : ℝ → ℝ := fun t => 2 * δ / (δ + max δ t) with hs
  have hden : ∀ t, 0 < δ + max δ t := fun t => by linarith [le_max_left δ t]
  have hspos : ∀ t, 0 < s t := fun t => div_pos (by linarith) (hden t)
  have hsc : Continuous s :=
    continuous_const.div (by fun_prop) fun t => (hden t).ne'
  -- the distance from the centre is transformed strictly increasingly
  have hmono : ∀ t u, 0 ≤ t → t < u → s t * t < s u * u := by
    intro t u ht htu
    simp only [hs]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (hden t) (hden u)]
    -- compare `t / (δ + max δ t)` with `u / (δ + max δ u)`
    have key : t * max δ u ≤ u * max δ t := by
      rcases le_total u δ with h | h
      · rw [max_eq_left h, max_eq_left (htu.le.trans h)]
        exact mul_le_mul_of_nonneg_right htu.le hδ.le
      · rw [max_eq_right h, mul_comm]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (ht.trans htu.le)
    calc 2 * δ * t * (δ + max δ u) = 2 * δ * (t * δ + t * max δ u) := by ring
      _ < 2 * δ * (u * δ + u * max δ t) := mul_lt_mul_of_pos_left
          (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right htu hδ) key) (by linarith)
      _ = 2 * δ * u * (δ + max δ t) := by ring
  refine ⟨fun x => a + s ‖x - a‖ • (x - a), by fun_prop, ?_, ?_, ?_⟩
  · intro x y hxy
    have hxy' : s ‖x - a‖ • (x - a) = s ‖y - a‖ • (y - a) := add_left_cancel hxy
    have hn : s ‖x - a‖ * ‖x - a‖ = s ‖y - a‖ * ‖y - a‖ := by
      simpa [norm_smul, abs_of_pos (hspos _)] using congrArg norm hxy'
    have heq : ‖x - a‖ = ‖y - a‖ := by
      rcases lt_trichotomy ‖x - a‖ ‖y - a‖ with h | h | h
      · exact absurd hn (hmono _ _ (norm_nonneg _) h).ne
      · exact h
      · exact absurd hn (hmono _ _ (norm_nonneg _) h).ne'
    rw [heq] at hxy'
    simpa using smul_right_injective F (hspos _).ne' hxy'
  · intro x hx
    have h : ‖x - a‖ ≤ δ := by simpa [dist_eq_norm] using hx
    have : s ‖x - a‖ = 1 := by
      simp only [hs, max_eq_left h]; field_simp; ring
    simp [this]
  · intro x
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hspos _).le]
    simp only [hs]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (hden _)]
    nlinarith [le_max_right δ ‖x - a‖]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A punctured ball is preconnected in dimension at least two. -/
theorem isPreconnected_ball_diff (hF : 1 < finrank ℝ F) (a : F) (r : ℝ) :
    IsPreconnected (ball a r \ {a}) := by
  have hS : IsPreconnected (sphere (0 : F) 1) :=
    (isPathConnected_sphere (by rw [← finrank_eq_rank]; exact_mod_cast hF) 0
      zero_le_one).isConnected.isPreconnected
  have heq : ball a r \ {a} = (fun p : F × ℝ => a + p.2 • p.1) '' (sphere 0 1 ×ˢ Ioo 0 r) := by
    ext x
    constructor
    · rintro ⟨hx, hxa⟩
      have hn : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
      refine ⟨(‖x - a‖⁻¹ • (x - a), ‖x - a‖),
        ⟨by simp [norm_smul, hn.ne'], hn, by simpa [dist_eq_norm] using hx⟩, ?_⟩
      simp [smul_smul, hn.ne']
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      have hu' : ‖u‖ = 1 := by simpa using hu
      have : dist (a + t • u) a = t := by
        simp [dist_eq_norm, norm_smul, hu', abs_of_pos ht.1]
      exact ⟨mem_ball.mpr (this.le.trans_lt ht.2), fun h => ht.1.ne (by
        rw [show a + t • u = a from h, dist_self] at this; exact this)⟩
  rw [heq]
  exact (hS.prod isPreconnected_Ioo).image _ (by fun_prop : Continuous _).continuousOn

variable {R : ℝ} {f : E → F} {Y : Finset F} {a : F} {U : Set E}

/-- **Brown's lemma**, openness: a value of a map of a closed ball whose singular values are
finitely many and taken only in the open ball is interior to the image. -/
theorem image_mem_nhds (hEF : finrank ℝ E = finrank ℝ F) (hE : 1 < finrank ℝ E)
    (hf : ContinuousOn f (closedBall 0 R))
    (hY : ∀ x ∈ closedBall (0 : E) R, f x ∈ Y → x ∈ ball (0 : E) R)
    (hinj : ∀ x ∈ closedBall (0 : E) R, ∀ x' ∈ closedBall (0 : E) R, f x = f x' → f x ∉ Y →
      x = x') (ha : a ∈ Y) (hne : ∃ x ∈ closedBall (0 : E) R, f x = a)
    (hU : IsOpen U) (hUa : closedBall (0 : E) R ∩ f ⁻¹' {a} ⊆ U) :
    f '' (U ∩ ball 0 R) ∈ 𝓝 a := by
  classical
  obtain ⟨x₀, hx₀, rfl⟩ := hne
  have hcB := isCompact_closedBall (0 : E) R
  set V := U ∩ ball (0 : E) R with hV
  have hVo : IsOpen V := hU.inter isOpen_ball
  have hVc : V ⊆ closedBall (0 : E) R := inter_subset_right.trans ball_subset_closedBall
  -- a round ball about the value that meets neither the rest of the image nor the other values
  have hbad : IsClosed (f '' (closedBall 0 R \ V) ∪ ↑(Y.erase (f x₀))) :=
    ((hcB.diff hVo).image_of_continuousOn (hf.mono sdiff_subset)).isClosed.union
      (Y.erase (f x₀)).finite_toSet.isClosed
  have hmem : f x₀ ∉ f '' (closedBall 0 R \ V) ∪ ↑(Y.erase (f x₀)) := by
    rintro (⟨x, hx, hxe⟩ | h)
    · exact hx.2 ⟨hUa ⟨hx.1, hxe⟩, hY x hx.1 (hxe ▸ ha)⟩
    · simp at h
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hbad.isOpen_compl _ hmem
  have hin : ∀ x ∈ closedBall (0 : E) R, f x ∈ ball (f x₀) r → x ∈ V := fun x hx hfx =>
    not_not.mp fun hn => hrsub hfx (Or.inl ⟨x, ⟨hx, hn⟩, rfl⟩)
  have hnotY : ∀ y ∈ ball (f x₀) r \ {f x₀}, y ∉ Y := fun y hy hyY =>
    hrsub hy.1 (Or.inr (by simpa [hy.2] using hyY))
  -- on the regular part the map is open
  set O := V ∩ f ⁻¹' (↑Y : Set F)ᶜ with hO
  have hOo : IsOpen O :=
    (hf.mono hVc).isOpen_inter_preimage hVo Y.finite_toSet.isClosed.isOpen_compl
  have hfO : IsOpen (f '' O) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq hEF hOo (hf.mono (inter_subset_left.trans hVc))
      fun x hx x' hx' he => hinj x (hVc hx.1) x' (hVc hx'.1) he hx.2
  have hcover : ball (f x₀) r \ {f x₀} ⊆ f '' O ∪ (f '' closedBall 0 R)ᶜ := by
    intro y hy
    by_cases hyB : y ∈ f '' closedBall 0 R
    · obtain ⟨x, hx, rfl⟩ := hyB
      exact Or.inl ⟨x, ⟨hin x hx hy.1, hnotY _ hy⟩, rfl⟩
    · exact Or.inr hyB
  have hdisj : Disjoint (f '' O) (f '' closedBall 0 R)ᶜ :=
    disjoint_compl_right_iff_subset.mpr (image_mono (inter_subset_left.trans hVc))
  rcases (isPreconnected_ball_diff (hEF ▸ hE) (f x₀) r).subset_or_subset hfO
    (hcB.image_of_continuousOn hf).isClosed.isOpen_compl hdisj hcover with h | h
  · refine Filter.mem_of_superset (ball_mem_nhds _ hr) fun y hy => ?_
    rcases eq_or_ne y (f x₀) with rfl | hne
    · exact ⟨x₀, hin x₀ hx₀ (mem_ball_self hr), rfl⟩
    · exact image_mono inter_subset_left (h ⟨hy, hne⟩)
  · -- otherwise the inverse set would be open as well as closed
    exfalso
    set A := closedBall (0 : E) R ∩ f ⁻¹' {f x₀} with hA
    have hAc : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
    have hAeq : A = ball (0 : E) R ∩ f ⁻¹' ball (f x₀) r := by
      ext x
      refine ⟨fun hx => ⟨hY x hx.1 ((show f x = f x₀ from hx.2) ▸ ha), ?_⟩,
        fun hx => ⟨ball_subset_closedBall hx.1, ?_⟩⟩
      · simp [show f x = f x₀ from hx.2, hr]
      · by_contra hne
        exact h ⟨hx.2, hne⟩ ⟨x, ball_subset_closedBall hx.1, rfl⟩
    have hAo : IsOpen A :=
      hAeq ▸ (hf.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_ball
    have hA1 : A = univ := IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨x₀, hx₀, rfl⟩
    have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨x, hx⟩ := exists_norm_eq E (show (0 : ℝ) ≤ |R| + 1 by positivity)
    have hxA : x ∈ A := hA1 ▸ mem_univ x
    have : ‖x‖ ≤ R := by simpa using hxA.1
    linarith [le_abs_self R]

/-- One step of Brown's lemma: an inverse set can be replaced by itself, the rest of the ball
being squeezed into a given neighbourhood of it. -/
theorem exists_squeeze_fibre (hEF : finrank ℝ E = finrank ℝ F) (hE : 1 < finrank ℝ E)
    (hf : ContinuousOn f (closedBall 0 R))
    (hY : ∀ x ∈ closedBall (0 : E) R, f x ∈ Y → x ∈ ball (0 : E) R)
    (hinj : ∀ x ∈ closedBall (0 : E) R, ∀ x' ∈ closedBall (0 : E) R, f x = f x' → f x ∉ Y →
      x = x') (ha : a ∈ Y) (hne : ∃ x ∈ closedBall (0 : E) R, f x = a)
    (hU : IsOpen U) (hUa : closedBall (0 : E) R ∩ f ⁻¹' {a} ⊆ U) :
    ∃ g : E → E, ContinuousOn g (closedBall 0 R) ∧ MapsTo g (closedBall 0 R) U ∧
      EqOn g id (closedBall 0 R ∩ f ⁻¹' {a}) ∧
      ∀ x ∈ closedBall (0 : E) R, ∀ x' ∈ closedBall (0 : E) R,
        (g x = g x' ↔ x = x' ∨ (f x = f x' ∧ f x ≠ a)) := by
  classical
  obtain ⟨x₀, hx₀, hx₀a⟩ := hne
  have hnhds := image_mem_nhds hEF hE hf hY hinj ha ⟨x₀, hx₀, hx₀a⟩ hU hUa
  obtain ⟨ε, hε, hεsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hnhds
    ((Y.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)))
  obtain ⟨h, hhc, hhinj, hhid, hhrange⟩ := exists_squeeze a (half_pos hε)
  have h2 : 2 * (ε / 2) = ε := by ring
  have hha : h a = a := hhid (mem_closedBall_self (half_pos hε).le)
  have himg : ∀ y, h y ∈ closedBall a ε := fun y => ball_subset_closedBall (h2 ▸ hhrange y)
  have hnY : ∀ y ∈ closedBall a ε, y ≠ a → y ∉ Y := fun y hy hya hyY =>
    (hεsub hy).2 (by simp [hya, hyY])
  have hpre : ∀ y ∈ closedBall a ε, ∃ z ∈ U ∩ ball (0 : E) R, f z = y := fun y hy => (hεsub hy).1
  choose! k hkm hkf using hpre
  have hkcB : ∀ y ∈ closedBall a ε, k y ∈ closedBall (0 : E) R := fun y hy =>
    ball_subset_closedBall (hkm y hy).2
  have huniq : ∀ x ∈ closedBall (0 : E) R, f x ∈ closedBall a ε → f x ≠ a → k (f x) = x :=
    fun x hx hfx hxa => hinj _ (hkcB _ hfx) x hx (hkf _ hfx)
      (by rw [hkf _ hfx]; exact hnY _ hfx hxa)
  have hhne : ∀ y, y ≠ a → h y ≠ a := fun y hy e => hy (hhinj (e.trans hha.symm))
  set g : E → E := fun x => if f x = a then x else k (h (f x)) with hg
  have hgnear : EqOn g id (closedBall 0 R ∩ f ⁻¹' closedBall a (ε / 2)) := by
    intro x hx
    by_cases hxa : f x = a
    · simp [hg, hxa]
    · simp only [hg, if_neg hxa, hhid hx.2, id]
      exact huniq x hx.1 (closedBall_subset_closedBall (half_le_self hε.le) hx.2) hxa
  refine ⟨g, ?_, ?_, fun x hx => hgnear ⟨hx.1, mem_preimage.mpr (mem_closedBall.mpr (by
    rw [show f x = a from hx.2, dist_self]; positivity))⟩, ?_⟩
  · -- the inverse is continuous on a closed shell about the value
    set W := closedBall a ε \ ball a (ε / 2) with hW
    have hWc : IsCompact W := (isCompact_closedBall a ε).diff isOpen_ball
    have hkc : ContinuousOn k W := by
      set T := closedBall (0 : E) R ∩ f ⁻¹' W with hT
      have hTc : IsCompact T := (isCompact_closedBall _ _).of_isClosed_subset
        (hf.preimage_isClosed_of_isClosed isClosed_closedBall hWc.isClosed) inter_subset_left
      have hWa : ∀ y ∈ W, y ≠ a := fun y hy e => hy.2 (e ▸ mem_ball_self (half_pos hε))
      rw [continuousOn_iff_isClosed]
      intro C hC
      refine ⟨f '' (T ∩ C), ((hTc.inter_right hC).image_of_continuousOn
        (hf.mono (inter_subset_left.trans inter_subset_left))).isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨hyC, hyW⟩
        exact ⟨⟨k y, ⟨⟨hkcB y hyW.1, by simpa [hkf y hyW.1] using hyW⟩, hyC⟩, hkf y hyW.1⟩, hyW⟩
      · rintro ⟨⟨x, ⟨hxT, hxC⟩, rfl⟩, hyW⟩
        exact ⟨by simpa [huniq x hxT.1 hyW.1 (hWa _ hyW)] using hxC, hyW⟩
    have hfar : ContinuousOn g (closedBall 0 R ∩ f ⁻¹' (ball a (ε / 2))ᶜ) := by
      refine (hkc.comp (hhc.comp_continuousOn (hf.mono inter_subset_left)) ?_).congr ?_
      · intro x hx
        refine ⟨himg _, fun hb => ?_⟩
        have hid : h (h (f x)) = h (f x) := hhid (ball_subset_closedBall hb)
        exact hx.2 (hhinj hid ▸ hb)
      · intro x hx
        have hxa : f x ≠ a := fun e => hx.2 (by simp [e, hε])
        simp [hg, hxa]
    refine ContinuousOn.mono ((continuousOn_id.congr hgnear).union_of_isClosed hfar ?_ ?_) ?_
    · exact hf.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_closedBall
    · exact hf.preimage_isClosed_of_isClosed isClosed_closedBall isOpen_ball.isClosed_compl
    · intro x hx
      by_cases hb : f x ∈ ball a (ε / 2)
      exacts [Or.inl ⟨hx, ball_subset_closedBall hb⟩, Or.inr ⟨hx, hb⟩]
  · intro x hx
    by_cases hxa : f x = a
    · simpa [hg, hxa] using hUa ⟨hx, hxa⟩
    · simpa [hg, hxa] using (hkm _ (himg (f x))).1
  · intro x hx x' hx'
    have hval : ∀ z, f z ≠ a → f (g z) = h (f z) := fun z hz => by
      simp only [hg, if_neg hz]; exact hkf _ (himg _)
    have hfix : ∀ z, f z = a → g z = z := fun z hz => by simp [hg, hz]
    constructor
    · intro he
      by_cases hxa : f x = a <;> by_cases hxa' : f x' = a
      · exact Or.inl (by rwa [hfix x hxa, hfix x' hxa'] at he)
      · exact absurd (by rw [← hval x' hxa', ← he, hfix x hxa, hxa]) (hhne _ hxa')
      · exact absurd (by rw [← hval x hxa, he, hfix x' hxa', hxa']) (hhne _ hxa)
      · exact Or.inr ⟨hhinj (by rw [← hval x hxa, he, hval x' hxa']), hxa⟩
    · rintro (rfl | ⟨he, hxa⟩)
      · rfl
      · simp [hg, he.symm ▸ hxa, he]

/-- An injective map of a closed ball into the space itself, carrying it into `U` and fixing a
compact subset of the open ball, puts a chart cell around that subset inside `U`. -/
theorem exists_cell_of_injOn {g : E → E} (hg : ContinuousOn g (closedBall 0 R))
    (hinj : InjOn g (closedBall 0 R)) (hgU : MapsTo g (closedBall 0 R) U) {A : Set E}
    (hA : IsCompact A) (hAb : A ⊆ ball 0 R) (hAne : A.Nonempty) (hfix : EqOn g id A) :
    ∃ (e : OpenPartialHomeomorph E E) (c : E) (r : ℝ), closedBall c r ⊆ e.target ∧
      A ⊆ e.symm '' ball c r ∧ e.symm '' closedBall c r ⊆ U := by
  have hopen : IsOpenMap ((ball (0 : E) R).domRestrict g) := by
    intro W hW
    rw [show (ball (0 : E) R).domRestrict g '' W = g '' (Subtype.val '' W) by
      rw [← image_comp]; rfl]
    exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl
      (isOpen_ball.isOpenMap_subtype_val W hW)
      (hg.mono (by rintro _ ⟨w, -, rfl⟩; exact ball_subset_closedBall w.2))
      (hinj.mono (by rintro _ ⟨w, -, rfl⟩; exact ball_subset_closedBall w.2))
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((hinj.mono ball_subset_closedBall).toPartialEquiv g (ball (0 : E) R))
    (hg.mono ball_subset_closedBall) hopen isOpen_ball
  obtain ⟨x₀, hx₀, hmax⟩ := hA.exists_isMaxOn hAne continuous_norm.continuousOn
  have hx₀R : ‖x₀‖ < R := by simpa using hAb hx₀
  obtain ⟨ρ, hρ, hρR⟩ := exists_between hx₀R
  refine ⟨e.symm, 0, ρ, closedBall_subset_ball hρR, fun x hx => ⟨x, ?_, hfix hx⟩, ?_⟩
  · simpa using (show ‖x‖ ≤ ‖x₀‖ from hmax hx).trans_lt hρ
  · rintro _ ⟨z, hz, rfl⟩
    exact hgU (closedBall_subset_closedBall hρR.le hz)

/-- Brown's lemma for maps into the space itself. -/
theorem isCellular_fibre_self (hE : 1 < finrank ℝ E) :
    ∀ (n : ℕ) {f : E → E} (_ : ContinuousOn f (closedBall 0 R)) {Y : Finset E} (_ : Y.card ≤ n)
      (_ : ∀ x ∈ closedBall (0 : E) R, f x ∈ Y → x ∈ ball (0 : E) R)
      (_ : ∀ x ∈ closedBall (0 : E) R, ∀ x' ∈ closedBall (0 : E) R, f x = f x' → f x ∉ Y →
        x = x') {a : E} (_ : a ∈ Y) (_ : ∃ x ∈ closedBall (0 : E) R, f x = a),
      IsCellular E (closedBall (0 : E) R ∩ f ⁻¹' {a}) := by
  classical
  intro n
  induction n with
  | zero =>
    intro f _ Y hc _ _ a ha _
    exact absurd (Finset.card_pos.mpr ⟨a, ha⟩) (by omega)
  | succ n ih =>
    intro f hf Y hc hY hinj a ha hne
    obtain ⟨x₀, hx₀, hx₀a⟩ := hne
    by_cases hone : ∀ y ∈ Y, (∃ x ∈ closedBall (0 : E) R, f x = y) → y = a
    · -- a single inverse set
      intro U hU hAU
      obtain ⟨g, hgc, hgU, hgid, hgfib⟩ :=
        exists_squeeze_fibre rfl hE hf hY hinj ha ⟨x₀, hx₀, hx₀a⟩ hU hAU
      have hginj : InjOn g (closedBall 0 R) := by
        intro x hx x' hx' he
        rcases (hgfib x hx x' hx').mp he with h | ⟨h, hxa⟩
        · exact h
        · exact hinj x hx x' hx' h fun hxY => hxa (hone _ hxY ⟨x, hx, rfl⟩)
      exact exists_cell_of_injOn hgc hginj hgU
        ((isCompact_closedBall (0 : E) R).of_isClosed_subset
          (hf.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
          inter_subset_left)
        (fun x hx => hY x hx.1 ((show f x = a from hx.2) ▸ ha)) ⟨x₀, hx₀, hx₀a⟩ hgid
    · -- squeeze at another value `b`, which lowers the number of inverse sets
      push Not at hone
      obtain ⟨b, hbY, hbne, hba⟩ := hone
      obtain ⟨g, hgc, -, -, hgfib⟩ :=
        exists_squeeze_fibre rfl hE hf hY hinj hbY hbne isOpen_univ (subset_univ _)
      set Y' := ((Y.erase b).filter fun y => ∃ x ∈ closedBall (0 : E) R, f x = y).image
        (fun y => g (invFunOn f (closedBall 0 R) y)) with hY'
      have hrep : ∀ x ∈ closedBall (0 : E) R, f x ≠ b →
          g x = g (invFunOn f (closedBall 0 R) (f x)) := fun x hx hxb =>
        (hgfib x hx _ (invFunOn_mem ⟨x, hx, rfl⟩)).mpr (Or.inr
          ⟨(invFunOn_eq (s := closedBall (0 : E) R) ⟨x, hx, rfl⟩).symm, hxb⟩)
      have hmem : ∀ x ∈ closedBall (0 : E) R, f x ∈ Y → f x ≠ b → g x ∈ Y' := fun x hx hxY hxb =>
        Finset.mem_image.mpr ⟨f x,
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxb, hxY⟩, x, hx, rfl⟩,
          (hrep x hx hxb).symm⟩
      have hc' : Y'.card ≤ n := by
        have h1 := Finset.card_image_le (s := (Y.erase b).filter fun y =>
          ∃ x ∈ closedBall (0 : E) R, f x = y) (f := fun y => g (invFunOn f (closedBall 0 R) y))
        have h2 := Finset.card_filter_le (Y.erase b) fun y => ∃ x ∈ closedBall (0 : E) R, f x = y
        have h3 := Finset.card_erase_of_mem hbY
        rw [hY']
        omega
      have hY'ball : ∀ x ∈ closedBall (0 : E) R, g x ∈ Y' → x ∈ ball (0 : E) R := by
        intro x hx hgx
        obtain ⟨y, hy, hgy⟩ := Finset.mem_image.mp hgx
        obtain ⟨hyY, hyne⟩ := Finset.mem_filter.mp hy
        obtain ⟨hm, hv⟩ := invFunOn_pos hyne
        refine hY x hx ?_
        rcases (hgfib x hx _ hm).mp hgy.symm with h | ⟨h, -⟩
        · rw [h, hv]; exact Finset.mem_of_mem_erase hyY
        · rw [h, hv]; exact Finset.mem_of_mem_erase hyY
      have hinj' : ∀ x ∈ closedBall (0 : E) R, ∀ x' ∈ closedBall (0 : E) R, g x = g x' →
          g x ∉ Y' → x = x' := by
        intro x hx x' hx' he hnot
        rcases (hgfib x hx x' hx').mp he with h | ⟨h, hxb⟩
        · exact h
        · exact hinj x hx x' hx' h fun hxY => hnot (hmem x hx hxY hxb)
      have hxb : f x₀ ≠ b := hx₀a ▸ hba.symm
      have key := ih hgc hc' hY'ball hinj' (hmem x₀ hx₀ (hx₀a ▸ ha) hxb) ⟨x₀, hx₀, rfl⟩
      convert key using 1
      ext x
      refine and_congr_right fun hx => ?_
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hxa
        exact (hgfib x hx x₀ hx₀).mpr (Or.inr ⟨hxa.trans hx₀a.symm, hxa ▸ hba.symm⟩)
      · intro he
        rcases (hgfib x hx x₀ hx₀).mp he with h | ⟨h, -⟩
        · rw [h, hx₀a]
        · rw [h, hx₀a]

/-- **Brown's lemma.** If a map of a closed ball into a space of the same dimension, at least two,
is injective apart from finitely many values which are not taken on the bounding sphere, then the
inverse set of each of these values is cellular. -/
theorem isCellular_fibre (hEF : finrank ℝ E = finrank ℝ F) (hE : 1 < finrank ℝ E)
    (hf : ContinuousOn f (closedBall 0 R))
    (hY : ∀ x ∈ closedBall (0 : E) R, f x ∈ Y → x ∈ ball (0 : E) R)
    (hinj : ∀ x ∈ closedBall (0 : E) R, ∀ x' ∈ closedBall (0 : E) R, f x = f x' → f x ∉ Y →
      x = x') (ha : a ∈ Y) (hne : ∃ x ∈ closedBall (0 : E) R, f x = a) :
    IsCellular E (closedBall (0 : E) R ∩ f ⁻¹' {a}) := by
  classical
  let L : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hEF.symm
  have hmem : ∀ x, L (f x) ∈ Y.image L ↔ f x ∈ Y := fun x => by simp
  have key := isCellular_fibre_self hE _ (L.continuous.comp_continuousOn hf)
    (Y := Y.image L) le_rfl (fun x hx h => hY x hx ((hmem x).mp h))
    (fun x hx x' hx' h h' => hinj x hx x' hx' (L.injective h) fun hh => h' ((hmem x).mpr hh))
    (a := L a) (by simpa using ha) (hne.imp fun x hx => ⟨hx.1, congrArg L hx.2⟩)
  convert key using 1
  ext x
  simp

end DecompositionSpace
