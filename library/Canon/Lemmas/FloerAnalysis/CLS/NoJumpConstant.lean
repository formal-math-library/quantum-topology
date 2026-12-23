/-
A function on the regions of two crossing families of curves that never jumps is constant.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.CLS.Straightening

/-!
# Functions without jumps

Let two families of closed curves cross on a connected surface, and let a function be locally
constant off the curves.  If it has jump zero across every curve off the other family then it
has one value off all curves: near a point of one family it takes the same value on both sides,
and near a crossing the four quarters are joined across the four half axes.  So two domains with
the same jumps differ by a constant.

## Main result

* `FloerAnalysis.eq_of_forall_hasJump_zero`.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Complex
open scoped Manifold Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- Near `x` the function takes the value `c` off the curves, and such points exist arbitrarily
near `x`. -/
def HasValueNear (a b : Fin d → Circle → S) (f : S → ℤ) (x : S) (c : ℤ) : Prop :=
  (∀ᶠ z in 𝓝 x, z ∈ offCurves (range ∘ a) (range ∘ b) → f z = c) ∧
    x ∈ closure (offCurves (range ∘ a) (range ∘ b))

variable {a b : Fin d → Circle → S} {f : S → ℤ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The complement of the two families does not depend on their order. -/
theorem offCurves_swap :
    offCurves (range ∘ b) (range ∘ a) = offCurves (range ∘ a) (range ∘ b) := by
  simp only [offCurves, union_comm]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A function locally constant at the points off the curves is constant on the image of a
preconnected set that avoids them. -/
theorem eq_of_isPreconnected (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b),
    ∀ᶠ z in 𝓝 p, f z = f p) {A : Set ℂ} (hA : IsPreconnected A) {g : ℂ → S}
    (hg : ContinuousOn g A) (hgA : MapsTo g A (offCurves (range ∘ a) (range ∘ b)))
    {w w' : ℂ} (hw : w ∈ A) (hw' : w' ∈ A) : f (g w) = f (g w') := by
  have hfc : ContinuousOn f (offCurves (range ∘ a) (range ∘ b)) := fun p hp =>
    (tendsto_nhds_of_eventually_eq (hf p hp)).mono_left nhdsWithin_le_nhds
  exact hA.constant (hfc.comp hg hgA) hw hw'

/-- The value near a point of the first family off the second. -/
theorem exists_hasValueNear_of_mem_lower (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    (i : Fin d) (θ : ℝ) (hx : ∀ j, a i (Circle.exp θ) ∉ range (b j))
    (h0 : HasJump f (a i) θ 0) :
    ∃ c, HasValueNear a b f (a i (Circle.exp θ)) c := by
  classical
  set x := a i (Circle.exp θ) with hxdef
  set O : Set S := (⋃ j, range (b j)) ∪ ⋃ k : {k : Fin d // k ≠ i}, range (a k) with hO
  have hOc : IsClosed O := (isClosed_iUnion_of_finite hb.isClosed_range).union
    (isClosed_iUnion_of_finite fun k => ha.isClosed_range _)
  have hxO : x ∉ O := by
    rintro (h | h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h; exact hx j hj
    · obtain ⟨⟨k, hk⟩, hkx⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (ha.disjoint hk) hkx ⟨_, rfl⟩
  obtain ⟨r, Ψ, hr, -, hΨ, hsub, hcurve, haxis⟩ := exists_straightening_arc one_ne_zero ha
    ha.contMDiff i θ (hOc.isOpen_compl.mem_nhds hxO)
  have hoff : ∀ z ∈ Ψ.source, z ∈ offCurves (range ∘ a) (range ∘ b) ↔ (Ψ z).im ≠ 0 := by
    intro z hz
    rw [Ne, ← haxis z hz, offCurves, mem_compl_iff, mem_union, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hsub hz (Or.inl h')⟩⟩
  have hrange : ∀ z ∈ Ψ.source, z ∈ range (a i) ↔ (Ψ z).im = 0 := by
    intro z hz
    rw [← haxis z hz]
    refine ⟨fun h => mem_iUnion.2 ⟨i, h⟩, fun h => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    by_cases hki : k = i
    · exact hki ▸ hk
    · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)) (hsub hz)
  have hsrc : Ψ.source ∈ 𝓝 x := Ψ.open_source.mem_nhds hΨ.mem_source
  have hside : ∀ s : ℝ, IsPreconnected (ball (0 : ℂ) 1 ∩ {z | 0 < s * z.im}) := fun s =>
    ((convex_ball 0 1).inter
      (convex_halfSpace_gt (s • imCLM).toLinearMap.isLinear 0)).isPreconnected
  have hmaps : ∀ s : ℝ, MapsTo Ψ.symm (ball (0 : ℂ) 1 ∩ {z | 0 < s * z.im})
      (offCurves (range ∘ a) (range ∘ b)) := by
    intro s z hz
    have hzt : z ∈ Ψ.target := hΨ.target_eq ▸ hz.1
    rw [hoff _ (Ψ.map_target hzt), Ψ.right_inv hzt]
    intro h
    have := hz.2
    simp [h] at this
  have hval : ∀ s : ℝ, ∀ z ∈ ball (0 : ℂ) 1 ∩ {z | 0 < s * z.im},
      ∀ z' ∈ ball (0 : ℂ) 1 ∩ {z | 0 < s * z.im}, f (Ψ.symm z) = f (Ψ.symm z') :=
    fun s z hz z' hz' => eq_of_isPreconnected hf (hside s)
      (Ψ.continuousOn_symm.mono (inter_subset_left.trans hΨ.target_eq.symm.subset)) (hmaps s) hz hz'
  -- the crossing path
  set σ : ℝ → S := fun ε => Ψ.symm (ε * I) with hσ
  have h0t : (0 : ℂ) ∈ Ψ.target := by simp [hΨ.target_eq]
  have hσ0 : σ 0 = x := by
    simp only [σ, Complex.ofReal_zero, zero_mul]
    rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have hσc : ContinuousAt σ 0 := by
    refine ContinuousAt.comp (g := Ψ.symm) ?_ (by fun_prop)
    simpa using Ψ.continuousAt_symm h0t
  set φ := chartAt ℂ x with hφ
  set D := fderiv ℝ (φ ∘ Ψ.symm) 0 with hD
  have hdiff : HasFDerivAt (φ ∘ Ψ.symm) D 0 :=
    ((hΨ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      (ball_mem_nhds (0 : ℂ) one_pos)).hasFDerivAt
  have hw : HasDerivAt (fun ε => φ (σ ε)) (D I) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => (ε : ℂ) * I) I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hdiff) h1
  have hD1 : D 1 = (r : ℂ) * velocity (a i) (Circle.exp θ) := by
    have h1 : HasDerivAt (fun u : ℝ => φ (Ψ.symm u)) (D 1) 0 := by
      have h2 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hdiff) h2
    refine h1.unique ((hasDerivAt_curve (ha.contMDiff i) θ r).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with u hu
    simp only [Function.comp_apply, hφ, hxdef, hcurve u (abs_lt.2 hu)]
  have hne : (conj (coordVelocity (a i) x (Circle.exp θ)) * D I).im ≠ 0 := by
    have hcv : coordVelocity (a i) x (Circle.exp θ) = velocity (a i) (Circle.exp θ) :=
      tangentCoordChange_self (mem_extChartAt_source x)
    have hdet := hΨ.det_pos 0 (mem_ball_self one_pos)
    have heq : D = reCLM.smulRight (D 1) + imCLM.smulRight (D I) := by
      ext z
      conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • I by simp [Complex.re_add_im]]
      rw [map_add, map_smul, map_smul]
      simp
    rw [← hφ, ← hD, heq, det_reCLM_smulRight_add, hD1, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.im_ofReal_mul] at hdet
    rw [hcv]
    exact fun h => by simp [h] at hdet
  have hloc : ∀ᶠ y in 𝓝 x, y ∉ range (a i) → ∀ᶠ z in 𝓝 y, f z = f y := by
    filter_upwards [hsrc] with y hy hyr
    exact hf y ((hoff y hy).2 fun h => hyr ((hrange y hy).2 h))
  obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (ha.injective i) (ha.contMDiff i)
    (ha.velocity_ne_zero i) (x₀ := x) (θ := θ) (mem_chart_source ℂ x) (f := f) hloc
  obtain ⟨hJ, hpath⟩ := hn.self_of_nhds
  obtain rfl : n = 0 := hJ.unique h0
  obtain ⟨hpos, hneg⟩ := hpath σ hσ0 hσc (D I) hw
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (σ ε) = f (σ (-ε)) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hneg h).mono fun ε he => by omega
    · exact (hpos h).mono fun ε he => by omega
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ε, hε, hεeq⟩ := (hsmall.and heq).exists
  have hup : ∀ ε ∈ Ioo (0 : ℝ) 1, ((ε : ℂ) * I ∈ ball (0 : ℂ) 1 ∩ {z | 0 < (1 : ℝ) * z.im}) ∧
      (((-ε : ℝ) : ℂ) * I ∈ ball (0 : ℂ) 1 ∩ {z | 0 < (-1 : ℝ) * z.im}) := fun ε hε =>
    ⟨⟨by simpa [abs_of_pos hε.1] using hε.2, by simpa using hε.1⟩,
      ⟨by simpa [abs_of_pos hε.1] using hε.2, by simpa using hε.1⟩⟩
  refine ⟨f (σ ε), ?_, ?_⟩
  · filter_upwards [hsrc] with z hz hzo
    have hzne := (hoff z hz).1 hzo
    have hzt : Ψ z ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hz
    conv_lhs => rw [← Ψ.left_inv hz]
    rcases lt_or_gt_of_ne hzne with h | h
    · rw [hεeq]
      exact hval (-1) _ ⟨hzt, by simpa using h⟩ _ (hup ε hε).2
    · exact hval 1 _ ⟨hzt, by simpa using h⟩ _ (hup ε hε).1
  · refine mem_closure_of_tendsto (f := σ) (b := 𝓝[>] (0 : ℝ))
      ((hσ0 ▸ hσc.tendsto).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hsmall] with ε hε
    exact hmaps 1 (hup ε hε).1

/-- The value near every point, for two crossing families. -/
theorem exists_hasValueNear (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    (h0a : ∀ i θ, (∀ j, a i (Circle.exp θ) ∉ range (b j)) → HasJump f (a i) θ 0)
    (h0b : ∀ j θ, (∀ i, b j (Circle.exp θ) ∉ range (a i)) → HasJump f (b j) θ 0) (x : S) :
    ∃ c, HasValueNear a b f x c := by
  have hedge : ∀ y, y ∉ offCurves (range ∘ a) (range ∘ b) →
      ¬ (y ∈ (⋃ i, range (a i)) ∧ y ∈ ⋃ j, range (b j)) →
      ∃ c, HasValueNear a b f y c := by
    intro y hy hnot
    rcases not_not.1 hy with h | h
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
      have hoffb : ∀ j, a i (Circle.exp θ) ∉ range (b j) :=
        fun j hj => hnot ⟨h, mem_iUnion.2 ⟨j, hj⟩⟩
      exact exists_hasValueNear_of_mem_lower ha hb hf i θ hoffb (h0a i θ hoffb)
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 h
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
      have hoffa : ∀ i, b j (Circle.exp θ) ∉ range (a i) :=
        fun i hi => hnot ⟨mem_iUnion.2 ⟨i, hi⟩, h⟩
      have hf' : ∀ p ∈ offCurves (range ∘ b) (range ∘ a), ∀ᶠ z in 𝓝 p, f z = f p := by
        rwa [offCurves_swap]
      obtain ⟨c, hc, hcl⟩ :=
        exists_hasValueNear_of_mem_lower hb ha hf' j θ hoffa (h0b j θ hoffa)
      rw [offCurves_swap] at hc hcl
      exact ⟨c, hc, hcl⟩
  by_cases hxo : x ∈ offCurves (range ∘ a) (range ∘ b)
  · exact ⟨f x, (hf x hxo).mono fun z hz _ => hz, subset_closure hxo⟩
  by_cases hxab : x ∈ (⋃ i, range (a i)) ∧ x ∈ ⋃ j, range (b j)
  swap
  · exact hedge x hxo hxab
  obtain ⟨⟨i, s, rfl⟩, hxb⟩ := And.intro (mem_iUnion.1 hxab.1) hxab.2
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hxb
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  obtain ⟨r, τ, Ψ, -, -, -, -, hΨ, -, -, -, haxis⟩ := exists_straightening_crossing one_ne_zero
    ha hb hab ha.contMDiff hb.contMDiff ht.symm univ_mem
  set Q : ℝ → ℝ → Set ℂ := fun s t => ball (0 : ℂ) 1 ∩ {z | 0 < s * z.re} ∩ {z | 0 < t * z.im}
  have hQ : ∀ s t, IsPreconnected (Q s t) := fun s t =>
    (((convex_ball 0 1).inter (convex_halfSpace_gt (s • reCLM).toLinearMap.isLinear 0)).inter
      (convex_halfSpace_gt (t • imCLM).toLinearMap.isLinear 0)).isPreconnected
  have hQsub : ∀ s t, Q s t ⊆ Ψ.target := fun s t z hz => hΨ.target_eq ▸ hz.1.1
  have hoff : ∀ z ∈ Ψ.source,
      z ∈ offCurves (range ∘ a) (range ∘ b) ↔ (Ψ z).im ≠ 0 ∧ (Ψ z).re ≠ 0 := by
    intro z hz
    rw [Ne, Ne, ← (haxis z hz).1, ← (haxis z hz).2, offCurves, mem_compl_iff, mem_union, not_or]
    rfl
  have hmaps : ∀ s t, MapsTo Ψ.symm (Q s t) (offCurves (range ∘ a) (range ∘ b)) := by
    intro s t z hz
    rw [hoff _ (Ψ.map_target (hQsub s t hz)), Ψ.right_inv (hQsub s t hz)]
    exact ⟨fun h => lt_irrefl (0 : ℝ) (by simpa [h] using hz.2),
      fun h => lt_irrefl (0 : ℝ) (by simpa [h] using hz.1.2)⟩
  have hval : ∀ s t, ∀ z ∈ Q s t, ∀ z' ∈ Q s t, f (Ψ.symm z) = f (Ψ.symm z') :=
    fun s t z hz z' hz' => eq_of_isPreconnected hf (hQ s t)
      (Ψ.continuousOn_symm.mono (hQsub s t)) (hmaps s t) hz hz'
  set m : ℝ → ℝ → ℂ := fun s t => (s / 2 : ℝ) + (t / 2 : ℝ) * I with hm
  have hmQ : ∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → m s t ∈ Q s t := by
    intro s t hs ht'
    have h1 : ‖m s t‖ < 1 := by
      rw [Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply]
      rcases hs with rfl | rfl <;> rcases ht' with rfl | rfl <;> norm_num [hm]
    refine ⟨⟨mem_ball_zero_iff.2 h1, ?_⟩, ?_⟩
    · rcases hs with rfl | rfl <;> norm_num [hm]
    · rcases ht' with rfl | rfl <;> norm_num [hm]
  -- two quarters next to a half axis have one value
  have hadj : ∀ e : ℂ, ‖e‖ < 1 → (e.re = 0 ∨ e.im = 0) → e ≠ 0 → ∀ w : ℂ,
      ∀ s t s' t' : ℝ,
      (∀ᶠ ε : ℝ in 𝓝[>] 0, e + (ε : ℂ) * w ∈ Q s t) →
      (∀ᶠ ε : ℝ in 𝓝[>] 0, e - (ε : ℂ) * w ∈ Q s' t') →
      (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) →
      f (Ψ.symm (m s t)) = f (Ψ.symm (m s' t')) := by
    intro e he haxe he0 w s t s' t' hp hn hs ht' hs' ht''
    have het : e ∈ Ψ.target := hΨ.target_eq ▸ mem_ball_zero_iff.2 he
    have hz : Ψ.symm e ∈ Ψ.source := Ψ.map_target het
    have hnoff : Ψ.symm e ∉ offCurves (range ∘ a) (range ∘ b) := fun h => by
      rw [hoff _ hz, Ψ.right_inv het] at h
      exact haxe.elim h.2 h.1
    have hnboth : ¬ (Ψ.symm e ∈ (⋃ i, range (a i)) ∧ Ψ.symm e ∈ ⋃ j, range (b j)) := fun h => by
      rw [(haxis _ hz).1, (haxis _ hz).2, Ψ.right_inv het] at h
      exact he0 (Complex.ext h.2 h.1)
    obtain ⟨c, hc, -⟩ := hedge _ hnoff hnboth
    have key : ∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → ∀ g : ℝ → ℂ,
        Tendsto g (𝓝[>] 0) (𝓝 e) → (∀ᶠ ε in 𝓝[>] 0, g ε ∈ Q s t) →
        f (Ψ.symm (m s t)) = c := by
      intro s t hs ht g hg hgQ
      have hev := ((Ψ.continuousAt_symm het).tendsto.comp hg).eventually hc
      obtain ⟨ε, hε, hεQ⟩ := (hev.and hgQ).exists
      rw [hval s t _ (hmQ s t hs ht) _ hεQ]
      exact hε (hmaps s t hεQ)
    have ht1 : ∀ w : ℂ, Tendsto (fun ε : ℝ => e + (ε : ℂ) * w) (𝓝[>] 0) (𝓝 e) := fun w => by
      have : Continuous fun ε : ℝ => e + (ε : ℂ) * w := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [key s t hs ht' _ (ht1 w) hp, key s' t' hs' ht'' _ (ht1 (-w))
      (hn.mono fun ε h => by simpa [sub_eq_add_neg] using h)]
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  have hnorm : ∀ u v : ℝ, u * u + v * v < 1 → (u : ℂ) + v * I ∈ ball (0 : ℂ) 1 := fun u v h => by
    rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply]
    simpa using h
  have hre : ∀ s : ℝ, (s = 1 ∨ s = -1) → f (Ψ.symm (m s 1)) = f (Ψ.symm (m s (-1))) := by
    intro s hs
    refine hadj (s / 2 : ℝ) (by rcases hs with rfl | rfl <;> norm_num) (Or.inr (ofReal_im _))
      (by rcases hs with rfl | rfl <;> norm_num) I s 1 s (-1) ?_ ?_ hs (Or.inl rfl) hs (Or.inr rfl)
    all_goals
      filter_upwards [hsmall] with ε hε
      refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact hnorm _ _ (by rcases hs with rfl | rfl <;> nlinarith [hε.1, hε.2])
    · rcases hs with rfl | rfl <;> norm_num
    · simpa using hε.1
    · rw [sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg]
      exact hnorm _ _ (by rcases hs with rfl | rfl <;> nlinarith [hε.1, hε.2])
    · rcases hs with rfl | rfl <;> norm_num
    · simpa using hε.1
  have him : ∀ t : ℝ, (t = 1 ∨ t = -1) → f (Ψ.symm (m 1 t)) = f (Ψ.symm (m (-1) t)) := by
    intro t ht'
    refine hadj ((t / 2 : ℝ) * I) (by rcases ht' with rfl | rfl <;> norm_num) (Or.inl (by simp))
      (by rcases ht' with rfl | rfl <;> norm_num) 1 1 t (-1) t ?_ ?_ (Or.inl rfl) ht' (Or.inr rfl)
      ht'
    all_goals
      filter_upwards [hsmall] with ε hε
      refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mul_one, add_comm]
      exact hnorm _ _ (by rcases ht' with rfl | rfl <;> nlinarith [hε.1, hε.2])
    · simpa using hε.1
    · rcases ht' with rfl | rfl <;> norm_num
    · rw [mul_one, sub_eq_add_neg, add_comm, ← Complex.ofReal_neg]
      exact hnorm _ _ (by rcases ht' with rfl | rfl <;> nlinarith [hε.1, hε.2])
    · simpa using hε.1
    · rcases ht' with rfl | rfl <;> norm_num
  have hallQ : ∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      f (Ψ.symm (m s t)) = f (Ψ.symm (m 1 1)) := by
    rintro s t (rfl | rfl) (rfl | rfl)
    · rfl
    · exact (hre 1 (Or.inl rfl)).symm
    · exact (him 1 (Or.inl rfl)).symm
    · exact ((him (-1) (Or.inr rfl)).symm.trans (hre 1 (Or.inl rfl)).symm)
  refine ⟨f (Ψ.symm (m 1 1)), ?_, ?_⟩
  · filter_upwards [Ψ.open_source.mem_nhds hΨ.mem_source] with z hz hzo
    obtain ⟨hi, hr⟩ := (hoff z hz).1 hzo
    have hzt : Ψ z ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hz
    have hsign : ∀ u : ℝ, u ≠ 0 → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * u := fun u hu => by
      rcases lt_or_gt_of_ne hu with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    obtain ⟨s, hs, hsr⟩ := hsign _ hr
    obtain ⟨t, ht', hti⟩ := hsign _ hi
    conv_lhs => rw [← Ψ.left_inv hz]
    rw [hval s t _ ⟨⟨hzt, hsr⟩, hti⟩ _ (hmQ s t hs ht'), hallQ s t hs ht']
  · refine mem_closure_of_tendsto
      (f := fun ε : ℝ => Ψ.symm ((ε : ℂ) + ε * I)) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have h0t : (0 : ℂ) ∈ Ψ.target := by simp [hΨ.target_eq]
      have hcont : Continuous fun ε : ℝ => (ε : ℂ) + ε * I := by fun_prop
      have h1 := (Ψ.continuousAt_symm h0t).tendsto.comp
        ((hcont.tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      rwa [show Ψ.symm 0 = a i (Circle.exp θ) by
        rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]] at h1
    · filter_upwards [hsmall] with ε hε
      exact hmaps 1 1 ⟨⟨hnorm _ _ (by nlinarith [hε.1, hε.2]), by simpa using hε.1⟩,
        by simpa using hε.1⟩

/-- On a connected surface a function locally constant off two crossing families of curves and
without jumps across them takes one value off the curves. -/
theorem eq_of_forall_hasJump_zero [PreconnectedSpace S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    (h0a : ∀ i θ, (∀ j, a i (Circle.exp θ) ∉ range (b j)) → HasJump f (a i) θ 0)
    (h0b : ∀ j θ, (∀ i, b j (Circle.exp θ) ∉ range (a i)) → HasJump f (b j) θ 0)
    {p q : S} (hp : p ∈ offCurves (range ∘ a) (range ∘ b))
    (hq : q ∈ offCurves (range ∘ a) (range ∘ b)) : f p = f q := by
  choose c hc using exists_hasValueNear ha hb hab hf h0a h0b
  have hlc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(hc x).1.eventually_nhds] with y hy
    obtain ⟨z, hz, hzo⟩ := mem_closure_iff_nhds.1 (hc y).2 _ (inter_mem hy (hc y).1)
    exact (hz.2 hzo).symm.trans (hz.1 hzo)
  have hval : ∀ z ∈ offCurves (range ∘ a) (range ∘ b), c z = f z := fun z hz =>
    ((hc z).1.self_of_nhds hz).symm
  rw [← hval p hp, ← hval q hq]
  exact hlc.apply_eq_of_preconnectedSpace p q

end FloerAnalysis
