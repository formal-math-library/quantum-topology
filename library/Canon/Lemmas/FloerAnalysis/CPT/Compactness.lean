/-
Compactness of strips of bounded energy up to breaking.
-/
import Canon.Lemmas.FloerAnalysis.CPT.BoundedStrip
import Canon.Lemmas.FloerAnalysis.CPT.LimitEnds
import Canon.Lemmas.FloerAnalysis.CPT.Rigidity

/-!
# Compactness of strips up to breaking

Let `J n → J'` be structures depending on `s` only on a compact strip target.  Solutions on the
whole strip for `J n` with one bound on the Dirichlet integral, one bound on each derivative and
ends at common points of the two boundary sets have a subsequence that converges to a chain of
non-constant bounded strips for `J'` through common points.  No bubble forms, as the derivatives
are bounded; no energy is lost at the common points, as tamed corners are rigid.

## Main results

* `FloerAnalysis.IsBoundedStrip.exists_ends`: a bounded strip has uniform ends at common points.
* `FloerAnalysis.exists_trap_radius`: bounded strips near a common point are constant.
* `FloerAnalysis.exists_quantum_isBoundedStrip`: the energy quantum.
* `FloerAnalysis.exists_subseq_isChainLimit`: **compactness up to breaking**.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {T₀ T₁ : Set X} {e : X → W}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {A : ℝ} {C : ℕ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The possible ends: the images of the common points of the two boundary sets. -/
theorem IsStripTarget.image_inter (T : IsStripTarget (E := E) T₀ T₁ e) :
    e '' T₀ ∩ e '' T₁ = e '' (T₀ ∩ T₁) :=
  (Set.image_inter T.isClosedEmbedding.injective).symm

omit [FiniteDimensional ℝ E] in
/-- A bounded strip has uniform ends at common points of the two boundary sets. -/
theorem IsBoundedStrip.exists_ends [CompactSpace X] (T : IsStripTarget (E := E) T₀ T₁ e)
    {v : ℝ × ℝ → X} (h : IsBoundedStrip T₀ T₁ e J A C v) :
    ∃ x ∈ T₀ ∩ T₁, ∃ y ∈ T₀ ∩ T₁,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v z)) (e x) < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v z)) (e y) < ε := by
  obtain ⟨q, hq, q', hq', h1, h2⟩ := exists_ends_of_dirichletIntegral_ne_top
    (T.isClosed_zero.isCompact.image T.isClosedEmbedding.continuous)
    (T.isClosed_one.isCompact.image T.isClosedEmbedding.continuous)
    (by rw [T.image_inter]; exact T.finite_inter.image e)
    ((h.contDiffOn T.contMDiff).of_le (WithTop.coe_le_coe.2 le_top)) (h.deriv_le 2)
    (fun t => mem_image_of_mem _ (h.solution.edge_zero t (mem_univ _)))
    (fun t => mem_image_of_mem _ (h.solution.edge_one t (mem_univ _)))
    (h.dirichlet_le.trans_lt ENNReal.ofReal_lt_top).ne
  rw [T.image_inter] at hq hq'
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨y, hy, rfl⟩ := hq'
  exact ⟨x, hx, y, hy, h1, h2⟩

/-- The common points have a radius below which they are separated and within which bounded
strips are constant. -/
theorem exists_trap_radius [CompactSpace X] (T : IsStripTarget (E := E) T₀ T₁ e)
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x), J s x (J s x a) = -a)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) z => J z.1) x) :
    ∃ ρ > 0, (∀ q ∈ e '' (T₀ ∩ T₁), ∀ q' ∈ e '' (T₀ ∩ T₁), dist q q' ≤ 2 * ρ → q = q') ∧
      ∀ A C v, IsBoundedStrip T₀ T₁ e J A C v → ∀ x ∈ T₀ ∩ T₁,
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist (e (v z)) (e x) ≤ ρ) →
          ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z = x := by
  classical
  choose! r hr hrigid using fun x hx => (hcorner x hx).exists_rigid_radius T
    (fun _ z hz => hsq z.1 hz.1)
  obtain ⟨r₀, hr₀, hmin⟩ : ∃ r₀ > 0, ∀ x ∈ T₀ ∩ T₁, r₀ ≤ r x := by
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ T₀ ∩ T₁, t ≤ r x :=
      T.finite_inter.eventually_all.2 fun x hx =>
        (Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (hr x hx))).mono
          fun _ => le_of_lt
    obtain ⟨t, ht, ht'⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨t, ht', ht⟩
  obtain ⟨ρ, hρ, hρr, hsep⟩ := exists_separation (T.finite_inter.image e) hr₀
  refine ⟨ρ, hρ, hsep, fun A C v hv x hx hball => ?_⟩
  obtain ⟨a, ha, b, hb, hbot, htop⟩ := hv.exists_ends T
  -- both ends are the centre
  have hend : ∀ a ∈ T₀ ∩ T₁, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      dist (e (v z)) (e a) < ρ → e a = e x := fun a ha z hz hza =>
    hsep _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hx)
      (by linarith [dist_triangle_left (e a) (e x) (e (v z)), hball z hz])
  have hax : e a = e x := by
    obtain ⟨R, hR⟩ := hbot ρ hρ
    exact hend a ha ((0 : ℝ), -R) ⟨by simp, mem_univ _⟩ (hR _ ⟨by simp, mem_Iic.2 le_rfl⟩)
  have hbx : e b = e x := by
    obtain ⟨R, hR⟩ := htop ρ hρ
    exact hend b hb ((0 : ℝ), R) ⟨by simp, mem_univ _⟩ (hR _ ⟨by simp, mem_Ici.2 le_rfl⟩)
  refine hrigid x hx () v hv.solution ⟨C 1, fun z hz => hv.norm_fderivWithin_le hz⟩
    (fun z hz => (hball z hz).trans (hρr.trans (hmin x hx))) fun ε hε => ?_
  obtain ⟨R, hR⟩ := hbot ε hε
  obtain ⟨R', hR'⟩ := htop ε hε
  refine ⟨max R R', fun z hz hzR => ?_⟩
  rcases le_total 0 z.2 with h0 | h0
  · rw [abs_of_nonneg h0] at hzR
    exact hbx ▸ hR' z ⟨hz.1, (le_max_right R R').trans hzR⟩
  · rw [abs_of_nonpos h0] at hzR
    exact hax ▸ hR z ⟨hz.1, show z.2 ≤ -R by linarith [le_max_left R R']⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The limit of a sequence of structures, continuous in the point in the sense of the limit, is
the limit of the constant sequence. -/
theorem tendsto_chartCoeff_const {φ : OpenPartialHomeomorph X E}
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {z : ℝ × ℝ}
    (h : ∀ y ∈ φ.target, Tendsto (fun p : ℕ × E => chartCoeff φ (J p.1) (z, p.2))
      (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff φ J' (z, y)))) {y : E} (hy : y ∈ φ.target) :
    Tendsto (fun p : ℕ × E => chartCoeff φ J' (z, p.2)) (atTop ×ˢ 𝓝 y)
      (𝓝 (chartCoeff φ J' (z, y))) := by
  refine Tendsto.comp (g := fun y' => chartCoeff φ J' (z, y')) (Metric.tendsto_nhds.2 ?_)
    tendsto_snd
  intro ε hε
  obtain ⟨pa, hpa, pb, hpb, hab⟩ :=
    eventually_prod_iff.1 (Metric.tendsto_nhds.1 (h y hy) (ε / 2) (half_pos hε))
  filter_upwards [hpb, φ.open_target.mem_nhds hy] with y' hy' hyt
  have hlim := ((h y' hyt).comp ((tendsto_id).prodMk (tendsto_const_nhds (x := y')))).dist
    (tendsto_const_nhds (x := chartCoeff φ J' (z, y)))
  exact lt_of_le_of_lt (le_of_tendsto hlim (hpa.mono fun n hn => (hab hn hy').le))
    (half_lt_self hε)

variable [FiniteDimensional ℝ W]

/-- **The energy quantum** of bounded strips. -/
theorem exists_quantum_isBoundedStrip [CompactSpace X] (T : IsStripTarget (E := E) T₀ T₁ e)
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x), J s x (J s x a) = -a)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) z => J z.1) x)
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => J z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => J z.1) (z, y))))
    (A : ℝ) (C : ℕ → ℝ) :
    ∃ ħ > 0, ∀ v, IsBoundedStrip T₀ T₁ e J A C v → ∀ x ∈ T₀ ∩ T₁,
      (∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ≠ x) →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v z)) (e x) < ε) →
        ENNReal.ofReal ħ < dirichletIntegral (e ∘ v) univ := by
  obtain ⟨ρ, hρ, hsep, htrap⟩ := exists_trap_radius T hsq hcorner
  obtain ⟨ħ, hħ, hq⟩ := exists_dirichletIntegral_quantum (A := A)
    (N := (e ∘ ·) '' {v | IsBoundedStrip T₀ T₁ e J A C v}) (Q := e '' (T₀ ∩ T₁)) hρ hsep
    (by
      rintro _ ⟨v, hv, rfl⟩
      exact (hv.contDiffOn T.contMDiff).of_le (WithTop.coe_le_coe.2 le_top))
    (fun w τ hw _ => by
      choose v hv hvw using hw
      obtain ⟨ψ, w', hψ, hw', hconv, hder⟩ :=
        IsBoundedStrip.exists_subseq T (J := fun _ => J) hJ hv τ
      obtain rfl : w = fun n => e ∘ v n := funext fun n => (hvw n).symm
      exact ⟨ψ, e ∘ w', mem_image_of_mem _ hw', hψ, hconv, hder⟩)
    (by
      rintro _ ⟨v, hv, rfl⟩ _
      obtain ⟨x, hx, y, hy, h1, h2⟩ := hv.exists_ends T
      exact ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, h1, h2⟩)
    (by
      rintro _ ⟨v, hv, rfl⟩ _ _ ⟨x, hx, rfl⟩ hball z hz
      exact congrArg e (htrap A C v hv x hx hball z hz))
  refine ⟨ħ, hħ, fun v hv x hx ⟨z, hz, hne⟩ hbot => ?_⟩
  exact hq _ (mem_image_of_mem _ hv) hv.dirichlet_le _ (mem_image_of_mem _ hx)
    ⟨z, hz, fun he => hne (T.isClosedEmbedding.injective he)⟩ hbot

/-- **Compactness up to breaking.**  Bounded strips for structures converging to `J'`, with ends
at common points, have a subsequence that converges to a chain of non-constant bounded strips for
`J'` through common points, from the negative to the positive end of the subsequence. -/
theorem exists_subseq_isChainLimit [CompactSpace X] (T : IsStripTarget (E := E) T₀ T₁ e)
    {J : ℕ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => J p.1 z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => J' z.1) (z, y))))
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x), J' s x (J' s x a) = -a)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) z => J' z.1) x)
    (hA0 : 0 ≤ A) {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsBoundedStrip T₀ T₁ e (J n) A C (v n))
    {x y : ℕ → X} (hx : ∀ n, x n ∈ T₀ ∩ T₁) (hy : ∀ n, y n ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (v n z)) (e (x n)) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (e (v n z)) (e (y n)) < ε) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (p : Fin (m + 1) → X) (w : Fin m → ℝ × ℝ → X) (c : ℕ → Fin m → ℝ),
      StrictMono ψ ∧ IsChainLimit (fun n => e ∘ v (ψ n)) m (e ∘ p) (fun i => e ∘ w i) c ∧
      (∀ j, p j ∈ T₀ ∩ T₁) ∧ (∀ n, p 0 = x (ψ n)) ∧ (∀ n, p (Fin.last m) = y (ψ n)) ∧
      ∀ i, IsBoundedStrip T₀ T₁ e J' A C (w i) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc := by
  have hinj := T.isClosedEmbedding.injective
  obtain ⟨ρ, hρ, hsep, htrap⟩ := exists_trap_radius T hsq hcorner
  obtain ⟨ħ, hħ, hquant⟩ := exists_quantum_isBoundedStrip T hsq hcorner
    (fun x z hz y hy => tendsto_chartCoeff_const (J := fun n z => J n z.1) (hJ x z hz) hy) A C
  let N : Set (ℝ × ℝ → W) := (e ∘ ·) '' {v | IsBoundedStrip T₀ T₁ e J' A C v}
  let Q : Set W := e '' (T₀ ∩ T₁)
  have hN : ∀ u ∈ N, ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ) := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hv.contDiffOn T.contMDiff).continuousOn
  have hcpt : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ → ∃ (χ : ℕ → ℕ), ∃ u ∈ N, StrictMono χ ∧
      (∀ R : ℝ, ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ stripBox (-R) R,
        dist ((e ∘ v (φ (χ k))) (z.1, z.2 + τ (χ k))) (u z) < ε) ∧
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Tendsto
        (fun k => fderiv ℝ (fun z => (e ∘ v (φ (χ k))) (z.1, z.2 + τ (χ k))) z) atTop
        (𝓝 (fderiv ℝ u z)) := fun φ τ hφ => by
    obtain ⟨χ, u, hχ, hu, hconv, hder⟩ := IsBoundedStrip.exists_subseq T
      (J := fun n => J (φ n))
      (fun x z hz y hy => (hJ x z hz y hy).comp
        ((hφ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd))
      (fun n => hv (φ n)) τ
    exact ⟨χ, e ∘ u, mem_image_of_mem _ hu, hχ, hconv, hder⟩
  have hends : ∀ u ∈ N, dirichletIntegral u univ ≤ ENNReal.ofReal A → ∃ q ∈ Q, ∃ q' ∈ Q,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (u z) q < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (u z) q' < ε := by
    rintro _ ⟨v, hv, rfl⟩ _
    obtain ⟨x, hx, y, hy, h1, h2⟩ := hv.exists_ends T
    exact ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, h1, h2⟩
  have htr : ∀ u ∈ N, dirichletIntegral u univ ≤ ENNReal.ofReal A → ∀ q ∈ Q,
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist (u z) q ≤ ρ) →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), u z = q := by
    rintro _ ⟨v, hv, rfl⟩ _ _ ⟨x, hx, rfl⟩ hball z hz
    exact congrArg e (htrap A C v hv x hx hball z hz)
  have hqu : ∀ u ∈ N, dirichletIntegral u univ ≤ ENNReal.ofReal A → ∀ q ∈ Q,
      (∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), u z ≠ q) →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (u z) q < ε) →
        ENNReal.ofReal ħ < dirichletIntegral u univ := by
    rintro _ ⟨v, hv, rfl⟩ _ _ ⟨x, hx, rfl⟩ ⟨z, hz, hne⟩ hbot
    exact hquant v hv x hx ⟨z, hz, fun he => hne (congrArg e he)⟩ hbot
  obtain ⟨ψ, m, p, w, c, hψ, hchain, -, hpQ, hp0, hpl, hw⟩ := exists_isChainLimit
    (f := fun n => e ∘ v n) (N := N) (Q := Q) (x := e ∘ x) (y := e ∘ y) hA0 hħ hρ
    (T.finite_inter.image e) hsep
    (fun n => ((hv n).contDiffOn T.contMDiff).continuousOn) (fun n => (hv n).dirichlet_le)
    (fun n => mem_image_of_mem _ (hx n)) (fun n => mem_image_of_mem _ (hy n)) hbot htop
    hN hcpt hends htr hqu
  clear hquant htrap
  choose p' hp' hpe using hpQ
  choose w' hw' hwe using fun i => (hw i).1
  obtain rfl : p = e ∘ p' := funext fun j => (hpe j).symm
  obtain rfl : w = fun i => e ∘ w' i := funext fun i => (hwe i).symm
  refine ⟨ψ, m, p', w', c, hψ, hchain, hp', fun n => hinj (hp0 n), fun n => hinj (hpl n),
    fun i => ⟨hw' i, ?_⟩⟩
  obtain ⟨z, hz, hne⟩ := (hw i).2.2
  exact ⟨z, hz, fun he => hne (congrArg e he)⟩

end FloerAnalysis
