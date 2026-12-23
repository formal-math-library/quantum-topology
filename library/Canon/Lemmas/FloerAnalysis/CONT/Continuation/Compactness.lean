/-
Compactness up to breaking of solutions for a family of structures that depend on the point.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Compactness
import Canon.Lemmas.FloerAnalysis.TRI.EndTranslates

/-!
# Compactness up to breaking for structures that depend on the point of the strip

Let structures `F i` over the strip be given, closed under translation in time up to subsequences:
translates of any sequence of them subconverge to one of them.  Solutions on the whole strip for
members of the family with one bound on the Dirichlet integral, one bound on each derivative and
ends at common points of the two boundary sets then have a subsequence that converges to a chain
of non-constant solutions for members of the family.  For a family of paths this is the
compactness of the strips of one path; it also covers equations in which the path moves with the
time.

## Main definitions

* `FloerAnalysis.Continuation.IsBoundedSolution T₀ T₁ e F A C v`: the bounded solutions.

## Main results

* `FloerAnalysis.Continuation.exists_subseq_translate`: translates subconverge.
* `FloerAnalysis.Continuation.exists_subseq_chain`: **compactness up to breaking**.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis.Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T₀ T₁ : Set X} {e : X → W} {A : ℝ} {C : ℕ → ℝ}

/-- The map `v` of the strip solves the equation of the structures `F`, which may depend on the
point of the strip; its Dirichlet integral, read by `e`, is at most `A`, and its derivative of
order `k` is at most `C k`. -/
structure IsBoundedSolution (T₀ T₁ : Set X) (e : X → W)
    (F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (A : ℝ) (C : ℕ → ℝ) (v : ℝ × ℝ → X) : Prop where
  solution : IsStripSolution T₀ T₁ F univ v
  dirichlet_le : dirichletIntegral (e ∘ v) univ ≤ ENNReal.ofReal A
  deriv_le : ∀ k : ℕ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    ‖iteratedFDerivWithin ℝ k (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C k

variable {F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {v : ℝ × ℝ → X}

/-- For structures that depend on `s` alone these are the bounded strips. -/
theorem IsBoundedSolution.isBoundedStrip
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : IsBoundedSolution T₀ T₁ e (fun z => J z.1) A C v) : IsBoundedStrip T₀ T₁ e J A C v :=
  ⟨h.solution, h.dirichlet_le, h.deriv_le⟩

/-- Read in the normed space a bounded solution is smooth on the closed strip. -/
theorem IsBoundedSolution.contDiffOn (h : IsBoundedSolution T₀ T₁ e F A C v)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) :
    ContDiffOn ℝ ∞ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have h' := h.solution.contMDiffOn
  rw [univ_inter] at h'
  exact contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn h')

/-- A translate of a bounded solution is a bounded solution of the translated structures. -/
theorem IsBoundedSolution.translate (h : IsBoundedSolution T₀ T₁ e F A C v) (a : ℝ) :
    IsBoundedSolution T₀ T₁ e (fun z => F (z.1, z.2 + a)) A C fun z => v (z.1, z.2 + a) := by
  have hz : ∀ z : ℝ × ℝ, z + ((0 : ℝ), a) = (z.1, z.2 + a) := fun z =>
    Prod.ext (by simp) (by simp)
  refine ⟨?_, le_trans (le_of_eq ?_) h.dirichlet_le, fun k z hz => ?_⟩
  · simpa only [hz, preimage_univ] using h.solution.translate_preimage a
  · rw [show e ∘ (fun z : ℝ × ℝ => v (z.1, z.2 + a)) = fun z => (e ∘ v) (z.1, z.2 + a) from rfl,
      dirichletIntegral_shift,
      image_univ_of_surjective (fun t => ⟨t - a, by simp⟩)]
  · rw [show e ∘ (fun z : ℝ × ℝ => v (z.1, z.2 + a)) = fun z => (e ∘ v) (z.1, z.2 + a) from rfl,
      iteratedFDerivWithin_translate_strip]
    exact h.deriv_le k _ ⟨hz.1, mem_univ _⟩

/-- A bounded solution has uniform ends at common points of the two boundary sets. -/
theorem IsBoundedSolution.exists_ends [CompactSpace X] (T : IsStripTarget (E := E) T₀ T₁ e)
    (h : IsBoundedSolution T₀ T₁ e F A C v) :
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

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- **Translates of bounded solutions subconverge**, on bounded intervals of time uniformly, to a
bounded solution of the limit of the translated structures, with convergence of the derivatives
in the open strip. -/
theorem exists_subseq_translate (T : IsStripTarget (E := E) T₀ T₁ e)
    {Fn : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {τ : ℕ → ℝ}
    (hF : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E =>
          chartCoeff (chartAt E x) (fun z => Fn p.1 (z.1, z.2 + τ p.1)) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) F (z, y))))
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsBoundedSolution T₀ T₁ e (Fn n) A C (v n)) :
    ∃ (ψ : ℕ → ℕ) (w : ℝ × ℝ → X), StrictMono ψ ∧ IsBoundedSolution T₀ T₁ e F A C w ∧
      (∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ stripBox (-R) R,
        dist (e (v (ψ n) (z.1, z.2 + τ (ψ n)))) (e (w z)) < ε) ∧
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Tendsto
        (fun n => fderiv ℝ (fun z => e (v (ψ n) (z.1, z.2 + τ (ψ n)))) z) atTop
        (𝓝 (fderiv ℝ (e ∘ w) z)) := by
  set v' : ℕ → ℝ × ℝ → X := fun n z => v n (z.1, z.2 + τ n)
  have hv'b : ∀ n, IsBoundedSolution T₀ T₁ e (fun z => Fn n (z.1, z.2 + τ n)) A C (v' n) :=
    fun n => (hv n).translate (τ n)
  obtain ⟨ψ, w, hψ, hw, hval, hders⟩ := T.exists_subseq_isStripSolution
    (J := fun n z => Fn n (z.1, z.2 + τ n)) (J' := F) hF (v := v') (Dn := fun _ => univ)
    (fun n => (hv'b n).solution) isOpen_univ convex_univ fun z _ =>
      ⟨1, one_pos, Eventually.of_forall fun n => subset_univ _, fun k =>
        ⟨C k, Eventually.of_forall fun n p hp => (hv'b n).deriv_le k p hp.1⟩⟩
  rw [univ_inter] at hval hders
  have hder : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      Tendsto (fun n => fderiv ℝ (e ∘ v' (ψ n)) z) atTop (𝓝 (fderiv ℝ (e ∘ w) z)) := by
    intro z hz
    have hzS : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
    have hone : ∀ f : ℝ × ℝ → W, fderiv ℝ f z = continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W
        (iteratedFDerivWithin ℝ 1 f (Icc (0 : ℝ) 1 ×ˢ univ) z) := fun f => by
      ext <;> simp [iteratedFDerivWithin_one_apply (uniqueDiffOn_Icc_prod_univ z hzS),
        fderivWithin_of_mem_nhds (Icc_prod_univ_mem_nhds hz)]
    simp only [hone]
    exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
      ((hders 1).tendsto_at hzS)
  refine ⟨ψ, w, hψ, ⟨hw, ?_, fun k z hz => ?_⟩, fun R ε hε => ?_, hder⟩
  · refine (dirichletIntegral_le_liminf hder MeasurableSet.univ).trans
      (liminf_le_of_frequently_le' ?_)
    exact Frequently.of_forall fun n => (hv'b _).dirichlet_le
  · exact le_of_tendsto ((hders k).tendsto_at hz).norm
      (Eventually.of_forall fun n => (hv'b _).deriv_le k z hz)
  · have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.prod isCompact_Icc)).1
        (hval.mono (prod_mono subset_rfl (subset_univ (Icc (-R) R))))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn z hz
    rw [dist_comm]
    exact hn z hz

variable {ι : Type*}
  {𝓕 : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ W] in
/-- The common points have a radius below which they are separated and within which bounded
solutions for members of the family are constant. -/
theorem exists_trap_radius [CompactSpace X] (T : IsStripTarget (E := E) T₀ T₁ e)
    (hsq : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x),
      𝓕 i z x (𝓕 i z x a) = -a)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ 𝓕 x) :
    ∃ ρ > 0, (∀ q ∈ e '' (T₀ ∩ T₁), ∀ q' ∈ e '' (T₀ ∩ T₁), dist q q' ≤ 2 * ρ → q = q') ∧
      ∀ i A C v, IsBoundedSolution T₀ T₁ e (𝓕 i) A C v → ∀ x ∈ T₀ ∩ T₁,
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist (e (v z)) (e x) ≤ ρ) →
          ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z = x := by
  classical
  choose! r hr hrigid using fun x hx => (hcorner x hx).exists_rigid_radius T hsq
  obtain ⟨r₀, hr₀, hmin⟩ : ∃ r₀ > 0, ∀ x ∈ T₀ ∩ T₁, r₀ ≤ r x := by
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ T₀ ∩ T₁, t ≤ r x :=
      T.finite_inter.eventually_all.2 fun x hx =>
        (Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (hr x hx))).mono
          fun _ => le_of_lt
    obtain ⟨t, ht, ht'⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨t, ht', ht⟩
  obtain ⟨ρ, hρ, hρr, hsep⟩ := exists_separation (T.finite_inter.image e) hr₀
  refine ⟨ρ, hρ, hsep, fun i A C v hv x hx hball => ?_⟩
  obtain ⟨a, ha, b, hb, hbot, htop⟩ := hv.exists_ends T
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
  refine hrigid x hx i v hv.solution ⟨C 1, fun z hz => ?_⟩
    (fun z hz => (hball z hz).trans (hρr.trans (hmin x hx))) fun ε hε => ?_
  · rw [← norm_iteratedFDerivWithin_one _ (uniqueDiffOn_Icc_prod_univ z hz)]
    exact hv.deriv_le 1 z hz
  obtain ⟨R, hR⟩ := hbot ε hε
  obtain ⟨R', hR'⟩ := htop ε hε
  refine ⟨max R R', fun z hz hzR => ?_⟩
  rcases le_total 0 z.2 with h0 | h0
  · rw [abs_of_nonneg h0] at hzR
    exact hbx ▸ hR' z ⟨hz.1, (le_max_right R R').trans hzR⟩
  · rw [abs_of_nonpos h0] at hzR
    exact hax ▸ hR z ⟨hz.1, show z.2 ≤ -R by linarith [le_max_left R R']⟩

/-- **Compactness up to breaking.**  Bounded solutions for members of a family, with ends at
common points, have a subsequence that converges to a chain of non-constant bounded solutions for
members of the family through common points, from the negative to the positive end of the
subsequence. -/
theorem exists_subseq_chain [CompactSpace X] (T : IsStripTarget (E := E) T₀ T₁ e)
    (hsub : ∀ (i : ℕ → ι) (τ : ℕ → ℝ), ∃ (ψ : ℕ → ℕ) (j : ι), StrictMono ψ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x)
            (fun z => 𝓕 (i (ψ p.1)) (z.1, z.2 + τ (ψ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (𝓕 j) (z, y))))
    (hsq : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x),
      𝓕 i z x (𝓕 i z x a) = -a)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ 𝓕 x)
    (hA0 : 0 ≤ A) {i : ℕ → ι} {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsBoundedSolution T₀ T₁ e (𝓕 (i n)) A C (v n))
    {x y : ℕ → X} (hx : ∀ n, x n ∈ T₀ ∩ T₁) (hy : ∀ n, y n ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (v n z)) (e (x n)) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (e (v n z)) (e (y n)) < ε) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (p : Fin (m + 1) → X) (w : Fin m → ℝ × ℝ → X) (c : ℕ → Fin m → ℝ),
      StrictMono ψ ∧ IsChainLimit (fun n => e ∘ v (ψ n)) m (e ∘ p) (fun l => e ∘ w l) c ∧
      (∀ l, p l ∈ T₀ ∩ T₁) ∧ (∀ n, p 0 = x (ψ n)) ∧ (∀ n, p (Fin.last m) = y (ψ n)) ∧
      ∀ l, (∃ j, IsBoundedSolution T₀ T₁ e (𝓕 j) A C (w l)) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w l z ≠ p l.castSucc := by
  have hinj := T.isClosedEmbedding.injective
  obtain ⟨ρ, hρ, hsep, htrap⟩ := exists_trap_radius T hsq hcorner
  let N : Set (ℝ × ℝ → W) := (e ∘ ·) '' {w | ∃ j, IsBoundedSolution T₀ T₁ e (𝓕 j) A C w}
  let Q : Set W := e '' (T₀ ∩ T₁)
  have hN : ∀ u ∈ N, ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1 ×ˢ univ) := by
    rintro _ ⟨v, ⟨j, hv⟩, rfl⟩
    exact hv.contDiffOn T.contMDiff
  have hseq : ∀ (u : ℕ → ℝ × ℝ → W) (τ : ℕ → ℝ), (∀ n, u n ∈ N) →
      ∃ (χ : ℕ → ℕ) (u' : ℝ × ℝ → W), u' ∈ N ∧ StrictMono χ ∧
      (∀ R : ℝ, ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ stripBox (-R) R,
        dist (u (χ k) (z.1, z.2 + τ (χ k))) (u' z) < ε) ∧
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Tendsto
        (fun k => fderiv ℝ (fun z => u (χ k) (z.1, z.2 + τ (χ k))) z) atTop
        (𝓝 (fderiv ℝ u' z)) := fun u τ hu => by
    choose b hb hbu using hu
    choose jb hjb using hb
    obtain ⟨ψ, j, hψ, hlim⟩ := hsub jb τ
    obtain ⟨χ, w, hχ, hw, hconv, hder⟩ := exists_subseq_translate T
      (Fn := fun n => 𝓕 (jb (ψ n))) (τ := fun n => τ (ψ n)) hlim (v := fun n => b (ψ n))
      fun n => hjb (ψ n)
    obtain rfl : u = fun n => e ∘ b n := funext fun n => (hbu n).symm
    exact ⟨ψ ∘ χ, e ∘ w, mem_image_of_mem _ ⟨j, hw⟩, hψ.comp hχ, hconv, hder⟩
  have hends : ∀ u ∈ N, ∃ q ∈ Q, ∃ q' ∈ Q,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (u z) q < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (u z) q' < ε := by
    rintro _ ⟨v, ⟨j, hv⟩, rfl⟩
    obtain ⟨x, hx, y, hy, h1, h2⟩ := hv.exists_ends T
    exact ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, h1, h2⟩
  have htr : ∀ u ∈ N, ∀ q ∈ Q, (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist (u z) q ≤ ρ) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), u z = q := by
    rintro _ ⟨v, ⟨j, hv⟩, rfl⟩ _ ⟨x, hx, rfl⟩ hball z hz
    exact congrArg e (htrap j A C v hv x hx hball z hz)
  obtain ⟨ħ, hħ, hquant⟩ := exists_dirichletIntegral_quantum (A := A) (N := N) (Q := Q) hρ hsep
    (fun u hu => (hN u hu).of_le (WithTop.coe_le_coe.2 le_top))
    (fun u τ hu _ => by
      obtain ⟨χ, u', hu', hχ, hconv, hder⟩ := hseq u τ hu
      exact ⟨χ, u', hu', hχ, hconv, hder⟩)
    (fun u hu _ => hends u hu) fun u hu _ => htr u hu
  obtain ⟨ψ, m, p, w, c, hψ, hchain, -, hpQ, hp0, hpl, hw⟩ := exists_isChainLimit
    (f := fun n => e ∘ v n) (N := N) (Q := Q) (x := e ∘ x) (y := e ∘ y) hA0 hħ hρ
    (T.finite_inter.image e) hsep
    (fun n => ((hv n).contDiffOn T.contMDiff).continuousOn) (fun n => (hv n).dirichlet_le)
    (fun n => mem_image_of_mem _ (hx n)) (fun n => mem_image_of_mem _ (hy n)) hbot htop
    (fun u hu => (hN u hu).continuousOn)
    (fun φ τ hφ => by
      obtain ⟨χ, u', hu', hχ, hconv, hder⟩ := hseq (fun n => e ∘ v (φ n)) τ
        fun n => mem_image_of_mem _ ⟨_, hv (φ n)⟩
      exact ⟨χ, u', hu', hχ, hconv, hder⟩)
    (fun u hu _ => hends u hu) (fun u hu _ => htr u hu)
    fun u hu hAu q hq hne hbot => hquant u hu hAu q hq hne hbot
  choose p' hp' hpe using hpQ
  choose w' hw' hwe using fun l => (hw l).1
  obtain rfl : p = e ∘ p' := funext fun j => (hpe j).symm
  obtain rfl : w = fun l => e ∘ w' l := funext fun l => (hwe l).symm
  refine ⟨ψ, m, p', w', c, hψ, hchain, hp', fun n => hinj (hp0 n), fun n => hinj (hpl n),
    fun l => ⟨hw' l, ?_⟩⟩
  obtain ⟨z, hz, hne⟩ := (hw l).2.2
  exact ⟨z, hz, fun he => hne (congrArg e he)⟩

end FloerAnalysis.Continuation
