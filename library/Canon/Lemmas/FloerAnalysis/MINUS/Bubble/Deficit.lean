/-
Limits of holomorphic strips with points of concentration meet a divisor fewer times.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount

/-!
# The deficit

Let holomorphic strips converge, in finitely many windows of time that drift apart, off finitely
many points, and let every square about one of these points eventually meet the divisors of a
connected set `P` of points off the curves, whose closure misses the values of the limits at
these points.  A square about such a point has no divisor of `P` on its boundary, so inside it
every divisor of `P` is met.  Crossings of the limits persist.  So, if each divisor of `P` is met
at most `m` times, the points of the limits on the divisor of `p` together with the points of
concentration number at most `m`: a point of concentration costs one multiplicity.

## Main results

* `FloerAnalysis.Bubble.eventually_exists_mem_of_sphere`: all divisors met in a square.
* `FloerAnalysis.Bubble.forall_exists_mem_strip`: all divisors or none in a part of the strip.
* `FloerAnalysis.Bubble.sum_ncard_add_le_of_all_or_none`: the count from this dichotomy.
* `FloerAnalysis.Bubble.sum_ncard_add_le`: the count.
-/

open Set Filter Metric
open HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Bubble

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The translate by time `τ` of a map of the strip. -/
def shiftTime {X : Type*} (v : ℝ × ℝ → X) (τ : ℝ) (z : ℝ × ℝ) : X :=
  v (z.1, z.2 + τ)

/-- The translate in the complex coordinate. -/
theorem shiftTime_comp_equivRealProd {X : Type*} (v : ℝ × ℝ → X) (τ : ℝ) :
    shiftTime v τ ∘ Complex.equivRealProdCLM =
      (v ∘ Complex.equivRealProdCLM) ∘ fun w => w + (τ : ℂ) * Complex.I := by
  funext w
  simp [shiftTime, Complex.equivRealProdCLM_apply]

/-- In the complex coordinate a translate of a solution is differentiable and satisfies the
Cauchy-Riemann equations where the structure is multiplication by `i`. -/
theorem mdifferentiableAt_shiftTime {T₀ T₁ V : Set (SymmetricProductSpace S d)}
    {J : ℝ × ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {v : ℝ × ℝ → SymmetricProductSpace S d} (hv : IsStripSolution T₀ T₁ J univ v)
    (hJ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ V, ∀ ξ : Fin d → ℂ,
      J z x ξ = Complex.I • ξ)
    (τ : ℝ) {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (shiftTime v τ ∘ Complex.equivRealProdCLM) w ∧
      ((shiftTime v τ ∘ Complex.equivRealProdCLM) w ∈ V →
        planeDeriv (shiftTime v τ ∘ Complex.equivRealProdCLM) w Complex.I =
          Complex.I • planeDeriv (shiftTime v τ ∘ Complex.equivRealProdCLM) w 1) := by
  rw [shiftTime_comp_equivRealProd]
  set w' : ℂ := w + (τ : ℂ) * Complex.I with hw'
  have hmem : Complex.equivRealProdCLM w' ∈ univ ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    simp [hw', Complex.equivRealProdCLM_apply, hw.1, hw.2]
  obtain ⟨hd, hCR⟩ := mdifferentiableAt_comp_equivRealProd hv hmem
  have hT : HasFDerivAt (fun y : ℂ => y + (τ : ℂ) * Complex.I) (ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_id w).add_const _
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ)
      ((v ∘ Complex.equivRealProdCLM) ∘ fun y => y + (τ : ℂ) * Complex.I) w
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v ∘ Complex.equivRealProdCLM) w').comp
        (ContinuousLinearMap.id ℝ ℂ)) :=
    HasMFDerivAt.comp (f := fun y : ℂ => y + (τ : ℂ) * Complex.I) w hd.hasMFDerivAt
      hT.hasMFDerivAt
  refine ⟨hcomp.mdifferentiableAt, fun hV => ?_⟩
  have hder : planeDeriv ((v ∘ Complex.equivRealProdCLM) ∘ fun y => y + (τ : ℂ) * Complex.I) w =
      planeDeriv (v ∘ Complex.equivRealProdCLM) w' := hcomp.mfderiv
  rw [hder]
  exact hCR fun ξ => hJ _ ⟨Ioo_subset_Icc_self hmem.2.1, mem_univ _⟩ _ hV ξ

/-- Uniform convergence near a point, read in the space through an inducing map. -/
theorem tendsto_of_tendstoLocallyUniformlyOn {ι X W : Type*} [TopologicalSpace X] [UniformSpace W]
    {e : X → W} (he : Topology.IsInducing e) {l : Filter ι} {f : ι → ℝ × ℝ → X} {g : ℝ × ℝ → X}
    {s : Set (ℝ × ℝ)} (h : TendstoLocallyUniformlyOn (fun i z => e (f i z)) (fun z => e (g z)) l s)
    (hg : ContinuousOn g s) {z : ℝ × ℝ} (hz : z ∈ s) :
    Tendsto (fun a : ι × (ℝ × ℝ) => f a.1 a.2) (l ×ˢ 𝓝[s] z) (𝓝 (g z)) := by
  rw [he.tendsto_nhds_iff]
  exact (((he.continuous.tendsto _).comp (hg z hz)).comp tendsto_snd).congr_uniformity
    (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 h z hz)

/-- A closed disc about a point of the plane lies in the square of its radius. -/
theorem equivRealProd_mem_closedBall {w w₀ : ℂ} {r : ℝ} (hw : w ∈ closedBall w₀ r) :
    Complex.equivRealProdCLM w ∈ closedBall (Complex.equivRealProdCLM w₀) r := by
  rw [mem_closedBall, dist_eq_norm] at hw
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  simp only [Complex.equivRealProdCLM_apply]
  exact ⟨(Complex.sub_re w w₀ ▸ Complex.abs_re_le_norm _).trans hw,
    (Complex.sub_im w w₀ ▸ Complex.abs_im_le_norm _).trans hw⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- **A divisor in a small square.**  Let the limit of maps of the strip have no divisor of the
closure of `P` on the part in the strip of the boundary of a square, and let the maps meet in the
square some divisor of `P`, none on the edges of the strip and, in a compact piece on whose
boundary they meet none, all or none.  Then they eventually meet every divisor of `P` in the
square, inside the strip. -/
theorem eventually_exists_mem_of_sphere {W : Type*} [UniformSpace W]
    {e : SymmetricProductSpace S d → W} (he : Topology.IsInducing e)
    {h : ℕ → ℝ × ℝ → SymmetricProductSpace S d} {g : ℝ × ℝ → SymmetricProductSpace S d}
    {D : Set (ℝ × ℝ)} (hg : ContinuousOn g D)
    (hlim : TendstoLocallyUniformlyOn (fun n y => e (h n y)) (fun y => e (g y)) atTop D)
    {z : ℝ × ℝ} {ρ : ℝ} (hsub : sphere z ρ ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ D) {P : Set S}
    (havoid : ∀ y ∈ sphere z ρ ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∀ q ∈ closure P,
      q ∉ SymmetricProductSpace.points (g y))
    (hedge : ∀ n, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), y ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      ∀ q ∈ P, q ∉ SymmetricProductSpace.points (h n y))
    (hall : ∀ n (Q : Set (ℝ × ℝ)), IsCompact Q → Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ →
      (∀ q ∈ P, ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (h n y) → y ∈ interior Q) →
        ∀ q ∈ P, ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (h n y) →
          ∀ p ∈ P, ∃ y' ∈ interior Q, p ∈ SymmetricProductSpace.points (h n y'))
    (hmeet : ∀ᶠ n in atTop, ∃ y ∈ closedBall z ρ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      ∃ q ∈ P, q ∈ SymmetricProductSpace.points (h n y))
    {p : S} (hp : p ∈ P) :
    ∀ᶠ n in atTop, ∃ y ∈ closedBall z ρ ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      p ∈ SymmetricProductSpace.points (h n y) := by
  set U : Set (SymmetricProductSpace S d) :=
    {x | ∀ q ∈ SymmetricProductSpace.points x, q ∈ (closure P)ᶜ}
  have hU : IsOpen U :=
    SymmetricProductSpace.isOpen_setOf_forall_mem isClosed_closure.isOpen_compl
  set K := sphere z ρ ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hKU : ∀ y ∈ K, g y ∈ U := fun y hy q hq hqP => havoid y hy q hqP hq
  have hbd := eventually_forall_mem_of_isCompact
    ((isCompact_sphere z ρ).inter_right (isClosed_Icc.prod isClosed_univ))
    (P := fun n y => h n y ∈ U) fun y hy =>
      ((tendsto_of_tendstoLocallyUniformlyOn he hlim hg (hsub hy)).mono_left
        (prod_mono le_rfl (nhdsWithin_mono _ hsub))).eventually (hU.mem_nhds (hKU y hy))
  filter_upwards [hbd, hmeet] with n hn ⟨y, hy, q, hq, hqy⟩
  set Q : Set (ℝ × ℝ) := closedBall z ρ ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hin : ∀ q ∈ P, ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (h n y) → y ∈ interior Q := by
    intro q hq y hy hqy
    have hyΩ : y ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
      by_contra fun hnot => hedge n y hy.2 hnot q hq hqy
    refine interior_maximal (inter_subset_inter ball_subset_closedBall
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
      (isOpen_ball.inter (isOpen_Ioo.prod isOpen_univ))
      ⟨(mem_closedBall.1 hy.1).lt_of_ne fun heq => ?_, hyΩ⟩
    exact hn y ⟨heq, hy.2⟩ q hqy (subset_closure hq)
  obtain ⟨y', hy', hpy'⟩ := hall n Q
    ((isCompact_closedBall z ρ).inter_right (isClosed_Icc.prod isClosed_univ)) inter_subset_right
    hin q hq y hy hqy p hp
  refine ⟨y', ⟨(interior_subset hy').1, ?_⟩, hpy'⟩
  have := interior_mono inter_subset_right hy'
  rwa [interior_prod_eq, interior_Icc, interior_univ] at this

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- **The count.**  In finitely many windows let every point of the finite sets `A j` and `B j`,
which are disjoint, have in every square about it, eventually, a point of the maps on the divisor
of `p`.  If no more than `m` of these points lie in compact sets of the windows away from the
excluded points, then `A j` and `B j` together have at most `m` points. -/
theorem sum_ncard_add_le_of_eventually_meet {κ : Type*} [Fintype κ]
    {h : κ → ℕ → ℝ × ℝ → SymmetricProductSpace S d} {p : S} {X A B : κ → Set (ℝ × ℝ)}
    (hX : ∀ j, (X j).Finite) (hXΩ : ∀ j, Disjoint (X j) (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hA : ∀ j, (A j).Finite) (hAΩ : ∀ j, A j ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) (hB : ∀ j, (B j).Finite)
    (hBS : ∀ j, B j ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ X j) (hAB : ∀ j, ∀ z ∈ A j, z ∉ B j)
    (hmeet : ∀ j, ∀ z ∈ A j ∪ B j, ∀ r > 0, ∀ᶠ n in atTop,
      ∃ y ∈ closedBall z r ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        p ∈ SymmetricProductSpace.points (h j n y))
    {m : ℕ}
    (hm : ∀ K : κ → Set (ℝ × ℝ), (∀ j, IsCompact (K j)) →
      (∀ j, K j ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ X j) → ∀ᶠ n in atTop, ∀ s : Finset (Σ _ : κ, ℝ × ℝ),
        (∀ i ∈ s, i.2 ∈ K i.1 ∩ Ioo (0 : ℝ) 1 ×ˢ univ ∧
          p ∈ SymmetricProductSpace.points (h i.1 n i.2)) → s.card ≤ m) :
    ∑ j, ((A j).ncard + (B j).ncard) ≤ m := by
  classical
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hΩ
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hT
  have hTc : IsClosed T := isClosed_Icc.prod isClosed_univ
  have hΩT : Ω ⊆ T := prod_mono Ioo_subset_Icc_self Subset.rfl
  -- the points are distinct for large indices
  set s : κ → Finset (ℝ × ℝ) := fun j => (hA j).toFinset ∪ (hB j).toFinset
  have hsX : ∀ j, ∀ x ∈ s j, x ∈ T \ X j := by
    intro j x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact ⟨hΩT (hAΩ j ((hA j).mem_toFinset.1 hx)),
        fun h' => disjoint_left.1 (hXΩ j) h' (hAΩ j ((hA j).mem_toFinset.1 hx))⟩
    · exact hBS j ((hB j).mem_toFinset.1 hx)
  obtain ⟨r, hr, hsep⟩ : ∃ r > 0, ∀ j, ∀ x ∈ s j,
      Disjoint (closedBall x r) (X j) ∧ ∀ x' ∈ s j,
        (closedBall x r ∩ closedBall x' r).Nonempty → x = x' := by
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, ∀ x ∈ s j,
        Disjoint (closedBall x r) (X j) ∧ ∀ x' ∈ s j, x = x' ∨ 2 * r < dist x x' :=
      eventually_all.2 fun j => (Finset.eventually_all _).2 fun x hx => by
        refine Eventually.and ?_ ((Finset.eventually_all _).2 fun x' _ => ?_)
        · obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1
            ((hX j).isClosed.isOpen_compl.mem_nhds (hsX j x hx).2)
          filter_upwards [Ioo_mem_nhdsGT hε] with r hr
          exact disjoint_left.2 fun y hy hyX =>
            hsub (closedBall_subset_closedBall hr.2.le hy) hyX
        · by_cases hxx : x = x'
          · exact Eventually.of_forall fun _ => Or.inl hxx
          · have : ∀ᶠ r in 𝓝 (0 : ℝ), 2 * r < dist x x' :=
              (Continuous.tendsto (by fun_prop) 0).eventually_lt_const
                (by simpa using dist_pos.2 hxx)
            exact (this.filter_mono nhdsWithin_le_nhds).mono fun r hr => Or.inr hr
    obtain ⟨r, hr, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨r, hr0, fun j x hx => ⟨(hr j x hx).1, fun x' hx' ⟨y, hy, hy'⟩ =>
      ((hr j x hx).2 x' hx').resolve_right fun hlt => ?_⟩⟩
    rw [mem_closedBall] at hy hy'
    linarith [dist_triangle_left x x' y]
  set I : Finset (Σ _ : κ, ℝ × ℝ) := Finset.univ.sigma s
  have hev : ∀ᶠ n in atTop, ∀ i ∈ I, ∃ y ∈ closedBall i.2 r ∩ Ω,
      p ∈ SymmetricProductSpace.points (h i.1 n y) := by
    refine (Finset.eventually_all _).2 fun i hi => ?_
    refine hmeet i.1 i.2 ?_ r hr
    exact (Finset.mem_union.1 (Finset.mem_sigma.1 hi).2).imp (hA i.1).mem_toFinset.1
      (hB i.1).mem_toFinset.1
  -- they lie in compact sets away from the excluded points
  set K : κ → Set (ℝ × ℝ) := fun j => ⋃ x ∈ s j, closedBall x r ∩ T
  have hK : ∀ j, IsCompact (K j) := fun j => (s j).isCompact_biUnion fun x _ =>
    (isCompact_closedBall x r).inter_right hTc
  have hKX : ∀ j, K j ⊆ T \ X j := fun j => iUnion₂_subset fun x hx y hy =>
    ⟨hy.2, disjoint_left.1 (hsep j x hx).1 hy.1⟩
  obtain ⟨n, hn, hcount⟩ := (hev.and (hm K hK hKX)).exists
  choose! y hy hpy using hn
  set Y : (Σ _ : κ, ℝ × ℝ) → Σ _ : κ, ℝ × ℝ := fun i => ⟨i.1, y i⟩
  have hinj : InjOn Y I := by
    rintro ⟨j, x⟩ hi ⟨j', x'⟩ hi' h'
    simp only [Y, Sigma.mk.injEq, heq_eq_eq] at h'
    obtain ⟨rfl, h'⟩ := h'
    rw [(hsep j x (Finset.mem_sigma.1 hi).2).2 x' (Finset.mem_sigma.1 hi').2
      ⟨_, (hy _ hi).1, h' ▸ (hy _ hi').1⟩]
  calc ∑ j, ((A j).ncard + (B j).ncard) = I.card := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ncard_eq_toFinset_card _ (hA j), ncard_eq_toFinset_card _ (hB j),
          Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x hx hx' =>
            hAB j x ((hA j).mem_toFinset.1 hx) ((hB j).mem_toFinset.1 hx'))]
    _ = (I.image Y).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ m := hcount _ fun i hi => by
        obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.1 hi
        exact ⟨⟨mem_iUnion₂.2 ⟨i.2, (Finset.mem_sigma.1 hiI).2, (hy i hiI).1,
          hΩT (hy i hiI).2⟩, (hy i hiI).2⟩, hpy i hiI⟩

/-- **All divisors or none on the strip.**  A map of the strip, holomorphic inside where its
values lie in an open set that contains the divisors of a connected set `P` of points and meeting
each of them finitely often inside, meets all of them in a compact part of the strip if it meets
one there and none on the boundary of the part. -/
theorem forall_exists_mem_strip [CompactSpace S] {V : Set (SymmetricProductSpace S d)}
    (hV : IsOpen V) {f : ℝ × ℝ → SymmetricProductSpace S d}
    (hcont : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ))
    (hd : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 →
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (f ∘ Complex.equivRealProdCLM) w ∧
        ((f ∘ Complex.equivRealProdCLM) w ∈ V →
          planeDeriv (f ∘ Complex.equivRealProdCLM) w Complex.I =
            Complex.I • planeDeriv (f ∘ Complex.equivRealProdCLM) w 1))
    {P : Set S} (hP : IsPreconnected P)
    (hPV : ∀ p ∈ P, ∀ t : Fin d → S, (∃ j, t j = p) → SymmetricProductSpace.mk t ∈ V)
    (hfin : ∀ q ∈ P,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ SymmetricProductSpace.points (f z)}.Finite)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (hQT : Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    (hin : ∀ q ∈ P, ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (f y) → y ∈ interior Q)
    {q₁ : S} (hq₁ : q₁ ∈ P) {y : ℝ × ℝ} (hy : y ∈ Q)
    (hqy : q₁ ∈ SymmetricProductSpace.points (f y)) {p : S} (hp : p ∈ P) :
    ∃ y' ∈ interior Q, p ∈ SymmetricProductSpace.points (f y') := by
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hΩ
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hT
  set Φ := Complex.equivRealProdCLM with hΦ
  have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have hiQ : interior Q ⊆ Ω := by
    refine (interior_mono hQT).trans ?_
    rw [hT, interior_prod_eq, interior_Icc, interior_univ]
  have hint : interior (Φ ⁻¹' Q) = Φ ⁻¹' interior Q :=
    (Φ.toHomeomorph.preimage_interior Q).symm
  have hPO : ∀ q ∈ P, ∀ w ∈ Φ ⁻¹' Q, q ∈ SymmetricProductSpace.points ((f ∘ Φ) w) →
      w ∈ interior (Φ ⁻¹' Q) ∧ (f ∘ Φ) w ∈ V ∧
        ∀ᶠ w' in 𝓝[≠] w, q ∉ SymmetricProductSpace.points ((f ∘ Φ) w') := by
    intro q hq w hw hqw
    refine ⟨by rw [hint]; exact hin q hq _ hw hqw, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (f (Φ w))
      simp only [Function.comp_apply, ← ht]
      exact hPV q hq t (SymmetricProductSpace.mem_points_mk.1 (ht.symm ▸ hqw))
    · have hnear : ∀ᶠ w' in 𝓝 w, Φ w' ∈ Ω :=
        Φ.continuous.continuousAt.eventually_mem
          (hΩo.mem_nhds (hiQ (hin q hq _ hw hqw)))
      have hfin' := (hfin q hq).preimage (f := Φ) Φ.injective.injOn
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
        hfin'.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite w)] with w' h1 h2 h3
      exact h2 ⟨h1, h3⟩
  obtain ⟨w, hw, hpw⟩ := forall_exists_mem_points (f := f ∘ Φ)
    (Φ.toHomeomorph.isCompact_preimage.2 hQ) hP hV
    (hcont.comp Φ.continuous.continuousOn fun w hw => hQT hw) hPO
    (fun w hw => hd w
      (by
        replace hw : w ∈ Φ ⁻¹' interior Q := hint ▸ hw
        simpa [hΦ, hΩ, Complex.equivRealProdCLM_apply] using (hiQ hw).1))
    hq₁ (z₁ := Φ.symm y) (by simpa using hy) (by simpa using hqy) p hp
  exact ⟨Φ w, (hint ▸ hw : w ∈ Φ ⁻¹' interior Q), hpw⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- **The count in windows.**  In finitely many windows maps of the strip, without a divisor of
`P` on the edges and meeting in a compact part all divisors of `P` or none, converge off finitely
many points of concentration and off excluded points `X j` of the edges.  If the crossings of the
limits with the divisor of `p` persist and no more than `m` points of the maps on it lie in
compact sets of the windows, these crossings and the points `B' j` of concentration about which
divisors of `P` are met number at most `m`. -/
theorem sum_ncard_add_le_of_all_or_none {κ W : Type*} [Fintype κ] [UniformSpace W]
    {e : SymmetricProductSpace S d → W} (he : Topology.IsInducing e)
    {h : κ → ℕ → ℝ × ℝ → SymmetricProductSpace S d} {P : Set S}
    (hedge : ∀ j n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      ∀ q ∈ P, q ∉ SymmetricProductSpace.points (h j n z))
    (hall : ∀ j n (Q : Set (ℝ × ℝ)), IsCompact Q → Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ →
      (∀ q ∈ P, ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (h j n y) → y ∈ interior Q) →
        ∀ q ∈ P, ∀ y ∈ Q, q ∈ SymmetricProductSpace.points (h j n y) →
          ∀ p ∈ P, ∃ y' ∈ interior Q, p ∈ SymmetricProductSpace.points (h j n y'))
    {X B : κ → Set (ℝ × ℝ)} (hX : ∀ j, (X j).Finite)
    (hXΩ : ∀ j, Disjoint (X j) (Ioo (0 : ℝ) 1 ×ˢ univ)) (hB : ∀ j, (B j).Finite)
    (hBS : ∀ j, B j ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ X j)
    {g : κ → ℝ × ℝ → SymmetricProductSpace S d}
    (hg : ∀ j, ContinuousOn (g j) (Icc (0 : ℝ) 1 ×ˢ univ \ X j))
    (hlim : ∀ j, TendstoLocallyUniformlyOn (fun n z => e (h j n z)) (fun z => e (g j z)) atTop
      (Icc (0 : ℝ) 1 ×ˢ univ \ (B j ∪ X j)))
    (hBP : ∀ j, ∀ z ∈ B j, ∀ p ∈ closure P, p ∉ SymmetricProductSpace.points (g j z))
    {B' : κ → Set (ℝ × ℝ)} (hB' : ∀ j, B' j ⊆ B j)
    (hmeet : ∀ j, ∀ z ∈ B' j, ∀ δ > 0, ∀ᶠ n in atTop,
      ∃ y ∈ closedBall z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
        ∃ p' ∈ P, p' ∈ SymmetricProductSpace.points (h j n y))
    {p : S} (hp : p ∈ P) {m : ℕ}
    (hm : ∀ K : κ → Set (ℝ × ℝ), (∀ j, IsCompact (K j)) →
      (∀ j, K j ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ X j) → ∀ᶠ n in atTop, ∀ s : Finset (Σ _ : κ, ℝ × ℝ),
        (∀ i ∈ s, i.2 ∈ K i.1 ∩ Ioo (0 : ℝ) 1 ×ˢ univ ∧
          p ∈ SymmetricProductSpace.points (h i.1 n i.2)) → s.card ≤ m)
    (hA : ∀ j, {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      p ∈ SymmetricProductSpace.points (g j z)}.Finite)
    (hcross : ∀ j, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      p ∈ SymmetricProductSpace.points (g j z) → ∀ r > 0, ∀ᶠ n in atTop,
        ∃ y ∈ closedBall z r ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          p ∈ SymmetricProductSpace.points (h j n y)) :
    ∑ j, ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      p ∈ SymmetricProductSpace.points (g j z)}.ncard + (B' j).ncard) ≤ m := by
  classical
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hΩ
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hT
  set A : κ → Set (ℝ × ℝ) := fun j => {z ∈ Ω | p ∈ SymmetricProductSpace.points (g j z)}
  have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have hTc : IsClosed T := isClosed_Icc.prod isClosed_univ
  have hΩT : Ω ⊆ T := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hg' : ∀ j, ContinuousOn (g j) (T \ (B j ∪ X j)) := fun j =>
    (hg j).mono (sdiff_subset_sdiff_right subset_union_right)
  -- the bad points other than `z` stay away from `z`
  have hopen : ∀ (j : κ) (z : ℝ × ℝ), IsOpen (((A j \ {z}) ∪ (B j \ {z}) ∪ (X j \ {z}))ᶜ) :=
    fun j z => (((hA j).subset sdiff_subset).union ((hB j).subset sdiff_subset) |>.union
      ((hX j).subset sdiff_subset)).isClosed.isOpen_compl
  have hAB : ∀ j, ∀ z ∈ A j, z ∉ B j := fun j z hz hzB =>
    hBP j z hzB p (subset_closure hp) hz.2
  -- near a point of concentration every divisor of `P` is met
  have hbubble : ∀ j, ∀ z ∈ B' j, ∀ r > 0,
      ∀ᶠ n in atTop, ∃ y ∈ closedBall z r ∩ Ω, p ∈ SymmetricProductSpace.points (h j n y) := by
    intro j z hz r hr
    obtain ⟨ρ₁, hρ₁, hρ₁sub⟩ := nhdsWithin_basis_ball.mem_iff.1
      ((hg j z (hBS j (hB' j hz))).preimage_mem_nhdsWithin
        ((SymmetricProductSpace.isOpen_setOf_forall_mem isClosed_closure.isOpen_compl).mem_nhds
          (show g j z ∈ {x | ∀ q ∈ SymmetricProductSpace.points x, q ∈ (closure P)ᶜ} from
            fun q hq hqP => hBP j z (hB' j hz) q hqP hq)))
    obtain ⟨ρ₂, hρ₂, hρ₂sub⟩ := nhds_basis_closedBall.mem_iff.1
      ((hopen j z).mem_nhds (x := z) (by simp))
    set ρ := min r (min (ρ₁ / 2) ρ₂)
    have hρ : 0 < ρ := by positivity
    have hKoff : ∀ y ∈ sphere z ρ ∩ T, y ∈ T \ (B j ∪ X j) ∧
        ∀ q ∈ SymmetricProductSpace.points (g j y), q ∈ (closure P)ᶜ := fun y hy => by
      have hd' : dist y z = ρ := hy.1
      have hne : y ≠ z := fun h' => by rw [h', dist_self] at hd'; exact hρ.ne hd'
      have hy2 := hρ₂sub (mem_closedBall.2
        (hd'.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      have hyX : y ∉ X j := fun h' => hy2 (Or.inr ⟨h', hne⟩)
      refine ⟨⟨hy.2, fun h' => h'.elim (fun h' => hy2 (Or.inl (Or.inr ⟨h', hne⟩))) hyX⟩,
        hρ₁sub ⟨?_, hy.2, hyX⟩⟩
      rw [mem_ball, hd']
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ₁)
    filter_upwards [eventually_exists_mem_of_sphere he (hg' j) (hlim j)
      (fun y hy => (hKoff y hy).1) (fun y hy q hq hqy => (hKoff y hy).2 q hqy hq) (hedge j)
      (hall j) (hmeet j z hz ρ hρ) hp] with n ⟨y, hy, hpy⟩
    exact ⟨y, ⟨closedBall_subset_closedBall (min_le_left _ _) hy.1, hy.2⟩, hpy⟩
  exact sum_ncard_add_le_of_eventually_meet hX hXΩ hA (fun j z hz => hz.1)
    (fun j => (hB j).subset (hB' j)) (fun j => (hB' j).trans (hBS j))
    (fun j z hz hz' => hAB j z hz (hB' j hz'))
    (fun j z hz => hz.elim (fun hz => hcross j z hz.1 hz.2) (hbubble j z)) hm

/-- **The deficit in windows.**  In finitely many windows maps of the strip, holomorphic near
the divisors of `P` in the open strip and without such a divisor on the edges, converge off
finitely many points of concentration and off excluded points `X j` of the edges, and no more than
`m` of their points on the divisor of `p` lie in compact sets of the windows away from the
excluded points.  Then the points of the limits on this divisor and the points `B' j` of
concentration about which divisors of `P` are met together are at most `m`. -/
theorem sum_ncard_add_le_windows [CompactSpace S] {κ W : Type*} [Fintype κ] [UniformSpace W]
    {e : SymmetricProductSpace S d → W} (he : Topology.IsInducing e)
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    {h : κ → ℕ → ℝ × ℝ → SymmetricProductSpace S d}
    (hcont : ∀ j n, ContinuousOn (h j n) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hd : ∀ j n (w : ℂ), w.re ∈ Ioo (0 : ℝ) 1 →
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (h j n ∘ Complex.equivRealProdCLM) w ∧
        ((h j n ∘ Complex.equivRealProdCLM) w ∈ V →
          planeDeriv (h j n ∘ Complex.equivRealProdCLM) w Complex.I =
            Complex.I • planeDeriv (h j n ∘ Complex.equivRealProdCLM) w 1))
    {P : Set S} (hP : IsPreconnected P)
    (hPV : ∀ p ∈ P, ∀ t : Fin d → S, (∃ j, t j = p) → SymmetricProductSpace.mk t ∈ V)
    (hedge : ∀ j n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      ∀ q ∈ P, q ∉ SymmetricProductSpace.points (h j n z))
    (hfin : ∀ j n, ∀ q ∈ P,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ SymmetricProductSpace.points (h j n z)}.Finite)
    {X B : κ → Set (ℝ × ℝ)} (hX : ∀ j, (X j).Finite)
    (hXΩ : ∀ j, Disjoint (X j) (Ioo (0 : ℝ) 1 ×ˢ univ)) (hB : ∀ j, (B j).Finite)
    (hBS : ∀ j, B j ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ X j)
    {g : κ → ℝ × ℝ → SymmetricProductSpace S d}
    (hg : ∀ j, ContinuousOn (g j) (Icc (0 : ℝ) 1 ×ˢ univ \ X j))
    (hlim : ∀ j, TendstoLocallyUniformlyOn (fun n z => e (h j n z)) (fun z => e (g j z)) atTop
      (Icc (0 : ℝ) 1 ×ˢ univ \ (B j ∪ X j)))
    (hBP : ∀ j, ∀ z ∈ B j, ∀ p ∈ closure P, p ∉ SymmetricProductSpace.points (g j z))
    {B' : κ → Set (ℝ × ℝ)} (hB' : ∀ j, B' j ⊆ B j)
    (hmeet : ∀ j, ∀ z ∈ B' j, ∀ δ > 0, ∀ᶠ n in atTop,
      ∃ y ∈ closedBall z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
        ∃ p' ∈ P, p' ∈ SymmetricProductSpace.points (h j n y))
    {p : S} (hp : p ∈ P) {m : ℕ}
    (hm : ∀ K : κ → Set (ℝ × ℝ), (∀ j, IsCompact (K j)) →
      (∀ j, K j ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ X j) → ∀ᶠ n in atTop, ∀ s : Finset (Σ _ : κ, ℝ × ℝ),
        (∀ i ∈ s, i.2 ∈ K i.1 ∩ Ioo (0 : ℝ) 1 ×ˢ univ ∧
          p ∈ SymmetricProductSpace.points (h i.1 n i.2)) → s.card ≤ m)
    (hA : ∀ j, {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      p ∈ SymmetricProductSpace.points (g j z)}.Finite) :
    ∑ j, ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      p ∈ SymmetricProductSpace.points (g j z)}.ncard + (B' j).ncard) ≤ m := by
  classical
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hΩ
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hT
  set A : κ → Set (ℝ × ℝ) := fun j => {z ∈ Ω | p ∈ SymmetricProductSpace.points (g j z)}
  set Φ := Complex.equivRealProdCLM with hΦ
  have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have hTc : IsClosed T := isClosed_Icc.prod isClosed_univ
  have hΩT : Ω ⊆ T := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hg' : ∀ j, ContinuousOn (g j) (T \ (B j ∪ X j)) := fun j =>
    (hg j).mono (sdiff_subset_sdiff_right subset_union_right)
  -- the bad points other than `z` stay away from `z`
  have hopen : ∀ (j : κ) (z : ℝ × ℝ), IsOpen (((A j \ {z}) ∪ (B j \ {z}) ∪ (X j \ {z}))ᶜ) :=
    fun j z => (((hA j).subset sdiff_subset).union ((hB j).subset sdiff_subset) |>.union
      ((hX j).subset sdiff_subset)).isClosed.isOpen_compl
  have hAB : ∀ j, ∀ z ∈ A j, z ∉ B j := fun j z hz hzB =>
    hBP j z hzB p (subset_closure hp) hz.2
  -- crossings of a limit persist
  have hcross : ∀ j, ∀ z ∈ A j, ∀ r > 0,
      ∀ᶠ n in atTop, ∃ y ∈ closedBall z r ∩ Ω, p ∈ SymmetricProductSpace.points (h j n y) := by
    intro j z hz r hr
    obtain ⟨ρ, hρ, hρsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
      (closedBall_mem_nhds z hr) (inter_mem (hΩo.mem_nhds hz.1)
        ((hopen j z).mem_nhds (x := z) (by simp))))
    have hne : z ∉ B j ∪ X j := not_or.2 ⟨hAB j z hz, fun h => disjoint_left.1 (hXΩ j) h hz.1⟩
    have hsub : ∀ w ∈ closedBall (Φ.symm z) ρ, Φ w ∈ closedBall z ρ := fun w hw => by
      simpa [hΦ] using equivRealProd_mem_closedBall hw
    have hoff : ∀ w ∈ closedBall (Φ.symm z) ρ, Φ w ∈ T \ (B j ∪ X j) := fun w hw => by
      refine ⟨hΩT (hρsub (hsub w hw)).2.1, fun hmem => ?_⟩
      by_cases he' : Φ w = z
      · exact hne (he' ▸ hmem)
      · exact (hρsub (hsub w hw)).2.2
          (hmem.elim (fun h => Or.inl (Or.inr ⟨h, he'⟩)) fun h => Or.inr ⟨h, he'⟩)
    have hzz : g j (Φ (Φ.symm z)) = g j z := by rw [Φ.apply_symm_apply]
    have key := eventually_exists_mem_points (l := atTop)
      (f := fun n => h j n ∘ Φ) (g := g j ∘ Φ) (q := fun _ => p) hV hρ
      (p := p) (z₀ := Φ.symm z)
      (by
        obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (g j z)
        rw [Function.comp_apply, hzz, ← ht]
        exact hPV p hp t (SymmetricProductSpace.mem_points_mk.1 (ht.symm ▸ hz.2)))
      (by rw [Function.comp_apply, hzz]; exact hz.2)
      (fun w hw hpw => by
        by_contra hwne
        refine (hρsub (hsub w hw)).2.2
          (Or.inl (Or.inl ⟨⟨(hρsub (hsub w hw)).2.1, hpw⟩, fun h' => hwne ?_⟩))
        rw [mem_singleton_iff] at h'
        rw [← h', Φ.symm_apply_apply])
      ((hg' j).comp Φ.continuous.continuousOn hoff)
      (fun w hw => (tendsto_of_tendstoLocallyUniformlyOn he (hlim j) (hg' j) (hoff w hw)).comp
        (tendsto_fst.prodMk ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ (Φ.continuous.continuousWithinAt) (eventually_nhdsWithin_of_forall hoff)).comp
            tendsto_snd)))
      tendsto_const_nhds
      (Eventually.of_forall fun n w hw => hd j n w
        (by simpa [hΦ, hΩ, Complex.equivRealProdCLM_apply] using
          (hρsub (hsub w (ball_subset_closedBall hw))).2.1.1))
    filter_upwards [key] with n ⟨w, hw, hpw⟩
    exact ⟨Φ w, ⟨(hρsub (hsub w (ball_subset_closedBall hw))).1,
      (hρsub (hsub w (ball_subset_closedBall hw))).2.1⟩, hpw⟩
  exact sum_ncard_add_le_of_all_or_none he hedge
    (fun j n Q hQ hQT hin q hq y hy hqy p' hp' =>
      forall_exists_mem_strip hV (hcont j n) (hd j n) hP hPV (hfin j n) hQ hQT hin hq hy hqy hp')
    hX hXΩ hB hBS hg hlim hBP hB' hmeet hp hm hA fun j z hz hpz => hcross j z ⟨hz, hpz⟩

/-- **Windows that drift apart share no point.**  Of sets with at most `m` points, compact sets
in windows that drift apart eventually see at most `m` points in all. -/
theorem eventually_card_le_of_drift {κ : Type*} [Fintype κ] {c : ℕ → κ → ℝ}
    (hc : Pairwise fun i j => Tendsto (fun n => |c n i - c n j|) atTop atTop)
    {Z : ℕ → Set (ℝ × ℝ)} {m : ℕ} (hm : ∀ n, (Z n).Finite ∧ (Z n).ncard ≤ m)
    {K : κ → Set (ℝ × ℝ)} (hK : ∀ j, IsCompact (K j)) :
    ∀ᶠ n in atTop, ∀ s : Finset (Σ _ : κ, ℝ × ℝ),
      (∀ i ∈ s, i.2 ∈ K i.1 ∧ (i.2.1, i.2.2 + c n i.1) ∈ Z n) → s.card ≤ m := by
  classical
  obtain ⟨R, hR⟩ := ((isCompact_iUnion hK).image continuous_snd).isBounded.subset_closedBall
    (0 : ℝ)
  have hfar : ∀ᶠ n in atTop, ∀ i i', i ≠ i' → 2 * R < |c n i - c n i'| :=
    eventually_all.2 fun i => eventually_all.2 fun i' => by
      by_cases hii : i = i'
      · exact Eventually.of_forall fun n h => absurd hii h
      · exact ((hc hii).eventually_gt_atTop _).mono fun n h _ => h
  filter_upwards [hfar] with n hn s hs
  set Y : (Σ _ : κ, ℝ × ℝ) → ℝ × ℝ := fun i => (i.2.1, i.2.2 + c n i.1) with hY
  have hbd : ∀ i ∈ s, |i.2.2| ≤ R := fun i hi => by
    simpa using hR ⟨i.2, mem_iUnion.2 ⟨i.1, (hs i hi).1⟩, rfl⟩
  have hinj : InjOn Y s := by
    rintro ⟨j, x⟩ hi ⟨j', x'⟩ hi' h
    simp only [hY, Prod.mk.injEq] at h
    obtain rfl : j = j' := by
      by_contra hne
      have h1 := hn j j' hne
      have h2 : c n j - c n j' = x'.2 - x.2 := by linarith [h.2]
      rw [h2] at h1
      linarith [abs_sub x'.2 x.2, hbd _ hi, hbd _ hi']
    simp only [add_left_inj] at h
    rw [Prod.ext h.1 h.2]
  rw [← Finset.card_image_of_injOn hinj, ← ncard_coe_finset]
  refine (ncard_le_ncard (fun z hz => ?_) (hm n).1).trans (hm n).2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
  exact (hs i hi).2

/-- **The deficit.**  Points of the limits on the divisor of `p` and points of concentration
about which divisors of `P` are met together are no more than a bound on the points of the
strips on the divisors. -/
theorem sum_ncard_add_le [CompactSpace S] {κ W : Type*} [Fintype κ] [UniformSpace W]
    {e : SymmetricProductSpace S d → W} (he : Topology.IsInducing e)
    {a b : Fin d → Set S} {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    {f : ℕ → ℝ × ℝ → SymmetricProductSpace S d}
    {J : ℕ → ℝ × ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hf : ∀ n, IsStripSolution (torus b) (torus a) (J n) univ (f n))
    (hJ : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ V, ∀ ξ : Fin d → ℂ,
      J n z x ξ = Complex.I • ξ)
    {P : Set S} (hP : IsPreconnected P)
    (hPV : ∀ p ∈ P, ∀ t : Fin d → S, (∃ j, t j = p) → SymmetricProductSpace.mk t ∈ V)
    (hPab : ∀ p ∈ P, ∀ k, p ∉ a k ∧ p ∉ b k) {m : ℕ}
    (hm : ∀ n, ∀ p ∈ P,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ SymmetricProductSpace.points (f n z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          p ∈ SymmetricProductSpace.points (f n z)}.ncard ≤ m)
    {c : ℕ → κ → ℝ} (hc : Pairwise fun i j => Tendsto (fun n => |c n i - c n j|) atTop atTop)
    {B : κ → Set (ℝ × ℝ)} (hB : ∀ j, (B j).Finite)
    (hBS : ∀ j, B j ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    {g : κ → ℝ × ℝ → SymmetricProductSpace S d}
    (hg : ∀ j, ContinuousOn (g j) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : ∀ j, TendstoLocallyUniformlyOn (fun n z => e (shiftTime (f n) (c n j) z))
      (fun z => e (g j z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B j))
    (hBP : ∀ j, ∀ z ∈ B j, ∀ p ∈ closure P, p ∉ SymmetricProductSpace.points (g j z))
    {B' : κ → Set (ℝ × ℝ)} (hB' : ∀ j, B' j ⊆ B j)
    (hmeet : ∀ j, ∀ z ∈ B' j, ∀ δ > 0, ∀ᶠ n in atTop,
      ∃ y ∈ closedBall z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
        ∃ p' ∈ P, p' ∈ SymmetricProductSpace.points (shiftTime (f n) (c n j) y))
    {p : S} (hp : p ∈ P)
    (hA : ∀ j, {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      p ∈ SymmetricProductSpace.points (g j z)}.Finite) :
    ∑ j, ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      p ∈ SymmetricProductSpace.points (g j z)}.ncard + (B' j).ncard) ≤ m := by
  classical
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hΩ
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hT
  refine sum_ncard_add_le_windows he hV (h := fun j n => shiftTime (f n) (c n j))
    (fun j n => ?_) (fun j n w hw => mdifferentiableAt_shiftTime (hf n) (hJ n) _ hw) hP hPV
    (fun j n z hz hzΩ q hq hqz => ?_) (fun j n q hq => ?_) (X := fun _ => ∅)
    (fun _ => finite_empty) (fun _ => empty_disjoint _) hB
    (fun j => by rw [sdiff_empty]; exact hBS j) (fun j => by rw [sdiff_empty]; exact hg j)
    (fun j => by rw [union_empty]; exact hlim j) hBP hB' hmeet hp (fun K hK hKT => ?_) hA
  · exact ((hf n).contMDiffOn.continuousOn.mono (t := T) fun x hx => ⟨mem_univ _, hx⟩).comp
      (f := fun y : ℝ × ℝ => (y.1, y.2 + c n j)) (Continuous.continuousOn (by fun_prop))
        fun x hx => ⟨hx.1, mem_univ _⟩
  · -- no divisor of `P` on the two edges
    have : z.1 = 0 ∨ z.1 = 1 := by
      by_contra h
      push Not at h
      exact hzΩ ⟨⟨hz.1.1.lt_of_ne h.1.symm, hz.1.2.lt_of_ne h.2⟩, mem_univ _⟩
    rcases this with h | h
    · obtain ⟨t, ht, htv⟩ := (hf n).edge_zero (z.2 + c n j) (mem_univ _)
      rw [shiftTime, h, ← htv] at hqz
      obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hqz
      exact (hPab q hq k).2 (hk ▸ ht k)
    · obtain ⟨t, ht, htv⟩ := (hf n).edge_one (z.2 + c n j) (mem_univ _)
      rw [shiftTime, h, ← htv] at hqz
      obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hqz
      exact (hPab q hq k).1 (hk ▸ ht k)
  · refine ((hm n q hq).1.preimage (f := fun z : ℝ × ℝ => (z.1, z.2 + c n j)) ?_).subset
      fun z hz => ⟨⟨hz.1.1, mem_univ _⟩, hz.2⟩
    intro x _ x' _ hxx
    simp only [Prod.mk.injEq, add_left_inj] at hxx
    exact Prod.ext hxx.1 hxx.2
  · exact (eventually_card_le_of_drift hc (fun n => hm n p hp) hK).mono fun n hn s hs =>
      hn s fun i hi => ⟨(hs i hi).1.1, ⟨(hs i hi).1.2.1, mem_univ _⟩, (hs i hi).2⟩

end FloerAnalysis.Bubble
