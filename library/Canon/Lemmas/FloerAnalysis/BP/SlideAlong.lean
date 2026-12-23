/-
Sliding the first circle that an arc meets over the circle at the start of the arc.
-/
import Canon.Lemmas.FloerAnalysis.BP.SlideComponents
import Canon.Lemmas.FloerAnalysis.BP.SlideCurves
import Canon.Lemmas.FloerAnalysis.BP.WithLower
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# A handleslide along an arc

An arc from a lower circle that is transverse to the lower circles and avoids the upper circles
and the marked points carries the first lower circle it meets over its starting circle.  The new
circle is transverse to the upper circles and to the arc, avoids the marked points and the part of
the arc behind the starting circle, and the arc then meets the lower circles once less.  Marked
points that lie one in each piece off the circles still do so.

## Main results

* `FloerAnalysis.BP.finite_arcCrossings`: an arc meets the lower circles finitely often.
* `FloerAnalysis.BP.exists_slide_first`: the handleslide.
-/

open Set Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.BP

/-- A point of a circle of radius `1 / 4` is the start of a radius. -/
theorem exists_rayPoint_zero_eq {w z : ℂ} (h : z ∈ Metric.sphere w (1 / 4)) :
    ∃ s : ℝ, rayPoint w s 0 = z := by
  refine ⟨arg (z - w), ?_⟩
  have h' : ‖z - w‖ = 1 / 4 := mem_sphere_iff_norm.1 h
  have := norm_mul_exp_arg_mul_I (z - w)
  rw [h'] at this
  rw [rayPoint, add_zero, this, add_sub_cancel]

theorem rayPoint_zero_mem_sphere (w : ℂ) (s : ℝ) : rayPoint w s 0 ∈ Metric.sphere w (1 / 4) := by
  rw [mem_sphere_iff_norm, norm_rayPoint_sub w s (by norm_num), add_zero]

/-- Radii about one centre that share a point have one start. -/
theorem rayPoint_zero_eq_of_eq {w : ℂ} {r r' τ τ' : ℝ} (hτ : -(1 / 4) < τ) (hτ' : -(1 / 4) < τ')
    (h : rayPoint w r τ = rayPoint w r' τ') : rayPoint w r 0 = rayPoint w r' 0 := by
  have hn := congrArg (fun z => ‖z - w‖) h
  simp only [norm_rayPoint_sub w r hτ.le, norm_rayPoint_sub w r' hτ'.le] at hn
  obtain rfl : τ = τ' := by linarith
  simp only [rayPoint, add_right_inj] at h ⊢
  rw [mul_left_cancel₀ (by exact_mod_cast (by linarith : 1 / 4 + τ ≠ 0)) h]

/-- Points outside a finite set are traded injectively for a finite set with one point more. -/
theorem ncard_union_range_add_one {A T : Set ℝ} (hA : A.Finite) (hT : T.Finite) {b : ℝ}
    (hb : b ∉ T) {F : T → ℝ} (hF : Injective F) (h1 : Disjoint A (range F))
    (h2 : Disjoint A (insert b T)) :
    (A ∪ range F).ncard + 1 = (A ∪ insert b T).ncard := by
  have : Finite T := hT.to_subtype
  rw [ncard_union_eq h1 hA (finite_range F), ncard_union_eq h2 hA (hT.insert b),
    ncard_insert_of_notMem hb hT, ncard_range_of_injective hF, Nat.card_coe_set_eq, add_assoc]

variable {D : PointedDiagram} {Z : Set D.Surface} {i : Fin D.d} {η : ℝ → D.Surface}

/-- The outer circle of smooth pants, run once round, is a smoothly embedded circle. -/
theorem exists_outerCircle {U : Set ℂ} {P : ℂ → D.Surface} (hU : IsOpen U)
    (hSU : Metric.sphere (0 : ℂ) 3 ⊆ U) (hinj : InjOn P U)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) :
    ∃ c : Circle → D.Surface, (fun θ : ℝ => c (Circle.exp θ)) = (fun θ => P (circleMap 0 3 θ)) ∧
      range c = P '' Metric.sphere 0 3 ∧ Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
      ∀ θ, curveVelocity (fun φ => P (circleMap 0 3 φ)) θ =
        HeegaardFloer.velocity c (Circle.exp θ) := by
  have hcmS : ∀ θ, circleMap 0 3 θ ∈ Metric.sphere (0 : ℂ) 3 :=
    circleMap_mem_sphere 0 (by norm_num)
  set c : Circle → D.Surface := fun u => P (3 * (u : ℂ)) with hcdef
  have hcexp : (fun θ : ℝ => c (Circle.exp θ)) = fun θ => P (circleMap 0 3 θ) := funext fun θ => by
    simp [hcdef, circleMap]
  have hcrange : range c = P '' Metric.sphere 0 3 := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨3 * (u : ℂ), ?_, rfl⟩
      rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, mul_one]
      norm_num
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z / 3, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [norm_div, mem_sphere_zero_iff_norm.1 hz]; norm_num
      · simp only [hcdef]
        congr 1
        field_simp
  have hcsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) := by
    rw [hcexp]
    exact hsm.comp_contMDiff (contDiff_circleMap 0 3).contMDiff fun θ => hSU (hcmS θ)
  have hcvel : ∀ θ, curveVelocity (fun φ => P (circleMap 0 3 φ)) θ =
      HeegaardFloer.velocity c (Circle.exp θ) := fun θ => by
    rw [← hcexp]
    exact RegionIndex.curveVelocity_comp_exp (hcsm.of_le (by simp)) θ
  have hcemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
    refine HeegaardFloer.SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
      (fun x => by rw [mfderiv_id]; exact injective_id) (fun _ => rfl) (fun u v e => ?_) hcsm
      fun u => ?_
    · refine Subtype.ext (mul_left_cancel₀ (three_ne_zero : (3 : ℂ) ≠ 0) ?_)
      exact hinj (hSU (by simp [Circle.norm_coe]))
        (hSU (by simp [Circle.norm_coe])) e
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      show HeegaardFloer.velocity c (Circle.exp θ) ≠ 0
      rw [← hcvel θ]
      show curveVelocity (P ∘ circleMap 0 3) θ ≠ 0
      rw [curveVelocity_comp ((hsm.contMDiffAt (hU.mem_nhds
        (hSU (hcmS θ)))).mdifferentiableAt (by simp)) (hasDerivAt_circleMap 0 3 θ)]
      intro h0
      exact mul_ne_zero (by simp [circleMap]) I_ne_zero
        ((hd _ (hSU (hcmS θ))) (h0.trans (map_zero _).symm))
  exact ⟨c, hcexp, hcrange, hcemb, hcvel⟩

/-- Replacing the lower circle `j` gives a lower family when the new circle is embedded, misses
the other lower circles and the basepoints, crosses the upper circles transversely and leaves one
basepoint in each component. -/
theorem isLowerFamily_update {j : Fin D.d} {c : Circle → D.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hcl : ∀ l, l ≠ j → Disjoint (range c) (range (D.lower l)))
    (htrans : ∀ u l v, c u = D.upper l v →
      signedArea (HeegaardFloer.velocity c u) (HeegaardFloer.velocity (D.upper l) v) ≠ 0)
    (hw : ∀ m, D.w m ∉ range c)
    (hcomp : ∀ p ∉ ⋃ l, range (update D.lower j c l),
      ∃! m, D.w m ∈ connectedComponentIn (⋃ l, range (update D.lower j c l))ᶜ p) :
    IsLowerFamily D (update D.lower j c) := by
  refine ⟨fun l => ?_, fun l l' hll' => ?_, fun l l' u v huv => ?_, fun m hm => ?_, hcomp⟩
  · rcases eq_or_ne l j with rfl | hl
    · rwa [update_self]
    · rw [update_of_ne hl]; exact D.lower_isSmoothEmbedding l
  · rcases eq_or_ne l j with rfl | hl
    · rw [update_self, update_of_ne hll'.symm]; exact hcl l' hll'.symm
    · rcases eq_or_ne l' j with rfl | hl'
      · rw [update_self, update_of_ne hl]; exact (hcl l hl).symm
      · rw [update_of_ne hl, update_of_ne hl']; exact D.lower_disjoint hll'
  · rcases eq_or_ne l j with rfl | hl
    · rw [update_self] at huv ⊢
      rw [← signedArea_eq_im]
      exact htrans u l' v huv
    · rw [update_of_ne hl] at huv ⊢
      exact D.transverse l l' u v huv
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    rcases eq_or_ne l j with rfl | hlj
    · exact hw m (by rwa [update_self] at hl)
    · exact D.w_notMem m (Or.inl (mem_iUnion.2 ⟨l, by rwa [update_of_ne hlj] at hl⟩))

/-- A clearing arc meets the lower circles in finitely many parameters. -/
theorem finite_arcCrossings (h : IsClearingArc D Z i η) : (arcCrossings D η).Finite := by
  refine (finite_iUnion fun l => ((finite_transverse_crossings
    (TorusChart.circle_facts (D.lower_isSmoothEmbedding l)).2.1 h.contMDiff
    (isCompact_Icc (a := -Real.pi) (b := Real.pi)) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    fun s _ t ht e => ?_).image Prod.snd)).subset ?_
  · rw [RegionIndex.curveVelocity_comp_exp
      ((TorusChart.circle_facts (D.lower_isSmoothEmbedding l)).2.1.of_le (by simp))]
    exact h.transverse l _ t ht e
  · rintro t ⟨ht, hmem⟩
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hmem
    refine mem_iUnion.2 ⟨l, (arg (u : ℂ), t), ⟨⟨⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩,
      ht.1.le, ht.2⟩, ?_⟩, rfl⟩
    show D.lower l (Circle.exp (arg (u : ℂ))) = η t
    rw [Circle.exp_arg, hu]

/-- At a meeting point of a lower circle with the upper ones some upper curve crosses the circle,
read by `γ`, to the left. -/
theorem exists_upperCrossing {γ : ℝ → D.Surface} {l₀ : Fin D.d}
    (hrange : range γ = range (D.lower l₀))
    (hvel : ∀ t, ∃ m : ℝ, m ≠ 0 ∧ ∃ u, γ t = D.lower l₀ u ∧
      curveVelocity γ t = m • HeegaardFloer.velocity (D.lower l₀) u)
    {K : Set D.Surface} (hK : IsClosed K) (hKd : Disjoint K (⋃ l, range (D.upper l)))
    {p : D.Surface} (hp : p ∈ (⋃ l, range (D.upper l)) ∩ range (D.lower l₀)) :
    ∃ (r : ℝ) (β : ℝ → D.Surface), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ β ∧ β 0 = p ∧ β 0 = γ r ∧
      0 < signedArea (curveVelocity γ r) (curveVelocity β 0) ∧
      (∀ t, ∃ m : ℝ, m ≠ 0 ∧ ∃ l u, β t = D.upper l u ∧
        curveVelocity β t = m • HeegaardFloer.velocity (D.upper l) u) ∧
      ∀ δ > 0, ∀ᶠ x in 𝓝 p, x ∈ (⋃ l, range (D.upper l)) ∪ K → x ∈ β '' Ioo (-δ) δ := by
  obtain ⟨hpu, hpl⟩ := hp
  obtain ⟨l, s, hs⟩ := mem_iUnion.1 hpu
  obtain ⟨r, hr⟩ : p ∈ range γ := hrange ▸ hpl
  obtain ⟨m, hm, u, hu, hmu⟩ := hvel r
  have hne : signedArea (HeegaardFloer.velocity (D.upper l) s) (-curveVelocity γ r) ≠ 0 := by
    rw [hmu, ← neg_one_smul ℝ, smul_smul, signedArea_smul_snd, signedArea_swap, signedArea_eq_im]
    exact mul_ne_zero (by simpa using hm) (neg_ne_zero.2
      (D.transverse l₀ l u s (hu.symm.trans (hr.trans hs.symm))))
  obtain ⟨β, hβ, -, -, -, -, hβ0, hβpos, hβvel, hβcov⟩ :=
    exists_circleParam (D.upper_isSmoothEmbedding l) 0 hne
  refine ⟨r, β, hβ, hβ0.trans hs, hβ0.trans (hs.trans hr.symm), ?_, fun t => ?_, fun δ hδ => ?_⟩
  · rw [← neg_one_smul ℝ, signedArea_smul_snd, signedArea_swap] at hβpos
    linarith
  · obtain ⟨m', hm', u', h1, h2⟩ := hβvel t
    exact ⟨m', hm', l, u', h1, h2⟩
  · have hC : IsClosed ((⋃ l' ∈ {l' | l' ≠ l}, range (D.upper l')) ∪ K) :=
      ((Set.toFinite _).isClosed_biUnion fun l' _ => (isCompact_range
        (D.upper_isSmoothEmbedding l').isEmbedding.continuous).isClosed).union hK
    have hpC : p ∉ (⋃ l' ∈ {l' | l' ≠ l}, range (D.upper l')) ∪ K := by
      rintro (h | h)
      · obtain ⟨l', hl', h'⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (D.upper_disjoint hl') h' ⟨s, hs⟩
      · exact disjoint_left.1 hKd h hpu
    have hcov := hβcov δ hδ
    rw [hs, zero_sub, zero_add] at hcov
    filter_upwards [hC.isOpen_compl.mem_nhds hpC, hcov] with x hx hxc
    rintro (h | h)
    · obtain ⟨l', hl'⟩ := mem_iUnion.1 h
      by_cases e : l' = l
      · exact hxc (e ▸ hl')
      · exact absurd (Or.inl (mem_iUnion₂.2 ⟨l', e, hl'⟩)) hx
    · exact absurd (Or.inr h) hx

set_option maxHeartbeats 400000 in -- one long construction
/-- **The slide.**  The first lower circle `j` that a clearing arc meets is slid over the circle
`i` at its start along the arc.  The marked points, the upper circles and the rest of the arc are
respected, and the arc meets the new lower circles once less. -/
theorem exists_slide_first (hZ : IsClosed Z) (hZl : Disjoint Z (⋃ l, range (D.lower l)))
    (h : IsClearingArc D Z i η) {a : ℝ} (ha : a ≤ 0) (hinj : InjOn η (Icc a 1))
    (hback : ∀ t ∈ Ico a 0, η t ∉ ⋃ l, range (D.lower l))
    {b : ℝ} (hb : IsLeast (arcCrossings D η) b) :
    ∃ (j : Fin D.d) (c : Circle → D.Surface), j ≠ i ∧ η b ∈ range (D.lower j) ∧
      ∃ hc : IsLowerFamily D (update D.lower j c),
        Disjoint Z (⋃ l, range (update D.lower j c l)) ∧
        IsClearingArc (withLower D _ hc) Z i η ∧
        IsSmoothHandleslide (range D.w ∪ Z) D.lower (update D.lower j c) ∧
        (∀ t ∈ Ico a 0, η t ∉ ⋃ l, range (update D.lower j c l)) ∧
        (∀ (k : ℕ) (v : Fin k → D.Surface), (∀ m, v m ∈ range D.w ∪ Z) →
          (∀ q ∉ ⋃ l, range (D.lower l),
            ∃! m, v m ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ q) →
          ∀ q ∉ ⋃ l, range (update D.lower j c l),
            ∃! m, v m ∈ connectedComponentIn (⋃ l, range (update D.lower j c l))ᶜ q) ∧
        (arcCrossings (withLower D _ hc) η).ncard + 1 = (arcCrossings D η).ncard := by
  classical
  obtain ⟨⟨⟨hb0, hb1⟩, hbmem⟩, hbleast⟩ := hb
  obtain ⟨j, hj⟩ := mem_iUnion.1 hbmem
  have hbne : b < 1 := lt_of_le_of_ne hb1 fun e => h.end_notMem (e ▸ hbmem)
  have hij : j ≠ i := fun e => h.only_start b ⟨hb0, hb1⟩ (e ▸ hj)
  have hfin := finite_arcCrossings h
  have hlc : ∀ l, IsClosed (range (D.lower l)) := fun l =>
    (isCompact_range (D.lower_isSmoothEmbedding l).isEmbedding.continuous).isClosed
  have huc : IsClosed (⋃ l, range (D.upper l)) := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (D.upper_isSmoothEmbedding l).isEmbedding.continuous).isClosed
  -- the end of the first stretch
  obtain ⟨M, ⟨hMmem, hMle⟩⟩ := ((hfin.inter_of_left (Ioi b)).union (finite_singleton 1)).isCompact
    |>.exists_isLeast ⟨1, Or.inr rfl⟩
  have hbM : b < M := hMmem.elim (fun h => h.2) fun h => (mem_singleton_iff.1 h) ▸ hbne
  have hM1 : M ≤ 1 := hMle (Or.inr rfl)
  set δ : ℝ := (M - b) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hgap : ∀ t ∈ Ioc b (b + δ), η t ∉ ⋃ l, range (D.lower l) := fun t ht hm => by
    have := hMle (Or.inl ⟨⟨⟨hb0.trans ht.1, by linarith [ht.2]⟩, hm⟩, ht.1⟩)
    linarith [ht.2]
  have hlate : ∀ t ∈ arcCrossings D η, b < t → b + δ < t ∧ t < 1 := fun t ht htb =>
    ⟨by linarith [hMle (Or.inl ⟨ht, htb⟩)],
      lt_of_le_of_ne ht.1.2 fun e => h.end_notMem (e ▸ ht.2)⟩
  have hbefore : ∀ t ∈ Ioo 0 b, η t ∉ ⋃ l, range (D.lower l) := fun t ht hm =>
    absurd (hbleast ⟨⟨ht.1, (ht.2.le.trans hb1)⟩, hm⟩) (not_le.2 ht.2)
  -- the circles and the arc
  obtain ⟨s₀, hs₀⟩ := h.start
  obtain ⟨s₁, hs₁⟩ := hj
  set σ : ℝ → D.Surface := fun x => η (-(b / 2) + 2 * b * x) with hσdef
  have hσ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ σ :=
    h.contMDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  have hσv : ∀ x, curveVelocity σ x = (2 * b) • curveVelocity η (-(b / 2) + 2 * b * x) := fun x =>
    curveVelocity_affine (h.contMDiff.mdifferentiableAt (by simp))
  have hσI : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), -(b / 2) + 2 * b * x ∈ Icc 0 b := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have h14 : -(b / 2) + 2 * b * (1 / 4) = 0 := by ring
  have h34 : -(b / 2) + 2 * b * (3 / 4) = b := by ring
  have h2b : (2 * b : ℝ) ≠ 0 := by positivity
  obtain ⟨γ₀, hγ₀, hp₀, hn₀, hi₀, hr₀, h00, hpos₀, hvel₀, -⟩ :=
    exists_circleParam (D.lower_isSmoothEmbedding i) (s₀ := s₀) 0 (v := curveVelocity σ (1 / 4))
      (by rw [hσv, h14, signedArea_smul_snd]
          exact mul_ne_zero h2b (h.transverse i s₀ 0 ⟨le_rfl, zero_le_one⟩ hs₀))
  obtain ⟨γ₁, hγ₁, hp₁, hn₁, hi₁, hr₁, h10, hpos₁, hvel₁, -⟩ :=
    exists_circleParam (D.lower_isSmoothEmbedding j) (s₀ := s₁) Real.pi
      (v := -curveVelocity σ (3 / 4))
      (by rw [hσv, h34, ← neg_one_smul ℝ, smul_smul, signedArea_smul_snd]
          exact mul_ne_zero (mul_ne_zero (by norm_num) h2b)
            (h.transverse j s₁ b ⟨hb0.le, hb1⟩ hs₁))
  rw [← neg_one_smul ℝ, signedArea_smul_snd] at hpos₁
  have hσlow : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), ∀ l, σ x ∈ range (D.lower l) →
      x = 1 / 4 ∧ l = i ∨ x = 3 / 4 ∧ l = j := fun x hx l hl => by
    obtain ⟨h1, h2⟩ := hσI x hx
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact absurd (mem_iUnion.2 ⟨l, hl⟩) (hbefore _ ⟨h1, h2⟩)
      · refine Or.inr ⟨mul_left_cancel₀ h2b (by linarith), by_contra fun e => ?_⟩
        simp only [hσdef, h2] at hl
        exact disjoint_left.1 (D.lower_disjoint e) hl ⟨s₁, hs₁⟩
    · refine Or.inl ⟨mul_left_cancel₀ h2b (by linarith), by_contra fun e => ?_⟩
      simp only [hσdef, ← h1] at hl
      exact disjoint_left.1 (D.lower_disjoint e) hl ⟨s₀, hs₀⟩
  -- where the chart may go and what it must follow
  set others : Set D.Surface := ⋃ l ∈ {l | l ≠ i ∧ l ≠ j}, range (D.lower l) with hothers
  set O : Set D.Surface := (range D.w ∪ Z ∪ others)ᶜ with hOdef
  have hO : IsOpen O := (((finite_range D.w).isClosed.union hZ).union
    ((Set.toFinite _).isClosed_biUnion fun l _ => hlc l)).isOpen_compl
  have hcircO : ∀ l, l = i ∨ l = j → range (D.lower l) ⊆ O := fun l hl x hx => by
    rintro ((⟨m, rfl⟩ | hxZ) | hxo)
    · exact D.w_notMem m (Or.inl (mem_iUnion.2 ⟨l, hx⟩))
    · exact disjoint_left.1 hZl hxZ (mem_iUnion.2 ⟨l, hx⟩)
    · obtain ⟨l', ⟨h1, h2⟩, hl'⟩ := mem_iUnion₂.1 hxo
      exact disjoint_left.1 (D.lower_disjoint
        (show l ≠ l' by rintro rfl; exact hl.elim h1 h2)) hx hl'
  have hOσ : σ '' Icc (1 / 4) (3 / 4) ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩ (hm | hxo)
    · exact h.marked_notMem _ ⟨(hσI x hx).1, (hσI x hx).2.trans_lt hbne⟩ hm
    · obtain ⟨l, ⟨h1, h2⟩, hl⟩ := mem_iUnion₂.1 hxo
      exact (hσlow x hx l hl).elim (fun e => h1 e.2) fun e => h2 e.2
  set late : Set D.Surface := η '' Icc (b + δ) 1 with hlatedef
  have hlate_sub : Icc (b + δ) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
  have hlatec : IsClosed late :=
    (isCompact_Icc.image h.contMDiff.continuous).isClosed
  have hlateu : Disjoint late (⋃ l, range (D.upper l)) := disjoint_left.2 <| by
    rintro _ ⟨t, ht, rfl⟩
    exact h.upper_notMem t (hlate_sub ht)
  set B : Set D.Surface := (⋃ l, range (D.upper l)) ∪ late with hBdef
  have hBσ : Disjoint B (σ '' Icc (1 / 4) (3 / 4)) := disjoint_right.2 <| by
    rintro _ ⟨x, hx, rfl⟩ (hu | ⟨t, ht, e⟩)
    · exact h.upper_notMem _ ⟨(hσI x hx).1, (hσI x hx).2.trans hb1⟩ hu
    · have := h.injOn (hlate_sub ht) ⟨(hσI x hx).1, (hσI x hx).2.trans hb1⟩ e
      linarith [ht.1, (hσI x hx).2]
  -- the crossing curves
  have hPfin : ∀ l, ((⋃ m, range (D.upper m)) ∩ range (D.lower l)).Finite := fun l =>
    (finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses).subset
      fun x hx => ⟨mem_iUnion.2 ⟨l, hx.2⟩, hx.1⟩
  set T₁ : Set ℝ := {t ∈ arcCrossings D η | b < t ∧ η t ∈ range (D.lower j)} with hT₁
  have hT₁fin : T₁.Finite := hfin.subset fun t ht => ht.1
  choose r₀ β₀ hβ₀ hβ₀p hβ₀0 hβ₀pos hβ₀vel hβ₀cov using
    fun p : ↥((⋃ m, range (D.upper m)) ∩ range (D.lower i)) =>
      exists_upperCrossing hr₀ hvel₀ hlatec hlateu p.2
  choose r₁ β₁ hβ₁ hβ₁p hβ₁0 hβ₁pos hβ₁vel hβ₁cov using
    fun p : ↥((⋃ m, range (D.upper m)) ∩ range (D.lower j)) =>
      exists_upperCrossing hr₁ hvel₁ hlatec hlateu p.2
  have hηcross : ∀ t : T₁, ∃ (r m : ℝ), m ≠ 0 ∧ γ₁ r = η t ∧
      |m| ≤ min ((t : ℝ) - (b + δ)) (1 - t) ∧
      0 < m * signedArea (curveVelocity γ₁ r) (curveVelocity η t) := by
    rintro ⟨t, htc, htb, htj⟩
    obtain ⟨r, hr⟩ : η t ∈ range γ₁ := hr₁ ▸ htj
    obtain ⟨m', hm', u, hu, hmu⟩ := hvel₁ r
    obtain ⟨hl1, hl2⟩ := hlate t htc htb
    have hne : signedArea (curveVelocity γ₁ r) (curveVelocity η t) ≠ 0 := by
      rw [hmu, signedArea_smul_left]
      exact mul_ne_zero hm' (h.transverse j u t (Ioc_subset_Icc_self htc.1) (hu ▸ hr))
    obtain ⟨m, hm, hle, hp⟩ := exists_factor_pos hne
      (ρ := min (t - (b + δ)) (1 - t)) (lt_min (by linarith) (by linarith))
    exact ⟨r, m, hm, hr, hle, hp⟩
  choose r₂ m₂ hm₂ hr₂ hm₂le hm₂pos using hηcross
  have hηpar : ∀ (t : T₁) (τ : ℝ), τ ∈ Icc (-(1 / 20) : ℝ) (1 / 20) →
      (t : ℝ) + m₂ t * τ ∈ Ioo (b + δ) 1 := fun t τ hτ => by
    obtain ⟨h1, h2⟩ := le_min_iff.1 (hm₂le t)
    have h3 : |m₂ t * τ| ≤ |m₂ t| * (1 / 20) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 hτ) (abs_nonneg _)
    have h4 := abs_pos.2 (hm₂ t)
    constructor <;> linarith [(abs_le.1 h3).1, (abs_le.1 h3).2]
  have hηv : ∀ (t : T₁) (τ : ℝ), curveVelocity (fun τ => η (t + m₂ t * τ)) τ =
      m₂ t • curveVelocity η (t + m₂ t * τ) := fun t τ =>
    curveVelocity_affine (h.contMDiff.mdifferentiableAt (by simp))
  set β : (↥((⋃ m, range (D.upper m)) ∩ range (D.lower j)) ⊕ T₁) → ℝ → D.Surface :=
    Sum.elim β₁ fun t τ => η (t + m₂ t * τ) with hβdef
  set r : (↥((⋃ m, range (D.upper m)) ∩ range (D.lower j)) ⊕ T₁) → ℝ := Sum.elim r₁ r₂
  have : Finite ↥((⋃ m, range (D.upper m)) ∩ range (D.lower i)) := (hPfin i).to_subtype
  have : Finite ↥((⋃ m, range (D.upper m)) ∩ range (D.lower j)) := (hPfin j).to_subtype
  have : Finite T₁ := hT₁fin.to_subtype
  have hdisβ : Pairwise fun k k' => β k 0 ≠ β k' 0 := by
    intro k k' hne e
    rcases k with p | t <;> rcases k' with p' | t' <;>
      simp only [hβdef, Sum.elim_inl, Sum.elim_inr, hβ₁p, mul_zero, add_zero] at e
    · exact hne (congrArg _ (Subtype.ext e))
    · exact h.upper_notMem t' (Ioc_subset_Icc_self t'.2.1.1) (e ▸ p.2.1)
    · exact h.upper_notMem t (Ioc_subset_Icc_self t.2.1.1) (e ▸ p'.2.1)
    · exact hne (congrArg _ (Subtype.ext (h.injOn (Ioc_subset_Icc_self t.2.1.1)
        (Ioc_subset_Icc_self t'.2.1.1) e)))
  obtain ⟨W, Φ, hW, hEW, Φinj, hsm, hd, hWO, hΦ0, hΦ1, hΦσ, hout₀, hout₁, hon₀, hon₁, honly⟩ :=
    exists_eyeglassChart hγ₀ hp₀ hn₀ hi₀ hγ₁ hp₁ hn₁ hi₁
      (by rw [hr₀, hr₁]; exact D.lower_disjoint hij.symm) hσ
      (fun x hx y hy e => by
        have := h.injOn ⟨(hσI x hx).1, (hσI x hx).2.trans hb1⟩
          ⟨(hσI y hy).1, (hσI y hy).2.trans hb1⟩ e
        exact mul_left_cancel₀ h2b (by linarith))
      (fun x hx => by
        rw [hσv]
        exact smul_ne_zero h2b
          (h.velocity_ne _ ⟨(hσI x hx).1, (hσI x hx).2.trans hb1⟩))
      (by rw [h00, hs₀]; simp only [hσdef, h14]) (by rw [h10, hs₁]; simp only [hσdef, h34])
      (fun x hx => by
        rw [hr₀, hr₁]
        rintro (hl | hl) <;> rcases hσlow x (Ioo_subset_Icc_self hx) _ hl with e | e
        all_goals linarith [hx.1, hx.2, e.1])
      hpos₀ (by linarith)
      hO (hr₀.trans_subset (hcircO i (Or.inl rfl))) (hr₁.trans_subset (hcircO j (Or.inr rfl)))
      hOσ (huc.union hlatec) hBσ (b₀ := β₀) (r₀ := r₀) (b₁ := β) (r₁ := r)
      hβ₀ hβ₀0 hβ₀pos (fun p p' hne e => hne (Subtype.ext (by rwa [hβ₀p, hβ₀p] at e)))
      (fun p => Eventually.of_forall fun t => by
        obtain ⟨_, _, l, u, e, -⟩ := hβ₀vel p t
        exact Or.inl (mem_iUnion.2 ⟨l, u, e.symm⟩))
      (fun q hq => by
        rcases hq with ⟨hu | ⟨t, ht, rfl⟩, hq⟩
        · exact ⟨⟨q, hu, hr₀ ▸ hq⟩, hβ₀p _, hβ₀cov ⟨q, hu, hr₀ ▸ hq⟩⟩
        · exact absurd (hr₀ ▸ hq) (h.only_start t ⟨by linarith [ht.1], ht.2⟩))
      (fun k => k.rec hβ₁ fun t =>
        h.contMDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff)
      (fun k => k.rec hβ₁0 fun t => by
        simp only [hβdef, r, Sum.elim_inr, mul_zero, add_zero]; exact (hr₂ t).symm)
      (fun k => k.rec hβ₁pos fun t => by
        show 0 < signedArea (curveVelocity γ₁ (r₂ t))
          (curveVelocity (fun τ => η (t + m₂ t * τ)) 0)
        rw [hηv, signedArea_smul_snd, mul_zero, add_zero]
        exact hm₂pos t)
      hdisβ
      (fun k => k.rec
        (fun p => Eventually.of_forall fun t => by
          obtain ⟨_, _, l, u, e, -⟩ := hβ₁vel p t
          exact Or.inl (mem_iUnion.2 ⟨l, u, e.symm⟩))
        fun t => by
          filter_upwards [Icc_mem_nhds (a := (-(1 / 20) : ℝ)) (b := 1 / 20) (by norm_num)
            (by norm_num)] with τ hτ
          exact Or.inr ⟨_, Ioo_subset_Icc_self (hηpar t τ hτ), rfl⟩)
      (fun q hq => by
        rcases hq with ⟨hu | ⟨t, ht, rfl⟩, hq⟩
        · exact ⟨Sum.inl ⟨q, hu, hr₁ ▸ hq⟩, hβ₁p _, hβ₁cov ⟨q, hu, hr₁ ▸ hq⟩⟩
        · have htc : t ∈ arcCrossings D η :=
            ⟨⟨by linarith [ht.1], ht.2⟩, mem_iUnion.2 ⟨j, hr₁ ▸ hq⟩⟩
          set t' : T₁ := ⟨t, htc, by linarith [ht.1], hr₁ ▸ hq⟩
          refine ⟨Sum.inr t', by simp [hβdef, t'], fun ε hε => ?_⟩
          have hm := abs_pos.2 (hm₂ t')
          filter_upwards [huc.isOpen_compl.mem_nhds (h.upper_notMem t (hlate_sub ht)),
            eventually_mem_image_inter isCompact_Icc h.contMDiff.continuous.continuousOn
              (h.injOn.mono hlate_sub)
              (isOpen_Ioo (a := t - |m₂ t'| * ε) (b := t + |m₂ t'| * ε)) ht
              ⟨by nlinarith, by nlinarith⟩] with x hxu hx hxB
          obtain ⟨u, ⟨-, hu⟩, rfl⟩ := hx (hxB.resolve_left hxu)
          refine ⟨(u - t) / m₂ t', abs_lt.1 ?_, ?_⟩
          · rw [abs_div, div_lt_iff₀ hm, abs_lt]
            exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          · show η (t + m₂ t' * ((u - t) / m₂ t')) = η u
            rw [mul_div_cancel₀ _ (hm₂ t'), add_sub_cancel])
  -- clear the chart of the piece of the arc just after the crossing
  obtain ⟨V, hVo, hVI, hVσ⟩ := eventually_nhdsSet_iff_exists.1 hΦσ
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hVo (3 / 4) (hVI ⟨by norm_num, le_rfl⟩)
  obtain ⟨ε₀, hε₀, hε₀V⟩ := Metric.isOpen_iff.1 hVo (1 / 4) (hVI ⟨le_rfl, by norm_num⟩)
  set ε' := min (min ε ε₀) (1 / 4) with hε'
  have hε'0 : 0 < ε' := lt_min (lt_min hε hε₀) (by norm_num)
  set K' := η '' (Icc (b + b * ε') (b + δ) ∪ Icc a (-(b * ε'))) with hK'def
  set W' := W ∩ Φ ⁻¹' K'ᶜ with hW'def
  have hW' : IsOpen W' := hsm.continuousOn.isOpen_inter_preimage hW
    ((isCompact_Icc.union isCompact_Icc).image h.contMDiff.continuous).isClosed.isOpen_compl
  have hsphere : ∀ {w : ℂ} {γ : ℝ → D.Surface}, (∀ s, Φ (rayPoint w s 0) = γ s) →
      Φ '' Metric.sphere w (1 / 4) = range γ := fun {w γ} hw => by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨s, rfl⟩ := exists_rayPoint_zero_eq hz
      exact ⟨s, (hw s).symm⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨_, rayPoint_zero_mem_sphere w s, hw s⟩
  have hΦS0 : Φ '' Metric.sphere 0 (1 / 4) = range (D.lower i) := (hsphere hΦ0).trans hr₀
  have hΦS1 : Φ '' Metric.sphere 1 (1 / 4) = range (D.lower j) := (hsphere hΦ1).trans hr₁
  have hEW' : eyeglass ⊆ W' := fun z hz => ⟨hEW hz, fun ⟨t, ht, e⟩ => by
    have hbε : 0 < b * ε' := mul_pos hb0 hε'0
    have ht' : t ∈ Ioc b (b + δ) ∨ t ∈ Ico a 0 := ht.imp
      (fun ht => ⟨by linarith [ht.1], ht.2⟩) fun ht => ⟨ht.1, by linarith [ht.2]⟩
    have hlow : η t ∉ ⋃ l, range (D.lower l) := ht'.elim (hgap t) (hback t)
    rcases hz with (hz | hz) | ⟨x, hx, rfl⟩
    · exact hlow (mem_iUnion.2 ⟨i, hΦS0 ▸ ⟨z, hz, e.symm⟩⟩)
    · exact hlow (mem_iUnion.2 ⟨j, hΦS1 ▸ ⟨z, hz, e.symm⟩⟩)
    · rw [(hVσ x (hVI hx)).2] at e
      obtain ⟨h1, h2⟩ := hσI x hx
      have := hinj (ht'.elim (fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
        fun h => ⟨h.1, by linarith [h.2]⟩) ⟨by linarith, by linarith⟩ e
      rcases ht' with h | h <;> linarith [h.1, h.2]⟩
  have hsq : ∀ (w z : ℂ), normSq (z - w) = 1 / 16 → z ∈ Metric.sphere w (1 / 4) := fun w z hz => by
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← normSq_eq_norm_sq, hz]
    norm_num
  obtain ⟨χ, hfix, hχW, hχseg, -, hχray⟩ := exists_eyeSqueeze hW'
    (fun z hz => hEW' (Or.inl (Or.inl (hsq 0 z (by rwa [sub_zero])))))
    (fun z hz => hEW' (Or.inl (Or.inr (hsq 1 z hz))))
    (fun x hx => hEW' (Or.inr ⟨x, hx, rfl⟩))
  set cm : ℝ → ℂ := circleMap 0 3 with hcm
  set K := Manifold3.discWithHoles 2 with hKdef
  set U := χ ⁻¹' W' with hUdef
  set P : ℂ → D.Surface := fun z => Φ (χ z) with hPdef
  have hU : IsOpen U := hW'.preimage χ.contMDiff.continuous
  have hKU : K ⊆ U := fun z hz => hχW ⟨z, hz, rfl⟩
  have hPinj : InjOn P U := fun x hx y hy e => χ.injective (Φinj hx.1 hy.1 e)
  have hPsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U :=
    hsm.comp χ.contMDiff.contMDiffOn fun z hz => hz.1
  have hPd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z) := fun z hz => by
    have e : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ ∘ χ) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (χ z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ z) :=
      mfderiv_comp z ((hsm.contMDiffAt (hW.mem_nhds hz.1)).mdifferentiableAt (by simp))
        (χ.contMDiff.mdifferentiableAt (by simp))
    show Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ ∘ χ) z)
    rw [e]
    exact (hd _ hz.1).comp (χ.mfderivToContinuousLinearEquiv (by simp) (x := z)).injective
  have hS3K : Metric.sphere (0 : ℂ) 3 ⊆ K := fun z hz => by
    have h3 := mem_sphere_zero_iff_norm.1 hz
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    refine ⟨by norm_num; linarith, fun k hk => ?_⟩
    rcases k with _ | _ | k
    · simp; linarith
    · simp; linarith
    · omega
  have hcmS : ∀ θ, cm θ ∈ Metric.sphere (0 : ℂ) 3 := circleMap_mem_sphere 0 (by norm_num)
  -- the new circle
  obtain ⟨c, hcexp, hcrange, hcemb, hcvel⟩ :=
    exists_outerCircle hU (hS3K.trans hKU) hPinj hPsm hPd
  have hPS : ∀ w ∈ ({0, 1} : Set ℂ), P '' Metric.sphere w (1 / 4) = Φ '' Metric.sphere w (1 / 4) :=
    fun w hw => image_congr fun z hz => by
      show Φ (χ z) = Φ z
      rw [hfix z]
      have h16 : normSq (z - w) ≤ 1 / 16 := by
        rw [normSq_eq_norm_sq, mem_sphere_iff_norm.1 hz]; norm_num
      rcases hw with rfl | rfl
      · exact Or.inl (by rwa [sub_zero] at h16)
      · exact Or.inr h16
  have hPS0 : P '' Metric.sphere 0 (1 / 4) = range (D.lower i) := (hPS 0 (by simp)).trans hΦS0
  have hPS1 : P '' Metric.sphere 1 (1 / 4) = range (D.lower j) := (hPS 1 (by simp)).trans hΦS1
  have hPO : P '' K ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact hWO ⟨χ z, (hKU hz).1, rfl⟩
  have hcO : range c ⊆ O := hcrange.trans_subset ((image_mono hS3K).trans hPO)
  have hci : Disjoint (range c) (range (D.lower i)) := by
    rw [hcrange, ← hPS0, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have hyU : y ∈ U := by
      refine hKU (mem_discWithHoles_two_normSq.2 ?_)
      have := norm_sub_norm_le (1 : ℂ) y
      rw [norm_one, norm_sub_rev] at this
      simp only [mem_sphere_zero_iff_norm] at hy
      simp only [normSq_eq_norm_sq, hy]
      exact ⟨by norm_num, by norm_num, by nlinarith⟩
    rw [hPinj hyU (hKU (hS3K hx)) e, mem_sphere_zero_iff_norm,
      mem_sphere_zero_iff_norm.1 hx] at hy
    norm_num at hy
  have hlo : ∀ l, l ≠ i → l ≠ j → Disjoint O (range (D.lower l)) := fun l h1 h2 =>
    disjoint_left.2 fun x hx hxl => hx (Or.inr (mem_iUnion₂.2 ⟨l, ⟨h1, h2⟩, hxl⟩))
  have hcl : ∀ l, l ≠ j → Disjoint (range c) (range (D.lower l)) := fun l hl => by
    rcases eq_or_ne l i with rfl | h1
    exacts [hci, (hlo l h1 hl).mono_left hcO]
  -- the new circle where it meets the upper circles and the late arc
  have hpt : ∀ {w : ℂ} {rr τ θ : ℝ} {bc : ℝ → D.Surface}, w ∈ ({0, 1} : Set ℂ) →
      rayPoint w rr (1 / 20) ∉ W →
      (∀ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20), rayPoint w rr t ∈ W →
        Φ (rayPoint w rr t) = bc t ∧ bc t ∈ B) →
      τ ∈ Icc (-(1 / 20) : ℝ) (1 / 20) → χ (cm θ) = rayPoint w rr τ →
      τ ∈ Ioo (0 : ℝ) (1 / 20) ∧ P (cm θ) = bc τ ∧
        signedArea (curveVelocity (fun φ => P (cm φ)) θ) (curveVelocity bc τ) ≠ 0 := by
    intro w rr τ θ bc hw hout hon hτ hθ
    obtain ⟨ρ, hρ, -, -, hρpos, huniq⟩ :=
      exists_rayCrossing χ hfix hχW hχray hw fun h' => hout h'.1
    have hτW : rayPoint w rr τ ∈ W' := hθ ▸ hKU (hS3K (hcmS θ))
    obtain rfl := huniq τ hτ hτW (by
      rw [← hθ, χ.symm_apply_apply, normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 (hcmS θ)]
      norm_num)
    refine ⟨hρ, ?_, signedArea_squeeze_ne_zero hW hsm hd χ hτW.1 hρpos hθ ?_⟩
    · show Φ (χ (cm θ)) = bc τ
      rw [hθ]
      exact (hon τ hτ hτW.1).1
    · filter_upwards [Icc_mem_nhds (show -(1 / 20) < τ by linarith [hρ.1]) hρ.2] with t ht htW
      exact (hon t ht htW).1
  have hclass : ∀ θ, P (cm θ) ∈ B → (∃ (τ m : ℝ) (bc : ℝ → D.Surface), m ≠ 0 ∧
      signedArea (curveVelocity (fun φ => P (cm φ)) θ) (curveVelocity bc τ) ≠ 0 ∧
      ∃ l u, P (cm θ) = D.upper l u ∧
        curveVelocity bc τ = m • HeegaardFloer.velocity (D.upper l) u) ∨
      ∃ (t₀ : T₁) (τ : ℝ), τ ∈ Ioo (0 : ℝ) (1 / 20) ∧ χ (cm θ) = rayPoint 1 (r₂ t₀) τ ∧
        P (cm θ) = η (t₀ + m₂ t₀ * τ) ∧
        signedArea (curveVelocity (fun φ => P (cm φ)) θ)
          (curveVelocity η (t₀ + m₂ t₀ * τ)) ≠ 0 := by
    intro θ hθ
    rcases honly _ (hKU (hS3K (hcmS θ))).1 hθ with ⟨p, τ, hτ, e⟩ | ⟨p | t₀, τ, hτ, e⟩
    · obtain ⟨-, h2, h3⟩ := hpt (by simp) (hout₀ p) (hon₀ p) hτ e
      obtain ⟨m, hm, l, u, h4, h5⟩ := hβ₀vel p τ
      exact Or.inl ⟨τ, m, _, hm, h3, l, u, h2.trans h4, h5⟩
    · obtain ⟨-, h2, h3⟩ := hpt (by simp) (hout₁ (.inl p)) (hon₁ (.inl p)) hτ e
      obtain ⟨m, hm, l, u, h4, h5⟩ := hβ₁vel p τ
      exact Or.inl ⟨τ, m, β₁ p, hm, h3, l, u, h2.trans h4, h5⟩
    · obtain ⟨h1, h2, h3⟩ := hpt (by simp) (hout₁ (.inr t₀)) (hon₁ (.inr t₀)) hτ e
      refine Or.inr ⟨t₀, τ, h1, e, h2, fun h0 => h3 ?_⟩
      show signedArea _ (curveVelocity (fun τ => η (t₀ + m₂ t₀ * τ)) τ) = 0
      rw [hηv, signedArea_smul_snd, h0, mul_zero]
  have hcu : ∀ u : Circle, ∃ θ, Circle.exp θ = u ∧ c u = P (cm θ) := fun u => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact ⟨θ, rfl, congrFun hcexp θ⟩
  have htrans : ∀ u l v, c u = D.upper l v →
      signedArea (HeegaardFloer.velocity c u) (HeegaardFloer.velocity (D.upper l) v) ≠ 0 := by
    intro u l v huv
    obtain ⟨θ, rfl, hθ⟩ := hcu u
    have hmem : D.upper l v ∈ ⋃ l, range (D.upper l) := mem_iUnion.2 ⟨l, v, rfl⟩
    rcases hclass θ (Or.inl (by rw [← hθ, huv]; exact hmem)) with
      ⟨τ, m, bc, hm, hA, l', v', e1, e2⟩ | ⟨t₀, τ, hτ, -, e1, -⟩
    · obtain rfl : l' = l := by_contra fun e => disjoint_left.1 (D.upper_disjoint e) ⟨v', rfl⟩
        ⟨v, by rw [← huv, hθ, e1]⟩
      obtain rfl : v' = v := (D.upper_isSmoothEmbedding l').isEmbedding.injective
        (by rw [← huv, hθ, e1])
      rw [e2, signedArea_smul_snd, hcvel] at hA
      exact right_ne_zero_of_mul hA
    · exact absurd (by rw [← e1, ← hθ, huv]; exact hmem) (h.upper_notMem _
        (hlate_sub (Ioo_subset_Icc_self
          (hηpar t₀ τ ⟨by linarith [hτ.1], hτ.2.le⟩))))
  have hhit : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ range c → ∃ θ, ∃ (t₀ : T₁) (τ : ℝ),
      τ ∈ Ioo (0 : ℝ) (1 / 20) ∧ χ (cm θ) = rayPoint 1 (r₂ t₀) τ ∧ η t = P (cm θ) ∧
        t = t₀ + m₂ t₀ * τ ∧
        signedArea (curveVelocity (fun φ => P (cm φ)) θ) (curveVelocity η t) ≠ 0 := by
    rintro t ht ⟨u, hu⟩
    obtain ⟨θ, rfl, hθ⟩ := hcu u
    rw [hθ] at hu
    rcases lt_or_ge t (b + δ) with hlt | hge
    · exfalso
      rcases lt_or_ge t (b + b * ε') with hlt' | hge'
      · set x : ℝ := (t + b / 2) / (2 * b) with hxdef
        have hx : -(b / 2) + 2 * b * x = t := by rw [hxdef]; field_simp; ring
        have hε4 : ε' ≤ 1 / 4 := min_le_right _ _
        have hεε : ε' ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
        have hx1 : 1 / 4 ≤ x := by rw [hxdef, le_div_iff₀ (by positivity)]; linarith [ht.1]
        have hx2 : x < 3 / 4 + ε' / 2 := by
          rw [hxdef, div_lt_iff₀ (by positivity)]; linarith
        have hxV : (x : ℝ) ∈ V := by
          rcases le_or_gt x (3 / 4) with h' | h'
          · exact hVI ⟨hx1, h'⟩
          · refine hεV ?_
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
            linarith
        obtain ⟨hxW, hxσ⟩ := hVσ x hxV
        have e : χ (cm θ) = (x : ℂ) := Φinj (hKU (hS3K (hcmS θ))).1 hxW (by
          rw [hxσ, hσdef]
          show P (cm θ) = η _
          rw [hx, hu])
        refine hχseg x ⟨by linarith, by linarith⟩ ?_
        rw [← e, χ.symm_apply_apply, normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 (hcmS θ)]
        norm_num
      · exact (hKU (hS3K (hcmS θ))).2 ⟨t, Or.inl ⟨hge', hlt.le⟩, hu.symm⟩
    · rcases hclass θ (Or.inr ⟨t, ⟨hge, ht.2⟩, hu.symm⟩) with
        ⟨_, _, _, -, -, l, v, e, -⟩ | ⟨t₀, τ, hτ, e1, e2, e3⟩
      · exact absurd (mem_iUnion.2 (⟨l, ⟨v, e.symm.trans hu⟩⟩ : ∃ l, η t ∈ range (D.upper l)))
          (h.upper_notMem t ht)
      · have htt : t = t₀ + m₂ t₀ * τ := h.injOn ht (hlate_sub (Ioo_subset_Icc_self
          (hηpar t₀ τ ⟨by linarith [hτ.1], hτ.2.le⟩))) (hu.symm.trans e2)
        exact ⟨θ, t₀, τ, hτ, e1, hu.symm, htt, htt ▸ e3⟩
  have hbackc : ∀ t ∈ Ico a 0, η t ∉ range c := by
    rintro t ht ⟨u, hu⟩
    obtain ⟨θ, rfl, hθ⟩ := hcu u
    rw [hθ] at hu
    rcases le_or_gt t (-(b * ε')) with hle | hgt
    · exact (hKU (hS3K (hcmS θ))).2 ⟨t, Or.inr ⟨ht.1, hle⟩, hu.symm⟩
    · set x : ℝ := (t + b / 2) / (2 * b) with hxdef
      have hx : -(b / 2) + 2 * b * x = t := by rw [hxdef]; field_simp; ring
      have hε4 : ε' ≤ 1 / 4 := min_le_right _ _
      have hεε : ε' ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
      have hx1 : 1 / 4 - ε' / 2 < x := by
        rw [hxdef, lt_div_iff₀ (by positivity)]; linarith
      have hx2 : x < 1 / 4 := by rw [hxdef, div_lt_iff₀ (by positivity)]; linarith [ht.2]
      have hxV : (x : ℝ) ∈ V := hε₀V (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
        linarith)
      obtain ⟨hxW, hxσ⟩ := hVσ x hxV
      have e : χ (cm θ) = (x : ℂ) := Φinj (hKU (hS3K (hcmS θ))).1 hxW (by
        rw [hxσ, hσdef]
        show P (cm θ) = η _
        rw [hx, hu])
      refine hχseg x ⟨by linarith, by linarith⟩ ?_
      rw [← e, χ.symm_apply_apply, normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 (hcmS θ)]
      norm_num
  -- the new crossings of the arc
  choose τ₂ hτ₂ hτ₂W hτ₂9 hτ₂pos hτ₂uniq using fun t : T₁ =>
    exists_rayCrossing χ hfix hχW hχray (w := 1) (r := r₂ t) (by simp) fun h' => hout₁ (.inr t) h'.1
  set F : T₁ → ℝ := fun t => t + m₂ t * τ₂ t with hFdef
  have hτ₂I : ∀ t, τ₂ t ∈ Icc (-(1 / 20) : ℝ) (1 / 20) := fun t =>
    ⟨by linarith [(hτ₂ t).1], (hτ₂ t).2.le⟩
  have hFI : ∀ t, F t ∈ Ioo (b + δ) 1 := fun t => hηpar t _ (hτ₂I t)
  have hFray : ∀ t, η (F t) = Φ (rayPoint 1 (r₂ t) (τ₂ t)) := fun t =>
    ((hon₁ (.inr t) _ (hτ₂I t) (hτ₂W t).1).1).symm
  have hFc : ∀ t, η (F t) ∈ range c := fun t => by
    rw [hcrange, hFray]
    refine ⟨χ.symm (rayPoint 1 (r₂ t) (τ₂ t)), ?_, by simp [hPdef]⟩
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← normSq_eq_norm_sq,
      hτ₂9]
    norm_num
  have hFinj : Injective F := fun t t' e => by
    have e' := congrArg η e
    rw [hFray, hFray] at e'
    have h0 := rayPoint_zero_eq_of_eq (by linarith [(hτ₂ t).1]) (by linarith [(hτ₂ t').1])
      (Φinj (hτ₂W t).1 (hτ₂W t').1 e')
    refine Subtype.ext (h.injOn (Ioc_subset_Icc_self t.2.1.1) (Ioc_subset_Icc_self t'.2.1.1) ?_)
    rw [← hr₂ t, ← hr₂ t', ← hΦ1, ← hΦ1, h0]
  have hFimage : {t ∈ Ioc (0 : ℝ) 1 | η t ∈ range c} = range F := by
    refine Set.ext fun t => ⟨fun ⟨ht, htc⟩ => ?_, ?_⟩
    · obtain ⟨θ, t₀, τ, hτ, e1, -, htt, -⟩ := hhit t (Ioc_subset_Icc_self ht) htc
      refine ⟨t₀, ?_⟩
      have := hτ₂uniq t₀ τ ⟨by linarith [hτ.1], hτ.2.le⟩ (e1 ▸ hKU (hS3K (hcmS θ))) (by
        rw [← e1, χ.symm_apply_apply, normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 (hcmS θ)]
        norm_num)
      show (t₀ : ℝ) + m₂ t₀ * τ₂ t₀ = t
      rw [htt, this]
    · rintro ⟨t₀, rfl⟩
      exact ⟨⟨by linarith [(hFI t₀).1], (hFI t₀).2.le⟩, hFc t₀⟩
  -- the new family
  set G : Set D.Surface := ⋃ l ∈ {l | l ≠ j}, range (D.lower l) with hGdef
  have hsplit : ∀ f : Circle → D.Surface,
      (⋃ l, range (update D.lower j f l)) = G ∪ range f := fun f => by
    ext x
    simp only [mem_iUnion, hGdef, mem_union, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨l, hl⟩
      rcases eq_or_ne l j with rfl | hlj
      · exact Or.inr (by rwa [update_self] at hl)
      · exact Or.inl ⟨l, hlj, by rwa [update_of_ne hlj] at hl⟩
    · rintro (⟨l, hlj, hl⟩ | hl)
      · exact ⟨l, by rwa [update_of_ne hlj]⟩
      · exact ⟨j, by rwa [update_self]⟩
  have hold : (⋃ l, range (D.lower l)) = G ∪ range (D.lower j) := by
    rw [← hsplit (D.lower j), update_eq_self]
  have hwO : ∀ m, D.w m ∉ O := fun m hm => hm (Or.inl (Or.inl ⟨m, rfl⟩))
  have hpieces : ∀ {k : ℕ} (v : Fin k → D.Surface), (∀ m, v m ∉ O) →
      (∀ q ∉ ⋃ l, range (D.lower l),
        ∃! m, v m ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ q) →
      ∀ q ∉ G ∪ P '' Metric.sphere 0 3,
        ∃! m, v m ∈ connectedComponentIn (G ∪ P '' Metric.sphere 0 3)ᶜ q := fun v hv hvold => by
    refine existsUnique_component_slide hU hKU hPinj hPsm hPd
      ((Set.toFinite _).isClosed_biUnion fun l _ => hlc l)
      (fun x hx => ?_) (fun z hz hzG => ?_) (fun m hm => hv m (hPO hm)) ?_
    · rw [hPS0] at hx
      exact mem_iUnion₂.2 ⟨i, hij.symm, hx⟩
    · obtain ⟨l, hlj, hl⟩ := mem_iUnion₂.1 hzG
      rcases eq_or_ne l i with rfl | hli
      · rw [← hPS0] at hl
        obtain ⟨y, hy, e⟩ := hl
        have hy' := mem_sphere_zero_iff_norm.1 hy
        rw [← hPinj (show y ∈ U from ?_) (hKU hz) e, hy']
        refine hKU (mem_discWithHoles_two_normSq.2 ?_)
        have := norm_sub_norm_le (1 : ℂ) y
        rw [norm_one, norm_sub_rev] at this
        simp only [normSq_eq_norm_sq, hy']
        exact ⟨by norm_num, by norm_num, by nlinarith⟩
      · exact absurd hl (disjoint_left.1 (hlo l hli hlj) (hPO ⟨z, hz, rfl⟩))
    · rw [hPS1, ← hold]
      exact hvold
  have hc : IsLowerFamily D (update D.lower j c) :=
    isLowerFamily_update hcemb hcl htrans (fun m hm => hwO m (hcO hm))
      (by rw [hsplit, hcrange]; exact hpieces D.w hwO D.lower_component)
  refine ⟨j, c, hij, ⟨s₁, hs₁⟩, hc, ?_, ?_, ?_, ?_, fun k v hv hvold => ?_, ?_⟩
  · rw [hsplit]
    refine disjoint_left.2 fun x hxZ hx => ?_
    rcases hx with hx | hx
    · exact disjoint_left.1 hZl hxZ (hold ▸ Or.inl hx)
    · exact hcO hx (Or.inl (Or.inr hxZ))
  · refine ⟨h.contMDiff, h.injOn, h.velocity_ne, ?_, fun t ht => ?_, ?_, h.upper_notMem,
      h.marked_notMem, fun l u t ht e => ?_⟩
    · show η 0 ∈ range (update D.lower j c i)
      rw [update_of_ne hij.symm]; exact h.start
    · show η t ∉ range (update D.lower j c i)
      rw [update_of_ne hij.symm]; exact h.only_start t ht
    · show η 1 ∉ ⋃ l, range (update D.lower j c l)
      rw [hsplit]
      rintro (h1 | h1)
      · exact h.end_notMem (hold ▸ Or.inl h1)
      · have hm : (1 : ℝ) ∈ range F := hFimage ▸ ⟨⟨zero_lt_one, le_rfl⟩, h1⟩
        obtain ⟨t₀, ht₀⟩ := hm
        linarith [(hFI t₀).2]
    · change update D.lower j c l u = η t at e
      show signedArea (HeegaardFloer.velocity (update D.lower j c l) u) _ ≠ 0
      rcases eq_or_ne l j with hl | hl
      · rw [hl, update_self] at e ⊢
        obtain ⟨θ, _, _, -, -, hθ, -, hA⟩ := hhit t ht ⟨u, e⟩
        rw [hcvel] at hA
        convert hA using 3
        exact hcemb.isEmbedding.injective (e.trans (hθ.trans (congrFun hcexp θ).symm))
      · rw [update_of_ne hl] at e ⊢
        exact h.transverse l u t ht e
  · refine ⟨Equiv.refl _, i, j, hij.symm, fun l hl => ?_, U, P, hU, hKU, hPinj, hPsm, hPd, ?_,
      fun l h1 h2 => ?_, ?_⟩
    · show range (update D.lower j c l) = _
      rw [update_of_ne hl]
    · refine disjoint_left.2 fun x hx hm => hPO hx (Or.inl ?_)
      exact hm
    · exact (hlo l h1 h2).mono_left hPO
    · show _ = ({range (D.lower i), range (D.lower j), range (update D.lower j c j)} : Set _)
      rw [update_self, hPS0, hPS1, ← hcrange]
      ext x
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
  · intro t ht
    rw [hsplit]
    rintro (h' | h')
    exacts [hback t ht (hold ▸ Or.inl h'), hbackc t ht h']
  · have hvO : ∀ m, v m ∉ O := fun m hm => hm (Or.inl (hv m))
    rw [hsplit, hcrange]
    exact hpieces v hvO hvold
  · set A : Set ℝ := {t ∈ Ioc (0 : ℝ) 1 | η t ∈ G}
    have hnew : arcCrossings (withLower D _ hc) η = A ∪ range F := by
      rw [← hFimage]
      ext t
      show t ∈ Ioc (0 : ℝ) 1 ∧ η t ∈ (⋃ l, range (update D.lower j c l)) ↔ _
      rw [hsplit]
      exact and_or_left
    have holdc : arcCrossings D η = A ∪ insert b T₁ := by
      ext t
      refine ⟨fun ht => ?_, ?_⟩
      · rcases (hold ▸ ht.2 : η t ∈ G ∪ range (D.lower j)) with h' | h'
        · exact Or.inl ⟨ht.1, h'⟩
        · rcases (hbleast ht).eq_or_lt with e | e
          · exact Or.inr (Or.inl e.symm)
          · exact Or.inr (Or.inr ⟨ht, e, h'⟩)
      · rintro (⟨h1, h2⟩ | rfl | ht)
        · exact ⟨h1, hold ▸ Or.inl h2⟩
        · exact ⟨⟨hb0, hb1⟩, hbmem⟩
        · exact ht.1
    have hGj : Disjoint G (range (D.lower j)) := by
      simp only [hGdef, disjoint_iUnion_left]
      exact fun l hl => D.lower_disjoint hl
    have hGc : Disjoint G (range c) := by
      simp only [hGdef, disjoint_iUnion_left]
      exact fun l hl => (hcl l hl).symm
    rw [hnew, holdc]
    exact ncard_union_range_add_one (hfin.subset fun t ht => ⟨ht.1, hold ▸ Or.inl ht.2⟩) hT₁fin
      (fun hbT => lt_irrefl b hbT.2.1) hFinj
      (disjoint_left.2 fun t h1 ⟨t₀, e⟩ => disjoint_left.1 hGc h1.2 (e ▸ hFc t₀))
      (disjoint_left.2 fun t h1 h2 =>
        disjoint_left.1 hGj h1.2 (h2.elim (fun e => e ▸ ⟨s₁, hs₁⟩) fun h2 => h2.2.2))

end FloerAnalysis.BP

end
