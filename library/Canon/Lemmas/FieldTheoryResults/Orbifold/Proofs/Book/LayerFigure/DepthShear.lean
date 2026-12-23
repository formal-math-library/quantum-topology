/-
A shear of the depth about finitely many places of the picture.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.BandSquash
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FrontMotion
import Canon.Lemmas.Manifold.GermExtension

/-!
# The shear of the depth at the coupons

Near finitely many places of the picture the depth is moved by a linear function of the picture.
For small boxes about the places this is a motion of the cube.  It keeps the picture, hence the
heights, and it carries the direction of the viewer to positive multiples of itself.

## Main results

* `FieldTheoryResults.Orbifold.eventually_exists_depthShear`: the motion.
-/

open Set Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **The shear of the depth about places `o i` of the picture**: over boxes as small as wanted it
adds `L i` of the picture measured from `o i` to the depths in `[d₁, d₂]`. -/
theorem eventually_exists_depthShear {ι : Type*} [Fintype ι] {o : ι → ℝ × ℝ}
    (ho : ∀ i, o i ∈ openSquare) (hinj : Function.Injective o) (L : ι → (ℝ × ℝ) →L[ℝ] ℝ)
    {d₁ d₂ : ℝ} (h₀ : 0 < d₁) (h₁ : d₂ < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Function.Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ t x, (G t x).2 = x.2) ∧ (∀ t x v, (fderiv ℝ (G t) x v).2 = v.2) ∧
      (∀ t x, KeepsViewer (fderiv ℝ (G t) x)) ∧
      (∀ t (x : ℝ × ℝ × ℝ), (∀ i, 2 * r < dist x.2 (o i)) → G t x = x) ∧
      ∀ i (x : ℝ × ℝ × ℝ), x.1 ∈ Icc d₁ d₂ → dist x.2 (o i) ≤ r →
        G 1 x = (x.1 + L i (x.2 - o i), x.2) := by
  obtain ⟨χ, hχ, hχ01, hχ1, P, hPc, hP, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_Icc (a := d₁) (b := d₂)) (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
    fun d hd => ⟨h₀.trans_le hd.1, hd.2.trans_lt h₁⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ d, |deriv χ d| ≤ B :=
    ((HasCompactSupport.intro hPc hχ0).deriv).exists_bound_of_continuous
      (hχ.continuous_deriv (by simp))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set M := ∑ i, ‖L i‖
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), B * (M * (2 * r)) < 1 ∧ (∀ i j, i ≠ j → 3 * r < dist (o i) (o j)) ∧
      ∀ i, Metric.closedBall (o i) (2 * r) ⊆ openSquare := by
    refine ((continuous_const.mul (continuous_const.mul (continuous_const.mul continuous_id)))
      |>.continuousAt.eventually (eventually_lt_nhds (by simp))).and
      ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).and (eventually_all.2 fun i => ?_))
    · rcases eq_or_ne i j with rfl | h
      · simp
      · exact ((continuous_const.mul continuous_id).continuousAt.eventually
          (eventually_lt_nhds (by simpa using hinj.ne h))).mono fun r hr _ => hr
    · obtain ⟨e, he, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        ((isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare).mem_nhds (ho i))
      exact ((continuous_const.mul continuous_id).continuousAt.eventually
        (eventually_lt_nhds (by simpa using he))).mono
        fun r hr => (Metric.closedBall_subset_closedBall hr.le).trans hsub
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with r ⟨hBr, hsep, hbox⟩ (hr : 0 < r)
  set W : ι → ℝ × ℝ → ℝ := fun i z =>
    bandWeight ((o i).1 - 2 * r) ((o i).1 - r) ((o i).1 + r) ((o i).1 + 2 * r) z.1 *
      bandWeight ((o i).2 - 2 * r) ((o i).2 - r) ((o i).2 + r) ((o i).2 + 2 * r) z.2
  have hW1 : ∀ i z, dist z (o i) ≤ r → W i z = 1 := fun i z hz => by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hz
    obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := And.imp abs_le.1 abs_le.1 hz
    simp only [W]
    rw [bandWeight_eq_one (by linarith) (by linarith) ⟨by linarith, by linarith⟩,
      bandWeight_eq_one (by linarith) (by linarith) ⟨by linarith, by linarith⟩, one_mul]
  have hW0 : ∀ i z, 2 * r ≤ dist z (o i) → W i z = 0 := fun i z hz => by
    rw [Prod.dist_eq, le_max_iff, Real.dist_eq, Real.dist_eq] at hz
    simp only [W]
    rcases hz with hz | hz
    · rw [bandWeight_eq_zero (by linarith) (by linarith) (T := z.1) fun h => hz.not_gt
        (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩), zero_mul]
    · rw [bandWeight_eq_zero (by linarith) (by linarith) (T := z.2) fun h => hz.not_gt
        (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩), mul_zero]
  set β : ℝ × ℝ → ℝ := fun z => ∑ i, W i z * L i (z - o i) with hβ
  have hβs : ContDiff ℝ ∞ β := ContDiff.sum fun i _ =>
    (((contDiff_bandWeight ..).comp contDiff_fst).mul ((contDiff_bandWeight ..).comp
      contDiff_snd)).mul ((L i).contDiff.comp (contDiff_id.sub contDiff_const))
  have hβb : ∀ z, |β z| ≤ M * (2 * r) := fun z => by
    rw [hβ, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rcases le_or_gt (2 * r) (dist z (o i)) with h | h
    · rw [hW0 i z h, zero_mul, abs_zero]
      positivity
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (bandWeight_mem _).1 (bandWeight_mem _).1)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (bandWeight_mem _).2
        (bandWeight_mem _).1 (bandWeight_mem _).2)).trans
        (((L i).le_opNorm (z - o i)).trans ?_)
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact h.le) (norm_nonneg _)
  set lam : ℝ → ℝ := Real.smoothTransition
  set G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x => (x.1 + lam t * (χ x.1 * β x.2), x.2)
  have hpos : ∀ t (x : ℝ × ℝ × ℝ), 0 < 1 + lam t * (deriv χ x.1 * β x.2) := fun t x => by
    have h : |lam t * (deriv χ x.1 * β x.2)| ≤ B * (M * (2 * r)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one t)).trans
        (mul_le_mul (hB _) (hβb _) (abs_nonneg _) hB0)
    linarith [(abs_le.1 h).1]
  have hfd : ∀ t x v, fderiv ℝ (G t) x v = (v.1 + lam t * (deriv χ x.1 * v.1 * β x.2 +
      χ x.1 * fderiv ℝ β x.2 v.2), v.2) := fun t x v => by
    have hd : HasFDerivAt (G t) _ x := ((hasFDerivAt_fst (p := x)).add
      ((((hχ.differentiable (by simp) x.1).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst).mul
        ((hβs.differentiable (by simp) x.2).hasFDerivAt.comp x hasFDerivAt_snd)).const_mul
          (lam t))).prodMk hasFDerivAt_snd
    rw [hd.fderiv]
    simp
    ring
  have hGid : ∀ t (x : ℝ × ℝ × ℝ), β x.2 = 0 ∨ χ x.1 = 0 → G t x = x := fun t x h => by
    rcases h with h | h <;> simp [G, h]
  have hβ0 : ∀ z, (∀ i, 2 * r ≤ dist z (o i)) → β z = 0 := fun z hz => by
    simp [hβ, hW0 _ z (hz _)]
  refine ⟨G, P ×ˢ (⋃ i, Metric.closedBall (o i) (2 * r)), ?_,
    hPc.prod (isCompact_iUnion fun i => isCompact_closedBall _ _), ?_, fun x => by simp [G, lam],
    fun t x hx => ?_, fun t x y e => ?_, fun t x => ?_, fun t x => rfl,
    fun t x v => by rw [hfd], fun t x => ⟨?_, ?_, ?_⟩,
    fun t x hx => hGid t x (.inl (hβ0 _ fun i => (hx i).le)), fun i x hd hx => ?_⟩
  · exact ((contDiff_fst.comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hχ.comp (contDiff_fst.comp contDiff_snd)).mul
          (hβs.comp (contDiff_snd.comp contDiff_snd))))).prodMk (contDiff_snd.comp contDiff_snd)
  · rintro ⟨d, u, T⟩ ⟨hd, hz⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨hu, hT⟩ := hbox i hi
    exact ⟨⟨hP hd, hu⟩, hT⟩
  · rw [mem_prod, not_and_or] at hx
    rcases hx with hx | hx
    · exact hGid t x (.inr (hχ0 _ hx))
    · exact hGid t x (.inl (hβ0 _ fun i =>
        (not_le.1 fun h => hx (mem_iUnion.2 ⟨i, h⟩)).le))
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have hm : StrictMono fun d => d + lam t * (χ d * β x.2) := strictMono_of_deriv_pos fun d => by
      have h : HasDerivAt (fun d => d + lam t * (χ d * β x.2))
          (1 + lam t * (deriv χ d * β x.2)) d := (hasDerivAt_id d).add
        (((hχ.differentiable (by simp) d).hasDerivAt.mul_const (β x.2)).const_mul (lam t))
      rw [h.deriv]
      exact hpos t (d, x.2)
    exact Prod.ext (hm.injective (by simpa [e₂] using e₁)) e₂
  · simp [det3, hfd, Prod.mk_zero_zero, hpos t x]
  · simp [hfd]
  · simpa [hfd, Prod.mk_zero_zero, mul_comm, mul_assoc] using hpos t x
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hfd, Prod.mk_eq_zero] at hv
    obtain ⟨h1, h2⟩ := hv
    rw [h2, map_zero, mul_zero, add_zero] at h1
    refine Prod.ext ?_ h2
    by_contra hne
    exact hne (mul_eq_zero.1 (show v.1 * (1 + lam t * (deriv χ x.1 * β x.2)) = 0 by linarith)
      |>.resolve_right (hpos t x).ne')
  · have hb : β x.2 = L i (x.2 - o i) := by
      simp only [hβ]
      rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), hW1 i _ hx, one_mul]
      rw [hW0 j _ (by linarith [dist_triangle_left (o i) (o j) x.2, hsep i j hj.symm]), zero_mul]
    simp [G, lam, hb, (eventually_nhdsSet_iff_forall.1 hχ1 _ hd).self_of_nhds]

end FieldTheoryResults.Orbifold

end
