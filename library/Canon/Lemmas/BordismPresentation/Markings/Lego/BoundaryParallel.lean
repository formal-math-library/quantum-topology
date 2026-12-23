/-
A twisted curve which cobounds an annulus with another curve lies on a cylinder of the interior
reaching as close to that curve as wanted.
-/
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Parallel
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.Manifold3.BicollarProper
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Surface.HomeoDehnTwist
import Canon.Surface.Primitive

/-!
# Curves parallel to a boundary circle

The annulus between a twisted curve and a parallel one, which may be a circle of the boundary,
goes on beyond the twisted curve along one half of the annulus of the twist: the half away from
it, made thin enough to miss it.

## Main results

* `BordismPresentation.Markings.isOpen_cylinder_image`
* `BordismPresentation.Markings.exists_isParallelChart_toBoundary`
-/

open scoped Manifold ContDiff
open Set Function Topology Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S}

omit [IsManifold I ∞ S] in
/-- An injective continuous map of an open set of the cylinder into a surface lands in the
interior and is open. -/
theorem isOpen_cylinder_image (hE : Module.finrank ℝ E = 2) {O : Set (Circle × ℝ)} (hO : IsOpen O)
    {f : Circle × ℝ → S} (hc : ContinuousOn f O) (hi : InjOn f O) :
    IsOpen (f '' O) ∧ f '' O ⊆ (I.boundary S)ᶜ := by
  set T : Set ℂ := {z | z ≠ 0 ∧ Homeomorph.toCylinder z ∈ O}
  have hT : IsOpen T := (ContinuousOn.isOpen_inter_preimage
    (fun z hz => (Homeomorph.continuousAt_toCylinder hz).continuousWithinAt)
    isOpen_ne hO : IsOpen ({z : ℂ | z ≠ 0} ∩ Homeomorph.toCylinder ⁻¹' O))
  have htc : ContinuousOn Homeomorph.toCylinder T := fun z hz =>
    (Homeomorph.continuousAt_toCylinder hz.1).continuousWithinAt
  have hgc : ContinuousOn (f ∘ Homeomorph.toCylinder) T := hc.comp htc fun z hz => hz.2
  have hgi : InjOn (f ∘ Homeomorph.toCylinder) T := fun z hz w hw h => by
    rw [← Homeomorph.toPlane_toCylinder hz.1, hi hz.2 hw.2 h, Homeomorph.toPlane_toCylinder hw.1]
  have himg : (f ∘ Homeomorph.toCylinder) '' T = f '' O := by
    rw [image_comp]
    refine congrArg (f '' ·) (Subset.antisymm (image_subset_iff.2 fun z hz => hz.2) fun p hp => ?_)
    refine ⟨Homeomorph.toPlane p, ⟨Homeomorph.toPlane_ne_zero p, ?_⟩,
      Homeomorph.toCylinder_toPlane p⟩
    rw [Homeomorph.toCylinder_toPlane]
    exact hp
  have hint : ∀ z ∈ T, I.IsInteriorPoint ((f ∘ Homeomorph.toCylinder) z) := fun z hz =>
    Brouwer.isInteriorPoint_of_continuousOn_injOn I (by rw [Complex.finrank_real_complex, hE]) hT
      hgc hgi hz
  rw [← himg]
  refine ⟨isOpen_image_of_injOn hT hgc hgi fun z hz =>
    isPlanarAt_of_isInteriorPoint I hE (hint z hz), ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hb
  exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb (hint z hz)

/-- A curve with a left-handed Dehn twist which cobounds an annulus with another curve lies on a
cylinder of the interior with another level in any open set containing that other curve. -/
theorem exists_isParallelChart_toBoundary {o : Manifold.Orientation I S}
    (hE : Module.finrank ℝ E = 2) {c d V : Set S} {φ : HomeoMod o (∅ : Set S)}
    (h : IsLeftDehnTwist o c φ) (hcd : CoboundAnnulus c d)
    (hV : IsOpen V) (hdV : d ⊆ V) :
    ∃ (d' : Set S) (Γ : Circle × ℝ → S),
      IsParallelChart (I.boundary S)ᶜ c d' Γ ∧ d' ⊆ V := by
  obtain ⟨a, F, f, c₀, -, hf, hca, -⟩ := h
  obtain ⟨e, -, he, -, -, -, hcore, -, -, -⟩ := hf
  obtain ⟨G, hG, hG0, hG1⟩ := hcd
  -- the annulus of the twist at the curve
  set A : Circle × ℝ → S := fun p =>
    (a : S ≃ₜ S) (e (p.1, projIcc 0 1 zero_le_one (1 / 2 + p.2))) with hA
  have hAc : Continuous A := by
    have := he.continuous
    have := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
    rw [hA]
    fun_prop
  have hAi : InjOn A (univ ×ˢ Icc (-(1 / 2)) (1 / 2)) := fun p hp q hq h => by
    have h' := he.injective ((a : S ≃ₜ S).injective h)
    have h2 := congrArg (fun r : Circle × Icc (0 : ℝ) 1 => (r.2 : ℝ)) h'
    simp only at h2
    rw [projIcc_of_mem _ ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩,
      projIcc_of_mem _ ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩] at h2
    exact Prod.ext (congrArg (fun r : Circle × Icc (0 : ℝ) 1 => r.1) h') (add_left_cancel h2)
  have hAmid : A '' (univ ×ˢ {0}) = c := by
    rw [← hca, ← hcore, image_image]
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
      refine ⟨(z, projIcc 0 1 zero_le_one (1 / 2 + 0)), ?_, rfl⟩
      show ((projIcc 0 1 zero_le_one (1 / 2 + 0) : Icc (0 : ℝ) 1) : ℝ) = 1 / 2
      rw [projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
      simp
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      refine ⟨(z, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      show (a : S ≃ₜ S) (e (z, projIcc 0 1 zero_le_one (1 / 2 + 0))) = _
      congr 3
      refine Subtype.ext ?_
      rw [projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
      simpa using ht.symm
  -- the annulus between the two curves
  set B : Circle × ℝ → S := fun p => G (p.1, projIcc 0 1 zero_le_one p.2) with hB
  have hBc : Continuous B := hG.continuous.comp (continuous_fst.prodMk
    (continuous_projIcc.comp continuous_snd))
  have hBi : InjOn B (univ ×ˢ Icc 0 1) := fun p hp q hq h => by
    have h' := hG.injective h
    have h2 := congrArg Prod.snd h'
    simp only [projIcc_of_mem _ hp.2, projIcc_of_mem _ hq.2, Subtype.mk.injEq] at h2
    exact Prod.ext (congrArg (fun r : Circle × unitInterval => r.1) h') h2
  have hB0 : B '' (univ ×ˢ {0}) = c := by
    rw [← hG0]
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
      exact ⟨(z, projIcc 0 1 zero_le_one 0), projIcc_left zero_le_one, rfl⟩
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      refine ⟨(z, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      show G (z, projIcc 0 1 zero_le_one 0) = G (z, t)
      rw [projIcc_left, show t = 0 from ht]
      rfl
  have hB1 : ∀ z, B (z, 1) ∈ d := fun z => by
    rw [← hG1]
    exact ⟨(z, 1), rfl, by rw [hB]; simp only [projIcc_right]; rfl⟩
  -- near the curve the second annulus is on one side
  obtain ⟨hW, -⟩ := isOpen_cylinder_image (I := I) hE
    (isOpen_univ.prod (isOpen_Ioo (a := -(1 / 2 : ℝ)) (b := 1 / 2))) hAc.continuousOn
    (hAi.mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℝ))) (hW.preimage hBc) fun p hp => by
      refine image_mono (s := univ ×ˢ {(0 : ℝ)}) (prod_mono Subset.rfl ?_)
        (hAmid.symm ▸ hB0 ▸ mem_image_of_mem B ⟨mem_univ _, hp.2⟩)
      simp
  obtain ⟨η, hη, hηv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  set ε := min (η / 2) 1 with hε
  have hε0 : 0 < ε := lt_min (by linarith) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hnear : ∀ p : Circle × ℝ, p.2 ∈ Ioo 0 ε → ∃ q : Circle × ℝ,
      q.2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧ q.2 ≠ 0 ∧ A q = B p := fun p hp => by
    obtain ⟨q, hq, hqp⟩ := huv (show p ∈ u ×ˢ v from ⟨hu (mem_univ _), hηv (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hp.1]
      linarith [hp.2, min_le_left (η / 2) 1])⟩)
    refine ⟨q, hq.2, fun h0 => ?_, hqp⟩
    have : B p ∈ B '' (univ ×ˢ {0}) := by
      rw [hB0, ← hAmid, ← hqp]
      exact ⟨q, ⟨mem_univ _, h0⟩, rfl⟩
    obtain ⟨r, hr, hrp⟩ := this
    have e' := hBi ⟨mem_univ _, by simp [show r.2 = 0 from hr.2]⟩
      ⟨mem_univ _, hp.1.le, hp.2.le.trans hε1⟩ hrp
    rw [← e'] at hp
    exact lt_irrefl _ (hp.1.trans_le (show r.2 = 0 from hr.2).le)
  obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ p : Circle × ℝ, p.2 ∈ Ioo 0 ε →
      ∃ q : Circle × ℝ, q.2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧ σ * q.2 < 0 ∧ A q = B p := by
    set P := B '' (univ ×ˢ Ioo 0 ε)
    have hP : IsPreconnected P :=
      (isPreconnected_univ.prod isPreconnected_Ioo).image _ hBc.continuousOn
    have hAo : ∀ {l r : ℝ}, -(1 / 2) ≤ l → r ≤ 1 / 2 → IsOpen (A '' (univ ×ˢ Ioo l r)) :=
      fun hl hr => (isOpen_cylinder_image (I := I) hE (isOpen_univ.prod isOpen_Ioo) hAc.continuousOn
        (hAi.mono (prod_mono Subset.rfl (Ioo_subset_Icc_self.trans (Icc_subset_Icc hl hr))))).1
    have hdisj : Disjoint (A '' (univ ×ˢ Ioo (-(1 / 2)) 0)) (A '' (univ ×ˢ Ioo 0 (1 / 2))) := by
      rw [disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ ⟨r, hr, hrq⟩
      have := hAi ⟨mem_univ _, by linarith [hr.2.1], hr.2.2.le⟩
        ⟨mem_univ _, hq.2.1.le, by linarith [hq.2.2]⟩ hrq
      rw [this] at hr
      linarith [hr.2.1, hq.2.2]
    rcases hP.subset_or_subset (hAo le_rfl (by norm_num) : IsOpen (A '' (univ ×ˢ Ioo (-(1 / 2)) 0)))
      (hAo (by norm_num) le_rfl : IsOpen (A '' (univ ×ˢ Ioo 0 (1 / 2)))) hdisj
      (by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨q, hq, hq0, hqp⟩ := hnear p hp.2
        rcases lt_or_gt_of_ne hq0 with h | h
        exacts [Or.inl ⟨q, ⟨mem_univ _, hq.1, h⟩, hqp⟩, Or.inr ⟨q, ⟨mem_univ _, h, hq.2⟩, hqp⟩])
      with hsub | hsub
    · refine ⟨1, Or.inl rfl, fun p hp => ?_⟩
      obtain ⟨q, hq, hqp⟩ := hsub ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
      exact ⟨q, ⟨hq.2.1, by linarith [hq.2.2]⟩, by linarith [hq.2.2], hqp⟩
    · refine ⟨-1, Or.inr rfl, fun p hp => ?_⟩
      obtain ⟨q, hq, hqp⟩ := hsub ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
      exact ⟨q, ⟨by linarith [hq.2.1], hq.2.2⟩, by linarith [hq.2.1], hqp⟩
  -- a thin strip on the other side misses the second annulus
  obtain ⟨u', v', -, hv', hu', h0v', huv'⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℝ)))
    (((isCompact_univ.prod (isCompact_Icc (a := ε) (b := 1))).image hBc).isClosed
      |>.isOpen_compl.preimage hAc)
    fun p hp => by
      rintro ⟨q, hq, hqp⟩
      obtain ⟨r, hr, hrq⟩ : B q ∈ B '' (univ ×ˢ {0}) := by
        rw [hB0, ← hAmid, hqp]
        exact mem_image_of_mem A ⟨mem_univ _, hp.2⟩
      have e' := hBi ⟨mem_univ _, by simp [show r.2 = 0 from hr.2]⟩
        ⟨mem_univ _, hε0.le.trans hq.2.1, hq.2.2⟩ hrq
      have := hq.2
      rw [← e', show r.2 = 0 from hr.2] at this
      linarith [this.1]
  obtain ⟨η', hη', hηv'⟩ := Metric.isOpen_iff.1 hv' 0 (h0v' rfl)
  set δ := min η' (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hη' (by norm_num)
  have hδh : δ ≤ 1 / 2 := min_le_right _ _
  have hmiss : ∀ (z : Circle) (s : ℝ), 0 < σ * s → σ * s < δ →
      ∀ q : Circle × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → A (z, s) ≠ B q := by
    intro z s hs hsδ q hq h
    have habs : |s| < δ := by
      rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith
    have hs' : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
      ⟨by linarith [(abs_lt.1 habs).1], by linarith [(abs_lt.1 habs).2]⟩
    rcases lt_or_ge q.2 ε with hlt | hge
    · rcases hq.1.eq_or_lt with h0 | h0
      · obtain ⟨r, hr, hrq⟩ : B q ∈ A '' (univ ×ˢ {0}) := by
          rw [hAmid, ← hB0]
          exact mem_image_of_mem B ⟨mem_univ _, h0.symm⟩
        have e' := hAi ⟨mem_univ _, by simp [show r.2 = 0 from hr.2]⟩
          ⟨mem_univ _, hs'⟩ (hrq.trans h.symm)
        rw [e'] at hr
        have : s = 0 := hr.2
        rw [this, mul_zero] at hs
        exact lt_irrefl _ hs
      · obtain ⟨r, hr, hrσ, hrq⟩ := hside q ⟨h0, hlt⟩
        have e' := hAi ⟨mem_univ _, hr.1.le, hr.2.le⟩ ⟨mem_univ _, hs'⟩ (hrq.trans h.symm)
        rw [e'] at hrσ
        linarith
    · refine huv' (show (z, s) ∈ u' ×ˢ v' from ⟨hu' (mem_univ _), hηv' ?_⟩)
        ⟨q, ⟨mem_univ _, hge, hq.2⟩, h.symm⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      linarith [min_le_left η' (1 / 2)]
  -- the two parametrisations of the curve agree after a homeomorphism of the circle
  obtain ⟨τ, hτc, hτ⟩ : ∃ τ : Circle → Circle, Continuous τ ∧
      (Injective τ ∧ ∀ z, A (τ z, 0) = B (z, 0)) := by
    have hA0i : Injective fun z : Circle => A (z, 0) := fun z w h =>
      congrArg Prod.fst (hAi ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, by norm_num⟩ h)
    have hA0 : IsClosedEmbedding fun z : Circle => A (z, 0) :=
      (hAc.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding hA0i
    have hmem : ∀ z, ∃ w, A (w, 0) = B (z, 0) := fun z => by
      obtain ⟨⟨w, t⟩, ⟨-, rfl⟩, hw⟩ :=
        (hB0.trans hAmid.symm).subset (mem_image_of_mem B
          (show (z, (0 : ℝ)) ∈ univ ×ˢ {0} from ⟨mem_univ z, rfl⟩))
      exact ⟨w, hw⟩
    choose τ hτ using hmem
    refine ⟨τ, hA0.isInducing.continuous_iff.2 ?_, fun z w h => ?_, hτ⟩
    · rw [show (fun z : Circle => A (z, 0)) ∘ τ = fun z => B (z, 0) from funext hτ]
      exact hBc.comp (continuous_id.prodMk continuous_const)
    · exact congrArg Prod.fst (hBi ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, by norm_num⟩
        ((hτ z).symm.trans ((congrArg (fun x => A (x, 0)) h).trans (hτ w))))
  -- the level to reach
  obtain ⟨u'', v'', -, hv'', hu'', h1v'', huv''⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (1 : ℝ))) (hV.preimage hBc)
    fun p hp => hdV (by rw [show p = (p.1, 1) from Prod.ext rfl hp.2]; exact hB1 _)
  obtain ⟨η'', hη'', hηv''⟩ := Metric.isOpen_iff.1 hv'' 1 (h1v'' rfl)
  set s₀ := max (1 - η'' / 2) (1 / 2) with hs₀
  have hs00 : 0 < s₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hs01 : s₀ < 1 := max_lt (by linarith) (by norm_num)
  set k := (1 - s₀) / s₀ with hk
  have hk0 : 0 < k := div_pos (by linarith) hs00
  -- the cylinder
  set Γ : Circle × ℝ → S := fun p =>
    if 0 ≤ p.2 then B (p.1, max p.2 0 / (max p.2 0 + k))
    else A (τ p.1, σ * (δ * (max (-p.2) 0 / (max (-p.2) 0 + 1)))) with hΓ
  have hΓc : Continuous Γ := by
    have h1 : Continuous fun p : Circle × ℝ => B (p.1, max p.2 0 / (max p.2 0 + k)) :=
      hBc.comp (continuous_fst.prodMk (((continuous_snd.max continuous_const)).div
        ((continuous_snd.max continuous_const).add continuous_const) fun p =>
          (by have := le_max_right p.2 0; positivity)))
    have h2 : Continuous fun p : Circle × ℝ =>
        A (τ p.1, σ * (δ * (max (-p.2) 0 / (max (-p.2) 0 + 1)))) :=
      hAc.comp ((hτc.comp continuous_fst).prodMk (continuous_const.mul (continuous_const.mul
        ((continuous_snd.neg.max continuous_const).div
          ((continuous_snd.neg.max continuous_const).add continuous_const) fun p =>
            (by have := le_max_right (-p.2) 0; positivity)))))
    refine Continuous.if_le h1 h2 continuous_const continuous_snd fun p hp => ?_
    simp [← hp, hτ.2 p.1]
  have hpos : ∀ t : ℝ, 0 ≤ t → t / (t + k) ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hneg : ∀ t : ℝ, t < 0 → 0 < σ * (σ * (δ * (-t / (-t + 1)))) ∧
      σ * (σ * (δ * (-t / (-t + 1)))) < δ := fun t ht => by
    have h1 : 0 < -t / (-t + 1) := div_pos (by linarith) (by linarith)
    have h2 : -t / (-t + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    rw [← mul_assoc, show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
    exact ⟨mul_pos hδ0 h1, mul_lt_of_lt_one_right hδ0 h2⟩
  have hΓp : ∀ p : Circle × ℝ, 0 ≤ p.2 → Γ p = B (p.1, p.2 / (p.2 + k)) := fun p hp => by
    simp [hΓ, hp]
  have hΓn : ∀ p : Circle × ℝ, p.2 < 0 →
      Γ p = A (τ p.1, σ * (δ * (-p.2 / (-p.2 + 1)))) := fun p hp => by
    simp [hΓ, hp.not_ge, max_eq_left (neg_nonneg.2 hp.le)]
  have hΓi : Injective Γ := by
    intro p q h
    rcases le_or_gt 0 p.2 with hp | hp <;> rcases le_or_gt 0 q.2 with hq | hq
    · rw [hΓp p hp, hΓp q hq] at h
      have e' := hBi ⟨mem_univ _, Ico_subset_Icc_self (hpos _ hp)⟩
        ⟨mem_univ _, Ico_subset_Icc_self (hpos _ hq)⟩ h
      obtain ⟨e1, e2⟩ := Prod.mk.inj e'
      rw [div_eq_div_iff (by linarith) (by linarith)] at e2
      exact Prod.ext e1 (mul_right_cancel₀ hk0.ne' (by linarith))
    · rw [hΓp p hp, hΓn q hq] at h
      exact (hmiss _ _ (hneg _ hq).1 (hneg _ hq).2 _ (Ico_subset_Icc_self (hpos _ hp)) h.symm).elim
    · rw [hΓn p hp, hΓp q hq] at h
      exact (hmiss _ _ (hneg _ hp).1 (hneg _ hp).2 _ (Ico_subset_Icc_self (hpos _ hq)) h).elim
    · rw [hΓn p hp, hΓn q hq] at h
      have hm : ∀ t : ℝ, t < 0 → σ * (δ * (-t / (-t + 1))) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
        fun t ht => by
          obtain ⟨h1, h2⟩ := hneg t ht
          rcases hσ with rfl | rfl <;> constructor <;> linarith
      have e' := hAi ⟨mem_univ _, hm _ hp⟩ ⟨mem_univ _, hm _ hq⟩ h
      obtain ⟨e1, e2⟩ := Prod.mk.inj e'
      have e3 := mul_left_cancel₀ hδ0.ne'
        (mul_left_cancel₀ (by rcases hσ with rfl | rfl <;> norm_num) e2)
      rw [div_eq_div_iff (by linarith) (by linarith)] at e3
      exact Prod.ext (hτ.1 e1) (by linarith)
  have hΓopen : ∀ O : Set (Circle × ℝ), IsOpen O → IsOpen (Γ '' O) ∧ Γ '' O ⊆ (I.boundary S)ᶜ :=
    fun O hO => isOpen_cylinder_image (I := I) hE hO hΓc.continuousOn hΓi.injOn
  refine ⟨Γ '' (univ ×ˢ {1}), Γ, ⟨.of_continuous_injective_isOpenMap hΓc hΓi fun O hO =>
    (hΓopen O hO).1, image_univ ▸ (hΓopen univ isOpen_univ).2, ?_, rfl⟩, ?_⟩
  · rw [← hB0]
    refine image_congr fun p hp => ?_
    rw [hΓp p (show p.2 = 0 from hp.2).ge, show p.2 = 0 from hp.2, zero_div,
      ← show p.2 = 0 from hp.2]
  · rintro _ ⟨p, hp, rfl⟩
    rw [hΓp p (by rw [show p.2 = 1 from hp.2]; norm_num), show p.2 = 1 from hp.2]
    refine huv'' ⟨hu'' (mem_univ _), hηv'' ?_⟩
    have : 1 / (1 + k) = s₀ := by
      rw [hk]
      field_simp
      ring
    rw [Metric.mem_ball, this, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    linarith [le_max_left (1 - η'' / 2) (1 / 2)]

end BordismPresentation.Markings
