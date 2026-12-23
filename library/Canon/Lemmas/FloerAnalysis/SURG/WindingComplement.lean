/-
The complement of the winding family and the core of the meridian.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple

/-!
# The complement of the winding family and the meridian

The longitude crosses the meridian in one point and a parallel of it joins the two sides of the
meridian.  So the surface cut along the longitude, the meridian and the translates of the other
cores is connected, also with the translates thickened to bands, and winding keeps this.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isPreconnected_long_core`: before winding.
* `FloerAnalysis.Surgery.WindingFrame.isPreconnected_winding_core`: after winding, with bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand)

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

omit [RiemannSurface S] in
/-- The translates are the longitude's family off the index of the meridian. -/
theorem winding_eq_longFamily (a b : ℕ) {j : Fin d} (hj : j ≠ F.μ) :
    F.winding a b j = F.longFamily j := by
  rw [winding, windingFamily, update_of_ne hj]

/-- The longitude, the translates and the meridian do not disconnect the surface. -/
theorem isPreconnected_long_core :
    IsPreconnected (Manifold3.circleSet F.longFamily ∪ range (F.core F.μ))ᶜ := by
  have : CompactSpace S := F.isOfType.compactSpace
  set A : Set S := Manifold3.circleSet F.longFamily
  set Y : Set S := (A ∪ range (F.core F.μ))ᶜ with hY
  have hband := F.isBand F.μ
  have htr : ∀ j, j ≠ F.μ → ∀ u, ∃ s, F.longFamily j u = F.band j (s, translateHeight s) :=
    fun j hj u => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      exact ⟨s, by rw [← F.winding_eq_longFamily 0 0 hj, F.winding_exp 0 0 hj]⟩
  -- the circles of the family that meet the strip of the meridian
  have hAband : ∀ p : ℝ × ℝ, |p.2| < 1 → F.band F.μ p ∈ A →
      ∃ k : ℤ, p.1 - F.s₀ = k * (2 * π) := by
    intro p hp h
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [longFamily, update_self] at hu
      exact (F.eq_of_long_eq hp hu).2
    · obtain ⟨s, hs⟩ := htr j hj u
      rw [hs] at hu
      exact absurd (F.band_disjoint j F.μ _ p
        ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hp hu) hj
  have hcore : ∀ p : ℝ × ℝ, |p.2| < 1 → F.band F.μ p ∈ range (F.core F.μ) → p.2 = 0 := by
    rintro p hp ⟨u, hu⟩
    obtain ⟨s, -, hs⟩ := F.exists_core_eq F.μ u
    exact (hband.injective (s, 0) p (by simp) hp (hs.symm.trans hu)).1.symm
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun j => by
    refine (isCompact_range ?_).isClosed
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [longFamily, update_self]
      exact F.isRadius.isSmoothEmbedding.contMDiff.continuous
    · rw [← F.winding_eq_longFamily 0 0 hj]
      exact (F.isSmoothEmbedding_winding 0 0 j).contMDiff.continuous
  have hMc : IsClosed (range (F.core F.μ)) :=
    (isCompact_range (F.isSmoothEmbedding_core F.μ).contMDiff.continuous).isClosed
  -- the two halves of the strip cut along the longitude
  set P : Bool → Set S := fun σ => F.band F.μ '' (Ioo F.s₀ (F.s₀ + 2 * π) ×ˢ
    if σ then Ioo 0 1 else Ioo (-1) 0) with hP
  have hPY : ∀ σ, P σ ⊆ Y := by
    rintro σ _ ⟨p, ⟨h1, h2⟩, rfl⟩
    have hp : |p.2| < 1 ∧ p.2 ≠ 0 := by
      cases σ <;> simp only [mem_Ioo, Bool.false_eq_true, if_false, if_true] at h2
      exacts [⟨abs_lt.2 ⟨h2.1, by linarith⟩, h2.2.ne⟩, ⟨abs_lt.2 ⟨by linarith, h2.2⟩, h2.1.ne'⟩]
    rintro (h | h)
    · obtain ⟨k, hk⟩ := hAband p hp.1 h
      have hk0 : (0 : ℝ) < k := by nlinarith [h1.1, Real.two_pi_pos]
      have hk1 : (k : ℝ) < 1 := by nlinarith [h1.2, Real.two_pi_pos]
      norm_cast at hk0 hk1
      omega
    · exact hp.2 (hcore p hp.1 h)
  have hPc : ∀ σ, IsPreconnected (P σ) := fun σ => (isPreconnected_Ioo.prod (by
    cases σ <;> exact isPreconnected_Ioo)).image _ hband.contMDiff.continuous.continuousOn
  have hmemP : ∀ {p : ℝ × ℝ}, |p.2| < 1 → p.2 ≠ 0 → (¬ ∃ k : ℤ, p.1 - F.s₀ = k * (2 * π)) →
      F.band F.μ p ∈ P (decide (0 < p.2)) := by
    intro p hp h0 hk
    refine ⟨(toIocMod Real.two_pi_pos F.s₀ p.1, p.2), ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc Real.two_pi_pos F.s₀ p.1
      refine ⟨h1, lt_of_le_of_ne h2 fun he => hk ⟨toIocDiv Real.two_pi_pos F.s₀ p.1 + 1, ?_⟩⟩
      have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos F.s₀ p.1
      simp only at he
      rw [he, zsmul_eq_mul] at this
      push_cast
      linarith
    · rw [abs_lt] at hp
      rcases lt_or_gt_of_ne h0 with h | h <;> simp [h, h.le.not_gt, hp.1, hp.2]
    · rw [toIocMod, zsmul_eq_mul, show p.1 - (toIocDiv Real.two_pi_pos F.s₀ p.1 : ℝ) * (2 * π) =
        p.1 + ((-toIocDiv Real.two_pi_pos F.s₀ p.1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        hband.periodic_int]
  -- a parallel of the longitude
  obtain ⟨L, hL, hL0⟩ : ∃ L : ℝ × ℝ → S, IsBand L ∧ (∀ θ, L (θ, 0) = F.long (Circle.exp θ)) ∧
      ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| < 1 → L p ∉ range (F.longFamily j) := by
    have hfam : CurveFamily.IsCurveFamily (d := 1) fun _ => F.long :=
      TorusChart.isCurveFamily (fun _ => F.isRadius.isSmoothEmbedding)
        fun i j h => absurd (Subsingleton.elim i j) h
    set K : Set S := ⋃ j, ⋃ (_ : j ≠ F.μ), range (F.longFamily j)
    have hK : IsClosed K := isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun hj => by
      rw [← F.winding_eq_longFamily 0 0 hj]
      exact (isCompact_range (F.isSmoothEmbedding_winding 0 0 j).contMDiff.continuous).isClosed
    obtain ⟨L, hL, hL0, hLK, -⟩ := Isotopy.exists_isBand (n := Unit)
      (γ := fun _ θ => F.long (Circle.exp θ))
      (fun _ => F.isRadius.isSmoothEmbedding.contMDiff.comp contMDiff_circleExp)
      (fun _ θ => by simp [Circle.periodic_exp θ]) (fun _ s => by
        rw [RegionIndex.curveVelocity_comp_exp (hfam.contMDiff 0)]
        exact hfam.velocity_ne_zero 0 _)
      (fun _ s t h => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective 0 h)
        exact ⟨m, by linarith⟩)
      (fun a b h => absurd (Subsingleton.elim a b) h) hK (fun _ => by
        refine disjoint_left.2 ?_
        rintro _ ⟨θ, rfl⟩ h
        obtain ⟨j, hj, u, hu⟩ := mem_iUnion₂.1 h
        obtain ⟨s, hs⟩ := htr j hj u
        exact F.long_notMem_band j _ _ hj ((translateHeight_spec.2.2 s).trans_lt (by norm_num))
          (hu.symm.trans hs))
    exact ⟨L (), hL (), fun θ => hL0 () θ, fun j hj p hp h =>
      hLK () p hp (mem_iUnion₂.2 ⟨j, hj, h⟩)⟩
  obtain ⟨hL0, hLK⟩ := hL0
  have hLc := hL.contMDiff.continuous
  -- the parallel misses the meridian and begins and ends in the two halves
  set I : Set ℝ := Icc (1 / 2) (2 * π - 1 / 2)
  have hIcore : ∀ θ ∈ I, L (θ, 0) ∉ range (F.core F.μ) := by
    rintro θ hθ ⟨u, hu⟩
    obtain ⟨s, -, hs⟩ := F.exists_core_eq F.μ u
    rw [hL0, hs] at hu
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (F.eq_of_long_eq (p := (s, 0)) (by simp) hu.symm).1
    simp only [zero_add] at hk
    have hk0 : (0 : ℝ) < k := by nlinarith [hθ.1, Real.two_pi_pos]
    have hk1 : (k : ℝ) < 1 := by nlinarith [hθ.2, Real.two_pi_pos]
    norm_cast at hk0 hk1
    omega
  obtain ⟨ε, hε, hεI⟩ : ∃ ε > 0, ∀ θ ∈ I, ∀ t : ℝ, |t| < ε →
      L (θ, t) ∉ range (F.core F.μ) := by
    obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := (1 / 2 : ℝ))
      (b := 2 * π - 1 / 2)) isCompact_singleton (hMc.isOpen_compl.preimage hLc)
      (show I ×ˢ ({0} : Set ℝ) ⊆ L ⁻¹' (range (F.core F.μ))ᶜ from
        fun ⟨θ, t⟩ ⟨hθ, (ht : t = 0)⟩ => by subst ht; exact hIcore θ hθ)
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
    exact ⟨ε, hε, fun θ hθ t ht =>
      huv ⟨hu hθ, hεv (by simpa [Real.dist_eq] using ht)⟩⟩
  have hends : ∀ σ : Bool, ∀ᶠ t in 𝓝 (0 : ℝ),
      L (if σ then 1 / 2 else 2 * π - 1 / 2, t) ∈
        F.band F.μ '' (univ ×ˢ if σ then Ioo 0 1 else Ioo (-1) 0) := by
    intro σ
    refine (hLc.comp (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
      (((hband.isOpen_image (isOpen_univ.prod (by cases σ <;> exact isOpen_Ioo)) fun p hp => by
        cases σ <;> simp only [mem_prod, mem_Ioo, Bool.false_eq_true, if_false, if_true] at hp <;>
          exact abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)).mem_nhds ?_)
    simp only [comp_apply, id_eq, hL0]
    cases σ
    · refine ⟨(F.s₀, -(1 / 2)), ⟨trivial, by norm_num⟩, ?_⟩
      rw [← F.isRadius.apply_exp _ (by norm_num)]
      exact congrArg F.long (Circle.exp_eq_exp.2 ⟨-1, by simp; ring⟩)
    · exact ⟨(F.s₀, 1 / 2), ⟨trivial, by norm_num⟩, (F.isRadius.apply_exp _ (by norm_num)).symm⟩
  obtain ⟨η, hη, hηε, hη1, hηend⟩ : ∃ η : ℝ, η ≠ 0 ∧ |η| < ε ∧ |η| < 1 ∧ ∀ σ : Bool,
      L (if σ then 1 / 2 else 2 * π - 1 / 2, η) ∈
        F.band F.μ '' (univ ×ˢ if σ then Ioo 0 1 else Ioo (-1) 0) := by
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hends)
    set η := min ρ (min ε 1) / 2
    have hm : 0 < min ρ (min ε 1) := lt_min hρ (lt_min hε one_pos)
    have h1 := min_le_left ρ (min ε 1)
    have h2 := (min_le_right ρ (min ε 1)).trans (min_le_left ε 1)
    have h3 := (min_le_right ρ (min ε 1)).trans (min_le_right ε 1)
    have ha : |η| = η := abs_of_pos (by positivity)
    refine ⟨η, by positivity, ?_, ?_, fun σ => h ?_ σ⟩ <;> first
      | rw [ha]; simp only [η]; linarith
      | rw [Real.dist_eq, sub_zero, ha]; simp only [η]; linarith
  set π₁ : Set S := (fun θ => L (θ, η)) '' I
  have hπY : π₁ ⊆ Y := by
    rintro _ ⟨θ, hθ, rfl⟩ (h | h)
    · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
      rcases eq_or_ne j F.μ with rfl | hj
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rw [longFamily, update_self, ← hL0] at hu
        exact hη (hL.injective (s, 0) (θ, η) (by simp) hη1 hu).1.symm
      · exact hLK j hj _ hη1 ⟨u, hu⟩
    · exact hεI θ hθ η hηε h
  have hπP : ∀ σ, (π₁ ∩ P σ).Nonempty := by
    intro σ
    obtain ⟨p, ⟨-, hp⟩, hpe⟩ := hηend σ
    set θ : ℝ := if σ then 1 / 2 else 2 * π - 1 / 2
    have hθI : θ ∈ I := by
      cases σ <;> simp only [θ, I, Bool.false_eq_true, if_false, if_true, mem_Icc] <;>
        constructor <;> linarith [Real.two_le_pi]
    have hp1 : |p.2| < 1 ∧ p.2 ≠ 0 ∧ decide (0 < p.2) = σ := by
      cases σ <;> simp only [mem_Ioo, Bool.false_eq_true, if_false, if_true] at hp
      · exact ⟨abs_lt.2 ⟨hp.1, by linarith⟩, hp.2.ne, decide_eq_false hp.2.le.not_gt⟩
      · exact ⟨abs_lt.2 ⟨by linarith, hp.2⟩, hp.1.ne', decide_eq_true hp.1⟩
    have hk : ¬ ∃ k : ℤ, p.1 - F.s₀ = k * (2 * π) := by
      rintro ⟨k, hk⟩
      refine hπY ⟨θ, hθI, rfl⟩ (Or.inl (mem_iUnion.2 ⟨F.μ, Circle.exp p.2, ?_⟩))
      show _ = L (θ, η)
      rw [longFamily, update_self, F.isRadius.apply_exp _ hp1.1, ← hband.periodic_int k,
        ← hpe, show F.s₀ + k * (2 * π) = p.1 by linarith]
    have hmem := hmemP hp1.1 hp1.2.1 hk
    rw [hp1.2.2, hpe] at hmem
    exact ⟨L (θ, η), ⟨θ, hθI, rfl⟩, hmem⟩
  -- the component of the halves is everything
  have hZ : IsPreconnected Aᶜ := F.long_isPreconnected
  have hopen : IsOpen Y := (hAc.union hMc).isOpen_compl
  obtain ⟨y₀, hy₀π, hy₀⟩ := hπP true
  set U := connectedComponentIn Y y₀
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hPU : ∀ σ, P σ ⊆ U := fun σ => by
    obtain ⟨y, hyπ, hy⟩ := hπP σ
    have hy' : y ∈ U := (isPreconnected_Icc.image _ (hLc.comp (by fun_prop)).continuousOn
      ).subset_connectedComponentIn hy₀π hπY hyπ
    rw [show U = connectedComponentIn Y y from connectedComponentIn_eq hy']
    exact (hPc σ).subset_connectedComponentIn hy (hPY σ)
  set V : Set S := F.band F.μ '' {p | |p.2| < 1} ∩ Aᶜ
  have hVo : IsOpen V := (hband.isOpen_image
    (isOpen_lt continuous_snd.abs continuous_const) fun _ hp => hp).inter hAc.isOpen_compl
  have hVU : V ⊆ U ∪ range (F.core F.μ) := by
    rintro _ ⟨⟨p, hp, rfl⟩, hpA⟩
    rcases eq_or_ne p.2 0 with h0 | h0
    · exact Or.inr ⟨Circle.exp p.1, by rw [F.core_exp, ← h0]⟩
    refine Or.inl (hPU _ (hmemP hp h0 fun ⟨k, hk⟩ => hpA ?_))
    refine mem_iUnion.2 ⟨F.μ, Circle.exp p.2, ?_⟩
    rw [longFamily, update_self, F.isRadius.apply_exp _ hp, ← hband.periodic_int k,
      show F.s₀ + k * (2 * π) = p.1 by linarith]
  suffices hYU : Y ⊆ U by
    rw [Subset.antisymm hYU (connectedComponentIn_subset Y y₀)]
    exact isPreconnected_connectedComponentIn
  intro x hx
  by_contra hxU
  set O : Set S := ⋃ y ∈ Y \ U, connectedComponentIn Y y
  have hOo : IsOpen O := isOpen_biUnion fun y _ => hopen.connectedComponentIn
  have hOU : Disjoint O U := disjoint_left.2 fun z hz hzU => by
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
    refine hy.2 ?_
    rw [show U = connectedComponentIn Y y from
      (connectedComponentIn_eq hzU).trans (connectedComponentIn_eq hzy).symm]
    exact mem_connectedComponentIn hy.1
  have hcover : Aᶜ ⊆ (U ∪ V) ∪ O := by
    intro z hz
    by_cases hzM : z ∈ range (F.core F.μ)
    · obtain ⟨u, rfl⟩ := hzM
      obtain ⟨s, -, hs⟩ := F.exists_core_eq F.μ u
      exact Or.inl (Or.inr ⟨⟨(s, 0), by simp, hs.symm⟩, hz⟩)
    · have hzY : z ∈ Y := fun h => h.elim hz hzM
      by_cases hzU : z ∈ U
      exacts [Or.inl (Or.inl hzU),
        Or.inr (mem_iUnion₂.2 ⟨z, ⟨hzY, hzU⟩, mem_connectedComponentIn hzY⟩)]
  obtain ⟨z, -, hz1, hz2⟩ := hZ (U ∪ V) O (hopen.connectedComponentIn.union hVo) hOo hcover
    ⟨y₀, fun h => hPY true hy₀ (Or.inl h), Or.inl (mem_connectedComponentIn (hPY true hy₀))⟩
    ⟨x, fun h => hx (Or.inl h),
      mem_iUnion₂.2 ⟨x, ⟨hx, hxU⟩, mem_connectedComponentIn hx⟩⟩
  have hzM : z ∉ range (F.core F.μ) := fun h => by
    obtain ⟨y, -, hzy⟩ := mem_iUnion₂.1 hz2
    exact connectedComponentIn_subset Y y hzy (Or.inr h)
  exact disjoint_left.1 hOU hz2 (hz1.elim id fun h => (hVU h).resolve_right hzM)

/-- **Winding keeps it, with bands about the translates.**  When the cores of the bands `H` are
the translates and the bands miss the strip of the meridian and the longitude, the surface is
connected off the bands of half width, the wound longitude and the meridian. -/
theorem isPreconnected_winding_core (a b : ℕ) {t : ℕ} {H : Fin t → ℝ × ℝ → S}
    (hH : ∀ i, IsBand (H i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → H i p = H j q → i = j)
    (hμ : ∀ i (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → H i p ≠ F.band F.μ q)
    (hlong : ∀ i (p : ℝ × ℝ) u, |p.2| < 1 → H i p ≠ F.long u)
    (hcores : (⋃ i, range fun s => H i (s, 0)) =
      ⋃ j ∈ ({F.μ}ᶜ : Set (Fin d)), range (F.winding a b j)) :
    IsPreconnected ((⋃ i, H i '' {p | |p.2| < 1 / 2}) ∪
      (range (F.winding a b F.μ) ∪ range (F.core F.μ)))ᶜ := by
  have hband := F.isBand F.μ
  set e := hband.shiftDiffeomorph
    (isMiddle.isShift (by norm_num : (1 / 2 : ℝ) < 1) a b) with he
  have hcoe : ⇑e = bandShift (F.band F.μ) (windingShift (1 / 2) (1 / 4) a b) := rfl
  have hlongF : Manifold3.circleSet F.longFamily =
      (⋃ i, range fun s => H i (s, 0)) ∪ range F.long := by
    rw [hcores]
    refine Subset.antisymm (iUnion_subset fun j => ?_)
      (union_subset (iUnion₂_subset fun j hj => ?_) ?_)
    · rcases eq_or_ne j F.μ with rfl | hj
      · rw [longFamily, update_self]
        exact subset_union_right
      · rw [← F.winding_eq_longFamily a b hj]
        exact (subset_biUnion_of_mem (u := fun j => range (F.winding a b j)) hj).trans
          subset_union_left
    · rw [F.winding_eq_longFamily a b hj]
      exact subset_iUnion (fun j => range (F.longFamily j)) j
    · exact (subset_iUnion (fun j => range (F.longFamily j)) F.μ).trans' (by
        rw [longFamily, update_self])
  have hpush : IsPreconnected
      ((⋃ i, H i '' {p | |p.2| < 1 / 2}) ∪ (range F.long ∪ range (F.core F.μ)))ᶜ := by
    refine isPreconnected_diff_strips hH hd (fun i p hp => ?_) (by norm_num) (by norm_num) ?_
    · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
      · exact hlong i p u hp hu.symm
      · obtain ⟨s, -, hs⟩ := F.exists_core_eq F.μ u
        exact hμ i p (s, 0) hp (by simp) (hu.symm.trans hs)
    · rw [← union_assoc, ← hlongF]
      exact F.isPreconnected_long_core
  have h1 : e '' range F.long = range (F.winding a b F.μ) := by
    rw [winding_self, ← range_comp, hcoe]
    rfl
  have h2 : e '' range (F.core F.μ) = range (F.core F.μ) := by
    have hsh : ∀ s, e (F.core F.μ (Circle.exp s)) =
        F.core F.μ (Circle.exp (s + windingShift (1 / 2) (1 / 4) a b 0)) := fun s => by
      rw [hcoe, F.core_exp, F.core_exp, hband.bandShift_apply _ (p := (s, 0)) (by simp)]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      exact ⟨_, (hsh s).symm⟩
    · rintro _ ⟨u, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      refine ⟨_, mem_range_self (Circle.exp (s - windingShift (1 / 2) (1 / 4) a b 0)), ?_⟩
      rw [hsh, sub_add_cancel]
  have h3 : e '' (⋃ i, H i '' {p | |p.2| < 1 / 2}) = ⋃ i, H i '' {p | |p.2| < 1 / 2} := by
    have hfix : ∀ x ∈ ⋃ i, H i '' {p : ℝ × ℝ | |p.2| < 1 / 2}, e x = x := by
      intro x hx
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
      rw [hcoe, bandShift_of_notMem]
      exact fun q hq h => hμ i p q (lt_trans hp (by norm_num)) hq h.symm
    exact (image_congr hfix).trans (image_id' _)
  rw [← h1, ← h2, ← h3, ← image_union, ← image_union, ← image_compl_eq (f := ⇑e) e.bijective]
  exact hpush.image _ e.continuous.continuousOn

end WindingFrame

end FloerAnalysis.Surgery
