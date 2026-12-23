import Canon.Bridge.Proofs.Manifold3.TubeTorus.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening

/-!
# Solid tori recognised from their punctured part

Let the punctured open solid torus be embedded in a three-manifold so that its inner end runs into
the core of an open solid torus there and fills a neighbourhood of that core, and let the
longitude of the punctured one go round that core zero times.  Then the punctured closed unit
torus and the core are a solid torus, whose meridian is isotopic to the longitude.

## Main results

* `Canon.exists_solidTorus_of_end`
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace Canon

open Manifold3.TubeTorus

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The closed unit solid torus without its core. -/
def puncturedUnitTube : Set (Circle × ℂ) := {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ 1}

/-- A punctured closed unit solid torus running into the core of an open solid torus, with a
longitude which goes round that core zero times, is a solid torus once the core is added, and the
meridian of this is isotopic to the longitude. -/
theorem exists_solidTorus_of_end {ρ : Circle × ℂ → M} (hρ : IsOpenEmbedding ρ)
    {T : Circle × ℂ → M} (hT : IsOpenEmbedding (T ∘ unpolar))
    (hcore : ∀ p, p.2 ≠ 0 → ∀ z, ρ (z, 0) ≠ T p)
    (hball : ∀ p ∈ puncturedUnitTube, T p ∈ range ρ)
    (hend : ∀ δ > 0, ∃ ε > 0, ∀ p : Circle × ℂ, p.2 ≠ 0 → ‖p.2‖ < ε →
      T p ∈ ρ '' (univ ×ˢ ball 0 δ))
    (hnhd : ∀ z, ρ (z, 0) ∈
      interior ((range fun z => ρ (z, 0)) ∪ T '' puncturedUnitTube))
    {a : C(Circle, Circle)} (ha : ∀ z, ∃ b, ρ (a z, b) = T (z, 1)) (hnull : a.Nullhomotopic) :
    ∃ f : SolidTorus → M, IsTube f ∧
      range f = (range fun z => ρ (z, 0)) ∪ T '' puncturedUnitTube ∧
      ∃ φ : Torus ≃ₜ Torus, (∀ t, f (SolidTorus.boundaryMap t) = T ((φ t).1, (φ t).2)) ∧
        (Slope.ofCoprime 0 1 isCoprime_one_right).IsRepresentedBy
          (φ '' SolidTorus.meridian) := by
  classical
  set c := range fun z => ρ (z, 0) with hc
  set V := c ∪ T '' puncturedUnitTube with hV
  -- the punctured tube in coordinates of the torus and the line
  have hTc : ContinuousOn T {p | p.2 ≠ 0} := by
    refine ContinuousOn.congr (hT.continuous.comp_continuousOn continuousOn_polar) fun p hp => ?_
    exact congrArg T (unpolar_polar hp).symm
  have hTinj : InjOn T {p | p.2 ≠ 0} := fun p hp q hq e => by
    have : polar p = polar q := hT.injective (by
      show T (unpolar (polar p)) = T (unpolar (polar q))
      rwa [unpolar_polar hp, unpolar_polar hq])
    rw [← unpolar_polar hp, ← unpolar_polar hq, this]
  have hθ : IsOpenEmbedding (fun x : Torus × ℝ => T (unpolar (x.1, -x.2))) :=
    hT.comp ((Homeomorph.refl Torus).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  set θ := fun x : Torus × ℝ => T (unpolar (x.1, -x.2)) with hθdef
  have hunit : ∀ x : Torus, unpolar (x, -(0 : ℝ)) = (x.1, (x.2 : ℂ)) := fun x => by
    simp [unpolar]
  have hcV : c ⊆ V := subset_union_left
  have hVρ : V ⊆ range ρ := union_subset (range_subset_iff.2 fun z => mem_range_self _)
    (image_subset_iff.2 hball)
  -- compactness
  have hVc : IsCompact V := by
    refine isCompact_of_finite_subcover fun {ι} U hU hcov => ?_
    have hcc : IsCompact c := isCompact_range (hρ.continuous.comp (by fun_prop))
    obtain ⟨s, hs⟩ := hcc.elim_finite_subcover U hU (hcV.trans hcov)
    have hO : IsOpen (ρ ⁻¹' ⋃ i ∈ s, U i) :=
      (isOpen_biUnion fun i _ => hU i).preimage hρ.continuous
    obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (0 : ℂ))) hO (by
        rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
        exact hs (mem_range_self z))
    obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv _ (hv0 rfl)
    obtain ⟨ε, hε, hεT⟩ := hend δ hδ
    set K := {p : Circle × ℂ | ε ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1} with hK
    have hK0 : ∀ p ∈ K, p.2 ≠ 0 := fun p hp h => by
      have := hp.1; rw [h, norm_zero] at this; linarith
    have hn : Continuous fun p : Circle × ℂ => ‖p.2‖ := by fun_prop
    have hKc : IsCompact K :=
      (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
        ((isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const))
        fun p hp => ⟨mem_univ _, mem_closedBall_zero_iff.2 hp.2⟩
    have hKV : K ⊆ puncturedUnitTube := fun p hp => ⟨hK0 p hp, hp.2⟩
    obtain ⟨t, ht⟩ := (hKc.image_of_continuousOn (hTc.mono hK0)).elim_finite_subcover U hU
      ((image_mono hKV).trans (subset_union_right.trans hcov))
    refine ⟨s ∪ t, union_subset (hs.trans ?_) ?_⟩
    · exact biUnion_mono (fun i hi => Finset.mem_union_left t hi) fun _ _ => subset_rfl
    · rintro _ ⟨p, hp, rfl⟩
      rcases lt_or_ge ‖p.2‖ ε with h | h
      · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, e⟩ := hεT p hp.1 h
        rw [← e]
        exact biUnion_mono (fun i hi => Finset.mem_union_left t hi) (fun _ _ => subset_rfl)
          (huv ⟨hu (mem_univ z), hδv hw⟩)
      · exact biUnion_mono (fun i hi => Finset.mem_union_right s hi) (fun _ _ => subset_rfl)
          (ht ⟨p, ⟨h, hp.2⟩, rfl⟩)
  -- connectedness
  have hPc : IsPreconnected (T '' puncturedUnitTube) := by
    have : puncturedUnitTube = unpolar '' (univ ×ˢ Iic (0 : ℝ)) := by
      ext p
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨polar p, ⟨mem_univ _, ?_⟩, unpolar_polar h0⟩
        exact Real.log_nonpos (norm_nonneg _) h1
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩
        exact ⟨unpolar_snd_ne_zero x, by rw [norm_unpolar_snd]; exact Real.exp_le_one_iff.2 hx⟩
    rw [this, image_image]
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    exact (isPreconnected_univ.prod isPreconnected_Iic).image _ hT.continuous.continuousOn
  have hclos : c ⊆ closure (T '' puncturedUnitTube) := by
    rintro _ ⟨z, rfl⟩
    refine mem_closure_iff.2 fun O hO hzO => ?_
    obtain ⟨u, hu, hzu, huV⟩ :=
      (mem_nhds_iff.1 ((hO.inter isOpen_interior).mem_nhds ⟨hzO, hnhd z⟩) :
        ∃ u ⊆ O ∩ interior V, IsOpen u ∧ ρ (z, 0) ∈ u)
    have hw : Filter.Tendsto (fun r : ℝ => ρ (z, (r : ℂ))) (𝓝[>] 0) (𝓝 (ρ (z, 0))) :=
      ((hρ.continuous.comp (by fun_prop)).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr0⟩ :=
      ((hw.eventually (hzu.mem_nhds huV)).and self_mem_nhdsWithin).exists
    obtain ⟨hrO, hrV⟩ := hu hr
    rcases interior_subset hrV with ⟨z', hz'⟩ | h
    · exact absurd (congrArg Prod.snd (hρ.injective hz')).symm
        (Complex.ofReal_ne_zero.2 (ne_of_gt hr0))
    · exact ⟨_, hrO, h⟩
  have hVconn : IsPreconnected V := hPc.subset_closure subset_union_right
    (union_subset hclos subset_closure)
  -- the collar
  have hθc : ∀ x, θ x ∉ c := fun x ⟨z, hz⟩ => hcore _ (unpolar_snd_ne_zero _) z hz
  have hside : ∀ x, θ x ∈ V ↔ 0 ≤ x.2 := by
    intro x
    constructor
    · rintro (h | ⟨p, hp, e⟩)
      · exact absurd h (hθc x)
      · rw [hTinj hp.1 (unpolar_snd_ne_zero _) e] at hp
        simpa [puncturedUnitTube, norm_unpolar_snd] using hp.2
    · intro h
      refine Or.inr ⟨_, ⟨unpolar_snd_ne_zero _, ?_⟩, rfl⟩
      rw [norm_unpolar_snd]
      exact Real.exp_le_one_iff.2 (by linarith)
  have hrange : ∀ p : Circle × ℂ, p.2 ≠ 0 → ∃ x, θ x = T p := fun p hp =>
    ⟨((polar p).1, -(polar p).2), by simp [θ, unpolar_polar hp]⟩
  have hfr : frontier V = range fun x => θ (x, 0) := by
    refine Subset.antisymm (fun y hy => ?_) (range_subset_iff.2 fun x => ?_)
    · have hyV : y ∈ V := hVc.isClosed.frontier_subset hy
      rcases hyV with ⟨z, rfl⟩ | ⟨p, hp, rfl⟩
      · exact absurd (hnhd z) hy.2
      · obtain ⟨⟨x, s⟩, hx⟩ := hrange p hp.1
        have hs : 0 ≤ s := (hside (x, s)).1 (hx ▸ Or.inr ⟨p, hp, rfl⟩)
        rcases hs.eq_or_lt with rfl | hs
        · exact ⟨x, hx⟩
        · refine absurd ?_ hy.2
          refine mem_interior.2 ⟨θ '' (univ ×ˢ Ioi 0), ?_, hθ.isOpenMap _
            (isOpen_univ.prod isOpen_Ioi), ⟨(x, s), ⟨mem_univ _, hs⟩, hx⟩⟩
          rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
          exact (hside q).2 (le_of_lt hq)
    · refine ⟨subset_closure ((hside _).2 le_rfl), fun hi => ?_⟩
      have hcont : Continuous fun s : ℝ => θ (x, s) := hθ.continuous.comp (by fun_prop)
      obtain ⟨s, hs, hs0⟩ := (((hcont.tendsto' 0 _ rfl).mono_left
        (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))).eventually
        (isOpen_interior.mem_nhds hi) |>.and self_mem_nhdsWithin).exists
      exact absurd ((hside (x, s)).1 (interior_subset hs)) (not_le.2 hs0)
  -- the longitude dies inside
  let γ : C(Circle, V) := ⟨fun z => ⟨T (z, 1), Or.inr ⟨(z, 1), ⟨one_ne_zero, by simp⟩, rfl⟩⟩,
    Continuous.subtype_mk (hTc.comp_continuous (by fun_prop) fun z => one_ne_zero) _⟩
  have hnullγ : γ.Nullhomotopic := by
    obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (0 : ℂ))) (isOpen_interior.preimage hρ.continuous) (by
        rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
        exact hnhd z)
    obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv _ (hv0 rfl)
    obtain ⟨ε, hε, hεT⟩ := hend δ hδ
    set η := min (ε / 2) 1 with hη
    have hη0 : 0 < η := lt_min (by linarith) one_pos
    -- the radius goes down from one to `η`
    let R : I → ℝ := fun s => (1 - (s : ℝ)) + s * η
    have hR0 : ∀ s, 0 < R s := fun s => by
      rcases s.2.2.eq_or_lt with h | h
      · simp [R, h, hη0]
      · have := mul_nonneg s.2.1 hη0.le
        simp only [R]; linarith
    have hR1 : ∀ s, R s ≤ 1 := fun s => by
      have := mul_le_mul_of_nonneg_left (min_le_right (ε / 2) 1) s.2.1
      simp only [R, ← hη] at this ⊢; linarith
    have hmem : ∀ s z, ((z : Circle), (R s : ℂ)) ∈ puncturedUnitTube := fun s z =>
      ⟨Complex.ofReal_ne_zero.2 (hR0 s).ne',
        by rw [Complex.norm_real, Real.norm_of_nonneg (hR0 s).le]; exact hR1 s⟩
    have hRc : Continuous R := by simp only [R]; fun_prop
    have hGc : Continuous fun x : I × Circle => T (x.2, (R x.1 : ℂ)) :=
      hTc.comp_continuous (f := fun x : I × Circle => ((x.2, (R x.1 : ℂ)) : Circle × ℂ))
        (by fun_prop) fun x => (hmem x.1 x.2).1
    let G : C(I × Circle, V) := ⟨fun x => ⟨T (x.2, (R x.1 : ℂ)), Or.inr ⟨_, hmem _ _, rfl⟩⟩,
      hGc.subtype_mk _⟩
    let back : C(range ρ, Circle × ℂ) :=
      ⟨hρ.isEmbedding.toHomeomorph.symm, hρ.isEmbedding.toHomeomorph.symm.continuous⟩
    let A : C(I × Circle, Circle × ℂ) := back.comp
      ⟨fun x => ⟨G x, hVρ (G x).2⟩, (continuous_subtype_val.comp G.continuous).subtype_mk _⟩
    have hA : ∀ x, ρ (A x) = G x := fun x =>
      congrArg Subtype.val (hρ.isEmbedding.toHomeomorph.apply_symm_apply _)
    have hA0 : ∀ z, (A (0, z)).1 = a z := fun z => by
      obtain ⟨b, hb⟩ := ha z
      have : A (0, z) = (a z, b) := hρ.injective (by
        rw [hA, hb]; show T (z, ((R 0 : ℝ) : ℂ)) = _; simp [R])
      rw [this]
    have hA1 : ∀ z, (A (1, z)).2 ∈ ball (0 : ℂ) δ := fun z => by
      obtain ⟨⟨b, w⟩, ⟨-, hw⟩, e⟩ := hεT ((z : Circle), (R 1 : ℂ)) (hmem 1 z).1 (by
        rw [Complex.norm_real, Real.norm_of_nonneg (hR0 1).le]
        have := min_le_left (ε / 2) 1
        simp only [R, Icc.coe_one, sub_self, one_mul, zero_add, hη]; linarith)
      have : A (1, z) = (b, w) := hρ.injective (by rw [hA, e]; rfl)
      rw [this]; exact hw
    have hin : ∀ p : Circle × ℂ, p.2 ∈ ball (0 : ℂ) δ → ρ p ∈ V := fun p hp =>
      interior_subset (huv ⟨hu (mem_univ p.1), hδv hp⟩)
    -- down to the core
    let γ₁ : C(Circle, V) := ⟨fun z => G (1, z), by fun_prop⟩
    let γ₂ : C(Circle, V) := ⟨fun z => ⟨ρ ((A (1, z)).1, 0), hcV (mem_range_self _)⟩,
      Continuous.subtype_mk (hρ.continuous.comp (by fun_prop)) _⟩
    have h₁ : γ.Homotopic γ₁ := ⟨⟨G, fun z => Subtype.ext (by
      show T (z, ((R 0 : ℝ) : ℂ)) = T (z, 1); simp [R]), fun z => rfl⟩⟩
    have h₂ : γ₁.Homotopic γ₂ := ⟨⟨⟨fun x => ⟨ρ ((A (1, x.2)).1, (1 - (x.1 : ℝ)) • (A (1, x.2)).2),
      hin _ (by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [x.1.2.2])]
        have := mem_ball_zero_iff.1 (hA1 x.2)
        nlinarith [x.1.2.1, norm_nonneg (A (1, x.2)).2])⟩,
      Continuous.subtype_mk (hρ.continuous.comp (by fun_prop)) _⟩,
      fun z => Subtype.ext (by
        show ρ ((A (1, z)).1, (1 - ((0 : I) : ℝ)) • (A (1, z)).2) = (G (1, z) : M)
        rw [← hA]; simp),
      fun z => Subtype.ext (by
        show ρ ((A (1, z)).1, (1 - ((1 : I) : ℝ)) • (A (1, z)).2) = ρ ((A (1, z)).1, 0)
        simp)⟩⟩
    let core : C(Circle, V) := ⟨fun z => ⟨ρ (z, 0), hcV (mem_range_self z)⟩,
      Continuous.subtype_mk (hρ.continuous.comp (by fun_prop)) _⟩
    let a₁ : C(Circle, Circle) := ⟨fun z => (A (1, z)).1, by fun_prop⟩
    have h₃ : a.Homotopic a₁ := ⟨⟨⟨fun x => (A x).1, by fun_prop⟩, hA0, fun z => rfl⟩⟩
    obtain ⟨y, hy⟩ := hnull
    exact ⟨core y, (h₁.trans h₂).trans
      (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl core) (h₃.symm.trans hy))⟩
  obtain ⟨f, hf, hfV, φ, hφ, hs⟩ := exists_solidTorus_of_null_slope Smoothing.handleStraightens
    hρ hθ hVc hVconn hVρ hside hfr isCoprime_one_right γ (fun z => by
      show T (z, 1) = T (unpolar (torusCurve 0 1 z, -(0 : ℝ)))
      rw [hunit]
      simp [torusCurve]) hnullγ
  refine ⟨f, hf, hfV, φ, fun t => ?_, hs⟩
  rw [hφ]
  show T (unpolar (φ t, -(0 : ℝ))) = _
  rw [hunit]

end Canon

end
