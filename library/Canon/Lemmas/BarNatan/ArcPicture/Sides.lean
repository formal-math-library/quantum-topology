/-
The two sides of an arc in a disc with holes.
-/
import Canon.Lemmas.BarNatan.ArcPicture.CutLog
import Canon.Lemmas.Checks.PlaneGraph.ArcSides
import Canon.Lemmas.Jordan.TwoPieces

/-!
# The two sides of an arc in a disc with holes

An arc joins two points of the circles of a disc with holes and otherwise runs off the circles.  It
has two connected sides.  The side which is left of it at its beginning is left of it at its end.

## Main results

* `BarNatan.HoledDisc.exists_sides`
-/

open Set Metric Filter Topology Jordan

noncomputable section

/-- A continuous logarithm on a closed set extends to a neighbourhood. -/
theorem Jordan.exists_log_nhds {J O : Set ℂ} (hJ : IsLogTrivial J) (hJc : IsClosed J) {f : ℂ → ℂ}
    (hO : IsOpen O) (hJO : J ⊆ O) (hf : ContinuousOn f O) (h0 : ∀ z ∈ J, f z ≠ 0) :
    ∃ N : Set ℂ, IsOpen N ∧ J ⊆ N ∧ N ⊆ O ∧ ∃ K : ℂ → ℂ, ContinuousOn K N ∧
      ∀ z ∈ N, Complex.exp (K z) = f z := by
  obtain ⟨φ, hφ, hφf⟩ := hJ f (hf.mono hJO) h0
  obtain ⟨ψ, hψ⟩ := ContinuousMap.exists_restrict_eq hJc
    ⟨fun z : J => φ z, continuousOn_iff_continuous_domRestrict.1 hφ⟩
  have hψ' : ∀ z ∈ J, ψ z = φ z := fun z hz => DFunLike.congr_fun hψ ⟨z, hz⟩
  set g : ℂ → ℂ := fun z => f z * Complex.exp (-ψ z) with hg
  have hgc : ContinuousOn g O := hf.mul (by fun_prop)
  refine ⟨O ∩ g ⁻¹' Complex.slitPlane, hgc.isOpen_inter_preimage hO Complex.isOpen_slitPlane,
    fun z hz => ⟨hJO hz, ?_⟩, inter_subset_left, fun z => ψ z + Complex.log (g z),
    ψ.continuous.continuousOn.add ((hgc.mono inter_subset_left).clog fun z hz => hz.2),
    fun z hz => ?_⟩
  · rw [mem_preimage, hg]
    simp only
    rw [hφf z hz, hψ' z hz, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    exact Complex.one_mem_slitPlane
  · rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hz.2), hg]
    simp only
    rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

namespace BarNatan.HoledDisc

variable {ι : Type} {H : HoledDisc ι} {A U : Set ℂ} {c c' : Option ι} {u u' : Circle}

theorem circleMap_notMem_inner : H.circleMap c u ∉ H.inner := fun h =>
  disjoint_left.1 (H.disjoint_inner_range c) h (mem_range_self u)

theorem eq_of_circleMap_eq (h : H.circleMap c u = H.circleMap c' u') : c = c' ∧ u = u' := by
  obtain rfl : c = c' := by
    by_contra hc
    exact disjoint_left.1 (H.disjoint_range hc) (mem_range_self u) (h ▸ mem_range_self u')
  exact ⟨rfl, H.injective_circleMap c h⟩

theorem injOn_spoke : InjOn (H.spoke c u) (Ici 0) := fun s hs s' hs' h => by
  have h1 := mul_right_cancel₀ u.coe_ne_zero (add_left_cancel h)
  rw [Complex.ofReal_inj] at h1
  have hs0 : 0 ≤ s := hs
  have hs0' : 0 ≤ s' := hs'
  cases c with
  | none => exact add_left_cancel h1
  | some i =>
    have hr := H.radius_pos i
    simp only [Option.elim_some] at h1
    rw [div_eq_div_iff (by linarith) (by linarith)] at h1
    have := mul_left_cancel₀ hr.ne' h1
    linarith

/-- The radius at a point of a circle, as an arc. -/
theorem isArc_spoke : IsArc (H.spoke c u '' Icc 0 1) (H.circleMap c u) (H.spoke c u 1) :=
  ⟨H.spoke c u, fun _ hs =>
    (continuousAt_spoke continuousAt_const continuousAt_id hs.1).continuousWithinAt,
    injOn_spoke.mono fun _ hs => hs.1, rfl, H.spoke_zero c u, rfl⟩

theorem subset_surface_of_diff
    (hin : A \ {H.circleMap c u, H.circleMap c' u'} ⊆ H.inner) : A ⊆ H.surface := fun z hz => by
  by_cases h : z ∈ ({H.circleMap c u, H.circleMap c' u'} : Set ℂ)
  · rcases h with rfl | rfl <;> exact H.range_circleMap_subset_surface _ (mem_range_self _)
  · exact H.inner_subset_surface (hin ⟨hz, h⟩)

/-- An arc between two points of circles, prolonged along the radii at its ends. -/
theorem isArc_union_spoke [Finite ι] (hA : IsArc A (H.circleMap c u) (H.circleMap c' u'))
    (hin : A \ {H.circleMap c u, H.circleMap c' u'} ⊆ H.inner) :
    IsArc (H.spoke c u '' Icc 0 1 ∪ (A ∪ H.spoke c' u' '' Icc 0 1)) (H.spoke c u 1)
      (H.spoke c' u' 1) := by
  have := Fintype.ofFinite ι
  have hAs := subset_surface_of_diff hin
  have hdis : Disjoint (H.spoke c u '' Icc 0 1) (H.spoke c' u' '' Icc 0 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
    exact spoke_ne_spoke hs.1 hs'.1 hA.ne h.symm
  have hinter : ∀ {c u}, H.circleMap c u ∈ A →
      A ∩ H.spoke c u '' Icc 0 1 = {H.circleMap c u} := by
    intro c u h
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨h, 0, by simp, H.spoke_zero c u⟩)
    rintro _ ⟨h1, s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | h2
    · exact H.spoke_zero c u
    · exact absurd (hAs h1) (H.spoke_notMem_surface _ _ h2)
  refine isArc_spoke.symm.union (hA.union isArc_spoke (hinter hA.right_mem)) ?_
  rw [inter_union_distrib_left, hdis.inter_eq, union_empty, inter_comm, hinter hA.left_mem]

/-- A function that is constant on the connected sets near an arc and off it has two values near
the arc. -/
theorem exists_two_values [Fintype ι] (hA : IsArc A (H.circleMap c u) (H.circleMap c' u'))
    (hin : A \ {H.circleMap c u, H.circleMap c' u'} ⊆ H.inner) (hU : IsOpen U) (hAU : A ⊆ U)
    {Y : Type*} {F : ℂ → Y} (hF : ∀ S : Set ℂ, IsPreconnected S → S ⊆ (H.surface ∩ U) \ A →
      ∀ x ∈ S, ∀ y ∈ S, F x = F y) :
    ∃ w w' : Y, ∀ z ∈ A, ∀ᶠ p in 𝓝[H.surface \ A] z, F p = w ∨ F p = w' := by
  have hAs := subset_surface_of_diff hin
  have hJ := isArc_union_spoke hA hin
  set J := H.spoke c u '' Icc 0 1 ∪ (A ∪ H.spoke c' u' '' Icc 0 1) with hJdef
  -- what lies near the arc
  set W : Set ℂ := H.collar ∩ H.retract ⁻¹' U with hW
  have hWo : IsOpen W :=
    ContinuousOn.isOpen_inter_preimage (fun q hq => (continuousAt_retract hq).continuousWithinAt)
      isOpen_collar hU
  have hJW : J ∩ Wᶜ ⊆ {H.spoke c u 1, H.spoke c' u' 1} := by
    have key : ∀ {c u s}, H.circleMap c u ∈ A → s ∈ Icc (0 : ℝ) 1 → H.spoke c u s ∉ W →
        s = 1 := by
      intro c u s h hs hW
      refine hs.2.eq_of_not_lt fun h1 => hW ⟨(H.spoke_mem_collar _ _ hs.1).2 h1, ?_⟩
      rw [mem_preimage, H.retract_spoke _ _ hs.1]
      exact hAU h
    rintro q ⟨⟨s, hs, rfl⟩ | h | ⟨s, hs, rfl⟩, hq⟩
    · exact Or.inl (by rw [key hA.left_mem hs hq])
    · refine absurd ⟨H.surface_subset_collar (hAs h), ?_⟩ hq
      rw [mem_preimage, retract_eq (hAs h)]
      exact hAU h
    · exact Or.inr (by rw [key hA.right_mem hs hq, mem_singleton_iff])
  have hf : ∀ S : Set ℂ, IsPreconnected S → Disjoint S (J ∪ Wᶜ) → ∀ x ∈ S, ∀ y ∈ S,
      F (H.retract x) = F (H.retract y) := by
    intro S hS hSJ x hx y hy
    rw [disjoint_union_right, disjoint_compl_right_iff_subset] at hSJ
    refine hF (H.retract '' S) (hS.image _ fun q hq =>
      (continuousAt_retract (hSJ.2 hq).1).continuousWithinAt) ?_ _ (mem_image_of_mem _ hx) _
        (mem_image_of_mem _ hy)
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨⟨retract_mem_surface (ne_centre (hSJ.2 hq).1), (hSJ.2 hq).2⟩, fun h => ?_⟩
    refine Set.disjoint_left.1 hSJ.1 hq ?_
    by_cases hqs : q ∈ H.surface
    · rw [retract_eq hqs] at h
      exact Or.inr (Or.inl h)
    · obtain ⟨c₁, u₁, s, hs, rfl⟩ := H.exists_spoke hqs (ne_centre (hSJ.2 hq).1)
      rw [H.retract_spoke c₁ u₁ hs.le] at h
      have hs1 := (H.spoke_mem_collar _ _ hs.le).1 (hSJ.2 hq).1
      by_cases hend : H.circleMap c₁ u₁ ∈ ({H.circleMap c u, H.circleMap c' u'} : Set ℂ)
      · rcases hend with h1 | h1
        · obtain ⟨rfl, rfl⟩ := eq_of_circleMap_eq h1
          exact Or.inl ⟨s, ⟨hs.le, hs1.le⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := eq_of_circleMap_eq h1
          exact Or.inr (Or.inr ⟨s, ⟨hs.le, hs1.le⟩, rfl⟩)
      · exact absurd (hin ⟨h, hend⟩) circleMap_notMem_inner
  obtain ⟨w, w', h⟩ := Checks.PlaneGraph.exists_arc_sides hJ hWo.isClosed_compl hJW hf
  refine ⟨w, w', fun z hz => ?_⟩
  have hne : ∀ {c u}, z ≠ H.spoke c u 1 := fun h => H.spoke_notMem_surface _ _ one_pos (h ▸ hAs hz)
  have hsub : H.surface \ A ⊆ Jᶜ := by
    rintro p ⟨hp, hpA⟩ (⟨s, hs, rfl⟩ | h | ⟨s, hs, rfl⟩)
    · rcases hs.1.eq_or_lt with rfl | h2
      · exact hpA (H.spoke_zero c u ▸ hA.left_mem)
      · exact H.spoke_notMem_surface _ _ h2 hp
    · exact hpA h
    · rcases hs.1.eq_or_lt with rfl | h2
      · exact hpA (H.spoke_zero c' u' ▸ hA.right_mem)
      · exact H.spoke_notMem_surface _ _ h2 hp
  filter_upwards [nhdsWithin_mono z hsub (h z (Or.inr (Or.inl hz)) hne hne).1,
    self_mem_nhdsWithin] with p hp hp'
  rwa [retract_eq hp'.1] at hp

/-- The points of a circle next to a given one differ from any point. -/
theorem eventually_circleMap_ne (e : ℂ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), H.circleMap c (u * Circle.exp (sense c * t)) ≠ e := by
  by_cases h : H.circleMap c u = e
  · subst h
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Ioo_mem_nhds (neg_lt_zero.2 Real.two_pi_pos) Real.two_pi_pos)] with t ht ht' heq
    have h1 := H.injective_circleMap c heq
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 h1)
    have h2 : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [← hm, abs_lt]
      cases c <;> simp only [sense, Option.elim_none, Option.elim_some] <;>
        exact ⟨by linarith [ht'.1, ht'.2], by linarith [ht'.1, ht'.2]⟩
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h2
    have h3 : |m| < 1 := by exact_mod_cast h2
    rw [Int.abs_lt_one_iff.1 h3, Int.cast_zero, zero_mul] at hm
    refine ht ?_
    cases c <;> simpa [sense] using hm
  · have h1 : Continuous fun t : ℝ => H.circleMap c (u * Circle.exp (sense c * t)) :=
      (H.continuous_circleMap c).comp (by fun_prop)
    refine nhdsWithin_le_nhds (h1.continuousAt.eventually_ne ?_)
    simpa using h

/-- The points of a circle next to a given one are off an arc. -/
theorem tendsto_circleMap_diff (hin : A \ {H.circleMap c u, H.circleMap c' u'} ⊆ H.inner)
    (c₁ : Option ι) (v : Circle) :
    Tendsto (fun t : ℝ => H.circleMap c₁ (v * Circle.exp (sense c₁ * t))) (𝓝[≠] 0)
      (𝓝[H.surface \ A] H.circleMap c₁ v) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Continuous fun t : ℝ => H.circleMap c₁ (v * Circle.exp (sense c₁ * t)) :=
      (H.continuous_circleMap c₁).comp (by fun_prop)
    simpa using (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · filter_upwards [eventually_circleMap_ne (H.circleMap c u),
      eventually_circleMap_ne (H.circleMap c' u')] with t ht ht'
    exact ⟨H.range_circleMap_subset_surface _ (mem_range_self _), fun h =>
      circleMap_notMem_inner (hin ⟨h, fun h => h.elim ht ht'⟩)⟩

/-- Near an arc there is a function, constant on the connected sets off the arc, that tells its two
sides apart. -/
theorem exists_turning [Fintype ι] (hA : IsArc A (H.circleMap c u) (H.circleMap c' u'))
    (hin : A \ {H.circleMap c u, H.circleMap c' u'} ⊆ H.inner) :
    ∃ N : Set ℂ, IsOpen N ∧ A ⊆ N ∧ ∃ V : ℂ → ℂ, ContinuousOn V ((H.surface ∩ N) \ A) ∧
      (∀ z ∈ (H.surface ∩ N) \ A, Complex.exp (V z) = 1) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), V (H.circleMap c (u * Circle.exp (sense c * t))) -
        V (H.circleMap c (u * Circle.exp (sense c * -t))) = 2 * Real.pi * Complex.I) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), V (H.circleMap c' (u' * Circle.exp (sense c' * t))) -
        V (H.circleMap c' (u' * Circle.exp (sense c' * -t))) = -(2 * Real.pi * Complex.I) := by
  have hAs := subset_surface_of_diff hin
  have hJ := isArc_union_spoke hA hin
  set J := H.spoke c u '' Icc 0 1 ∪ (A ∪ H.spoke c' u' '' Icc 0 1) with hJdef
  obtain ⟨L, hLc, hLe, -⟩ := exists_continuousOn_logDiff hA.isLogTrivial hA.isCompact
    hA.isPreconnected hA.right_mem hA.left_mem
  have hJO : J ⊆ {q | ∀ i, q ≠ H.centre i} := by
    rintro _ (⟨s, hs, rfl⟩ | h | ⟨s, hs, rfl⟩)
    · exact H.spoke_ne_centre c u hs.1
    · exact ne_centre (H.surface_subset_collar (hAs h))
    · exact H.spoke_ne_centre c' u' hs.1
  obtain ⟨N, hN, hJN, hNO, K, hKc, hKe⟩ := exists_log_nhds hJ.isLogTrivial hJ.isCompact.isClosed
    (f := fun q => H.pole c' u' q / H.pole c u q) isOpen_setOf_ne_centre hJO
    (continuous_pole.continuousOn.div continuous_pole.continuousOn fun q hq => pole_ne_zero hq)
    fun q hq => div_ne_zero (pole_ne_zero (hJO hq)) (pole_ne_zero (hJO hq))
  set V : ℂ → ℂ := fun q => L q + H.cutLog c u q - H.cutLog c' u' q - K q with hV
  have hne : ∀ {q}, q ∉ A → q ≠ H.circleMap c u ∧ q ≠ H.circleMap c' u' := fun hq =>
    ⟨fun h => hq (h ▸ hA.left_mem), fun h => hq (h ▸ hA.right_mem)⟩
  have hLc' : ∀ {q}, q ∉ A → ContinuousAt L q := fun hq =>
    hLc.continuousAt (hA.isCompact.isClosed.isOpen_compl.mem_nhds hq)
  have hKc' : ∀ {q}, q ∈ N → ContinuousAt K q := fun hq => hKc.continuousAt (hN.mem_nhds hq)
  -- where the function is continuous
  have hcont : ∀ q ∈ N, q ∉ A → (∀ s, 0 ≤ s → q ≠ H.spoke c u s) →
      (∀ s, 0 ≤ s → q ≠ H.spoke c' u' s) → ContinuousAt V q := fun q hq hqA h h' =>
    (((hLc' hqA).add (continuousAt_cutLog (hNO hq) h)).sub (continuousAt_cutLog (hNO hq) h')).sub
      (hKc' hq)
  have hexp : ∀ q ∈ N, q ∉ A → Complex.exp (V q) = 1 := by
    intro q hq hqA
    have h1 := pole_ne_zero (c := c) (v := u) (hNO hq)
    have h2 := pole_ne_zero (c := c') (v := u') (hNO hq)
    have h3 := sub_ne_zero.2 (hne hqA).1.symm
    have h4 := sub_ne_zero.2 (hne hqA).2.symm
    rw [hV, Complex.exp_sub, Complex.exp_sub, Complex.exp_add, hLe q hqA,
      exp_cutLog (hNO hq) (hne hqA).1, exp_cutLog (hNO hq) (hne hqA).2, hKe q hq]
    field_simp
  -- the points of the circles next to the ends
  have hoff : ∀ {c₁ w s}, 0 ≤ s → H.circleMap c₁ w ∉ A → H.spoke c₁ w s ∉ A ∧
      (∀ s', 0 ≤ s' → H.spoke c₁ w s ≠ H.spoke c u s') ∧
        ∀ s', 0 ≤ s' → H.spoke c₁ w s ≠ H.spoke c' u' s' := by
    intro c₁ w s hs hw
    refine ⟨fun h => ?_,
      fun s' hs' => spoke_ne_spoke hs hs' (ne_of_mem_of_not_mem hA.left_mem hw).symm,
      fun s' hs' => spoke_ne_spoke hs hs' (ne_of_mem_of_not_mem hA.right_mem hw).symm⟩
    rcases hs.eq_or_lt with rfl | h1
    · exact hw (H.spoke_zero c₁ w ▸ h)
    · exact H.spoke_notMem_surface _ _ h1 (hAs h)
  have key : ∀ {c₁ v₁} {z : ℤ}, (∀ s ∈ Icc (0 : ℝ) 1, H.spoke c₁ v₁ s ∈ N) →
      ContinuousAt (fun q => V q - z * H.cutLog c₁ v₁ q) (H.spoke c₁ v₁ (1 / 2)) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), V (H.circleMap c₁ (v₁ * Circle.exp (sense c₁ * t))) -
        V (H.circleMap c₁ (v₁ * Circle.exp (sense c₁ * -t))) = z * (2 * Real.pi * Complex.I) := by
    intro c₁ v₁ z hvN hE
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), H.circleMap c₁ (v₁ * Circle.exp (sense c₁ * t)) ∉ A :=
      ((tendsto_circleMap_diff hin c₁ v₁).eventually self_mem_nhdsWithin).mono fun t ht => ht.2
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
        H.spoke c₁ (v₁ * Circle.exp (sense c₁ * t)) s ∈ N := by
      refine nhdsWithin_le_nhds (isCompact_Icc.eventually_forall_of_forall_eventually
        fun s hs => ?_)
      have h3 : ContinuousAt (fun x : ℝ × ℝ => H.spoke c₁ (v₁ * Circle.exp (sense c₁ * x.1)) x.2)
          (0, s) := continuousAt_spoke (by fun_prop) (by fun_prop) hs.1
      refine h3.eventually (hN.mem_nhds ?_)
      simpa using hvN s hs
    refine eventually_sub_eq (e := 1) ?_ hE
    filter_upwards [h1, h2] with t ht ht' s hs
    obtain ⟨h5, h6, h7⟩ := hoff hs.1 ht
    have h8 := ht' s ⟨hs.1, by linarith [hs.2]⟩
    exact ⟨hcont _ h8 h5 h6 h7, hexp _ h8 h5⟩
  refine ⟨N, hN, fun z hz => hJN (Or.inr (Or.inl hz)), V, ?_, fun z hz => hexp z hz.1.2 hz.2,
    ?_, ?_⟩
  · intro z hz
    have h1 : ∀ {c v}, H.circleMap c v ∈ A → ∀ s, 0 ≤ s → z ≠ H.spoke c v s := by
      rintro c v hv s hs rfl
      rcases hs.eq_or_lt with rfl | h1
      · exact hz.2 (H.spoke_zero c v ▸ hv)
      · exact H.spoke_notMem_surface _ _ h1 hz.1.1
    exact (hcont z hz.1.2 hz.2 (h1 hA.left_mem) (h1 hA.right_mem)).continuousWithinAt
  · have hm : H.spoke c u (1 / 2) ∈ J := Or.inl ⟨1 / 2, by norm_num, rfl⟩
    refine (key (z := 1) (fun s hs => hJN (Or.inl ⟨s, hs, rfl⟩)) ?_).mono fun t ht => ?_
    · have h1 : (fun q => V q - ((1 : ℤ) : ℂ) * H.cutLog c u q) =
          fun q => L q - H.cutLog c' u' q - K q := by
        ext q
        simp only [hV]
        push_cast
        ring
      rw [h1]
      exact ((hLc' fun h => H.spoke_notMem_surface _ _ (by norm_num) (hAs h)).sub
        (continuousAt_cutLog (hJO hm) fun s hs => spoke_ne_spoke (by norm_num) hs hA.ne)).sub
          (hKc' (hJN hm))
    · simpa using ht
  · have hm : H.spoke c' u' (1 / 2) ∈ J := Or.inr (Or.inr ⟨1 / 2, by norm_num, rfl⟩)
    refine (key (z := -1) (fun s hs => hJN (Or.inr (Or.inr ⟨s, hs, rfl⟩))) ?_).mono
      fun t ht => ?_
    · have h1 : (fun q => V q - ((-1 : ℤ) : ℂ) * H.cutLog c' u' q) =
          fun q => L q + H.cutLog c u q - K q := by
        ext q
        simp only [hV]
        push_cast
        ring
      rw [h1]
      exact ((hLc' fun h => H.spoke_notMem_surface _ _ (by norm_num) (hAs h)).add
        (continuousAt_cutLog (hJO hm) fun s hs => spoke_ne_spoke (by norm_num) hs hA.ne.symm)).sub
          (hKc' (hJN hm))
    · simpa using ht

/-- A function that is constant on the connected sets near an arc and off it has two values near
the arc, one for each side. -/
theorem exists_side_values [Fintype ι] (hA : IsArc A (H.circleMap c u) (H.circleMap c' u'))
    (hin : A \ {H.circleMap c u, H.circleMap c' u'} ⊆ H.inner) (hU : IsOpen U) (hAU : A ⊆ U)
    {Y : Type*} {F : ℂ → Y} (hF : ∀ S : Set ℂ, IsPreconnected S → S ⊆ (H.surface ∩ U) \ A →
      ∀ x ∈ S, ∀ y ∈ S, F x = F y) :
    ∃ w w' : Y, (∀ᶠ t in 𝓝[>] (0 : ℝ), F (H.circleMap c (u * Circle.exp (sense c * -t))) = w ∧
      F (H.circleMap c (u * Circle.exp (sense c * t))) = w' ∧
      F (H.circleMap c' (u' * Circle.exp (sense c' * t))) = w ∧
      F (H.circleMap c' (u' * Circle.exp (sense c' * -t))) = w') ∧
      ∀ z ∈ A, ∀ᶠ p in 𝓝[H.surface \ A] z, F p = w ∨ F p = w' := by
  obtain ⟨N, hN, hAN, V, hVc, hVe, h1, h2⟩ := exists_turning hA hin
  obtain ⟨w, w', hw⟩ := exists_two_values hA hin (hU.inter hN) (subset_inter hAU hAN)
    (F := fun p => (F p, V p)) fun S hS hSU x hx y hy => by
      obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq hS (φ := V) (ψ := fun _ => 0)
        (hVc.mono fun q hq => ⟨⟨(hSU hq).1.1, (hSU hq).1.2.2⟩, (hSU hq).2⟩) continuousOn_const
        (fun q hq => by
          rw [hVe q ⟨⟨(hSU hq).1.1, (hSU hq).1.2.2⟩, (hSU hq).2⟩, Complex.exp_zero]) hx
      rw [hF S hS (fun q hq => ⟨⟨(hSU hq).1.1, (hSU hq).1.2.1⟩, (hSU hq).2⟩) x hx y hy, hn x hx,
        hn y hy]
  have hP : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hpos := nhdsGT_le_nhdsNE (0 : ℝ)
  have pick : ∀ {w w' a b : Y × ℂ}, w'.2 = w.2 + 2 * Real.pi * Complex.I → a = w ∨ a = w' →
      b = w ∨ b = w' → a.2 - b.2 = 2 * Real.pi * Complex.I → b = w ∧ a = w' := by
    intro w w' a b hw ha hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd (by rw [← hab, sub_self]) hP
    · refine absurd ?_ hP
      rw [hw] at hab
      linear_combination -hab / 2
    · exact ⟨rfl, rfl⟩
    · exact absurd (by rw [← hab, sub_self]) hP
  have main : ∀ w w' : Y × ℂ, (∀ z ∈ A, ∀ᶠ p in 𝓝[H.surface \ A] z, (F p, V p) = w ∨
      (F p, V p) = w') → w'.2 = w.2 + 2 * Real.pi * Complex.I → _ := fun w w' hw hww =>
    (⟨w.1, w'.1, by
      have e1 := (tendsto_circleMap_diff hin c u).eventually (hw _ hA.left_mem)
      have e2 := (tendsto_circleMap_diff hin c' u').eventually (hw _ hA.right_mem)
      filter_upwards [hpos e1, tendsto_neg_nhdsNE.eventually e1, hpos e2,
        tendsto_neg_nhdsNE.eventually e2, h1, h2] with t a1 a2 a3 a4 a5 a6
      obtain ⟨b1, b2⟩ := pick hww a1 a2 a5
      obtain ⟨b3, b4⟩ := pick hww a4 a3 (by linear_combination -a6)
      exact ⟨congrArg Prod.fst b1, congrArg Prod.fst b2, congrArg Prod.fst b3,
        congrArg Prod.fst b4⟩, fun z hz => (hw z hz).mono fun p hp =>
          hp.imp (congrArg Prod.fst) (congrArg Prod.fst)⟩ :
    ∃ w w' : Y, (∀ᶠ t in 𝓝[>] (0 : ℝ), F (H.circleMap c (u * Circle.exp (sense c * -t))) = w ∧
      F (H.circleMap c (u * Circle.exp (sense c * t))) = w' ∧
      F (H.circleMap c' (u' * Circle.exp (sense c' * t))) = w ∧
      F (H.circleMap c' (u' * Circle.exp (sense c' * -t))) = w') ∧
      ∀ z ∈ A, ∀ᶠ p in 𝓝[H.surface \ A] z, F p = w ∨ F p = w')
  have e1 := (tendsto_circleMap_diff hin c u).eventually (hw _ hA.left_mem)
  obtain ⟨t, a1, a2, a5⟩ :=
    ((e1.filter_mono hpos).and ((tendsto_neg_nhdsNE.eventually e1).and h1)).exists
  by_cases hww : w'.2 = w.2 + 2 * Real.pi * Complex.I
  · exact main w w' hw hww
  · refine main w' w (fun z hz => (hw z hz).mono fun p hp => hp.symm) ?_
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;>
      replace a1 := congrArg Prod.snd a1 <;> replace a2 := congrArg Prod.snd a2 <;>
      simp only at a1 a2 <;> rw [a1, a2] at a5
    · exact absurd (by rw [← a5, sub_self]) hP
    · linear_combination a5
    · exact absurd (by linear_combination a5) hww
    · exact absurd (by rw [← a5, sub_self]) hP

/-- **The two sides of an arc.** Both are connected, there is nothing else near the arc, and the
piece of circle before one end of the arc and the piece after the other end touch the same side. -/
theorem exists_sides [Finite ι] (H : HoledDisc ι) {θ θ' : ℝ}
    (hA : IsArc A (H.point c θ) (H.point c' θ'))
    (hin : A \ {H.point c θ, H.point c' θ'} ⊆ H.inner) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ R R' : Set ℂ, IsPreconnected R ∧ IsPreconnected R' ∧ R ∪ R' ⊆ (H.surface ∩ U) \ A ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), H.point c (θ - sense c * t) ∈ R ∧ H.point c (θ + sense c * t) ∈ R' ∧
        H.point c' (θ' + sense c' * t) ∈ R ∧ H.point c' (θ' - sense c' * t) ∈ R') ∧
      ∀ z ∈ A, ∀ᶠ p in 𝓝 z, p ∈ H.surface → p ∈ A ∪ R ∪ R' := by
  have := Fintype.ofFinite ι
  set X := (H.surface ∩ U) \ A with hX
  obtain ⟨w, w', h1, h2⟩ := exists_side_values hA hin hU hAU (F := connectedComponentIn X)
    fun S hS hSX x hx y hy => connectedComponentIn_eq (hS.subset_connectedComponentIn hx hSX hy)
  have hpt : ∀ c θ t, H.point c (θ + sense c * t) =
      H.circleMap c (H.start c * Circle.exp θ * Circle.exp (sense c * t)) := fun c θ t => by
    rw [point_eq, Circle.exp_add, mul_assoc]
  have hX' : ∀ z ∈ A, X ∈ 𝓝[H.surface \ A] z := fun z hz => by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds (hAU hz))] with p hp hp'
    exact ⟨⟨hp.1, hp'⟩, hp.2⟩
  have hpos := nhdsGT_le_nhdsNE (0 : ℝ)
  have e1 := (tendsto_circleMap_diff hin c (H.start c * Circle.exp θ)).eventually
    (hX' _ hA.left_mem)
  have e2 := (tendsto_circleMap_diff hin c' (H.start c' * Circle.exp θ')).eventually
    (hX' _ hA.right_mem)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), H.point c (θ - sense c * t) ∈ w ∧
      H.point c (θ + sense c * t) ∈ w' ∧ H.point c' (θ' + sense c' * t) ∈ w ∧
        H.point c' (θ' - sense c' * t) ∈ w' := by
    filter_upwards [h1, e1.filter_mono hpos, tendsto_neg_nhdsNE.eventually e1, e2.filter_mono hpos,
      tendsto_neg_nhdsNE.eventually e2] with t ⟨a1, a2, a3, a4⟩ b1 b2 b3 b4
    have hpt' : ∀ c θ, H.point c (θ - sense c * t) =
        H.circleMap c (H.start c * Circle.exp θ * Circle.exp (sense c * -t)) := fun c θ => by
      rw [sub_eq_add_neg, ← mul_neg, hpt]
    rw [hpt', hpt', hpt, hpt]
    exact ⟨a1 ▸ mem_connectedComponentIn b2, a2 ▸ mem_connectedComponentIn b1,
      a3 ▸ mem_connectedComponentIn b3, a4 ▸ mem_connectedComponentIn b4⟩
  obtain ⟨t, a1, a2, -⟩ := h1.exists
  refine ⟨w, w', a1 ▸ isPreconnected_connectedComponentIn, a2 ▸ isPreconnected_connectedComponentIn,
    union_subset (a1 ▸ connectedComponentIn_subset _ _) (a2 ▸ connectedComponentIn_subset _ _), h3,
    fun z hz => ?_⟩
  have h4 := eventually_nhdsWithin_iff.1 ((h2 z hz).and (hX' z hz))
  filter_upwards [h4] with p hp hps
  by_cases hpA : p ∈ A
  · exact Or.inl (Or.inl hpA)
  · obtain ⟨h5, h6⟩ := hp ⟨hps, hpA⟩
    exact h5.elim (fun h => Or.inl (Or.inr (h ▸ mem_connectedComponentIn h6)))
      fun h => Or.inr (h ▸ mem_connectedComponentIn h6)

end BarNatan.HoledDisc
