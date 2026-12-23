/-
The isomorphism of types that a homeomorphism of closed disoriented one-manifolds yields.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.Pieces

/-!
# Homeomorphic closed disoriented one-manifolds have isomorphic types
-/

open Set Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.DisorientedCurve.Parametrisation

variable {X X' : DisorientedCurve} {S S' : DisorientedSmoothing} (P : X.Parametrisation S)
  (P' : X'.Parametrisation S') {f : X.carrier ≃ₜ X'.carrier}

/-- A homeomorphism that carries marks to marks carries intervals into intervals. -/
theorem exists_mapsTo_interval (hm : ∀ x, f x ∈ X'.mark ↔ x ∈ X.mark) (i : S.Source × Bool) :
    ∃ j, ∀ t ∈ Icc (0 : ℝ) 1, f (P.interval i t) ∈ P'.interval j '' Icc 0 1 := by
  have hc : ContinuousOn (f ∘ P.interval i) (Icc 0 1) :=
    f.continuous.comp_continuousOn (P.contMDiffOn_interval i).continuousOn
  obtain ⟨k, hk⟩ := P'.exists_subset_piece (A := f ∘ P.interval i '' Ioo 0 1)
    ((isConnected_Ioo zero_lt_one).image _ (hc.mono Ioo_subset_Icc_self)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hm _).not.2 (P.interval_notMem i ht))
  have h : ∀ t ∈ Icc (0 : ℝ) 1, f (P.interval i t) ∈ P'.piece k := by
    rw [← closure_Ioo zero_ne_one] at hc ⊢
    exact fun t ht => closure_minimal hk (P'.isClosed_piece k)
      (hc.image_closure (mem_image_of_mem _ ht))
  obtain c | j := k
  · obtain ⟨w, hw⟩ := h 0 (by simp)
    refine (P'.circle_notMem c w ?_).elim
    rw [hw, hm, P.interval_zero]
    exact P.mark_mem _
  · exact ⟨j, h⟩

/-- A homeomorphism that carries marks to marks carries circles into circles. -/
theorem exists_mapsTo_circle (hm : ∀ x, f x ∈ X'.mark ↔ x ∈ X.mark) (c : S.Circle) :
    ∃ c', ∀ w, f (P.circle c w) ∈ range (P'.circle c') := by
  obtain ⟨k, hk⟩ := P'.exists_subset_piece (A := range (f ∘ P.circle c))
    (isConnected_range (f.continuous.comp (P.contMDiff_circle c).continuous)) (by
      rintro _ ⟨w, rfl⟩
      exact (hm _).not.2 (P.circle_notMem c w))
  obtain c' | j := k
  · exact ⟨c', fun w => hk ⟨w, rfl⟩⟩
  · obtain ⟨i, hi⟩ := P'.exists_mapsTo_interval P (f := f.symm)
      (fun x => by rw [← hm, f.apply_symm_apply]) j
    obtain ⟨t, ht, h⟩ := hk ⟨1, rfl⟩
    have h1 := hi t ht
    rw [h, comp_apply, f.symm_apply_apply] at h1
    cases P.eq_of_mem_piece (P.circle_notMem c 1) (k := inl c) (l := inr i) ⟨1, rfl⟩ h1

/-- A homeomorphism that carries marks to marks carries an interval to an interval, after a
continuous injective change of time. -/
theorem exists_continuousOn_interval (hm : ∀ x, f x ∈ X'.mark ↔ x ∈ X.mark)
    (i : S.Source × Bool) : ∃ (j : S'.Source × Bool) (h : ℝ → ℝ), MapsTo h (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn h (Icc 0 1) ∧ InjOn h (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, f (P.interval i t) = P'.interval j (h t) := by
  obtain ⟨j, hj⟩ := P.exists_mapsTo_interval P' hm i
  choose! h hI hh using hj
  refine ⟨j, h, hI, ?_, fun t ht u hu htu => ?_, fun t ht => (hh t ht).symm⟩
  · have he : IsClosedEmbedding ((Icc 0 1).domRestrict (P'.interval j)) :=
      (continuousOn_iff_continuous_domRestrict.1
        (P'.contMDiffOn_interval j).continuousOn).isClosedEmbedding
        (injOn_iff_injective.1 (P'.injOn_interval j))
    have hc : Continuous (MapsTo.restrict h (Icc 0 1) (Icc 0 1) hI) := by
      refine he.isInducing.continuous_iff.2 (Continuous.congr (f.continuous.comp
        (continuousOn_iff_continuous_domRestrict.1 (P.contMDiffOn_interval i).continuousOn))
        fun t => (hh t t.2).symm)
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hc)
  · exact P.injOn_interval i ht hu (f.injective (by rw [← hh t ht, ← hh u hu, htu]))

/-- A homeomorphism that keeps marks, orientations and fringes carries an interval to an interval
between the corresponding marks and at the same sides of them. -/
theorem exists_interval (hm : ∀ x, f x ∈ X'.mark ↔ x ∈ X.mark)
    (hf : ∀ x φ ψ, X.IsCoordinate φ x → X'.IsCoordinate ψ (f x) →
      ∀ᶠ y in 𝓝 x, 0 < ψ (f y) ↔ 0 < φ y) (i : S.Source × Bool) :
    ∃ j : S'.Source × Bool, j.2 = i.2 ∧ (S'.interval j).2 = (S.interval i).2 ∧
      f (P.mark (inl i.1)) = P'.mark (inl j.1) ∧
      f (P.mark (inr (S.interval i).1)) = P'.mark (inr (S'.interval j).1) := by
  obtain ⟨j, h, hI, hc, hi, hh⟩ := P.exists_continuousOn_interval P' hm i
  have key {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : h t = t') {φ : X.carrier → ℝ}
      {ψ : X'.carrier → ℝ} (hφ : X.IsCoordinate φ (P.interval i t))
      (hψ : X'.IsCoordinate ψ (P'.interval j t')) {p q : ℝ → Prop}
      (hp : ∀ᶠ u in 𝓝[Icc 0 1] t, 0 < φ (P.interval i u) ↔ p u)
      (hq : ∀ᶠ u in 𝓝[Icc 0 1] t', 0 < ψ (P'.interval j u) ↔ q u) :
      ∀ᶠ u in 𝓝[Icc 0 1] t, q (h u) ↔ p u := by
    subst ht'
    have h1 := ((P.contMDiffOn_interval i).continuousOn t ht).eventually
      (hf _ φ ψ hφ (hh t ht ▸ hψ))
    filter_upwards [hp, ((hc t ht).tendsto_nhdsWithin hI).eventually hq, h1, self_mem_nhdsWithin]
      with u h1 h2 h3 hu
    rw [← h1, ← h2, ← hh u hu, h3]
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmark {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : h t = 0 ∨ h t = 1 ↔ t = 0 ∨ t = 1 := by
    rw [← P'.interval_mem_mark (hI ht), ← hh t ht, hm, P.interval_mem_mark ht]
  have hmono : StrictMonoOn h (Icc 0 1) := by
    refine (hc.strictMonoOn_of_injOn_Icc' zero_le_one hi).resolve_right fun ha => ?_
    have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have ht' := Ioo_subset_Icc_self ht
    have hh' : h (1 / 2) ∈ Ioo (0 : ℝ) 1 := by
      have h1 := (hmark ht').not.2 (by norm_num)
      rw [not_or] at h1
      exact ⟨(hI ht').1.lt_of_ne' h1.1, (hI ht').2.lt_of_ne h1.2⟩
    obtain ⟨φ, hφ⟩ := (P.isPositive_interval i _ ht).exists_isCoordinate
    obtain ⟨ψ, hψ⟩ := (P'.isPositive_interval j _ hh').exists_isCoordinate
    have h1 := key ht' rfl hφ hψ (P.eventually_interval ht hφ) (P'.eventually_interval hh' hψ)
    obtain ⟨u, hu, hu'⟩ := ((h1.filter_mono (nhdsWithin_le_of_mem
      (Icc_mem_nhdsGT_of_mem (Ioo_subset_Ico_self ht)))).and (Ioc_mem_nhdsGT ht.2)).exists
    exact (ha ht' ⟨ht.1.le.trans hu'.1.le, hu'.2⟩ hu'.1).not_gt (hu.2 hu'.1)
  have h01 := hmono hI0 hI1 zero_lt_one
  have h0 : h 0 = 0 := ((hmark hI0).2 (Or.inl rfl)).resolve_right fun h1 =>
    (h1 ▸ h01).not_ge (hI hI1).2
  have h1 : h 1 = 1 := ((hmark hI1).2 (Or.inr rfl)).resolve_left fun h1 =>
    (h1 ▸ h01).not_ge (hI hI0).1
  have hf0 : f (P.interval i 0) = P'.interval j 0 := (hh 0 hI0).trans (by rw [h0])
  have hf1 : f (P.interval i 1) = P'.interval j 1 := (hh 1 hI1).trans (by rw [h1])
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_isCoordinate_of_mem_mark ((P.interval_mem_mark hI0).2 (Or.inl rfl))
    obtain ⟨ψ, hψ⟩ := exists_isCoordinate_of_mem_mark ((P'.interval_mem_mark hI0).2 (Or.inl rfl))
    have h2 := key hI0 h0 hφ hψ (P.eventually_interval_zero hφ) (P'.eventually_interval_zero hψ)
    obtain ⟨u, hu, hu'⟩ := ((h2.filter_mono (nhdsWithin_le_of_mem
      (Icc_mem_nhdsGT zero_lt_one))).and (Ioc_mem_nhdsGT zero_lt_one)).exists
    have h3 : 0 < h u := h0.symm.trans_lt (hmono hI0 ⟨hu'.1.le, hu'.2⟩ hu'.1)
    rwa [and_iff_right h3, and_iff_right hu'.1, ← Bool.eq_iff_iff] at hu
  · obtain ⟨φ, hφ⟩ := exists_isCoordinate_of_mem_mark ((P.interval_mem_mark hI1).2 (Or.inr rfl))
    obtain ⟨ψ, hψ⟩ := exists_isCoordinate_of_mem_mark ((P'.interval_mem_mark hI1).2 (Or.inr rfl))
    have h2 := key hI1 h1 hφ hψ (P.eventually_interval_one hφ) (P'.eventually_interval_one hψ)
    obtain ⟨u, hu, hu'⟩ := ((h2.filter_mono (nhdsWithin_le_of_mem
      (Icc_mem_nhdsLT zero_lt_one))).and (Ico_mem_nhdsLT zero_lt_one)).exists
    have h3 : h u < 1 := (hmono ⟨hu'.1, hu'.2.le⟩ hI1 hu'.2).trans_eq h1
    rwa [and_iff_right h3, and_iff_right hu'.2, ← Bool.eq_iff_iff] at hu
  · rw [← P.interval_zero, ← P'.interval_zero, hf0]
  · rw [← P.interval_one, ← P'.interval_one, hf1]

/-- If a homeomorphism and its inverse carry circles into circles, then the correspondence of the
circles is one to one. -/
theorem leftInverse_circle {F : S.Circle → S'.Circle} {G : S'.Circle → S.Circle}
    (hF : ∀ c w, f (P.circle c w) ∈ range (P'.circle (F c)))
    (hG : ∀ c w, f.symm (P'.circle c w) ∈ range (P.circle (G c))) : LeftInverse G F := by
  intro c
  obtain ⟨w, hw⟩ := hF c 1
  have h := hG (F c) w
  rw [hw, f.symm_apply_apply] at h
  exact (inl_injective (P.eq_of_mem_piece (P.circle_notMem c 1) (k := inl c)
    (l := inl (G (F c))) ⟨1, rfl⟩ h)).symm

/-- If a homeomorphism and its inverse carry the sources of two types to each other, or the sinks,
then these correspond one to one. -/
theorem exists_equiv_mark {A B : Type} {m : A → X.carrier} {m' : B → X'.carrier}
    (hm : Injective m) (hm' : Injective m') (h : ∀ a, ∃ b, f (m a) = m' b)
    (h' : ∀ b, ∃ a, f.symm (m' b) = m a) : ∃ e : A ≃ B, ∀ a, f (m a) = m' (e a) := by
  choose F hF using h
  choose G hG using h'
  refine ⟨⟨F, G, fun a => hm ?_, fun b => hm' ?_⟩, hF⟩
  · rw [← hG, ← hF, f.symm_apply_apply]
  · rw [← hF, ← hG, f.apply_symm_apply]

include P P' in
/-- Homeomorphic closed disoriented one-manifolds have isomorphic types. -/
theorem nonempty_smoothingIso (h : X.Homeomorphic X') : Nonempty (SmoothingIso S S') := by
  obtain ⟨f, hm, hf⟩ := h
  have hm' (x : X'.carrier) : f.symm x ∈ X.mark ↔ x ∈ X'.mark := by
    rw [← hm, f.apply_symm_apply]
  have hf' (x) (φ : X'.carrier → ℝ) (ψ : X.carrier → ℝ) (hφ : X'.IsCoordinate φ x)
      (hψ : X.IsCoordinate ψ (f.symm x)) : ∀ᶠ y in 𝓝 x, 0 < ψ (f.symm y) ↔ 0 < φ y := by
    have h1 := f.symm.continuous.continuousAt.eventually
      (hf _ ψ φ hψ ((f.apply_symm_apply x).symm ▸ hφ))
    filter_upwards [h1] with y hy
    rw [← hy, f.apply_symm_apply]
  choose F hF using P.exists_mapsTo_circle P' hm
  choose G hG using P'.exists_mapsTo_circle P hm'
  obtain ⟨e, he⟩ := exists_equiv_mark (f := f) (P.injective_mark.comp inl_injective)
    (P'.injective_mark.comp inl_injective)
    (fun s => let ⟨j, _, _, h, _⟩ := P.exists_interval P' hm hf (s, true); ⟨j.1, h⟩)
    fun s => let ⟨j, _, _, h, _⟩ := P'.exists_interval P hm' hf' (s, true); ⟨j.1, h⟩
  obtain ⟨e', he'⟩ := exists_equiv_mark (f := f) (P.injective_mark.comp inr_injective)
    (P'.injective_mark.comp inr_injective)
    (fun t => by
      obtain ⟨j, -, -, -, h⟩ := P.exists_interval P' hm hf (S.interval.symm (t, true))
      exact ⟨_, by rwa [S.interval.apply_symm_apply] at h⟩)
    fun t => by
      obtain ⟨j, -, -, -, h⟩ := P'.exists_interval P hm' hf' (S'.interval.symm (t, true))
      exact ⟨_, by rwa [S'.interval.apply_symm_apply] at h⟩
  refine ⟨⟨⟨F, G, P.leftInverse_circle P' hF hG, P'.leftInverse_circle P (f := f.symm) hG hF⟩,
    e, e', fun s b => ?_⟩⟩
  obtain ⟨j, h1, h2, h3, h4⟩ := P.exists_interval P' hm hf (s, b)
  have hj : j = (e s, b) :=
    Prod.ext (inl_injective (P'.injective_mark (h3.symm.trans (he s)))) h1
  rw [← hj]
  exact Prod.ext (inr_injective (P'.injective_mark (h4.symm.trans (he' _)))) h2

end ClarkMorrisonWalker.DisorientedCurve.Parametrisation
