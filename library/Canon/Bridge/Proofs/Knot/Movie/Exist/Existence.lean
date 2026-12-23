import Canon.Bridge.Proofs.Knot.Movie.Exist.SliceEventStep
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.CollaredMovie

/-!
# Every cobordism between frames has every closed property

The small shift that makes the surface of a cobordism fine is switched off near the ends, so an
isotopy fixed near the ends carries the surface to one with finitely many events, each of which
has an event step. So a property of cobordisms between frames that is closed under the steps of
movies holds of every cobordism: this is the existence of movies.  One that is not asked of deaths
holds of every cobordism whose small shifts have no local maximum of the time.

## Main results

* `Canon.LinkCobordism.exists_isotopicRelCollars_hasEventStep`.
* `Knot.IsMovieClosed.all`: a closed property holds of every cobordism between frames.
* `Knot.IsMovieClosed.all_of_forall_isShifted`: the same without deaths, if small shifts have no
  local maximum.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.LinkCobordism

open _root_.Knot (IsMovieClosed)

/-- A function of the time that switches small shifts off near the ends and leaves them as they
are in between. -/
theorem exists_cutoff {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    ∃ f : SpaceTime → ℝ, ContDiff ℝ ∞ f ∧ (∀ p : SpaceTime, p.2 ∉ Ioo δ (1 - δ) → f p = 0) ∧
      (∀ p : SpaceTime, p.2 ∈ Icc (2 * δ) (1 - 2 * δ) → f p = 1) ∧
      ∀ η > 0, ∃ ε > 0, ∀ v, IsSmallShift ε v → IsSmallShift η fun p => f p • v p := by
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - 2 * δ, 1 / 2 - δ, by linarith, by linarith⟩
  let π := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  have hf : ContDiff ℝ ∞ fun p : SpaceTime => χ p.2 := χ.contDiff.comp contDiff_snd
  choose K hK using fun j : ℕ => (χ.contDiff.continuous_iteratedFDeriv (m := j)
    (n := ∞) (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (χ.hasCompactSupport.iteratedFDeriv j)
  have hK0 : ∀ j, 0 ≤ K j := fun j => (norm_nonneg _).trans (hK j 0)
  have hbound : ∀ j ≤ 2, ∀ p, ‖iteratedFDeriv ℝ j (fun p : SpaceTime => χ p.2) p‖ ≤
      K 0 + K 1 + K 2 + 1 := fun j hj p => by
    rw [show (fun p : SpaceTime => χ p.2) = χ ∘ ⇑π from rfl,
      ContinuousLinearMap.iteratedFDeriv_comp_right _ χ.contDiff _ (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_snd_le ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).trans
      ((hK j p.2).trans ?_)
    interval_cases j <;> linarith [hK0 0, hK0 1, hK0 2]
  set C := K 0 + K 1 + K 2 + 1
  have hC : 0 < C := by linarith [hK0 0, hK0 1, hK0 2]
  refine ⟨fun p => χ p.2, hf, fun p hp => χ.zero_of_le_dist ?_,
    fun p hp => χ.one_of_mem_closedBall ?_,
    fun η hη => ⟨η / (4 * C), by positivity, fun v hv => ?_⟩⟩
  · show 1 / 2 - δ ≤ dist p.2 (1 / 2)
    rw [Real.dist_eq]
    by_contra h
    rw [not_le, abs_lt] at h
    exact hp ⟨by linarith [h.1], by linarith [h.2]⟩
  · show dist p.2 (1 / 2) ≤ 1 / 2 - 2 * δ
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hp.1, hp.2]
  have hjet : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j v x‖ ≤ η / (4 * C) := fun j hj x => by
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]; exact hv.norm_le x
    · rw [norm_iteratedFDeriv_one]; exact hv.norm_fderiv_le x
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      exact hv.norm_fderiv_fderiv_le x
  have hprod : ∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n (fun p => χ p.2 • v p) x‖ ≤ η := fun n hn x => by
    refine (norm_iteratedFDeriv_smul_le hf hv.contDiff x (n := n)
      (by exact_mod_cast le_top)).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun p : SpaceTime => χ p.2) x‖ * ‖iteratedFDeriv ℝ (n - i) v x‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * (η / (4 * C)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          gcongr
          exacts [hbound i (hin.trans hn) x, hjet _ (by omega) x]
      _ = 2 ^ n * (η / 4) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          push_cast
          field_simp
      _ ≤ η := by interval_cases n <;> norm_num <;> linarith
  refine ⟨hf.smul hv.contDiff, fun x => by simp [hv.apply_zero], fun x => by simp [hv.apply_one],
    fun p => by simpa using hprod 0 (by norm_num) p,
    fun p => by simpa [norm_iteratedFDeriv_one] using hprod 1 (by norm_num) p,
    fun p => by
      simpa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] using hprod 2 le_rfl p⟩

variable {L₀ L₁ : Link}
  {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X) (G : Knot.Frame Y),
    Knot.LinkCobordism F.link G.link → Prop} {deaths : Prop}

/-- An isotopy fixed near the ends carries a surface with ends in general position to one with
finitely many singular times, each with an event step, for a property not asked of deaths if
the small shifts of the surface have no local maximum of the time. -/
theorem exists_isotopicRelCollars_hasEventStep (hP : IsMovieClosed P deaths)
    (S : LinkCobordism L₀ L₁)
    (h₀ : S.IsGenericOver 0 univ) (h₁ : S.IsGenericOver 1 univ) {η : ℝ} (hη : 0 < η)
    (hmax : ∀ v, IsSmallShift η v → ∀ G, S.IsShifted v G → ∀ q ∈ G.carrier, q.2 ∈ Ioo (0 : ℝ) 1 →
      IsLocalMaxOn (fun z : SpaceTime => z.2) G.carrier q → deaths) :
    ∃ G : LinkCobordism L₀ L₁, S.IsIsotopicRelCollars G ∧ G.IsGenericOver 0 univ ∧
      G.IsGenericOver 1 univ ∧ {t ∈ Icc (0 : ℝ) 1 | ¬ G.IsGenericOver t univ}.Finite ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ¬ G.IsGenericOver t univ → G.HasEventStep P t := by
  obtain ⟨ε₀, hε₀, hstart⟩ := h₀.exists_stable isClosed_univ
  obtain ⟨ε₁, hε₁, hfinish⟩ := h₁.exists_stable isClosed_univ
  obtain ⟨δ, hδ, hδ₀, hδ₁, hδ16⟩ : ∃ δ > 0, 6 * δ ≤ ε₀ ∧ 6 * δ ≤ ε₁ ∧ δ ≤ 1 / 16 :=
    ⟨min (1 / 16) (min ε₀ ε₁ / 6), lt_min (by norm_num) (div_pos (lt_min hε₀ hε₁) (by norm_num)),
      by linarith [min_le_right (1 / 16) (min ε₀ ε₁ / 6), min_le_left ε₀ ε₁],
      by linarith [min_le_right (1 / 16) (min ε₀ ε₁ / 6), min_le_right ε₀ ε₁], min_le_left _ _⟩
  obtain ⟨f, -, hf0, hf1, hcut⟩ := exists_cutoff hδ (by linarith)
  obtain ⟨ε, hε, hcut⟩ := hcut δ hδ
  obtain ⟨v, hv, hfine⟩ := exists_shift_forall_isFine (fun _ : Unit => S) (fun _ => h₀)
    (fun _ => h₁) (lt_min (lt_min hε hη) hδ)
  obtain ⟨T, -, hTc, hTf, hT⟩ := hfine ()
  set w := fun p => f p • v p
  have hw : IsSmallShift δ w := hcut v (hv.mono ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨U, V, hU, hV, hVU, hUV, hU0, hU1, hmul⟩ := exists_displacement_isotopy hw.contDiff
    fun x => NNReal.coe_le_coe.1 ((hw.norm_fderiv_le x).trans (by norm_num; linarith))
  obtain ⟨G, hG⟩ : ∃ G, S.IsShifted w G :=
    let ⟨G, _, hG⟩ := S.exists_isShifted hw (by linarith)
    ⟨G, hG⟩
  let F : ℝ → SpaceTime ≃ SpaceTime := fun s => ⟨U s, V s, hVU s, hUV s⟩
  have hiso : S.IsIsotopicRelCollars G := by
    refine ⟨F, hU, hV, Equiv.ext hU0, ⟨δ, hδ, fun s p hp => ?_⟩, ?_, fun p a b h => ?_⟩
    · obtain ⟨c, h⟩ := hmul s
      simp [F, h, w, hf0 p fun h => hp (Ioo_subset_Icc_self h)]
    · rw [hG.carrier_eq]
      exact image_congr fun q _ => hU1 q
    · have hD : fderiv ℝ (F 1) p = ContinuousLinearMap.id ℝ SpaceTime + fderiv ℝ w p := by
        rw [show ⇑(F 1) = fun q => q + w q from funext hU1]
        exact (hw.hasFDerivAt p).fderiv
      simpa [hD, show F 1 p = p + w p from hU1 p] using hG.isPositiveFrame p a b h
  -- away from the ends the shift is the one that makes the surface fine
  have hagree : ∀ q a b, q.2 ∈ Icc (4 * δ) (1 - 4 * δ) →
      (T.IsPositiveFrame q a b ↔ G.IsPositiveFrame q a b) := fun q a b hq => by
    refine IsShifted.isPositiveFrame_iff_of_notMem ⟨hTc, hTf⟩ hG (hv.mono (min_le_right _ _)) hw
      (by linarith) (A := {p : SpaceTime | p.2 ∈ (Ioo (2 * δ) (1 - 2 * δ))ᶜ})
      (isOpen_Ioo.isClosed_compl.preimage continuous_snd) (fun p hp => ?_) fun hmem => ?_
    · simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hp
      simp [w, hf1 p (Ioo_subset_Icc_self hp)]
    · rw [Metric.mem_cthickening_iff] at hmem
      have hge : ENNReal.ofReal (3 / 2 * δ) ≤ Metric.infEDist q
          {p : SpaceTime | p.2 ∈ (Ioo (2 * δ) (1 - 2 * δ))ᶜ} := by
        refine Metric.le_infEDist.2 fun p hp => ?_
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ((?_ : 3 / 2 * δ ≤ |q.2 - p.2|).trans ?_)
        · by_contra hlt
          rw [not_le, abs_lt] at hlt
          exact hp ⟨by linarith [hq.1, hlt.2], by linarith [hq.2, hlt.1]⟩
        · rw [← Real.dist_eq]
          exact le_max_right _ _
      have := (ENNReal.ofReal_le_ofReal_iff hδ.le).1 (hge.trans hmem)
      linarith
  have hsing : ∀ t ∈ Icc (0 : ℝ) 1, ¬ G.IsGenericOver t univ →
      t ∈ Ioo (4 * δ) (1 - 4 * δ) ∧ ¬ T.IsGenericOver t univ := fun t ht hg => by
    have hI : t ∈ Ioo (4 * δ) (1 - 4 * δ) := by
      refine ⟨not_le.1 fun h => hg ?_, not_le.1 fun h => hg ?_⟩
      · exact hstart w (hw.mono (by linarith)) G hG.carrier_eq t
          (by rw [sub_zero, abs_of_nonneg ht.1]; linarith)
      · exact hfinish w (hw.mono (by linarith)) G hG.carrier_eq t
          (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩)
    exact ⟨hI, fun h => hg (h.congr_time ht fun p u v hp =>
      hagree p u v (hp ▸ Ioo_subset_Icc_self hI))⟩
  refine ⟨G, hiso, h₀.of_isIsotopicRelBoundary (.inl rfl) hiso.isIsotopicRelBoundary,
    h₁.of_isIsotopicRelBoundary (.inr rfl) hiso.isIsotopicRelBoundary,
    hT.finite.subset fun t ⟨ht, hg⟩ => ⟨ht, (hsing t ht hg).2⟩, fun t ht hg =>
      (hT.hasEventStep hP ht (hsing t ht hg).2 fun q hq hqt => hmax v
        (hv.mono ((min_le_left _ _).trans (min_le_right _ _))) T ⟨hTc, hTf⟩ q hq (hqt ▸
          ⟨by linarith [(hsing t ht hg).1.1], by linarith [(hsing t ht hg).1.2]⟩)).congr
        (hsing t ht hg).1
        (Icc_subset_Icc (by linarith) (by linarith)) hagree⟩

end Canon.LinkCobordism

namespace Knot

open Canon.LinkCobordism

/-- A property of cobordisms between frames that passes along isotopies and to stacks and holds
of the elementary cobordisms, of deaths if `deaths` holds, holds of every cobordism between frames
whose small shifts have a local maximum of the time only if `deaths` holds. -/
theorem IsMovieClosed.all_of_forall_isShifted {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation}
      (F : Frame X) (G : Frame Y), LinkCobordism F.link G.link → Prop} {deaths : Prop}
    (hP : IsMovieClosed P deaths) {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X)
    (G : Frame Y)
    (S : LinkCobordism F.link G.link) {η : ℝ} (hη : 0 < η)
    (hmax : ∀ v, Canon.IsSmallShift η v → ∀ T, S.toSlab.IsShifted v T → ∀ q ∈ T.carrier,
      q.2 ∈ Ioo (0 : ℝ) 1 →
        IsLocalMaxOn (fun z : Canon.SpaceTime => z.2) T.carrier q → deaths) : P F G S := by
  obtain ⟨T, hrel, h₀, h₁, hfin, hev⟩ := exists_isotopicRelCollars_hasEventStep hP S.toSlab
    (IsSliceAt.isGenericOver_of_drawing S.toSlab.slice_zero F.toDrawing)
    (IsSliceAt.isGenericOver_of_drawing S.toSlab.slice_one G.toDrawing) hη hmax
  obtain ⟨S', hiso, rfl⟩ := S.exists_isotopicB_toSlab_eq hrel
  have hold : HoldsBetween P S'.toSlab 0 1 :=
    HoldsBetween.of_hasEventStep hP ⟨one_pos, le_rfl⟩ h₀ h₁ hfin hev
  exact hP.isotopic hiso.symm (hold _ _ _ _ S' (isPart_self _) X Y F G S'
    (LinkCobordism.SameFrames.refl S'))

/-- **Existence of movies**: a property of cobordisms between frames that passes along isotopies
and to stacks and holds of the elementary cobordisms holds of every cobordism between frames. -/
theorem IsMovieClosed.all {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X)
      (G : Frame Y), LinkCobordism F.link G.link → Prop}
    (hP : IsMovieClosed P) {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X) (G : Frame Y)
    (S : LinkCobordism F.link G.link) : P F G S :=
  hP.all_of_forall_isShifted F G S one_pos fun _ _ _ _ _ _ _ _ => trivial

end Knot

end
