import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleCurves

/-!
# The parameters of homotopic coframings and of twisted coframings

The turns of a coframing along the loops of a handle system and along its paths are unchanged by
homotopies fixed outside a compact set. Pulling back along a twist about the core of a handle adds
the turns along the core to those along the dual loop; along a twist about the dual band it takes
the turns along the dual loop from those along the core.

## Main results

* `CobordismLow.HandleSystem.params_eq_of_homotopic`
* `CobordismLow.HandleSystem.params_comp_twist_core`
* `CobordismLow.HandleSystem.params_comp_twist_dual`
-/

noncomputable section

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace CobordismLow

open Canon Canon.AxisPunctures

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {ι : Type} {g n : ℕ} {C : EndCapping F ι}
  {Θ₀ Θ Θ' : TangentBundle (𝓡 2) F → ℂ}

/-- The turns along a core may be read from any starting point. -/
theorem turning_coreLoop_shift (hΘ : IsCoframing Θ) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) :
    turning Θ (coreLoop e) (-1 / 2) (1 / 2) = turning Θ (coreLoop e) 0 1 := by
  have hc := hΘ.continuous.comp (continuous_coreLoop he)
  have hne : ∀ t, (Θ ∘ coreLoop e) t ≠ 0 := fun t ↦ hΘ.ne_zero (coreLoop_ne_zero he t)
  have h := winding_comp (a := -1 / 2) (b := 0) hc hne (φ := fun t : ℝ ↦ t + 1) (by fun_prop)
  rw [show (fun t : ℝ ↦ (Θ ∘ coreLoop e) (t + 1)) = Θ ∘ coreLoop e from
    funext fun t ↦ congrArg Θ (coreLoop_add_one he t)] at h
  norm_num at h
  simp only [turning]
  linarith [winding_add (γ := Θ ∘ coreLoop e) (a := -1 / 2) (b := 0) (c := 1 / 2),
    winding_add (γ := Θ ∘ coreLoop e) (a := 0) (b := 1 / 2) (c := 1)]

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] in
/-- The middle of a band lies within one unit of its core. -/
theorem image_middle_subset_bandStrip (e : ℝ × ℝ → F) :
    e '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)) ⊆ bandStrip e :=
  image_mono (prod_mono (subset_univ _) (Icc_subset_Icc (by norm_num) (by norm_num)))

namespace HandleSystem

variable (H : HandleSystem C g n Θ₀)

/-- A path from an end to infinity runs out of every compact set. -/
theorem tendsto_arc (l : ι) (hl : H.chart.endEquiv (.inr l) ≠ none) :
    Tendsto (fun t ↦ (H.arc l t).proj) (cocompact ℝ) (cocompact F) := by
  obtain ⟨l', hl'⟩ := H.endEquiv_none.resolve_left fun h ↦ h.false l
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK ↦ ?_
  have key : ∀ (m : ι) (f : Filter ℝ),
      Tendsto (fun t ↦ C.incl (H.arc l t).proj) f (𝓝 (C.disc m 0)) →
      ∀ᶠ t in f, (H.arc l t).proj ∉ K := fun m f h ↦ by
    have hKc := (hK.image C.isLocalDiffeomorph_incl.contMDiff.continuous).isClosed
    refine (h.eventually (hKc.isOpen_compl.mem_nhds ?_)).mono fun t ht hK' ↦ ht ⟨_, hK', rfl⟩
    rintro ⟨x, -, hx⟩
    exact C.incl_ne_disc_zero x m hx
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  exact ⟨key l _ (H.tendsto_arc_atBot l hl), key l' _ (H.tendsto_arc_atTop l l' hl hl')⟩

/-- Homotopic coframings have the same parameters. -/
theorem params_eq_of_homotopic (h : CoframesHomotopic Θ Θ') : H.params Θ' = H.params Θ := by
  have hloop : ∀ {e : ℝ × ℝ → F}, IsAnnularBand (𝓡 2) e →
      turning Θ' (coreLoop e) 0 1 = turning Θ (coreLoop e) 0 1 := fun {e} he ↦
    h.turning_eq (continuous_coreLoop he) (coreLoop_ne_zero he)
      ((zero_add (1 : ℝ)) ▸ (coreLoop_add_one he 0)).symm
  have hv : H.handleTurns Θ' = H.handleTurns Θ := funext fun i ↦ by
    simp only [handleTurns, hloop (H.isAnnularBand_core i), hloop (H.isAnnularBand_dual i)]
  have ht : H.legTurns Θ' = H.legTurns Θ := funext fun l ↦ by
    simp only [legTurns]
    split_ifs with hl
    · rfl
    · rw [h.relTurning_eq (H.continuous_arc l) (H.arc_ne_zero l) (H.tendsto_arc l hl)]
  simp only [params, hv, ht]

variable {H} [T2Space F]

/-- The turns after a twist along a loop off the middle of the band. -/
theorem turning_twist_of_disjoint (hΘ : IsCoframing Θ) {e d : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (hd : IsAnnularBand (𝓡 2) d) (h : Disjoint (range e) (range d)) :
    turning (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Band.twist e 1)) (coreLoop d) 0 1 =
      turning Θ (coreLoop d) 0 1 :=
  turning_twist_of_notMem hΘ he 1 (continuous_coreLoop hd) (coreLoop_ne_zero hd)
    fun t _ hm ↦ disjoint_left.1 h (image_subset_range _ _ hm) ⟨(t, 0), rfl⟩

/-- Paths to infinity feel no twist of a band of the system. -/
theorem legTurns_comp_twist (hΘ : IsCoframing Θ) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (h : ∀ l t, (H.arc l t).proj ∉ bandStrip e) :
    H.legTurns (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Band.twist e 1)) = H.legTurns Θ := funext fun l ↦ by
  simp only [legTurns]
  split_ifs with hl
  · rfl
  · rw [relTurning_congr (R := 0) fun _ _ _ _ ↦ turning_twist_of_notMem hΘ he 1
      (H.continuous_arc l) (H.arc_ne_zero l)
      fun t _ hm ↦ h l t (image_middle_subset_bandStrip e hm)]

variable (H)

omit [T2Space F] in
/-- The loop along a core crosses the dual band once, downwards. -/
theorem crossesOnce_dual (i : Fin g) :
    CrossesOnce (H.dual i) (coreLoop (H.core i)) (1 / 2) (-1 / 2) := by
  refine ⟨0, 1 / 4, -1 / 4, fun t ↦ -4 * t, fun _ ↦ -4, by fun_prop, by norm_num, by norm_num,
    continuous_const, fun _ ↦ by norm_num, fun t ht ↦ ?_, fun t ht hm ↦ ?_, fun t ht hm ↦ ?_⟩
  · rw [uIcc_of_ge (by norm_num), mem_Icc] at ht
    rw [H.bandVector_dual i (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩) 0 (-4)]
    change bandVector (H.core i) ((t, 0), (1, 0)) = _
    congr 3 <;> ring
  all_goals
    obtain ⟨⟨u, s⟩, ⟨-, hs⟩, he⟩ := hm
    have hs' : |s| ≤ 1 / 2 := abs_le.2 hs
    obtain ⟨k, m, -, -, hm⟩ := H.core_eq_dual (x := t) (u := u) (t := s) (by simp)
      (hs'.trans (by norm_num)) he.symm
    have hs₁ := hs.1
    have hs₂ := hs.2
    simp only [uIcc, mem_Icc] at ht
    norm_num at ht
    have h1 : (-1 : ℝ) < m := by linarith
    have h2 : (m : ℝ) < 1 := by linarith
    obtain rfl : m = 0 := by
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      omega
    push_cast at hm
    linarith

omit [T2Space F] in
/-- The loop along a dual core crosses the band once, upwards. -/
theorem crossesOnce_core (i : Fin g) :
    CrossesOnce (H.core i) (coreLoop (H.dual i)) (-1 / 2) (1 / 2) := by
  refine ⟨0, -1 / 4, 1 / 4, fun t ↦ 4 * t, fun _ ↦ 4, by fun_prop, by norm_num, by norm_num,
    continuous_const, fun _ ↦ by norm_num, fun t ht ↦ ?_, fun t ht hm ↦ ?_, fun t ht hm ↦ ?_⟩
  · rw [uIcc_of_le (by norm_num), mem_Icc] at ht
    change bandVector (H.dual i) ((t, 0), (1, 0)) = _
    rw [H.bandVector_dual i (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num) 1 0]
    norm_num
  all_goals
    obtain ⟨⟨x, s⟩, ⟨-, hs⟩, he⟩ := hm
    have hs' : |s| ≤ 1 / 2 := abs_le.2 hs
    obtain ⟨k, hk, -⟩ := H.exists_of_dual_mem_core (x := x) (u := t) (hs'.trans (by norm_num)) he
    have hs₁ := hs.1
    have hs₂ := hs.2
    simp only [uIcc, mem_Icc] at ht
    norm_num at ht
    have h1 : (-1 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 1 := by linarith
    obtain rfl : k = 0 := by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    push_cast at hk
    linarith

/-- A twist about the core of a handle adds the turns along the core to those along the dual
loop. -/
theorem params_comp_twist_core (hΘ : IsCoframing Θ) (i : Fin g) :
    H.params (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Band.twist (H.core i) 1)) =
      ⟨List.ofFn (update (H.handleTurns Θ) i
        ((H.handleTurns Θ i).1, (H.handleTurns Θ i).2 + (H.handleTurns Θ i).1)),
        H.legTurns Θ⟩ := by
  have he := H.isAnnularBand_core i
  have hΘ' := hΘ.comp_tangentMap (Band.contMDiff_twist he 1)
    (injective_mfderiv_of_leftInverse (Band.contMDiff_twist he 1) (Band.contMDiff_twist he (-1))
      fun x ↦ by rw [← Band.twist_add he, neg_add_cancel, Band.twist_zero he])
  have hx : turning (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Band.twist (H.core i) 1))
      (coreLoop (H.core i)) 0 1 = turning Θ (coreLoop (H.core i)) 0 1 := by
    have h := turning_twist_circle hΘ he 1 0 0
    simp only [add_zero] at h
    exact h
  have hloop : turning Θ (coreLoop (H.core i)) 0 1 = (H.handleTurns Θ i).1 := by
    obtain ⟨-, -, hper⟩ := hΘ.bandVector_props he
    obtain ⟨z, hz⟩ := winding_eq_intCast (γ := Θ ∘ coreLoop (H.core i)) (a := 0) (b := 1)
      (hΘ.continuous.comp (continuous_coreLoop he)) (fun t ↦ hΘ.ne_zero (coreLoop_ne_zero he t))
      (congrArg Θ (zero_add (1 : ℝ) ▸ coreLoop_add_one he 0)).symm
    simp only [handleTurns, turning, hz, round_intCast]
  have hy : turning (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Band.twist (H.core i) 1))
      (coreLoop (H.dual i)) 0 1 =
        turning Θ (coreLoop (H.dual i)) 0 1 + (H.handleTurns Θ i).1 := by
    have hd := H.isAnnularBand_dual i
    rw [← turning_coreLoop_shift hΘ' hd, ← turning_coreLoop_shift hΘ hd,
      turning_twist_of_crossing hΘ he 1 (continuous_coreLoop hd) (coreLoop_ne_zero hd)
        (H.crossesOnce_core i), Int.cast_one, one_mul, ← hloop]
    rfl
  have hv : H.handleTurns (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Band.twist (H.core i) 1)) =
      update (H.handleTurns Θ) i
        ((H.handleTurns Θ i).1, (H.handleTurns Θ i).2 + (H.handleTurns Θ i).1) := funext fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · rw [update_self]
      exact Prod.ext (congrArg round hx) ((congrArg round hy).trans (round_add_intCast _ _))
    · rw [update_of_ne hji]
      exact Prod.ext
        (congrArg round (turning_twist_of_disjoint hΘ he (H.isAnnularBand_core j)
          (H.disjoint_core hji.symm)))
        (congrArg round (turning_twist_of_disjoint hΘ he (H.isAnnularBand_dual j)
          (H.disjoint_core_dual i j hji.symm)))
  simp only [params, hv, legTurns_comp_twist hΘ he fun l t h ↦ H.arc_notMem l t i (.inl h)]

/-- A twist about a dual band takes the turns along the dual loop from those along the core. -/
theorem params_comp_twist_dual (hΘ : IsCoframing Θ) (i : Fin g) :
    H.params (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Band.twist (H.dual i) 1)) =
      ⟨List.ofFn (update (H.handleTurns Θ) i
        ((H.handleTurns Θ i).1 - (H.handleTurns Θ i).2, (H.handleTurns Θ i).2)),
        H.legTurns Θ⟩ := by
  have he := H.isAnnularBand_dual i
  have hΘ' := hΘ.comp_tangentMap (Band.contMDiff_twist he 1)
    (injective_mfderiv_of_leftInverse (Band.contMDiff_twist he 1) (Band.contMDiff_twist he (-1))
      fun x ↦ by rw [← Band.twist_add he, neg_add_cancel, Band.twist_zero he])
  have hy : turning (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Band.twist (H.dual i) 1))
      (coreLoop (H.dual i)) 0 1 = turning Θ (coreLoop (H.dual i)) 0 1 := by
    have h := turning_twist_circle hΘ he 1 0 0
    simp only [add_zero] at h
    exact h
  have hloop : turning Θ (coreLoop (H.dual i)) 0 1 = (H.handleTurns Θ i).2 := by
    obtain ⟨z, hz⟩ := winding_eq_intCast (γ := Θ ∘ coreLoop (H.dual i)) (a := 0) (b := 1)
      (hΘ.continuous.comp (continuous_coreLoop he)) (fun t ↦ hΘ.ne_zero (coreLoop_ne_zero he t))
      (congrArg Θ (zero_add (1 : ℝ) ▸ coreLoop_add_one he 0)).symm
    simp only [handleTurns, turning, hz, round_intCast]
  have hx : turning (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Band.twist (H.dual i) 1))
      (coreLoop (H.core i)) 0 1 =
        turning Θ (coreLoop (H.core i)) 0 1 + ((-(H.handleTurns Θ i).2 : ℤ) : ℝ) := by
    have hc := H.isAnnularBand_core i
    rw [← turning_coreLoop_shift hΘ' hc, ← turning_coreLoop_shift hΘ hc]
    have h := turning_twist_of_crossing hΘ he 1 (continuous_coreLoop hc) (coreLoop_ne_zero hc)
      (H.crossesOnce_dual i)
    simp only [turning] at h hloop ⊢
    rw [winding_swap (a := -1 / 2) (b := (1 / 2 : ℝ)), winding_swap (a := -1 / 2)
        (b := (1 / 2 : ℝ)),
      Int.cast_one, one_mul] at h
    push_cast
    rw [← hloop]
    simp only [coreLoop, comp_def] at h ⊢
    linarith
  have hv : H.handleTurns (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Band.twist (H.dual i) 1)) =
      update (H.handleTurns Θ) i
        ((H.handleTurns Θ i).1 - (H.handleTurns Θ i).2, (H.handleTurns Θ i).2) := funext fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · rw [update_self]
      exact Prod.ext (((congrArg round hx).trans (round_add_intCast _ _)).trans
        (sub_eq_add_neg _ _).symm) (congrArg round hy)
    · rw [update_of_ne hji]
      exact Prod.ext
        (congrArg round (turning_twist_of_disjoint hΘ he (H.isAnnularBand_core j)
          (H.disjoint_core_dual j i hji).symm))
        (congrArg round (turning_twist_of_disjoint hΘ he (H.isAnnularBand_dual j)
          (H.disjoint_dual hji.symm)))
  simp only [params, hv, legTurns_comp_twist hΘ he fun l t h ↦ H.arc_notMem l t i (.inr h)]

end HandleSystem

end CobordismLow
