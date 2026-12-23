import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Linking
import Canon.Other.Proofs.Lemmas.Skein.Slide.Staircase

/-!
# Changing the caps of a band sum

The isotopy class of a band sum of two framed curves at the sides of a band does not depend on the
caps. Each cap moves to another in a thin layer over the plane of the band: it is lifted so that
its height increases along it, moved linearly in the plane and put down again.

## Main results

* `Canon.Skein.Slide.SlideData.exists_bottomCapMove`,
  `Canon.Skein.Slide.SlideData.exists_topCapMove`: the moves of the two caps.
* `Canon.Skein.Slide.SlideData.IsSumLink.exists_isSumLink_caps`: sum links by other caps are
  isotopic.
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology

namespace Canon.Skein.Slide

namespace SlideData

variable {S : Set (EuclideanSpace ℝ (Fin 3))} (D : SlideData S)

/-- A band sum with the parallel of the second curve below it moves onto the band sum by another
lower cap, the other components standing still. -/
theorem exists_bottomCapMove {c c' d : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : IsBandCap c)
    (hc' : IsBandCap c')
    (hd : IsBandCap d) (N : Link) {k k' : Fin N.numComponents} {s : ℝ} (hs : s ∈ Ioc 0 D.width)
    (hk : N.curve k = D.sumCurve c d) (hk' : N.curve k' = fun t => D.b t - s • D.vb t)
    (hrest : ∀ i, i ≠ k → i ≠ k' → ∀ t, N.curve i t ∈ S) :
    ∃ (N' : Link) (e : Fin N.numComponents ≃ Fin N'.numComponents) (ψ : AmbientIsotopy),
      (∀ i, i ≠ k → N'.curve (e i) = N.curve i) ∧ N'.curve (e k) = D.sumCurve c' d ∧
      ∀ i t, ψ.toFun 1 (N.curve i t) = N'.curve (e i) t := by
  obtain ⟨m₀, hm₀, hslab₀⟩ := D.exists_slab hs
  obtain ⟨m, hm, hmle⟩ : ∃ m, m ∈ Ioc (0 : ℝ) 2 ∧ m ≤ m₀ :=
    ⟨min m₀ 2, ⟨lt_min hm₀ two_pos, min_le_right _ _⟩, min_le_left _ _⟩
  have hclear : ∀ s', ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ v ∈ Ioo (1 / 10 : ℝ) 1,
        D.φ (humpMove (1 / 30) m (capPlane c') (capPlane c) (fun _ => 0) s' u) ≠
          N.curve k (13 / 30 + v)) ∧
      ∀ i, i ≠ k → ∀ t,
        D.φ (humpMove (1 / 30) m (capPlane c') (capPlane c) (fun _ => 0) s' u) ≠
          N.curve i t := fun s' u hu => by
    obtain ⟨hP, hy⟩ := humpMove_mem_cube (ζ := fun _ => 0) (Ioc_subset_Icc_self hm) (1 / 30) s'
      ⟨le_rfl, by norm_num⟩ (convex_Icc (-2 : ℝ) (-(1 / 2)))
      (Icc_subset_Icc le_rfl (by norm_num))
      ⟨(capPlane_mem hc' hu).1, (capPlane_mem hc' hu).2.1⟩
      ⟨(capPlane_mem hc hu).1, (capPlane_mem hc hu).2.1⟩ (p := capPlane c') (q := capPlane c)
    have hz := humpMove_height (p := capPlane c') (q := capPlane c) (δ := 1 / 30)
      (ζ := fun _ => 0) hm.1.le le_rfl s' (t := u) ⟨le_rfl, hm.1.le⟩
    set P := humpMove (1 / 30) m (capPlane c') (capPlane c) (fun _ => 0) s' u
    refine ⟨fun v hv h => ?_, fun i hi t h => ?_⟩
    · rw [hk] at h
      rcases lt_or_ge (13 / 30 + v) (14 / 15) with h1 | h1
      · rw [D.sumCurve_right c d ⟨by linarith [hv.1], h1.le⟩] at h
        have := (D.edge_b hP ⟨by linarith [hv.1], by linarith⟩ h).2 (by linarith [hv.1])
        linarith [hy.2]
      rcases le_or_gt (13 / 30 + v) (31 / 30) with h2 | h2
      · rw [show 13 / 30 + v = 14 / 15 + (10 * v - 5) / 10 by ring,
          D.sumCurve_top c hd ⟨by linarith, by linarith⟩] at h
        have h' := congrArg (fun x : (EuclideanSpace ℝ (Fin 3)) => x 1) (D.injective_chart h)
        obtain ⟨-, q0, -⟩ := capPlane_mem hd (show 10 * v - 5 ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith, by linarith⟩)
        simp at h'
        linarith [hy.2, q0.2]
      · rw [show 13 / 30 + v = v - 17 / 30 + 1 by ring, D.periodic_sumCurve,
          D.sumCurve_left c d ⟨by linarith, by linarith [hv.2]⟩] at h
        have := (D.edge_a hP ⟨by linarith, by linarith [hv.2]⟩ h).1 (by linarith [hv.2])
        linarith [hy.2]
    · by_cases hik : i = k'
      · rw [hik, hk'] at h
        exact hslab₀ t P hP ((abs_le.2 ⟨by linarith [hz.1, hm.1], hz.2⟩).trans hmle) h
      · exact disjoint_left.1 D.spectators_cube ⟨P, hP, rfl⟩ (h ▸ hrest i hi hik t)
  obtain ⟨N', e, ψ, ho, hw, hout, hψ⟩ := D.exists_cornerMove N k (13 / 30) hm.1
    (p := capPlane c') (q := capPlane c) (ζ := fun _ => 0)
    (K := {v | v.2 ∈ Icc (-(19 / 10) : ℝ) (-(1 / 2))})
    (contDiff_capPlane hc'.contDiff) (contDiff_capPlane hc.contDiff) contDiff_const
    (deriv_capPlane_ne_zero hc'.contDiff hc'.apply_two hc'.deriv_ne_zero)
    (deriv_capPlane_ne_zero hc.contDiff hc.apply_two hc.deriv_ne_zero)
    ((convex_Icc _ _).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
    (fun t h => by
      rcases h with h | h
      · rw [capPlane_of_le hc' h.le, capPlane_of_le hc h.le]
      · rw [capPlane_of_ge hc' (by linarith), capPlane_of_ge hc (by linarith)])
    (fun _ _ => rfl)
    (fun t ht => by
      have ht' : t ∈ Icc (1 / 30 : ℝ) (29 / 30) := ⟨ht.1, by linarith [ht.2]⟩
      have ht₀ : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨-, a0, a1⟩ := capPlane_mem hc' ht₀
      obtain ⟨-, q0, q1⟩ := capPlane_mem hc ht₀
      exact ⟨⟨a1 ht', a0.2⟩, ⟨q1 ht', q0.2⟩⟩)
    (fun t ht h hK => by
      rcases h with h | h
      · rw [capPlane_of_le hc' h.le] at hK
        exact absurd hK.1 (by simp; linarith)
      · rw [capPlane_of_ge hc' (by linarith)] at hK
        exact absurd hK.1 (by simp; linarith))
    (fun a ha b hb hab h => absurd (capPlane_injOn hc' ha hb h) hab.ne) (capPlane_injOn hc)
    (fun u hu => by rw [hk, D.sumCurve_bottom hc d hu])
    hclear
  refine ⟨N', e, ψ, ho, funext fun t => ?_, hψ⟩
  obtain ⟨τ, hτ, eτ⟩ := ((N'.periodic (e k)).sub D.periodic_sumCurve).exists_mem_Ico one_pos t
    (13 / 30)
  refine sub_eq_zero.1 (eτ.trans (sub_eq_zero.2 ?_))
  obtain ⟨h0, h1⟩ := hτ
  rcases le_or_gt τ (16 / 30) with h2 | h2
  · rw [show τ = 13 / 30 + (10 * τ - 13 / 3) / 10 by ring,
      hw _ ⟨by linarith, by linarith⟩, D.sumCurve_bottom hc' d ⟨by linarith, by linarith⟩]
  rw [show τ = 13 / 30 + (τ - 13 / 30) by ring, hout _ ⟨by linarith, by linarith⟩, hk,
    show 13 / 30 + (τ - 13 / 30) = τ by ring]
  rcases lt_or_ge τ (14 / 15) with h3 | h3
  · rw [D.sumCurve_right c d ⟨h2.le, h3.le⟩, D.sumCurve_right c' d ⟨h2.le, h3.le⟩]
  rcases le_or_gt τ (31 / 30) with h4 | h4
  · rw [show τ = 14 / 15 + (10 * τ - 28 / 3) / 10 by ring,
      D.sumCurve_top c hd ⟨by linarith, by linarith⟩,
      D.sumCurve_top c' hd ⟨by linarith, by linarith⟩]
  · rw [show τ = τ - 1 + 1 by ring, D.periodic_sumCurve, D.periodic_sumCurve,
      D.sumCurve_left c d ⟨by linarith, by linarith⟩,
      D.sumCurve_left c' d ⟨by linarith, by linarith⟩]

/-- A band sum with the parallel of the second curve below it moves onto the band sum by another
upper cap, the other components standing still. -/
theorem exists_topCapMove {c d d' : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : IsBandCap c)
    (hd : IsBandCap d)
    (hd' : IsBandCap d') (N : Link) {k k' : Fin N.numComponents} {s : ℝ} (hs : s ∈ Ioc 0 D.width)
    (hk : N.curve k = D.sumCurve c d) (hk' : N.curve k' = fun t => D.b t - s • D.vb t)
    (hrest : ∀ i, i ≠ k → i ≠ k' → ∀ t, N.curve i t ∈ S) :
    ∃ (N' : Link) (e : Fin N.numComponents ≃ Fin N'.numComponents) (ψ : AmbientIsotopy),
      (∀ i, i ≠ k → N'.curve (e i) = N.curve i) ∧ N'.curve (e k) = D.sumCurve c d' ∧
      ∀ i t, ψ.toFun 1 (N.curve i t) = N'.curve (e i) t := by
  obtain ⟨m₀, hm₀, hslab₀⟩ := D.exists_slab hs
  obtain ⟨m, hm, hmle⟩ : ∃ m, m ∈ Ioc (0 : ℝ) 2 ∧ m ≤ m₀ :=
    ⟨min m₀ 2, ⟨lt_min hm₀ two_pos, min_le_right _ _⟩, min_le_left _ _⟩
  have hmem : ∀ {d : ℝ → EuclideanSpace ℝ (Fin 3)}, IsBandCap d → ∀ u ∈ Icc (0 : ℝ) 1,
      |(-capPlane d u).1| ≤ 2 ∧ (-capPlane d u).2 ∈ Icc (1 / 2 : ℝ) 2 ∧
      (u ∈ Icc (1 / 30 : ℝ) (29 / 30) → (-capPlane d u).2 ≤ 19 / 10) := fun {d} hd u hu => by
    obtain ⟨a, ⟨b, b'⟩, h⟩ := capPlane_mem hd hu
    exact ⟨by simpa using a, ⟨by simp; linarith, by simp; linarith⟩,
      fun hu => by have := h hu; simp; linarith⟩
  have hclear : ∀ s', ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ v ∈ Ioo (1 / 10 : ℝ) 1,
        D.φ (humpMove (1 / 30) m (fun u => -capPlane d' u) (fun u => -capPlane d u)
          (fun _ => 0) s' u) ≠ N.curve k (14 / 15 + v)) ∧
      ∀ i, i ≠ k → ∀ t,
        D.φ (humpMove (1 / 30) m (fun u => -capPlane d' u) (fun u => -capPlane d u)
          (fun _ => 0) s' u) ≠ N.curve i t := fun s' u hu => by
    obtain ⟨hP, hy⟩ := humpMove_mem_cube (ζ := fun _ => 0) (Ioc_subset_Icc_self hm) (1 / 30) s'
      ⟨le_rfl, by norm_num⟩ (convex_Icc (1 / 2 : ℝ) 2) (Icc_subset_Icc (by norm_num) le_rfl)
      ⟨(hmem hd' u hu).1, (hmem hd' u hu).2.1⟩ ⟨(hmem hd u hu).1, (hmem hd u hu).2.1⟩
      (p := fun u => -capPlane d' u) (q := fun u => -capPlane d u)
    have hz := humpMove_height (p := fun u => -capPlane d' u) (q := fun u => -capPlane d u)
      (δ := 1 / 30) (ζ := fun _ => 0) hm.1.le le_rfl s' (t := u) ⟨le_rfl, hm.1.le⟩
    set P := humpMove (1 / 30) m (fun u => -capPlane d' u) (fun u => -capPlane d u)
      (fun _ => 0) s' u
    refine ⟨fun v hv h => ?_, fun i hi t h => ?_⟩
    · rw [hk, show 14 / 15 + v = (v - 1 / 15) + 1 by ring, D.periodic_sumCurve] at h
      set τ := v - 1 / 15 with hτ
      rcases le_or_gt τ (13 / 30) with h1 | h1
      · rw [D.sumCurve_left c d ⟨by linarith [hv.1], h1⟩] at h
        have := (D.edge_a hP ⟨by linarith [hv.1], by linarith⟩ h).2 (by linarith [hv.1])
        linarith [hy.1]
      rcases le_or_gt τ (16 / 30) with h2 | h2
      · rw [show τ = 13 / 30 + (10 * τ - 13 / 3) / 10 by ring,
          D.sumCurve_bottom hc d ⟨by linarith, by linarith⟩] at h
        have h' := congrArg (fun x : (EuclideanSpace ℝ (Fin 3)) => x 1) (D.injective_chart h)
        obtain ⟨-, q0, -⟩ := capPlane_mem hc (show 10 * τ - 13 / 3 ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith, by linarith⟩)
        simp at h'
        linarith [hy.1, q0.2]
      · rw [D.sumCurve_right c d ⟨h2.le, by linarith [hv.2]⟩] at h
        have := (D.edge_b hP ⟨by linarith, by linarith [hv.2]⟩ h).1 (by linarith [hv.2])
        linarith [hy.1]
    · by_cases hik : i = k'
      · rw [hik, hk'] at h
        exact hslab₀ t P hP ((abs_le.2 ⟨by linarith [hz.1, hm.1], hz.2⟩).trans hmle) h
      · exact disjoint_left.1 D.spectators_cube ⟨P, hP, rfl⟩ (h ▸ hrest i hi hik t)
  obtain ⟨N', e, ψ, ho, hw, hout, hψ⟩ := D.exists_cornerMove N k (14 / 15) hm.1
    (p := fun u => -capPlane d' u) (q := fun u => -capPlane d u) (ζ := fun _ => 0)
    (K := {v | v.2 ∈ Icc (1 / 2 : ℝ) (19 / 10)})
    (contDiff_capPlane hd'.contDiff).neg (contDiff_capPlane hd.contDiff).neg contDiff_const
    (fun t h => deriv_capPlane_ne_zero hd'.contDiff hd'.apply_two hd'.deriv_ne_zero t
      (neg_eq_zero.1 ((deriv.fun_neg (f := capPlane d') (x := t)).symm.trans h)))
    (fun t h => deriv_capPlane_ne_zero hd.contDiff hd.apply_two hd.deriv_ne_zero t
      (neg_eq_zero.1 ((deriv.fun_neg (f := capPlane d) (x := t)).symm.trans h)))
    ((convex_Icc _ _).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
    (fun t h => by
      rcases h with h | h
      · simp only [capPlane_of_le hd' h.le, capPlane_of_le hd h.le]
      · simp only [capPlane_of_ge hd' (show 29 / 30 ≤ t by linarith),
          capPlane_of_ge hd (show 29 / 30 ≤ t by linarith)])
    (fun _ _ => rfl)
    (fun t ht => by
      have ht' : t ∈ Icc (1 / 30 : ℝ) (29 / 30) := ⟨ht.1, by linarith [ht.2]⟩
      have ht₀ : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨-, a0, a1⟩ := hmem hd' t ht₀
      obtain ⟨-, q0, q1⟩ := hmem hd t ht₀
      exact ⟨⟨a0.1, a1 ht'⟩, ⟨q0.1, q1 ht'⟩⟩)
    (fun t ht h hK => by
      rcases h with h | h
      · rw [capPlane_of_le hd' h.le] at hK
        exact absurd hK.2 (by simp; linarith)
      · rw [capPlane_of_ge hd' (show 29 / 30 ≤ t by linarith)] at hK
        exact absurd hK.2 (by simp; linarith))
    (fun a ha b hb hab h => absurd (capPlane_injOn hd' ha hb (neg_injective h)) hab.ne)
    (fun a ha b hb h => capPlane_injOn hd ha hb (neg_injective h))
    (fun u hu => by rw [hk, D.sumCurve_top c hd hu]; simp)
    hclear
  refine ⟨N', e, ψ, ho, funext fun t => ?_, hψ⟩
  obtain ⟨τ, hτ, eτ⟩ := ((N'.periodic (e k)).sub D.periodic_sumCurve).exists_mem_Ico one_pos t
    (14 / 15)
  refine sub_eq_zero.1 (eτ.trans (sub_eq_zero.2 ?_))
  obtain ⟨h0, h1⟩ := hτ
  rcases le_or_gt τ (31 / 30) with h2 | h2
  · rw [show τ = 14 / 15 + (10 * τ - 28 / 3) / 10 by ring,
      hw _ ⟨by linarith, by linarith⟩, D.sumCurve_top c hd' ⟨by linarith, by linarith⟩]
    simp
  rw [show τ = 14 / 15 + (τ - 14 / 15) by ring, hout _ ⟨by linarith, by linarith⟩, hk,
    show 14 / 15 + (τ - 14 / 15) = τ - 1 + 1 by ring, D.periodic_sumCurve, D.periodic_sumCurve]
  rcases le_or_gt (τ - 1) (13 / 30) with h3 | h3
  · rw [D.sumCurve_left c d ⟨by linarith, h3⟩, D.sumCurve_left c d' ⟨by linarith, h3⟩]
  rcases le_or_gt (τ - 1) (16 / 30) with h4 | h4
  · rw [show τ - 1 = 13 / 30 + (10 * (τ - 1) - 13 / 3) / 10 by ring,
      D.sumCurve_bottom hc d ⟨by linarith, by linarith⟩,
      D.sumCurve_bottom hc d' ⟨by linarith, by linarith⟩]
  · rw [D.sumCurve_right c d ⟨h4.le, by linarith⟩, D.sumCurve_right c d' ⟨h4.le, by linarith⟩]

open SpatialFramedLink in
/-- Sum links of one band by different caps are isotopic, component by component. -/
theorem IsSumLink.exists_isSumLink_caps {L : SpatialFramedLink} {i j : Fin L.numComponents}
    {D : SlideData S} {c c' d d' : ℝ → EuclideanSpace ℝ (Fin 3)} {M : SpatialFramedLink}
    {e : Fin L.numComponents ≃ Fin M.numComponents} (hM : D.IsSumLink L i j c d M e)
    (hS : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ S) (ha : D.a = L.curve i)
    (hva : D.va = L.framing i) (hb : D.b = L.curve j) (hvb : D.vb = L.framing j)
    (hc : IsBandCap c) (hc' : IsBandCap c') (hd : IsBandCap d) (hd' : IsBandCap d') :
    ∃ (M' : SpatialFramedLink) (e' : Fin L.numComponents ≃ Fin M'.numComponents),
      D.IsSumLink L i j c' d' M' e' ∧ M.IsIsotopicVia M' (e.symm.trans e') := by
  have hij : e i ≠ e j := e.injective.ne hM.ne
  have hrest : ∀ k, k ≠ e i → k ≠ e j → ∀ t, M.curve k t ∈ S := fun k hi hj t => by
    obtain ⟨k, rfl⟩ := e.surjective k
    have hki : k ≠ i := fun h => hi (congrArg e h)
    have hkj : k ≠ j := fun h => hj (congrArg e h)
    rw [hM.curve_of_ne k hki hkj]
    exact hS k hki hkj (mem_range_self t)
  have hw : D.width ∈ Ioc 0 D.width := right_mem_Ioc.2 D.width_pos
  have hfit : FitsAt M (e i) (D.sumCurve c' d') (D.sumFraming c' d') :=
    { smooth := D.contDiff_sumCurve hc' hd'
      periodic := D.periodic_sumCurve
      deriv_ne_zero := fun t => (D.linearIndependent_sum hc' hd' t).ne_zero 0
      eq_imp := D.sumCurve_eq_imp hc' hd'
      ne_curve := fun k hk s t h => by
        rcases eq_or_ne k (e j) with rfl | hkj
        · rw [hM.curve_over] at h
          exact D.sumCurve_ne_annulus hc' hd' hw s t h
        · exact D.sumCurve_notMem hc' hd' s (h ▸ hrest k hk hkj t)
      isFraming := ⟨D.contDiff_sumFraming hc' hd', D.periodic_sumFraming, fun t a h => by
        have := (LinearIndependent.pair_iff.1 (D.linearIndependent_sum hc' hd' t) a (-1)
          (by rw [h]; module)).2
        norm_num at this⟩ }
  have hM' : D.IsSumLink L i j c' d' (replace hfit) e :=
    { ne := hM.ne
      curve_sum := replace_curve_self hfit
      framing_sum := replace_framing_self hfit
      curve_over := (replace_curve_of_ne hfit hij.symm).trans hM.curve_over
      framing_over := (replace_framing_of_ne hfit hij.symm).trans hM.framing_over
      curve_of_ne := fun k hki hkj => (replace_curve_of_ne hfit (e.injective.ne hki)).trans
        (hM.curve_of_ne k hki hkj)
      framing_of_ne := fun k hki hkj => (replace_framing_of_ne hfit (e.injective.ne hki)).trans
        (hM.framing_of_ne k hki hkj) }
  obtain ⟨N₁, e₁, ψ₁, ho₁, hk₁, hψ₁⟩ := D.exists_bottomCapMove hc hc' hd M.toLink (k := e i)
    (k' := e j) hw hM.curve_sum hM.curve_over hrest
  obtain ⟨N₂, e₂, ψ₂, ho₂, hk₂, hψ₂⟩ := D.exists_topCapMove hc' hd hd' N₁ (k := e₁ (e i))
    (k' := e₁ (e j)) hw hk₁ ((ho₁ _ hij.symm).trans hM.curve_over)
    (fun k hi hj t => by
      obtain ⟨k, rfl⟩ := e₁.surjective k
      rw [ho₁ k fun h => hi (congrArg e₁ h)]
      exact hrest k (fun h => hi (congrArg e₁ h)) (fun h => hj (congrArg e₁ h)) t)
  refine ⟨replace hfit, e, hM', isIsotopicVia_of_framingNumber_eq _ (ψ₁.trans ψ₂) (fun _ => .id)
    (fun k t => ?_) fun k => ?_⟩
  · show ψ₂.toFun 1 (ψ₁.toFun 1 (M.curve k t)) = _
    rw [hψ₁, hψ₂]
    show _ = (replace hfit).curve (e (e.symm k)) t
    erw [e.apply_symm_apply]
    rcases eq_or_ne k (e i) with rfl | hk
    · rw [hk₂, replace_curve_self]
    · rw [ho₂ _ (e₁.injective.ne hk), ho₁ _ hk, replace_curve_of_ne hfit hk]
  · show (replace hfit).framingNumber (e (e.symm k)) = _
    erw [e.apply_symm_apply]
    obtain ⟨k, rfl⟩ := e.surjective k
    rcases eq_or_ne k i with rfl | hk
    · exact (hM'.framingNumber_eq hc' hd' ha hva hb hvb).trans
        (hM.framingNumber_eq hc hd ha hva hb hvb).symm
    · exact (hM'.framingNumber_eq_of_ne hb hvb hk).trans
        (hM.framingNumber_eq_of_ne hb hvb hk).symm

end SlideData

end Canon.Skein.Slide

end
