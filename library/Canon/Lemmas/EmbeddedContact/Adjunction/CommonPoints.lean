/-
Common points of two holomorphic curves in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.PositiveIntersections
import Canon.Lemmas.EmbeddedContact.Adjunction.SameImage
import Canon.Lemmas.EmbeddedContact.Index.Additive
import Canon.Lemmas.EmbeddedContact.Index.Pieces
import Canon.Lemmas.EmbeddedContact.Translation

/-!
# Common points of holomorphic curves

Two holomorphic curves with different images meet in isolated points, off the common critical points
of both, and each of these points counts at least once.  So the curves have at most as many common
points as their intersection number says.  A common point also remains when one of the curves is
translated a little.

## Main results

* `EmbeddedContact.Parametrisation.IsCurve.card_le`: the number of common points.
* `EmbeddedContact.Parametrisation.IsCurve.eventually_exists_map_eq_shift`: small translations.
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {u v : Parametrisation M} {z : u.Domain} {w : v.Domain}

namespace Parametrisation.IsCurve

/-- Common points of two curves with different images are isolated where the second one is
immersed. -/
theorem eventually_map_ne_map [T2Space M] (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hu : u.IsCurve α J) (hv : v.IsCurve α J) (hne : u.image ≠ v.image) (hz : z ∈ u.interior)
    (hw : w ∈ v.interior) (h : u.map z = v.map w) (hd : curveDeriv v w ≠ 0) :
    ∀ᶠ r in 𝓝[≠] (z, w), u.map r.1 ≠ v.map r.2 := by
  rcases hu.exists_factor hα hJ hv hz hw h hd with ⟨N, hN, N', hN', h1⟩ | ⟨ψ, hψ, hψz, h1⟩
  · obtain ⟨U, hU, hi⟩ := hv.exists_injOn hα hJ hw hd
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hN (inter_mem hN' hU))] with r hr hr' h2
    have h3 := h1 _ hr'.1 _ hr'.2.1 h2
    exact hr (Prod.ext h3 (hi hr'.2.2 (mem_of_mem_nhds hU) (by rw [← h2, h3, h])))
  · refine absurd (hu.image_eq_of_eventually hα hJ hv hz ?_) hne
    filter_upwards [h1, hψ.continuousAt.eventually_mem
      (hv.isOpen_interior.mem_nhds (hψz ▸ hw))] with y hy hy'
    exact ⟨ψ y, hy', hy.symm⟩

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu : u.IsCurve α J) (hv : v.IsCurve α J)
include hα hJ he hu hv

omit [CompactSpace M] he in
/-- **Positive local intersection numbers** of two curves with different images, one of which is
immersed. -/
theorem exists_hasIntersectionNumber_of_ne (hne : u.image ≠ v.image) (hz : z ∈ u.interior)
    (hw : w ∈ v.interior) (h : u.map z = v.map w)
    (hd : curveDeriv u z ≠ 0 ∨ curveDeriv v w ≠ 0) :
    (∀ᶠ r in 𝓝[≠] (z, w), u.map r.1 ≠ v.map r.2) ∧ ∃ n : ℤ, 1 ≤ n ∧ ∀ N ∈ 𝓝 (z, w), ∃ Ω ⊆ N,
      IsOpen Ω ∧ (z, w) ∈ Ω ∧ HasIntersectionNumber α Ω u.map v.map n := by
  rcases hd with hd | hd
  · have h1 := hv.eventually_map_ne_map hα hJ hu hne.symm hw hz h.symm hd
    have h2 : Tendsto Prod.swap (𝓝[≠] (z, w)) (𝓝[≠] (w, z)) :=
      continuous_swap.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun r hr h =>
        hr (Prod.swap_injective h)
    obtain ⟨n, hn, h3⟩ := hv.exists_hasIntersectionNumber hα hJ hu hw hz h.symm hd h1
    refine ⟨(h2.eventually h1).mono fun r hr h => hr h.symm, n, hn, fun N hN => ?_⟩
    obtain ⟨Ω, hΩN, hΩ, hΩz, h4⟩ := h3 (Prod.swap ⁻¹' N) (continuous_swap.continuousAt hN)
    exact ⟨Prod.swap ⁻¹' Ω, fun r hr => hΩN hr, hΩ.preimage continuous_swap, hΩz, h4.swap⟩
  · have h1 := hu.eventually_map_ne_map hα hJ hv hne hz hw h hd
    exact ⟨h1, hu.exists_hasIntersectionNumber hα hJ hv hz hw h hd h1⟩

/-- **Positivity of intersections**: the intersection number is at least the number of common
points. -/
theorem card_le (hne : u.image ≠ v.image) (hd : ∀ z ∈ u.interior, ∀ w ∈ v.interior,
      u.map z = v.map w → curveDeriv u z ≠ 0 ∨ curveDeriv v w ≠ 0)
    (hc : IsCompact {r ∈ u.interior ×ˢ v.interior | u.map r.1 = v.map r.2}) {n : ℤ}
    (hn : HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map v.map n)
    {S : Finset (u.Domain × v.Domain)}
    (hS : ∀ r ∈ S, r ∈ u.interior ×ˢ v.interior ∧ u.map r.1 = v.map r.2) : S.card ≤ n := by
  obtain ⟨-, hu2, -, hu3, hu4, -⟩ := id hu
  obtain ⟨-, hv2, -, hv3, hv4, -⟩ := id hv
  set K := {r ∈ u.interior ×ˢ v.interior | u.map r.1 = v.map r.2}
  have h1 := fun (r : u.Domain × v.Domain) (hr : r ∈ K) =>
    hu.exists_hasIntersectionNumber_of_ne hα hJ hv hne hr.1.1 hr.1.2 hr.2
      (hd _ hr.1.1 _ hr.1.2 hr.2)
  have hK : K.Finite := hc.finite (inter_self K ▸ isDiscrete_of_codiscreteWithin
    (mem_codiscreteWithin.2 fun r hr => disjoint_principal_right.2 (by
      filter_upwards [(h1 r hr).1] with y hy h using hy h.1.2)))
  choose! m hm h2 using fun r hr => (h1 r hr).2
  obtain ⟨N, hN, hNd⟩ := hK.t2_separation
  choose! Ω hΩN hΩ hΩr h3 using fun r hr => h2 r hr _ ((hN r).2.inter
    (hu.isOpen_interior.prod hv.isOpen_interior)|>.mem_nhds ⟨(hN r).1, hr.1⟩)
  have h4 := HasIntersectionNumber.biUnion (s := hK.toFinset) (Ω := Ω) (n := m)
    (fun r hr r' hr' h => (hNd (hK.mem_toFinset.1 hr) (hK.mem_toFinset.1 hr') h).mono
      ((hΩN r (hK.mem_toFinset.1 hr)).trans inter_subset_left)
      ((hΩN r' (hK.mem_toFinset.1 hr')).trans inter_subset_left))
    fun r hr => h3 r (hK.mem_toFinset.1 hr)
  have h5 := h4.mono (Ω' := u.interior ×ˢ v.interior) (iUnion₂_subset fun r hr =>
    (hΩN r (hK.mem_toFinset.1 hr)).trans inter_subset_right) fun r hr h =>
      mem_iUnion₂.2 ⟨r, hK.mem_toFinset.2 ⟨hr, h⟩, hΩr r ⟨hr, h⟩⟩
  rw [hn.unique hα he (hu.isOpen_interior.prod hv.isOpen_interior)
    ((hu4.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
      (hv4.continuousOn.comp continuousOn_snd fun r hr => hr.2)) h5]
  calc (S.card : ℤ) ≤ hK.toFinset.card := by
        exact_mod_cast Finset.card_le_card fun r hr => hK.mem_toFinset.2 (hS r hr)
    _ = ∑ r ∈ hK.toFinset, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun r hr => hm r (hK.mem_toFinset.1 hr)

omit hα hJ he [CompactSpace M] [T2Space M] in
/-- The translates of a curve are continuous in the amount of the translation. -/
theorem continuousAt_shift (hz : z ∈ u.interior) (hw : w ∈ v.interior) (c : ℝ) :
    ContinuousAt (fun q : ℝ × u.Domain × v.Domain => (u.map q.2.1, (v.shift q.1).map q.2.2))
      (c, z, w) := by
  have h1 : ContinuousAt (fun q : ℝ × u.Domain × v.Domain => u.map q.2.1) (c, z, w) :=
    (hu.continuousAt hz).comp (f := fun q : ℝ × u.Domain × v.Domain => q.2.1) (by fun_prop)
  have h2 : ContinuousAt (fun q : ℝ × u.Domain × v.Domain => v.map q.2.2) (c, z, w) :=
    (hv.continuousAt hw).comp (f := fun q : ℝ × u.Domain × v.Domain => q.2.2) (by fun_prop)
  exact h1.prodMk ((h2.fst.add continuousAt_fst).prodMk h2.snd)

omit hJ in
/-- **Common points persist** under small translations, if their local intersection number is not
zero. -/
theorem eventually_exists_map_eq_shift (hz : z ∈ u.interior) (hw : w ∈ v.interior)
    (hi : ∀ᶠ r in 𝓝[≠] (z, w), u.map r.1 ≠ v.map r.2) {n : ℤ} (hn : n ≠ 0)
    (h : ∀ N ∈ 𝓝 (z, w), ∃ Ω ⊆ N, IsOpen Ω ∧ (z, w) ∈ Ω ∧ HasIntersectionNumber α Ω u.map v.map n)
    {N : Set (u.Domain × v.Domain)} (hN : N ∈ 𝓝 (z, w)) :
    ∀ᶠ c : ℝ in 𝓝 0, ∃ r ∈ N, u.map r.1 = (v.shift c).map r.2 := by
  obtain ⟨hu1, hu2, -, hu3, hu4, -⟩ := id hu
  obtain ⟨hv1, hv2, -, hv3, hv4, -⟩ := id hv
  have hI := (hu.isOpen_interior.prod hv.isOpen_interior).mem_nhds (x := (z, w)) ⟨hz, hw⟩
  obtain ⟨C, hC, hCc, hCN⟩ := exists_mem_nhds_isCompact_mapsTo (f := id) (x := (z, w)) continuous_id
    (inter_mem (inter_mem hN hI) (eventually_nhdsWithin_iff.1 hi))
  obtain ⟨Ω, hΩC, hΩ, hΩz, h1⟩ := h _ (interior_mem_nhds.2 hC)
  have hCI : C ⊆ u.interior ×ˢ v.interior := fun r hr => (hCN hr).1.2
  have h2 : HasIntersectionNumber α (_root_.interior C) u.map v.map n := by
    refine h1.mono hΩC fun r hr h => by_contra fun h2 => ?_
    exact (hCN (interior_subset hr)).2 (fun h3 => h2 ((show r = (z, w) from h3) ▸ hΩz)) h
  have h3 : ∀ᶠ c : ℝ in 𝓝 0, ∀ r ∈ C \ Ω, u.map r.1 ≠ (v.shift c).map r.2 := by
    refine (hCc.diff hΩ).eventually_forall_of_forall_eventually fun r hr => ?_
    have h4 : u.map r.1 ≠ (v.shift 0).map r.2 := fun h5 => (hCN hr.1).2
      (fun h6 => hr.2 ((show r = (z, w) from h6) ▸ hΩz)) (by simpa [Parametrisation.shift] using h5)
    exact (hu.continuousAt_shift hv (hCI hr.1).1 (hCI hr.1).2 0).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds h4)
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with c hc
  by_contra! h5
  let H : ℝ → v.Domain → ℝ × M := fun t y => (v.shift (t * c)).map y
  have hvc : ContinuousOn (fun q : ℝ × v.Domain => v.map q.2) (Icc 0 1 ×ˢ v.interior) :=
    hv4.continuousOn.comp continuousOn_snd fun q hq => hq.2
  have hHc : ContinuousOn (fun q : ℝ × v.Domain => H q.1 q.2) (Icc 0 1 ×ˢ v.interior) :=
    (hvc.fst.add (by fun_prop)).prodMk hvc.snd
  have hGc : ContinuousOn (fun q : ℝ × u.Domain => u.map q.2) (Icc 0 1 ×ˢ u.interior) :=
    hu4.continuousOn.comp continuousOn_snd fun q hq => hq.2
  have h6 : HasIntersectionNumber α (_root_.interior C) u.map (H 1) n := by
    refine HasIntersectionNumber.of_homotopy (G := fun _ => u.map) _root_.isOpen_interior
      (interior_subset.trans hCI) hGc hHc (isCompact_common (G := fun _ => u.map) hGc hHc hCc hCI
        fun t ht r hr h6 => ?_)
      (h2.congr (fun _ _ => rfl) fun r _ => by simp [H, Parametrisation.shift])
    by_contra h7
    refine h4 (t * c) ?_ r ⟨hr, fun h8 => h7 (hΩC h8)⟩ h6
    rw [mem_ball_zero_iff] at hc ⊢
    rw [norm_mul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg c) ht.2).trans_lt hc
  have h7 : H 1 = (v.shift c).map := funext fun y => by simp [H, Parametrisation.shift]
  refine hn (h6.unique hα he _root_.isOpen_interior ?_
    (hasIntersectionNumber_zero fun r hr h8 => ?_))
  · exact (hu4.continuousOn.comp continuousOn_fst fun r hr => (hCI (interior_subset hr)).1).prodMk
      ((hHc.comp (f := fun r : u.Domain × v.Domain => ((1 : ℝ), r.2)) (by fun_prop)
        fun r hr => ⟨right_mem_Icc.2 zero_le_one, (hCI (interior_subset hr)).2⟩))
  · exact h5 r (hCN (interior_subset hr)).1.1 (h8.trans (congrFun h7 r.2))

end Parametrisation.IsCurve

end EmbeddedContact
