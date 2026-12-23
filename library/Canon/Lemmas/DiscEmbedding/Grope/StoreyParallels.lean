/-
Imaginary pushes off sets with real fibre coordinates.
-/
import Canon.Lemmas.DiscEmbedding.Grope.PushedRim
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar

/-!
# Pushes off sets in real fibres

A disc pushed a little in the imaginary fibre direction leaves a closed set which meets it only
in its boundary, in real fibre coordinates; so does a pushed punctured torus when the set meets it
only in sockets, and then the set has real fibre coordinates along both sockets.

## Main results

* `DiscEmbedding.PlumbedDiscs.eventually_pushed_disc_notMem`: pushed discs.
* `DiscEmbedding.TubedDiscs.eventually_pushed_punctured_notMem`: pushed punctured tori.
* `DiscEmbedding.TubedDiscs.meetsInRealFibres_socket_of_torus`: the sockets.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A disc pushed in the imaginary fibre direction leaves a closed set which meets it in its
boundary only and has real fibre coordinates there. -/
theorem PlumbedDiscs.eventually_pushed_disc_notMem {ι : Type*} (D : PlumbedDiscs J M ι) {i : ι}
    {C : ℂ × ℂ → M} (hcol : D.HasCollar i C) {K : Set ℂ} (hK : IsCompact K)
    (hK1 : K ⊆ closedBall 0 1) {Z : Set M} (hZ : IsClosed Z)
    (hmeet : ∀ x ∈ K, D.toFun i (x, 0) ∈ Z → ‖x‖ = 1) (hC : MeetsInRealFibres C Z) :
    ∀ᶠ η : ℝ in 𝓝[≠] 0, ∀ x ∈ K, D.toFun i (x, (η : ℂ) * I) ∉ Z := by
  obtain ⟨δ, hδ, hC⟩ := hC
  obtain ⟨δ', hδ', hcol⟩ := hcol
  set U : Set (ℂ × ℂ) := ball 0 2 ×ˢ ball 0 D.radius
  suffices h : ∀ᶠ η : ℝ in 𝓝 0, ∀ x ∈ K, η ≠ 0 → D.toFun i (x, (η : ℂ) * I) ∉ Z by
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds h] with η hη h x hx
    exact h x hx hη
  refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
  by_cases hxZ : D.toFun i (x, 0) ∈ Z
  · have hx1 := hmeet x hx hxZ
    have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 ((0 : ℝ), x),
        |q.1| < δ' ∧ |1 - ‖q.2‖| < δ' ∧ |q.1| + |1 - ‖q.2‖| < δ := by
      have h1 : Tendsto (fun q : ℝ × ℂ => |q.1|) (𝓝 ((0 : ℝ), x)) (𝓝 0) :=
        (by fun_prop : Continuous fun q : ℝ × ℂ => |q.1|).tendsto' _ _ (by simp)
      have h2 : Tendsto (fun q : ℝ × ℂ => |1 - ‖q.2‖|) (𝓝 ((0 : ℝ), x)) (𝓝 0) :=
        (by fun_prop : Continuous fun q : ℝ × ℂ => |1 - ‖q.2‖|).tendsto' _ _ (by simp [hx1])
      exact (h1.eventually (gt_mem_nhds hδ')).and ((h2.eventually (gt_mem_nhds hδ')).and
        ((by simpa using h1.add h2 : Tendsto (fun q : ℝ × ℂ => |q.1| + |1 - ‖q.2‖|)
          (𝓝 ((0 : ℝ), x)) (𝓝 0)).eventually (gt_mem_nhds hδ)))
    filter_upwards [hev] with q ⟨h1, h2, h3⟩ hq hmem
    have e := hcol (q.2.arg / (2 * Real.pi)) (1 - ‖q.2‖) ((q.1 : ℂ) * I) h2
      (by simpa using h1)
    rw [sub_sub_cancel, mul_div_cancel₀ _ Real.two_pi_pos.ne', norm_mul_exp_arg_mul_I] at e
    rw [e] at hmem
    have hz : |(⟨q.2.arg / (2 * Real.pi), ((q.1 : ℂ) * I).re⟩ : ℂ).im| < δ := by simpa using hδ
    have hw : ‖(⟨1 - ‖q.2‖, ((q.1 : ℂ) * I).im⟩ : ℂ)‖ < δ := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp
      linarith
    exact hq (by simpa using hC _ _ hz hw hmem)
  · have hmem : (x, ((0 : ℝ) : ℂ) * I) ∈ U :=
      ⟨closedBall_subset_ball one_lt_two (hK1 hx), by simpa using D.radius_pos⟩
    have hg : ContinuousAt (D.toFun i) (x, ((0 : ℝ) : ℂ) * I) :=
      (D.contMDiffOn i).continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)
    have hc : ContinuousAt (fun q : ℝ × ℂ => D.toFun i (q.2, (q.1 : ℂ) * I)) (0, x) :=
      hg.comp_of_eq (f := fun q : ℝ × ℂ => (q.2, (q.1 : ℂ) * I)) (by fun_prop) rfl
    exact (hc.eventually_mem (hZ.isOpen_compl.mem_nhds (by simpa using hxZ))).mono fun q hq _ => hq

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

/-- Near a point of a torus a closed set which meets the torus there only in sockets, in real
fibre coordinates, has real fibre coordinates. -/
theorem eventually_torus_im_eq_zero (pq : {pq // pq ∈ T.pairs}) {Z : Set M} (hZ : IsClosed Z)
    {z₀ : ℂ} (h : T.torus pq.1 (z₀, 0) ∈ Z → ∃ s,
      T.torus pq.1 (z₀, 0) ∈ (range fun x : ℝ => T.socket s pq ((x : ℂ), 0)) ∧
        MeetsInRealFibres (T.socket s pq) Z) :
    ∀ᶠ q in 𝓝 (z₀, (0 : ℂ)), T.torus pq.1 q ∈ Z → q.2.im = 0 := by
  have hR := T.isTube_torus _ pq.2
  by_cases hmem : T.torus pq.1 (z₀, 0) ∈ Z
  · obtain ⟨s, ⟨x, hx⟩, δ, hδ, hs⟩ := h hmem
    simp only [T.socket_core_apply] at hx
    set l := z₀ - ((1 + I) / 2 + (if s then 1 else I) * (x : ℂ)) with hl
    have hlat : l ∈ gaussLattice := ((hR.eq_iff _ _).1 hx).2
    have ht : Tendsto (fun q : ℂ × ℂ => q.1 - l) (𝓝 (z₀, (0 : ℂ)))
        (𝓝 ((1 + I) / 2 + (if s then 1 else I) * (x : ℂ))) :=
      (by fun_prop : Continuous fun q : ℂ × ℂ => q.1 - l).tendsto' _ _ (by simp [hl])
    filter_upwards [ht.eventually (T.exists_socket_eq s pq x hδ),
      ((by fun_prop : Continuous fun q : ℂ × ℂ => ‖q.2‖).tendsto' (z₀, (0 : ℂ)) 0
        (by simp)).eventually (gt_mem_nhds hδ)] with q hq hn hqZ
    obtain ⟨z', hz', he⟩ := hq q.2
    rw [← hR.apply_add hlat (q.1 - l) q.2, sub_add_cancel] at he
    have := hs z' _ hz' (by cases s <;> simpa using hn) (he ▸ hqZ)
    cases s <;> simpa using this
  · exact (hR.contMDiff.continuous.continuousAt.eventually_mem (hZ.isOpen_compl.mem_nhds hmem)).mono
      fun q hq hq' => absurd hq' hq

/-- A closed set which meets a torus only in sockets, in real fibre coordinates, has real fibre
coordinates along either socket. -/
theorem meetsInRealFibres_socket_of_torus (s : Bool) (pq : {pq // pq ∈ T.pairs}) {Z : Set M}
    (hZ : IsClosed Z) (h : ∀ z ∈ puncturedPlane T.tubeRadius, T.torus pq.1 (z, 0) ∈ Z → ∃ s',
      T.torus pq.1 (z, 0) ∈ (range fun x : ℝ => T.socket s' pq ((x : ℂ), 0)) ∧
        MeetsInRealFibres (T.socket s' pq) Z) :
    MeetsInRealFibres (T.socket s pq) Z := by
  refine (T.isTube_socket s pq).exists_forall_of_eventually
    (Q := fun y _ w => y ∈ Z → w.im = 0) fun t => ?_
  set φ : ℂ × ℂ → ℂ × ℂ := fun p => ((1 + I) / 2 + (if s then 1 else I) *
    (p.1.re + OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) p.1.im * I),
      (if s then 1 else -1) * p.2)
  have hφ : ∀ p, T.socket s pq p = T.torus pq.1 (φ p) := fun p => rfl
  have hφc : Continuous φ := by
    have := (OpenPartialHomeomorph.contDiff_univBall (n := 0) (c := (0 : ℝ))
      (r := 1 / 4)).continuous
    fun_prop
  obtain ⟨z₀, hz₀, hze⟩ := (T.core_socket_subset s pq ⟨t, rfl⟩).1
  have hev := T.eventually_torus_im_eq_zero pq hZ (z₀ := (φ ((t : ℂ), 0)).1) fun hm => by
    have e : T.torus pq.1 ((φ ((t : ℂ), 0)).1, 0) = T.torus pq.1 (z₀, 0) := by
      rw [show T.torus pq.1 (z₀, 0) = T.socket s pq ((t : ℂ), 0) from hze, hφ]
      simp [φ]
    rw [e] at hm ⊢
    exact h z₀ hz₀ hm
  have hval : ((φ ((t : ℂ), 0)).1, (0 : ℂ)) = φ ((t : ℂ), 0) := by simp [φ]
  rw [hval] at hev
  exact (hφc.continuousAt.eventually hev).mono fun p hp hm => by
    cases s <;> simpa [φ] using hp (by rwa [← hφ])

/-- A pushed punctured torus leaves a closed set which meets it only in sockets, in real fibre
coordinates. -/
theorem eventually_pushed_punctured_notMem (pq : {pq // pq ∈ T.pairs}) {Z : Set M}
    (hZ : IsClosed Z) (h : ∀ z ∈ puncturedPlane T.tubeRadius, T.torus pq.1 (z, 0) ∈ Z → ∃ s,
      T.torus pq.1 (z, 0) ∈ (range fun x : ℝ => T.socket s pq ((x : ℂ), 0)) ∧
        MeetsInRealFibres (T.socket s pq) Z) :
    ∀ᶠ η : ℝ in 𝓝[≠] 0, ∀ z ∈ puncturedPlane T.tubeRadius,
      T.torus pq.1 (z, (η : ℂ) * I) ∉ Z := by
  have key : ∀ᶠ η : ℝ in 𝓝 0, ∀ z ∈ T.squareAbout 0, η ≠ 0 →
      T.torus pq.1 (z, (η : ℂ) * I) ∉ Z := by
    refine (T.isCompact_squareAbout 0).eventually_forall_of_forall_eventually fun z hz => ?_
    have ht : Tendsto (fun q : ℝ × ℂ => (q.2, (q.1 : ℂ) * I)) (𝓝 ((0 : ℝ), z))
        (𝓝 (z, (0 : ℂ))) :=
      (by fun_prop : Continuous fun q : ℝ × ℂ => (q.2, (q.1 : ℂ) * I)).tendsto' _ _ (by simp)
    exact (ht.eventually (T.eventually_torus_im_eq_zero pq hZ (h z hz.1))).mono
      fun q hq hη hm => hη (by simpa using hq hm)
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds key] with η hη hkey z hz
  obtain ⟨z', hz', he'⟩ : T.torus pq.1 (z, 0) ∈ (fun z => T.torus pq.1 (z, 0)) '' T.squareAbout 0 :=
    (T.punctured_eq pq.2 0).subset ⟨z, hz, rfl⟩
  have hper : T.torus pq.1 (z, (η : ℂ) * I) = T.torus pq.1 (z', (η : ℂ) * I) :=
    ((T.isTube_torus _ pq.2).eq_iff _ _).2 ⟨rfl,
      (((T.isTube_torus _ pq.2).eq_iff _ _).1 he'.symm).2⟩
  rw [hper]
  exact hkey z' hz' hη

end TubedDiscs

end DiscEmbedding
