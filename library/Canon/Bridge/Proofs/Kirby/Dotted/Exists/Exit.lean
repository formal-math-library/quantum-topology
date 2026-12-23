/-
The time at which an orbit leaves a hollow ball of a low region.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Position
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SmoothRoot

/-!
# Leaving the hollow ball of a low region

A low region squeezed by `(z, w) ↦ (η z, w)` is a low region.  An orbit that reaches the level
leaves the hollow ball once, at a time that depends continuously on the point, and smoothly where
the orbit leaves through the sphere off the holes.

## Main definitions

* `Kirby.exitTime`.

## Main results

* `Kirby.IsLowRegion.exists_squeezed`, `Kirby.IsLowRegion.exit_spec`,
  `Kirby.IsLowRegion.contMDiffAt_exitTime`.
-/

open Set Filter Metric Topology Function Canon
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The linear map `(z, w) ↦ (η z, w)`. -/
def squeezeMap (η : ℝ) : E4 →ₗ[ℝ] E4 := Matrix.toEuclideanLin (Matrix.diagonal ![η, η, 1, 1])

/-- The squeeze scales the first two coordinates. -/
theorem squeezeMap_apply (η : ℝ) (p : E4) (i : Fin 4) :
    squeezeMap η p i = ![η, η, 1, 1] i * p i := by
  simp [squeezeMap, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

/-- The determinant of the squeeze. -/
theorem det_squeezeMap (η : ℝ) : LinearMap.det (squeezeMap η) = η ^ 2 := by
  rw [squeezeMap, Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
    Matrix.det_diagonal,
    Fin.prod_univ_four]
  simp [sq]

/-- The squeeze keeps the second coordinate. -/
theorem secondCoord_squeezeMap (η : ℝ) (p : E4) : secondCoord (squeezeMap η p) = secondCoord p := by
  apply Complex.ext <;> simp [secondCoord, squeezeMap_apply]

/-- Stretching undoes squeezing in the stretched square. -/
theorem stretchSq_squeezeMap {η η' : ℝ} (hη : η ≠ 0) (p : E4) :
    stretchSq (η' * η) (squeezeMap η p) = stretchSq η' p := by
  rw [stretchSq, stretchSq, secondCoord_squeezeMap, squeezeMap_apply, squeezeMap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (η * p 0) ^ 2 + (η * p 1) ^ 2 = η ^ 2 * (p 0 ^ 2 + p 1 ^ 2) by ring, mul_pow,
    mul_comm (η' ^ 2),
    mul_div_mul_left _ _ (pow_ne_zero 2 hη)]

/-- The stretched square is smooth. -/
theorem contDiff_stretchSq (η : ℝ) : ContDiff ℝ ∞ (stretchSq η) := by
  have h : ∀ i, ContDiff ℝ ∞ fun p : E4 => p i := fun i => contDiff_piLp_apply 2
  have he : stretchSq η = fun p : E4 =>
      (p 0 ^ 2 + p 1 ^ 2) / η ^ 2 + (p 2 ^ 2 + p 3 ^ 2) := funext fun p => by
    rw [stretchSq, Complex.sq_norm, Complex.normSq_apply, secondCoord]
    ring
  rw [he]
  exact (((h 0).pow 2).add ((h 1).pow 2)).div_const _ |>.add (((h 2).pow 2).add ((h 3).pow 2))

/-- The time at which the orbit of a point leaves a set for the last time. -/
def exitTime {W : Type*} (φ : ℝ → W → W) (P : Set W) (x : W) : ℝ := sSup {t | φ t x ∈ P}

namespace IsLowRegion

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : Manifold.Orientation (𝓡 4) W} {f : W → ℝ} {φ : ℝ → W → W} {a b : ℝ} {X : W → E4}
  {k : ℕ} {c : Fin k → ℂ} {ε η : ℝ} {Φ : E4 → W} {U : Set E4} {p : E4} {x : W}
  (hR : IsLowRegion o f φ a c ε Φ U)

include hR

/-- The inverse is the local inverse at each image. -/
theorem contMDiffAt_invFunOn (hp : p ∈ U) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ (invFunOn Φ U) (Φ p) := by
  obtain ⟨L, hL, he⟩ := hR.localDiffeo p hp
  have ht : Φ p ∈ L.target := he hL ▸ L.map_source hL
  have hs : L.symm (Φ p) = p := by rw [he hL]; exact L.left_inv hL
  refine (L.symm.contMDiffOn.contMDiffAt (L.open_target.mem_nhds ht)).congr_of_eventuallyEq ?_
  have hU : ∀ᶠ y in 𝓝 (Φ p), L.symm y ∈ U := by
    have hc : ContinuousAt L.symm (Φ p) :=
      L.symm.contMDiffOn.continuousOn.continuousAt (L.open_target.mem_nhds ht)
    exact hc.preimage_mem_nhds (by rw [hs]; exact hR.isOpen.mem_nhds hp)
  filter_upwards [hU, L.open_target.mem_nhds ht] with y hy hyt
  have hey : Φ (L.symm y) = y := (he (L.map_target hyt)).trans (L.right_inv hyt)
  calc invFunOn Φ U y = invFunOn Φ U (Φ (L.symm y)) := by rw [hey]
    _ = L.symm y := hR.injOn.leftInvOn_invFunOn hy

/-- A squeezed low region is a low region. -/
theorem exists_squeezed (hc : Continuous fun q : ℝ × W => φ q.1 q.2) (h0 : ∀ x, φ 0 x = x)
    (hη : η ∈ Ioc (0 : ℝ) 1) : ∃ (Ψ : E4 → W) (V : Set E4), IsLowRegion o f φ a c ε Ψ V ∧
      ∀ p, Ψ p = Φ (squeezeMap η p) := by
  have hinj : Injective (squeezeMap η) := fun p q e => by
    ext i
    have := congrArg (fun r : E4 => r i) e
    simp only [squeezeMap_apply] at this
    fin_cases i <;> simpa [hη.1.ne'] using this
  set e := (LinearEquiv.ofInjectiveEndo (squeezeMap η) hinj).toContinuousLinearEquiv
  have he : ∀ p, e p = squeezeMap η p := fun p => rfl
  have hmem : ∀ η' ∈ Ioc (0 : ℝ) 1, η' * η ∈ Ioc (0 : ℝ) 1 ∧ ∀ p,
      (p ∈ squeezedHollow c ε η' ↔ e p ∈ squeezedHollow c ε (η' * η)) ∧
        (p ∈ openSqueezedHollow c ε η' ↔ e p ∈ openSqueezedHollow c ε (η' * η)) := fun η' hη' =>
    ⟨⟨mul_pos hη'.1 hη.1, (mul_le_of_le_one_right hη'.1.le hη.2).trans hη'.2⟩, fun p => by
      simp [squeezedHollow, openSqueezedHollow, he, secondCoord_squeezeMap,
        stretchSq_squeezeMap hη.1.ne']⟩
  refine ⟨Φ ∘ e, e ⁻¹' U, ?_, fun p => rfl⟩
  have hU : ∀ η' ∈ Ioc (0 : ℝ) 1, ∀ p ∈ squeezedHollow c ε η', e p ∈ U := fun η' hη' p hp =>
    hR.squeezed_subset (hmem η' hη').1 (((hmem η' hη').2 p).1.1 hp)
  have hinv : ∀ p, e p ∈ U → ∀ᶠ t in 𝓝 (0 : ℝ),
      invFunOn (Φ ∘ e) (e ⁻¹' U) (φ t (Φ (e p))) = e.symm (invFunOn Φ U (φ t (Φ (e p)))) := by
    intro p hp
    obtain ⟨L, hL, hLe⟩ := hR.localDiffeo _ hp
    have hflow : Tendsto (fun t : ℝ => φ t (Φ (e p))) (𝓝 0) (𝓝 (Φ (e p))) := by
      simpa [h0] using (show Continuous fun t : ℝ => φ t (Φ (e p)) from
        hc.comp (continuous_id.prodMk continuous_const)).tendsto 0
    refine (hflow.eventually ((L.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (L.open_source.inter hR.isOpen) inter_subset_left).mem_nhds
        ⟨e p, ⟨hL, hp⟩, (hLe hL).symm⟩)).mono ?_
    rintro t ⟨y, hy, hye⟩
    have hyt : Φ y = φ t (Φ (e p)) := (hLe hy.1).trans hye
    rw [← hyt, hR.injOn.leftInvOn_invFunOn hy.2]
    have hy' : e.symm y ∈ e ⁻¹' U := by simpa using hy.2
    calc invFunOn (Φ ∘ e) (e ⁻¹' U) (Φ y)
        = invFunOn (Φ ∘ e) (e ⁻¹' U) ((Φ ∘ e) (e.symm y)) := by simp
      _ = e.symm y :=
        (hR.injOn.comp e.injective.injOn (mapsTo_preimage _ _)).leftInvOn_invFunOn hy'
  have hed : ∀ p, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ e p := fun p =>
    e.toDiffeomorph.isLocalDiffeomorph p
  exact
    { config := hR.config
      injective := hR.injective
      isOpen := hR.isOpen.preimage e.continuous
      hollow_subset := fun p hp => hU 1 ⟨one_pos, le_rfl⟩ p hp
      injOn := hR.injOn.comp e.injective.injOn (mapsTo_preimage _ _)
      localDiffeo := fun p hp => (hed p).comp (K := 𝓡 4) (P := W) (g := Φ)
        (hg := hR.localDiffeo _ hp)
      oriented := fun p hp => by
        refine Manifold.Orientation.PreservesAt.comp (hR.oriented _ hp)
          (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
          ((hR.localDiffeo _ hp).contMDiffAt.mdifferentiableAt (by simp))
          ((hed p).contMDiffAt.mdifferentiableAt (by simp))
        rw [e.fderiv]
        show 0 < LinearMap.det (squeezeMap η)
        rw [det_squeezeMap]
        exact pow_pos hη.1 2
      below := fun p hp => hR.below _ hp
      outward := fun η' hη' p hp hp1 => by
        obtain ⟨d, hd, hder⟩ := hR.outward _ (hmem η' hη').1 (e p)
          (((hmem η' hη').2 p).1.1 hp) (by rw [he, stretchSq_squeezeMap hη.1.ne', hp1])
        refine ⟨d, hd, hder.congr_of_eventuallyEq ((hinv p (hU η' hη' p hp)).mono fun t ht => ?_)⟩
        simp only [comp_apply, ht]
        rw [← stretchSq_squeezeMap hη.1.ne', ← he, e.apply_symm_apply]
      inward := fun p hp i hpi => by
        obtain ⟨d, hd, hder⟩ := hR.inward (e p) (squeezedHollow_mono hη.1 hη.2
          (by simpa using ((hmem 1 ⟨one_pos, le_rfl⟩).2 p).1.1 hp)) i
            (by rw [he, secondCoord_squeezeMap, hpi])
        refine ⟨d, hd, hder.congr_of_eventuallyEq
          ((hinv p (hU 1 ⟨one_pos, le_rfl⟩ p hp)).mono fun t ht => ?_)⟩
        simp only [comp_apply, ht]
        rw [← secondCoord_squeezeMap η, ← he, e.apply_symm_apply]
      backward := fun η' hη' x hx => by
        obtain ⟨t, ht, y, hy, hyt⟩ := hR.backward _ (hmem η' hη').1 x hx
        exact ⟨t, ht, e.symm y, ((hmem η' hη').2 _).2.2 (by simpa using hy), by simpa using hyt⟩ }

variable [T2Space W] (h : IsHandleOrder f X φ a b)

include h

/-- An orbit that reaches the level is in the hollow ball up to the exit time and in the open one
before it. -/
theorem exit_spec (hx : x ∈ levelReach f φ a) (t : ℝ) :
    (φ t x ∈ Φ '' squeezedHollow c ε 1 ↔ t ≤ exitTime φ (Φ '' squeezedHollow c ε 1) x) ∧
      (φ t x ∈ Φ '' openSqueezedHollow c ε 1 ↔ t < exitTime φ (Φ '' squeezedHollow c ε 1) x) := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  obtain ⟨s, hs⟩ := hx
  set S := {t | φ t x ∈ Φ '' squeezedHollow c ε 1}
  have hbdd : BddAbove S := by
    refine ⟨s, fun t ht => le_of_not_gt fun hlt => ?_⟩
    obtain ⟨p, hp, hpe⟩ := ht
    have := h.isGradientLike.monotone_height h.isFlow h.isMorse.1 x hlt.le
    simp only [hs, ← hpe] at this
    exact (hR.below p (hR.hollow_subset hp)).not_ge this
  have hne : S.Nonempty := by
    obtain ⟨u, -, p, hp, hpe⟩ := hR.backward 1 h1 (φ s x) hs.le
    exact ⟨u + s, p, openSqueezedHollow_subset hp, by rw [h.isFlow.map_add, hpe]⟩
  have hclosed : IsClosed S := (hR.isCompact_image h1).isClosed.preimage
    (h.isFlow.continuous.comp (continuous_id.prodMk continuous_const))
  have hT : φ (sSup S) x ∈ Φ '' squeezedHollow c ε 1 := hclosed.csSup_mem hne hbdd
  have hlt : ∀ t < sSup S, φ t x ∈ Φ '' openSqueezedHollow c ε 1 := fun t ht => by
    have := hR.flow_mem_open h.isFlow.continuous h.isFlow.map_zero h.isFlow.map_add h1 hT
      (sub_neg.2 ht)
    rwa [← h.isFlow.map_add, sub_add_cancel] at this
  show (t ∈ S ↔ t ≤ sSup S) ∧ (_ ↔ t < sSup S)
  refine ⟨⟨fun ht => le_csSup hbdd ht, fun ht => ?_⟩, fun ht => ?_, hlt t⟩
  · rcases ht.lt_or_eq with h' | h'
    · exact image_mono openSqueezedHollow_subset (hlt t h')
    · exact h' ▸ hT
  · refine (le_csSup hbdd (image_mono openSqueezedHollow_subset ht)).lt_of_ne fun he => ?_
    have hev : ∀ᶠ u in 𝓝[>] t, φ u x ∈ Φ '' openSqueezedHollow c ε 1 :=
      nhdsWithin_le_nhds ((h.isFlow.continuous.comp
        (continuous_id.prodMk (continuous_const (y := x)))).tendsto t
          ((hR.isOpen_image_open h1).mem_nhds ht))
    obtain ⟨u, hu, htu⟩ := (hev.and self_mem_nhdsWithin).exists
    exact (lt_of_le_of_lt (le_csSup hbdd (image_mono openSqueezedHollow_subset hu))
      (he ▸ htu : sSup S < u)).false

/-- The orbit leaves the hollow ball at a point of its boundary. -/
theorem exists_exit (hx : x ∈ levelReach f φ a) : ∃ p ∈ squeezedHollow c ε 1,
    p ∉ openSqueezedHollow c ε 1 ∧ Φ p = φ (exitTime φ (Φ '' squeezedHollow c ε 1) x) x := by
  obtain ⟨p, hp, hpe⟩ := (hR.exit_spec h hx _).1.2 le_rfl
  exact ⟨p, hp, fun ho => ((hR.exit_spec h hx _).2.1 ⟨p, ho, hpe⟩).false, hpe⟩

/-- The exit time along an orbit. -/
theorem exitTime_flow (hx : x ∈ levelReach f φ a) (s : ℝ) :
    exitTime φ (Φ '' squeezedHollow c ε 1) (φ s x) =
      exitTime φ (Φ '' squeezedHollow c ε 1) x - s := by
  have hy := (h.isFlow.flow_mem_levelReach_iff (f := f) (c := a) s).2 hx
  have key : ∀ t, t ≤ exitTime φ (Φ '' squeezedHollow c ε 1) (φ s x) ↔
      t ≤ exitTime φ (Φ '' squeezedHollow c ε 1) x - s := fun t => by
    rw [← (hR.exit_spec h hy t).1, ← h.isFlow.map_add, (hR.exit_spec h hx _).1]
    exact le_sub_iff_add_le.symm
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

/-- The exit time is continuous on the orbits that reach the level. -/
theorem continuousAt_exitTime (hx : x ∈ levelReach f φ a) :
    ContinuousAt (exitTime φ (Φ '' squeezedHollow c ε 1)) x := by
  have hne : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ a := fun p hp => h.ne_low hp
  have hreach : ∀ᶠ y in 𝓝 x, y ∈ levelReach f φ a :=
    (h.isGradientLike.isOpen_levelReach h.isFlow h.isMorse.1 hne).mem_nhds hx
  have hflow : ∀ t, Continuous fun y => φ t y := fun t =>
    h.isFlow.continuous.comp (continuous_const.prodMk continuous_id)
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [hreach, (hflow t).tendsto x ((hR.isOpen_image_open ⟨one_pos, le_rfl⟩).mem_nhds
      ((hR.exit_spec h hx t).2.2 ht))] with y hy hyt
    exact (hR.exit_spec h hy t).2.1 hyt
  · filter_upwards [hreach, (hflow t).tendsto x
      ((hR.isCompact_image ⟨one_pos, le_rfl⟩).isClosed.isOpen_compl.mem_nhds
        fun hm => ((hR.exit_spec h hx t).1.1 hm).not_gt ht)] with y hy hyt
    exact lt_of_not_ge fun hle => hyt ((hR.exit_spec h hy t).1.2 hle)

/-- Where an orbit leaves through the sphere off the holes, the exit time is smooth. -/
theorem contMDiffAt_exitTime (hx : x ∈ levelReach f φ a) (hp : p ∈ squeezedHollow c ε 1)
    (hpe : Φ p = φ (exitTime φ (Φ '' squeezedHollow c ε 1) x) x)
    (hoff : ∀ i, ε < ‖secondCoord p - c i‖) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (exitTime φ (Φ '' squeezedHollow c ε 1)) x := by
  set T := exitTime φ (Φ '' squeezedHollow c ε 1)
  have hne : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ≠ a := fun q hq => h.ne_low hq
  have hpU := hR.hollow_subset hp
  have hp1 : stretchSq 1 p = 1 := hp.1.eq_of_not_lt fun hlt =>
    ((hR.exit_spec h hx _).2.1 ⟨p, ⟨hlt, hoff⟩, hpe⟩).false
  obtain ⟨d, hd, hder⟩ := hR.outward 1 ⟨one_pos, le_rfl⟩ p hp hp1
  refine Manifold.contMDiffAt_root (F := fun t y => stretchSq 1 (invFunOn Φ U (φ t y)) - 1)
    (d := d) ?_ ?_ hd.ne' (hR.continuousAt_exitTime h hx) ?_
  · have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, E4) ∞
        (fun q : ℝ × W => invFunOn Φ U (φ q.1 q.2)) (T x, x) :=
      ContMDiffAt.comp (g := invFunOn Φ U) (f := fun q : ℝ × W => φ q.1 q.2) (T x, x)
        (show ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ (invFunOn Φ U) (φ (T x) x) from
          hpe ▸ hR.contMDiffAt_invFunOn hpU) h.isFlow.contMDiff.contMDiffAt
    exact ((contDiff_stretchSq 1).sub contDiff_const).contMDiff.contMDiffAt.comp (T x, x) h1
  · have e : (fun t => stretchSq 1 (invFunOn Φ U (φ t x)) - 1) =
        fun t => stretchSq 1 (invFunOn Φ U (φ (t - T x) (Φ p))) - 1 := funext fun t => by
      rw [hpe, ← h.isFlow.map_add, sub_add_cancel]
    rw [e]
    simpa using ((show HasDerivAt _ d (T x - T x) from (sub_self (T x)).symm ▸ hder).comp_sub_const
      (T x) (T x)).sub_const 1
  · have hlim : Tendsto (fun y => invFunOn Φ U (φ (T y) y)) (𝓝 x) (𝓝 p) :=
      (hR.tendsto_invFunOn hpU).comp (hpe ▸ (h.isFlow.continuous.tendsto (T x, x)).comp
        ((hR.continuousAt_exitTime h hx).prodMk_nhds tendsto_id))
    filter_upwards [(h.isGradientLike.isOpen_levelReach h.isFlow h.isMorse.1 hne).mem_nhds hx,
      eventually_all.2 fun i => (((continuous_secondCoord.sub continuous_const).norm.tendsto p).comp
        hlim).eventually (eventually_gt_nhds (hoff i))] with y hy hyoff
    obtain ⟨q, hq, hqo, hqe⟩ := hR.exists_exit h hy
    have hqp : invFunOn Φ U (φ (T y) y) = q := by
      rw [← hqe]
      exact hR.injOn.leftInvOn_invFunOn (hR.hollow_subset hq)
    simp only [comp_apply, hqp] at hyoff ⊢
    exact sub_eq_zero.2 (hq.1.eq_of_not_lt fun hlt => hqo ⟨hlt, hyoff⟩)

end IsLowRegion

end Kirby

end
