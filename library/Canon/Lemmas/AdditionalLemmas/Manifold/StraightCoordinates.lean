import Canon.Lemmas.AdditionalLemmas.Manifold.CoordinateChart
import Canon.Lemmas.Manifold.InteriorFlatChart

/-!
# Functions that cut out a submanifold

Let a subset of a manifold with boundary be given in a chart by the vanishing of some coordinates.
If the same components of a local diffeomorphism vanish on the subset, they vanish nowhere else.

## Main results

* `AdditionalLemmas.eventually_mem_of_forall_eq_zero`: the general fact.
* `AdditionalLemmas.eventually_mem_of_straight`: a surface in a four-manifold and a curve on it.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

section General

variable {n : ℕ}

/-- The projection that keeps the coordinates with indices in `s`. -/
def keep (s : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ s, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i 1)

/-- Its coordinates. -/
theorem keep_apply (s : Finset (Fin n)) (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    keep s q i = if i ∈ s then q i else 0 := by
  simp [keep, Pi.single_apply]

/-- The points that it fixes. -/
theorem keep_eq_self_iff {s : Finset (Fin n)} {q : EuclideanSpace ℝ (Fin n)} :
    keep s q = q ↔ ∀ i ∉ s, q i = 0 := by
  constructor
  · intro h i hi
    rw [← h, keep_apply, if_neg hi]
  · intro h
    ext i
    rw [keep_apply]
    split_ifs with hi
    · rfl
    · exact (h i hi).symm

variable [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

/-- The differential of `f` factors through the coordinates of a chart, and it maps the directions
of a coordinate plane to that plane if the other components of `f` vanish on the plane. -/
theorem exists_mfderiv_eq_comp {s : Finset (Fin n)} {T : Set M}
    {φ : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M) {x : M} (hx : x ∈ φ.source)
    (hT : ∀ y ∈ φ.source, y ∈ T ↔ ∀ i ∉ s, (φ y).1 i = 0) (hxT : x ∈ T)
    {f : M → EuclideanSpace ℝ (Fin n)} (hf : ContMDiffAt (𝓡∂ n) (𝓡 n) ∞ f x)
    (hfT : ∀ᶠ y in 𝓝 x, y ∈ T → ∀ i ∉ s, f y i = 0) :
    ∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ v : TangentSpace (𝓡∂ n) x, mfderiv (𝓡∂ n) (𝓡 n) f x v =
        D (mfderiv (𝓡∂ n) (𝓡 n) (fun y => (φ y).1) x v)) ∧
      ∀ q, keep s q = q → keep s (D q) = D q := by
  let E := EuclideanSpace ℝ (Fin n)
  let F : E → E := fun q => f (φ.symm ((𝓡∂ n).symm q))
  have hsymm : (𝓡∂ n).symm (φ x).1 = φ x := (𝓡∂ n).left_inv _
  have hback : φ.symm ((𝓡∂ n).symm (φ x).1) = x := by rw [hsymm, φ.left_inv hx]
  have hFs : ContMDiffWithinAt 𝓘(ℝ, E) (𝓡 n) ∞ F (range (𝓡∂ n)) (φ x).1 := by
    have a : ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ φ.symm ((𝓡∂ n).symm (φ x).1) := by
      rw [hsymm]
      exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hx))
    have b : ContMDiffAt (𝓡∂ n) (𝓡 n) ∞ f (φ.symm ((𝓡∂ n).symm (φ x).1)) := by rwa [hback]
    exact (b.comp _ a).comp_contMDiffWithinAt _ ((𝓡∂ n).contMDiffOn_symm _ (mem_range_self (φ x)))
  obtain ⟨D, hD⟩ : ∃ D : E →L[ℝ] E, HasFDerivWithinAt F D (range (𝓡∂ n)) (φ x).1 :=
    ((contMDiffWithinAt_iff_contDiffWithinAt.1 hFs).differentiableWithinAt (by simp))
  refine ⟨D, fun v => ?_, ?_⟩
  · have he : MDifferentiableAt (𝓡∂ n) (𝓡 n) (fun y => (φ y).1) x :=
      ((𝓡∂ n).contMDiff.contMDiffAt.comp x ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_source.mem_nhds hx))).mdifferentiableAt (n := ∞) (by simp)
    have h1 : HasMFDerivAt (𝓡∂ n) (𝓡 n) (fun y => F (φ y).1) x
        (D.comp (mfderiv (𝓡∂ n) (𝓡 n) (fun y => (φ y).1) x)) :=
      hasMFDerivWithinAt_univ.1 (HasMFDerivWithinAt.comp (g := F) (u := range (𝓡∂ n)) x
        hD.hasMFDerivWithinAt he.hasMFDerivAt.hasMFDerivWithinAt fun y _ => mem_range_self (φ y))
    have h2 : f =ᶠ[𝓝 x] fun y => F (φ y).1 := by
      filter_upwards [φ.open_source.mem_nhds hx] with y hy
      show f y = f (φ.symm ((𝓡∂ n).symm ((𝓡∂ n) (φ y))))
      rw [(𝓡∂ n).left_inv, φ.left_inv hy]
    rw [h2.mfderiv_eq, h1.mfderiv]
    rfl
  · have key : ∀ q : E, keep s q = q → 0 ≤ q 0 → keep s (D q) = D q := by
      intro q hq hq0
      rw [keep_eq_self_iff] at hq ⊢
      intro j hj
      let c : ℝ → E := fun t => (φ x).1 + t • q
      have hc0 : c 0 = (φ x).1 := by simp [c]
      have hc : ∀ t ∈ Ici (0 : ℝ), c t ∈ range (𝓡∂ n) := by
        intro t ht
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact add_nonneg (φ x).2 (mul_nonneg ht hq0)
      have h1 : HasDerivWithinAt (fun t => F (c t) j) (D q j) (Ici 0) 0 := by
        have h2 : HasDerivWithinAt c q (Ici 0) 0 := by
          have h := ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add (φ x).1
          rw [one_smul] at h
          exact h.hasDerivWithinAt
        rw [← hc0] at hD
        exact (EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
          (hD.comp_hasDerivWithinAt 0 h2 hc)
      have h2 : HasDerivWithinAt (fun t => F (c t) j) 0 (Ici 0) 0 := by
        have hcs : ContinuousAt (fun t => (𝓡∂ n).symm (c t)) 0 :=
          ((𝓡∂ n).continuous_symm.comp (by fun_prop)).continuousAt
        have hcφ : (𝓡∂ n).symm (c 0) ∈ φ.target := by
          rw [hc0, hsymm]
          exact φ.map_source hx
        have hγ : Tendsto (fun t => φ.symm ((𝓡∂ n).symm (c t))) (𝓝 0) (𝓝 x) := by
          have := (φ.continuousAt_symm hcφ).tendsto.comp hcs.tendsto
          rwa [hc0, hback] at this
        have h3 : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), F (c t) j = 0 := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hγ.eventually hfT),
            mem_nhdsWithin_of_mem_nhds (hcs.preimage_mem_nhds (φ.open_target.mem_nhds hcφ))]
            with t ht h3 h4
          refine h3 ((hT _ (φ.map_target h4)).2 fun i hi => ?_) j hj
          rw [φ.right_inv h4]
          show (𝓡∂ n) ((𝓡∂ n).symm (c t)) i = 0
          rw [(𝓡∂ n).right_inv (hc t ht)]
          show (φ x).1 i + t * q i = 0
          rw [(hT x hx).1 hxT i hi, hq i hi, mul_zero, add_zero]
        exact (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq h3
          (h3.self_of_nhdsWithin self_mem_Ici)
      exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2
    intro q hq
    rcases le_total 0 (q 0) with h | h
    · exact key q hq h
    · have := key (-q) (by rw [map_neg, hq]) (neg_nonneg.2 h)
      rwa [map_neg, map_neg, neg_inj] at this

variable [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The zeros of some components of a local diffeomorphism** that vanish on a submanifold. -/
theorem eventually_mem_of_forall_eq_zero {s : Finset (Fin n)} (hs : 0 ∈ s) {T : Set M}
    {φ : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M) {x : M} (hx : x ∈ φ.source)
    (hT : ∀ y ∈ φ.source, y ∈ T ↔ ∀ i ∉ s, (φ y).1 i = 0) (hxT : x ∈ T)
    {f : M → EuclideanSpace ℝ (Fin n)} (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ n) (𝓡 n) ∞ f y)
    (hfT : ∀ᶠ y in 𝓝 x, y ∈ T → ∀ i ∉ s, f y i = 0)
    (hd : Function.Injective (mfderiv (𝓡∂ n) (𝓡 n) f x)) :
    ∀ᶠ y in 𝓝 x, (∀ i ∉ s, f y i = 0) → y ∈ T := by
  obtain ⟨D, hD, hDs⟩ := exists_mfderiv_eq_comp hφ hx hT hxT hf.self_of_nhds hfT
  let E := EuclideanSpace ℝ (Fin n)
  let B : E →L[ℝ] E := mfderiv (𝓡∂ n) (𝓡 n) (fun y => (φ y).1) x
  let G : E →L[ℝ] E := mfderiv (𝓡∂ n) (𝓡 n) f x
  have hG : ∀ v, G v = D (B v) := hD
  have hGi : Function.Injective G := hd
  -- the first components in the chart and the other components of `f` are coordinates
  let H : M → E := fun y => keep s (φ y).1 + (f y - keep s (f y))
  have he : ∀ y ∈ φ.source, ContMDiffAt (𝓡∂ n) (𝓡 n) ∞ (fun y => (φ y).1) y := fun y hy =>
    (𝓡∂ n).contMDiff.contMDiffAt.comp y ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds hy))
  have hH : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ n) (𝓡 n) ∞ H y := by
    filter_upwards [hf, φ.open_source.mem_nhds hx] with y h1 h2
    exact ((keep s).contMDiff.contMDiffAt.comp y (he y h2)).add
      (h1.sub ((keep s).contMDiff.contMDiffAt.comp y h1))
  have hkeep (q : E) : keep s (keep s q) = keep s q :=
    keep_eq_self_iff.2 fun i hi => by rw [keep_apply, if_neg hi]
  have hHd : Function.Injective (mfderiv (𝓡∂ n) (𝓡 n) H x) := by
    have hB : HasMFDerivAt (𝓡∂ n) (𝓡 n) (fun y => (φ y).1) x B :=
      ((he x hx).mdifferentiableAt (by simp)).hasMFDerivAt
    have hf' : HasMFDerivAt (𝓡∂ n) (𝓡 n) f x G :=
      (hf.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 : HasMFDerivAt (𝓡∂ n) (𝓡 n) H x ((keep s).comp B + (G - (keep s).comp G)) :=
      ((keep s).hasMFDerivAt.comp x hB).add (hf'.sub ((keep s).hasMFDerivAt.comp x hf'))
    rw [h1.mfderiv]
    refine (injective_iff_map_eq_zero ((keep s).comp B + (G - (keep s).comp G))).2 fun v hv => ?_
    have hv : keep s (B v) + (G v - keep s (G v)) = 0 := hv
    have hv1 : keep s (B v) = 0 := by
      have := congrArg (keep s) hv
      simpa [hkeep] using this
    have hv2 : keep s (G v) = G v := by
      rw [hv1, zero_add, sub_eq_zero] at hv
      exact hv.symm
    have hBi : Function.Injective B := fun v w h => hGi (by rw [hG, hG, h])
    have hBs : Function.Surjective B :=
      (LinearMap.injective_iff_surjective (f := B.toLinearMap)).1 hBi
    have hDi : Function.Injective D := by
      intro p q h
      obtain ⟨v, rfl⟩ := hBs p
      obtain ⟨w, rfl⟩ := hBs q
      rw [hGi (by rw [hG, hG, h] : G v = G w)]
    let P : Submodule ℝ E := LinearMap.eqLocus (keep s).toLinearMap LinearMap.id
    have hP : Function.Surjective (D.toLinearMap.restrict (p := P) (q := P) hDs) :=
      LinearMap.injective_iff_surjective.1 fun p q h => Subtype.ext (hDi (congrArg Subtype.val h))
    obtain ⟨u, hu⟩ := hP ⟨G v, hv2⟩
    have hu : D u = D (B v) := (congrArg Subtype.val hu).trans (hG v)
    have huP : keep s (u : E) = u := u.2
    refine hBi ?_
    rw [map_zero, ← hDi hu, ← huP, hDi hu, hv1]
  have hH0 (y : M) : H y 0 = (φ y).1 0 := by
    simp [H, keep_apply, hs]
  have hHb : ∀ᶠ y in 𝓝 x, 0 ≤ H y 0 ∧ (y ∈ (𝓡∂ n).boundary M → H y 0 = 0) := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    rw [hH0]
    refine ⟨(φ y).2, fun h => le_antisymm (not_lt.1 fun h0 => ?_) (φ y).2⟩
    exact (𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint y |>.1
      ((Manifold.isInteriorPoint_iff_pos φ hy).2 h0) h
  obtain ⟨κ, -, hxκ, hκH⟩ := exists_chart_eq_of_isCompact (K := {x}) isCompact_singleton
    (singleton_nonempty x) (by rwa [nhdsSet_singleton]) (by simpa using hHd) (injOn_singleton _ _)
    (by rwa [nhdsSet_singleton])
  have hxκ : x ∈ κ.source := hxκ rfl
  -- the point with the same first coordinates on the submanifold
  let r : M → M := fun y => φ.symm ((𝓡∂ n).symm (keep s (φ y).1))
  have hr0 : (𝓡∂ n).symm (keep s (φ x).1) = φ x := by
    rw [keep_eq_self_iff.2 ((hT x hx).1 hxT)]
    exact (𝓡∂ n).left_inv _
  have hc : ContinuousAt (fun y => (𝓡∂ n).symm (keep s (φ y).1)) x :=
    ((𝓡∂ n).continuous_symm.comp
      ((keep s).continuous.comp continuous_subtype_val)).continuousAt.comp (φ.continuousAt hx)
  have hr : Tendsto r (𝓝 x) (𝓝 x) := by
    have h1 := (φ.continuousAt_symm (φ.map_source hx)).tendsto
    rw [φ.left_inv hx] at h1
    have h2 := hc.tendsto
    rw [hr0] at h2
    exact h1.comp h2
  have ht : (𝓡∂ n).symm (keep s (φ x).1) ∈ φ.target := by
    rw [hr0]
    exact φ.map_source hx
  filter_upwards [κ.open_source.mem_nhds hxκ, hr.eventually (κ.open_source.mem_nhds hxκ),
    hr.eventually hfT, hc.preimage_mem_nhds (φ.open_target.mem_nhds ht)] with y hyκ hrκ hrT hyt hyf
  have h1 : (φ (r y)).1 = keep s (φ y).1 := by
    show (φ (φ.symm ((𝓡∂ n).symm (keep s (φ y).1)))).1 = _
    rw [φ.right_inv hyt]
    refine (𝓡∂ n).right_inv ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ keep s (φ y).1 0
    rw [keep_apply, if_pos hs]
    exact (φ y).2
  have h2 : r y ∈ T := (hT _ (φ.map_target hyt)).2 fun i hi => by rw [h1, keep_apply, if_neg hi]
  have h3 : H (r y) = H y := by
    show keep s (φ (r y)).1 + (f (r y) - keep s (f (r y))) = keep s (φ y).1 + (f y - keep s (f y))
    rw [h1, hkeep, keep_eq_self_iff.2 (hrT h2), keep_eq_self_iff.2 hyf, sub_self, sub_self]
  rwa [κ.injOn hrκ hyκ (Subtype.ext ((hκH _ hrκ).trans (h3.trans (hκH _ hyκ).symm)))] at h2

end General

/-- **Straight coordinates.**  A local diffeomorphism that maps a surface to the plane of the first
two coordinates, and a curve on it to the first axis, maps no other points near `x` there. -/
theorem eventually_mem_of_straight {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace (3 + 1)) W] [IsManifold (𝓡∂ (3 + 1)) ∞ W] {S A : Set W}
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace (3 + 1))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W) {x : W} (hx : x ∈ φ.source)
    (hS : ∀ y ∈ φ.source, y ∈ S ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0)
    (hA : ∀ y ∈ φ.source, y ∈ A ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) (hxA : x ∈ A)
    {f : W → EuclideanSpace ℝ (Fin (3 + 1))}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f y)
    (hfS : ∀ᶠ y in 𝓝 x, y ∈ S → f y 2 = 0 ∧ f y 3 = 0) (hfA : ∀ᶠ y in 𝓝 x, y ∈ A → f y 1 = 0)
    (hd : Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f x)) :
    ∀ᶠ y in 𝓝 x, f y 2 = 0 → f y 3 = 0 → y ∈ S ∧ (f y 1 = 0 → y ∈ A) := by
  have e2 : ∀ q : EuclideanSpace ℝ (Fin (3 + 1)),
      (∀ i ∉ ({0, 1} : Finset (Fin (3 + 1))), q i = 0) ↔ q 2 = 0 ∧ q 3 = 0 := by
    intro q
    simp [Fin.forall_fin_succ]
  have e1 : ∀ q : EuclideanSpace ℝ (Fin (3 + 1)),
      (∀ i ∉ ({0} : Finset (Fin (3 + 1))), q i = 0) ↔ q 1 = 0 ∧ q 2 = 0 ∧ q 3 = 0 := by
    intro q
    simp [Fin.forall_fin_succ]
  have hAS : ∀ᶠ y in 𝓝 x, y ∈ A → y ∈ S := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy hyA
    exact (hS y hy).2 ((hA y hy).1 hyA).2
  have h1 := eventually_mem_of_forall_eq_zero (s := {0, 1}) (by simp) hφ hx
    (fun y hy => (hS y hy).trans (e2 _).symm) (hAS.self_of_nhds hxA) hf
    (hfS.mono fun y h hy => (e2 _).2 (h hy)) hd
  have h2 := eventually_mem_of_forall_eq_zero (s := {0}) (by simp) hφ hx
    (fun y hy => (hA y hy).trans (e1 _).symm) hxA hf
    (by
      filter_upwards [hfS, hfA, hAS] with y h1 h2 h3 hy
      exact (e1 _).2 ⟨h2 hy, h1 (h3 hy)⟩) hd
  filter_upwards [h1, h2] with y h1 h2 h3 h4
  exact ⟨h1 ((e2 _).2 ⟨h3, h4⟩), fun h5 => h2 ((e1 _).2 ⟨h5, h3, h4⟩)⟩

end AdditionalLemmas
