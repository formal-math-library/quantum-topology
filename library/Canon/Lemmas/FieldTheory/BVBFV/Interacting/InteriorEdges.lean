/-
The limit form of a propagator at an edge of a collapse in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Chart
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Lift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Edges of collapses in the interior

A form on the blown-up two-point space, pulled back to a collapse at an interior point, tends at
scale zero to a form in the base point and the difference of the relative positions of the two
ends, and this form annihilates the radial vectors.

## Main definitions

* `BVBFV.interiorRelativeDeriv v`: the differential of a relative position.
* `BVBFV.interiorEdgeDeriv a b`: base point and difference of the ends.

## Main results

* `BVBFV.exists_interiorEdgeLimit`: **the limit.**
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n j : ℕ}

private theorem tendsto_compContinuousLinearMap {T E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {q : ℕ} {l : Filter T}
    {a : T → E [⋀^Fin q]→L[ℝ] ℝ} {A : T → E' →L[ℝ] E} {a₀ : E [⋀^Fin q]→L[ℝ] ℝ}
    {A₀ : E' →L[ℝ] E} (ha : Tendsto a l (𝓝 a₀)) (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun t => (a t).compContinuousLinearMap (A t)) l
      (𝓝 (a₀.compContinuousLinearMap A₀)) :=
  Manifold.contDiff_alternating_compContinuousLinearMap.continuous.continuousAt.tendsto.comp
    (ha.prodMk_nhds hA)

/-- A base point with relative positions of a collapse in the interior. -/
abbrev InteriorSpace (n j : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1

/-- The differential of the relative positions of a collapse in the interior. -/
def interiorRelativeDeriv :
    Fin (j + 2) → ConfigurationVector n j 1 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.cons 0 (Fin.cons
    ((horizontalLift n).comp
      ((ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)))
    fun v => (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))

/-- Relative positions are affine in the configuration. -/
theorem interiorRelative_add (ε : ℝ) (u h : ConfigurationVector n j 1) (v : Fin (j + 2)) :
    interiorRelative ε (u + h) v = interiorRelative ε u v + interiorRelativeDeriv v h := by
  refine Fin.cases ?_ (fun v' => Fin.cases ?_ (fun v'' => ?_) v') v
  · simp [interiorRelative, interiorRelativeDeriv]
  · ext l
    refine Fin.cases ?_ (fun i => ?_) l <;> simp [interiorRelative, interiorRelativeDeriv]
  · simp [interiorRelative, interiorRelativeDeriv]

/-- The differential of a relative position. -/
theorem hasFDerivAt_interiorRelative (ε : ℝ) (u : ConfigurationVector n j 1) (v : Fin (j + 2)) :
    HasFDerivAt (fun z => interiorRelative ε z v) (interiorRelativeDeriv v) u := by
  have h : (fun z : ConfigurationVector n j 1 => interiorRelative ε z v) =
      fun z => interiorRelative ε 0 v + interiorRelativeDeriv v z :=
    funext fun z => by simpa using interiorRelative_add ε 0 z v
  rw [h]
  exact ((interiorRelativeDeriv (n := n) v).hasFDerivAt).const_add _

/-- Base point and difference of the relative positions of two ends. -/
def interiorEdgeDeriv (a b : Fin (j + 2)) :
    InteriorSpace n j →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((interiorRelativeDeriv b - interiorRelativeDeriv a).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Base point and direction among the coordinates of nearby pairs. -/
def directionEmbedding (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] NearbyPair n :=
  (0 : _ →L[ℝ] EuclideanSpace ℝ (Fin n)).prod ((0 : _ →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.fst ℝ _ _).prod ((0 : _ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ _ _))))

variable (P : PolarisedManifold n)

/-- At vanishing scale an extension of a form annihilates the radial vectors. -/
theorem nearbyExtension_radial_eq_zero {η : P.PairForm n} {x : P.M}
    {F : NearbyPair n → NearbyPair n [⋀^Fin n]→L[ℝ] ℝ} (hF : IsNearbyExtension P x η F)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ≠ 0)
    (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n)
    (s : ℝ) (hv : v i = (0, s • w)) :
    (F (0, 1, extChartAt (𝓡∂ (n + 1)) x x, 0, w)).compContinuousLinearMap (directionEmbedding n) v
      = 0 := by
  set e := extChartAt (𝓡∂ (n + 1)) x with he
  set X := e x with hX
  have hnhds : e.target ∈ 𝓝 X :=
    mem_interior_iff_mem_nhds.1 ((ModelWithCorners.isInteriorPoint_iff).1 hx)
  have hX0 : 0 < X 0 := by
    have h := hx
    rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  have hh : (WithLp.toLp 2 (Fin.cons 0 fun _ : Fin n => (0 : ℝ)) :
      EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    ext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp
  let c : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → NearbyPair n := fun r w => (0, 1, X, r, w)
  have hmap : ∀ p r w, nearbyPairMap ((0, 1, p, r, w) : NearbyPair n) = (p, p + r • w) :=
    fun p r w => by simp [nearbyPairMap, hh]
  have hmem : ∀ {p w : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}, 0 ≤ r → w ≠ 0 → p ∈ e.target →
      p + r • w ∈ e.target → 0 < p 0 → 0 ≤ (p + r • w) 0 →
      ((0, 1, p, r, w) : NearbyPair n) ∈ nearbyPairDomain P x := by
    intro p w r hr hw h1 h2 h3 h4
    refine ⟨zero_le_one, hr, hw, h3.le, h4, Or.inl h3, ?_, ?_⟩
    · rw [hmap]; exact h1
    · rw [hmap]; exact h2
  have hc : ∀ w, w ≠ 0 → ∀ᶠ r in 𝓝 (0 : ℝ), 0 ≤ r → c r w ∈ nearbyPairDomain P x := fun w hw => by
    have ht : Tendsto (fun r : ℝ => X + r • w) (𝓝 0) (𝓝 X) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp [hX])
    filter_upwards [ht hnhds, ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.tendsto
      X).comp ht |>.eventually (eventually_gt_nhds hX0)] with r h1 h2 hr
    exact hmem hr hw (mem_of_mem_nhds hnhds) h1 hX0 (le_of_lt h2)
  show F (c 0 w) (directionEmbedding n ∘ v) = 0
  let ξ : ℝ → NearbyPair n := fun r => s • (0, 0, 0, -r, w)
  let V : ℝ → Fin n → NearbyPair n := fun r => Function.update (directionEmbedding n ∘ v) i (ξ r)
  have hV0 : V 0 = directionEmbedding n ∘ v := by
    refine Function.update_eq_self_iff.2 ?_
    simp [ξ, directionEmbedding, hv]
  have hlim : Tendsto (fun r => F (c r w) (V r)) (𝓝[>] 0) (𝓝 (F (c 0 w) (V 0))) := by
    have h0 : c 0 w ∈ nearbyPairDomain P x :=
      (hc w hw).self_of_nhds le_rfl
    have h1 : Tendsto (fun r => c r w) (𝓝[>] 0) (𝓝[nearbyPairDomain P x] c 0 w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((by fun_prop : Continuous fun r => c r w).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (hc w hw), self_mem_nhdsWithin] with r h hr
        exact h (le_of_lt hr)
    have h2 : Tendsto V (𝓝[>] 0) (𝓝 (V 0)) :=
      (((continuous_const.update i (by fun_prop : Continuous ξ))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    exact (continuous_eval.tendsto _).comp
      (((hF.1.continuousOn (c 0 w) h0).tendsto.comp h1).prodMk_nhds h2)
  have hz : ∀ᶠ r in 𝓝[>] (0 : ℝ), F (c r w) (V r) = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hc w hw), self_mem_nhdsWithin] with r h (hr : 0 < r)
    have hD : fderiv ℝ nearbyPairMap (c r w) (ξ r) = 0 := by
      have hd := ((contDiff_nearbyPairMap (n := n)).differentiable (by simp) (c r w))
      have h1 : HasDerivAt (fun s : ℝ =>
          nearbyPairMap (c r w + s • ((0, 0, 0, -r, w) : NearbyPair n)))
          (fderiv ℝ nearbyPairMap (c r w) (0, 0, 0, -r, w)) 0 :=
        hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
          ((((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, 0, -r, w) : NearbyPair n)).const_add
            (c r w)).congr_deriv (by simp)) (by simp)
      have h2 : HasDerivAt (fun s : ℝ =>
          nearbyPairMap (c r w + s • ((0, 0, 0, -r, w) : NearbyPair n))) 0 0 := by
        have : (fun s : ℝ => nearbyPairMap
            (c r w + s • ((0, 0, 0, -r, w) : NearbyPair n))) =
            fun s => (X, X + (r * (1 - s ^ 2)) • w) := funext fun s => by
          simp only [c, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, hmap]
          rw [smul_eq_mul]
          congr 1
          module
        rw [this]
        exact HasDerivAt.congr_deriv (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) X)
          ((((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).const_mul r).smul_const w |>.const_add X))
          (by simp)
      rw [show ξ r = s • ((0, 0, 0, -r, w) : NearbyPair n) from rfl, map_smul, h1.unique h2,
        smul_zero]
    rw [hF.2 (c r w) (h hr.le) one_pos hr, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact ContinuousAlternatingMap.map_coord_zero _ i (by simp [V, hD])
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' (hz.mono fun r hr => hr.symm)) hlim
  rw [hV0] at this
  exact this.symm


/-- **The limit of an edge** of a collapse at an interior point: a form in the base point and the
direction, vanishing on radial vectors. -/
theorem exists_interiorEdgeLimit {η : P.PairForm n} (hη : IsSmoothOnTwoPoints P η) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ∃ α : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ,
      (∀ w, w ≠ 0 → ∀ (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) (c : ℝ), v i = (0, c • w) → α w v = 0) ∧
      ∀ (j : ℕ) (ε : ℝ) (u : ConfigurationVector n j 1) (a b : Fin (j + 2)),
        interiorRelative ε u a ≠ interiorRelative ε u b →
        Tendsto (fun t =>
          (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
            from η (interiorPoints x ε t (0, u) a, interiorPoints x ε t (0, u) b)
            ).compContinuousLinearMap
            ((show InteriorSpace n j →L[ℝ]
                EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, InteriorSpace n j)
                (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z a) (0, u)).prod
            (show InteriorSpace n j →L[ℝ]
                EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, InteriorSpace n j)
                (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z b) (0, u))))
          (𝓝[>] 0)
          (𝓝 ((α (interiorRelative ε u b - interiorRelative ε u a)).compContinuousLinearMap
            (interiorEdgeDeriv a b))) := by
  obtain ⟨F, hF⟩ := hη.2 x
  set e := extChartAt (𝓡∂ (n + 1)) x with he
  set X := e x with hX
  have hnhds : e.target ∈ 𝓝 X :=
    mem_interior_iff_mem_nhds.1 ((ModelWithCorners.isInteriorPoint_iff).1 hx)
  have hX0 : 0 < X 0 := by
    have h := hx
    rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  have hh : (WithLp.toLp 2 (Fin.cons 0 fun _ : Fin n => (0 : ℝ)) :
      EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    ext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp
  let c : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → NearbyPair n := fun r w => (0, 1, X, r, w)
  have hmap : ∀ p r w, nearbyPairMap ((0, 1, p, r, w) : NearbyPair n) = (p, p + r • w) :=
    fun p r w => by simp [nearbyPairMap, hh]
  have hmem : ∀ {p w : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}, 0 ≤ r → w ≠ 0 → p ∈ e.target →
      p + r • w ∈ e.target → 0 < p 0 → 0 ≤ (p + r • w) 0 →
      ((0, 1, p, r, w) : NearbyPair n) ∈ nearbyPairDomain P x := by
    intro p w r hr hw h1 h2 h3 h4
    refine ⟨zero_le_one, hr, hw, h3.le, h4, Or.inl h3, ?_, ?_⟩
    · rw [hmap]; exact h1
    · rw [hmap]; exact h2
  have hc : ∀ w, w ≠ 0 → ∀ᶠ r in 𝓝 (0 : ℝ), 0 ≤ r → c r w ∈ nearbyPairDomain P x := fun w hw => by
    have ht : Tendsto (fun r : ℝ => X + r • w) (𝓝 0) (𝓝 X) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp [hX])
    filter_upwards [ht hnhds, ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.tendsto
      X).comp ht |>.eventually (eventually_gt_nhds hX0)] with r h1 h2 hr
    exact hmem hr hw (mem_of_mem_nhds hnhds) h1 hX0 (le_of_lt h2)
  refine ⟨fun w => (F (c 0 w)).compContinuousLinearMap (directionEmbedding n),
    fun w hw v i s hv => nearbyExtension_radial_eq_zero P hF hx hw v i s hv, ?_⟩
  intro j ε u a b hab
  set W := interiorRelative ε u b - interiorRelative ε u a with hW
  have hW0 : W ≠ 0 := sub_ne_zero.2 hab.symm
  let g : Fin (j + 2) → ℝ → InteriorSpace n j → EuclideanSpace ℝ (Fin (n + 1)) := fun v t z =>
    X + z.1 + t • interiorRelative ε z.2 v
  let C : ℝ → InteriorSpace n j → NearbyPair n := fun t z =>
    (0, 1, g a t z, t, interiorRelative ε z.2 b - interiorRelative ε z.2 a)
  let A : ℝ → InteriorSpace n j →L[ℝ] NearbyPair n := fun t =>
    (0 : InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
      ((0 : InteriorSpace n j →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.fst ℝ _ _ +
        t • (interiorRelativeDeriv a).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        ((0 : InteriorSpace n j →L[ℝ] ℝ).prod
          ((interiorRelativeDeriv b - interiorRelativeDeriv a).comp
            (ContinuousLinearMap.snd ℝ _ _)))))
  have hr : ∀ (v : Fin (j + 2)) (z : InteriorSpace n j),
      HasFDerivAt (fun z : InteriorSpace n j => interiorRelative ε z.2 v)
      ((interiorRelativeDeriv v).comp (ContinuousLinearMap.snd ℝ _ _)) z := fun v z =>
    (hasFDerivAt_interiorRelative ε z.2 v).comp z hasFDerivAt_snd
  have hg : ∀ v t (z : InteriorSpace n j), HasFDerivAt (g v t) (ContinuousLinearMap.fst ℝ _ _ +
      t • (interiorRelativeDeriv v).comp (ContinuousLinearMap.snd ℝ _ _)) z := fun v t z =>
    ((hasFDerivAt_fst).const_add X).add ((hr v z).const_smul t)
  have hC : ∀ t (z : InteriorSpace n j), HasFDerivAt (C t) (A t) z := fun t z => by
    refine (hasFDerivAt_const _ z).prodMk ((hasFDerivAt_const _ z).prodMk ((hg a t z).prodMk
      ((hasFDerivAt_const _ z).prodMk ?_)))
    rw [ContinuousLinearMap.sub_comp]
    exact (hr b z).sub (hr a z)
  have hgt : ∀ v, Tendsto (fun t => g v t (0, u)) (𝓝[>] 0) (𝓝 X) := fun v =>
    ((by fun_prop : Continuous fun t => g v t (0, u)).tendsto' 0 X (by simp [g])).mono_left
      nhdsWithin_le_nhds
  have hpos : ∀ v, ∀ᶠ t in 𝓝[>] (0 : ℝ), g v t (0, u) ∈ interior e.target ∧
      0 < g v t (0, u) 0 := fun v =>
    ((hgt v).eventually (interior_mem_nhds.2 hnhds)).and
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.tendsto X).comp
        (hgt v)).eventually (eventually_gt_nhds hX0))
  have hCb : ∀ t (z : InteriorSpace n j), nearbyPairMap (C t z) = (g a t z, g b t z) :=
      fun t z => by
    simp only [C, hmap, g]
    congr 1
    module
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      C t (0, u) ∈ nearbyPairDomain P x ∧
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
          from η (interiorPoints x ε t (0, u) a, interiorPoints x ε t (0, u) b)
          ).compContinuousLinearMap
          ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
            mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z a)
              (0, u)).prod
          (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
            mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z b)
              (0, u))) =
        (F (C t (0, u))).compContinuousLinearMap (A t) := by
    filter_upwards [hpos a, hpos b, self_mem_nhdsWithin] with t ha hb (ht : 0 < t)
    have hd : C t (0, u) ∈ nearbyPairDomain P x := by
      have h2 : g a t (0, u) + t • (interiorRelative ε u b - interiorRelative ε u a) =
          g b t (0, u) := by simp only [g]; module
      exact hmem ht.le hW0 (interior_subset ha.1) (h2 ▸ interior_subset hb.1) ha.2
        (by rw [h2]; exact hb.2.le)
    refine ⟨hd, ?_⟩
    have hsrc : ∀ v, (g v t (0, u) ∈ interior e.target) →
        ∀ᶠ z in 𝓝 ((0, u) : InteriorSpace n j), g v t z ∈ e.target := fun v hv =>
      (hg v t (0, u)).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hv)
    have h1 := comp_prod_mfderiv_eq (I := 𝓡∂ (n + 1)) η
      (f := fun z => interiorPoints x ε t z a) (f' := fun z => interiorPoints x ε t z b)
      (g := g a t) (g' := g b t) (z := ((0, u) : InteriorSpace n j)) (x₀ := x)
      (hg a t _).differentiableAt (hsrc a ha.1) EventuallyEq.rfl
      (hg b t _).differentiableAt (hsrc b hb.1) EventuallyEq.rfl
    refine h1.trans ?_
    have h3 := nearbyPull_eq_of_pos hF (hC t (0, u)).differentiableAt hd one_pos ht
    rw [nearbyPull, (hC t (0, u)).fderiv, hCb,
      show nearbyPairMap ∘ C t = fun z => (g a t z, g b t z) from funext (hCb t),
      DifferentiableAt.fderiv_prodMk (hg a t _).differentiableAt (hg b t _).differentiableAt] at h3
    exact h3.symm
  refine Tendsto.congr' (hev.mono fun t h => h.2.symm) ?_
  have hC0 : C 0 (0, u) = c 0 W := by simp [C, c, g, hW]
  have hlim : (F (C 0 (0, u))).compContinuousLinearMap (A 0) =
      ((F (c 0 W)).compContinuousLinearMap (directionEmbedding n)).compContinuousLinearMap
        (interiorEdgeDeriv a b) := by
    rw [hC0]
    ext z
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    simp [A, interiorEdgeDeriv, directionEmbedding]
  rw [← hlim]
  have hA : Continuous A := by
    have h : A = fun t => A 0 + t • ((0 : InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
        ((0 : InteriorSpace n j →L[ℝ] ℝ).prod
          (((interiorRelativeDeriv a).comp (ContinuousLinearMap.snd ℝ _ _)).prod
            ((0 : InteriorSpace n j →L[ℝ] ℝ).prod 0)))) := funext fun t => by
      ext z <;> simp [A]
    rw [h]
    exact continuous_const.add (continuous_id.smul continuous_const)
  refine tendsto_compContinuousLinearMap ?_
    ((hA.tendsto 0).mono_left nhdsWithin_le_nhds)
  exact (hF.1.continuousOn _ (hC0 ▸ (hc W hW0).self_of_nhds le_rfl)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun t => C t (0, u)).tendsto 0).mono_left
      nhdsWithin_le_nhds, hev.mono fun t h => h.1⟩)

end BVBFV
