/-
Near a holomorphic curve with an onto equation there is a family of maps with marked points.
-/
import Canon.Lemmas.BareCurves.ImmersedPoints
import Canon.Lemmas.BareCurves.MapFamily.Existence
import Canon.Lemmas.BareCurves.MapFamily.Marks
import Canon.Lemmas.BareCurves.MapFamily.Reparametrise
import Canon.Lemmas.BareCurves.MapFamily.Straighten
import Canon.Lemmas.BareCurves.MapFamily.Threefold
import Canon.Lemmas.BareCurves.Slice.Existence

/-!
# Families of maps with marked points exist

## Main results

* `BareCurves.eventually_forall_exists_ne`: maps near one that is constant on no component.
* `BareCurves.IsSheetFamily.eventually`: structures that depend on the sheet, at nearby maps.
* `BareCurves.exists_isMarkedFamily`: **the maps near a holomorphic curve** with an onto equation
  are in a family with marked points.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

section Radius

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {r ρ : ℝ}
  (hρ : 0 < ρ) (hr : ρ ≤ r)
include hρ hr

/-- A slice over a smaller ball. -/
theorem IsSlice.mono [IsManifold (𝓡∂ 2) ∞ S] {Q : Set S}
    {j : V → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (h : IsSlice Q r j) :
    IsSlice Q ρ j where
  pos := hρ
  apply_zero := h.apply_zero
  contMDiffOn := h.contMDiffOn.mono (prod_mono_left (ball_subset_ball hr))
  exists_surface m hm := h.exists_surface m (ball_subset_ball hr hm)
  existsUnique_tangent m hm := h.existsUnique_tangent m (ball_subset_ball hr hm)
  exists_map m hm := h.exists_map m (ball_subset_ball hr hm)
  eq_of_map := by
    obtain ⟨D, hD, h⟩ := h.eq_of_map
    exact ⟨D, hD, fun m hm m' hm' => h m (ball_subset_ball hr hm) m' (ball_subset_ball hr hm')⟩

omit [NormedSpace ℝ V] hρ in
/-- A marking over a smaller ball. -/
theorem IsMarking.mono {Q : Set S} {w : V → S → X} {H : S → X → EuclideanSpace ℝ (Fin 2)}
    (h : IsMarking E Q r w H) : IsMarking E Q ρ w H where
  contMDiffAt q hq x hx := h.contMDiffAt q hq x (ball_subset_ball hr hx)
  injective q hq x hx := h.injective q hq x (ball_subset_ball hr hx)
  exists_injOn q hq := by
    obtain ⟨N, hN, h⟩ := h.exists_injOn q hq
    exact ⟨N, hN, fun x hx => h x (ball_subset_ball hr hx)⟩
  eventually_exists_eq q hq x hx := h.eventually_exists_eq q hq x (ball_subset_ball hr hx)

/-- A family of solutions over a smaller ball. -/
theorem IsSolutionFamily.mono [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) ∞ S] {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : Set X} {T : X → Set E}
    {J' : P × Y → S → EndoField E X}
    {j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {u : S → X}
    {y : P × V → Y} {w : P × V → S → X} (h : IsSolutionFamily L T J' j u r y w) :
    IsSolutionFamily L T J' j u ρ y w where
  pos := hρ
  apply_zero := h.apply_zero
  contDiffOn := h.contDiffOn.mono (ball_subset_ball hr)
  contMDiffOn := h.contMDiffOn.mono (prod_mono_left (ball_subset_ball hr))
  isMapSolution x hx := h.isMapSolution x (ball_subset_ball hr hx)
  isOntoAt x hx := h.isOntoAt x (ball_subset_ball hr hx)
  isTangent x hx := h.isTangent x (ball_subset_ball hr hx)
  existsUnique_tangent x hx := h.existsUnique_tangent x (ball_subset_ball hr hx)
  exists_mem x hx := h.exists_mem x (ball_subset_ball hr hx)
  injOn := h.injOn.mono (ball_subset_ball hr)

end Radius

section Near

variable {S W : Type*} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace W] {x₀ : W}
  {w : W → S → X} (hw : ∀ p, ContinuousAt (fun x : W × S => w x.1 x.2) (x₀, p))
include hw

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X] in
/-- Near a map that is constant on no component there are such maps only. -/
theorem eventually_forall_exists_ne [T2Space X] [LocallyConnectedSpace S]
    (h : ∀ p, ∃ q ∈ connectedComponent p, w x₀ q ≠ w x₀ p) :
    ∀ᶠ x in 𝓝 x₀, ∀ p, ∃ q ∈ connectedComponent p, w x q ≠ w x p := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_).mono
    fun x hx p => hx p (mem_univ p)
  obtain ⟨q, hq, hqp⟩ := h p
  have h1 : ContinuousAt (fun x : W × S => w x.1 q) (x₀, p) :=
    ContinuousAt.comp_of_eq (g := fun x : W × S => w x.1 x.2) (f := fun x : W × S => (x.1, q))
      (hw q) (continuousAt_fst.prodMk continuousAt_const) rfl
  filter_upwards [(h1.ne_iff_eventually_ne (hw p)).1 hqp, continuousAt_snd.eventually
    (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := p)))] with x hx hxp
  exact ⟨q, connectedComponent_eq hxp ▸ hq, hx⟩

end Near

omit [NormedSpace ℝ V] in
/-- Structures that depend only on the sheet near one map do so near all maps near it. -/
theorem IsSheetFamily.eventually [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
    [CompactSpace S] {x₀ : V} {w : V → S → X}
    (hw : ∀ p, ContinuousAt (fun x : V × S => w x.1 x.2) (x₀, p)) {J' : P → S → EndoField E X}
    {y : V → P} (hy : ContinuousAt y x₀)
    (hJ : ∀ᶠ e in 𝓝 (y x₀), ∀ p, IsSmoothFamily (fun e => J' e p) e)
    (h : IsSheetFamily J' (y x₀) (w x₀)) : ∀ᶠ x in 𝓝 x₀, IsSheetFamily J' (y x) (w x) := by
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ p ∈ (univ : Set S), ∀ᶠ q in 𝓝 (y x, p, w x p),
      J' q.1 q.2.1 q.2.2 = J' q.1 p q.2.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    have h2 : ContinuousAt (fun x : V × S => (y x.1, x.2, w x.1 x.2)) (x₀, p) :=
      (ContinuousAt.comp_of_eq hy continuousAt_fst rfl).prodMk (continuousAt_snd.prodMk (hw p))
    filter_upwards [h2.eventually (eventually_eventually_nhds.2 (h.2 p))] with x hx
    have h3 : Tendsto (fun q : P × S × X => (q.1, x.2, q.2.2)) (𝓝 (y x.1, x.2, w x.1 x.2))
        (𝓝 (y x.1, x.2, w x.1 x.2)) :=
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd.snd)).tendsto' _ _ rfl
    filter_upwards [hx, h3.eventually hx] with q h4 h5
    exact h4.trans h5.symm
  filter_upwards [h1, hy.eventually hJ] with x hx hx'
  exact ⟨hx', fun p => hx p (mem_univ p)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

/-- The tangent vectors of a totally real threefold are a real form of the tangent space. -/
theorem existsUnique_threefoldVectors [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 6)
    (hi : Injective i) {J : E →L[ℝ] E} (hJ : ∀ e, J (J e) = -e) {m : M}
    (h : ∀ v w, threefoldDeriv (E := E) i m v = J (threefoldDeriv i m w) → v = 0) (e : E) :
    ∃! t : E × E, t.1 ∈ threefoldVectors i (i m) ∧ t.2 ∈ threefoldVectors i (i m) ∧
      t.1 + J t.2 = e := by
  obtain ⟨v, w, rfl⟩ := exists_add_apply_eq hE hJ h e
  refine ⟨(threefoldDeriv i m v, threefoldDeriv i m w),
    ⟨⟨m, rfl, v, rfl⟩, ⟨m, rfl, w, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨_, _⟩ ⟨⟨m₁, h1, v₁, rfl⟩, ⟨m₂, h2, w₁, rfl⟩, h3⟩
  obtain rfl := hi h1
  obtain rfl := hi h2
  have h4 := h (v₁ - v) (w - w₁) (by
    rw [map_sub, map_sub, map_sub, sub_eq_sub_iff_add_eq_add]
    exact h3.trans (add_comm _ _))
  rw [sub_eq_zero.1 h4] at h3 ⊢
  have h5 := congrArg J (add_left_cancel h3)
  rw [hJ, hJ, neg_inj] at h5
  exact Prod.ext rfl h5

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [T2Space X] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {u : BareMap (range i)} {J' : P → u.carrier → EndoField E X}

/-- **The maps near a holomorphic curve** are in a family with marked points, if the linearised
equation is onto. -/
theorem exists_isMarkedFamily [FiniteDimensional ℝ P] (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hJ : ∀ᶠ e in 𝓝 0, ∀ p, IsSmoothFamily (fun e => J' e p) e) (hJ' : IsSheetFamily J' 0 u.toFun)
    (hr : ∀ p m v v', threefoldDeriv (E := E) i m v =
      structureAt (J' 0 p) (i m) (threefoldDeriv i m v') → v = 0)
    (hu : u.IsHolomorphic (J' 0)) (hs : IsOntoFor i J' 0 u.toFun) :
    ∃ (k d : ℕ) (Q : Set u.carrier) (r : ℝ)
      (j : (Fin k → ℝ) → u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (y : (Fin k → ℝ) × (Fin d → ℝ) → P) (w : (Fin k → ℝ) × (Fin d → ℝ) → u.carrier → X)
      (H : u.carrier → X → EuclideanSpace ℝ (Fin 2)), IsMarkedFamily i J' Q r j y w H ∧
        w 0 = u.toFun ∧ ∀ x ∈ ball 0 r, ∃ (v : BareMap (range i))
          (θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier),
            Straightens (j x.1) θ ∧ v.toFun ∘ θ = w x := by
  have hJ0 (p) : IsAlmostComplexStructure (J' 0 p) := by
    obtain ⟨O, hO, h, -⟩ := hJ'.1 p
    exact h 0 (mem_of_mem_nhds hO)
  have hd : Dense {q | Injective (curveDeriv (E := E) u.toFun q)} := dense_iff_inter_open.2
    fun O hO hne => by
      obtain ⟨q, hq, -, h⟩ := exists_mem_interior_injective_of_sheets hJ0 hu (fun q => by
        have h1 : Tendsto (fun r : u.carrier × X => ((0 : P), r)) (𝓝 (q, u.toFun q))
            (𝓝 (0, q, u.toFun q)) := (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
        exact h1.eventually (hJ'.2 q)) hO hne
      exact ⟨q, hq, h⟩
  obtain ⟨Q, k, r₁, j, hQf, hQi, hQd, hj⟩ := exists_isSlice hd
  have hjj : ∀ m ∈ ball (0 : Fin k → ℝ) r₁, ∀ p b, j m p (j m p b) = -b := fun m hm p b => by
    obtain ⟨T, _, _, _, θ, hθ⟩ := hj.exists_surface m hm
    refine (θ.mfderivToContinuousLinearEquiv (by simp) p).injective ((hθ p _).trans ?_)
    refine (congrArg turn (hθ p b)).trans ((turn_turn _).trans ?_)
    exact (map_neg (mfderiv (𝓡∂ 2) (𝓡∂ 2) θ p) b).symm
  have hj' : IsSurfaceFamily fun q : (Fin k → ℝ) × P => j q.1 := by
    refine ⟨hj.apply_zero, Prod.fst ⁻¹' ball 0 r₁,
      continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hj.pos), fun q hq => hjj _ hq,
      ?_⟩
    have h1 : ContMDiff (𝓘(ℝ, (Fin k → ℝ) × P).prod (𝓡∂ 2).tangent)
        (𝓘(ℝ, Fin k → ℝ).prod (𝓡∂ 2).tangent) ∞
        (fun x : ((Fin k → ℝ) × P) × TangentBundle (𝓡∂ 2) u.carrier => (x.1.1, x.2)) :=
      (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact hj.contMDiffOn.comp h1.contMDiffOn fun x hx => ⟨hx.1, mem_univ _⟩
  have hsf : IsSheetFamily (fun q : (Fin k → ℝ) × P => J' q.2) 0 u.toFun :=
    ⟨fun p => IsSmoothFamily.comp (g := Prod.snd) (J' := fun e => J' e p) (hJ'.1 p) univ_mem
      contDiff_snd.contDiffOn, fun p => by
        have h1 : Tendsto (fun q : ((Fin k → ℝ) × P) × u.carrier × X => (q.1.2, q.2))
            (𝓝 (0, p, u.toFun p)) (𝓝 (0, p, u.toFun p)) :=
          (continuous_fst.snd.prodMk continuous_snd).tendsto' _ _ rfl
        exact h1.eventually (hJ'.2 p)⟩
  have hus : IsMapSolution (range i) (J' 0) (j 0) u.toFun :=
    ⟨hu.1, u.mapsTo_boundary, fun p b => by
      rw [hj.apply_zero]
      exact hu.curveDeriv_turn ((hJ0 p).comp_self _) b⟩
  have hon : IsOntoAt (threefoldVectors i) (fun q : (Fin k → ℝ) × P => J' q.2) (fun q => j q.1) 0
      u.toFun := fun f hf hfJ => by
    obtain ⟨c, ξ, hξ, h1⟩ := hs f hf fun p b => by
      have h2 := hfJ p b
      exact (congrArg (f p) (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ => L b)
        (hj.apply_zero p)).symm).trans h2
    refine ⟨c, ξ, ⟨hξ.1, fun p hp => ?_⟩, fun p b => ?_⟩
    · obtain ⟨m, hm, v, hv⟩ := hξ.2.2 p hp
      exact ⟨m, hm, v, hv.symm⟩
    · have h2 := mapVariation_comp (θ := .refl (𝓡∂ 2) u.carrier ∞) (m := 0) (v := u.toFun) hJ'.1
        (fun p b => (hj.contDiffAt (mem_ball_self hj.pos) p b).differentiableAt (by simp))
        (straightens_refl hj.apply_zero) (fun p => hu.curveDeriv_turn ((hJ0 p).comp_self _)) hξ.1 0
        c p b
      rw [surfaceDeriv_refl, map_zero, map_zero, map_zero, map_zero, add_zero] at h2
      exact h2.trans (h1 p b)
  have hT (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) (e : E) : ∃! t : E × E,
      t.1 ∈ threefoldVectors i (u.toFun p) ∧ t.2 ∈ threefoldVectors i (u.toFun p) ∧
        t.1 + structureAt (J' 0 p) (u.toFun p) t.2 = e := by
    obtain ⟨m, hm⟩ := u.mapsTo_boundary hp
    rw [← hm]
    exact existsUnique_threefoldVectors (by rw [hi.2.1, finrank_euclideanSpace_fin])
      hi.1.isEmbedding.injective (structureAt_structureAt (hJ0 p) _) (hr p m) e
  obtain ⟨d, r₂, y, w, hw⟩ := exists_isSolutionFamily (isFlatSet_range
    (FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1)) hsf hj' hus hT hon
  have hw0 : w 0 = u.toFun := hw.apply_zero.2
  have hy0 : y 0 = 0 := hw.apply_zero.1
  obtain ⟨H, r₃, hr₃, hr₃₂, hH⟩ := exists_isMarking hw.pos hw.contMDiffOn hQf hQi fun q hq => by
    rw [hw0]
    exact hQd hq
  have hcont (p : u.carrier) : ContinuousAt
      (fun x : ((Fin k → ℝ) × (Fin d → ℝ)) × u.carrier => w x.1 x.2) (0, p) :=
    (hw.contMDiffOn.contMDiffAt (prod_mem_nhds (ball_mem_nhds _ hw.pos) univ_mem)).continuousAt
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have h1 := eventually_forall_exists_ne hcont (hw0 ▸ u.isBare)
  have h2 := IsSheetFamily.eventually (J' := J') hcont
    (hw.contDiffOn.continuousOn.continuousAt (ball_mem_nhds _ hw.pos)) (hy0.symm ▸ hJ)
      (hy0.symm ▸ hw0.symm ▸ hJ')
  obtain ⟨r₄, hr₄, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  let r := min r₁ (min r₃ r₄)
  have hr : 0 < r := lt_min hj.pos (lt_min hr₃ hr₄)
  have hr1 : r ≤ r₁ := min_le_left _ _
  have hr3 : r ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ r₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hw' := hw.mono hr (hr3.trans hr₃₂)
  have hj'' := hj.mono hr hr1
  have hv (x : (Fin k → ℝ) × (Fin d → ℝ)) (hx : x ∈ ball 0 r) : ∃ (v : BareMap (range i))
      (θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier), Straightens (j x.1) θ ∧ v.toFun ∘ θ = w x := by
    obtain ⟨T, _, _, _, θ, hθ⟩ := hj''.exists_surface x.1 ((ball_prod_same _ _ _).ge hx).1
    have := θ.toHomeomorph.compactSpace
    have hx' := hw'.isMapSolution x hx
    refine ⟨{
      carrier := T
      toFun := w x ∘ θ.symm
      continuous_toFun := hx'.contMDiff.continuous.comp θ.symm.continuous
      mapsTo_boundary := fun q hq => hx'.mapsTo
        ((BorderedRiemannSurface.apply_mem_boundary_iff θ.symm q).2 hq)
      isBare := fun q => ?_ }, θ, hθ, funext fun p => congrArg (w x) (θ.symm_apply_apply p)⟩
    obtain ⟨p, hp, hpq⟩ := (h3 x (ball_subset_ball hr4 hx)).1 (θ.symm q)
    refine ⟨θ p, ?_, by simpa using hpq⟩
    simpa using θ.continuous.image_connectedComponent_subset (θ.symm q) ⟨p, hp, rfl⟩
  refine ⟨k, d, Q, r, j, y, w, H, ⟨hQf, hQi, hj'', hw0.symm ▸ hw', hH.mono hr3,
    fun x hx => (h3 x (ball_subset_ball hr4 hx)).2, fun x hx => ?_⟩, hw0, hv⟩
  obtain ⟨v, θ, hθ, hvθ⟩ := hv x hx
  have h4 := (h3 x (ball_subset_ball hr4 hx)).2
  have h5 : v.IsHolomorphic fun q => J' (y x) (θ.symm q) :=
    IsMapSolution.bareMap_isHolomorphic (hvθ ▸ hw'.isMapSolution x hx) hθ
  refine dense_iff_inter_open.2 fun O hO hne => ?_
  obtain ⟨q, hq, -, h⟩ := exists_mem_interior_injective_of_sheets (O := θ.symm ⁻¹' O) (fun q => by
    obtain ⟨O, hO, h, -⟩ := h4.1 (θ.symm q)
    exact h _ (mem_of_mem_nhds hO)) h5 (fun q => by
      have h1 : Tendsto (fun r : v.carrier × X => (y x, θ.symm r.1, r.2)) (𝓝 (q, v.toFun q))
          (𝓝 (y x, θ.symm q, w x (θ.symm q))) :=
        (continuous_const.prodMk ((θ.symm.continuous.comp continuous_fst).prodMk
          continuous_snd)).tendsto' _ _ (by simp [← hvθ])
      exact h1.eventually (h4.2 (θ.symm q))) (hO.preimage θ.symm.continuous)
        (hne.preimage θ.symm.surjective)
  refine ⟨θ.symm q, hq, ?_⟩
  show Injective (curveDeriv (E := E) (w x) (θ.symm q))
  rw [← hvθ, curveDeriv_comp, θ.apply_symm_apply]
  exact h.comp (θ.mfderivToContinuousLinearEquiv (by simp) (θ.symm q)).injective

end BareCurves
