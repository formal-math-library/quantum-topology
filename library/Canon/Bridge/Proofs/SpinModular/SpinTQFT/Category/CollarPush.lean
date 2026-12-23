/-
A family of maps that pushes a collar into the manifold.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Absorption

/-!
# Pushing a collar inwards

A collar `c : Y × [0, ∞) → W` of a compact `Y` gives a smooth family of maps `W → W` from the
identity to the map that moves `c (y, r)` to `c (y, stretch r)` and fixes the other points.  At
every time the differentials are bijective, so the maps preserve every orientation.

## Main definitions

* `Canon.Manifold.collarPush c τ`: the family.

## Main results

* `Canon.Manifold.contMDiff_collarPush`, `preserves_collarPush`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Manifold

section Family

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

private theorem carriesOrientation_iff_of_conj (a : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    {w w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {L L' : E →L[ℝ] E'}
    (B : E' ≃ₗ[ℝ] E') (hB : _root_.Orientation.map (Fin (finrank ℝ E')) B w = w')
    (h : ∀ v, L' v = B (L v)) :
    CarriesOrientation (E := E) (E' := E') a w L ↔
      CarriesOrientation (E := E) (E' := E') a w' L' := by
  have hB' : _root_.Orientation.map (Fin (finrank ℝ E')) B.symm w' = w := by
    rw [← _root_.Orientation.map_symm]
    exact (Equiv.symm_apply_eq _).2 hB.symm
  have h' : ∀ v, L ((LinearEquiv.refl ℝ E) v) = B.symm (L' v) := fun v => by
    rw [LinearEquiv.refl_apply, h, LinearEquiv.symm_apply_apply]
  constructor
  · intro hL
    exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B.symm
      (by rw [_root_.Orientation.map_refl] <;> rfl) hB' hL h'
  · intro hL
    exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B
      (by rw [_root_.Orientation.map_refl] <;> rfl) hB hL (fun v => h v)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private theorem bijective_of_conj {L L' : E →L[ℝ] E'} (B : E' ≃ₗ[ℝ] E')
    (h : ∀ v, L' v = B (L v)) (hL : Function.Bijective L) : Function.Bijective L' := by
  have e : (L' : E → E') = fun v => B (L v) := funext h
  rw [e]
  exact B.bijective.comp hL

private theorem eventually_carriesOrientation_iff
    (a : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (w : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))) {L : ℝ → E →L[ℝ] E'} {A : E →L[ℝ] E'}
    {t₀ : ℝ} (hL : ContinuousAt L t₀) (h₀ : L t₀ = A) (hA : Function.Bijective A) :
    ∀ᶠ t in 𝓝 t₀, Function.Bijective (L t) →
      (CarriesOrientation (E := E) (E' := E') a w (L t) ↔
        CarriesOrientation (E := E) (E' := E') a w A) := by
  let e : E ≃ₗ[ℝ] E' := LinearEquiv.ofBijective (A : E →ₗ[ℝ] E') hA
  let S : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symm : E' →ₗ[ℝ] E)
  have hS : ∀ v, S (A v) = v := fun v => e.symm_apply_apply v
  have hS' : ∀ v, A (S v) = v := fun v => e.apply_symm_apply v
  have hc₁ : Continuous fun K : E →L[ℝ] E' => K.comp S :=
    continuous_id.clm_comp continuous_const
  have hc : Continuous fun K : E →L[ℝ] E' => (K.comp S).det :=
    ContinuousLinearMap.continuous_det.comp hc₁
  have hid : A.comp S = ContinuousLinearMap.id ℝ E' := ContinuousLinearMap.ext hS'
  have h1 : (A.comp S).det = 1 := by
    rw [hid]
    exact LinearMap.det_id
  have hpos : 0 < (A.comp S).det := by
    rw [h1]
    exact one_pos
  have h2 : {K : E →L[ℝ] E' | 0 < (K.comp S).det} ∈ 𝓝 (L t₀) := by
    rw [h₀]
    exact (isOpen_lt continuous_const hc).mem_nhds hpos
  filter_upwards [hL.preimage_mem_nhds h2] with t ht hb
  let R : E' ≃ₗ[ℝ] E' := e.symm.trans (LinearEquiv.ofBijective (L t : E →ₗ[ℝ] E') hb)
  have hR : (R : E' →ₗ[ℝ] E') = (((L t).comp S : E' →L[ℝ] E') : E' →ₗ[ℝ] E') :=
    LinearMap.ext fun v => rfl
  have hmap : _root_.Orientation.map (Fin (finrank ℝ E')) R w = w :=
    (_root_.Orientation.map_eq_iff_det_pos w R (Fintype.card_fin _)).2 (by rw [hR]; exact ht)
  exact (carriesOrientation_iff_of_conj a (L := A) (L' := L t) R hmap
    fun v => (congrArg (L t) (hS v)).symm).symm

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- For a family of maps `f t` which is jointly `C¹` with bijective differentials at `x₀`,
preserving orientation at `x₀` is locally constant in the parameter. -/
private theorem eventually_preservesAt_iff {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f t₀) x₀) := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have h3 := eventually_carriesOrientation_iff (E := E) (E' := E') (o.toFun x₀)
    (o'.toFun (f t₀ x₀))
    (L := inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀)
    (A := mfderiv I I' (f t₀) x₀) hD hD₀ (hbij t₀)
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t ((LinearEquiv.refl ℝ E) v) =
      B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  have hb := bijective_of_conj (E := E) (E' := E') (L := mfderiv I I' (f t) x₀)
    (L' := inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t) B' (fun v => hDx v) (hbij t)
  have hi := carriesOrientation_iff_of_conj (E := E) (E' := E') (o.toFun x₀)
    (w := o'.toFun (f t x₀)) (w' := o'.toFun (f t₀ x₀)) (L := mfderiv I I' (f t) x₀)
    (L' := inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t) B' hB'o (fun v => hDx v)
  exact Iff.intro (fun h => (ht3 hb).1 (hi.1 h)) (fun h => hi.2 ((ht3 hb).2 h))

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have key : ∀ s, ∀ᶠ r in 𝓝 s, (o.PreservesAt o' (f r) x₀ ↔ o.PreservesAt o' (f s) x₀) :=
    fun s => eventually_preservesAt_iff (hf s) hbij
  have ho : IsOpen {s : ℝ | o.PreservesAt o' (f s) x₀} := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [key s] with r h
    exact h.2 hs
  have hc : IsOpen {s : ℝ | o.PreservesAt o' (f s) x₀}ᶜ := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [key s] with r h
    exact fun h' => hs (h.1 h')
  have hu : {s : ℝ | o.PreservesAt o' (f s) x₀} = Set.univ :=
    IsClopen.eq_univ ⟨⟨hc⟩, ho⟩ ⟨t₀, h₀⟩
  exact Set.eq_univ_iff_forall.1 hu t

end Family

end Manifold

namespace Canon.Manifold

/-- The height at time `τ` of the point that starts at height `r`. -/
def collarPushHeight (τ r : ℝ) : ℝ :=
  (1 - Real.smoothTransition τ) * r + Real.smoothTransition τ * stretch r

theorem contDiff_collarPushHeight : ContDiff ℝ ∞ fun q : ℝ × ℝ => collarPushHeight q.1 q.2 := by
  unfold collarPushHeight
  exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
    contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_stretch.comp contDiff_snd))

theorem collarPushHeight_nonneg (τ : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ collarPushHeight τ r := by
  have h := strictMono_stretch.monotone hr
  rw [stretch_of_le zero_le_one] at h
  exact add_nonneg (mul_nonneg (by linarith [Real.smoothTransition.le_one τ]) hr)
    (mul_nonneg (Real.smoothTransition.nonneg τ) (by linarith))

theorem collarPushHeight_of_ge (τ : ℝ) {r : ℝ} (hr : 5 ≤ r) : collarPushHeight τ r = r := by
  rw [collarPushHeight, stretch_of_ge hr]
  ring

theorem collarPushHeight_of_le (τ : ℝ) {r : ℝ} (hr : r ≤ 1) :
    collarPushHeight τ r = r + Real.smoothTransition τ := by
  rw [collarPushHeight, stretch_of_le hr]
  ring

@[simp]
theorem collarPushHeight_zero_left (r : ℝ) : collarPushHeight 0 r = r := by
  simp [collarPushHeight]

@[simp]
theorem collarPushHeight_one_left (r : ℝ) : collarPushHeight 1 r = stretch r := by
  simp [collarPushHeight]

theorem exists_hasDerivAt_collarPushHeight (τ r : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (collarPushHeight τ) d r := by
  have hs : HasDerivAt stretch (deriv stretch r) r :=
    ((contDiff_stretch.differentiable (by norm_num)) r).hasDerivAt
  refine ⟨(1 - Real.smoothTransition τ) * 1 + Real.smoothTransition τ * deriv stretch r, ?_,
    ((hasDerivAt_id r).const_mul (1 - Real.smoothTransition τ)).add
      (hs.const_mul (Real.smoothTransition τ))⟩
  rcases (Real.smoothTransition.nonneg τ).lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith [Real.smoothTransition.le_one τ]) zero_le_one)
      (mul_pos h (deriv_stretch_pos r))
  · rw [← h]
    norm_num

/-- The family on the half line. -/
def halfLinePush (τ : ℝ) (z : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  halfLineMk (collarPushHeight τ (halfLineCoord z))

theorem halfLineCoord_halfLinePush (τ : ℝ) (z : EuclideanHalfSpace 1) :
    halfLineCoord (halfLinePush τ z) = collarPushHeight τ (halfLineCoord z) := by
  rw [halfLinePush, halfLineCoord_mk,
    max_eq_left (collarPushHeight_nonneg τ (halfLineCoord_nonneg z))]

theorem contMDiff_halfLinePush :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
      fun q : ℝ × EuclideanHalfSpace 1 => halfLinePush q.1 q.2 := by
  have h : ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      fun q : ℝ × EuclideanHalfSpace 1 => collarPushHeight q.1 (halfLineCoord q.2) :=
    contDiff_collarPushHeight.comp_contMDiff
      (contMDiff_fst.prodMk_space (contMDiff_halfLineCoord.comp contMDiff_snd))
  exact contMDiffOn_halfLineMk.comp_contMDiff h fun q =>
    collarPushHeight_nonneg q.1 (halfLineCoord_nonneg q.2)

theorem bijective_mfderiv_halfLinePush (τ : ℝ) (z : EuclideanHalfSpace 1) :
    Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfLinePush τ) z) := by
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_collarPushHeight τ (halfLineCoord z)
  have hk : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (halfLinePush τ) z :=
    ((contMDiff_halfLinePush.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
      (by simp)) z
  have hc : ∀ w : EuclideanHalfSpace 1, HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord w
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := fun w =>
    _root_.Manifold.hasMFDerivAt_halfLineCoord w
  have h₁ := (hd'.hasFDerivAt.hasMFDerivAt.comp z (hc z)).mfderiv
  rw [show collarPushHeight τ ∘ halfLineCoord = halfLineCoord ∘ halfLinePush τ from
    funext fun w => (halfLineCoord_halfLinePush τ w).symm,
    mfderiv_comp z (hc _).mdifferentiableAt hk, (hc _).mfderiv] at h₁
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfLinePush τ) z
  have h : ∀ v, L v 0 = v 0 * d := fun v => DFunLike.congr_fun h₁ v
  have hi : Injective L.toLinearMap := by
    intro v w e
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    have e' : L v 0 = L w 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) e
    rw [h, h] at e'
    exact mul_right_cancel₀ hd.ne' e'
  exact (show Bijective L.toLinearMap from ⟨hi, LinearMap.surjective_of_injective hi⟩)

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {Y W : Type} [TopologicalSpace Y] [ChartedSpace H Y] [TopologicalSpace W] [ChartedSpace H' W]
  {c : Y × EuclideanHalfSpace 1 → W}

/-- The map at time `τ`: the points of the collar pushed inwards, the others fixed. -/
def collarPush (c : Y × EuclideanHalfSpace 1 → W) (τ : ℝ) : W → W :=
  Function.extend c (c ∘ Prod.map id (halfLinePush τ)) id

omit [TopologicalSpace Y] [TopologicalSpace W] in
theorem collarPush_collar (hc : Injective c) (τ : ℝ) (p : Y × EuclideanHalfSpace 1) :
    collarPush c τ (c p) = c (p.1, halfLinePush τ p.2) :=
  hc.extend_apply _ _ _

omit [TopologicalSpace Y] [TopologicalSpace W] in
theorem collarPush_of_notMem (τ : ℝ) {x : W} (hx : x ∉ range c) : collarPush c τ x = x :=
  Function.extend_apply' _ _ _ hx

omit [TopologicalSpace Y] [TopologicalSpace W] in
theorem collarPush_zero (hc : Injective c) : collarPush c 0 = id := funext fun x => by
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    rw [collarPush_collar hc]
    simp [halfLinePush]
  · exact collarPush_of_notMem 0 hx

omit [TopologicalSpace Y] [TopologicalSpace W] in
theorem collarPush_mem_of_mem (hc : Injective c) {U : Set W} (hU : range c ⊆ U) (τ : ℝ) {x : W}
    (hx : x ∈ U) : collarPush c τ x ∈ U := by
  by_cases h : x ∈ range c
  · obtain ⟨p, rfl⟩ := h
    exact hU ⟨_, (collarPush_collar hc τ p).symm⟩
  · rwa [collarPush_of_notMem τ h]

variable [CompactSpace Y] [T2Space W] (hl : IsLocalDiffeomorph (I.prod (𝓡∂ 1)) J ∞ c)
  (hc : Injective c)
include hl hc

/-- Far from the zero section nothing moves. -/
theorem eventually_collarPush_eq {x : W} (hx : x ∉ range c) :
    ∀ᶠ w in 𝓝 x, ∀ τ, collarPush c τ w = w := by
  have hcpt : IsCompact {p : Y × EuclideanHalfSpace 1 | halfLineCoord p.2 ≤ 5} := by
    refine ((isCompact_univ (X := Y)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 5)).image
      continuous_halfLineMk)).of_isClosed_subset
      (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const) ?_
    exact fun p hp => ⟨mem_univ _, _, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩
  filter_upwards [(hcpt.image hl.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
    fun h => hx (image_subset_range _ _ h)] with w hw τ
  by_cases h : w ∈ range c
  · obtain ⟨p, rfl⟩ := h
    have h5 : 5 < halfLineCoord p.2 := not_le.1 fun hle => hw ⟨p, hle, rfl⟩
    rw [collarPush_collar hc, halfLinePush, collarPushHeight_of_ge τ h5.le, halfLineMk_coord]
  · exact collarPush_of_notMem τ h

/-- The family is smooth in the time and the point. -/
theorem contMDiff_collarPush :
    ContMDiff (𝓘(ℝ).prod J) J ∞ fun q : ℝ × W => collarPush c q.1 q.2 := by
  rintro ⟨τ, x⟩
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    let e := (hl p).localInverse
    have hin : ContMDiff (𝓘(ℝ).prod (I.prod (𝓡∂ 1))) J ∞
        fun q : ℝ × (Y × EuclideanHalfSpace 1) => c (q.2.1, halfLinePush q.1 q.2.2) :=
      hl.contMDiff.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
        (contMDiff_halfLinePush.comp
          (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))
    have he : ContMDiffAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod (I.prod (𝓡∂ 1))) ∞
        (fun q : ℝ × W => (q.1, e q.2)) (τ, c p) :=
      contMDiffAt_fst.prodMk (((hl p).localInverse_contMDiffAt).comp (τ, c p) contMDiffAt_snd)
    refine ((hin _).comp (τ, c p) he).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (τ, c p)).eventually
      (e.open_source.mem_nhds (hl p).localInverse_mem_source)] with q hq
    conv_lhs => rw [← (hl p).localInverse_right_inv hq]
    exact collarPush_collar hc _ _
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (τ, x)).eventually
      (eventually_collarPush_eq hl hc hx)] with q hq
    exact hq q.1

/-- Each map of the family is smooth. -/
theorem contMDiff_collarPush_apply (τ : ℝ) : ContMDiff J J ∞ (collarPush c τ) :=
  (contMDiff_collarPush hl hc).comp (contMDiff_const.prodMk contMDiff_id)

theorem bijective_mfderiv_collarPush (τ : ℝ) (x : W) :
    Bijective (mfderiv J J (collarPush c τ) x) := by
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    have hk : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (halfLinePush τ) p.2 :=
      ((contMDiff_halfLinePush.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
        (by simp)) _
    have hC : ∀ q, Bijective (mfderiv (I.prod (𝓡∂ 1)) J c q) := fun q =>
      ((hl q).mfderivToContinuousLinearEquiv (by simp)).bijective
    have hM : MDifferentiableAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1))
        (Prod.map id (halfLinePush τ)) p := mdifferentiableAt_id.prodMap hk
    have e : collarPush c τ ∘ c = c ∘ Prod.map id (halfLinePush τ) :=
      funext (collarPush_collar hc τ)
    have h := mfderiv_comp p
      ((contMDiff_collarPush_apply hl hc τ).mdifferentiable (by simp) (c p))
      (hl.mdifferentiable (by simp) p)
    rw [e, mfderiv_comp p (hl.mdifferentiable (by simp) _) hM,
      mfderiv_prodMap mdifferentiableAt_id hk, mfderiv_id] at h
    have hb := (hC (Prod.map id (halfLinePush τ) p)).comp
      ((Function.bijective_id (α := E)).prodMap (bijective_mfderiv_halfLinePush τ p.2))
    have hb' : Bijective (mfderiv J J (collarPush c τ) (c p) ∘
        mfderiv (I.prod (𝓡∂ 1)) J c p) := by
      rw [← ContinuousLinearMap.coe_comp, ← h]
      exact hb
    exact (hC p).of_comp_iff _ |>.1 hb'
  · have e : collarPush c τ =ᶠ[𝓝 x] id :=
      (eventually_collarPush_eq hl hc hx).mono fun w hw => hw τ
    rw [e.mfderiv_eq, mfderiv_id]
    exact Function.bijective_id

/-- The maps preserve every orientation. -/
theorem preserves_collarPush [FiniteDimensional ℝ E'] [IsManifold J 1 W]
    (o : _root_.Manifold.Orientation J W) (τ : ℝ) : o.Preserves o (collarPush c τ) := fun x =>
  _root_.Manifold.Orientation.PreservesAt.of_family (f := collarPush c) (t₀ := 0)
    (fun t => ((contMDiff_collarPush hl hc).of_le (by simp)).contMDiffAt)
    (fun t => bijective_mfderiv_collarPush hl hc t x)
    (by rw [collarPush_zero hc]; exact _root_.Manifold.Orientation.Preserves.id o x) τ

end Canon.Manifold

end
