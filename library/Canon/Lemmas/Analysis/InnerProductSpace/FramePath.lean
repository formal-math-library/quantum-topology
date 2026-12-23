import Canon.Lemmas.Analysis.InnerProductSpace.ProjectionTransport
import Canon.Lemmas.Analysis.InnerProductSpace.RangeProjection

/-!
# Frames along paths of planes

A path of planes, given by projections, and a frame at its beginning give frames of all planes of
the path by the partial transports.  Conversely a path of injective maps gives a path of planes,
whose transport is homotopic to the comparison of the maps at the two ends.

For an isometric embedding `e` orthogonal to everything in sight, the paths `A` of frames are all
homotopic, relative to their ends, to the path that goes from `A 0` to `e`, waits and comes back
to `A 1`: both are sides of the square `(w, τ) ↦ (1 - w) A τ + w e`.

## Main definitions and results

* `ProjectionPath.partialTransport γ τ`: the transport along the path up to the time `τ`.
* `ProjectionPath.frameAlong γ L`: the frames along a path whose transport is read by `L`.
* `ProjectionPath.frameTransport A τ`: the homotopy from the identity to the transport of the
  planes of `A`, read in the frame at the end.
* `ProjectionPath.detour e A₀ A₁` and `ProjectionPath.square e A`: the path through `e` and the
  homotopy to it.
-/

open ContinuousLinearMap RangeProjection

open scoped InnerProductSpace

namespace ProjectionPath

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The transport along a path up to the time `τ`. -/
noncomputable def partialTransport (γ : unitInterval → V →L[ℝ] V) (τ : unitInterval) : V →L[ℝ] V :=
  transport fun t => γ (τ * t)

variable {γ : unitInterval → V →L[ℝ] V}

/-- Up to time `0` the transport is the initial projection. -/
theorem partialTransport_zero (hP : ∀ t, IsIdempotentElem (γ t)) :
    partialTransport γ 0 = γ 0 := by
  simp only [partialTransport, zero_mul]
  exact transport_const (hP 0)

/-- Up to time `1` it is the transport. -/
theorem partialTransport_one : partialTransport γ 1 = transport γ := by
  simp only [partialTransport, one_mul]

/-- It lands in the plane at the time. -/
theorem apply_partialTransport (hγ : Continuous γ) (hP : ∀ t, IsIdempotentElem (γ t))
    (τ : unitInterval) (v : V) : γ τ (partialTransport γ τ v) = partialTransport γ τ v := by
  have h := apply_transport (γ := fun t => γ (τ * t)) (hγ.comp (continuous_const.mul continuous_id))
    (fun _ => hP _) v
  simpa only [partialTransport, mul_one] using! h

/-- It is injective on the initial plane. -/
theorem partialTransport_eq_zero (hγ : Continuous γ) (hP : ∀ t, IsIdempotentElem (γ t))
    (τ : unitInterval) {v : V} (hv : γ 0 v = v) (h : partialTransport γ τ v = 0) : v = 0 :=
  transport_eq_zero (γ := fun t => γ (τ * t)) (hγ.comp (continuous_const.mul continuous_id))
    (fun _ => hP _) (by simpa only [mul_zero] using! hv) h

/-- It is continuous in a parameter of the path and the time together. -/
theorem continuous_partialTransport {X : Type*} [TopologicalSpace X]
    {Γ : X → unitInterval → V →L[ℝ] V} (hΓ : Continuous ↿Γ)
    (hP : ∀ x t, IsIdempotentElem (Γ x t)) :
    Continuous fun p : X × unitInterval => partialTransport (Γ p.1) p.2 :=
  continuous_transport (Γ := fun (p : X × unitInterval) t => Γ p.1 (p.2 * t))
    (hΓ.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).mul continuous_snd))) fun p _ => hP p.1 _

variable [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- For a reading `L` of the end plane, the frames of the planes along the path that the
transport carries to the inverse of `L`. -/
noncomputable def frameAlong (γ : unitInterval → V →L[ℝ] V) (L : V →L[ℝ] W) (τ : unitInterval) :
    W →L[ℝ] V :=
  (partialTransport γ τ).comp (rightInv (L.comp ((transport γ).comp (γ 0))))

/-- For a path `A` of injective maps, the transport of their planes up to `τ` applied to `A 0`
and read in `A τ`. -/
noncomputable def frameTransport (A : unitInterval → W →L[ℝ] V) (τ : unitInterval) : W →L[ℝ] W :=
  (leftInv (A τ)).comp ((partialTransport (fun t => proj (A t)) τ).comp (A 0))

section Along

variable {L : V →L[ℝ] W}

/-- The reading of the transport on the initial plane is surjective. -/
theorem injective_adjoint_reading (hγ : Continuous γ) (hP : ∀ t, IsStarProjection (γ t))
    (hd : Module.finrank ℝ (γ 0).range = Module.finrank ℝ W)
    (hL : ∀ v, γ 1 v = v → L v = 0 → v = 0) :
    Function.Injective (adjoint (L.comp ((transport γ).comp (γ 0)))) := by
  set M := L.comp ((transport γ).comp (γ 0)) with hM
  have hinj : Function.Injective (M.toLinearMap.comp (γ 0).range.subtype) :=
    (injective_iff_map_eq_zero _).2 fun ⟨v, hv⟩ h => by
      obtain ⟨u, rfl⟩ := hv
      have h0 : γ 0 (γ 0 u) = γ 0 u := DFunLike.congr_fun (hP 0).isIdempotentElem u
      refine Subtype.ext (transport_eq_zero hγ (fun t => (hP t).isIdempotentElem) h0
        (hL _ (apply_transport hγ (fun t => (hP t).isIdempotentElem) _) ?_))
      have h' : L (transport γ (γ 0 (γ 0 u))) = 0 := h
      rwa [h0] at h'
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj
  refine (injective_iff_map_eq_zero _).2 fun w hw => inner_self_eq_zero (𝕜 := ℝ).1 ?_
  obtain ⟨v, hv⟩ := hsurj w
  nth_rw 2 [← hv]
  change ⟪w, M v.1⟫_ℝ = 0
  rw [← adjoint_inner_left, hw, inner_zero_left]

variable (hγ : Continuous γ) (hP : ∀ t, IsStarProjection (γ t))
  (hd : Module.finrank ℝ (γ 0).range = Module.finrank ℝ W)
  (hL : ∀ v, γ 1 v = v → L v = 0 → v = 0)

include hγ hP hd hL

omit hγ hd hL in
/-- The frame at the beginning lies in the initial plane. -/
theorem apply_frameAlong_zero (w : W) :
    γ 0 (rightInv (L.comp ((transport γ).comp (γ 0))) w) =
      rightInv (L.comp ((transport γ).comp (γ 0))) w := by
  have h : (γ 0).comp (rightInv (L.comp ((transport γ).comp (γ 0)))) =
      rightInv (L.comp ((transport γ).comp (γ 0))) := by
    have hs : adjoint (γ 0) = γ 0 := (hP 0).isSelfAdjoint.adjoint_eq
    simp only [rightInv, leftInv, adjoint_comp, adjoint_adjoint, hs,
      ← ContinuousLinearMap.comp_assoc, (show (γ 0).comp (γ 0) = γ 0 from (hP 0).isIdempotentElem)]
  exact DFunLike.congr_fun h w

/-- The end reads as the identity. -/
theorem comp_frameAlong_one : L.comp (frameAlong γ L 1) = 1 := by
  refine ContinuousLinearMap.ext fun w => ?_
  have h := DFunLike.congr_fun (comp_rightInv (injective_adjoint_reading hγ hP hd hL)) w
  change L (transport γ (γ 0 (rightInv (L.comp ((transport γ).comp (γ 0))) w))) = w at h
  rw [apply_frameAlong_zero hP] at h
  rw [ContinuousLinearMap.comp_apply, frameAlong, partialTransport_one]
  exact h

omit hd hL in
/-- The frames lie in the planes. -/
theorem apply_frameAlong (τ : unitInterval) (w : W) :
    γ τ (frameAlong γ L τ w) = frameAlong γ L τ w :=
  apply_partialTransport hγ (fun t => (hP t).isIdempotentElem) τ _

/-- The frames are injective. -/
theorem injective_frameAlong (τ : unitInterval) : Function.Injective (frameAlong γ L τ) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h0 := partialTransport_eq_zero hγ (fun t => (hP t).isIdempotentElem) τ
    (apply_frameAlong_zero hP w) hw
  have h := DFunLike.congr_fun (comp_frameAlong_one hγ hP hd hL) w
  rw [ContinuousLinearMap.comp_apply, frameAlong, ContinuousLinearMap.comp_apply, h0, map_zero,
    map_zero] at h
  exact h.symm

/-- Their planes are those of the path. -/
theorem proj_frameAlong (hd' : ∀ t, Module.finrank ℝ (γ t).range = Module.finrank ℝ W)
    (τ : unitInterval) : proj (frameAlong γ L τ) = γ τ :=
  proj_eq (injective_frameAlong hγ hP hd hL τ) (hP τ) (hd' τ)
    (ContinuousLinearMap.ext (apply_frameAlong hγ hP τ))

omit hγ hP hd hL

/-- The frames are continuous in a parameter and the time. -/
theorem continuous_frameAlong {X : Type*} [TopologicalSpace X]
    {Γ : X → unitInterval → V →L[ℝ] V} {L : V →L[ℝ] W} (hΓ : Continuous ↿Γ)
    (hP : ∀ x t, IsStarProjection (Γ x t))
    (hd : ∀ x, Module.finrank ℝ (Γ x 0).range = Module.finrank ℝ W)
    (hL : ∀ x v, Γ x 1 v = v → L v = 0 → v = 0) :
    Continuous fun p : X × unitInterval => frameAlong (Γ p.1) L p.2 := by
  have hc : ∀ x, Continuous (Γ x) := fun x =>
    hΓ.comp (continuous_const.prodMk continuous_id)
  have hM : Continuous fun x => adjoint (L.comp ((transport (Γ x)).comp (Γ x 0))) :=
    adjoint.continuous.comp (continuous_const.clm_comp
      ((continuous_transport hΓ fun x t => (hP x t).isIdempotentElem).clm_comp
        (hΓ.comp (continuous_id.prodMk continuous_const))))
  exact (continuous_partialTransport hΓ fun x t => (hP x t).isIdempotentElem).clm_comp
    ((adjoint.continuous.comp (continuous_leftInv hM fun x =>
      injective_adjoint_reading (hc x) (hP x) (hd x) (hL x))).comp continuous_fst)

end Along

section Transport

variable {A : unitInterval → W →L[ℝ] V} (hA : Continuous A) (hi : ∀ t, Function.Injective (A t))

include hA hi

omit hA in
/-- At time `0` the comparison is the identity. -/
theorem frameTransport_zero : frameTransport A 0 = 1 := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [frameTransport, partialTransport_zero fun t => (isStarProjection_proj (hi t)).isIdempotentElem]
  simp [proj_apply (hi 0), leftInv_apply (hi 0)]

omit hA hi in
/-- At time `1` it is the transport read in the last frame. -/
theorem frameTransport_one :
    frameTransport A 1 = (leftInv (A 1)).comp ((transport fun t => proj (A t)).comp (A 0)) := by
  rw [frameTransport, partialTransport_one]

/-- The comparison is injective. -/
theorem injective_frameTransport (τ : unitInterval) : Function.Injective (frameTransport A τ) := by
  have hc : Continuous fun t => proj (A t) := continuous_proj hA hi
  have hP : ∀ t, IsIdempotentElem (proj (A t)) :=
    fun t => (isStarProjection_proj (hi t)).isIdempotentElem
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h1 := apply_partialTransport hc hP τ (A 0 w)
  rw [RangeProjection.proj, ContinuousLinearMap.comp_apply] at h1
  change leftInv (A τ) (partialTransport (fun t => proj (A t)) τ (A 0 w)) = 0 at hw
  rw [hw, map_zero] at h1
  exact (injective_iff_map_eq_zero _).1 (hi 0) w
    (partialTransport_eq_zero hc hP τ (proj_apply (hi 0) w) h1.symm)

omit hA hi

/-- The comparison is continuous in a parameter and the time. -/
theorem continuous_frameTransport {X : Type*} [TopologicalSpace X]
    {A : X → unitInterval → W →L[ℝ] V} (hA : Continuous ↿A)
    (hi : ∀ x t, Function.Injective (A x t)) :
    Continuous fun p : X × unitInterval => frameTransport (A p.1) p.2 :=
  (continuous_leftInv hA fun p => hi p.1 p.2).clm_comp
    ((continuous_partialTransport (continuous_proj hA fun p => hi p.1 p.2)
      fun x t => (isStarProjection_proj (hi x t)).isIdempotentElem).clm_comp
        (hA.comp (continuous_fst.prodMk continuous_const)))

end Transport

/-- The height of the detour: up to `1` in the first third, down again in the last. -/
noncomputable def height (t : unitInterval) : ℝ :=
  min 1 (min (3 * t) (3 - 3 * t))

/-- The time of the detour: it runs in the middle third. -/
noncomputable def middle (t : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (3 * t - 1)

/-- The detour from `A₀` through `e` to `A₁`. -/
noncomputable def detour (e A₀ A₁ : W →L[ℝ] V) (t : unitInterval) : W →L[ℝ] V :=
  (1 - height t) • ((1 - (middle t : ℝ)) • A₀ + (middle t : ℝ) • A₁) + height t • e

/-- The homotopy from a path `A` of frames, at `u = 0`, to its detour, at `u = 1`. -/
noncomputable def square (e : W →L[ℝ] V) (A : unitInterval → W →L[ℝ] V) (u t : unitInterval) :
    W →L[ℝ] V :=
  (1 - u * height t) •
      A (Set.projIcc 0 1 zero_le_one ((1 - (u : ℝ)) * t + u * (middle t : ℝ))) +
    ((u : ℝ) * height t) • e

section Square

variable {e : W →L[ℝ] V} {A : unitInterval → W →L[ℝ] V}

/-- The height is continuous. -/
@[fun_prop]
theorem continuous_height : Continuous height := by
  unfold height
  fun_prop

/-- The time of the detour is continuous. -/
@[fun_prop]
theorem continuous_middle : Continuous middle :=
  continuous_projIcc.comp (by fun_prop)

/-- The height is in `[0, 1]`. -/
theorem height_mem (t : unitInterval) : height t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_min (by linarith [t.2.1]) (by linarith [t.2.2])), min_le_left _ _⟩

/-- Where the time of the detour is neither `0` nor `1` the height is `1`. -/
theorem height_eq_one_or (t : unitInterval) : height t = 1 ∨ middle t = 0 ∨ middle t = 1 := by
  rcases le_or_gt (3 * (t : ℝ) - 1) 0 with h | h
  · exact Or.inr (Or.inl (Set.projIcc_of_le_left _ h))
  rcases le_or_gt 1 (3 * (t : ℝ) - 1) with h' | h'
  · exact Or.inr (Or.inr (Set.projIcc_of_right_le _ h'))
  exact Or.inl (min_eq_left (le_min (by linarith) (by linarith)))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The detour begins at `A₀`. -/
theorem detour_zero (e A₀ A₁ : W →L[ℝ] V) : detour e A₀ A₁ 0 = A₀ := by
  simp [detour, height, middle, Set.projIcc_of_le_left]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The detour ends at `A₁`. -/
theorem detour_one (e A₀ A₁ : W →L[ℝ] V) : detour e A₀ A₁ 1 = A₁ := by
  norm_num [detour, height, middle, Set.projIcc_of_right_le]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The homotopy begins with the path. -/
theorem square_zero (t : unitInterval) : square e A 0 t = A t := by
  simp [square]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The homotopy ends with the detour. -/
theorem square_one (t : unitInterval) : square e A 1 t = detour e (A 0) (A 1) t := by
  rcases height_eq_one_or t with h | h | h <;> simp [square, detour, h]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The homotopy fixes the beginning. -/
theorem square_at_zero (u : unitInterval) : square e A u 0 = A 0 := by
  simp [square, height, middle, Set.projIcc_of_le_left]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The homotopy fixes the end. -/
theorem square_at_one (u : unitInterval) : square e A u 1 = A 1 := by
  norm_num [square, height, middle, Set.projIcc_of_right_le]

/-- A map with a component along `e` is injective. -/
theorem injective_add_of_orthogonal {B : W →L[ℝ] V} {a b : ℝ} (hb : b ≠ 0 ∨ a = 1)
    (he : (adjoint e).comp e = 1) (hB : (adjoint e).comp B = 0) (hBi : b = 0 → Function.Injective B) :
    Function.Injective (a • B + b • e) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  by_cases h : b = 0
  · obtain rfl : a = 1 := hb.resolve_left fun hb' => hb' h
    exact (injective_iff_map_eq_zero _).1 (hBi h) w (by simpa [h] using hw)
  · have h' := congrArg (adjoint e) hw
    have h1 : adjoint e (B w) = 0 := DFunLike.congr_fun hB w
    have h2 : adjoint e (e w) = w := DFunLike.congr_fun he w
    simpa [h1, h2, h] using h'

/-- The detour is injective. -/
theorem injective_detour {A₀ A₁ : W →L[ℝ] V} (he : (adjoint e).comp e = 1)
    (h₀ : (adjoint e).comp A₀ = 0) (h₁ : (adjoint e).comp A₁ = 0) (hi₀ : Function.Injective A₀)
    (hi₁ : Function.Injective A₁) (t : unitInterval) : Function.Injective (detour e A₀ A₁ t) := by
  refine injective_add_of_orthogonal ?_ he (by simp [comp_add, h₀, h₁]) fun h => ?_
  · rcases eq_or_ne (height t) 0 with h | h
    · exact Or.inr (by rw [h, sub_zero])
    · exact Or.inl h
  rcases height_eq_one_or t with h' | h' | h'
  · exact absurd (h'.symm.trans h) one_ne_zero
  · simpa [h'] using hi₀
  · simpa [h'] using hi₁

/-- The homotopy is injective. -/
theorem injective_square (he : (adjoint e).comp e = 1) (hA : ∀ τ, (adjoint e).comp (A τ) = 0)
    (hi : ∀ τ, Function.Injective (A τ)) (u t : unitInterval) :
    Function.Injective (square e A u t) := by
  refine injective_add_of_orthogonal ?_ he (hA _) fun _ => hi _
  rcases eq_or_ne ((u : ℝ) * height t) 0 with h | h
  · exact Or.inr (by rw [h, sub_zero])
  · exact Or.inl h

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The detour is continuous in a parameter and the time. -/
theorem continuous_detour {X : Type*} [TopologicalSpace X] {e : W →L[ℝ] V}
    {A₀ A₁ : X → W →L[ℝ] V} (h₀ : Continuous A₀) (h₁ : Continuous A₁) :
    Continuous fun p : X × unitInterval => detour e (A₀ p.1) (A₁ p.1) p.2 := by
  unfold detour
  fun_prop

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The homotopy is continuous in a parameter and both times. -/
theorem continuous_square {X : Type*} [TopologicalSpace X] {e : W →L[ℝ] V}
    {A : X → unitInterval → W →L[ℝ] V} (hA : Continuous ↿A) :
    Continuous fun p : X × unitInterval × unitInterval => square e (A p.1) p.2.1 p.2.2 := by
  have hA' := hA.comp (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one' ℝ)).comp
    (show Continuous fun p : X × unitInterval × unitInterval =>
      (1 - (p.2.1 : ℝ)) * p.2.2 + p.2.1 * (middle p.2.2 : ℝ) by fun_prop)))
  unfold square
  exact ((by fun_prop : Continuous fun p : X × unitInterval × unitInterval =>
    1 - (p.2.1 : ℝ) * height p.2.2).smul hA').add
      ((by fun_prop : Continuous fun p : X × unitInterval × unitInterval =>
        (p.2.1 : ℝ) * height p.2.2).smul continuous_const)

end Square

section Isometry

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  (φ : V →ₗᵢ[ℝ] V')

/-- The planes of the images under an isometric embedding. -/
theorem proj_comp_isometry (A : W →L[ℝ] V) :
    RangeProjection.proj (φ.toContinuousLinearMap.comp A) = conj φ (RangeProjection.proj A) :=
  RangeProjection.proj_comp A φ

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ W] in
/-- The detour commutes with linear maps. -/
theorem comp_detour (f : V →L[ℝ] V') (e A₀ A₁ : W →L[ℝ] V) (t : unitInterval) :
    detour (f.comp e) (f.comp A₀) (f.comp A₁) t = f.comp (detour e A₀ A₁ t) := by
  simp [detour, comp_add]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ W] in
/-- The homotopy to the detour commutes with linear maps. -/
theorem comp_square (f : V →L[ℝ] V') (e : W →L[ℝ] V) (A : unitInterval → W →L[ℝ] V)
    (u t : unitInterval) :
    square (f.comp e) (fun τ => f.comp (A τ)) u t = f.comp (square e A u t) := by
  simp [square, comp_add]

omit [FiniteDimensional ℝ W] in
/-- The partial transports commute with isometric embeddings. -/
theorem partialTransport_conj (γ : unitInterval → V →L[ℝ] V) (τ : unitInterval) :
    partialTransport (fun t => conj φ (γ t)) τ = conj φ (partialTransport γ τ) :=
  transport_conj φ fun t => γ (τ * t)

/-- The frames along a path commute with isometric embeddings. -/
theorem frameAlong_conj (γ : unitInterval → V →L[ℝ] V) (L : V' →L[ℝ] W) (τ : unitInterval) :
    frameAlong (fun t => conj φ (γ t)) L τ =
      φ.toContinuousLinearMap.comp (frameAlong γ (L.comp φ.toContinuousLinearMap) τ) := by
  have h : L.comp ((conj φ (transport γ)).comp (conj φ (γ 0))) =
      ((L.comp φ.toContinuousLinearMap).comp ((transport γ).comp (γ 0))).comp
        (adjoint φ.toContinuousLinearMap) := by
    ext v
    simp [conj, adjoint_apply_apply]
  have hr : rightInv (((L.comp φ.toContinuousLinearMap).comp ((transport γ).comp (γ 0))).comp
        (adjoint φ.toContinuousLinearMap)) = φ.toContinuousLinearMap.comp
      (rightInv ((L.comp φ.toContinuousLinearMap).comp ((transport γ).comp (γ 0)))) := by
    rw [rightInv, rightInv, adjoint_comp, adjoint_adjoint, leftInv_comp_isometry, adjoint_comp,
      adjoint_adjoint]
  rw [frameAlong, frameAlong, partialTransport_conj, transport_conj, h, hr]
  ext v
  simp [conj, adjoint_apply_apply]

/-- The comparison of frames does not see an isometric embedding. -/
theorem frameTransport_isometry (A : unitInterval → W →L[ℝ] V) (τ : unitInterval) :
    frameTransport (fun t => φ.toContinuousLinearMap.comp (A t)) τ = frameTransport A τ := by
  rw [frameTransport, frameTransport, leftInv_comp_isometry]
  simp only [proj_comp_isometry, partialTransport_conj]
  ext v
  simp [conj, adjoint_apply_apply]

end Isometry

end ProjectionPath
