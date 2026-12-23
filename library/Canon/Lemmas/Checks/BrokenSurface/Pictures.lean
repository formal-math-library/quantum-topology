/-
The local pictures of a generic projection of a surface-knot.
-/
import Canon.Lemmas.Checks.BrokenSurface.Normal
import Canon.Lemmas.Checks.BrokenSurface.Umbrella
import Canon.Lemmas.Manifold.MorseGeneric

/-!
# The local pictures of a generic projection

The projection of a surface-knot is in general position over a point of three-space exactly when,
in suitable coordinates of the surface and of space, it is over this point empty, one, two or three
of the coordinate planes, or Whitney's umbrella `(u, v², u v)`.  So the singularities of a generic
projection are double points, triple points and branch points.

## Main definitions

* `Checks.BrokenSurface.HasPicture`: the projection over a point is given by model maps.

## Main results

* `Checks.BrokenSurface.isGenericOver_iff_hasPicture`: the characterisation over one point.
* `Checks.BrokenSurface.hasGenericProjection_iff_hasPicture`: over all points.
-/

noncomputable section

open Set Filter Function Module SurfaceKnot
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Checks.BrokenSurface

/-- The three coordinate planes of space. -/
def coordinatePlane : Fin 3 → ℝ × ℝ → E3 :=
  ![fun q => !₂[0, q.1, q.2], fun q => !₂[q.1, 0, q.2], fun q => !₂[q.1, q.2, 0]]

/-- Whitney's umbrella. -/
def umbrella (q : ℝ × ℝ) : E3 := !₂[q.1, q.2 ^ 2, q.1 * q.2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
  [CompactSpace M] [T2Space M] (K : SurfaceKnot M)

/-- Over the point `x` the projection is given by the model maps `f i`: there is one point over `x`
for each `i`, and near these points the projection is `f i`, near the origin, up to local
diffeomorphisms of the surface and of three-space, where that of three-space is the same for all of
them. -/
def HasPicture (x : E3) {n : ℕ} (f : Fin n → ℝ × ℝ → E3) : Prop :=
  ∃ (φ : Fin n → ℝ × ℝ → M) (Φ : E3 → E3), Φ 0 = x ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ 0 ∧
    Injective (fun i => φ i 0) ∧ (∀ b, K.shadow b = x ↔ ∃ i, φ i 0 = b) ∧
    ∀ i, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (φ i) 0 ∧ K.shadow ∘ φ i =ᶠ[𝓝 0] Φ ∘ f i

/-- The projection in the chart at a point is smooth near this point. -/
theorem eventually_contDiffAt_localShadow (a : M) :
    ∀ᶠ q in 𝓝 (extChartAt (𝓡 2) a a), ContDiffAt ℝ ∞ (K.localShadow a) q := by
  have h : ContDiffOn ℝ ∞ (K.toFun ∘ (extChartAt (𝓡 2) a).symm) (extChartAt (𝓡 2) a).target :=
    (K.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
  filter_upwards [(isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target (I := 𝓡 2) a)]
    with q hq
  exact (projection.contDiff.comp_contDiffOn h).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hq)

omit [CompactSpace M] [T2Space M] in
/-- The chart at a point is a local diffeomorphism there, and so is its inverse. -/
theorem isLocalDiffeomorphAt_chart (a : M) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) a) a ∧
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) a).symm (extChartAt (𝓡 2) a a) := by
  have h : extChartAt (𝓡 2) a a ∈ interior (extChartAt (𝓡 2) a).target :=
    mem_interior_iff_mem_nhds.2
      ((isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target (I := 𝓡 2) a))
  refine ⟨(Manifold.extChartAtSymmPartialDiffeomorph a).symm.isLocalDiffeomorphAt _ _ _ ?_,
    Manifold.isLocalDiffeomorphAt_extChartAt_symm a h⟩
  exact ⟨mem_extChartAt_source a, h⟩

section Umbrella

/-- The umbrella in Euclidean coordinates. -/
theorem becomes_umbrella_euclidean :
    Becomes umbrella 0 (fun q : ℝ × ℝ => (q.1, q.2 ^ 2, q.1 * q.2)) 0 := by
  let L : E3 →L[ℝ] ℝ × ℝ × ℝ := (EuclideanSpace.proj 0).prod
    ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))
  refine ⟨id, L, rfl, isLocalDiffeomorphAt_of_injective rfl (Eventually.of_forall fun q =>
    contDiffAt_id) (hasFDerivAt_id _) fun z hz => hz, isLocalDiffeomorphAt_of_injective (by simp)
    (Eventually.of_forall fun q => L.contDiff.contDiffAt) L.hasFDerivAt fun z hz => ?_,
    Eventually.of_forall fun q => rfl⟩
  obtain ⟨h0, h1⟩ := Prod.mk_eq_zero.1 hz
  obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h1
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- The umbrella is a smooth map. -/
theorem contDiff_umbrella : ContDiff ℝ ∞ umbrella := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_fst, contDiff_snd.pow 2, contDiff_fst.mul contDiff_snd]

/-- A parametrisation of the surface gives the germ of the projection in the chart. -/
theorem becomes_localShadow {f : ℝ × ℝ → E3} {φ : ℝ × ℝ → M} {Φ : E3 → E3}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ φ 0)
    (hΦ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ (f 0)) (he : K.shadow ∘ φ =ᶠ[𝓝 0] Φ ∘ f) :
    Becomes f 0 (K.localShadow (φ 0)) (extChartAt (𝓡 2) (φ 0) (φ 0)) := by
  refine ⟨extChartAt (𝓡 2) (φ 0) ∘ φ, Φ, rfl, hφ.comp _ _ (isLocalDiffeomorphAt_chart (φ 0)).1, hΦ,
    he.symm.trans ?_⟩
  filter_upwards [hφ.contMDiffAt.continuousAt.eventually
    (extChartAt_source_mem_nhds (I := 𝓡 2) (φ 0))] with q hq
  exact congrArg K.shadow ((extChartAt (𝓡 2) (φ 0)).left_inv hq).symm

/-- The umbrella takes the origin to the origin. -/
theorem umbrella_zero : umbrella 0 = 0 := by
  ext i
  fin_cases i <;> simp [umbrella]

/-- Over an umbrella that is alone the projection is the umbrella. -/
theorem hasPicture_of_isWhitneyUmbrella {a : M} (ha : K.IsWhitneyUmbrella a)
    (hall : ∀ b, K.shadow b = K.shadow a → b = a) :
    HasPicture K (K.shadow a) fun _ : Fin 1 => umbrella := by
  have hs := eventually_contDiffAt_localShadow K a
  have h : IsUmbrellaAt (K.localShadow a) (extChartAt (𝓡 2) a a) := ha
  have h0 : (extChartAt (𝓡 2) a).symm (extChartAt (𝓡 2) a a) = a := extChartAt_to_inv a
  obtain ⟨φ, Φ, hφ0, hΦ0, hφ, hΦ, he⟩ := ((h.becomes_umbrella (by simp) (by simp) hs).trans
    (becomes_umbrella_euclidean.symm contDiff_umbrella.continuous.continuousAt)
      ).exists_parametrisation hs.self_of_nhds.continuousAt
  have hφa : (extChartAt (𝓡 2) a).symm (φ 0) = a := by rw [hφ0, h0]
  rw [umbrella_zero] at hΦ0 hΦ
  refine ⟨fun _ => (extChartAt (𝓡 2) a).symm ∘ φ, Φ, ?_, hΦ, injective_of_subsingleton _,
    fun b => ⟨fun hb => ⟨0, ?_⟩, ?_⟩, fun _ => ⟨hφ.comp _ _ ?_, he⟩⟩
  · rw [hΦ0]
    exact congrArg K.shadow h0
  · rw [hall b hb]
    exact hφa
  · rintro ⟨i, rfl⟩
    exact congrArg K.shadow hφa
  · rw [hφ0]
    exact (isLocalDiffeomorphAt_chart a).2

/-- Over a point over which it is the umbrella the projection is in general position. -/
theorem isGenericOver_of_hasPicture_umbrella {x : E3}
    (h : HasPicture K x fun _ : Fin 1 => umbrella) : K.IsGenericOver x := by
  obtain ⟨φ, Φ, -, hΦ, -, hall, hφ⟩ := h
  have huniq : ∀ b, K.shadow b = x → b = φ 0 0 := fun b hb => by
    obtain ⟨i, rfl⟩ := (hall b).1 hb
    rw [Subsingleton.elim i 0]
  have hne : ∀ {a b}, a ≠ b → K.shadow a = x → K.shadow b = x → False := fun hab ha hb =>
    hab ((huniq _ ha).trans (huniq _ hb).symm)
  have hW : K.IsWhitneyUmbrella (φ 0 0) := by
    have hb := (becomes_umbrella_euclidean.symm contDiff_umbrella.continuous.continuousAt).trans
      (becomes_localShadow K (hφ 0).1 (by rwa [umbrella_zero]) (hφ 0).2)
    exact isUmbrellaAt_umbrella.of_becomes (by simp) hb
      (contDiff_fst.prodMk ((contDiff_snd.pow 2).prodMk (contDiff_fst.mul contDiff_snd))).contDiffAt
      (eventually_contDiffAt_localShadow K _).self_of_nhds
  exact ⟨fun a ha => Or.inr (huniq a ha ▸ hW),
    fun a b ha hb _ => (huniq b hb).trans (huniq a ha).symm,
    fun a b hab ha hb => (hne hab ha hb).elim, fun a b c hab _ _ ha hb _ => (hne hab ha hb).elim,
    fun p hp h => hne (hp.ne (by decide : (0 : Fin 4) ≠ 1)) (h 0) (h 1)⟩

end Umbrella

section Planes

/-- The coordinates along a coordinate plane. -/
def planeCoords (j : Fin 3) : E3 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (j.succAbove 0)).prod (EuclideanSpace.proj (j.succAbove 1))

/-- A point of the coordinate plane `j` is the point of this plane with its own coordinates along
the plane. -/
theorem coordinatePlane_planeCoords {j : Fin 3} {y : E3} (hy : y j = 0) :
    coordinatePlane j (planeCoords j y) = y := by
  ext i
  fin_cases j <;> fin_cases i <;> first | exact hy.symm | rfl

/-- The coordinates along the plane `j` of the point with coordinates `q` in this plane are `q`. -/
theorem planeCoords_coordinatePlane (j : Fin 3) (q : ℝ × ℝ) :
    planeCoords j (coordinatePlane j q) = q := by
  fin_cases j <;> rfl

/-- A coordinate plane as a linear map. -/
def planeMap (j : Fin 3) : ℝ × ℝ →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := coordinatePlane j
      map_add' := fun x y => by
        ext i
        fin_cases j <;> fin_cases i <;> simp [coordinatePlane]
      map_smul' := fun r x => by
        ext i
        fin_cases j <;> fin_cases i <;> simp [coordinatePlane] }

/-- An immersed sheet of the projection is the zero set of a function whose gradient is the
normal, up to a factor. -/
theorem exists_side {a : M} (ha : Injective (K.shadowDeriv a)) :
    ∃ s : E3 → ℝ, (∀ᶠ y in 𝓝 (K.shadow a), ContDiffAt ℝ ∞ s y) ∧ s (K.shadow a) = 0 ∧
      (∃ c : ℝ, c ≠ 0 ∧ HasFDerivAt s (c • innerSL ℝ (K.normal a)) (K.shadow a)) ∧
      ∀ᶠ q in 𝓝 (extChartAt (𝓡 2) a a), s (K.localShadow a q) = 0 := by
  set N := K.normal a
  set D := K.shadowDeriv a
  set p := extChartAt (𝓡 2) a a
  have hN : N ≠ 0 := (normal_ne_zero_iff K a).2 ha
  have hNN : ⟪N, N⟫ ≠ 0 := (real_inner_self_pos.2 hN).ne'
  have hperp : ∀ v, ⟪N, D v⟫ = 0 := fun v => by
    rw [real_inner_comm]
    exact inner_shadowDeriv_normal K a v
  have hs := eventually_contDiffAt_localShadow K a
  have hp : K.localShadow a p = K.shadow a := congrArg K.shadow (extChartAt_to_inv a)
  let H : E2 × ℝ → E3 := fun z => K.localShadow a z.1 + z.2 • N
  have hH0 : H (p, 0) = K.shadow a := by simp [H, hp]
  let L : E2 × ℝ →L[ℝ] E3 := D.comp (ContinuousLinearMap.fst ℝ E2 ℝ) +
    (ContinuousLinearMap.snd ℝ E2 ℝ).smulRight N
  have hL : HasFDerivAt H L (p, 0) :=
    (HasFDerivAt.comp (g := K.localShadow a) (p, (0 : ℝ))
      (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst).add
      (hasFDerivAt_snd.smul_const N)
  have hinner : ∀ z, ⟪N, L z⟫ = z.2 * ⟪N, N⟫ := fun z => by
    show ⟪N, D z.1 + z.2 • N⟫ = _
    rw [inner_add_right, hperp, zero_add, real_inner_smul_right]
  have hH : IsLocalDiffeomorphAt 𝓘(ℝ, E2 × ℝ) (𝓡 3) ∞ H (p, 0) := by
    refine isLocalDiffeomorphAt_of_injective (by simp) ?_ hL fun z hz => ?_
    · filter_upwards [continuousAt_fst.eventually hs] with z hz
      exact (hz.comp z contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
    · have h1 := hinner z
      rw [hz, inner_zero_right] at h1
      have h2 : z.2 = 0 := (mul_eq_zero.1 h1.symm).resolve_right hNN
      have h3 : D z.1 + z.2 • N = 0 := hz
      rw [h2, zero_smul, add_zero] at h3
      exact Prod.ext (ha (h3.trans (map_zero D).symm)) h2
  have hLs : Surjective L := by
    rw [← hL.fderiv, ← mfderiv_eq_fderiv]
    exact (hH.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hi := hH.localInverse_isLocalDiffeomorphAt
  have hleft := hH.localInverse_eventuallyEq_left
  have hi0 := hleft.self_of_nhds
  simp only [comp_apply, id] at hi0
  rw [hH0] at hi hi0
  have hsm : ∀ᶠ y in 𝓝 (K.shadow a), ContDiffAt ℝ ∞ (fun y => (hH.localInverse y).2) y :=
    (eventually_contDiffAt hi).mono fun y hy => contDiffAt_snd.comp y hy
  refine ⟨fun y => (hH.localInverse y).2, hsm, congrArg Prod.snd hi0,
    ⟨⟪N, N⟫⁻¹, inv_ne_zero hNN, ?_⟩, ?_⟩
  · have h1 := (hsm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
    obtain ⟨z, rfl⟩ := hLs y
    have h2 : HasFDerivAt (fun z => (hH.localInverse (H z)).2) _ (p, (0 : ℝ)) :=
      HasFDerivAt.comp (g := fun y => (hH.localInverse y).2) (p, (0 : ℝ)) (by rwa [hH0]) hL
    have h3 : (fun z => (hH.localInverse (H z)).2) =ᶠ[𝓝 (p, (0 : ℝ))] Prod.snd :=
      hleft.mono fun z hz => congrArg Prod.snd hz
    have h4 := (h3.symm.hasFDerivAt_iff.2 h2).unique hasFDerivAt_snd
    refine (DFunLike.congr_fun h4 z).trans ?_
    show z.2 = ⟪N, N⟫⁻¹ * ⟪N, L z⟫
    rw [hinner, mul_comm z.2, inv_mul_cancel_left₀ hNN]
  · have h1 : Tendsto (fun q : E2 => (q, (0 : ℝ))) (𝓝 p) (𝓝 (p, 0)) :=
      (Continuous.prodMk_left (0 : ℝ)).tendsto p
    filter_upwards [h1.eventually hleft] with q hq
    have h2 : H (q, 0) = K.localShadow a q := by simp [H]
    rw [← h2]
    exact congrArg Prod.snd hq

/-- Independent vectors of three-space are the first ones of three independent vectors. -/
theorem exists_linearIndependent_extend : ∀ (k n : ℕ) (hn : n ≤ 3), 3 - n = k →
    ∀ {v : Fin n → E3}, LinearIndependent ℝ v →
      ∃ w : Fin 3 → E3, LinearIndependent ℝ w ∧ ∀ i, w (i.castLE hn) = v i := by
  intro k
  induction k with
  | zero =>
    intro n hn hk v hv
    obtain rfl : n = 3 := by omega
    exact ⟨v, hv, fun i => rfl⟩
  | succ k ih =>
    intro n hn hk v hv
    obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv (by simp; omega)
    obtain ⟨w, hw, hwv⟩ := ih (n + 1) (by omega) (by omega) hx
    refine ⟨w, hw, fun i => ?_⟩
    have := hwv i.castSucc
    rwa [Fin.snoc_castSucc] at this

/-- Over a point where one, two or three immersed sheets cross transversely the projection is given
by the coordinate planes. -/
theorem hasPicture_of_linearIndependent {x : E3} {n : ℕ} (hn : n ≤ 3) {a : Fin n → M}
    (ha : Injective a) (hall : ∀ b, K.shadow b = x ↔ ∃ i, a i = b)
    (himm : ∀ i, Injective (K.shadowDeriv (a i)))
    (hN : LinearIndependent ℝ fun i => K.normal (a i)) :
    HasPicture K x fun i : Fin n => coordinatePlane (i.castLE hn) := by
  obtain ⟨ν, hν, hνN⟩ := exists_linearIndependent_extend _ n hn rfl hN
  have hax : ∀ i, K.shadow (a i) = x := fun i => (hall _).2 ⟨i, rfl⟩
  -- the coordinates of space
  have hS : ∀ j : Fin 3, ∃ s : E3 → ℝ, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ s y) ∧ s x = 0 ∧
      (∃ c : ℝ, c ≠ 0 ∧ HasFDerivAt s (c • innerSL ℝ (ν j)) x) ∧ ∀ i : Fin n, i.castLE hn = j →
        ∀ᶠ q in 𝓝 (extChartAt (𝓡 2) (a i) (a i)), s (K.localShadow (a i) q) = 0 := by
    intro j
    by_cases hj : (j : ℕ) < n
    · obtain ⟨s, h1, h2, h3, h4⟩ := exists_side K (himm ⟨j, hj⟩)
      have hj' : (⟨j, hj⟩ : Fin n).castLE hn = j := rfl
      rw [hax] at h1 h2 h3
      rw [← hνN, hj'] at h3
      refine ⟨s, h1, h2, h3, fun i hi => ?_⟩
      have h5 : (i : ℕ) = j := congrArg Fin.val hi
      have h6 : i = ⟨j, hj⟩ := Fin.ext h5
      rw [h6]
      exact h4
    · refine ⟨fun y => ⟪ν j, y - x⟫, Eventually.of_forall fun y =>
        (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).contDiffAt, by simp,
        ⟨1, one_ne_zero, ?_⟩, fun i hi => absurd i.2 (by rw [← hi] at hj; exact hj)⟩
      rw [one_smul]
      exact (innerSL ℝ (ν j)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  choose s hs hsx hc hsa using hS
  choose c hc hsd using hc
  let e : (Fin 3 → ℝ) →L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let Θ : E3 → E3 := fun y => e fun j => s j y
  have hΘj : ∀ y j, Θ y j = s j y := fun y j => rfl
  have hΘx : Θ x = 0 := by
    ext j
    exact hsx j
  let B : E3 →L[ℝ] E3 := e.comp (ContinuousLinearMap.pi fun j => c j • innerSL ℝ (ν j))
  have hBj : ∀ y j, B y j = c j * ⟪ν j, y⟫ := fun y j => rfl
  have hΘd : HasFDerivAt Θ B x := e.hasFDerivAt.comp x (hasFDerivAt_pi.2 hsd)
  have hB0 : ∀ y, B y = 0 → y = 0 := fun y hy => by
    have h1 : ∀ j, ⟪ν j, y⟫ = 0 := fun j => by
      have h2 := hBj y j
      rw [hy] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (hc j)
    have h3 : y ∈ (Submodule.span ℝ (range ν))ᗮ := by
      refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨j, rfl⟩ := hu; exact h1 j
      | zero => exact inner_zero_left _
      | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
      | smul r u _ hu => rw [real_inner_smul_left, hu, mul_zero]
    rwa [hν.span_eq_top_of_card_eq_finrank (by simp), Submodule.top_orthogonal_eq_bot,
      Submodule.mem_bot] at h3
  have hΘs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Θ y := by
    filter_upwards [eventually_all.2 hs] with y hy
    exact e.contDiff.contDiffAt.comp y (contDiffAt_pi.2 hy)
  have hΘ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Θ x :=
    isLocalDiffeomorphAt_of_injective rfl hΘs hΘd hB0
  have hΦ := hΘ.localInverse_isLocalDiffeomorphAt
  have hΦΘ := hΘ.localInverse_eventuallyEq_left
  have hΦ0 := hΦΘ.self_of_nhds
  simp only [comp_apply, id] at hΦ0
  rw [hΘx] at hΦ hΦ0
  -- the coordinates of the sheets
  have hsheet : ∀ i, ∃ φ : ℝ × ℝ → M, φ 0 = a i ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ φ 0 ∧
      K.shadow ∘ φ =ᶠ[𝓝 0] hΘ.localInverse ∘ coordinatePlane (i.castLE hn) := by
    intro i
    set j := i.castLE hn with hj
    set g := K.localShadow (a i)
    set p := extChartAt (𝓡 2) (a i) (a i)
    have hg := eventually_contDiffAt_localShadow K (a i)
    have hgp : g p = x := (congrArg K.shadow (extChartAt_to_inv (a i))).trans (hax i)
    have hgt : Tendsto g (𝓝 p) (𝓝 x) := by
      have := hg.self_of_nhds.continuousAt.tendsto
      rwa [show K.localShadow (a i) (extChartAt (𝓡 2) (a i) (a i)) = x from hgp] at this
    let χ : E2 → ℝ × ℝ := fun q => planeCoords j (Θ (g q))
    have hχp : χ p = 0 := by
      simp only [χ]
      rw [hgp, hΘx, map_zero]
    have hχ : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ χ p := by
      refine isLocalDiffeomorphAt_of_injective (by simp) ?_
        ((planeCoords j).hasFDerivAt.comp p (HasFDerivAt.comp (g := Θ) p (by rwa [hgp])
          (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)) fun z hz => ?_
      · filter_upwards [hg, hgt.eventually hΘs] with q hq hq'
        exact (planeCoords j).contDiff.contDiffAt.comp q (hq'.comp q hq)
      · set y := B (K.shadowDeriv (a i) z) with hy
        have h1 : planeCoords j y = 0 := hz
        have h2 : y j = 0 := by
          rw [hy, hBj, hνN, real_inner_comm, inner_shadowDeriv_normal, mul_zero]
        have h3 := coordinatePlane_planeCoords h2
        rw [h1] at h3
        have h4 : coordinatePlane j 0 = 0 := (planeMap j).map_zero
        rw [h4] at h3
        exact himm i ((hB0 _ h3.symm).trans (map_zero _).symm)
    have hμ := hχ.localInverse_isLocalDiffeomorphAt
    have hχμ := hχ.localInverse_eventuallyEq_right
    have hμ0 := hχ.localInverse_eventuallyEq_left.self_of_nhds
    simp only [comp_apply, id] at hμ0
    rw [hχp] at hμ hχμ hμ0
    have hμt : Tendsto hχ.localInverse (𝓝 0) (𝓝 p) := by
      have := hμ.contMDiffAt.continuousAt.tendsto
      rwa [hμ0] at this
    refine ⟨(extChartAt (𝓡 2) (a i)).symm ∘ hχ.localInverse, ?_, hμ.comp _ _ ?_, ?_⟩
    · rw [comp_apply, hμ0]
      exact extChartAt_to_inv (a i)
    · rw [hμ0]
      exact (isLocalDiffeomorphAt_chart (a i)).2
    · filter_upwards [hχμ, hμt.eventually (hsa j i rfl), (hgt.comp hμt).eventually hΦΘ]
        with q h1 h2 h3
      have h4 : planeCoords j (Θ (g (hχ.localInverse q))) = q := h1
      have h5 := coordinatePlane_planeCoords (y := Θ (g (hχ.localInverse q))) h2
      rw [h4] at h5
      show g (hχ.localInverse q) = hΘ.localInverse (coordinatePlane j q)
      rw [h5]
      exact h3.symm
  choose φ hφ0 hφ hφe using hsheet
  refine ⟨φ, hΘ.localInverse, hΦ0, hΦ, fun i i' h => ha ?_, fun b => (hall b).trans ?_,
    fun i => ⟨hφ i, hφe i⟩⟩
  · simpa only [hφ0] using h
  · simp only [hφ0]

/-- Over a point over which it is given by coordinate planes the projection is in general
position. -/
theorem isGenericOver_of_hasPicture_coordinatePlane {x : E3} {n : ℕ} (hn : n ≤ 3)
    (h : HasPicture K x fun i : Fin n => coordinatePlane (i.castLE hn)) : K.IsGenericOver x := by
  obtain ⟨φ, Φ, -, hΦ, hφi, hall, hφ⟩ := h
  set B := fderiv ℝ Φ 0 with hB
  have hBb : Bijective B := by
    rw [hB, ← mfderiv_eq_fderiv]
    exact (hΦ.mfderivToContinuousLinearEquiv (by simp)).bijective
  -- the differential of the projection at the points over the given one
  have hder : ∀ i, Injective (K.shadowDeriv (φ i 0)) ∧
      ∀ q, ⟪K.normal (φ i 0), B (coordinatePlane (i.castLE hn) q)⟫ = 0 := by
    intro i
    set j := i.castLE hn
    have hi := (hφ i).1
    set T := chartDeriv (φ i) 0
    have hT : Bijective T := by
      have h1 := (hi.mfderivToContinuousLinearEquiv (by simp)).bijective
      have h2 : _ = T := mfderiv_eq_chartDeriv hi.contMDiffAt
      rw [← h2]
      exact h1
    have h0 : coordinatePlane j 0 = 0 := (planeMap j).map_zero
    have h1 : HasFDerivAt (Φ ∘ coordinatePlane j) (B.comp (planeMap j)) 0 :=
      HasFDerivAt.comp (g := Φ) 0
        (by rw [h0]; exact (hΦ.contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt)
        (planeMap j).hasFDerivAt
    have h2 : ∀ q, K.shadowDeriv (φ i 0) (T q) = B (coordinatePlane j q) := fun q =>
      DFunLike.congr_fun ((K.hasFDerivAt_shadow_comp hi.contMDiffAt).unique
        ((hφ i).2.hasFDerivAt_iff.2 h1)) q
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun q => ?_⟩
    · obtain ⟨q, rfl⟩ := hT.2 v
      rw [h2] at hv
      have h3 := congrArg (planeCoords j) (hBb.1 (hv.trans (map_zero B).symm))
      rw [planeCoords_coordinatePlane, map_zero] at h3
      rw [h3, map_zero]
    · rw [← h2, real_inner_comm, inner_shadowDeriv_normal]
  have hin : ∀ i (y : E3), y (i.castLE hn) = 0 → ⟪K.normal (φ i 0), B y⟫ = 0 := fun i y hy => by
    rw [← coordinatePlane_planeCoords hy]
    exact (hder i).2 _
  have hN : LinearIndependent ℝ fun i => K.normal (φ i 0) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    set u := EuclideanSpace.single (i.castLE hn) (1 : ℝ)
    have h1 : ⟪K.normal (φ i 0), B u⟫ ≠ 0 := fun h0 => by
      refine (normal_ne_zero_iff K _).2 (hder i).1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      obtain ⟨y, hy⟩ := hBb.2 (K.normal (φ i 0))
      have h2 := hin i (y - y (i.castLE hn) • u) (by simp [u])
      rwa [map_sub, map_smul, inner_sub_right, real_inner_smul_right, h0, mul_zero, sub_zero,
        hy] at h2
    have h2 := congrArg (fun v => ⟪v, B u⟫) hc
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h2
    rw [Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)] at h2
    · exact (mul_eq_zero.1 h2).resolve_right h1
    · rw [hin l u (by simpa [u] using hl), mul_zero]
  have himm : ∀ a, K.shadow a = x → Injective (K.shadowDeriv a) := fun a ha => by
    obtain ⟨i, rfl⟩ := (hall a).1 ha
    exact (hder i).1
  refine ⟨fun a ha => Or.inl (himm a ha), fun a b ha _ hna => absurd (himm a ha) hna,
    fun a b hab ha hb => ?_, fun a b c hab hbc hac ha hb hc => ?_, fun p hp hpx => ?_⟩
  · obtain ⟨i, rfl⟩ := (hall a).1 ha
    obtain ⟨j, rfl⟩ := (hall b).1 hb
    have hij : i ≠ j := fun h => hab (by rw [h])
    have h1 := hN.comp ![i, j] (by
      intro k l hkl
      fin_cases k <;> fin_cases l <;> simp_all)
    convert h1 using 1
    funext k
    fin_cases k <;> rfl
  · obtain ⟨i, rfl⟩ := (hall a).1 ha
    obtain ⟨j, rfl⟩ := (hall b).1 hb
    obtain ⟨k, rfl⟩ := (hall c).1 hc
    have hij : i ≠ j := fun h => hab (by rw [h])
    have hjk : j ≠ k := fun h => hbc (by rw [h])
    have hik : i ≠ k := fun h => hac (by rw [h])
    have h1 := hN.comp ![i, j, k] (by
      intro l m hlm
      fin_cases l <;> fin_cases m <;> simp_all)
    convert h1 using 1
    funext l
    fin_cases l <;> rfl
  · choose q hq using fun i => (hall (p i)).1 (hpx i)
    have h1 : Injective q := fun i j hij => hp (by rw [← hq i, ← hq j, hij])
    have := Fintype.card_le_of_injective q h1
    simp only [Fintype.card_fin] at this
    omega

end Planes

/-- A property that no four distinct points have is that of at most three points. -/
theorem exists_enumeration {α : Type*} {P : α → Prop}
    (h : ∀ p : Fin 4 → α, Injective p → ¬ ∀ i, P (p i)) :
    ∃ n ≤ 3, ∃ a : Fin n → α, Injective a ∧ ∀ b, P b ↔ ∃ i, a i = b := by
  have hno : ∀ p : Fin 4 ↪ {b // P b}, False := fun p =>
    h (fun i => p i) (Subtype.val_injective.comp p.injective) fun i => (p i).2
  have hfin : Finite {b // P b} := by
    by_contra hinf
    have := not_finite_iff_infinite.1 hinf
    exact hno (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  let e := Finite.equivFin {b // P b}
  refine ⟨Nat.card {b // P b}, ?_, fun i => e.symm i, Subtype.val_injective.comp e.symm.injective,
    fun b => ⟨fun hb => ⟨e ⟨b, hb⟩, by simp⟩, ?_⟩⟩
  · by_contra hn
    exact hno ((Fin.castLEEmb (by omega)).trans e.symm.toEmbedding)
  · rintro ⟨i, rfl⟩
    exact (e.symm i).2

/-- **The local pictures of a generic projection.**  The projection of a surface-knot is in general
position over a point exactly when, in suitable coordinates, it is over this point the union of at
most three coordinate planes or Whitney's umbrella. -/
theorem isGenericOver_iff_hasPicture (x : E3) : K.IsGenericOver x ↔
    (∃ (n : ℕ) (hn : n ≤ 3), HasPicture K x fun i : Fin n => coordinatePlane (i.castLE hn)) ∨
      HasPicture K x fun _ : Fin 1 => umbrella := by
  constructor
  · intro h
    by_cases himm : ∀ a, K.shadow a = x → Injective (K.shadowDeriv a)
    · left
      obtain ⟨n, hn, a, ha, hall⟩ :=
        exists_enumeration (P := fun b => K.shadow b = x) h.no_quadruple
      have hax : ∀ i, K.shadow (a i) = x := fun i => (hall _).2 ⟨i, rfl⟩
      refine ⟨n, hn, hasPicture_of_linearIndependent K hn ha hall (fun i => himm _ (hax i)) ?_⟩
      have hne : ∀ {i j}, i ≠ j → a i ≠ a j := fun hij => ha.ne hij
      interval_cases n
      · exact linearIndependent_empty_type
      · exact LinearIndependent.of_subsingleton 0 ((normal_ne_zero_iff K _).2 (himm _ (hax 0)))
      · convert h.double (a 0) (a 1) (hne (by decide)) (hax 0) (hax 1) using 1
        funext i
        fin_cases i <;> rfl
      · convert h.triple (a 0) (a 1) (a 2) (hne (by decide)) (hne (by decide)) (hne (by decide))
          (hax 0) (hax 1) (hax 2) using 1
        funext i
        fin_cases i <;> rfl
    · right
      push Not at himm
      obtain ⟨a, rfl, ha⟩ := himm
      exact hasPicture_of_isWhitneyUmbrella K ((h.immersed_or_umbrella a rfl).resolve_left ha)
        fun b hb => h.branch_alone a b rfl hb ha
  · rintro (⟨n, hn, h⟩ | h)
    · exact isGenericOver_of_hasPicture_coordinatePlane K hn h
    · exact isGenericOver_of_hasPicture_umbrella K h

/-- The projection of a surface-knot is generic exactly when it has one of these pictures over every
point: the singularities are double points, triple points and branch points. -/
theorem hasGenericProjection_iff_hasPicture : K.HasGenericProjection ↔ ∀ x,
    (∃ (n : ℕ) (hn : n ≤ 3), HasPicture K x fun i : Fin n => coordinatePlane (i.castLE hn)) ∨
      HasPicture K x fun _ : Fin 1 => umbrella :=
  forall_congr' fun x => isGenericOver_iff_hasPicture K x

end Checks.BrokenSurface
