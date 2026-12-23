import Canon.Lemmas.ComplementaryLemmas.Slice.Circle
import Canon.Lemmas.Gauge.HalfTwistTorus.Group

/-!
# Tangent representations of the isometry group of the circle

The isometries of the circle form a Lie group of dimension one with two components. For a subgroup
of reflections and the identity the tangent representation is the line on which the reflections act
by `-1`; for the subgroup of the rotations it is zero.
-/

open Gauge.HalfTwistTorus Manifold Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.SliceExample

/-- The vector `l / 4` of the line. -/
def quarter : ℝ →L[ℝ] R1 :=
  (1 / 4 : ℝ) • ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

theorem quarter_apply (l : ℝ) : quarter l 0 = l / 4 := by
  simp [quarter]
  ring

/-- The rotation by `l / 4` of a full turn. -/
def turnBy (l : ℝ) : CircleFlip := CircleFlip.mk (FlatTorus.proj (quarter l)) 1

theorem turnBy_zero : turnBy 0 = 1 :=
  CircleFlip.ext (by change FlatTorus.proj (quarter 0) = 0; rw [map_zero, FlatTorus.proj_zero]) rfl

theorem turnBy_add (a b : ℝ) : turnBy (a + b) = turnBy a * turnBy b := by
  refine CircleFlip.ext ?_ (one_mul _).symm
  change FlatTorus.proj (quarter (a + b)) =
    FlatTorus.proj (quarter a) + ((1 : ℤˣ) : ℤ) • FlatTorus.proj (quarter b)
  rw [map_add, FlatTorus.proj_add, Units.val_one, one_smul]

theorem turnBy_neg (l : ℝ) : turnBy (-l) = (turnBy l)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← turnBy_add, neg_add_cancel, turnBy_zero])

theorem contMDiff_turnBy : ContMDiff 𝓘(ℝ, ℝ) groupModel ∞ turnBy := fun l =>
  contMDiffWithinAt_mk ((FlatTorus.contMDiff_proj ∞).comp quarter.contDiff.contMDiff l) 1

theorem hasMFDerivAt_turnBy (l : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) groupModel turnBy l (quarter.prod (0 : ℝ →L[ℝ] E₀)) := by
  have h := (contMDiff_turnBy.mdifferentiable (by simp) l).hasMFDerivAt
  generalize mfderiv 𝓘(ℝ, ℝ) groupModel turnBy l = D at h
  change ℝ →L[ℝ] R1 × E₀ at D
  have h' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (CircleFlip.turn ∘ turnBy) l
      ((ContinuousLinearMap.fst ℝ R1 E₀).comp D) := (hasMFDerivAt_turn (turnBy l)).comp l h
  have hp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (FlatTorus.proj ∘ quarter) l quarter := by
    have hq := ((FlatTorus.contMDiff_proj ∞).mdifferentiable (by simp) (quarter l)).hasMFDerivAt
    rw [FlatTorus.mfderiv_proj] at hq
    exact hq.comp l quarter.hasFDerivAt.hasMFDerivAt
  have e : (ContinuousLinearMap.fst ℝ R1 E₀).comp D = quarter := hasMFDerivAt_unique h' hp
  have hD : D = quarter.prod (0 : ℝ →L[ℝ] E₀) := ContinuousLinearMap.ext fun x =>
    Prod.ext (congrArg (fun f : ℝ →L[ℝ] R1 => f x) e) (Subsingleton.elim (α := E₀) _ _)
  rw [← hD]
  exact h

/-- The representation of the isometries of the circle on the line by their sign. -/
def signRep : CircleFlip →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun g :=
    { toFun := fun x => signOf g.sign * x
      invFun := fun x => signOf g.sign * x
      map_add' := mul_add _
      map_smul' := fun c x => by rw [smul_eq_mul, smul_eq_mul, RingHom.id_apply, mul_left_comm]
      left_inv := fun x => by
        change signOf g.sign * (signOf g.sign * x) = x
        rw [← mul_assoc, ← signOf_mul, Int.units_mul_self]
        simp [signOf]
      right_inv := fun x => by
        change signOf g.sign * (signOf g.sign * x) = x
        rw [← mul_assoc, ← signOf_mul, Int.units_mul_self]
        simp [signOf]
      norm_map' := fun x => by
        change ‖signOf g.sign * x‖ = ‖x‖
        rcases Int.units_eq_one_or g.sign with h | h <;> simp [h, signOf] }
  map_one' := LinearIsometryEquiv.ext fun x => by
    change signOf (1 : CircleFlip).sign * x = x
    rw [Gauge.HalfTwistTorus.sign_one]
    simp [signOf]
  map_mul' g h := LinearIsometryEquiv.ext fun x => by
    change signOf (g * h).sign * x = signOf g.sign * (signOf h.sign * x)
    rw [Gauge.HalfTwistTorus.sign_mul, signOf_mul, mul_assoc]

theorem signRep_apply (g : CircleFlip) (x : ℝ) : signRep g x = signOf g.sign * x := rfl

/-- The coordinate `X ↦ 4 X` of the Lie algebra. -/
def coordinate : GroupLieAlgebra groupModel CircleFlip →L[ℝ] ℝ :=
  (4 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : R1 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ R1 E₀)

theorem coordinate_apply (X : R1 × E₀) : coordinate X = 4 * X.1 0 := rfl

/-- A subgroup of reflections and the identity has no tangent vectors but zero. -/
theorem subgroupTangent_eq_zero {H : Subgroup CircleFlip} (hH : ∀ h ∈ H, h.turn = 0)
    {X : GroupLieAlgebra groupModel CircleFlip} (hX : X ∈ subgroupTangent groupModel H) :
    X = 0 := by
  obtain ⟨γ, hγ, h0, h⟩ := hX
  have hs : ∀ᶠ t in 𝓝 0, (γ t).sign = 1 := by
    have := h.continuousAt.eventually (eventually_sign_eq (γ 0))
    rwa [h0] at this
  have he : γ =ᶠ[𝓝 0] fun _ => (1 : CircleFlip) := by
    filter_upwards [hs] with t ht
    exact CircleFlip.ext (hH _ (hγ t)) ht
  have h1 := hasMFDerivAt_unique h ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := groupModel)
    (1 : CircleFlip) (0 : ℝ)).congr_of_eventuallyEq he)
  have := congrArg (fun f : ℝ →L[ℝ] R1 × E₀ => f 1) h1
  exact (one_smul ℝ (X : R1 × E₀)).symm.trans this

/-- The tangent representation of a subgroup of reflections and the identity: the line, with the
sign. -/
def discreteTangent {H : Subgroup CircleFlip} (hH : ∀ h ∈ H, h.turn = 0) :
    TangentRepresentation groupModel (signRep.comp H.subtype) where
  proj := coordinate
  surjective_proj x := ⟨((EuclideanSpace.single (0 : Fin 1) (x / 4), 0) : R1 × E₀), by
    rw [coordinate_apply]
    simp
    ring⟩
  proj_eq_zero_iff X := by
    refine ⟨fun h => ?_, fun h => by rw [subgroupTangent_eq_zero hH h, map_zero]⟩
    have hX : X = 0 := by
      rw [eq_smul_basisVector X]
      have : (@id (R1 × E₀) X).1 0 = 0 := by
        have := coordinate_apply X
        rw [h] at this
        change (X : R1 × E₀).1 0 = 0
        linarith
      rw [this, zero_smul]
    subst hX
    exact ⟨fun _ => 1, fun _ => H.one_mem, rfl, by
      have h0 : (ContinuousLinearMap.toSpanSingleton ℝ (0 : R1 × E₀)) = 0 :=
        ContinuousLinearMap.ext fun x => smul_zero x
      exact h0 ▸ hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := groupModel) (1 : CircleFlip) (0 : ℝ)⟩
  proj_adjoint h X := by
    change 4 * (@id (R1 × E₀) (LieGroup.adjoint groupModel CircleFlip (h : CircleFlip) X)).1 0 =
      signOf (h : CircleFlip).sign * (4 * (@id (R1 × E₀) X).1 0)
    rw [adjoint_eq]
    change 4 * (signOf (h : CircleFlip).sign * (@id (R1 × E₀) X).1 0) = _
    ring

/-- The subgroup of the rotations. -/
def rotations : Subgroup CircleFlip where
  carrier := {g | g.sign = 1}
  mul_mem' {a b} ha hb := by
    change (a * b).sign = 1
    rw [Gauge.HalfTwistTorus.sign_mul, show a.sign = 1 from ha, show b.sign = 1 from hb, one_mul]
  one_mem' := rfl
  inv_mem' {a} ha := ha

/-- The tangent representation of the subgroup of the rotations is zero. -/
def rotationsTangent :
    TangentRepresentation groupModel (1 : rotations →* (E₀ ≃ₗᵢ[ℝ] E₀)) where
  proj := 0
  surjective_proj x := ⟨0, Subsingleton.elim _ _⟩
  proj_eq_zero_iff X := by
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    have h := (hasMFDerivAt_turnBy (coordinate X * 0)).comp (0 : ℝ)
      (((hasFDerivAt_id (0 : ℝ)).const_mul (coordinate X)).hasMFDerivAt)
    have hD : (quarter.prod (0 : ℝ →L[ℝ] E₀)).comp
        (coordinate X • ContinuousLinearMap.id ℝ ℝ) =
          ContinuousLinearMap.toSpanSingleton ℝ (X : R1 × E₀) := by
      refine ContinuousLinearMap.ext_ring (Prod.ext ?_ (Subsingleton.elim (α := E₀) _ _))
      change quarter (coordinate X * 1) = (1 : ℝ) • (X : R1 × E₀).1
      ext i
      rw [Subsingleton.elim i 0, quarter_apply, one_smul]
      change 4 * (@id (R1 × E₀) X).1 0 * 1 / 4 = (@id (R1 × E₀) X).1 0
      ring
    refine ⟨fun t => turnBy (coordinate X * t), fun _ => rfl, ?_, hD ▸ h⟩
    change turnBy (coordinate X * 0) = 1
    rw [mul_zero, turnBy_zero]
  proj_adjoint h X := rfl

theorem coordinate_mfderiv_turnBy (l v : ℝ) :
    coordinate (mfderiv 𝓘(ℝ, ℝ) groupModel turnBy l v) = v := by
  rw [(hasMFDerivAt_turnBy l).mfderiv]
  change 4 * quarter v 0 = v
  rw [quarter_apply]
  ring

theorem turnBy_conj {h : CircleFlip} (hh : h.turn = 0) (l : ℝ) :
    turnBy (signRep h l) = h * turnBy l * h⁻¹ := by
  refine CircleFlip.ext ?_ ?_
  · change FlatTorus.proj (quarter (signOf h.sign * l)) = h.turn + (h.sign : ℤ) •
      FlatTorus.proj (quarter l) + ((h.sign * 1 : ℤˣ) : ℤ) • (-((h.sign : ℤ) • h.turn))
    rw [hh, smul_zero, neg_zero, smul_zero, add_zero, zero_add, zsmul_proj, ← smul_eq_mul, map_smul]
    rfl
  · change 1 = h.sign * 1 * h.sign
    rw [mul_one, Int.units_mul_self]

theorem turnBy_mul_injective {l l' : ℝ} {h h' : CircleFlip} (hh : h.turn = 0) (hh' : h'.turn = 0)
    (hl : ‖l‖ ≤ 1) (hl' : ‖l'‖ ≤ 1) (e : turnBy l * h = turnBy l' * h') : l = l' ∧ h = h' := by
  have e₁ : FlatTorus.proj (quarter l) = FlatTorus.proj (quarter l') := by
    have := congrArg CircleFlip.turn e
    rw [turn_mul, turn_mul, hh, hh', smul_zero, smul_zero, add_zero, add_zero] at this
    exact this
  have e₂ : h.sign = h'.sign := by
    have := congrArg CircleFlip.sign e
    rw [Gauge.HalfTwistTorus.sign_mul, Gauge.HalfTwistTorus.sign_mul] at this
    exact mul_left_cancel this
  refine ⟨?_, CircleFlip.ext (hh.trans hh'.symm) e₂⟩
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 e₁ 0
  rw [quarter_apply, quarter_apply] at hn
  rw [Real.norm_eq_abs, abs_le] at hl hl'
  have h1 : (n : ℝ) < 1 := by linarith
  have h2 : -1 < (n : ℝ) := by linarith
  have hn0 : n = 0 := by
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  rw [hn0, Int.cast_zero] at hn
  linarith

theorem mfderivWithin_turnBy_inv_mul (l : ℝ) (hl : ‖l‖ ≤ 1) (v : ℝ) :
    coordinate (mfderivWithin 𝓘(ℝ, ℝ) groupModel (fun x => (turnBy l)⁻¹ * turnBy x)
      (Metric.closedBall 0 1) l v) = v := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) groupModel (fun x => (turnBy l)⁻¹ * turnBy x) l
      (quarter.prod (0 : ℝ →L[ℝ] E₀)) := by
    have h := HasMFDerivAt.comp (f := fun x : ℝ => x - l) l (hasMFDerivAt_turnBy (l - l))
      ((hasFDerivAt_id (𝕜 := ℝ) l).sub_const l).hasMFDerivAt
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    change (turnBy l)⁻¹ * turnBy x = turnBy (x - l)
    rw [← turnBy_neg, ← turnBy_add, neg_add_eq_sub]
  rw [h.hasMFDerivWithinAt.mfderivWithin (uniqueMDiffWithinAt_interval hl)]
  change 4 * quarter v 0 = v
  rw [quarter_apply]
  ring

theorem isOpen_turnBy_tube (H : Subgroup CircleFlip) :
    IsOpen {g : CircleFlip | ∃ q : ℝ × H, ‖q.1‖ < 1 ∧ g = turnBy q.1 * q.2} := by
  have hU : IsOpen (turnBy '' Metric.ball 0 1) := by
    have h1 : IsOpen (FlatTorus.proj '' (quarter '' Metric.ball 0 1)) := by
      refine FlatTorus.isOpenMap_proj _ ?_
      have : quarter '' Metric.ball 0 1 = {x : R1 | |4 * x 0| < 1} := by
        ext x
        constructor
        · rintro ⟨l, hl, rfl⟩
          change |4 * quarter l 0| < 1
          rw [quarter_apply, mul_div_cancel₀ _ four_ne_zero]
          simpa using hl
        · intro hx
          refine ⟨4 * x 0, by simpa using hx, ?_⟩
          ext i
          rw [Subsingleton.elim i 0, quarter_apply, mul_div_cancel_left₀ _ four_ne_zero]
      rw [this]
      exact isOpen_lt (by fun_prop) continuous_const
    have h2 : turnBy '' Metric.ball 0 1 =
        CircleFlip.turn ⁻¹' (FlatTorus.proj '' (quarter '' Metric.ball 0 1)) ∩
          CircleFlip.sign ⁻¹' {1} := by
      ext g
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨⟨_, ⟨l, hl, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨_, ⟨l, hl, rfl⟩, h⟩, h'⟩
        exact ⟨l, hl, CircleFlip.ext h (Eq.symm h')⟩
    rw [h2]
    exact (h1.preimage contMDiff_turn.continuous).inter
      ((isOpen_discrete {1}).preimage continuous_sign)
  have e : {g : CircleFlip | ∃ q : ℝ × H, ‖q.1‖ < 1 ∧ g = turnBy q.1 * q.2} =
      ⋃ h : H, (fun g => g * (h : CircleFlip)) '' (turnBy '' Metric.ball 0 1) := by
    ext g
    simp only [mem_iUnion, mem_image, exists_exists_and_eq_and, mem_ofPred_eq, Prod.exists,
      Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨l, h, hl, rfl⟩
      exact ⟨h, l, hl, rfl⟩
    · rintro ⟨h, l, hl, rfl⟩
      exact ⟨l, h, hl, rfl⟩
  rw [e]
  have := topologicalGroup_of_lieGroup groupModel ∞ (G := CircleFlip)
  exact isOpen_iUnion fun h => (isOpenMap_mul_right (h : CircleFlip)) _ hU

/-- The elements of the trivial subgroup have no rotation part. -/
theorem turn_eq_zero_of_mem_bot : ∀ h ∈ (⊥ : Subgroup CircleFlip), h.turn = 0 := fun _ hh =>
  congrArg CircleFlip.turn (Subgroup.mem_bot.1 hh)

/-- The trivial subgroup fixes `1`. -/
theorem bot_smul_one : ∀ h : (⊥ : Subgroup CircleFlip), h • (1 : CircleFlip) = 1 := fun h => by
  rw [Subsingleton.elim h 1, one_smul]

end ComplementaryLemmas.SliceExample
