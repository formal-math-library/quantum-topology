/-
Coordinates along the trajectories through a band of the level.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Bands
import Canon.Lemmas.FloerAnalysis.SpinClass.BandTwist
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameMap
import Canon.Lemmas.FloerAnalysis.SpinClass.NotConstantClass
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The slab coordinates of a band

The point with the coordinates `(δ, τ, θ)` is the point of the band with parameters `(δ, θ)`
flowed back for the time `τ` (`FloerAnalysis.SpinPairing.slabPoint`).  For `|δ| < ε` this is a
local diffeomorphism whose determinant in the trivialisation has the opposite of the sign of the
band (`FloerAnalysis.SpinPairing.slab_triple`), and a smooth function of the coordinates which
is constant on its fibres is a smooth function of the point
(`FloerAnalysis.SpinPairing.contMDiffAt_slabFactor`).
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerAnalysis.SpinPairing

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L) (i : Fin g)

/-- The point with the slab coordinates `z = (δ, τ, θ)`. -/
def slabPoint (z : R3) : M := F.Θ (-(z 1)) (B.param i (z 0, z 2))

/-- The open strip of the coordinates. -/
def slabStrip : Set R3 := {z | |z 0| < B.ε i}

omit [T2Space M] in
/-- The strip is open. -/
theorem isOpen_slabStrip : IsOpen (slabStrip B i) :=
  isOpen_lt (by fun_prop) continuous_const

omit [T2Space M] in
/-- The strip is convex, so connected. -/
theorem isPreconnected_slabStrip : IsPreconnected (slabStrip B i) := by
  refine Convex.isPreconnected ?_
  have : slabStrip B i = (fun z : R3 => z 0) ⁻¹' Ioo (-B.ε i) (B.ε i) := by
    ext z
    simp [slabStrip, abs_lt]
  rw [this]
  exact (convex_Ioo _ _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap

variable {B i}

omit [T2Space M] in
/-- The band point of the coordinates is on the level. -/
theorem param_mem_level {z : R3} (hz : z ∈ slabStrip B i) :
    B.param i (z 0, z 2) ∈ F.level :=
  F.exit_mem_level (B.crossing i _ _ (le_of_lt hz))

omit [T2Space M] in
/-- The point crosses the level. -/
theorem slabPoint_mem_crossing {z : R3} (hz : z ∈ slabStrip B i) :
    slabPoint B i z ∈ F.crossing :=
  F.flow_mem_crossing (F.mem_crossing_of_level (param_mem_level hz)) _

/-- Its time is the second coordinate. -/
theorem time_slabPoint {z : R3} (hz : z ∈ slabStrip B i) : F.time (slabPoint B i z) = z 1 := by
  rw [slabPoint, F.time_flow (F.mem_crossing_of_level (param_mem_level hz)),
    F.time_eq (t := 0) (by rw [F.flow_zero]; exact param_mem_level hz)]
  ring

/-- Its exit is the band point. -/
theorem exit_slabPoint {z : R3} (hz : z ∈ slabStrip B i) :
    F.exit (slabPoint B i z) = B.param i (z 0, z 2) := by
  rw [slabPoint, F.exit_flow (F.mem_crossing_of_level (param_mem_level hz)),
    F.exit_level (param_mem_level hz)]

/-- Points with equal images have equal coordinates up to turns. -/
theorem eq_of_slabPoint {z z' : R3} (hz : z ∈ slabStrip B i) (hz' : z' ∈ slabStrip B i)
    (h : slabPoint B i z = slabPoint B i z') :
    z 0 = z' 0 ∧ z 1 = z' 1 ∧ ∃ n : ℤ, z' 2 = z 2 + n * (2 * π) := by
  have h1 := congrArg F.time h
  rw [time_slabPoint hz, time_slabPoint hz'] at h1
  have h2 := congrArg F.exit h
  rw [exit_slabPoint hz, exit_slabPoint hz'] at h2
  obtain ⟨h0, h3⟩ := B.eq_of_param i (p := (z 0, z 2)) (p' := (z' 0, z' 2))
    ⟨abs_le.1 (le_of_lt hz), mem_univ _⟩ ⟨abs_le.1 (le_of_lt hz'), mem_univ _⟩ h2
  exact ⟨h0, h1, h3⟩

omit [T2Space M] in
/-- A turn of the last coordinate does not change the point. -/
theorem slabPoint_add_int (δ τ θ : ℝ) (n : ℤ) :
    slabPoint B i !₂[δ, τ, θ + n * (2 * π)] = slabPoint B i !₂[δ, τ, θ] := by
  show F.Θ (-τ) (B.param i (δ, θ + n * (2 * π))) = F.Θ (-τ) (B.param i (δ, θ))
  rw [B.param_add_int]

omit [T2Space M] in
/-- The loop of the cylinder as a point of the axes. -/
theorem param_eq_exitMap (z : R3) :
    B.param i (z 0, z 2) = F.exitMap i (axes (sideLoop (B.R i) (z 0) (z 2))) := by
  rw [sideLoop, ← cylPoint_eq]
  rfl

/-- The cylinder point reaches the level. -/
theorem sideLoop_mem_slab {z : R3} (hz : z ∈ slabStrip B i) :
    axes (sideLoop (B.R i) (z 0) (z 2)) ∈ (F.e i).target ∧
      F.point i (sideLoop (B.R i) (z 0) (z 2)) ∈ F.crossing := by
  have hp : (z 0, z 2) ∈ B.strip i := ⟨abs_le.1 (le_of_lt hz), mem_univ _⟩
  exact B.sideLoop_mem i hp

/-- The derivative of the cylinder loop in the slab coordinates. -/
def sideDeriv (R θ : ℝ) : R3 →L[ℝ] ℝ × ℂ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight ((1 : ℝ), (0 : ℂ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (sideVel R θ)

/-- The cylinder loop is differentiable in the slab coordinates. -/
theorem hasFDerivAt_sideLoop_slab (R : ℝ) (z : R3) :
    HasFDerivAt (fun z : R3 => sideLoop R (z 0) (z 2)) (sideDeriv R (z 2)) z := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := z)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := z)
  have hl : HasDerivAt (fun t : ℝ => (R : ℂ) * Complex.exp (t * Complex.I))
      (sideVel R (z 2)).2 (z 2) := by
    simpa [Function.comp_def, sideLoop] using
      (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt (z 2) (hasDerivAt_sideLoop R 0 (z 2))
  have h3 : HasFDerivAt (fun y : R3 => (R : ℂ) * Complex.exp ((y 2 : ℝ) * Complex.I))
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (sideVel R (z 2)).2) z := by
    have h := HasFDerivAt.comp
      (g := fun t : ℝ => (R : ℂ) * Complex.exp (t * Complex.I)) z
      (hasDerivAt_iff_hasFDerivAt.1 hl) h2
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  exact (h0.prodMk h3).congr_fderiv (ContinuousLinearMap.ext fun v => by
    simp [sideDeriv, sideVel, Prod.smul_def])

/-- The slab map is smooth on the strip. -/
theorem contMDiffAt_slabPoint {z : R3} (hz : z ∈ slabStrip B i) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (slabPoint B i) z := by
  have hp : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z : R3 => B.param i (z 0, z 2)) z := by
    rw [funext (param_eq_exitMap (B := B) (i := i))]
    refine ContMDiffAt.comp (g := F.exitMap i) z
      (F.contMDiffAt_exitMap i (sideLoop_mem_slab hz).1 (sideLoop_mem_slab hz).2) ?_
    refine ContDiffAt.contMDiffAt ?_
    exact (axes.toContinuousLinearMap.contDiff.comp ((contDiff_piLp_apply (p := 2)).prodMk
      (contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply (p := 2))).mul
        contDiff_const).cexp)))).contDiffAt
  have hn : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z : R3 => -(z 1)) z :=
    ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))).neg).contDiffAt.contMDiffAt
  exact F.contMDiff.contMDiffAt.comp z (hn.prodMk hp)

/-- The derivative of the slab map. -/
theorem mfderiv_slabPoint {z : R3} (hz : z ∈ slabStrip B i) (v : R3) :
    (show R3 from mfderiv (𝓡 3) (𝓡 3) (slabPoint B i) z v) =
      (-(v 1)) • (show R3 from w (slabPoint B i z)) +
        (show R3 from mfderiv (𝓡 3) (𝓡 3) (F.Θ (-(z 1))) (B.param i (z 0, z 2))
          (mfderiv (𝓡 3) (𝓡 3) (fun z : R3 => B.param i (z 0, z 2)) z v)) := by
  have hp : MDifferentiableAt (𝓡 3) (𝓡 3) (fun z : R3 => B.param i (z 0, z 2)) z := by
    rw [funext (param_eq_exitMap (B := B) (i := i))]
    exact MDifferentiableAt.comp (g := F.exitMap i)
      (f := fun z : R3 => axes (sideLoop (B.R i) (z 0) (z 2))) z
      ((F.contMDiffAt_exitMap i (sideLoop_mem_slab hz).1
        (sideLoop_mem_slab hz).2).mdifferentiableAt (by simp))
      ((axes.toContinuousLinearMap.hasFDerivAt.comp z
        (hasFDerivAt_sideLoop_slab (B.R i) z)).differentiableAt.mdifferentiableAt)
  have hn : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z : R3 => -(z 1)) z
      (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.neg
  have hΘ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun y : ℝ × M => F.Θ y.1 y.2)
      (-(z 1), B.param i (z 0, z 2)) :=
    F.contMDiff.mdifferentiable (by simp) _
  have h := HasMFDerivAt.comp (f := fun z : R3 => (-(z 1), B.param i (z 0, z 2))) z
    hΘ.hasMFDerivAt (hn.prodMk hp.hasMFDerivAt)
  rw [show mfderiv (𝓡 3) (𝓡 3) (slabPoint B i) z = _ from h.mfderiv]
  refine (mfderiv_prod_eq_add_apply hΘ).trans ?_
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => F.Θ t (B.param i (z 0, z 2))) (-(z 1)) _ + _ = _
  rw [(F.integral _ (-(z 1))).mfderiv]
  rfl

/-- The derivative of the band point is the carried vector. -/
theorem mfderiv_param {z : R3} (hz : z ∈ slabStrip B i) (v : R3) :
    (show R3 from mfderiv (𝓡 3) (𝓡 3) (fun z : R3 => B.param i (z 0, z 2)) z v) =
      (show R3 from mfderiv (𝓡 3) (𝓡 3) (F.exitMap i) (axes (sideLoop (B.R i) (z 0) (z 2)))
        (axes (sideDeriv (B.R i) (z 2) v))) := by
  have hax : HasFDerivAt (fun z : R3 => axes (sideLoop (B.R i) (z 0) (z 2)))
      ((axes : (ℝ × ℂ) →L[ℝ] R3).comp (sideDeriv (B.R i) (z 2))) z :=
    axes.toContinuousLinearMap.hasFDerivAt.comp z (hasFDerivAt_sideLoop_slab (B.R i) z)
  have h := (((F.contMDiffAt_exitMap i (sideLoop_mem_slab hz).1
    (sideLoop_mem_slab hz).2).mdifferentiableAt (by simp)).hasMFDerivAt).comp z
      (hasMFDerivAt_iff_hasFDerivAt.2 hax)
  have he := congrArg (fun f : R3 → M => (show R3 →L[ℝ] R3 from mfderiv (𝓡 3) (𝓡 3) f z))
    (funext (param_eq_exitMap (B := B) (i := i)))
  exact congrArg (fun L : R3 →L[ℝ] R3 => L v) (he.trans h.mfderiv)

/-- The derivative of the slab map is bijective. -/
theorem bijective_mfderiv_slabPoint {z : R3} (hz : z ∈ slabStrip B i) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) (slabPoint B i) z) := by
  let D : R3 →ₗ[ℝ] R3 := (show R3 →L[ℝ] R3 from
    mfderiv (𝓡 3) (𝓡 3) (slabPoint B i) z).toLinearMap
  have hker : ∀ v : R3, D v = 0 → v = 0 := by
    intro v hv
    have hD : (0 : R3) = (-(v 1)) • (show R3 from w (slabPoint B i z)) +
        (show R3 from mfderiv (𝓡 3) (𝓡 3) (F.Θ (-(z 1))) (B.param i (z 0, z 2))
          (mfderiv (𝓡 3) (𝓡 3) (fun z : R3 => B.param i (z 0, z 2)) z v)) :=
      hv.symm.trans (mfderiv_slabPoint hz v)
    set U := sideDeriv (B.R i) (z 2) v with hUdef
    have hexit : (show R3 from mfderiv (𝓡 3) (𝓡 3) (fun z : R3 => B.param i (z 0, z 2)) z v) =
        0 := by
      have hev : (F.exit ∘ slabPoint B i) =ᶠ[𝓝 z] fun z : R3 => B.param i (z 0, z 2) :=
        mem_of_superset ((isOpen_slabStrip B i).mem_nhds hz) fun y hy => exit_slabPoint hy
      have hcomp := mfderiv_comp z
        ((F.contMDiffAt_exit (slabPoint_mem_crossing hz)).mdifferentiableAt (by simp))
        ((contMDiffAt_slabPoint hz).mdifferentiableAt (by simp))
      refine ((congrArg (fun A : R3 →L[ℝ] R3 => A v) hev.mfderiv_eq.symm).trans
        (congrArg (fun A : R3 →L[ℝ] R3 => A v) hcomp)).trans ?_
      exact (congrArg (mfderiv (𝓡 3) (𝓡 3) F.exit (slabPoint B i z)) hv).trans
        (ContinuousLinearMap.map_zero _)
    have hU0 : U = 0 := by
      by_contra hU
      refine F.mfderiv_exitMap_ne_zero i (sideLoop_mem_slab hz).1 (sideLoop_mem_slab hz).2
        (U := U) (fun r hr => hU ?_) ((mfderiv_param hz v).symm.trans hexit)
      have h2 := congrArg Prod.snd hr
      simp only [hUdef, sideDeriv, saddleField, sideLoop, sideVel, add_apply,
        ContinuousLinearMap.smulRight_apply, Prod.smul_snd, Prod.snd_add, PiLp.proj_apply,
        smul_zero, zero_add, Complex.real_smul] at h2
      have hne : (B.R i : ℂ) * Complex.exp ((z 2 : ℝ) * Complex.I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (B.isRadius i).1.ne') (Complex.exp_ne_zero _)
      have h3 : ((v 2 : ℝ) : ℂ) * Complex.I = (r : ℂ) := by
        refine mul_right_cancel₀ hne ?_
        linear_combination h2
      have hr0 : r = 0 := by simpa using (congrArg Complex.re h3).symm
      rw [hr, hr0, zero_smul]
    have hv0 : v 0 = 0 := by
      have := congrArg Prod.fst hU0
      simpa [hUdef, sideDeriv, sideVel] using this
    have hv2 : v 2 = 0 := by
      have := congrArg Prod.snd hU0
      simpa [hUdef, sideDeriv, sideVel, hv0, (B.isRadius i).1.ne'] using this
    have hv1 : v 1 = 0 := by
      have h0 : (show R3 from mfderiv (𝓡 3) (𝓡 3) (F.Θ (-(z 1))) (B.param i (z 0, z 2))
          (mfderiv (𝓡 3) (𝓡 3) (fun z : R3 => B.param i (z 0, z 2)) z v)) = 0 :=
        (congrArg (mfderiv (𝓡 3) (𝓡 3) (F.Θ (-(z 1))) (B.param i (z 0, z 2))) hexit).trans
          (ContinuousLinearMap.map_zero _)
      rw [h0, add_zero] at hD
      have := (smul_eq_zero.1 hD.symm).resolve_right
        (F.ne_zero_of_crossing (slabPoint_mem_crossing hz))
      exact neg_eq_zero.1 this
    exact PiLp.ext fun k => by fin_cases k <;> assumption
  have hinj : Injective D := (injective_iff_map_eq_zero D).2 hker
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D)).1 hinj⟩

/-- The slab map is a local diffeomorphism on the strip. -/
theorem isLocalDiffeomorphAt_slabPoint {z : R3} (hz : z ∈ slabStrip B i) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (slabPoint B i) z :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (mem_of_superset ((isOpen_slabStrip B i).mem_nhds hz) fun _ hy => contMDiffAt_slabPoint hy)
    (bijective_mfderiv_slabPoint hz)

/-- The image of an open set of the strip is open. -/
theorem isOpen_image_slabPoint {O : Set R3} (hO : IsOpen O) (hOs : O ⊆ slabStrip B i) :
    IsOpen (slabPoint B i '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨Φ, hzΦ, hΦ⟩ := isLocalDiffeomorphAt_slabPoint (hOs hz)
  refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (hO.inter Φ.open_source) inter_subset_right).mem_nhds ⟨z, ⟨hz, hzΦ⟩, (hΦ hzΦ).symm⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy.1, hΦ hy.2⟩

/-- A function of the coordinates as a function of the point. -/
def slabFactor {V : Type*} [Nonempty V] (B : F.Bands L) (i : Fin g) (O : Set R3) (h : R3 → V)
    (q : M) : V :=
  open scoped Classical in
    if hq : ∃ z ∈ O, slabPoint B i z = q then h hq.choose else Classical.arbitrary V

omit [T2Space M] in
/-- Its values, for a function constant on the fibres. -/
theorem slabFactor_slabPoint {V : Type*} [Nonempty V] {O : Set R3} {h : R3 → V}
    (hh : ∀ z ∈ O, ∀ z' ∈ O, slabPoint B i z = slabPoint B i z' → h z = h z') {z : R3}
    (hz : z ∈ O) : slabFactor B i O h (slabPoint B i z) = h z := by
  have he : ∃ z' ∈ O, slabPoint B i z' = slabPoint B i z := ⟨z, hz, rfl⟩
  rw [slabFactor, dif_pos he]
  exact hh _ he.choose_spec.1 _ hz he.choose_spec.2

/-- **Functions of the coordinates.**  A smooth function on an open set of the strip that is
constant on the fibres is smooth as a function of the point. -/
theorem contMDiffAt_slabFactor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set R3}
    (hO : IsOpen O) (hOs : O ⊆ slabStrip B i) {h : R3 → V}
    (hh : ∀ z ∈ O, ∀ z' ∈ O, slabPoint B i z = slabPoint B i z' → h z = h z') {z : R3}
    (hz : z ∈ O) (hsm : ContDiffAt ℝ ∞ h z) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞ (slabFactor B i O h) (slabPoint B i z) := by
  obtain ⟨Φ, hzΦ, hΦ⟩ := isLocalDiffeomorphAt_slabPoint (hOs hz)
  have hq : slabPoint B i z = Φ z := hΦ hzΦ
  have hsymm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ.symm (Φ z) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hzΦ))
  rw [hq]
  have hleft : Φ.symm (Φ z) = z := Φ.left_inv hzΦ
  refine (ContMDiffAt.comp (g := h) (Φ z) (hleft.symm ▸ hsm.contMDiffAt) hsymm
    ).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hzΦ),
    hsymm.continuousAt.preimage_mem_nhds (hO.mem_nhds (hleft.symm ▸ hz))] with y hy hyO
  have hy' : slabPoint B i (Φ.symm y) = y := (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
  show slabFactor B i O h y = h (Φ.symm y)
  conv_lhs => rw [← hy']
  exact slabFactor_slabPoint hh hyO

/-- **The sign of the slab coordinates.**  In the trivialisation the derivatives along `δ`, `τ`,
`θ` have a determinant of the sign opposite to that of the band. -/
theorem slab_triple (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) {z : R3} (hz : z ∈ slabStrip B i) :
    0 < -(B.o i : ℝ) * triple
      (L (slabPoint B i z) (mfderiv (𝓡 3) (𝓡 3) (slabPoint B i) z (EuclideanSpace.single 0 1)))
      (L (slabPoint B i z) (mfderiv (𝓡 3) (𝓡 3) (slabPoint B i) z (EuclideanSpace.single 1 1)))
      (L (slabPoint B i z) (mfderiv (𝓡 3) (𝓡 3) (slabPoint B i) z (EuclideanSpace.single 2 1))) := by
  set c : Fin 3 → R3 → ℝ × ℂ := fun k z =>
    L (slabPoint B i z) (mfderiv (𝓡 3) (𝓡 3) (slabPoint B i) z (EuclideanSpace.single k 1))
  show 0 < -(B.o i : ℝ) * triple (c 0 z) (c 1 z) (c 2 z)
  have htan : ContinuousOn (tangentMap (𝓡 3) (𝓡 3) (slabPoint B i))
      (Bundle.TotalSpace.proj ⁻¹' slabStrip B i) :=
    (ContMDiffOn.continuousOn_tangentMapWithin (s := slabStrip B i) (n := ∞)
      (fun y hy => (contMDiffAt_slabPoint hy).contMDiffWithinAt) (by simp)
      (isOpen_slabStrip B i).uniqueMDiffOn).congr fun a ha =>
        (tangentMapWithin_eq_tangentMap ((isOpen_slabStrip B i).uniqueMDiffWithinAt ha)
          ((contMDiffAt_slabPoint ha).mdifferentiableAt (by simp))).symm
  have hc : ∀ k, ContinuousOn (c k) (slabStrip B i) := fun k => by
    have hsec : Continuous fun y : R3 =>
        ((tangentBundleModelSpaceHomeomorph (𝓡 3)).symm (y, EuclideanSpace.single k 1) :
          TangentBundle (𝓡 3) R3) :=
      (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact hLc.comp_continuousOn (htan.comp hsec.continuousOn fun y hy => hy)
  have ht : ContinuousOn (fun y => -(B.o i : ℝ) * triple (c 0 y) (c 1 y) (c 2 y))
      (slabStrip B i) := by
    have : Continuous fun p : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) => triple p.1 p.2.1 p.2.2 := by
      unfold triple
      fun_prop
    exact continuousOn_const.mul (this.comp_continuousOn ((hc 0).prodMk ((hc 1).prodMk (hc 2))))
  have hne : ∀ y ∈ slabStrip B i, -(B.o i : ℝ) * triple (c 0 y) (c 1 y) (c 2 y) ≠ 0 := by
    intro y hy
    refine mul_ne_zero (by rcases B.o_eq i with e | e <;> simp [e]) ?_
    let D : R3 →ₗ[ℝ] ℝ × ℂ := (L (slabPoint B i y)).comp
      (show R3 →ₗ[ℝ] TangentSpace (𝓡 3) (slabPoint B i y) from
        (mfderiv (𝓡 3) (𝓡 3) (slabPoint B i) y).toLinearMap)
    let f : ℝ × ℝ × ℝ →ₗ[ℝ] R3 :=
      (LinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have hf : Injective f := fun a b hab => by
      have h0 := congrArg (fun v : R3 => v 0) hab
      have h1 := congrArg (fun v : R3 => v 1) hab
      have h2 := congrArg (fun v : R3 => v 2) hab
      simp [f] at h0 h1 h2
      exact Prod.ext h0 (Prod.ext h1 h2)
    have hD : Injective D := (hLi _).comp (bijective_mfderiv_slabPoint hy).1
    have := triple_ne_zero (D.comp f) (hD.comp hf)
    have e0 : D.comp f (1, 0, 0) = c 0 y :=
      (congrArg D (show f (1, 0, 0) = EuclideanSpace.single 0 1 by simp [f])).trans rfl
    have e1 : D.comp f (0, 1, 0) = c 1 y :=
      (congrArg D (show f (0, 1, 0) = EuclideanSpace.single 1 1 by simp [f])).trans rfl
    have e2 : D.comp f (0, 0, 1) = c 2 y :=
      (congrArg D (show f (0, 0, 1) = EuclideanSpace.single 2 1 by simp [f])).trans rfl
    rwa [e0, e1, e2] at this
  -- the point on the level
  set z₀ : R3 := !₂[z 0, 0, z 2]
  have hz₀ : z₀ ∈ slabStrip B i := by simpa [slabStrip, z₀] using hz
  have hpos₀ : 0 < -(B.o i : ℝ) * triple (c 0 z₀) (c 1 z₀) (c 2 z₀) := by
    have hbase : slabPoint B i z₀ = F.exitMap i (axes (sideLoop (B.R i) (z₀ 0) (z₀ 2))) := by
      rw [slabPoint, ← param_eq_exitMap]
      simp [z₀, F.flow_zero]
    have hval : ∀ v : R3, L (slabPoint B i z₀) (mfderiv (𝓡 3) (𝓡 3) (slabPoint B i) z₀ v) =
        (-(v 1)) • L (F.exitMap i (axes (sideLoop (B.R i) (z₀ 0) (z₀ 2))))
            (w (F.exitMap i (axes (sideLoop (B.R i) (z₀ 0) (z₀ 2))))) +
          F.levelVector i L (sideLoop (B.R i) (z₀ 0) (z₀ 2)) (sideDeriv (B.R i) (z₀ 2) v) := by
      intro v
      have hid : F.Θ (-(z₀ 1)) = id := funext fun q => by simp [z₀, F.flow_zero]
      have hmv : (show R3 from mfderiv (𝓡 3) (𝓡 3) (F.Θ (-(z₀ 1))) (B.param i (z₀ 0, z₀ 2))
          (mfderiv (𝓡 3) (𝓡 3) (fun z : R3 => B.param i (z 0, z 2)) z₀ v)) =
          mfderiv (𝓡 3) (𝓡 3) (F.exitMap i) (axes (sideLoop (B.R i) (z₀ 0) (z₀ 2)))
            (axes (sideDeriv (B.R i) (z₀ 2) v)) := by
        rw [hid, mfderiv_id]
        exact mfderiv_param hz₀ v
      have key : ∀ q, q = F.exitMap i (axes (sideLoop (B.R i) (z₀ 0) (z₀ 2))) →
          L q (w q) = L (F.exitMap i (axes (sideLoop (B.R i) (z₀ 0) (z₀ 2))))
            (w (F.exitMap i (axes (sideLoop (B.R i) (z₀ 0) (z₀ 2))))) ∧
          ∀ u : R3, L q u = L (F.exitMap i (axes (sideLoop (B.R i) (z₀ 0) (z₀ 2)))) u := by
        rintro q rfl
        exact ⟨rfl, fun _ => rfl⟩
      let Lq : R3 →ₗ[ℝ] ℝ × ℂ := L (slabPoint B i z₀)
      have h := congrArg Lq ((mfderiv_slabPoint hz₀ v).trans (congrArg _ hmv))
      refine (h.trans ((map_add Lq _ _).trans (congrArg (· + _) (map_smul Lq _ _)))).trans
        (congrArg₂ (· + ·) (congrArg _ (key _ hbase).1) ?_)
      exact (key _ hbase).2 _
    obtain ⟨d, hd, hdet⟩ := F.exists_triple_levelVector i L hLc hLi (sideLoop_mem_slab hz₀).1
      (sideLoop_mem_slab hz₀).2 (o := B.o i) (B.det_pos i _
        (by simpa [sideLoop, z₀] using le_of_lt hz)
        (by simp [sideLoop, Complex.norm_exp_ofReal_mul_I, abs_of_pos (B.isRadius i).1]))
    have h1 := hdet (1, 0) (sideVel (B.R i) (z₀ 2))
    simp only [c, hval]
    simp only [sideDeriv, add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
      PiLp.single_apply, Fin.reduceEq, ↓reduceIte, zero_smul, one_smul, add_zero,
      zero_add, neg_zero, neg_smul]
    rw [show ∀ a b c : ℝ × ℂ, triple a (-b + F.levelVector i L c 0) = triple a (-b) from
      fun a b c => by
        have e : F.levelVector i L c 0 = 0 := by
          have h' := congrArg (L (F.exitMap i (axes c))) ((congrArg (mfderiv (𝓡 3) (𝓡 3)
            (F.exitMap i) (axes c)) (map_zero axes)).trans (ContinuousLinearMap.map_zero _))
          exact h'.trans (map_zero _)
        rw [e, add_zero]]
    rw [triple_neg_mid]
    have hswap : ∀ a b c : ℝ × ℂ, triple a b c = -triple b a c := fun a b c => by
      simp [triple, Complex.mul_im]
      ring
    rw [hswap, neg_neg, h1]
    have hsf : triple (saddleField (sideLoop (B.R i) (z₀ 0) (z₀ 2))) (1, 0)
        (sideVel (B.R i) (z₀ 2)) = -(B.R i) ^ 2 := by
      simp [triple, saddleField, sideLoop, sideVel, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      linear_combination -(B.R i) ^ 2 * Real.sin_sq_add_cos_sq (z₀ 2)
    rw [hsf]
    nlinarith [mul_pos hd (pow_pos (B.isRadius i).1 2)]
  by_contra hle
  obtain ⟨y, hy, hy0⟩ := (isPreconnected_slabStrip B i).intermediate_value hz hz₀ ht
    ⟨not_lt.1 hle, hpos₀.le⟩
  exact hne y hy hy0

end FloerAnalysis.SpinPairing
