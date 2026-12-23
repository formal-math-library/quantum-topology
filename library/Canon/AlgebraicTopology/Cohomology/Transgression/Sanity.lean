import Canon.AlgebraicTopology.Cohomology.Transgression
import Canon.Lemmas.AlgebraicTopology.IntegerLineBundle
import Canon.Lemmas.AlgebraicTopology.TransgressionUnique
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Topology.FiberBundle.UniversalPrincipalBundle.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Tests for the transgression of a universal principal bundle

The source defines `T : H^k(BG; F) → H^{k-1}(G; F)` for `k ≥ 2`; in the library the degree of the
fibre class is `n = k - 1`, so the source's range is `n ≥ 1`, and `n = 0` is the library's
extension to `k = 1`, where the restricted class depends on the choice of the cochain on `EG`.

* Every degree: the relation `IsTransgression` contains `(0, 0)` and is closed under sums and
  negatives; every class has a transgression (`exists_isTransgression`), so that the map
  always returns one; the relation does not depend on the point of `EG` (`isTransgression_iff`).
* The source's range `k ≥ 2`: a class has only one transgression (`isTransgression_unique`), so
  `normalisedTransgression` is the source's `T`.  It is computed by any cocycle that vanishes at the base
  point and any cochain on `EG` bounding its pullback (`transgression_mk`,
  `exists_transgression_eq_mk`), it is additive, and it does not depend on the point of `EG`
  (`transgression_succ_eq`).  A class is universally transgressive exactly when it lies in the image
  of `T` (`isUniversallyTransgressive_succ_iff`).  On a totally disconnected group `T` vanishes.
* Degree `n = 0`: `normalisedTransgression` takes the one transgression represented by a function
  on `G` that vanishes at the neutral element (`normalisedTransgression_zero_eq_iff`), and it is
  additive.
* Degree `n = 0` on the universal `ℤ`-bundle `ℝ → ℝ / ℤ` of
  `Canon.Lemmas.AlgebraicTopology.IntegerLineBundle`: `m` moves `x` to `x - m` in the right
  action, so the transgressions of the winding class are the classes of the functions
  `m ↦ -(m + c)` on `ℤ`, those of the zero class are the constant classes, and the normalised
  transgression singles out `m ↦ -m` and `0`.  The class of the indicator function of `0` is not
  universally transgressive.
* Degree `n = 1` on the universal bundle `S(ℓ²) → P(ℓ²)` of the circle, where `z` moves `x` to
  `z⁻¹ x` in the right action: the winding class of the base transgresses to a class that counts
  the turns of a loop backwards, so the map is not zero (`exists_transgression_circle`).
-/

/-! ### An integral cochain on the universal circle bundle

A path in the sphere is compared with a chosen lift of its image: the increase of the integral part
of the angle of their ratio, measured from chosen points of the lines, is the winding cochain. Its
coboundary is pulled back from an integral `2`-cocycle of `P(ℓ²)`, and along a fibre it counts the
turns of a loop. -/

namespace CircleBundleCochain

open CategoryTheory Simplicial Opposite UniversalPrincipalBundleTerms

noncomputable section

attribute [local instance] circleSphereAction continuousSMul_circleSphere contractibleSpace_sph

/-- Every map of a simplex into `P(ℓ²)` lifts to the sphere: along the segments from a vertex the
lines are projected onto each other in finitely many small steps. -/
theorem exists_lift (k : ℕ) (σ : C(stdSimplex ℝ (Fin (k + 1)), circleBundle.base)) :
    ∃ L : C(stdSimplex ℝ (Fin (k + 1)), circleBundle.E), ∀ z, circleBundle.proj (L z) = σ z := by
  let c : stdSimplex ℝ (Fin (k + 1)) := stdSimplex.vertex 0
  let H : unitInterval × stdSimplex ℝ (Fin (k + 1)) → (L2 →L[ℂ] L2) := fun p =>
    Phi (σ ⟨(1 - (p.1 : ℝ)) • (c : Fin (k + 1) → ℝ) + (p.1 : ℝ) • (p.2 : Fin (k + 1) → ℝ),
      convex_stdSimplex ℝ _ c.2 p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)⟩)
  have hH : Continuous H := continuous_Phi.comp (σ.continuous.comp (Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))) _))
  obtain ⟨δ, hδ, hδH⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hH) 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let t : ℕ → unitInterval := fun j => Set.projIcc 0 1 zero_le_one ((j : ℝ) / (N + 1))
  have step : ∀ j ≤ N + 1, ∃ L : C(stdSimplex ℝ (Fin (k + 1)), Sph),
      ∀ z, Phi (Quotient.mk _ (L z)) = H (t j, z) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨ContinuousMap.const _ (Quotient.out (σ c)), fun z => ?_⟩
      refine (congrArg Phi (Quotient.out_eq (σ c))).trans ?_
      refine congrArg Phi (congrArg σ (Subtype.ext ?_))
      simp [t, Set.projIcc_of_le_left]
      rfl
    | succ j ih =>
      intro hj
      obtain ⟨L, hL⟩ := ih (by omega)
      have hne : ∀ z, H (t (j + 1), z) (L z : L2) ≠ 0 := by
        intro z h0
        have hd : dist (t (j + 1), z) (t j, z) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq]
          have h1 : ∀ i ≤ N + 1, ((t i : unitInterval) : ℝ) = (i : ℝ) / (N + 1) := fun i hi => by
            have hmem : (i : ℝ) / (N + 1) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)⟩
            simp only [t, Set.projIcc_of_mem zero_le_one hmem]
          rw [h1 _ hj, h1 _ (by omega), Real.dist_eq]
          push_cast
          rw [show ((j : ℝ) + 1) / (N + 1) - j / (N + 1) = 1 / (N + 1) by ring,
            abs_of_nonneg (by positivity)]
          exact hN
        have h2 := hδH hd
        rw [dist_eq_norm] at h2
        have h3 := (H (t (j + 1), z) - H (t j, z)).le_opNorm (L z : L2)
        rw [sub_apply, h0, ← hL z, zero_sub, norm_neg,
          mem_sphere_zero_iff_norm.1 (L z).2, mul_one, hL z] at h3
        have h4 : H (t j, z) (L z : L2) = L z := by
          rw [← hL z]
          change proj1 ((L z : Sph) : L2) (L z) = _
          rw [proj1_apply, inner_self_sph, one_smul]
        rw [h4, mem_sphere_zero_iff_norm.1 (L z).2] at h3
        linarith
      have hc : Continuous fun z => H (t (j + 1), z) (L z : L2) :=
        (hH.comp (continuous_const.prodMk continuous_id)).clm_apply
          (continuous_subtype_val.comp L.continuous)
      refine ⟨⟨fun z => nrm (H (t (j + 1), z) (L z : L2)), continuous_iff_continuousAt.2
        fun z => ContinuousAt.comp (g := nrm) (f := fun z => H (t (j + 1), z) (L z : L2))
          (continuousAt_nrm (hne z)) hc.continuousAt⟩, fun z => ?_⟩
      exact congrArg Phi (mk_nrm_Phi _ _ (hne z))
  obtain ⟨L, hL⟩ := step (N + 1) le_rfl
  refine ⟨L, fun z => injective_Phi ((hL z).trans (congrArg Phi (congrArg σ (Subtype.ext ?_))))⟩
  have h1 : t (N + 1) = 1 := Subtype.ext (by
    simp [t, Set.projIcc, div_self (by positivity : (N : ℝ) + 1 ≠ 0)])
  simp [h1]
  rfl

/-- The rotation that takes a chosen point of the line of `x` to `x`. -/
def phase₀ (x : circleBundle.E) : Circle :=
  transl ⟨(Quotient.out (circleBundle.proj x), x), Quotient.out_eq _⟩

/-- A continuous angle of a map of a simplex into the circle. -/
theorem exists_angle {k : ℕ} (g : C(stdSimplex ℝ (Fin (k + 1)), Circle)) :
    ∃ φ : C(stdSimplex ℝ (Fin (k + 1)), ℝ), ∀ z, Circle.exp (φ z) = g z := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, (stdSimplex.vertex (0 : Fin (k + 1))).2⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    (convex_stdSimplex ℝ _).locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g
    (stdSimplex.vertex 0) _ (Circle.exp_arg (g (stdSimplex.vertex 0)))
  exact ⟨F, fun z => congr_fun hF z⟩

/-- A chosen lift of a singular `1`-simplex of the base. -/
def lift₁ (γ : C(stdSimplex ℝ (Fin 2), circleBundle.base)) :
    C(stdSimplex ℝ (Fin 2), circleBundle.E) :=
  (exists_lift 1 γ).choose

/-- The ratio of a path in the sphere to the chosen lift of its image. -/
def ratio (τ : C(stdSimplex ℝ (Fin 2), circleBundle.E)) : C(stdSimplex ℝ (Fin 2), Circle) :=
  ⟨fun z => transl ⟨(lift₁ (circleBundle.proj.hom.comp τ) z, τ z),
      (exists_lift 1 (circleBundle.proj.hom.comp τ)).choose_spec z⟩,
    continuous_transl.comp (((lift₁ _).continuous.prodMk τ.continuous).subtype_mk _)⟩

/-- The shift of the angle at the end `v` of a chosen lift. -/
def endShift (γ : C(stdSimplex ℝ (Fin 2), circleBundle.base)) (v : Fin 2) : ℝ :=
  Complex.arg (phase₀ (lift₁ γ (stdSimplex.vertex v)) : ℂ)

/-- The integral part, in turns, of an angle. -/
def turns (a : ℝ) : ℤ := ⌊a / (2 * Real.pi)⌋

/-- The increase of the integral part of the angle along a path in the sphere. -/
def windingFun (τ : C(stdSimplex ℝ (Fin 2), circleBundle.E)) : ℤ :=
  let φ := (exists_angle (ratio τ)).choose
  let a := endShift (circleBundle.proj.hom.comp τ)
  turns (φ (stdSimplex.vertex 1) + a 1) - turns (φ (stdSimplex.vertex 0) + a 0)

/-- A rotation acts on the phase by multiplication. -/
theorem phase₀_smul (g : Circle) (x : circleBundle.E) : phase₀ (g • x) = g * phase₀ x := by
  have hp : circleBundle.proj (g • x) = circleBundle.proj x :=
    Quotient.sound (MulAction.mem_orbit x g)
  have h1 : phase₀ x • Quotient.out (circleBundle.proj x) = x :=
    transl_smul ⟨(Quotient.out (circleBundle.proj x), x), Quotient.out_eq _⟩
  have h2 : phase₀ (g • x) • Quotient.out (circleBundle.proj (g • x)) = g • x :=
    transl_smul ⟨(Quotient.out (circleBundle.proj (g • x)), g • x), Quotient.out_eq _⟩
  rw [hp] at h2
  refine inv_mul_eq_one.1 (circleBundle.free _ (Quotient.out (circleBundle.proj x)) ?_) |>.symm
  rw [mul_smul, inv_smul_eq_iff, mul_smul, h1, h2]

/-- The difference `ψ - fract` that a rotation adds at a vertex. -/
def vertexChange (ψ : ℝ) (x : circleBundle.E) : ℤ :=
  turns (Complex.arg (phase₀ x : ℂ) + ψ)

/-- The winding function at a path whose points are the rotations by `ψ` of those of another,
less that at the other path, is a difference of a function of the ends. -/
theorem windingFun_rotate (τ τ' : C(stdSimplex ℝ (Fin 2), circleBundle.E))
    (ψ : C(stdSimplex ℝ (Fin 2), ℝ)) (h : ∀ z, τ' z = Circle.exp (ψ z) • τ z) :
    windingFun τ' - windingFun τ =
      (vertexChange (ψ (stdSimplex.vertex 1)) (τ (stdSimplex.vertex 1)) -
          vertexChange 0 (τ (stdSimplex.vertex 1))) -
        (vertexChange (ψ (stdSimplex.vertex 0)) (τ (stdSimplex.vertex 0)) -
          vertexChange 0 (τ (stdSimplex.vertex 0))) := by
  have hb : circleBundle.proj.hom.comp τ' = circleBundle.proj.hom.comp τ := by
    ext z
    change circleBundle.proj (τ' z) = circleBundle.proj (τ z)
    rw [h z]
    exact Quotient.sound (MulAction.mem_orbit _ _)
  set φ := (exists_angle (ratio τ)).choose
  set φ' := (exists_angle (ratio τ')).choose
  have hφ : ∀ z, Circle.exp (φ z) • lift₁ (circleBundle.proj.hom.comp τ) z = τ z := fun z => by
    rw [(exists_angle (ratio τ)).choose_spec z]
    exact transl_smul _
  have hφ' : ∀ z, Circle.exp (φ' z) • lift₁ (circleBundle.proj.hom.comp τ) z = τ' z := fun z => by
    rw [(exists_angle (ratio τ')).choose_spec z, ← hb]
    exact transl_smul _
  have hexp : ∀ z, Circle.exp (φ' z) = Circle.exp (φ z + ψ z) := fun z => by
    refine inv_mul_eq_one.1 (circleBundle.free _ (lift₁ (circleBundle.proj.hom.comp τ) z) ?_)
    rw [mul_smul, inv_smul_eq_iff, hφ', add_comm, Circle.exp_add, mul_smul, hφ, h]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hexp (stdSimplex.vertex 0))
  have hall := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := φ')
    (g₂ := fun z => φ z + ψ z + m * (2 * Real.pi)) φ'.continuous (by fun_prop)
    (funext fun z => (hexp z).trans (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩))
    (stdSimplex.vertex 0) hm
  have hturn : ∀ (a : ℝ) (n : ℤ), turns (a + n * (2 * Real.pi)) = turns a + n := fun a n => by
    rw [turns, turns, add_div, mul_div_cancel_right₀ _ (by positivity), Int.floor_add_intCast]
  -- at each end both sides differ from the chosen phase of the point by whole turns
  have hend : ∀ v : Fin 2, ∃ n : ℤ, φ (stdSimplex.vertex v) +
      endShift (circleBundle.proj.hom.comp τ) v =
        Complex.arg (phase₀ (τ (stdSimplex.vertex v)) : ℂ) + n * (2 * Real.pi) := fun v => by
    refine Circle.exp_eq_exp.1 ?_
    rw [Circle.exp_add, endShift, Circle.exp_arg, Circle.exp_arg, ← phase₀_smul, hφ]
  obtain ⟨n₀, hn₀⟩ := hend 0
  obtain ⟨n₁, hn₁⟩ := hend 1
  have key : ∀ (v : Fin 2) (n : ℤ), φ (stdSimplex.vertex v) +
      endShift (circleBundle.proj.hom.comp τ) v =
        Complex.arg (phase₀ (τ (stdSimplex.vertex v)) : ℂ) + n * (2 * Real.pi) →
      turns (φ' (stdSimplex.vertex v) + endShift (circleBundle.proj.hom.comp τ) v) -
        turns (φ (stdSimplex.vertex v) + endShift (circleBundle.proj.hom.comp τ) v) =
      vertexChange (ψ (stdSimplex.vertex v)) (τ (stdSimplex.vertex v)) -
        vertexChange 0 (τ (stdSimplex.vertex v)) + m := fun v n hn => by
    rw [congr_fun hall, show φ (stdSimplex.vertex v) + ψ (stdSimplex.vertex v) + m * (2 * Real.pi) +
      endShift (circleBundle.proj.hom.comp τ) v =
        (Complex.arg (phase₀ (τ (stdSimplex.vertex v)) : ℂ) + ψ (stdSimplex.vertex v)) +
          ((n + m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith [hn], hn, hturn, hturn,
      vertexChange, vertexChange, add_zero]
    ring
  have k0 := key 0 n₀ hn₀
  have k1 := key 1 n₁ hn₁
  simp only [windingFun, hb]
  linarith

/-- The winding cochain on the sphere. -/
def winding : (TopCat.of circleBundle.E).SimplexCochain ℤ 1 :=
  fun τ => windingFun ((TopCat.of circleBundle.E).toSSetObjEquiv _ τ)

/-- The coboundary of the winding cochain depends only on the image in the base. -/
theorem coboundary_winding_eq
    (S S' : (TopCat.toSSet.obj (TopCat.of circleBundle.E)) _⦋2⦌)
    (h : (TopCat.toSSet.map circleBundle.proj).app _ S =
      (TopCat.toSSet.map circleBundle.proj).app _ S') :
    (TopCat.of circleBundle.E).singularCoboundary ℤ 1 winding S =
      (TopCat.of circleBundle.E).singularCoboundary ℤ 1 winding S' := by
  let F := (TopCat.of circleBundle.E).toSSetObjEquiv _ S
  let F' := (TopCat.of circleBundle.E).toSSetObjEquiv _ S'
  have hp : ∀ z, circleBundle.proj (F z) = circleBundle.proj (F' z) :=
    DFunLike.congr_fun (congrArg (circleBundle.base.toSSetObjEquiv _) h)
  obtain ⟨ψ, hψ⟩ := exists_angle (k := 2) ⟨fun z => transl ⟨(F z, F' z), hp z⟩,
    continuous_transl.comp ((F.continuous.prodMk F'.continuous).subtype_mk _)⟩
  let d : Fin 3 → ℤ := fun v => vertexChange (ψ (stdSimplex.vertex v)) (F (stdSimplex.vertex v)) -
    vertexChange 0 (F (stdSimplex.vertex v))
  have face : ∀ i : Fin 3, winding ((TopCat.toSSet.obj _).δ i S') -
      winding ((TopCat.toSSet.obj _).δ i S) = d (i.succAbove 1) - d (i.succAbove 0) := fun i => by
    refine (windingFun_rotate _ _ (ψ.comp ⟨stdSimplex.map (SimplexCategory.δ i).toOrderHom,
      stdSimplex.continuous_map _⟩) fun z => ?_).trans ?_
    · change F' _ = Circle.exp (ψ _) • F _
      rw [hψ]
      exact (transl_smul ⟨(F _, F' _), hp _⟩).symm
    · have hv : ∀ v : Fin 2, (TopCat.of circleBundle.E).toSSetObjEquiv _
          ((TopCat.toSSet.obj _).δ i S) (stdSimplex.vertex v) =
          F (stdSimplex.vertex (i.succAbove v)) := fun v =>
        congrArg F (stdSimplex.map_vertex _ v)
      have hψv : ∀ v : Fin 2, stdSimplex.map (S := ℝ) (SimplexCategory.δ i).toOrderHom
          (stdSimplex.vertex v) = stdSimplex.vertex (i.succAbove v) := fun v =>
        stdSimplex.map_vertex _ v
      simp only [d, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hv, hψv]
  have h0 := face 0
  have h1 := face 1
  have h2 := face 2
  change ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) • winding ((TopCat.toSSet.obj _).δ i S) =
    ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) • winding ((TopCat.toSSet.obj _).δ i S')
  simp only [Fin.sum_univ_three]
  simp only [Fin.isValue, show (0 : Fin 3).succAbove 1 = 2 from rfl,
    show (0 : Fin 3).succAbove 0 = 1 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
    show (1 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl,
    show (2 : Fin 3).succAbove 0 = 0 from rfl] at h0 h1 h2
  norm_num
  linarith

open Classical in
/-- The coboundary of the winding cochain, read on the simplices of the base. -/
def baseCochain : circleBundle.base.SimplexCochain ℤ 2 := fun θ =>
  if h : ∃ S, (TopCat.toSSet.map circleBundle.proj).app _ S = θ then
    (TopCat.of circleBundle.E).singularCoboundary ℤ 1 winding h.choose
  else 0

/-- It pulls back to the coboundary of the winding cochain. -/
theorem pullCochain_baseCochain :
    TopCat.pullCochain ℤ circleBundle.proj 2 baseCochain =
      (TopCat.of circleBundle.E).singularCoboundary ℤ 1 winding := by
  funext S
  have h : ∃ S', (TopCat.toSSet.map circleBundle.proj).app _ S' =
      (TopCat.toSSet.map circleBundle.proj).app _ S := ⟨S, rfl⟩
  change baseCochain _ = _
  rw [baseCochain, dif_pos h]
  exact coboundary_winding_eq _ _ h.choose_spec

/-- The lift of a singular simplex of the base as a singular simplex. -/
theorem exists_simplex_lift (k : ℕ) (θ : (TopCat.toSSet.obj circleBundle.base) _⦋k⦌) :
    ∃ S, (TopCat.toSSet.map circleBundle.proj).app _ S = θ := by
  obtain ⟨L, hL⟩ := exists_lift k (circleBundle.base.toSSetObjEquiv _ θ)
  refine ⟨((TopCat.of circleBundle.E).toSSetObjEquiv (op ⦋k⦌)).symm L,
    (circleBundle.base.toSSetObjEquiv _).injective ?_⟩
  ext z
  exact hL z

/-- The base cochain is a cocycle. -/
theorem baseCochain_mem : baseCochain ∈ circleBundle.base.singularCocycles ℤ 2 := by
  refine AddMonoidHom.mem_ker.mpr (funext fun θ => ?_)
  obtain ⟨S, rfl⟩ := exists_simplex_lift 3 θ
  change TopCat.pullCochain ℤ circleBundle.proj 3
    (circleBundle.base.singularCoboundary ℤ 2 baseCochain) S = 0
  rw [IntegerLineBundle.pullCochain_coboundary, pullCochain_baseCochain]
  exact congr_fun (AlgebraicTopology.singularCoboundary_sq_apply ℤ _ ℤ 1 winding) S

/-- The singular `1`-simplex `t ↦ exp (2π m t)` of the circle. -/
def loop (m : ℤ) : (TopCat.toSSet.obj (TopCat.of Circle)) _⦋1⦌ :=
  ((TopCat.of Circle).toSSetObjEquiv (op ⦋1⦌)).symm
    ⟨fun z => Circle.exp (2 * Real.pi * m * (z : Fin 2 → ℝ) 1),
      Circle.exp.continuous.comp (continuous_const.mul
        ((continuous_apply 1).comp continuous_subtype_val))⟩

/-- The identification of the circle with the fibre through `e₀` by the right action. -/
def orbitMap (e₀ : circleBundle.E) : TopCat.of Circle ⟶ TopCat.of circleBundle.E :=
  TopCat.ofHom ⟨fun g => g⁻¹ • e₀, continuous_inv.smul continuous_const⟩

/-- Along the fibre through `e₀`, followed by the right action, the winding cochain counts the
turns backwards. -/
theorem winding_loop (e₀ : circleBundle.E) (m : ℤ) :
    TopCat.pullCochain ℤ (orbitMap e₀) 1 winding (loop m) -
      TopCat.pullCochain ℤ (orbitMap e₀) 1 winding (loop 0) = -m := by
  refine (windingFun_rotate ((TopCat.of circleBundle.E).toSSetObjEquiv _
      ((TopCat.toSSet.map (orbitMap e₀)).app _ (loop 0)))
    _ ⟨fun z => 2 * Real.pi * (-m : ℤ) * (z : Fin 2 → ℝ) 1, continuous_const.mul
      ((continuous_apply 1).comp continuous_subtype_val)⟩ fun z => ?_).trans ?_
  · change (Circle.exp (2 * Real.pi * m * _))⁻¹ • e₀ = Circle.exp _ •
      (Circle.exp (2 * Real.pi * ((0 : ℤ) : ℝ) * _))⁻¹ • e₀
    simp [← Circle.exp_neg]
    rfl
  · simp [vertexChange, turns, mul_comm (2 * Real.pi), ← sub_eq_add_neg, sub_div]

end

end CircleBundleCochain

namespace TransgressionTests

universe u v

open CategoryTheory Simplicial Opposite IntegerLineBundle TransgressionCochains

noncomputable section

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (P : UniversalPrincipalBundle G) (F : Type v) [AddCommGroup F]

/-- The fibre inclusion at `e₀` is `g ↦ g⁻¹ • e₀`. -/
theorem fibreInclusion_apply (e₀ : P.E) (g : G) : P.fibreInclusion e₀ g = g⁻¹ • e₀ :=
  rfl

/-- The source's identification `g ↦ e₀ · g`: right multiplication in the group is the right
action of the principal bundle of `P`. -/
theorem fibreInclusion_eq_toPrincipalBundle_smul (e₀ : P.toPrincipalBundle.E) (g h : G) :
    MulOpposite.op g • e₀ = P.fibreInclusion e₀ g ∧
      MulOpposite.op h • MulOpposite.op g • e₀ = P.fibreInclusion e₀ (g * h) :=
  ⟨rfl, (mul_smul (MulOpposite.op h) (MulOpposite.op g) e₀).symm⟩

/-- The zero class is a transgression of the zero class, in every degree. -/
theorem isTransgression_zero (e₀ : P.E) (n : ℕ) : P.IsTransgression F e₀ n 0 0 :=
  ⟨0, 0, AddSubgroup.zero_mem _, rfl, map_zero _, rfl⟩

/-- Transgressions add: the relation `IsTransgression` is additive in the pair of classes. -/
theorem isTransgression_add (e₀ : P.E) (n : ℕ) (w w' : P.base.singularCohomology F (n + 1))
    (b b' : (TopCat.of G).singularCohomology F n) (h : P.IsTransgression F e₀ n w b)
    (h' : P.IsTransgression F e₀ n w' b') : P.IsTransgression F e₀ n (w + w') (b + b') := by
  obtain ⟨ω, β, hβ, rfl, hδ, rfl⟩ := h
  obtain ⟨ω', β', hβ', rfl, hδ', rfl⟩ := h'
  refine ⟨ω + ω', β + β', AddSubgroup.add_mem _ hβ hβ', rfl, ?_, rfl⟩
  rw [map_add, hδ, hδ']
  rfl

/-- The negative of a transgression is a transgression of the negative. -/
theorem isTransgression_neg (e₀ : P.E) (n : ℕ) (w : P.base.singularCohomology F (n + 1))
    (b : (TopCat.of G).singularCohomology F n) (h : P.IsTransgression F e₀ n w b) :
    P.IsTransgression F e₀ n (-w) (-b) := by
  obtain ⟨ω, β, hβ, rfl, hδ, rfl⟩ := h
  refine ⟨-ω, -β, AddSubgroup.neg_mem _ hβ, rfl, ?_, rfl⟩
  rw [map_neg, hδ]
  rfl

/-- Every class of `H^{n+1}(BG; F)` has a transgression, in every degree: it has a representing
cocycle that vanishes on the singular simplex at the base point, and the pullback of this cocycle
to the contractible space `EG` is a coboundary. -/
theorem exists_isTransgression (e₀ : P.E) (n : ℕ) (w : P.base.singularCohomology F (n + 1)) :
    ∃ b, P.IsTransgression F e₀ n w b := by
  obtain ⟨ω, rfl⟩ := QuotientAddGroup.mk_surjective w
  obtain ⟨η, β, hδ, hβ⟩ := exists_transgression_cochain F P e₀ (P.fibreInclusion e₀)
    (fun _ => rfl) n ω ω.2
  have hω' : (ω : P.base.SimplexCochain F (n + 1)) + P.base.singularCoboundary F n η ∈
      P.base.singularCocycles F (n + 1) :=
    AddSubgroup.add_mem _ ω.2 (AddMonoidHom.mem_ker.mpr (coboundary_coboundary F _ n η))
  refine ⟨_, ⟨_, hω'⟩, β, hβ, (mk_eq_mk_of_sub_mem F _ _ ω ⟨_, hω'⟩ ⟨η, ?_⟩).symm, hδ, rfl⟩
  exact (add_sub_cancel_left _ _).symm

/-- In degree `0`, the library's extension to `k = 1`, every class of `H¹(BG; F)` has a
transgression represented by a function on `G` that vanishes at the neutral element: subtract
from the cochain on `EG` its value at `e₀`. -/
theorem exists_isTransgression_normalised (e₀ : P.E) (w : P.base.singularCohomology F 1) :
    ∃ c : (TopCat.of G).singularCocycles F 0,
      P.IsTransgression F e₀ 0 w (QuotientAddGroup.mk c) ∧
        (c : (TopCat.of G).SimplexCochain F 0) (TopCat.toSSetObj₀Equiv.symm 1) = 0 := by
  obtain ⟨b, ω, β, hβ, hw, hδ, -⟩ := exists_isTransgression P F e₀ 0 w
  let k : F := β (TopCat.toSSetObj₀Equiv.symm e₀)
  have hfun : TopCat.pullCochain F (P.fibreInclusion e₀) 0 (β - fun _ => k) =
      TopCat.pullCochain F (P.fibreInclusion e₀) 0 β - fun _ => k := rfl
  have hβ' : TopCat.pullCochain F (P.fibreInclusion e₀) 0 (β - fun _ => k) ∈
      (TopCat.of G).singularCocycles F 0 := by
    rw [hfun]
    exact AddSubgroup.sub_mem _ hβ (AddMonoidHom.mem_ker.mpr (coboundary_const F _ k))
  refine ⟨⟨_, hβ'⟩, ⟨ω, β - fun _ => k, hβ', hw, ?_, rfl⟩, ?_⟩
  · rw [map_sub, hδ, coboundary_const, sub_zero]
  · change β ((TopCat.toSSet.map (P.fibreInclusion e₀)).app (op ⦋0⦌)
      (TopCat.toSSetObj₀Equiv.symm (1 : G))) - k = 0
    rw [map_obj₀, fibreInclusion_apply, inv_one, one_smul]
    exact sub_self _

/-- `normalisedTransgression` returns a transgression of `w`, in every degree: the default value in
its definition is never used. -/
theorem isTransgression_transgression (e₀ : P.E) (n : ℕ)
    (w : P.base.singularCohomology F (n + 1)) :
    P.IsTransgression F e₀ n w (P.normalisedTransgression F e₀ n w) := by
  have hex : ∃ b, P.IsTransgression F e₀ n w b ∧ ∃ c : (TopCat.of G).singularCocycles F n,
      QuotientAddGroup.mk c = b ∧ TopCat.pullCochain F
        (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} (1 : G))) n c ∈
          (TopCat.of PUnit.{u + 1}).singularCoboundaries F n := by
    cases n with
    | zero =>
      obtain ⟨c, hc, hc1⟩ := exists_isTransgression_normalised P F e₀ w
      exact ⟨_, hc, c, rfl, (pullCochain_const_mem_coboundaries_iff F 1 _).mpr hc1⟩
    | succ m =>
      obtain ⟨b, hb⟩ := exists_isTransgression P F e₀ (m + 1) w
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective b
      have : TotallyDisconnectedSpace (TopCat.of PUnit.{u + 1}) :=
        inferInstanceAs (TotallyDisconnectedSpace PUnit.{u + 1})
      exact ⟨_, hb, c, rfl, pullCochain_mem_coboundaries_of_totallyDisconnected F
        (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} (1 : G))) m c c.2⟩
  rw [UniversalPrincipalBundle.normalisedTransgression, dif_pos hex]
  exact hex.choose_spec.1

/-- The source's well-definedness of `T` for `k ≥ 2`: in the degrees `n + 1` of the fibre a class
has only one transgression, whatever cocycle represents it and whatever cochain on `EG` bounds its
pullback. -/
theorem isTransgression_unique (e₀ : P.E) (n : ℕ) (w : P.base.singularCohomology F (n + 1 + 1))
    (b₁ b₂ : (TopCat.of G).singularCohomology F (n + 1))
    (h₁ : P.IsTransgression F e₀ (n + 1) w b₁) (h₂ : P.IsTransgression F e₀ (n + 1) w b₂) :
    b₁ = b₂ := by
  obtain ⟨ω, β, hβ, hw, hδ, rfl⟩ := h₁
  obtain ⟨ω', β', hβ', hw', hδ', rfl⟩ := h₂
  obtain ⟨η, hη⟩ := exists_eq_add_coboundary F _ (n + 1) ω ω' (hw.trans hw'.symm)
  rw [hη] at hδ'
  exact mk_eq_mk_of_sub_mem F _ _ _ _ (pullCochain_sub_mem_coboundaries F P e₀ _ (fun _ => rfl) n
    ω η β β' hδ hδ' hβ hβ')

/-- For `k ≥ 2` the map `normalisedTransgression` is determined: its value at `w` is the one transgression
of `w`. -/
theorem transgression_eq_iff (e₀ : P.E) (n : ℕ) (w : P.base.singularCohomology F (n + 1 + 1))
    (b : (TopCat.of G).singularCohomology F (n + 1)) :
    P.normalisedTransgression F e₀ (n + 1) w = b ↔ P.IsTransgression F e₀ (n + 1) w b :=
  ⟨fun h => h ▸ isTransgression_transgression P F e₀ (n + 1) w, fun h =>
    isTransgression_unique P F e₀ n w _ _ (isTransgression_transgression P F e₀ (n + 1) w) h⟩

/-- The source's recipe for `T`, `k ≥ 2`: for any cocycle `ω` on `BG` that vanishes on the singular
simplex at the base point `π e₀`, and any cochain `β` on `EG` with `δ β = π^* ω`, the restriction
of `β` to the fibre is a cocycle and its class is the transgression of the class of `ω`. -/
theorem transgression_mk (e₀ : P.E) (n : ℕ) (ω : P.base.singularCocycles F (n + 1 + 1))
    (hω : TopCat.pullCochain F (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} (P.proj e₀)))
      (n + 1 + 1) ω = 0)
    (β : (TopCat.of P.E).SimplexCochain F (n + 1))
    (hδ : (TopCat.of P.E).singularCoboundary F (n + 1) β =
      TopCat.pullCochain F P.proj (n + 1 + 1) ω) :
    ∃ hβ : TopCat.pullCochain F (P.fibreInclusion e₀) (n + 1) β ∈
        (TopCat.of G).singularCocycles F (n + 1),
      P.normalisedTransgression F e₀ (n + 1) (QuotientAddGroup.mk ω) = QuotientAddGroup.mk ⟨_, hβ⟩ :=
  have hβ := (pullCochain_orbit_mem_cocycles_iff F P e₀ (P.fibreInclusion e₀) (fun _ => rfl)
    (n + 1) ω β hδ).mpr hω
  ⟨hβ, (transgression_eq_iff P F e₀ n _ _).mpr ⟨ω, β, hβ, rfl, hδ, rfl⟩⟩

/-- Every class of `H^k(BG; F)`, `k ≥ 2`, has a cocycle and a cochain as in the source's recipe,
and they compute its transgression. -/
theorem exists_transgression_eq_mk (e₀ : P.E) (n : ℕ)
    (w : P.base.singularCohomology F (n + 1 + 1)) :
    ∃ (ω : P.base.singularCocycles F (n + 1 + 1)) (β : (TopCat.of P.E).SimplexCochain F (n + 1))
      (hβ : TopCat.pullCochain F (P.fibreInclusion e₀) (n + 1) β ∈
        (TopCat.of G).singularCocycles F (n + 1)),
      QuotientAddGroup.mk ω = w ∧
      TopCat.pullCochain F (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} (P.proj e₀)))
        (n + 1 + 1) ω = 0 ∧
      (TopCat.of P.E).singularCoboundary F (n + 1) β =
        TopCat.pullCochain F P.proj (n + 1 + 1) ω ∧
      P.normalisedTransgression F e₀ (n + 1) w = QuotientAddGroup.mk ⟨_, hβ⟩ := by
  obtain ⟨ω, β, hβ, hw, hδ, hb⟩ := isTransgression_transgression P F e₀ (n + 1) w
  exact ⟨ω, β, hβ, hw, (pullCochain_orbit_mem_cocycles_iff F P e₀ (P.fibreInclusion e₀)
    (fun _ => rfl) (n + 1) ω β hδ).mp hβ, hδ, hb.symm⟩

/-- For `k ≥ 2` the transgression is additive. -/
theorem transgression_add (e₀ : P.E) (n : ℕ) (w w' : P.base.singularCohomology F (n + 1 + 1)) :
    P.normalisedTransgression F e₀ (n + 1) (w + w') =
      P.normalisedTransgression F e₀ (n + 1) w + P.normalisedTransgression F e₀ (n + 1) w' :=
  (transgression_eq_iff P F e₀ n _ _).mpr (isTransgression_add P F e₀ (n + 1) w w' _ _
    (isTransgression_transgression P F e₀ (n + 1) w)
    (isTransgression_transgression P F e₀ (n + 1) w'))

/-- For `k ≥ 2` the transgression of the zero class is zero. -/
theorem transgression_zero (e₀ : P.E) (n : ℕ) : P.normalisedTransgression F e₀ (n + 1) 0 = 0 :=
  (transgression_eq_iff P F e₀ n _ _).mpr (isTransgression_zero P F e₀ (n + 1))

/-- For `k ≥ 2` the transgression commutes with negatives. -/
theorem transgression_neg (e₀ : P.E) (n : ℕ) (w : P.base.singularCohomology F (n + 1 + 1)) :
    P.normalisedTransgression F e₀ (n + 1) (-w) = -P.normalisedTransgression F e₀ (n + 1) w :=
  (transgression_eq_iff P F e₀ n _ _).mpr (isTransgression_neg P F e₀ (n + 1) w _
    (isTransgression_transgression P F e₀ (n + 1) w))

/-- For `k ≥ 2` a transgression of `w` at the point `e₀` of `EG` is one at every other point
`e₁`: the fibres through the two points are identified with `G` by homotopic maps. -/
theorem isTransgression_succ_of_isTransgression (e₀ e₁ : P.E) (n : ℕ)
    (w : P.base.singularCohomology F (n + 1 + 1)) (b : (TopCat.of G).singularCohomology F (n + 1))
    (h : P.IsTransgression F e₀ (n + 1) w b) : P.IsTransgression F e₁ (n + 1) w b := by
  obtain ⟨ω, β, hβ, rfl, hδ, rfl⟩ := h
  obtain ⟨η, β₁, hδ₁, hβ₁, hsub⟩ := exists_transgression_cochain_at F P e₀ e₁
    (P.fibreInclusion e₀) (P.fibreInclusion e₁) (fun _ => rfl) (fun _ => rfl) n ω ω.2 β hδ hβ
  have hω' : (ω : P.base.SimplexCochain F (n + 1 + 1)) +
      P.base.singularCoboundary F (n + 1) η ∈ P.base.singularCocycles F (n + 1 + 1) :=
    AddSubgroup.add_mem _ ω.2 (AddMonoidHom.mem_ker.mpr (coboundary_coboundary F _ (n + 1) η))
  exact ⟨⟨_, hω'⟩, β₁, hβ₁, (mk_eq_mk_of_sub_mem F _ _ ω ⟨_, hω'⟩
    ⟨η, (add_sub_cancel_left _ _).symm⟩).symm, hδ₁,
    (mk_eq_mk_of_sub_mem F _ _ ⟨_, hβ⟩ ⟨_, hβ₁⟩ hsub).symm⟩

/-- For `k ≥ 2` the map `T` does not depend on the point of `EG` chosen to identify `G` with a
fibre. -/
theorem transgression_succ_eq (e₀ e₁ : P.E) (n : ℕ) (w : P.base.singularCohomology F (n + 1 + 1)) :
    P.normalisedTransgression F e₀ (n + 1) w = P.normalisedTransgression F e₁ (n + 1) w :=
  (transgression_eq_iff P F e₀ n _ _).mpr (isTransgression_succ_of_isTransgression P F e₁ e₀ n w _
    (isTransgression_transgression P F e₁ (n + 1) w))

/-- In degree `0` two transgressions of `w` represented by functions on `G` that vanish at the
neutral element are equal: the transgressions of `w` differ by constant functions. -/
theorem eq_of_isTransgression_normalised (e₀ : P.E) (w : P.base.singularCohomology F 1)
    (c₁ c₂ : (TopCat.of G).singularCocycles F 0)
    (h₁ : P.IsTransgression F e₀ 0 w (QuotientAddGroup.mk c₁))
    (h₂ : P.IsTransgression F e₀ 0 w (QuotientAddGroup.mk c₂))
    (hc₁ : (c₁ : (TopCat.of G).SimplexCochain F 0) (TopCat.toSSetObj₀Equiv.symm 1) = 0)
    (hc₂ : (c₂ : (TopCat.of G).SimplexCochain F 0) (TopCat.toSSetObj₀Equiv.symm 1) = 0) :
    c₁ = c₂ := by
  obtain ⟨ω, β, hβ, hw, hδ, hb⟩ := h₁
  obtain ⟨ω', β', hβ', hw', hδ', hb'⟩ := h₂
  obtain ⟨η, hη⟩ := exists_eq_add_coboundary F _ 0 ω ω' (hw.trans hw'.symm)
  rw [hη] at hδ'
  obtain ⟨k, hk⟩ := exists_pullCochain_sub_eq_const F P e₀ (P.fibreInclusion e₀) (fun _ => rfl)
    ω η β β' hδ hδ'
  have e₁ := congrArg Subtype.val (eq_of_mk_eq F _ _ _ hb)
  have e₂ := congrArg Subtype.val (eq_of_mk_eq F _ _ _ hb')
  change TopCat.pullCochain F (P.fibreInclusion e₀) 0 β = c₁ at e₁
  change TopCat.pullCochain F (P.fibreInclusion e₀) 0 β' = c₂ at e₂
  rw [e₁, e₂] at hk
  have hk0 : k = 0 := by
    have := congr_fun hk (TopCat.toSSetObj₀Equiv.symm 1)
    rw [Pi.sub_apply, hc₁, hc₂, sub_zero] at this
    exact this.symm
  refine Subtype.ext (sub_eq_zero.mp ?_).symm
  rw [hk, hk0]
  rfl

/-- In degree `0` the value of `normalisedTransgression` at `w` is determined: it is the one
transgression of `w` represented by a function on `G` that vanishes at the neutral element. -/
theorem normalisedTransgression_zero_eq_iff (e₀ : P.E) (w : P.base.singularCohomology F 1)
    (c : (TopCat.of G).singularCocycles F 0) :
    P.normalisedTransgression F e₀ 0 w = QuotientAddGroup.mk c ↔
      P.IsTransgression F e₀ 0 w (QuotientAddGroup.mk c) ∧
        (c : (TopCat.of G).SimplexCochain F 0) (TopCat.toSSetObj₀Equiv.symm 1) = 0 := by
  obtain ⟨c₀, hc₀, hc₀1⟩ := exists_isTransgression_normalised P F e₀ w
  have hex : ∃ b, P.IsTransgression F e₀ 0 w b ∧ ∃ c : (TopCat.of G).singularCocycles F 0,
      QuotientAddGroup.mk c = b ∧ TopCat.pullCochain F
        (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} (1 : G))) 0 c ∈
          (TopCat.of PUnit.{u + 1}).singularCoboundaries F 0 :=
    ⟨_, hc₀, c₀, rfl, (pullCochain_const_mem_coboundaries_iff F 1 _).mpr hc₀1⟩
  obtain ⟨hb, c', hc', hn⟩ := hex.choose_spec
  have hval : P.normalisedTransgression F e₀ 0 w = QuotientAddGroup.mk c' := by
    rw [UniversalPrincipalBundle.normalisedTransgression, dif_pos hex, hc']
  have hc'1 := (pullCochain_const_mem_coboundaries_iff F 1 _).mp hn
  rw [hval]
  constructor
  · intro h
    obtain rfl := eq_of_mk_eq F _ _ _ h
    exact ⟨hc' ▸ hb, hc'1⟩
  · rintro ⟨h, h1⟩
    rw [eq_of_isTransgression_normalised P F e₀ w c' c (hc' ▸ hb) h hc'1 h1]

/-- The normalised transgression is additive in degree `0` as well. -/
theorem normalisedTransgression_zero_add (e₀ : P.E) (w w' : P.base.singularCohomology F 1) :
    P.normalisedTransgression F e₀ 0 (w + w') =
      P.normalisedTransgression F e₀ 0 w + P.normalisedTransgression F e₀ 0 w' := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (P.normalisedTransgression F e₀ 0 w)
  obtain ⟨c', hc'⟩ := QuotientAddGroup.mk_surjective (P.normalisedTransgression F e₀ 0 w')
  obtain ⟨h, h1⟩ := (normalisedTransgression_zero_eq_iff P F e₀ w c).mp hc.symm
  obtain ⟨h', h1'⟩ := (normalisedTransgression_zero_eq_iff P F e₀ w' c').mp hc'.symm
  rw [← hc, ← hc']
  refine (normalisedTransgression_zero_eq_iff P F e₀ (w + w') (c + c')).mpr
    ⟨isTransgression_add P F e₀ 0 w w' _ _ h h', ?_⟩
  change (c : (TopCat.of G).SimplexCochain F 0) (TopCat.toSSetObj₀Equiv.symm 1) +
    (c' : (TopCat.of G).SimplexCochain F 0) (TopCat.toSSetObj₀Equiv.symm 1) = 0
  rw [h1, h1', add_zero]

/-- In degree `0` the transgression relation does not depend on the point of `EG`: a transgression
of `w ∈ H¹(BG; F)` at `e₀` is one at every `e₁`. -/
theorem isTransgression_zero_iff (e₀ e₁ : P.E) (w : P.base.singularCohomology F 1)
    (b : (TopCat.of G).singularCohomology F 0) :
    P.IsTransgression F e₀ 0 w b ↔ P.IsTransgression F e₁ 0 w b := by
  suffices key : ∀ e₀ e₁ : P.E, P.IsTransgression F e₀ 0 w b → P.IsTransgression F e₁ 0 w b from
    ⟨key e₀ e₁, key e₁ e₀⟩
  intro e₀ e₁ h
  obtain ⟨ω, β, hβ, hω, hδ, rfl⟩ := h
  let γ : (TopCat.of P.E).Path e₀ e₁ := TopCat.pathEquiv.symm (PathConnectedSpace.somePath e₀ e₁)
  let p : (TopCat.toSSet.obj (TopCat.of P.E)) _⦋1⦌ := TopCat.toSSetObj₁Equiv.symm γ.hom
  have hp0 : (TopCat.toSSet.obj (TopCat.of P.E)).δ 0 p = TopCat.toSSetObj₀Equiv.symm e₁ := by
    simp only [p, TopCat.δ_zero_toSSetObj₁Equiv.symm]
    exact congrArg _ γ.hom₁
  have hp1 : (TopCat.toSSet.obj (TopCat.of P.E)).δ 1 p = TopCat.toSSetObj₀Equiv.symm e₀ := by
    simp only [p, TopCat.δ_one_toSSetObj₁Equiv.symm]
    exact congrArg _ γ.hom₀
  let k : F := (ω : P.base.SimplexCochain F 1) ((TopCat.toSSet.map P.proj).app (op ⦋1⦌) p)
  have hk (g : G) : β (TopCat.toSSetObj₀Equiv.symm (g • e₁)) -
      β (TopCat.toSSetObj₀Equiv.symm (g • e₀)) = k := by
    let t : TopCat.of P.E ⟶ TopCat.of P.E := TopCat.ofHom ⟨fun x => g • x, continuous_const_smul g⟩
    have ht : t ≫ P.proj = P.proj := by
      ext x
      exact Quotient.sound (MulAction.mem_orbit x g)
    let q := (TopCat.toSSet.map t).app (op ⦋1⦌) p
    have h1 := congr_fun hδ q
    have hq (i : Fin 2) : (TopCat.toSSet.obj (TopCat.of P.E)).δ i q =
        (TopCat.toSSet.map t).app (op ⦋0⦌) ((TopCat.toSSet.obj (TopCat.of P.E)).δ i p) :=
      (SSet.δ_naturality_apply (TopCat.toSSet.map t) i p).symm
    rw [coboundary_zero_apply, hq 0, hq 1, hp0, hp1, map_obj₀, map_obj₀] at h1
    refine h1.trans ?_
    change (ω : P.base.SimplexCochain F 1)
      ((TopCat.toSSet.map P.proj).app (op ⦋1⦌) ((TopCat.toSSet.map t).app (op ⦋1⦌) p)) = k
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ht]
  have hfun : TopCat.pullCochain F (P.fibreInclusion e₁) 0 (β - fun _ => k) =
      TopCat.pullCochain F (P.fibreInclusion e₀) 0 β := by
    funext σ
    obtain ⟨g, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective σ
    change β ((TopCat.toSSet.map (P.fibreInclusion e₁)).app (op ⦋0⦌)
        (TopCat.toSSetObj₀Equiv.symm g)) - k =
      β ((TopCat.toSSet.map (P.fibreInclusion e₀)).app (op ⦋0⦌)
        (TopCat.toSSetObj₀Equiv.symm g))
    rw [map_obj₀, map_obj₀, fibreInclusion_apply, fibreInclusion_apply, ← hk g⁻¹]
    exact sub_sub_cancel _ _
  have hβ' : TopCat.pullCochain F (P.fibreInclusion e₁) 0 (β - fun _ => k) ∈
      (TopCat.of G).singularCocycles F 0 := hfun ▸ hβ
  refine ⟨ω, β - fun _ => k, hβ', hω, ?_, congrArg _ (Subtype.ext hfun)⟩
  rw [map_sub, hδ, coboundary_const, sub_zero]

/-- The transgression relation does not depend on the point of `EG`, in any degree. -/
theorem isTransgression_iff (e₀ e₁ : P.E) (n : ℕ) (w : P.base.singularCohomology F (n + 1))
    (b : (TopCat.of G).singularCohomology F n) :
    P.IsTransgression F e₀ n w b ↔ P.IsTransgression F e₁ n w b := by
  cases n with
  | zero => exact isTransgression_zero_iff P F e₀ e₁ w b
  | succ m =>
    exact ⟨isTransgression_succ_of_isTransgression P F e₀ e₁ m w b,
      isTransgression_succ_of_isTransgression P F e₁ e₀ m w b⟩

/-- The zero class is universally transgressive, in every degree. -/
theorem isUniversallyTransgressive_zero (n : ℕ) :
    P.IsUniversallyTransgressive F (0 : (TopCat.of G).singularCohomology F n) :=
  fun e₀ => ⟨0, isTransgression_zero P F e₀ n⟩

/-- Universally transgressive classes are closed under sums. -/
theorem isUniversallyTransgressive_add (n : ℕ) (b b' : (TopCat.of G).singularCohomology F n)
    (h : P.IsUniversallyTransgressive F b) (h' : P.IsUniversallyTransgressive F b') :
    P.IsUniversallyTransgressive F (b + b') := fun e₀ =>
  (h e₀).elim fun w hw => (h' e₀).elim fun w' hw' =>
    ⟨w + w', isTransgression_add P F e₀ n w w' b b' hw hw'⟩

/-- Universally transgressive classes are closed under negatives. -/
theorem isUniversallyTransgressive_neg (n : ℕ) (b : (TopCat.of G).singularCohomology F n)
    (h : P.IsUniversallyTransgressive F b) : P.IsUniversallyTransgressive F (-b) := fun e₀ =>
  (h e₀).elim fun w hw => ⟨-w, isTransgression_neg P F e₀ n w b hw⟩

/-- The source's definition: for `k ≥ 2` a class of `H^{k-1}(G; F)` is universally transgressive
exactly when it lies in the image of `T : H^k(BG; F) → H^{k-1}(G; F)`, whichever point of `EG`
identifies `G` with a fibre. -/
theorem isUniversallyTransgressive_succ_iff (n : ℕ)
    (b : (TopCat.of G).singularCohomology F (n + 1)) (e₀ : P.E) :
    P.IsUniversallyTransgressive F b ↔ b ∈ Set.range (P.normalisedTransgression F e₀ (n + 1)) := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h e₀
    exact ⟨w, (transgression_eq_iff P F e₀ n w b).mpr hw⟩
  · rintro ⟨w, rfl⟩ e₁
    exact ⟨w, isTransgression_succ_of_isTransgression P F e₀ e₁ n w _
      (isTransgression_transgression P F e₀ (n + 1) w)⟩

/-- In degree `3` with integer coefficients: the universally transgressive classes are the image
of `transgressionFour : H⁴(BG; ℤ) → H³(G; ℤ)`. -/
theorem isUniversallyTransgressive_three_iff (b : (TopCat.of G).singularCohomology ℤ 3)
    (e₀ : P.E) :
    P.IsUniversallyTransgressive ℤ b ↔ b ∈ Set.range (P.transgressionFour e₀) := by
  rw [isUniversallyTransgressive_succ_iff P ℤ 2 b e₀]
  rfl

/-- In every degree a class in the range of `normalisedTransgression` is universally transgressive. -/
theorem isUniversallyTransgressive_transgression (e₀ : P.E) (n : ℕ)
    (w : P.base.singularCohomology F (n + 1)) :
    P.IsUniversallyTransgressive F (P.normalisedTransgression F e₀ n w) := fun e₁ =>
  ⟨w, (isTransgression_iff P F e₀ e₁ n w _).mp (isTransgression_transgression P F e₀ n w)⟩

/-- In every degree it is enough to test one point of `EG`. -/
theorem isUniversallyTransgressive_iff (n : ℕ) (b : (TopCat.of G).singularCohomology F n)
    (e₀ : P.E) : P.IsUniversallyTransgressive F b ↔ ∃ w, P.IsTransgression F e₀ n w b :=
  ⟨fun h => h e₀, fun h e₁ => h.elim fun w hw =>
    ⟨w, (isTransgression_iff P F e₀ e₁ n w b).mp hw⟩⟩

/-- The source's range on a totally disconnected group, for instance a discrete one: the fibre has
no cohomology in degrees `n + 1`, so every transgression `H^{n+2}(BG; F) → H^{n+1}(G; F)` is `0`. -/
theorem transgression_succ_of_totallyDisconnected [TotallyDisconnectedSpace G] (e₀ : P.E) (n : ℕ)
    (w : P.base.singularCohomology F (n + 1 + 1)) : P.normalisedTransgression F e₀ (n + 1) w = 0 :=
  have := subsingleton_cohomology_of_totallyDisconnected F (TopCat.of G) n
  Subsingleton.elim _ _

end General

section IntegerLine

/-- On `ℝ → ℝ / ℤ` the transgressions of the winding class of the circle are exactly the classes
of the functions `m ↦ -(m + c)` on `ℤ`: the right action of `m` is the translation by `-m`, so the
floor cochain restricts to `m ↦ -m`, and every other choice changes it by a constant. -/
theorem isTransgression_winding_iff (e₀ : intLineBundle.E)
    (b : (TopCat.of (Multiplicative ℤ)).singularCohomology ℤ 0) :
    intLineBundle.IsTransgression ℤ e₀ 0 (QuotientAddGroup.mk (omegaCocycle e₀)) b ↔
      ∃ c : ℤ, b = -affineClass c := by
  constructor
  · rintro ⟨ω', β', hβ', hw, hδ, rfl⟩
    obtain ⟨c, hc⟩ := exists_pullCochain_eq_affineCochain e₀ (intLineBundle.fibreInclusion e₀)
      (fun _ => rfl) ω' hw β' hδ
    exact ⟨c, congrArg _ (Subtype.ext hc)⟩
  · rintro ⟨c, rfl⟩
    refine ⟨omegaCocycle e₀, beta e₀ + fun _ => -c, mem_cocycles_of_discrete ℤ _, rfl, ?_,
      congrArg _ (Subtype.ext (pullCochain_beta_add e₀ _ (fun _ => rfl) c))⟩
    rw [map_add, coboundary_const, add_zero]
    exact (pullCochain_omega e₀).symm

/-- On `ℝ → ℝ / ℤ` the transgressions of the zero class in degree `0` are exactly the constant
classes: at `k = 1` the class depends on the cochain chosen on `EG`. -/
theorem isTransgression_zero_iff_constClass (e₀ : intLineBundle.E)
    (b : (TopCat.of (Multiplicative ℤ)).singularCohomology ℤ 0) :
    intLineBundle.IsTransgression ℤ e₀ 0 0 b ↔ ∃ c : ℤ, b = constClass c := by
  constructor
  · rintro ⟨ω', β', hβ', hw, hδ, rfl⟩
    obtain ⟨c, hc⟩ := exists_pullCochain_eq_const e₀ (intLineBundle.fibreInclusion e₀)
      (fun _ => rfl) ω' hw β' hδ
    exact ⟨c, congrArg _ (Subtype.ext hc)⟩
  · rintro ⟨c, rfl⟩
    refine ⟨0, fun _ => c, mem_cocycles_of_discrete ℤ _, rfl, ?_, rfl⟩
    rw [coboundary_const]
    rfl

/-- The class of `m ↦ -(m + c)` is not a transgression of the zero class. -/
theorem not_isTransgression_zero_affineClass (e₀ : intLineBundle.E) (c : ℤ) :
    ¬ intLineBundle.IsTransgression ℤ e₀ 0 0 (-affineClass c) := fun h =>
  ((isTransgression_zero_iff_constClass e₀ _).mp h).elim fun c' hc' =>
    affineClass_ne_constClass c (-c') (neg_eq_iff_eq_neg.mp hc')

/-- The normalised transgression of the winding class is the class of the function `m ↦ -m` of
`ℤ`, the only one of the classes `m ↦ -(m + c)` that vanishes at the neutral element. -/
theorem normalisedTransgression_winding (e₀ : intLineBundle.E) :
    intLineBundle.normalisedTransgression ℤ e₀ 0 (QuotientAddGroup.mk (omegaCocycle e₀)) =
      -affineClass 0 :=
  let c : (TopCat.of (Multiplicative ℤ)).singularCocycles ℤ 0 :=
    ⟨affineCochain 0, mem_cocycles_of_discrete ℤ _⟩
  (normalisedTransgression_zero_eq_iff intLineBundle ℤ e₀ _ (-c)).mpr
    ⟨(isTransgression_winding_iff e₀ _).mpr ⟨0, rfl⟩, by
      change -(((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ)) + 0) = 0
      rfl⟩

/-- The normalised transgression of the zero class is `0`, although every constant class is a
transgression of it. -/
theorem normalisedTransgression_zero (e₀ : intLineBundle.E) :
    intLineBundle.normalisedTransgression ℤ e₀ 0 0 = 0 :=
  (normalisedTransgression_zero_eq_iff intLineBundle ℤ e₀ 0 0).mpr
    ⟨isTransgression_zero intLineBundle ℤ e₀ 0, rfl⟩

/-- The classes of the functions `m ↦ m + c` are universally transgressive. -/
theorem isUniversallyTransgressive_affineClass (c : ℤ) :
    intLineBundle.IsUniversallyTransgressive ℤ (affineClass c) :=
  neg_neg (affineClass c) ▸ isUniversallyTransgressive_neg intLineBundle ℤ 0 (-affineClass c)
    fun e₀ => ⟨_, (isTransgression_winding_iff e₀ _).mpr ⟨c, rfl⟩⟩

/-- The constant classes are universally transgressive. -/
theorem isUniversallyTransgressive_constClass (c : ℤ) :
    intLineBundle.IsUniversallyTransgressive ℤ (constClass c) := fun e₀ =>
  ⟨0, (isTransgression_zero_iff_constClass e₀ _).mpr ⟨c, rfl⟩⟩

/-- The class of the indicator function of `0 ∈ ℤ` is not universally transgressive: a
transgression restricts to an affine function on each orbit. -/
theorem not_isUniversallyTransgressive_classIndicator :
    ¬ intLineBundle.IsUniversallyTransgressive ℤ classIndicator := by
  intro h
  obtain ⟨w, ω, β, hβ, -, hδ, hb⟩ := h (0 : ℝ)
  exact pullCochain_ne_indicator (0 : ℝ) (intLineBundle.fibreInclusion (0 : ℝ)) (fun _ => rfl)
    ω β hδ (congrArg Subtype.val (eq_of_mk_eq ℤ _ _ _ hb))

/-- The source's range on `ℝ → ℝ / ℤ`: the group `ℤ` is discrete, so `T` vanishes for `k ≥ 2`. -/
theorem transgression_succ_intLineBundle (e₀ : intLineBundle.E) (n : ℕ)
    (w : intLineBundle.base.singularCohomology ℤ (n + 1 + 1)) :
    intLineBundle.normalisedTransgression ℤ e₀ (n + 1) w = 0 :=
  transgression_succ_of_totallyDisconnected intLineBundle ℤ e₀ n w

end IntegerLine

section CircleBundle

open CircleBundleCochain UniversalPrincipalBundleTerms

attribute [local instance] circleSphereAction continuousSMul_circleSphere contractibleSpace_sph

/-- The coboundary of a `0`-cochain of the circle takes the same value at all the loops at `1`,
namely `0`. -/
theorem coboundary_loop (f : (TopCat.of Circle).SimplexCochain ℤ 0) (m : ℤ) :
    (TopCat.of Circle).singularCoboundary ℤ 0 f (loop m) = 0 := by
  rw [coboundary_zero_apply, sub_eq_zero]
  refine congrArg f (TopCat.toSSetObj₀Equiv.injective ?_)
  have h : ∀ i : Fin 2, (TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.obj (TopCat.of Circle)).δ i (loop m)) : Circle) = 1 := fun i => by
    change Circle.exp (2 * Real.pi * m * (stdSimplex.map (S := ℝ)
      (SimplexCategory.δ i).toOrderHom (default : stdSimplex ℝ (Fin 1)) : Fin 2 → ℝ) 1) = 1
    rw [show (default : stdSimplex ℝ (Fin 1)) = stdSimplex.vertex 0 from Subsingleton.elim _ _,
      stdSimplex.map_vertex, mul_comm, ← mul_assoc]
    fin_cases i
    · simp [stdSimplex.vertex, SimplexCategory.δ]
      exact Circle.exp_eq_one.mpr ⟨m, by ring⟩
    · simp [stdSimplex.vertex, SimplexCategory.δ]
  rw [h 0, h 1]

/-- **A value in the source's range** (`k = 2`, integral coefficients, `G = U(1)`): on the
universal bundle `S(ℓ²) → P(ℓ²)` the winding class of `H²(BG; ℤ)`, whose pullback is the
coboundary of the cochain that counts turns in the sphere, transgresses to the class of a cocycle
of the circle which takes the value `-m` on the loop of `m` turns, relative to the constant one:
the right action turns backwards.  So `T` is not zero, that class is not `0`, and it is
universally transgressive. -/
theorem exists_transgression_circle (e₀ : circleBundle.E) :
    ∃ c : (TopCat.of Circle).singularCocycles ℤ 1,
      circleBundle.normalisedTransgression ℤ e₀ 1 (QuotientAddGroup.mk
        ⟨baseCochain, baseCochain_mem⟩) = QuotientAddGroup.mk c ∧
        (∀ m : ℤ, (c : (TopCat.of Circle).SimplexCochain ℤ 1) (loop m) -
          (c : (TopCat.of Circle).SimplexCochain ℤ 1) (loop 0) = -m) ∧
        circleBundle.normalisedTransgression ℤ e₀ 1 (QuotientAddGroup.mk
          ⟨baseCochain, baseCochain_mem⟩) ≠ 0 ∧
        circleBundle.IsUniversallyTransgressive ℤ
          (QuotientAddGroup.mk c : (TopCat.of Circle).singularCohomology ℤ 1) := by
  obtain ⟨η, β, hδ, hβ⟩ := exists_transgression_cochain ℤ circleBundle e₀
    (circleBundle.fibreInclusion e₀) (fun _ => rfl) 1 baseCochain baseCochain_mem
  have hcyc : β - winding - TopCat.pullCochain ℤ circleBundle.proj 1 η ∈
      (TopCat.of circleBundle.E).singularCocycles ℤ 1 := by
    rw [AddMonoidHom.mem_ker, map_sub, map_sub, hδ, ← pullCochain_baseCochain,
      ← pullCochain_coboundary]
    funext σ
    simp [TopCat.pullCochain]
  obtain ⟨f, hf⟩ := mem_coboundaries_of_contractibleSpace ℤ _ 0 _ hcyc
  have hω : baseCochain + circleBundle.base.singularCoboundary ℤ 1 η ∈
      circleBundle.base.singularCocycles ℤ 2 :=
    AddSubgroup.add_mem _ baseCochain_mem
      (AddMonoidHom.mem_ker.mpr (coboundary_coboundary ℤ _ 1 η))
  let c : (TopCat.of Circle).singularCocycles ℤ 1 := ⟨_, hβ⟩
  let w : circleBundle.base.singularCohomology ℤ 2 := QuotientAddGroup.mk ⟨_, hω⟩
  have hT : circleBundle.IsTransgression ℤ e₀ 1 w (QuotientAddGroup.mk c) :=
    ⟨_, β, hβ, rfl, hδ, rfl⟩
  have hval : ∀ m : ℤ, (c : (TopCat.of Circle).SimplexCochain ℤ 1) (loop m) -
      (c : (TopCat.of Circle).SimplexCochain ℤ 1) (loop 0) = -m := fun m => by
    have hb : ∀ j : ℤ, (c : (TopCat.of Circle).SimplexCochain ℤ 1) (loop j) =
        TopCat.pullCochain ℤ (orbitMap e₀) 1 winding (loop j) +
          TopCat.pullCochain ℤ (orbitMap e₀ ≫ circleBundle.proj) 1 η (loop j) := fun j => by
      have h0 := congr_fun (congrArg (TopCat.pullCochain ℤ (orbitMap e₀) 1) hf) (loop j)
      rw [pullCochain_coboundary, coboundary_loop] at h0
      rw [pullCochain_comp]
      simp only [TopCat.pullCochain, Pi.sub_apply] at h0 ⊢
      change β ((TopCat.toSSet.map (orbitMap e₀)).app (op ⦋1⦌) (loop j)) = _
      linarith
    have hη : TopCat.pullCochain ℤ (orbitMap e₀ ≫ circleBundle.proj) 1 η (loop m) =
        TopCat.pullCochain ℤ (orbitMap e₀ ≫ circleBundle.proj) 1 η (loop 0) := by
      refine congrArg η ((circleBundle.base.toSSetObjEquiv _).injective ?_)
      ext z
      exact (Quotient.sound (MulAction.mem_orbit e₀ _)).trans
        (Quotient.sound (MulAction.mem_orbit e₀ _)).symm
    rw [hb, hb, hη, add_sub_add_right_eq_sub, winding_loop]
  have heq := (transgression_eq_iff circleBundle ℤ e₀ 0 w _).mpr hT
  have hw : w = QuotientAddGroup.mk ⟨baseCochain, baseCochain_mem⟩ :=
    (mk_eq_mk_of_sub_mem ℤ _ _ ⟨_, baseCochain_mem⟩ ⟨_, hω⟩
      ⟨η, (add_sub_cancel_left _ _).symm⟩).symm
  refine ⟨c, hw ▸ heq, hval, ?_,
    heq ▸ isUniversallyTransgressive_transgression circleBundle ℤ e₀ 1 w⟩
  rw [← hw, heq]
  intro h0
  obtain ⟨g, hg⟩ := AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff c).mp h0)
  have h1 := hval 1
  rw [← hg, coboundary_loop, coboundary_loop] at h1
  simp at h1

end CircleBundle

end

end TransgressionTests
