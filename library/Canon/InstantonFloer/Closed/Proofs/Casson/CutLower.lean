/-
The velocities of the first side of a cut family.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.ConjugationVelocity
import Canon.InstantonFloer.Closed.Proofs.Casson.CriticalFamily
import Canon.InstantonFloer.Closed.Proofs.Casson.CutDecompose
import Canon.InstantonFloer.Closed.Proofs.Casson.CutLoops
import Canon.InstantonFloer.Closed.Proofs.Casson.VelocityFields
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PeriodTransport

/-!
# The first side of a cut family

A family of connections of a collar which solve the equation of the layers below a height, moved
in directions in which the values on the free loops of the first side have given velocities, gives
velocity fields of the first side.  Their periods on a level above the layers are the differential
of the layered left restriction, those of the orbit of a vector are covariant derivatives, and on
the free loops they take every value.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_lowerVelocities`: the velocities.
-/

open Set Metric Filter Topology Matrix InstantonFloer.Closed Canon.CassonHeegaard SU2Rep
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'}

/-- The differential of the identity of tuples. -/
theorem differentialMatrix_id_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : ℝ → SUTwoTuple κ} (hc : HasTangents c) :
    differentialMatrix (fun u : SUTwoTuple κ => u) (c 0) *ᵥ velocity c = velocity c :=
  ((show Canon.CassonHeegaard.IsSmoothFamily fun (_ : ℝ) (u : SUTwoTuple κ) => u from fun i =>
    isSmoothValue_apply i).velocity_comp 0 rfl hc).symm

namespace CollarLayers

variable {g N : ℕ} (C : CollarLayers o g) {T : Fin N → TwistCurve g}
  {ν : Fin N → Form M → Form M}
  (hν : ∀ k B, IsConnection B →
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (ν k B))
include hν

/-- Connections which agree below a height above all layers have the same gradients there. -/
theorem gradient_eq_of_eqOn_below {h : ℝ} (hh : 2 * (N : ℝ) ≤ h) {A B : Form M}
    (hA : IsConnection A) (hB : IsConnection B) (hAB : ∀ y ∈ C.below h, ∀ a, A a y = B a y)
    (k : Fin N) {x : M} (a : Fin 3) : ν k A a x = ν k B a x := by
  have hl := C.isLayer_layerMap e (T k) (layerHeight k)
  by_cases hy : x ∈ C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2))
  · obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hy
    have ht1 : ‖t.2‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 ht) (by norm_num)
    rw [hl.gradient_apply hA (hν k A hA) ht1, hl.gradient_apply hB (hν k B hB) ht1]
    refine congrArg (fun q => _ • imPart q) (holonomy_congr_alongCurve e fun r => ?_)
    have hz : C.layerMap e (T k) (layerHeight k) (t.1 + r, t.2) ∈ C.below h :=
      C.layer_subset_below T (by linarith) k ⟨(t.1 + r, t.2), ⟨mem_univ _, ht⟩, rfl⟩
    simp only [alongCurve, hAB _ hz]
  · rw [hl.gradient_eq_zero hA (hν k A hA) hy, hl.gradient_eq_zero hB (hν k B hB) hy]

variable {Q : Type*} [TopologicalSpace Q] {P : PerturbationFamily e} {π : Q → P.Element}
  {s u : Q → Fin N → ℝ}
  (hgrad : ∀ q B, IsConnection B → ∀ a x, P.gradient (π q) B a x = ∑ k, s q k • ν k B a x)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
include hgrad

/-- **The velocities of the first side.**  Along lines of parameters on which the connections of
a family solve the equation of the times below `h` and the values on the free loops move with
given velocities, minus the derivatives solve the linearised equation, are closed above the
layers with the periods of the differential of the layered restriction on a level, are covariant
derivatives for orbits and take all periods near the side. -/
theorem exists_lowerVelocities
    (hw : FreeGroup.lift C.leftWord (Canon.SurfaceWord.orientableWord g) = 1)
    (hsu : ∀ q k, s q k = C.bandSign e (T k) * u q k)
    {A : W → Form M} (hA : ∀ v, IsConnection (A v))
    (hAs : ∀ c, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => A p.1 c p.2)
    (hline : ∀ v r, ∀ᶠ z in 𝓝 (C.collar (C.base, r)), ∀ c, A v c z = 0)
    {θ : Q → W} (hθ : Continuous θ) {L : Q → (Fin g × Fin 3 → ℝ) →ₗ[ℝ] W}
    (hL : ∀ f, Continuous fun q => L q f) {B : Q → Form M} (hB : ∀ q, IsConnection (B q))
    {h : ℝ} (h0 : 0 < h) (hh : 2 * (N : ℝ) ≤ h)
    (hBA : ∀ q, ∀ z ∈ C.below h, ∀ c, B q c z = A (θ q) c z)
    {x : Q → SUTwoTuple (Fin g)}
    (htup : ∀ q f, ∃ tup : ℝ → SUTwoTuple (Fin g), HasTangents tup ∧ tup 0 = x q ∧
      velocity tup = f ∧ ∀ t : ℝ,
        (∀ z ∈ C.below h, ∀ c, starCurvature e (A (θ q + t • L q f)) c z +
          ∑ k, s q k • ν k (A (θ q + t • L q f)) c z = 0) ∧
        ∀ τ : PathTransport C.U (unitary ℍ[ℝ]),
          IsFlatTransport e (A (θ q + t • L q f)) Subtype.val τ → C.leftTuple τ = tup t) :
    ∃ vel : Q → (Fin g × Fin 3 → ℝ) →ₗ[ℝ] formFields e,
      (∀ f, Continuous fun p : Q × M => (vel p.1 f).1 p.2) ∧
      (∀ q f, ∀ z ∈ C.below h, (formHessian P (π q) (hB q) (vel q f)).1 z = 0) ∧
      (∀ q f l, 2 * (N : ℝ) - 1 / 2 ≤ l → ∀ z ∈ C.heights (Ioo l h), ∀ c,
        starCovCurl e (B q) (toPair (vel q f).1).2 c z = 0) ∧
      (∀ q f r (hr : Continuous fun p => C.collar (p, r)), 0 < r → 2 * (N : ℝ) - 1 / 2 < r →
        r < h → ∀ (τ : PathTransport C.surface (unitary ℍ[ℝ])),
          IsFlatTransport e (B q) (fun p => C.collar (p, r)) τ →
        ∀ (p : Fin g × Fin 2 → Path C.base C.base),
          (∀ j, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p j)) = C.generators j) →
        ∀ j, period e (B q) (toPair (vel q f).1).2 ((p j).map hr) =
          transportVector (τ.toFun (p j)) (imQuaternion fun m =>
            (differentialMatrix (layerWord T (u q) ∘ restriction C.leftWord) (x q) *ᵥ f)
              (j, m))) ∧
      (∀ q (η : ℍ[ℝ]), η.re = 0 → ∀ r, 0 ≤ r → r < h → ∃ ψ, ψ (C.collar (C.base, r)) = η ∧
        IsPrimitiveOn e (B q) (toPair (vel q (orbitMatrix (x q) *ᵥ imCoords η)).1).2
          (C.below h) ψ) ∧
      ∀ l, 0 < l → l ≤ 1 / 2 → l ≤ h → ∃ (xU : C.below l) (p : Fin g → Path xU xU),
        Subgroup.closure (range fun i =>
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤ ∧
        ∀ q (η : Fin g → ℍ[ℝ]), (∀ i, (η i).re = 0) → ∃ f, ∀ i,
          period e (B q) (toPair (vel q f).1).2 ((p i).map continuous_subtype_val) = η i := by
  have hAs' : ∀ c, ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : W × M => A p.1 c p.2) (univ ×ˢ univ) := fun c => (hAs c).contMDiffOn
  obtain ⟨vel, hvel, hvelc⟩ := exists_velocityFields e isOpen_univ (fun v _ => hA v) hAs' hθ
    (fun _ => mem_univ _) hL
  have hbelow : ∀ {l l' : ℝ}, l ≤ l' → C.below l ⊆ C.below l' := fun hll =>
    union_subset_union_right _ (image_mono (prod_mono subset_rfl (Iio_subset_Iio hll)))
  have hhgt : ∀ l : ℝ, C.heights (Ioo l h) ⊆ C.below h := fun l =>
    (image_mono (prod_mono subset_rfl Ioo_subset_Iio_self)).trans subset_union_right
  -- the connections of the lines are flat off the layers
  have hAflat : ∀ q f (t : ℝ), ∀ z ∈ C.below h,
      (∀ p r, z = C.collar (p, r) → r ∉ Icc (1 / 2) (2 * (N : ℝ) - 1 / 2)) →
      ∀ c, starCurvature e (A (θ q + t • L q f)) c z = 0 := fun q f t z hz hzr => by
    obtain ⟨tup, -, -, -, htt⟩ := htup q f
    exact C.starCurvature_eq_zero_of_height e (hA _) (fun k => hν k _ (hA _))
      ((htt t).1 z hz) hzr
  have hlow : ∀ {l : ℝ}, 0 < l → l ≤ 1 / 2 → ∀ z ∈ C.below l, ∀ p r, z = C.collar (p, r) →
      r ∉ Icc (1 / 2 : ℝ) (2 * (N : ℝ) - 1 / 2) := fun hl0 hl z hz p r hr hr' => by
    rw [hr, C.collar_mem_below hl0] at hz
    linarith [hr'.1]
  have hhigh : ∀ {l : ℝ}, 2 * (N : ℝ) - 1 / 2 ≤ l → ∀ z ∈ C.heights (Ioo l h), ∀ p r,
      z = C.collar (p, r) → r ∉ Icc (1 / 2 : ℝ) (2 * (N : ℝ) - 1 / 2) :=
    fun hl z hz p r hr hr' => by
      rw [hr, C.collar_mem_heights] at hz
      linarith [hz.1, hr'.2]
  -- below `h` each connection is that of the parameter
  have hAB : ∀ q, ∀ z ∈ C.below h, ∀ c, A (θ q + (0 : ℝ) • L q 0) c z = B q c z := by
    intro q z hz c
    rw [zero_smul, add_zero, hBA q z hz c]
  have hBeq : ∀ q, ∀ z ∈ C.below h, ∀ c,
      starCurvature e (B q) c z + ∑ k, s q k • ν k (B q) c z = 0 := fun q z hz c => by
    obtain ⟨tup, -, -, -, htt⟩ := htup q 0
    rw [← (htt 0).1 z hz c, starCurvature_congr_germ e (fun c' =>
      eventually_of_mem ((C.isOpen_below h0).mem_nhds hz) fun y hy => hAB q y hy c') c]
    simp only [C.gradient_eq_of_eqOn_below hν hh (hA _) (hB q) (hAB q)]
  have hBflat : ∀ q, ∀ z ∈ C.below h,
      (∀ p r, z = C.collar (p, r) → r ∉ Icc (1 / 2) (2 * (N : ℝ) - 1 / 2)) →
      ∀ c, starCurvature e (B q) c z = 0 := fun q z hz hzr =>
    C.starCurvature_eq_zero_of_height e (hB q) (fun k => hν k _ (hB q)) (hBeq q z hz) hzr
  -- the periods near the side
  have hside : ∀ l, 0 < l → l ≤ 1 / 2 → l ≤ h → ∃ (xU : C.below l) (p : Fin g → Path xU xU),
      (xU : M) = C.collar (C.base, 0) ∧ Subgroup.closure (range fun i =>
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤ ∧
      ∀ q τ, IsFlatTransport e (B q) (Subtype.val : C.below l → M) τ →
        (fun i => unitaryMatrix (τ.toFun (p i))⁻¹) = x q ∧
        ∀ f i, period e (B q) (toPair (vel q f).1).2 ((p i).map continuous_subtype_val) =
          transportVector (τ.toFun (p i)) (imQuaternion fun m => f (i, m)) := by
    intro l hl0 hl hlh
    obtain ⟨p₀, hp₀, hgen⟩ := C.exists_lowerLoops l
    set incl : C(↥C.U, ↥(C.below l)) :=
      ⟨Set.inclusion subset_union_left, continuous_inclusion subset_union_left⟩
    refine ⟨_, fun i => (p₀ i).map incl.continuous, C.coe_inclusion C.base, hgen,
      fun q τ hτ => ?_⟩
    have hlev : ∀ v (σ : PathTransport (C.below l) (unitary ℍ[ℝ])),
        IsFlatTransport e (A v) Subtype.val σ → ∀ y : SUTwoTuple (Fin g),
        (∀ σ' : PathTransport C.U (unitary ℍ[ℝ]), IsFlatTransport e (A v) Subtype.val σ' →
          C.leftTuple σ' = y) →
        ∀ i, unitaryMatrix (σ.toFun ((p₀ i).map incl.continuous))⁻¹ = y i :=
      fun v σ hσ y hy i => by
        rw [← congrFun (hy (σ.comap incl) (hσ.comap incl)) i, leftTuple, ← hp₀ i,
          PathTransport.holonomyHom_mk]
        rfl
    have hx : (fun i => unitaryMatrix (τ.toFun ((p₀ i).map incl.continuous))⁻¹) = x q := by
      obtain ⟨tup, -, htup0, -, htt⟩ := htup q 0
      have hτ' := hτ.congr (hB q) continuous_subtype_val (fun z => eventually_of_mem
        ((C.isOpen_below hl0).mem_nhds z.2) fun y hy =>
          hBflat q y (hbelow hlh hy) (hlow hl0 hl y hy)) (hA (θ q + (0 : ℝ) • L q 0)) fun z =>
        eventually_of_mem ((C.isOpen_below hl0).mem_nhds z.2) fun y hy => hAB q y (hbelow hlh hy)
      funext i
      rw [hlev _ τ hτ' (tup 0) (htt 0).2 i, htup0]
    refine ⟨hx, fun f i => ?_⟩
    obtain ⟨tup, htan, htup0, hvf, htt⟩ := htup q f
    have hper := (period_velocity_line (e := e) isOpen_univ (fun v _ => hA v) hAs' (hB q)
      (w₀ := θ q) (mem_univ _) (ξ := L q f) (C.isOpen_below hl0)
      (fun z hz => hBA q z (hbelow hlh hz))
      (fun t _ z hz => hAflat q f t z (hbelow hlh hz) (hlow hl0 hl z hz))
      continuous_subtype_val (fun z : C.below l => z.2) (fun i => (p₀ i).map incl.continuous)
      (φ := fun v => v) (fun i => isSmoothValue_apply i) htan
      (fun t _ σ hσ i => hlev _ σ hσ _ (htt t).2 i)).2 τ hτ i
    rw [hvel, hper, differentialMatrix_id_mulVec htan, hvf]
    rfl
  have hsol : ∀ q f, ∀ z ∈ C.below h, (formHessian P (π q) (hB q) (vel q f)).1 z = 0 :=
    fun q f z hz => by
      obtain ⟨tup, -, -, -, htt⟩ := htup q f
      refine formHessian_velocity_eq_zero_of_eqOn isOpen_univ (fun v _ => hA v) hAs' (hB q)
        (mem_univ (θ q)) (C.isOpen_below h0) (hBA q) (hvel q f) hz (fun t _ c => ?_)
        fun B₁ B₂ h₁ h₂ h12 c => ?_
      · rw [hgrad q _ (hA _)]
        exact (htt t).1 z hz c
      · rw [hgrad q _ h₁, hgrad q _ h₂]
        simp only [C.gradient_eq_of_eqOn_below hν hh h₁ h₂ h12]
  refine ⟨vel, hvelc, hsol, fun q f l hl z hz c => ?_,
    fun q f r hr hr0 hrN hrh τ hτ p hp j => ?_, fun q η hη r hr0 hrh => ?_,
    fun l hl0 hl hlh => ?_⟩
  · -- closed above the layers
    have hoff : ∀ k : Fin N,
        z ∉ C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2)) := fun k hk => by
      obtain ⟨y, r, rfl, hr⟩ := C.exists_height_of_mem e _ _ hk
      have : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
      simp only [layerHeight] at hr
      linarith [hr.2, (C.collar_mem_heights.1 hz).1]
    have h := (C.formHessian_apply_eq_iff hν (hgrad q) (hB q) (v := (0 : formFields e)) hoff).1
      (hsol q f z (hhgt l hz)) c
    simpa using h
  · -- periods on the level
    set l := max 0 (2 * (N : ℝ) - 1 / 2) with hldef
    have hlr : ∀ y : C.surface, C.collar (y, r) ∈ C.heights (Ioo l h) := fun y =>
      C.collar_mem_heights.2 ⟨max_lt hr0 hrN, hrh⟩
    obtain ⟨tup, htan, htup0, hvf, htt⟩ := htup q f
    obtain ⟨hφs, -, -⟩ := layerWord_restriction_props T (u q) hw
    have hper := (period_velocity_line (e := e) isOpen_univ (fun v _ => hA v) hAs' (hB q)
      (w₀ := θ q) (mem_univ _) (ξ := L q f) (C.isOpen_heights isOpen_Ioo)
      (fun z hz => hBA q z (hhgt l hz))
      (fun t _ z hz => hAflat q f t z (hhgt l hz) (hhigh (le_max_right _ _) z hz))
      hr hlr p (φ := layerWord T (u q) ∘ restriction C.leftWord) hφs htan
      fun t _ σ hσ i => ?_).2 τ hτ j
    · rw [hvel, hper, htup0, hvf]
      rfl
    obtain ⟨σU, hσU⟩ := exists_isFlatTransport_of_flat (e := e) (hA (θ q + t • L q f))
      (continuous_subtype_val (p := (· ∈ C.U))) fun y => eventually_of_mem
        ((C.isOpen_below (lt_min (by norm_num) h0 : (0 : ℝ) < min (1 / 2) h)).mem_nhds
          (Or.inl y.2)) fun z hz => hAflat q f t z (hbelow (min_le_right _ _) hz)
            (hlow (lt_min (by norm_num) h0) (min_le_left _ _) z hz)
    have hlt := C.levelTuple_eq_layerWord e (T := T) (s := u q) (hA (θ q + t • L q f)) h0 hh
      (fun k => hν k _ (hA _)) (fun z hz c => by simpa [hsu] using (htt t).1 z hz c)
      (hline _) hrN hrh hσU hσ
    rw [(htt t).2 σU hσU] at hlt
    refine Eq.trans ?_ (congrFun hlt i)
    rw [levelTuple, ← hp i, PathTransport.holonomyHom_mk]
  · -- orbits
    obtain ⟨xU, p, hxU, hgen, hper⟩ := hside (min (1 / 2) h) (lt_min (by norm_num) h0)
      (min_le_left _ _) (min_le_right _ _)
    have : LocallyPathConnectedSpace M :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    have hl0 : (0 : ℝ) < min (1 / 2) h := lt_min (by norm_num) h0
    have : PathConnectedSpace ↥(C.below (min (1 / 2) h)) := isPathConnected_iff_pathConnectedSpace.1
      ((C.isOpen_below hl0).isConnected_iff_isPathConnected.1 (C.isConnected_below hl0))
    have hflat : ∀ z ∈ C.below (min (1 / 2) h), ∀ c, starCurvature e (B q) c z = 0 :=
      fun z hz => hBflat q z (hbelow (min_le_right _ _) hz) (hlow hl0 (min_le_left _ _) z hz)
    obtain ⟨τ, hτ⟩ := exists_isFlatTransport_of_flat (e := e) (hB q)
      (continuous_subtype_val (p := (· ∈ C.below (min (1 / 2) h)))) fun y =>
        eventually_of_mem ((C.isOpen_below hl0).mem_nhds y.2) hflat
    obtain ⟨hx, hperf⟩ := hper q τ hτ
    obtain ⟨ψ, hψ0, hψ⟩ := C.exists_isPrimitiveOn_below T (s q) hν (hB q)
      (isSmoothPair_toPair (vel q (orbitMatrix (x q) *ᵥ imCoords η)).1).2.2 hη hl0
      (min_le_left _ _) (min_le_right _ _) (hBeq q) hflat xU p hgen hτ
      (fun i => by rw [hperf, hx]; rfl)
      (fun z hz => (C.formHessian_apply_eq_zero_iff hν (hgrad q) (hB q)).1 (hsol q _ z hz))
    refine ⟨ψ, ?_, hψ⟩
    have hseg : ∀ t ∈ uIcc 0 r, C.collar (C.base, t) ∈ C.below h := fun t ht => by
      rw [uIcc_of_le hr0] at ht
      exact (C.collar_mem_below h0).2 (ht.2.trans_lt hrh)
    have hzero : ∀ v t c, A v c (C.collar (C.base, t)) = 0 := fun v t c =>
      (hline v t).self_of_nhds c
    rw [C.eq_of_isPrimitiveOn_line hψ hseg (fun t ht => ?_) fun t ht => ?_, ← hxU, hψ0]
    · simp [alongCurve, hBA q _ (hseg t ht), hzero]
    · simp [alongCurve, hvel, hzero]
  · -- all periods
    obtain ⟨xU, p, -, hgen, hper⟩ := hside l hl0 hl hlh
    refine ⟨xU, p, hgen, fun q η hη => ?_⟩
    obtain ⟨τ, hτ⟩ := exists_isFlatTransport_of_flat (e := e) (hB q)
      (continuous_subtype_val (p := (· ∈ C.below l))) fun y =>
        eventually_of_mem ((C.isOpen_below hl0).mem_nhds y.2) fun z hz =>
          hBflat q z (hbelow hlh hz) (hlow hl0 hl z hz)
    obtain ⟨f, hf⟩ := exists_period_eq (fun i => τ.toFun (p i)) hη
    exact ⟨f, fun i => ((hper q τ hτ).2 f i).trans (hf i)⟩

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
