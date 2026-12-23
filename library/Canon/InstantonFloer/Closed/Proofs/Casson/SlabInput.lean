/-
The slab forms and the puncture form of a continuous family of flat connections on a slab.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.FiniteComplex
import Canon.InstantonFloer.Closed.Proofs.Casson.PunctureForm
import Canon.InstantonFloer.Closed.Proofs.Casson.SlabForms
import Canon.InstantonFloer.Closed.Proofs.Casson.SlabPeriods

/-!
# The forms of a slab over the relator

A continuous family of connections flat on a slab of the collar has forms on a smaller slab
with every period on loops lifting the generators of the surface at a height, and with the
covariant curl the puncture form of the differential of the relator. The puncture form is
supported by the tube over a disc, has no divergence there and, where the connection vanishes
on the slab, is the density of the puncture times the constant function.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_slabInput`: the forms.
-/

open InstantonFloer.Closed Set Filter Metric Topology MeasureTheory Canon.CassonHeegaard
open scoped Manifold ContDiff Quaternion unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The transport of vectors by a unitary as a linear map. -/
private def transportLinear (k : unitary ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  (LinearMap.mulRight ℝ (k : ℍ[ℝ])).comp (LinearMap.mulLeft ℝ (star (k : ℍ[ℝ])))

namespace CollarLayers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  {o o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'} {g : ℕ} (C : CollarLayers o g)
  {Q : Type*} [TopologicalSpace Q]

/-- **The slab forms of a flat family.**  There are loops at the height `t₀` lifting the
generators, off a disc of radius `r`, forms `w` with every period on them and with curl the form
`β` of the differential of the relator, and `β` is without divergence, supported over that disc
a density of total mass `-1` times parallel functions with every value, the constants where the
connection vanishes. -/
theorem exists_slabInput {A : Q → Form M} (hA : ∀ q, IsConnection (A q))
    (hAc : ∀ c, Continuous fun p : Q × M => A p.1 c p.2) {l a₁ t₀ b₁ h : ℝ}
    (hflat : ∀ q, ∀ x ∈ C.heights (Ioo l h), ∀ c, starCurvature e (A q) c x = 0)
    (hl : l < a₁) (ht₀ : t₀ ∈ Ioo a₁ b₁) (hh : b₁ < h) :
    ∃ (loop : Fin g × Fin 2 → Path (C.collar (C.base, t₀)) (C.collar (C.base, t₀)))
      (lift : Fin g × Fin 2 → Path C.base C.base) (R : Q → Slots g →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (w : Q → Slots g →ₗ[ℝ] Form M) (β : Q → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Form M) (r : ℝ)
      (area : E2 → ℝ),
      r ∈ Ioo 0 1 ∧
      (∀ j t, loop j t = C.collar (lift j t, t₀) ∧ lift j t ∉ C.disc '' closedBall 0 r) ∧
      (∀ j, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lift j)) = C.generators j) ∧
      (∀ q τ, IsFlatTransport e (A q) (fun y => C.collar (y, t₀)) τ →
        R q = Matrix.toEuclideanLin (relatorDifferential (C.levelTuple τ))) ∧
      ((∀ q z c, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w q z c) (C.heights (Ioo a₁ b₁))) ∧
        (∀ q z c, ∀ x ∈ C.heights (Ioo a₁ b₁), (w q z c x).re = 0) ∧
        (∀ z c, ContinuousOn (fun p : Q × M => w p.1 z c p.2)
          (univ ×ˢ C.heights (Ioo a₁ b₁))) ∧
        (∀ z c i, ContinuousOn (fun p : Q × M => e.deriv i (w p.1 z c) p.2)
          (univ ×ˢ C.heights (Ioo a₁ b₁)))) ∧
      ((∀ q u c, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (β q u c) (C.heights (Ioo a₁ b₁))) ∧
        (∀ q u c, ∀ x ∈ C.heights (Ioo a₁ b₁), (β q u c x).re = 0) ∧
        (∀ u c, ContinuousOn (fun p : Q × M => β p.1 u c p.2)
          (univ ×ˢ C.heights (Ioo a₁ b₁))) ∧
        (∀ u c i, ContinuousOn (fun p : Q × M => e.deriv i (β p.1 u c) p.2)
          (univ ×ˢ C.heights (Ioo a₁ b₁)))) ∧
      (∀ q z, ∀ x ∈ C.heights (Ioo a₁ b₁), ∀ c,
        starCovCurl e (A q) (w q z) c x = β q (R q z) c x) ∧
      (∀ q u, ∀ x ∈ C.heights (Ioo a₁ b₁), covAdjoint e (A q) (β q u) x = 0) ∧
      (∀ q τ, IsFlatTransport e (A q) (fun y => C.collar (y, t₀)) τ → ∀ z j,
        period e (A q) (w q z) (loop j) =
          transportVector (τ.toFun (lift j)) (imQuaternion fun i => z (j, i))) ∧
      (∀ q z, (∀ j, period e (A q) (w q z) (loop j) = 0) → z = 0) ∧
      (∀ q u, ∀ p, p ∉ C.disc '' closedBall (0 : E2) r → ∀ t ∈ Ioo a₁ b₁,
        ∀ c, β q u c (C.collar (p, t)) = 0) ∧
      (∫ v in closedBall (0 : E2) r, area v) = -1 ∧
      (∀ q u, ∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r,
        (∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 0)
          (layerVec 1) c • β q u c (C.collar (C.disc s.2, s.1)) = 0) ∧
        ∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 0)
          (layerVec 2) c • β q u c (C.collar (C.disc s.2, s.1)) = 0) ∧
      (∀ q, ∃ (U : Set M) (x₁ : M) (η : EuclideanSpace ℝ (Fin 3) → M → ℍ[ℝ]), IsOpen U ∧
        IsPreconnected U ∧ x₁ ∈ U ∧
        (∀ s ∈ Icc a₁ b₁ ×ˢ closedBall (0 : E2) r, C.collar (C.disc s.2, s.1) ∈ U) ∧
        (∀ u, ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (η u) x ∧
          ∀ c, covDeriv e (A q) (η u) c x = 0) ∧
        (∀ v : ℍ[ℝ], v.re = 0 → ∃ u, η u x₁ = v) ∧
        ∀ u, ∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r,
          ∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 1)
            (layerVec 2) c • β q u c (C.collar (C.disc s.2, s.1)) =
              area s.2 • η u (C.collar (C.disc s.2, s.1))) ∧
      ∀ q, (∀ x ∈ C.heights (Ioo l h), ∀ c, A q c x = 0) →
        ∀ u, ∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r,
          ∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 1)
            (layerVec 2) c • β q u c (C.collar (C.disc s.2, s.1)) =
              area s.2 • imQuaternion fun i => u i := by
  have ht : t₀ ∈ Ioo l h := ⟨hl.trans ht₀.1, ht₀.2.trans hh⟩
  obtain ⟨x₀, c₁, τ, p, s, γ, ρ, hUo, hUc, hUsub, hx₀, hρ, hτ, hp, -, hγ, hclass, hlev, -,
    hval⟩ := C.exists_puncturedPeriods (e := e) hA ht (fun a => (hAc a).continuousOn) hflat
  obtain ⟨x₀, hx₀m⟩ := x₀
  simp only at hx₀
  subst hx₀
  choose lift hlift hpl using hclass
  -- the periods with values a basis
  set bas := (EuclideanSpace.basisFun ((Fin g × Fin 2) × Fin 3) ℝ).toBasis with hbas
  choose P hPc hP using fun i => hval (fun _ => ⇑(bas i)) continuous_const
  let R : Q → Slots g →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := fun q =>
    Matrix.toEuclideanLin (relatorDifferential fun j => unitaryMatrix ((τ q).toFun (p j))⁻¹)
  -- the gauges of the tube
  set φ := C.heightMap C.disc
  set T := φ '' (Ioo l h ×ˢ ball (0 : E2) 2)
  have hT : IsOpen T := C.isOpenEmbedding_tube.isOpenMap _ (isOpen_Ioo.prod isOpen_ball)
  have hTh : T ⊆ C.heights (Ioo l h) := by
    rintro _ ⟨u, ⟨hu, -⟩, rfl⟩
    exact C.collar_mem_heights.2 hu
  have hTc := C.isSimplyConnected_tube (ht.1.trans ht.2)
    (mem_ball_self (x := (0 : E2)) two_pos)
    ((convex_ball (0 : E2) 2).starConvex (mem_ball_self two_pos))
  have hγ' : ∀ t : I, (γ t : M) =
      φ (t₀, !₂[Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t)]) := fun t => by
    rw [hγ t]
    simp [φ, heightMap, discCircle]
  have hc₁ : (c₁ : M) ∈ T := by
    rw [← γ.source, hγ' 0]
    refine ⟨_, ⟨ht, ?_⟩, rfl⟩
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  obtain ⟨k, hk, hkc⟩ := exists_gaugeFamily hA hT hTc (fun a => (hAc a).continuousOn)
    (fun q z hz => hflat q z (hTh hz)) hc₁
  let K : Q → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℍ[ℝ] := fun q =>
    transportLinear ((τ q).toFun s) ∘ₗ imQuaternion ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  have hK : ∀ q u, K q u = transportVector ((τ q).toFun s) (imQuaternion fun i => u i) :=
    fun q u => rfl
  have hsc : Continuous fun q => ((τ q).toFun s : ℍ[ℝ]) :=
    continuous_toFun hA hUo (fun a => (hAc a).continuousOn)
      (fun q z hz => hflat q z (hUsub hz)) hτ s
  -- radii and cut offs
  set r := ρ / 2 with hr
  have hr0 : 0 < r := by linarith [hρ.1]
  obtain ⟨W, Pr, hW, hPr, -, hout, -, hzero, hint⟩ :=
    exists_puncturePair (r₁ := ρ / 8) (r₂ := ρ / 4) (by linarith [hρ.1]) (by linarith [hρ.1])
  let cut : ContDiffBump (0 : E2) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  let θ : ContDiffBump ((a₁ + b₁) / 2) :=
    ⟨(b₁ - a₁) / 2, (b₁ - a₁) / 2 + 1, by linarith [ht₀.1, ht₀.2], by linarith⟩
  have hθJ : ∀ t ∉ closedBall ((a₁ + b₁) / 2) ((b₁ - a₁) / 2 + 1), θ t = 0 := fun t ht' =>
    θ.zero_of_le_dist (not_le.1 fun hd => ht' (mem_closedBall.2 hd)).le
  have hθ1 : ∀ t ∈ Ioo a₁ b₁, ⇑θ =ᶠ[𝓝 t] fun _ => 1 := fun t ht' =>
    eventually_of_mem (isOpen_Ioo.mem_nhds ht') fun y hy => θ.one_of_mem_closedBall <| by
      rw [Real.closedBall_eq_Icc,
        show θ.rIn = (b₁ - a₁) / 2 from rfl]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcut0 : ∀ F : E2 → ℝ, ∀ v ∉ closedBall (0 : E2) (3 / 2), cut v * F v = 0 := fun F v hv => by
    rw [cut.zero_of_le_dist (not_le.1 fun hd => hv (mem_closedBall.2 hd)).le, zero_mul]
  have hcut1 : ∀ (F : E2 → ℝ) v, ‖v‖ ≤ 1 → cut v * F v = F v := fun F v hv => by
    rw [cut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hv), one_mul]
  have hJ := isCompact_closedBall ((a₁ + b₁) / 2) ((b₁ - a₁) / 2 + 1)
  have hD := isCompact_closedBall (0 : E2) (3 / 2)
  -- the puncture form
  obtain ⟨β, hβs, hβre, hβc, hβd, hdiv, hβ0, hminor, hν⟩ := C.exists_punctureForm hA
    (θ := θ) hJ hθJ θ.contDiff hθ1 hW hPr hD (Wc := fun v => cut v * W v)
    (Pc := fun v => cut v * Pr v) (cut.contDiff.mul hW) (cut.contDiff.mul hPr) (hcut0 W)
    (hcut0 Pr) (r₂ := ρ / 4) (r₃ := r) (by linarith [hρ.1]) (by linarith [hρ.1])
    (fun v hv => by
      have : ‖v‖ ≤ 1 := (mem_closedBall_zero_iff.1 hv).trans (by linarith [hρ.2])
      exact ⟨hcut1 W v this, hcut1 Pr v this⟩) hzero hT
    (image_mono (Set.prod_mono (Ioo_subset_Ioo hl.le hh.le)
      (ball_subset_ball (by linarith [hρ.2]))))
    (fun c => (hAc c).continuousOn) (k := k) (fun q => (hk q).1) hkc (K := K)
    (fun q u => by rw [hK]; exact re_transportVector _ (re_imQuaternion _))
    (fun u => (hsc.star.mul continuous_const).mul hsc)
  let η : Q → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] M → ℍ[ℝ] := fun q =>
    LinearMap.pi fun x => transportLinear (k q x) ∘ₗ K q
  -- the forms
  obtain ⟨w, hws, hwre, hwc, hwd, hcurl, hper⟩ := C.exists_slabForms (τ := τ) hA hAc hflat hτ bas
    (fun i q => (hP i q).1) (fun i => hPc i) (fun i q => (hP i q).2.1) (fun i q => (hP i q).2.2.1)
    ⟨_, hx₀m⟩ γ ht hγ' (fun q => (hk q).1) hkc (fun q => (hk q).2) (R := R) (η := η)
    (fun i q x _ => by
      show transportVector (k q x) (K q (R q (bas i))) = _
      rw [hK, (hP i q).2.2.2.2]
      rfl)
    hl hh (r₂ := ρ / 4) (r₃ := r) (r₄ := ρ) (r₅ := 1) (by linarith [hρ.1]) (by linarith [hρ.1])
    (by linarith [hρ.1]) hρ.2 one_lt_two hJ hθJ θ.contDiff hθ1
    (C.contMDiff_tubeFun hJ hD hθJ (hcut0 W) θ.contDiff (cut.contDiff.mul hW))
    (C.contMDiff_tubeFun hJ hD hθJ (hcut0 Pr) θ.contDiff (cut.contDiff.mul hPr))
    (fun v hv hv' => (hcut1 W v hv'.le).trans (hout v hv.le).1)
    (fun v hv hv' => (hcut1 Pr v hv'.le).trans (hout v hv.le).2)
    (β := β) (fun q u x hx c => by
      obtain ⟨u', hu', rfl⟩ := hx
      exact hν q u u' hu' c)
    (fun q u c x hx hx' => by
      obtain ⟨⟨p', t⟩, ⟨-, ht'⟩, rfl⟩ := hx
      exact hβ0 q u p' (fun ⟨v, hv, he⟩ => hx' ⟨(t, v), ⟨trivial, hv⟩, by
        simp [heightMap, he]⟩) t ht' c)
    (fun q u c => (hβs q u c).continuousOn)
  have hperiod : ∀ q z j, period e (A q) (w q z) ((p j).map continuous_subtype_val) =
      transportVector ((τ q).toFun (p j)) (imQuaternion fun i => z (j, i)) := fun q z j => by
    rw [hper q z (p j) fun t => image_mono
      (Set.prod_mono subset_rfl (singleton_subset_iff.2 ht₀)) (hp j t)]
    simp only [(hP _ q).2.2.2.1 j]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((map_sum (transportLinear ((τ q).toFun (p j)) ∘ₗ imQuaternion)
        (fun i => bas.repr z i • fun m : Fin 3 => bas i (j, m)) Finset.univ).symm.trans ?_)
    · rw [map_smul]
      rfl
    · show transportVector _ (imQuaternion _) = _
      congr 2
      funext m
      simp [hbas, EuclideanSpace.basisFun_apply]
  have hsurf : ∀ q τ', IsFlatTransport e (A q) (fun y => C.collar (y, t₀)) τ' → ∀ j,
      τ'.toFun (lift j) = (τ q).toFun (p j) := fun q τ' hτ' j => by
    have h1 := congrFun (hlev q τ' hτ') j
    rw [show C.levelTuple τ' j = unitaryMatrix (τ'.toFun (lift j))⁻¹ by
      simp only [levelTuple, ← hlift j]
      rfl] at h1
    exact inv_injective (unitaryMatrix_injective h1)
  refine ⟨fun j => (p j).map continuous_subtype_val, lift, R, w, β, r, puncDensity W Pr,
    ⟨hr0, by linarith [hρ.2]⟩, fun j t => ⟨hpl j t, ?_⟩, hlift, fun q τ' hτ' => ?_,
    ⟨hws, hwre, hwc, hwd⟩, ⟨hβs, hβre, hβc, hβd⟩, hcurl, hdiv, fun q τ' hτ' z j => ?_,
    fun q z hz => ?_, hβ0, hint r (by linarith [hρ.1]), fun q u x hx => (hminor q u x hx).2,
    fun q => ?_, fun q hq u x hx => ?_⟩
  · intro hm
    obtain ⟨⟨p', t'⟩, ⟨hp', -⟩, he⟩ := hp j t
    rw [hpl j t] at he
    exact hp' ((Prod.ext_iff.1 (C.injective he)).1 ▸
      image_mono (closedBall_subset_closedBall (by linarith [hρ.1])) hm)
  · rw [hlev q τ' hτ']
  · rw [hsurf q τ' hτ' j]
    exact hperiod q z j
  · refine PiLp.ext fun ⟨j, i⟩ => ?_
    have h1 := (hperiod q z j).symm.trans (hz j)
    have hne : ((τ q).toFun (p j) : ℍ[ℝ]) ≠ 0 := fun h0 => by
      have := Unitary.star_mul_self_of_mem ((τ q).toFun (p j)).2
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    rw [transportVector, mul_eq_zero, mul_eq_zero] at h1
    simp only [star_eq_zero, hne, or_false, false_or] at h1
    fin_cases i
    · exact congrArg QuaternionAlgebra.imI h1
    · exact congrArg QuaternionAlgebra.imJ h1
    · exact congrArg QuaternionAlgebra.imK h1
  · -- the parallel functions of the tube
    have hη : ∀ u, IsPrimitiveOn e (A q) 0 T fun y => transportVector (k q y) (K q u) := fun u =>
      isPrimitiveOn_transportVector hT (hk q).1
        (by rw [hK]; exact re_transportVector _ (re_imQuaternion _))
    refine ⟨T, _, fun u y => transportVector (k q y) (K q u), hT,
      hTc.isPathConnected.isConnected.isPreconnected, hc₁, fun x hx => ⟨x,
        ⟨⟨hl.trans_le hx.1.1, hx.1.2.trans_lt hh⟩,
          closedBall_subset_ball (by linarith [hρ.2]) hx.2⟩, rfl⟩,
      fun u x hx => ⟨(hη u x hx).1.mdifferentiableAt (by simp), (hη u x hx).2.2⟩, fun v hv => ?_,
      fun u x hx => (hminor q u x hx).1⟩
    refine ⟨WithLp.toLp 2 fun i => ![(transportVector ((τ q).toFun s)⁻¹ v).imI,
      (transportVector ((τ q).toFun s)⁻¹ v).imJ, (transportVector ((τ q).toFun s)⁻¹ v).imK] i, ?_⟩
    have hv' := re_transportVector ((τ q).toFun s)⁻¹ hv
    show transportVector (k q c₁) (K q _) = v
    rw [(hk q).2, transportVector_one, hK,
      show imQuaternion _ = transportVector ((τ q).toFun s)⁻¹ v from
        QuaternionAlgebra.ext hv'.symm rfl rfl rfl,
      ← transportVector_mul, inv_mul_cancel, transportVector_one]
  · -- the connection vanishes on the slab
    have hone : ∀ {V : Set M}, V ⊆ C.heights (Ioo l h) → IsUnitGauge e (A q) V fun _ => 1 :=
      fun hV => ⟨contMDiffOn_const, fun y hy a => by
        rw [hq y (hV hy) a]
        simp [OrientedFrame.deriv, Manifold.frameDeriv]
        exact (mul_zero 1).symm⟩
    have hs : (τ q).toFun s = 1 := by
      have := hτ q (C.isOpen_heights isOpen_Ioo) (hone subset_rfl) s fun t => hUsub (s t).2
      simpa using this
    have hks : ∀ y ∈ T, k q y = 1 := by
      have : PreconnectedSpace T :=
        isPreconnected_iff_preconnectedSpace.1 hTc.isPathConnected.isConnected.isPreconnected
      have hlc : IsLocallyConstant fun y : T => k q y := by
        refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
        have hev := (hk q).1.eventually_mul_inv_eq (hA q) hT hT (hone hTh) y.2 y.2
        filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with y' hy'
        simpa using hy'
      intro y hy
      have := hlc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨_, hc₁⟩
      simpa [(hk q).2] using this
    have hxT : C.collar (C.disc x.2, x.1) ∈ T := ⟨x, ⟨⟨hl.trans hx.1.1, hx.1.2.trans hh⟩,
      ball_subset_ball (by linarith [hρ.2]) hx.2⟩, rfl⟩
    rw [(hminor q u x hx).1, hK, hs, hks _ hxT, transportVector_one, transportVector_one]

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
