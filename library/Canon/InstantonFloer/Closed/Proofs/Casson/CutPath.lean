/-
The cones along critical families of paths of meetings.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CriticalCones
import Canon.InstantonFloer.Closed.Proofs.Casson.CutCone
import Canon.InstantonFloer.Closed.Proofs.Casson.CutJump
import Canon.InstantonFloer.Closed.Proofs.Casson.CutTop
import Canon.InstantonFloer.Closed.Proofs.Casson.CutVelocities
import Canon.InstantonFloer.Closed.Proofs.Casson.SlabInput

/-!
# Cones along critical families

The clamped critical family of a path of meetings is cut along a slab above its layers.  The
velocities of the two sides, the forms of the slab with every period and the jumps give a
continuous family of cones over the finite complexes of the meetings.  The puncture meets every
parallel function, so each cone is exact, and at the trivial connection the constants pair
negatively.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.hasCriticalCones`: the cones.
-/

open Set Metric Filter Topology Matrix InstantonFloer.Closed Canon.CassonHeegaard SU2Rep
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

/-- The coordinates of imaginary quaternions as linear maps. -/
theorem exists_imaginaryCoords :
    ∃ (coord : ℍ[ℝ] →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (vec : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℍ[ℝ]),
      (∀ v, coord (vec v) = v) ∧ (∀ v, vec v = imQuaternion v.ofLp) ∧
      ∀ v : ℍ[ℝ], v.re = 0 → coord v = 0 → v = 0 := by
  refine ⟨(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap ∘ₗ imCoords,
    imQuaternion ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap,
    fun v => by simp [imCoords_imQuaternion], fun v => rfl, fun v hv h => ?_⟩
  have h' : imCoords v = 0 := congrArg WithLp.ofLp h
  rw [← re_add_imQuaternion v, hv, h']
  simp

/-- The finite complexes of a continuous family of tuples and times are continuous. -/
theorem continuous_finiteParts {g L : ℕ}
    (T : Fin L → TwistCurve g) (wU wV : Fin g × Fin 2 → FreeGroup (Fin g))
    {x y : ℝ → SUTwoTuple (Fin g)} {u : ℝ → Fin L → ℝ} (hx : Continuous x) (hy : Continuous y)
    (hu : Continuous u) :
    (∀ v, Continuous fun t => toEuclideanLin (pairOrbit (x t) (y t)) v) ∧
      (∀ f, Continuous fun t => toEuclideanLin
        (pairDifferential (layerWord T (u t) ∘ restriction wU) (restriction wV) (x t) (y t)) f) ∧
      ∀ z, Continuous fun t => toEuclideanLin (relatorDifferential (restriction wV (y t))) z := by
  have hJ := (continuous_pairOrbit (g := g)).comp (hx.prodMk hy)
  have hR := ((continuous_relatorDifferential (g := g)).comp (continuous_restriction wV)).comp hy
  have hD : Continuous fun t =>
      pairDifferential (layerWord T (u t) ∘ restriction wU) (restriction wV) (x t) (y t) :=
    continuousOn_univ.1 (continuousOn_pairDifferential_layerWord T wU wV
      hu.continuousOn hx.continuousOn hy.continuousOn)
  exact ⟨continuous_toEuclideanLin_apply (A := fun t => pairOrbit (x t) (y t)) hJ,
    continuous_toEuclideanLin_apply hD,
    continuous_toEuclideanLin_apply
      (A := fun t => relatorDifferential (restriction wV (y t))) hR⟩

namespace CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} [NeZero g] (C : CollarLayers o g)
  {e : OrientedFrame (-o)}

/-- **The cones along critical families**, for collars with trivial cuts about the line over the
base point. -/
theorem hasCriticalCones (hp : IsSplittingPair C.leftWord C.rightWord)
    (hlineU : ∀ i (h : ℝ), C.leftCut i =ᶠ[𝓝 (C.collar (C.base, h))] fun _ => 1)
    (hlineV : ∀ i (h : ℝ), C.rightCut i =ᶠ[𝓝 (C.collar (C.base, h))] fun _ => 1) :
    C.HasCriticalCones e := by
  refine C.hasCriticalCones_of_familyCones hlineU hlineV ?_
  rintro L T A G O θ α α' β x y u B hB ⟨hxc, hyc, huc, hx1, hy1, -, hmeet⟩ ⟨hA, hAs, hAeq, hline⟩
    ⟨hO, hG, hGs, hGf, hGl⟩ ⟨hα, hαA, hαG⟩ ⟨hθ, hθp⟩ ⟨hBc, -, hB1, hBA, hBG, hcrit⟩ Q hQ
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  -- the perturbations
  have hν : ∀ (k : Fin L) A, IsConnection A → IsGradient e
      ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) A (Q.grad k A) := fun k A hA =>
    by simpa only [hQ] using Q.isGradient k A hA
  have hgrad : ∀ t A, IsConnection A → ∀ c z,
      Q.gradient (firstTerms Q L (C.signedTimes e T (u t))) A c z =
        ∑ k : Fin L, C.signedTimes e T (u t) k • Q.grad k A c z :=
    fun t A _ c z => gradient_firstTerms Q _ A c z
  have hmem : ∀ t, B t ∈ criticalSet Q (firstTerms Q L (C.signedTimes e T (u t))) :=
    fun t => (mem_criticalSet_firstTerms_iff C T Q hQ _ _).2 (hcrit t)
  -- case splits against the large goal are costly, against a contradiction cheap
  refine Classical.byContradiction fun hgoal => ?_
  obtain ⟨coord, vec, hcv, hvec, hcoord⟩ := exists_imaginaryCoords
  -- the velocities
  obtain ⟨velU, velV, hUc, hVc, hparU, hparV, hclo, hperD, hdec⟩ :=
    C.exists_cutVelocities hν hgrad hp hA hAs hAeq hline hO hG hGs hGf hGl hα hαA hαG hθ hθp
      hmem hBA hBG hcv hvec
  -- the level
  have habove : ∀ z ∈ C.above (2 * (L : ℝ) + 3 / 2), z ∈ C.heights (Ioi (-1)) ∪ C.V :=
    fun z hz => Or.inr ((C.splitting.union_eq_univ.ge (mem_univ z)).resolve_left
      fun h => hz (Or.inl h))
  have hflatV : ∀ t, ∀ z ∈ C.above (2 * (L : ℝ) + 3 / 2), ∀ c,
      starCurvature e (B t) c z = 0 := fun t z hz c => by
    rw [starCurvature_congr_germ e (fun c' => eventually_of_mem ((C.isOpen_above _).mem_nhds hz)
      fun z' hz' => hBG t z' hz' c') c]
    exact hGf _ (hθp t).1 z (habove z hz) c
  have hsub : ∀ {a b a' b' : ℝ}, a' ≤ a → b ≤ b' → C.heights (Ioo a b) ⊆ C.heights (Ioo a' b') :=
    fun ha hb => image_mono (prod_mono subset_rfl (Ioo_subset_Ioo ha hb))
  have hslab : C.heights (Ioo (2 * (L : ℝ) + 3 / 2) (2 * L + 5 / 2)) ⊆
      C.above (2 * (L : ℝ) + 3 / 2) := by
    rintro _ ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩
    exact (C.collar_mem_above (by linarith)).2 hh.1
  have hr : Continuous fun p => C.collar (p, 2 * L + 2) :=
    C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  let j : C(C.surface, ↥(C.above (2 * (L : ℝ) + 3 / 2))) :=
    ⟨fun p => ⟨C.collar (p, 2 * L + 2), (C.collar_mem_above (by linarith)).2 (by linarith)⟩,
      hr.subtype_mk _⟩
  choose τV hτV using fun t => exists_isFlatTransport_of_flat (e := e) (hB t)
    (continuous_subtype_val (p := (· ∈ C.above (2 * (L : ℝ) + 3 / 2))))
    fun z => eventually_of_mem ((C.isOpen_above _).mem_nhds z.2) (hflatV t)
  have hτ : ∀ t, IsFlatTransport e (B t) (fun p => C.collar (p, 2 * L + 2)) ((τV t).comap j) :=
    fun t => (hτV t).comap j
  have hlev : ∀ t, C.levelTuple ((τV t).comap j) = restriction C.rightWord (y t) := fun t => by
    rw [← (hθp t).2.2.2.2.1]
    refine hGl _ (hθp t).1 _ (by linarith) _ ?_ j fun p => rfl
    exact (hτV t).congr (hB t) continuous_subtype_val
      (fun z => eventually_of_mem ((C.isOpen_above _).mem_nhds z.2) (hflatV t))
      (hG _ (hθp t).1) fun z => eventually_of_mem ((C.isOpen_above _).mem_nhds z.2)
        fun z' hz' c => (hBG t z' hz' c).symm
  -- the forms of the slab
  obtain ⟨loop, lift, R, w, βf, rad, area, -, hloop, hlift, hR, ⟨hws, hwre, hwc, hwd⟩,
    ⟨hβs, hβre, hβc, hβd⟩, hcurl, hdiv, hper, -, hβ0, hmass, hminor, htop, hzero⟩ :=
    C.exists_slabInput (e := e) hB hBc (l := 2 * (L : ℝ) + 3 / 2) (a₁ := 2 * L + 8 / 5)
      (t₀ := 2 * L + 2) (b₁ := 2 * L + 12 / 5) (h := 2 * L + 5 / 2)
      (fun t z hz => hflatV t z (hslab hz)) (by linarith)
      ⟨by linarith, by linarith⟩ (by linarith)
  have hloop' : ∀ i, (lift i).map hr = loop i := fun i =>
    Path.ext (funext fun t => ((hloop i t).1).symm)
  have hR' : ∀ t, R t = toEuclideanLin (relatorDifferential (restriction C.rightWord (y t))) :=
    fun t => by rw [hR t _ (hτ t), hlev]
  have hA₂ : C.heights (Ioo (2 * (L : ℝ) + 17 / 10) (2 * L + 23 / 10)) ⊆
      C.heights (Ioo (2 * (L : ℝ) + 8 / 5) (2 * L + 12 / 5)) :=
    hsub (by linarith) (by linarith)
  have hA₃ : C.heights (Ioo (2 * (L : ℝ) + 17 / 10) (2 * L + 23 / 10)) ⊆
      C.heights (Ioo (2 * (L : ℝ) + 3 / 2) (2 * L + 5 / 2)) :=
    hsub (by linarith) (by linarith)
  let D : ℝ → Slots g →ₗ[ℝ] Slots g := fun t => toEuclideanLin (pairDifferential
    (layerWord T (u t) ∘ restriction C.leftWord) (restriction C.rightWord) (x t) (y t))
  let J : ℝ → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Slots g := fun t =>
    toEuclideanLin (pairOrbit (x t) (y t))
  obtain ⟨hjump, hinj⟩ := C.exists_cutJump hr hp hmeet hB
    (a₁ := 2 * (L : ℝ) + 8 / 5) (l := 2 * L + 17 / 10) (h := 2 * L + 23 / 10)
    (b₁ := 2 * L + 12 / 5) (by linarith) (by linarith) ⟨by linarith, by linarith⟩
    (fun t z hz => hflatV t z (hslab (hA₃ hz))) hlift hws hwre hR'
    (fun t z x hx => hcurl t z x (hA₂ hx))
    (fun t z i => by rw [hloop']; exact hper t _ (hτ t) z i)
    (fun t f x hx c => (hclo t f x (hA₃ hx) c).1) (fun t f x hx c => (hclo t f x (hA₃ hx) c).2)
    (fun t f i => hperD t f hr _ (hτ t) lift hlift i) (D := D) (fun t => rfl)
  -- the profile
  obtain ⟨χ, ψ, hχ, hψ, hprof, hone, hsupp⟩ := C.exists_cutProfile
    (a₁ := 2 * (L : ℝ) + 8 / 5) (a₂ := 2 * L + 17 / 10) (b₂ := 2 * L + 23 / 10)
    (b₁ := 2 * L + 12 / 5) (by linarith) (by linarith)
  obtain ⟨hJc, hDc, hRc'⟩ :=
    continuous_finiteParts T C.leftWord C.rightWord hxc hyc huc
  have hRc : ∀ z, Continuous fun t => R t z := fun z => by simpa only [hR'] using hRc' z
  obtain ⟨punct, c, hpunct, hfld, hΦ₀, hΦ₃, hexact, h₀, h₁, h₂, h₃⟩ :=
    C.exists_coneFamily hν hgrad hmem hBc
      (a₁ := 2 * (L : ℝ) + 8 / 5) (a₂ := 2 * L + 17 / 10) (a := 2 * L + 9 / 5)
      (b := 2 * L + 11 / 5) (b₂ := 2 * L + 23 / 10) (b₁ := 2 * L + 12 / 5)
      (t₀ := 2 * (L : ℝ) + 2) (by linarith) (by linarith) (by linarith) (by linarith)
      ⟨by linarith, by linarith⟩ (by linarith) (by linarith) hχ hone hsupp
      hcv hcoord (J := J) (D := D) (R := R)
      (fun t v => toEuclideanLin_toEuclideanLin_eq_zero
        (pairDifferential_layerWord_mul_pairOrbit hp T (u t) (hmeet t)) v)
      hJc hDc hRc (velU := velU) (velV := velV) (fun f => (hUc f).continuousOn)
      (fun f => (hVc f).continuousOn)
      (fun t v => (hparU t v).imp fun ψ' h => ⟨h.1, fun z hz => h.2 z
        (union_subset_union_right _
          (image_mono (prod_mono subset_rfl (Iio_subset_Iio (by linarith)))) hz)⟩)
      (fun t v => (hparV t v).imp fun ψ' h => ⟨h.1, fun z hz => h.2 z
        (compl_subset_compl.2 (union_subset_union_right _
          (image_mono (prod_mono subset_rfl (Icc_subset_Icc_right (by linarith))))) hz)⟩)
      hws hwre hwc hwd hβs hβre hβc hβd
      (fun t z x hx => hcurl t z x (hsub (by linarith) (by linarith) hx))
      (fun t z x hx => hdiv t z x (hsub (by linarith) (by linarith) hx))
      hjump (fun i => (lift i).map hr)
      (fun i s => C.collar_mem_heights.2 ⟨by linarith, by linarith⟩) hinj
      (fun t w' w'' => hdec _ _ (by linarith) (by linarith) (by linarith) (by linarith) t w' w'')
  -- the top
  obtain ⟨hEx, hend⟩ := C.exists_cutTop hB (a₁ := 2 * (L : ℝ) + 8 / 5) (a := 2 * L + 9 / 5)
    (b := 2 * L + 11 / 5) (b₁ := 2 * L + 12 / 5) (t₀ := 2 * L + 2) (r := rad) (by linarith)
    (by linarith) (by linarith) (by linarith) hmass hψ hprof
    ((hone _ (C.collar_mem_heights.2
      (show 2 * (L : ℝ) + 9 / 5 ∈ Icc (2 * (L : ℝ) + 17 / 10) (2 * L + 23 / 10) from
        ⟨by linarith, by linarith⟩))).eq_of_nhds)
    hsupp hβ0 hminor htop
    (fun t ht v s hs => hzero t (fun z _ k => by rw [ht]; rfl) v s hs) hpunct
    (fun t => (hfld t).1) (fun t v => by rw [hΦ₀ t v, hvec]) hΦ₃ hexact
  refine hgoal ⟨c, fun t => ⟨(hfld t).1, (hfld t).2.1, (hfld t).2.2.1, hEx t, (hfld t).2.2.2.2.1,
    (hfld t).2.2.2.1, (hfld t).2.2.2.2.2.trans (hR' t)⟩, ⟨h₀, h₁, h₂, h₃⟩,
    hend 1 hB1 ?_⟩
  rw [(hfld 1).2.2.2.1]
  simp [J, hx1, hy1, pairOrbit_one_and_relatorDifferential_one.1]

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
