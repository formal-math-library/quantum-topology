/-
The gauge transformation between two connections along the heights of a collar.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarSides
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LocalCovariance
import Canon.Lemmas.Manifold.BallChart

/-!
# Transport along the heights of a collar

Two connections which differ by a gauge transformation below a positive height of a collar differ
along the heights by one gauge transformation on the whole collar: at the height `h` it is the
value at the height zero between the transports of the two connections from there.

## Main definitions

* `FarTopology.InstantonClosed.Casson.CollarLayers.heightMap`: the heights over a map to the
  surface.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_collarGauge`: the gauge.
-/

noncomputable section

open Set Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o o' : Manifold.Orientation (𝓡 3) M} {g : ℕ} (C : CollarLayers o g)
  (e : OrientedFrame o')

/-- The heights over a map to the surface. -/
def heightMap (f : EuclideanSpace ℝ (Fin 2) → C.surface) (t : ℝ × EuclideanSpace ℝ (Fin 2)) : M :=
  C.collar (f t.2, t.1)

variable {f : EuclideanSpace ℝ (Fin 2) → C.surface}

/-- The heights over a smooth map are smooth. -/
theorem contMDiff_heightMap (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (C.heightMap f) :=
  C.isLocalDiffeomorph.contMDiff.comp
    ((hf.comp contDiff_snd.contMDiff).prodMk contDiff_fst.contMDiff)

/-- The heights over a local diffeomorphism are a local diffeomorphism. -/
theorem isLocalDiffeomorph_heightMap (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (C.heightMap f) := by
  let swap : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ^∞⟮𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)),
      (𝓡 2).prod 𝓘(ℝ)⟯ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    { toEquiv := Equiv.prodComm _ _
      contMDiff_toFun := contDiff_snd.contMDiff.prodMk contDiff_fst.contMDiff
      contMDiff_invFun := contMDiff_snd.prodMk_space contMDiff_fst }
  intro t
  have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.comp (𝓡 3) M
    (IsLocalDiffeomorphAt.comp ((𝓡 2).prod 𝓘(ℝ)) (C.surface × ℝ)
      (swap.isLocalDiffeomorph t) ((hf.prodMap hid) _))
    (C.isLocalDiffeomorph _)

/-- The pull-back of the height over a map is the value along the height. -/
theorem layerPullback_heightMap (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (X : Form M) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    layerPullback e (C.heightMap f) X (h, y) (layerVec 0) =
      alongCurve e X (fun r => C.collar (f y, r)) h :=
  (alongCurve_eq_loopPullback e (C.contMDiff_heightMap hf) X h y).symm

/-- The transport along the height through a point, from the height zero. -/
private def heightTransport (A : Form M) (p : C.surface) (h : ℝ) : ℍ[ℝ] :=
  LinearTransport.transport 0 (loopPullback e (C.heightMap fun _ => p) A)
    (h, (0 : EuclideanSpace ℝ (Fin 2)))

private theorem heightTransport_eq {A : Form M} (hA : IsConnection A)
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (h : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    heightTransport C e A (f y) h =
      LinearTransport.transport 0 (loopPullback e (C.heightMap f) A) (h, y) := by
  have hc := C.contMDiff_heightMap hf
  have hc' := C.contMDiff_heightMap (f := fun _ => f y) contMDiff_const
  have ha := contDiff_loopPullback e hc hA
  have hr : ∀ x, (loopPullback e (C.heightMap f) A x).re = 0 := re_loopPullback e hA
  have ha' := contDiff_loopPullback e hc' hA
  have heq : ∀ r, loopPullback e (C.heightMap fun _ => f y) A
      (r, (0 : EuclideanSpace ℝ (Fin 2))) = loopPullback e (C.heightMap f) A (r, y) := fun r => by
    rw [← alongCurve_eq_loopPullback e hc', ← alongCurve_eq_loopPullback e hc]
    rfl
  have := LinearTransport.eq_transport_mul 0 ha hr y (convex_univ (𝕜 := ℝ)) (mem_univ 0)
    (u := fun r => heightTransport C e A (f y) r) (fun r _ =>
      ((LinearTransport.hasDerivAt_transport 0 ha' r (0 : EuclideanSpace ℝ (Fin 2))).congr_deriv
        (by rw [heq r]; rfl)).hasDerivWithinAt) (mem_univ h)
  rwa [show heightTransport C e A (f y) 0 = 1 from
    LinearTransport.transport_zero 0 ha' (re_loopPullback e hA) _, mul_one] at this

/-- **The gauge along the heights**: a gauge transformation below a positive height between two
connections extends over the collar so that they agree on the heights. -/
theorem exists_collarGauge [T2Space M] {A B : Form M} (hA : IsConnection A) (hB : IsConnection B)
    {a : ℝ} (ha : 0 < a) {g₀ : M → ℍ[ℝ]} (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g₀ (C.below a))
    (hn : ∀ x ∈ C.below a, ‖g₀ x‖ = 1)
    (he : ∀ x ∈ C.below a, ∀ c, B c x = gaugeTransform e g₀ A c x) :
    ∃ k : M → ℍ[ℝ], ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k (range C.collar) ∧ (∀ x, ‖k x‖ = 1) ∧
      EqOn k g₀ (C.heights (Iio a)) ∧
      ∀ p h, alongCurve e (gaugeTransform e k A) (fun r => C.collar (p, r)) h =
        alongCurve e B (fun r => C.collar (p, r)) h := by
  have : Nonempty (C.surface × ℝ) := ⟨(C.base, 0)⟩
  set U := heightTransport C e A
  set V := heightTransport C e B
  set k : M → ℍ[ℝ] := fun x => U (Function.invFun C.collar x).1 (Function.invFun C.collar x).2 *
    g₀ (C.collar ((Function.invFun C.collar x).1, 0)) *
      star (V (Function.invFun C.collar x).1 (Function.invFun C.collar x).2)
  have hk : ∀ p h, k (C.collar (p, h)) = U p h * g₀ (C.collar (p, 0)) * star (V p h) :=
    fun p h => by simp only [k, Function.leftInverse_invFun C.injective (p, h)]
  have hconst : ∀ p, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
      (C.heightMap fun _ => p) := fun p => C.contMDiff_heightMap contMDiff_const
  have hU1 : ∀ p h, ‖U p h‖ = 1 := fun p h => LinearTransport.norm_transport 0
    (contDiff_loopPullback e (hconst p) hA) (re_loopPullback e hA) _
  have hV1 : ∀ p h, ‖V p h‖ = 1 := fun p h => LinearTransport.norm_transport 0
    (contDiff_loopPullback e (hconst p) hB) (re_loopPullback e hB) _
  have h0 : ∀ p, C.collar (p, 0) ∈ C.below a := fun p => (C.collar_mem_below ha).2 ha
  have hkn : ∀ x, ‖k x‖ = 1 := fun x => by
    simp only [k, norm_mul, norm_star, hU1, hV1, hn _ (h0 _), mul_one]
  have hone : ∀ {q : ℍ[ℝ]}, ‖q‖ = 1 → star q * q = 1 ∧ q * star q = 1 :=
    fun h => LinearTransport.star_mul_self_of_norm_eq_one h
  clear_value k
  have hopen : IsOpen (range C.collar) := C.isLocalDiffeomorph.isOpen_range
  have hks : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k (range C.collar) := by
    rintro _ ⟨⟨p, h⟩, rfl⟩
    obtain ⟨f, hf, -, hf0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) p
    set F : ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun t =>
      LinearTransport.transport 0 (loopPullback e (C.heightMap f) A) t *
        g₀ (C.collar (f t.2, 0)) *
          star (LinearTransport.transport 0 (loopPullback e (C.heightMap f) B) t)
    have hfs : ContMDiff (𝓡 2) (𝓡 2) ∞ f := hf.contMDiff
    have hg' : ContDiff ℝ ∞ fun t : ℝ × EuclideanSpace ℝ (Fin 2) => g₀ (C.collar (f t.2, 0)) :=
      contMDiff_iff_contDiff.1 (hg.comp_contMDiff (C.isLocalDiffeomorph.contMDiff.comp
        ((hfs.comp contDiff_snd.contMDiff).prodMk contMDiff_const)) fun t => h0 _)
    have hF : ContDiff ℝ ∞ F :=
      ((LinearTransport.contDiff_transport 0
        (contDiff_loopPullback e (C.contMDiff_heightMap hfs) hA)).mul hg').mul
        (LinearTransport.contDiff_quaternion_star.comp (LinearTransport.contDiff_transport 0
          (contDiff_loopPullback e (C.contMDiff_heightMap hfs) hB)))
    have hFk : ∀ t, k (C.heightMap f t) = F t := fun t => by
      rw [heightMap, hk]
      simp only [U, V, F, heightTransport_eq C e hA hfs, heightTransport_eq C e hB hfs]
    obtain ⟨d, hd, hde⟩ :=
      C.isLocalDiffeomorph_heightMap hf (h, (0 : EuclideanSpace ℝ (Fin 2)))
    have hp : C.heightMap f (h, (0 : EuclideanSpace ℝ (Fin 2))) = C.collar (p, h) := by
      rw [heightMap, hf0]
    have hx : C.collar (p, h) ∈ d.target := hp ▸ (hde hd) ▸ d.map_source hd
    refine ((hF.contMDiff.contMDiffAt.comp _
      (d.contMDiffOn_invFun.contMDiffAt (d.open_target.mem_nhds hx))).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
    filter_upwards [d.open_target.mem_nhds hx] with z hz
    show k z = F (d.symm z)
    rw [← hFk, show C.heightMap f (d.symm z) = z from
      (hde (d.map_target hz)).trans (d.right_inv hz)]
  have hline : ∀ p r, HasDerivAt (fun r' => k (C.collar (p, r')))
      (k (C.collar (p, r)) * alongCurve e B (fun r' => C.collar (p, r')) r -
        alongCurve e A (fun r' => C.collar (p, r')) r * k (C.collar (p, r))) r := fun p r => by
    have hUd := LinearTransport.hasDerivAt_transport 0 (contDiff_loopPullback e (hconst p) hA) r
      (0 : EuclideanSpace ℝ (Fin 2))
    have hVd := LinearTransport.hasDerivAt_transport 0 (contDiff_loopPullback e (hconst p) hB) r
      (0 : EuclideanSpace ℝ (Fin 2))
    have haA : loopPullback e (C.heightMap fun _ => p) A (r, (0 : EuclideanSpace ℝ (Fin 2))) =
        alongCurve e A (fun r' => C.collar (p, r')) r :=
      (alongCurve_eq_loopPullback e (hconst p) A r 0).symm
    have haB : loopPullback e (C.heightMap fun _ => p) B (r, (0 : EuclideanSpace ℝ (Fin 2))) =
        alongCurve e B (fun r' => C.collar (p, r')) r :=
      (alongCurve_eq_loopPullback e (hconst p) B r 0).symm
    rw [haA] at hUd
    rw [haB] at hVd
    obtain ⟨S, hS⟩ := exists_clm_eq_star
    have hBre : (alongCurve e B (fun r' => C.collar (p, r')) r).re = 0 := by
      rw [← haB]
      exact re_loopPullback e hB _
    have hVs : HasDerivAt (fun r' => star (V p r'))
        (star (V p r) * alongCurve e B (fun r' => C.collar (p, r')) r) r := by
      have h1 := S.hasFDerivAt.comp_hasDerivAt r hVd
      simp only [Function.comp_def, hS] at h1
      refine h1.congr_deriv ?_
      rw [star_mul, star_neg, Quaternion.star_eq_neg.2 hBre, neg_neg]
      rfl
    have hkp : (fun r' => k (C.collar (p, r'))) =
        fun r' => U p r' * g₀ (C.collar (p, 0)) * star (V p r') := funext (hk p)
    rw [hkp]
    refine ((hUd.mul_const _).mul hVs).congr_deriv ?_
    simp only [hk, U, V, heightTransport, neg_mul, mul_assoc]
    abel
  refine ⟨k, hks, hkn, ?_, fun p h => ?_⟩
  · rintro _ ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩
    set b : ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := loopPullback e (C.heightMap fun _ => p) A
    set u : ℝ → ℍ[ℝ] := fun r => g₀ (C.collar (p, r)) * V p r
    have hb := contDiff_loopPullback e (hconst p) hA
    have hu : ∀ r ∈ Iio a, HasDerivWithinAt u (-b (r, 0) * u r) (Iio a) r := fun r hr => by
      set t : ℝ × EuclideanSpace ℝ (Fin 2) := (r, 0)
      have hr' : C.collar (p, r) ∈ C.below a := (C.collar_mem_below ha).2 hr
      have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g₀ (C.collar (p, r)) :=
        (hg.contMDiffAt ((C.isOpen_below ha).mem_nhds hr')).mdifferentiableAt (by simp)
      have hmd := ((hconst p) t).mdifferentiableAt (by simp)
      have hl : HasDerivAt (fun r' : ℝ => (r', (0 : EuclideanSpace ℝ (Fin 2)))) (layerVec 0) r :=
        HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r _)
      have hgc : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℍ[ℝ])
          (g₀ ∘ C.heightMap fun _ => p) t := hgd.comp t hmd
      have hgf : HasFDerivAt (g₀ ∘ C.heightMap fun _ => p)
          (fderiv ℝ (g₀ ∘ C.heightMap fun _ => p) t) t := hgc.differentiableAt.hasFDerivAt
      have hD : HasDerivAt (fun r' => g₀ (C.collar (p, r')))
          (fderiv ℝ (g₀ ∘ C.heightMap fun _ => p) t (layerVec 0)) r :=
        hgf.comp_hasDerivAt_of_eq r hl rfl
      have hB' : loopPullback e (C.heightMap fun _ => p) B t =
          layerPullback e (C.heightMap fun _ => p) (gaugeTransform e g₀ A) t (layerVec 0) :=
        Finset.sum_congr rfl fun c _ => congrArg _ (he _ hr' c)
      have hVd : HasDerivAt (fun r' => V p r')
          (-loopPullback e (C.heightMap fun _ => p) B t * V p r) r :=
        LinearTransport.hasDerivAt_transport 0 (contDiff_loopPullback e (hconst p) hB) r _
      refine (hD.mul hVd).hasDerivWithinAt.congr_deriv ?_
      rw [hB', layerPullback_gaugeTransform hmd hgd (hn _ hr')]
      show _ = -layerPullback e (C.heightMap fun _ => p) A t (layerVec 0) *
        (g₀ (C.collar (p, r)) * V p r)
      show _ + g₀ (C.collar (p, r)) * (-(star (g₀ (C.collar (p, r))) * _ * g₀ (C.collar (p, r)) +
        star (g₀ (C.collar (p, r))) * _) * V p r) = _
      simp only [neg_mul, mul_neg, add_mul, mul_add, ← mul_assoc, (hone (hn _ hr')).2, one_mul]
      abel
    have h1 := LinearTransport.eq_transport_mul 0 hb (re_loopPullback e hA) 0 (convex_Iio a)
      (mem_Iio.2 ha) hu (τ := h) hh
    have hV0 : V p 0 = 1 := LinearTransport.transport_zero 0
      (contDiff_loopPullback e (hconst p) hB) (re_loopPullback e hB) _
    simp only [u, hV0, mul_one] at h1
    show k (C.collar (p, h)) = g₀ (C.collar (p, h))
    rw [hk]
    show LinearTransport.transport 0 b (h, 0) * g₀ (C.collar (p, 0)) * star (V p h) = _
    rw [← h1, mul_assoc, (hone (hV1 p h)).2, mul_one]
  · set t : ℝ × EuclideanSpace ℝ (Fin 2) := (h, 0)
    have hkd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) k (C.collar (p, h)) :=
      (hks.contMDiffAt (hopen.mem_nhds (mem_range_self _))).mdifferentiableAt (by simp)
    have hmd := ((hconst p) t).mdifferentiableAt (by simp)
    have hl : HasDerivAt (fun r' : ℝ => (r', (0 : EuclideanSpace ℝ (Fin 2)))) (layerVec 0) h :=
      HasDerivAt.prodMk (hasDerivAt_id h) (hasDerivAt_const h _)
    have hkc : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℍ[ℝ])
        (k ∘ C.heightMap fun _ => p) t := hkd.comp t hmd
    have hkf : HasFDerivAt (k ∘ C.heightMap fun _ => p)
        (fderiv ℝ (k ∘ C.heightMap fun _ => p) t) t := hkc.differentiableAt.hasFDerivAt
    have hkh : HasDerivAt (fun r' => k (C.collar (p, r')))
        (fderiv ℝ (k ∘ C.heightMap fun _ => p) t (layerVec 0)) h :=
      hkf.comp_hasDerivAt_of_eq h hl rfl
    have hD : fderiv ℝ (k ∘ C.heightMap fun _ => p) t (layerVec 0) =
        k (C.collar (p, h)) * alongCurve e B (fun r' => C.collar (p, r')) h -
          alongCurve e A (fun r' => C.collar (p, r')) h * k (C.collar (p, h)) :=
      hkh.unique (hline p h)
    have hcv : ∀ X : Form M, alongCurve e X (fun r => C.collar (p, r)) h =
        layerPullback e (C.heightMap fun _ => p) X t (layerVec 0) := fun X =>
      (C.layerPullback_heightMap e (f := fun _ => p) contMDiff_const X h 0).symm
    rw [hcv, layerPullback_gaugeTransform hmd hkd (hkn _), hD]
    show star (k (C.collar (p, h))) * _ * k (C.collar (p, h)) +
      star (k (C.collar (p, h))) * _ = _
    rw [← hcv, mul_sub, ← mul_assoc, ← mul_assoc, (hone (hkn _)).1, one_mul]
    abel

end FarTopology.InstantonClosed.Casson.CollarLayers

end
