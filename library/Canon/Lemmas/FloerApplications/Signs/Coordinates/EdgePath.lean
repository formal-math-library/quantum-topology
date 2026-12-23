/-
Two coordinate frames along a curve in the torus are joined to constant combinations.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateFrames
import Canon.Lemmas.FloerApplications.Signs.Coordinates.MonomialMaps

/-!
# Coordinate frames along a curve

Along a smooth curve in the torus of a family of circles that stands still at late times, the change
between two coordinate frames is joined to a constant one, through changes that agree with it at
late times: the velocities of two parametrisations differ by monomial maps, and the combinations are
joined to constant ones on the whole torus.

## Main results

* `FarFloer.Signs.isMonomial_of_torusVector`: the velocities of two parametrisations.
* `FarFloer.Signs.exists_edgePath`: the path of changes.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov FloerAnalysis
  FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {c c' : Fin d → Circle → S} (hc : IsCurveFamily c)
  (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
include hc hcs

/-- Matrices that are smooth in the angles are smooth along smooth curves in the torus. -/
theorem contDiff_ofMatrix_torusParam {M : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) =>
      M p.1 (fun k => Circle.exp (p.2 k)) i j)
    {γ : ℝ → SymmetricProductSpace S d} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ)
    (hγT : ∀ t, γ t ∈ torus (range ∘ c)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ofMatrix ((M p.1 (torusParam c (γ p.2))).map fun x : ℝ => (x : ℂ)) := by
  refine contDiff_ofMatrix fun i j => Complex.ofRealCLM.contDiff.comp
    (contDiff_iff_contDiffAt.2 fun p => ?_)
  obtain ⟨V, θ, hV, hxV, hθ, hθp⟩ := exists_smooth_angles hc hcs (hγT p.2)
  set χ := chartAt (Fin d → ℂ) (γ p.2)
  have hχ : ContDiffAt ℝ ∞ (fun t => χ (γ t)) p.2 :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, Fin d → ℂ))
      (IsManifold.chart_mem_maximalAtlas (γ p.2)) (mem_chart_source _ _)).comp p.2 (hγ p.2))
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => θ (χ (γ q.2))) p :=
    (hθ.contDiffAt (hV.mem_nhds hxV)).comp p (hχ.comp p contDiffAt_snd)
  refine ((hM i j).contDiffAt.comp p (contDiffAt_fst.prodMk h2)).congr_of_eventuallyEq ?_
  have h3 : ContinuousAt (fun q : ℝ × ℝ => γ q.2) p :=
    hγ.continuous.continuousAt.comp continuousAt_snd
  filter_upwards [h3.eventually_mem (χ.open_source.mem_nhds (mem_chart_source _ _)),
    (hχ.continuousAt.comp continuousAt_snd).eventually_mem (hV.mem_nhds hxV)] with q hq hqV
  have e : torusParam c (γ q.2) = fun k => Circle.exp (θ (χ (γ q.2)) k) := by
    conv_lhs => rw [← hθp _ (hγT q.2) hq hqV]
    exact torusParam_apply hc _
  show M q.1 (torusParam c (γ q.2)) i j = _
  rw [e]
  rfl

variable (hc' : IsCurveFamily c')
  (hcs' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c' k (Circle.exp θ))
  (hT : torus (range ∘ c') = torus (range ∘ c))
include hc' hcs' hT

/-- **Two parametrisations.**  The velocities of two parametrisations of one torus differ by a
monomial map. -/
theorem isMonomial_of_torusVector {σ σ' : Fin d → Circle}
    (he : SymmetricProductSpace.mk (fun k => c k (σ k)) =
      SymmetricProductSpace.mk fun k => c' k (σ' k)) {P : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hP : ∀ w, torusVector SymmetricProductSpace.mk c σ (P w) =
      torusVector SymmetricProductSpace.mk c' σ' w) : IsMonomial P := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff (fun k => c k (σ k))
    fun k => c' k (σ' k)).1 he
  have hinj : Function.Injective fun j => c j (σ j) := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hc.disjoint hne) ⟨σ i, rfl⟩ ⟨σ j, hij.symm⟩
  -- the velocities, compared coordinate by coordinate
  have key : ∀ w j, P w (π j) * velocity (c (π j)) (σ (π j)) = w j * velocity (c' j) (σ' j) :=
    fun w j => by
      have h := hP w
      rw [torusVector, torusVector, hπ, ← quotientDeriv_comp_perm
        (SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero)
        SymmetricProductSpace.mk_eq_mk_iff _ π] at h
      have h2 := (SymmetricProductSpace.bijective_mfderiv_mk (hinj.comp π.injective)).1 h
      exact congrFun h2 j
  have hreal : ∀ j, ∃ r : Fin d → ℝ, P (Pi.single j 1) = fun k => (r k : ℂ) := fun j => by
    have h : torusVector SymmetricProductSpace.mk c' σ' (Pi.single j 1) ∈
        tangentVectors (torus (range ∘ c)) (SymmetricProductSpace.mk fun k => c k (σ k)) := by
      rw [he, ← hT, tangentVectors_torus hc' hcs']
      refine ⟨Pi.single j 1, congrArg _ (funext fun k => ?_)⟩
      rcases eq_or_ne k j with rfl | hk <;> simp [*]
    rw [tangentVectors_torus hc hcs, ← hP] at h
    obtain ⟨r, hr⟩ := h
    exact ⟨r, (torusVector_injective (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      hc _ hr).symm⟩
  choose r hr using hreal
  have hv : ∀ j, (r j (π j) : ℂ) * velocity (c (π j)) (σ (π j)) = velocity (c' j) (σ' j) :=
    fun j => by simpa [hr] using key (Pi.single j 1) j
  refine ⟨π, fun j => r j (π j), fun j h0 => hc'.velocity_ne_zero j (σ' j) ?_, fun w j =>
    mul_right_cancel₀ (hc.velocity_ne_zero (π j) (σ (π j))) ?_⟩
  · rw [← hv, show r j (π j) = 0 from h0, Complex.ofReal_zero, zero_mul]
  · rw [key, ← hv]
    ring

omit hc hcs hc' hcs' hT in
/-- **Coordinate frames along a curve.**  Along a smooth curve in the torus that stands still at
late times, the change between two coordinate frames is joined to a constant one. -/
theorem exists_edgePath {T : Set (SymmetricProductSpace S d)}
    {f f' : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hf : IsCoordinateFrame T f)
    (hf' : IsCoordinateFrame T f') {γ : ℝ → SymmetricProductSpace S d}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ) (hγT : ∀ t, γ t ∈ T) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → γ t = γ R) {N : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hN : ContDiff ℝ ∞ N) (hfN : ∀ t v, f (γ t) (N t v) = f' (γ t) v) :
    ∃ A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ ∞ A (Icc 0 1 ×ˢ univ) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, IsRealMap (A (u, t))) ∧ (∀ t, A (0, t) = 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ |t| → A (u, t) = 1) ∧ ∀ t, N t * A (1, t) = N R := by
  obtain ⟨c, hc, hcs, rfl, M, hM, hMd, hM0, hfM⟩ := hf
  obtain ⟨c', hc', hcs', hT, M', hM', hMd', hM0', hfM'⟩ := hf'
  have hγT' : ∀ t, γ t ∈ torus (range ∘ c') := fun t => hT ▸ hγT t
  have hσ : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → ∀ {t}, γ t ∈ torus (range ∘ e) →
      SymmetricProductSpace.mk (fun k => e k (torusParam e (γ t) k)) = γ t := fun he t ht => by
    obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus ht
    rw [← hσ, torusParam_apply he]
  -- the combinations along the curve
  set m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u t =>
    ofMatrix ((M u (torusParam c (γ t))).map fun x : ℝ => (x : ℂ)) with hm
  set m' : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u t =>
    ofMatrix ((M' u (torusParam c' (γ t))).map fun x : ℝ => (x : ℂ)) with hm'
  have hms : ContDiff ℝ ∞ fun p : ℝ × ℝ => m p.1 p.2 :=
    contDiff_ofMatrix_torusParam hc hcs hM hγ hγT
  have hms' : ContDiff ℝ ∞ fun p : ℝ × ℝ => m' p.1 p.2 :=
    contDiff_ofMatrix_torusParam hc' hcs' hM' hγ hγT'
  have hmr : ∀ u t, IsRealMap (m u t) := fun u t => isRealMap_ofMatrix (hMd _ _)
  have hmr' : ∀ u t, IsRealMap (m' u t) := fun u t => isRealMap_ofMatrix (hMd' _ _)
  have hfv : ∀ t v, f (γ t) v =
      torusVector SymmetricProductSpace.mk c (torusParam c (γ t)) (m 1 t v) := fun t v => by
    conv_lhs => rw [← hσ hc (hγT t), hfM, torusFrame_apply]
    rfl
  have hfv' : ∀ t v, f' (γ t) v =
      torusVector SymmetricProductSpace.mk c' (torusParam c' (γ t)) (m' 1 t v) := fun t v => by
    conv_lhs => rw [← hσ hc' (hγT' t), hfM', torusFrame_apply]
    rfl
  -- the velocities of the second parametrisation in those of the first
  set P : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun t =>
    m 1 t * N t * Ring.inverse (m' 1 t) with hP
  have h1 : ContDiff ℝ ∞ fun t : ℝ => ((1 : ℝ), t) := contDiff_const.prodMk contDiff_id
  have hPs : ContDiff ℝ ∞ P := ((hms.comp h1).mul hN).mul (contDiffOn_univ.1
    (contDiffOn_inverse (hms'.comp h1).contDiffOn fun t _ => (hmr' 1 t).isUnit))
  have hPm : ∀ t, IsMonomial (P t) := fun t =>
    isMonomial_of_torusVector hc hcs hc' hcs' hT ((hσ hc (hγT t)).trans (hσ hc' (hγT' t)).symm)
      fun w => by
        have e : m' 1 t (Ring.inverse (m' 1 t) w) = w :=
          DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hmr' 1 t).isUnit) w
        conv_rhs => rw [← e, ← hfv', ← hfN, hfv]
        rfl
  set Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => (1 - p.1) • P R + p.1 • P p.2 with hQ
  have hQs : ContDiff ℝ ∞ Q := ((contDiff_const.sub contDiff_fst).smul contDiff_const).add
    (contDiff_fst.smul (hPs.comp contDiff_snd))
  -- the path from the constant change
  set K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    Ring.inverse (m p.1 p.2) * Q p * m' p.1 p.2 with hK
  have hKs : ContDiff ℝ ∞ K := ((contDiffOn_univ.1 (contDiffOn_inverse hms.contDiffOn
    fun p _ => (hmr p.1 p.2).isUnit)).mul hQs).mul hms'
  have hKr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, IsRealMap (K (u, t)) := fun u hu t =>
    ((hmr u t).inverse.mul (isMonomial_interpolate hPs.continuous hPm hu R t).isRealMap).mul
      (hmr' u t)
  have hK1 : ∀ t, K (1, t) = N t := fun t => by
    have e : Q (1, t) = m 1 t * N t * Ring.inverse (m' 1 t) := by
      simp only [hQ, hP]
      module
    simp only [hK, e]
    rw [mul_assoc, mul_assoc (m 1 t * N t), Ring.inverse_mul_cancel _ (hmr' 1 t).isUnit, mul_one,
      Ring.inverse_mul_cancel_left _ _ (hmr 1 t).isUnit]
  have hK0 : ∀ t, K (0, t) = K (0, R) := fun t => by
    have e : Q (0, t) = Q (0, R) := by
      simp only [hQ]
      module
    simp only [hK, e, hm, hm', hM0 (torusParam c (γ t)) (torusParam c (γ R)),
      hM0' (torusParam c' (γ t)) (torusParam c' (γ R))]
  have hlate : ∀ u t, R ≤ |t| → K (u, t) = K (u, R) := fun u t ht => by
    have e : N t = N R := by
      ext v : 1
      refine (ContinuousLinearMap.isUnit_iff_bijective.1 (hmr 1 R).isUnit).1
        (torusVector_injective (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) hc
          (torusParam c (γ R)) ?_)
      rw [← hfv, ← hfv, hfN, ← hR t ht, hfN]
    simp only [hK, hQ, hP, hm, hm', hR t ht, e]
  have hNr : ∀ t, IsRealMap (N t) := fun t => hK1 t ▸ hKr 1 (right_mem_Icc.2 zero_le_one) t
  have hI : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩
  refine ⟨fun p => Ring.inverse (N p.2) * K (1 - p.1, p.2) * Ring.inverse (K (1 - p.1, R)) * N R,
    ?_, fun u hu t => (((hNr t).inverse.mul (hKr _ (hI u hu) t)).mul
      (hKr _ (hI u hu) R).inverse).mul (hNr R), fun t => ?_, fun u hu t ht => ?_, fun t => ?_⟩
  · refine ContDiffOn.mul (ContDiffOn.mul (ContDiffOn.mul ?_ (hKs.comp
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).contDiffOn) ?_) contDiffOn_const
    · exact contDiffOn_inverse (hN.comp contDiff_snd).contDiffOn fun p _ => (hNr p.2).isUnit
    · exact contDiffOn_inverse (hKs.comp
        ((contDiff_const.sub contDiff_fst).prodMk contDiff_const)).contDiffOn
        fun p hp => (hKr _ (hI p.1 hp.1) R).isUnit
  · simp only [sub_zero, hK1]
    rw [Ring.inverse_mul_cancel _ (hNr t).isUnit, one_mul, Ring.inverse_mul_cancel _ (hNr R).isUnit]
  · have e : N t = N R := by rw [← hK1, ← hK1, hlate 1 t ht]
    simp only [hlate _ t ht, e]
    rw [mul_assoc (Ring.inverse (N R)), Ring.mul_inverse_cancel _ (hKr _ (hI u hu) R).isUnit,
      mul_one, Ring.inverse_mul_cancel _ (hNr R).isUnit]
  · simp only [sub_self, hK0 t]
    rw [mul_assoc (Ring.inverse (N t)), Ring.mul_inverse_cancel _
      (hKr _ (left_mem_Icc.2 zero_le_one) R).isUnit, mul_one,
      Ring.mul_inverse_cancel_left _ _ (hNr t).isUnit]

end FarFloer.Signs

end
