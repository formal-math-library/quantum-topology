/-
Two adapted charts induce the same orientation of the Heegaard surface.
-/
import Canon.Casson.Heegaard
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Topology.HyperplaneSides
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.OrientationPreservingProd

/-!
# Two adapted charts induce the same orientation of the surface

A chart adapted to a pair `(H₁, H₂)` in an oriented manifold is smooth and preserves orientation
only below the plane `v 2 = 0`.  The change between two such charts is an injective continuous map
of open sets of `ℝ³` which has local degree one below the plane and keeps the two sides.  The local
degree is locally constant, and near a point of the plane the change deforms without zeros into
the product of its restriction to the plane with the identity of the third coordinate; so this
restriction has local degree one.

## Main results

* `Casson.isOrientationPreservingAt_plane`: the restriction to the plane of a map of local degree
  one below it that keeps the sides.
* `Casson.exists_planeTransition`: the change of two adapted charts on the plane preserves
  orientation.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate
open Casson.IsCassonOrientation (IsDiscChart)

namespace Casson

/-- The first two coordinates and the third one, as a linear homeomorphism onto `ℂ × ℝ`. -/
def planeSplit : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (⟨v 0, v 1⟩, v 2)
      map_add' := fun v w => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      map_smul' := fun t v => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      invFun := fun p => !₂[p.1.re, p.1.im, p.2]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp }

/-- The value of the splitting. -/
theorem planeSplit_apply (v : EuclideanSpace ℝ (Fin 3)) :
    planeSplit v = ((⟨v 0, v 1⟩ : ℂ), v 2) := rfl

/-- The inverse of the splitting. -/
theorem planeSplit_symm_apply (p : ℂ × ℝ) : planeSplit.symm p = !₂[p.1.re, p.1.im, p.2] := rfl

/-- A product with the identity whose first factor reverses orientation does not preserve it. -/
theorem not_isOrientationPreservingAt_prodMap_of_conj {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) {z : ℂ} (hz : z ∈ U)
    (h : IsOrientationPreservingAt (fun w => conj (g w)) z) :
    ¬ IsOrientationPreservingAt (Prod.map g (id : ℝ → ℝ)) (z, 0) := by
  intro hP
  obtain ⟨k, hkz, hkc, hgk, -⟩ := Complex.exists_local_inverse_of_continuousOn_of_injOn hU hc hi hz
  have hK : IsOrientationPreservingAt (Prod.map k (id : ℝ → ℝ)) (g z, 0) := by
    refine hP.of_leftInverse (k := Prod.map k id) (by simp [hkz]) ?_ ?_
    · filter_upwards [continuous_fst.continuousAt.eventually hkc] with p hp
      exact (hp.comp continuousAt_fst).prodMk continuousAt_snd
    · filter_upwards [continuous_fst.continuousAt.eventually hgk] with p hp
      exact Prod.ext hp rfl
  have hC : IsOrientationPreservingAt (Prod.map conj (id : ℝ → ℝ)) (g z, 0) := by
    have h' : IsOrientationPreservingAt (Prod.map (fun w => conj (g w)) (id : ℝ → ℝ))
        (Prod.map k id (g z, (0 : ℝ))) := by
      simpa [hkz] using h.prodMap_id (0 : ℝ)
    refine (h'.comp hK).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually hgk] with p hp
    show (conj (g (k p.1)), p.2) = (conj p.1, p.2)
    rw [hp]
  let R : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hR : (Prod.map conj (id : ℝ → ℝ)) = R := funext fun p => rfl
  have hdet : R.det = -1 := by
    show LinearMap.det
      (LinearMap.prodMap Complex.conjAe.toLinearMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = -1
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one, Complex.det_conjAe]
  rw [hR] at hC
  exact not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg R.hasFDerivAt
    (by rw [hdet]; norm_num) hC

/-- The restriction to the plane `v 2 = 0` of an injective continuous map that keeps the sides and
has local degree one below the plane preserves the orientation of the plane. -/
theorem isOrientationPreservingAt_plane {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn T (ball (!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) r))
    (hi : InjOn T (ball (!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) r))
    (hneg : ∀ y ∈ ball (!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) r, T y 2 ≤ 0 ↔ y 2 ≤ 0)
    (hpos : ∀ y ∈ ball (!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) r, 0 ≤ T y 2 ↔ 0 ≤ y 2)
    (hdeg : ∀ y ∈ ball (!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) r, y 2 < 0 →
      IsOrientationPreservingAt T y) :
    IsOrientationPreservingAt (fun w : ℂ => (planeSplit (T !₂[w.re, w.im, 0])).1) z := by
  set a : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, 0]
  -- the local degree is one at `a`, by local constancy from a point below
  have hTa : IsOrientationPreservingAt T a := by
    set q : EuclideanSpace ℝ (Fin 3) := a + (-(r / 4)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    have hqa : dist q a = r / 4 := by
      simp [q, norm_smul, abs_of_pos hr]
    have hsub : ball q (2 * (r / 3)) ⊆ ball a r := fun y hy => by
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle y q a]
    refine IsOrientationPreservingAt.of_injOn (δ := r / 3)
      (hdeg q (by rw [mem_ball, hqa]; linarith) ?_) (hc.mono hsub) (hi.mono hsub) ?_
    · have : q 2 = -(r / 4) := by simp [q, a]
      linarith
    · rw [mem_ball, dist_comm, hqa]
      linarith
  have ha : a = planeSplit.symm (z, (0 : ℝ)) := (planeSplit_symm_apply (z, (0 : ℝ))).symm
  -- read on `ℂ × ℝ`
  set T' : ℂ × ℝ → ℂ × ℝ := planeSplit ∘ T ∘ planeSplit.symm
  have hT' : IsOrientationPreservingAt T' (z, 0) := by
    have h := hTa.conj planeSplit
    rwa [ha, planeSplit.apply_symm_apply] at h
  obtain ⟨ε, hε, hεr⟩ : ∃ ε, 0 < ε ∧ ∀ p ∈ ball ((z, 0) : ℂ × ℝ) ε,
      planeSplit.symm p ∈ ball a r := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1
      ((planeSplit.symm.continuous.continuousAt (x := ((z, 0) : ℂ × ℝ))).preimage_mem_nhds
        (ball_mem_nhds _ hr))
    exact ⟨ε, hε, fun p hp => ha ▸ h hp⟩
  set g : ℂ → ℂ := fun w => (planeSplit (T !₂[w.re, w.im, 0])).1
  set U : Set ℂ := ball z ε
  have hmem : ∀ w ∈ U, (w, (0 : ℝ)) ∈ ball ((z, 0) : ℂ × ℝ) ε := fun w hw => by
    rw [mem_ball, Prod.dist_eq] at *
    simpa [hε] using hw
  have hplane : ∀ y ∈ ball a r, y 2 = 0 → T y 2 = 0 := fun y hy h0 =>
    le_antisymm ((hneg y hy).2 h0.le) ((hpos y hy).2 h0.ge)
  have hzero : ∀ w ∈ U, T' (w, 0) = (g w, 0) := fun w hw => by
    refine Prod.ext rfl ?_
    exact hplane _ (hεr _ (hmem w hw)) (by simp [planeSplit_symm_apply])
  have hT'c : ContinuousOn T' (ball ((z, 0) : ℂ × ℝ) ε) :=
    planeSplit.continuous.comp_continuousOn
      (hc.comp planeSplit.symm.continuous.continuousOn hεr)
  have hgc : ContinuousOn g U :=
    (continuous_fst.comp_continuousOn hT'c).comp
      (continuous_id.prodMk continuous_const).continuousOn hmem
  have hgi : InjOn g U := fun w hw w' hw' h => by
    have h1 : T' (w, 0) = T' (w', 0) := by rw [hzero w hw, hzero w' hw', h]
    exact congrArg Prod.fst (planeSplit.symm.injective
      (hi (hεr _ (hmem w hw)) (hεr _ (hmem w' hw')) (planeSplit.injective h1)))
  have hz : z ∈ U := mem_ball_self hε
  -- straight deformation to the product with the identity
  have hP : IsOrientationPreservingAt (Prod.map g (id : ℝ → ℝ)) (z, 0) := by
    refine hT'.of_segment hε hT'c ?_ fun t ht y hy hseg => hy.2 ?_
    · refine (hgc.comp continuous_fst.continuousOn fun p hp => ?_).prodMk continuousOn_snd
      rw [mem_ball, Prod.dist_eq] at hp
      exact (le_max_left _ _).trans_lt hp
    have hyU : y.1 ∈ U := by
      have := mem_ball.1 hy.1
      rw [Prod.dist_eq] at this
      exact mem_ball.2 ((le_max_left _ _).trans_lt this)
    have hy' := hεr y hy.1
    have hT2 : ∀ p, (T' p).2 = T (planeSplit.symm p) 2 := fun p => rfl
    have hp2 : (planeSplit.symm y) 2 = y.2 := by simp [planeSplit_symm_apply]
    have h2 := congrArg Prod.snd hseg
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, hzero z hz, Prod.map_snd, id_eq,
      smul_eq_mul, sub_zero, hT2, Prod.snd_zero] at h2
    have hy2 : y.2 = 0 := by
      rcases lt_trichotomy y.2 0 with h0 | h0 | h0
      · have h3 : T (planeSplit.symm y) 2 < 0 := by
          refine lt_of_not_ge fun hge => ?_
          have := (hpos _ hy').1 hge
          linarith
        rcases eq_or_lt_of_le ht.1 with e | e
        · rw [← e] at h2
          linarith
        · nlinarith [mul_neg_of_pos_of_neg e h0, ht.2]
      · exact h0
      · have h3 : 0 < T (planeSplit.symm y) 2 := by
          refine lt_of_not_ge fun hle => ?_
          have := (hneg _ hy').1 hle
          linarith
        rcases eq_or_lt_of_le ht.1 with e | e
        · rw [← e] at h2
          linarith
        · nlinarith [mul_pos e h0, ht.2]
    have hy1 : y = (y.1, 0) := Prod.ext rfl hy2
    have h1 := congrArg Prod.fst hseg
    rw [hy1, hzero _ hyU, hzero z hz] at h1
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.map_fst, Prod.fst_zero] at h1
    rw [← add_smul, sub_add_cancel, one_smul, sub_eq_zero] at h1
    rw [mem_singleton_iff, hy1, hgi hyU hz h1]
  refine (Complex.isOrientationPreservingAt_or_conj isOpen_ball hgc hgi hz).resolve_right
    fun h => ?_
  exact not_isOrientationPreservingAt_prodMap_of_conj isOpen_ball hgc hgi hz h hP

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-- Below the plane the change of two adapted charts has local degree one. -/
theorem isOrientationPreservingAt_transition (hψ : IsDiscChart o H₁ H₂ ψ)
    (hψ' : IsDiscChart o H₁ H₂ ψ') {q q' : EuclideanSpace ℝ (Fin 3)} (hq : q 2 < 0)
    (h : ψ q = ψ' q') :
    IsOrientationPreservingAt ((hψ'.1.toOpenPartialHomeomorph ψ').symm ∘ ψ) q := by
  set φ' := hψ'.1.toOpenPartialHomeomorph ψ'
  have hφ : ∀ v, φ'.symm (ψ' v) = v := fun v => hψ'.1.toOpenPartialHomeomorph_left_inv ψ'
  have hq' : q' 2 < 0 := by
    refine lt_of_not_ge fun hge => ?_
    have hm : ψ q ∈ H₂ := h ▸ (hψ'.2.2.1 q').2 hge
    exact absurd ((hψ.2.2.1 q).1 hm) (not_le.2 hq)
  set x := ψ q
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  obtain ⟨hd, hp⟩ := hψ.2.2.2 q hq
  obtain ⟨hd', hp'⟩ := hψ'.2.2.2 q' hq'
  have hcs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (mem_chart_source (EuclideanSpace ℝ (Fin 3)) x)
  -- a linear change makes the chart at `x` preserve orientation
  obtain ⟨R, hR⟩ : ∃ R : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      o.PreservesAt (Manifold.Orientation.euclidean 3) (R ∘ c) x := by
    have hbij : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) c x) :=
      (mdifferentiable_chart x).mfderiv_bijective (mem_chart_source (EuclideanSpace ℝ (Fin 3)) x)
    rcases o.preservesAt_or_neg (Manifold.Orientation.euclidean 3) hbij with hc | hc
    · exact ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)), hc⟩
    · have hp1 : (-1 : ℝ) * -1 = 1 := by norm_num
      refine ⟨Manifold3.axisScale hp1 (one_mul 1), ?_⟩
      have h1 := Manifold3.axisScale_preservesAt_neg hp1 (one_mul (1 : ℝ)) (by norm_num) (c x)
      refine Manifold.Orientation.PreservesAt.comp ?_ hc
        ((Manifold3.contMDiff_axisScale hp1 (one_mul 1)).mdifferentiable (by simp) _)
        (hcs.mdifferentiableAt (by simp))
      exact Manifold.Orientation.PreservesAt.of_neg_right h1
  set f : M → EuclideanSpace ℝ (Fin 3) := R ∘ c
  have hfs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x :=
    (R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).contMDiff.contMDiffAt.comp x hcs
  have hdeg : ∀ (χ : EuclideanSpace ℝ (Fin 3) → M) (p : EuclideanSpace ℝ (Fin 3)), χ p = x →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ χ p →
      (Manifold.Orientation.euclidean 3).PreservesAt o χ p →
      IsOrientationPreservingAt (f ∘ χ) p := fun χ p hx hχ hχo => by
    have hR' : o.PreservesAt (Manifold.Orientation.euclidean 3) f (χ p) := by rw [hx]; exact hR
    have hfs' : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (χ p) := by rw [hx]; exact hfs
    have hcomp := hR'.comp hχo (hfs'.mdifferentiableAt (by simp)) (hχ.mdifferentiableAt (by simp))
    have hfχ : ContDiffAt ℝ ∞ (f ∘ χ) p := contMDiffAt_iff_contDiffAt.1 (hfs'.comp p hχ)
    refine isOrientationPreservingAt_of_hasFDerivAt
      ((hfχ.differentiableAt (by simp)).hasFDerivAt)
      ((hfχ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp) |>.mono
        fun y hy => hy.continuousAt) ?_
    have hdet := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1 hcomp
    set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    rw [Module.Basis.det_apply] at hdet
    convert hdet using 2
    ext i j
    simp [b, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  have hA := hdeg ψ q rfl hd hp
  have hA' := hdeg ψ' q' h.symm hd' hp'
  -- the inverse of the second chart read through `f`
  let K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w =>
    φ'.symm (c.symm (R.symm w))
  have hfq : (f ∘ ψ') q' = (f ∘ ψ) q := congrArg f h.symm
  have hxc : c.symm (R.symm (f x)) = x := by
    simp [f, c.left_inv (mem_chart_source (EuclideanSpace ℝ (Fin 3)) x)]
  have hcont : ∀ᶠ w in 𝓝 (f x), R.symm w ∈ c.target ∧ c.symm (R.symm w) ∈ φ'.target := by
    have h1 : ∀ᶠ w in 𝓝 (f x), R.symm w ∈ c.target :=
      R.symm.continuous.continuousAt.eventually (c.open_target.eventually_mem
        (by simpa [f] using c.map_source (mem_chart_source (EuclideanSpace ℝ (Fin 3)) x)))
    have h2 : ContinuousAt (fun w => c.symm (R.symm w)) (f x) :=
      (c.continuousAt_symm
        (by simpa [f] using c.map_source (mem_chart_source (EuclideanSpace ℝ (Fin 3)) x))).comp
        R.symm.continuous.continuousAt
    refine h1.and (h2.eventually (φ'.open_target.eventually_mem ?_))
    show c.symm (R.symm (f x)) ∈ φ'.target
    rw [hxc]
    simp [φ', h]
  have hK : IsOrientationPreservingAt K ((f ∘ ψ') q') := by
    refine hA'.of_leftInverse (k := K) ?_ ?_ ?_
    · show φ'.symm (c.symm (R.symm (f (ψ' q')))) = q'
      rw [← h, hxc, h, hφ]
    · rw [hfq]
      filter_upwards [hcont] with w hw
      exact ContinuousAt.comp (f := fun w => c.symm (R.symm w)) (φ'.continuousAt_symm hw.2)
        ((c.continuousAt_symm hw.1).comp R.symm.continuous.continuousAt)
    · rw [hfq]
      filter_upwards [hcont] with w hw
      show R (c (ψ' (φ'.symm (c.symm (R.symm w))))) = w
      rw [show ψ' (φ'.symm (c.symm (R.symm w))) = c.symm (R.symm w) from φ'.right_inv hw.2,
        c.right_inv hw.1, R.apply_symm_apply]
  rw [hfq] at hK
  refine (hK.comp hA).congr ?_
  filter_upwards [hd.continuousAt.eventually
    (c.open_source.eventually_mem (mem_chart_source (EuclideanSpace ℝ (Fin 3)) x))] with y hy
  simp [K, f, c.left_inv hy]

/-- **Adapted charts induce one orientation of the surface.**  Where the planes of two adapted
charts meet, their change preserves the orientation of the plane. -/
theorem exists_planeTransition (hψ : IsDiscChart o H₁ H₂ ψ) (hψ' : IsDiscChart o H₁ H₂ ψ')
    {z z' : ℂ} (h : ψ !₂[z.re, z.im, 0] = ψ' !₂[z'.re, z'.im, 0]) :
    ∃ g : ℂ → ℂ, g z = z' ∧
      (∀ᶠ w in 𝓝 z, ψ' !₂[(g w).re, (g w).im, 0] = ψ !₂[w.re, w.im, 0]) ∧
      IsOrientationPreservingAt g z := by
  set φ' := hψ'.1.toOpenPartialHomeomorph ψ'
  have hφ : ∀ v, φ'.symm (ψ' v) = v := fun v => hψ'.1.toOpenPartialHomeomorph_left_inv ψ'
  set a : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, 0]
  set T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := φ'.symm ∘ ψ
  have hopen : IsOpen (ψ ⁻¹' range ψ') := hψ'.1.isOpen_range.preimage hψ.1.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen a ⟨_, h.symm⟩
  have hTψ : ∀ y ∈ ball a r, ψ' (T y) = ψ y := fun y hy => by
    obtain ⟨v, hv⟩ := hball hy
    simp only [T, Function.comp_apply, ← hv, hφ]
  have hneg : ∀ y ∈ ball a r, T y 2 ≤ 0 ↔ y 2 ≤ 0 := fun y hy => by
    rw [← hψ'.2.1, hTψ y hy, hψ.2.1]
  have hpos : ∀ y ∈ ball a r, 0 ≤ T y 2 ↔ 0 ≤ y 2 := fun y hy => by
    rw [← hψ'.2.2.1, hTψ y hy, hψ.2.2.1]
  have hc : ContinuousOn T (ball a r) := fun y hy =>
    ((φ'.continuousAt_symm (by simpa [φ'] using hball hy)).comp
      hψ.1.continuous.continuousAt).continuousWithinAt
  have hi : InjOn T (ball a r) := fun y hy y' hy' e =>
    hψ.1.injective (by rw [← hTψ y hy, ← hTψ y' hy', e])
  refine ⟨fun w => (planeSplit (T !₂[w.re, w.im, 0])).1, ?_, ?_,
    isOrientationPreservingAt_plane hr hc hi hneg hpos fun y hy hy2 =>
      isOrientationPreservingAt_transition hψ hψ' hy2 (hTψ y hy).symm⟩
  · show (planeSplit (φ'.symm (ψ a))).1 = z'
    rw [h, hφ]
    simp [planeSplit_apply]
  · have hev : ∀ᶠ w : ℂ in 𝓝 z, (!₂[w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3)) ∈ ball a r := by
      refine ((planeSplit.symm.continuous.comp (continuous_id.prodMk
        (continuous_const (y := (0 : ℝ))))).continuousAt (x := z)).eventually ?_
      exact isOpen_ball.eventually_mem (by simpa [planeSplit_symm_apply, a] using hr)
    filter_upwards [hev] with w hw
    have h2 : T !₂[w.re, w.im, 0] 2 = 0 :=
      le_antisymm ((hneg _ hw).2 (by simp)) ((hpos _ hw).2 (by simp))
    rw [← hTψ _ hw]
    congr 1
    ext i
    fin_cases i <;> simp [planeSplit_apply, h2]

end Casson
