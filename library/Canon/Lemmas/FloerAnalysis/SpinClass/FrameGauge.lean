/-
Fields in a frame with lifts to spinors that differ by one family of rotations are homologous.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.FrameCoeffContinuous
import Canon.Lemmas.FloerAnalysis.SpinClass.HomotopyOffFinite
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# Spinor lifts and classes of fields

In a frame of a closed three-manifold a field is a map to `ℝ × ℂ`.  Rotating it by the rotations
of a continuous family of non-zero pairs does not change its class, as the family is homotopic
to `(1, 0)` off finitely many points.  Hence two fields have one class when the manifold is the
union of two closed sets on each of which both lift to spinors, with the same transition factor
from one set to the other.

## Main results

* `FloerAnalysis.SpinClass.mk_eq_mk_of_lifts`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold PoleDegree EulerVect

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The coordinates of a tangent vector in the frame, as a real and a complex number. -/
def frameCoord (x : M) (u : TangentSpace (𝓡 3) x) : ℝ × ℂ :=
  (he.coeff 0 x u, ⟨he.coeff 1 x u, he.coeff 2 x u⟩)

/-- The tangent vector with given coordinates in the frame. -/
def frameVector (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (x : M) (p : ℝ × ℂ) :
    TangentSpace (𝓡 3) x :=
  ∑ i, ![p.1, p.2.re, p.2.im] i • e i x

include he

omit [T2Space M] [CompactSpace M] in
/-- A vector is given by its coordinates. -/
theorem frameVector_frameCoord (x : M) (u : TangentSpace (𝓡 3) x) :
    frameVector e x (frameCoord he x u) = u := by
  have h := (he.toBasisAt (mem_univ x)).sum_repr u
  simp only [IsLocalFrameOn.toBasisAt_coe] at h
  conv_rhs => rw [← h]
  simp [frameVector, frameCoord, IsLocalFrameOn.coeff, Fin.sum_univ_three]

omit [T2Space M] [CompactSpace M] in
/-- The coordinates of the vector with given coordinates. -/
theorem frameCoord_frameVector (x : M) (p : ℝ × ℂ) :
    frameCoord he x (frameVector e x p) = p := by
  have h : ∀ j, he.coeff j x (frameVector e x p) = ![p.1, p.2.re, p.2.im] j := fun j => by
    have := (he.toBasisAt (mem_univ x)).equivFun.apply_symm_apply ![p.1, p.2.re, p.2.im]
    rw [Module.Basis.equivFun_symm_apply] at this
    simp only [IsLocalFrameOn.toBasisAt_coe] at this
    have h' := congrFun this j
    simpa [frameVector, Module.Basis.equivFun_apply] using h'
  exact Prod.ext (by simpa [frameCoord] using h 0)
    (Complex.ext (by simpa [frameCoord] using h 1) (by simpa [frameCoord] using h 2))

omit [T2Space M] [CompactSpace M] in
/-- Vectors with coordinates that do not all vanish are not zero. -/
theorem frameVector_ne_zero {x : M} {p : ℝ × ℂ} (hp : p ≠ 0) : frameVector e x p ≠ 0 :=
  fun h => hp (by
    rw [← frameCoord_frameVector he x p, h]
    simp only [frameCoord, map_zero]
    rfl)

omit [T2Space M] [CompactSpace M] in
/-- The coordinates of a vector that is not zero do not all vanish. -/
theorem frameCoord_ne_zero {x : M} {u : TangentSpace (𝓡 3) x} (hu : u ≠ 0) :
    frameCoord he x u ≠ 0 := fun h => hu (by
  rw [← frameVector_frameCoord he x u, h]
  simp [frameVector, Fin.sum_univ_three])

omit [T2Space M] [CompactSpace M] in
/-- The coordinates of a continuous field are continuous. -/
theorem continuous_frameCoord {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun x => frameCoord he x (u x) :=
  (SpinAdmissible.continuous_frame_coeff he hu 0).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((SpinAdmissible.continuous_frame_coeff he hu 1).prodMk
        (SpinAdmissible.continuous_frame_coeff he hu 2)))

omit [T2Space M] [CompactSpace M] in
/-- The vectors with continuous coordinates form a continuous family. -/
theorem continuousOn_frameVector {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → M}
    {p : X → ℝ × ℂ} (hf : ContinuousOn f S) (hp : ContinuousOn p S) :
    ContinuousOn (fun a => (⟨f a, frameVector e (f a) (p a)⟩ : TangentBundle (𝓡 3) M)) S := by
  have h : ∀ i, ContinuousOn (fun a => (⟨f a, e i (f a)⟩ : TangentBundle (𝓡 3) M)) S := fun i =>
    (continuousOn_univ.1 (he.contMDiffOn i).continuousOn).comp_continuousOn hf
  have h12 := continuousOn_tangent_smul_add_smul (h 0) (h 1) hp.fst
    (Complex.continuous_re.comp_continuousOn hp.snd)
  have h3 := continuousOn_tangent_smul_add_smul h12 (h 2) (continuousOn_const (c := (1 : ℝ)))
    (Complex.continuous_im.comp_continuousOn hp.snd)
  refine h3.congr fun a _ => congrArg (Bundle.TotalSpace.mk (f a)) ?_
  simp [frameVector, Fin.sum_univ_three]

omit he

/-- The pair whose rotation carries the rotation of `s` to that of `s'`. -/
def relativePair (s s' : ℂ × ℂ) : ℂ × ℂ :=
  (((s'.1 * conj s.1 + conj s'.2 * s.2) / (s.1 * conj s.1 + s.2 * conj s.2)),
    ((s'.2 * conj s.1 - conj s'.1 * s.2) / (s.1 * conj s.1 + s.2 * conj s.2)))

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] in
/-- A common complex factor does not change the relative pair. -/
theorem relativePair_mul {s s' : ℂ × ℂ} {μ : ℂ} (hμ : μ ≠ 0) :
    relativePair (μ * s.1, μ * s.2) (μ * s'.1, μ * s'.2) = relativePair s s' := by
  have hc : conj μ ≠ 0 := by simpa using hμ
  have hne : μ * conj μ ≠ 0 := mul_ne_zero hμ hc
  simp only [relativePair, map_mul, Prod.mk.injEq]
  constructor
  · conv_rhs => rw [← mul_div_mul_left (s'.1 * conj s.1 + conj s'.2 * s.2) _ hne]
    congr 1 <;> ring
  · conv_rhs => rw [← mul_div_mul_left (s'.2 * conj s.1 - conj s'.1 * s.2) _ hne]
    congr 1 <;> ring

/-- The rotations compose as the pairs do. -/
theorem spinorRotation_comp (g s : ℂ × ℂ) (p : ℝ × ℂ) :
    spinorRotation g (spinorRotation s p) =
      spinorRotation (g.1 * s.1 - conj g.2 * s.2, g.2 * s.1 + conj g.1 * s.2) p := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [spinorRotation_apply, Complex.normSq_apply, pow_two] <;> ring

/-- The relative pair carries the one vector to the other. -/
theorem spinorRotation_relativePair {v v' : ℝ × ℂ} {s s' : ℂ × ℂ} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (h : IsSpinor v s) (hs : s ≠ 0) (h' : IsSpinor v' s') :
    spinorRotation (relativePair s s') v = (len v * (Complex.normSq s'.1 + Complex.normSq s'.2) /
      (len v' * (Complex.normSq s.1 + Complex.normSq s.2))) • v' := by
  have hN : s.1 * conj s.1 + s.2 * conj s.2 ≠ 0 := sum_conj_ne_zero hs
  have hprod : ((relativePair s s').1 * s.1 - conj (relativePair s s').2 * s.2,
      (relativePair s s').2 * s.1 + conj (relativePair s s').1 * s.2) = s' := by
    simp only [relativePair, map_div₀, map_sub, map_add, map_mul, Complex.conj_conj]
    refine Prod.ext ?_ ?_ <;>
    · simp only []
      rw [show conj s.1 * s.1 + conj s.2 * s.2 = s.1 * conj s.1 + s.2 * conj s.2 by ring,
        div_mul_eq_mul_div, div_mul_eq_mul_div]
      first | rw [← sub_div] | rw [← add_div]
      rw [div_eq_iff hN]
      ring
  have h1 := spinorRotation_north h
  have h2 := spinorRotation_north h'
  have hl := len_pos hv
  have hl' := len_pos hv'
  have hM := normSq_add_pos hs
  have hv1 : v = (len v / (Complex.normSq s.1 + Complex.normSq s.2)) • spinorRotation s (1, 0) := by
    rw [div_eq_inv_mul, mul_smul, h1, smul_smul, inv_mul_cancel₀ hM.ne', one_smul]
  have hv2 : spinorRotation s' (1, 0) =
      ((Complex.normSq s'.1 + Complex.normSq s'.2) / len v') • v' := by
    rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hl'.ne', one_smul]
  conv_lhs => rw [hv1, map_smul, spinorRotation_comp, hprod, hv2, smul_smul]
  congr 1
  field_simp

/-- The relative pair of non-zero pairs is not zero. -/
theorem relativePair_ne_zero {v v' : ℝ × ℂ} {s s' : ℂ × ℂ} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (h : IsSpinor v s) (hs : s ≠ 0) (h' : IsSpinor v' s') (hs' : s' ≠ 0) :
    relativePair s s' ≠ 0 := fun h0 => by
  have := spinorRotation_relativePair hv hv' h hs h'
  rw [h0] at this
  have hzero : spinorRotation (0 : ℂ × ℂ) v = 0 := by simp [spinorRotation_apply]
  rw [hzero, eq_comm, smul_eq_zero] at this
  refine this.elim (fun h => ?_) hv'
  exact absurd h (div_pos (mul_pos (len_pos hv) (normSq_add_pos hs'))
    (mul_pos (len_pos hv') (normSq_add_pos hs))).ne'

/-- The relative pairs of continuous families are continuous. -/
theorem continuousOn_relativePair {X : Type*} [TopologicalSpace X] {S : Set X}
    {s s' : X → ℂ × ℂ} (hs : ContinuousOn s S) (hs' : ContinuousOn s' S)
    (h0 : ∀ x ∈ S, s x ≠ 0) : ContinuousOn (fun x => relativePair (s x) (s' x)) S := by
  have hd : ContinuousOn (fun x => (s x).1 * conj (s x).1 + (s x).2 * conj (s x).2) S := by
    fun_prop
  have hne : ∀ x ∈ S, (s x).1 * conj (s x).1 + (s x).2 * conj (s x).2 ≠ 0 := fun x hx =>
    sum_conj_ne_zero (h0 x hx)
  simp only [relativePair]
  fun_prop (disch := assumption)

include he

/-- Rotating a field by a continuous family of non-zero pairs keeps its class. -/
theorem homologous_frameRotation {u u' : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u') {G : M → ℂ × ℂ}
    (hG : Continuous G) (hG0 : ∀ x, G x ≠ 0)
    (h : ∀ x, u' x = frameVector e x (spinorRotation (G x) (frameCoord he x (u x)))) :
    SmoothEulerStructure.Homologous (𝓡 3) u u' := by
  let L : ℂ × ℂ → ℝ × EuclideanSpace ℝ (Fin 3) := fun p =>
    (p.1.re, !₂[p.1.im, p.2.re, p.2.im])
  let R : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ × ℂ := fun p =>
    ((p.1 : ℂ) + (p.2 0 : ℂ) * Complex.I, (p.2 1 : ℂ) + (p.2 2 : ℂ) * Complex.I)
  have hRL : ∀ p, R (L p) = p := fun p => by
    simp [R, L, Complex.re_add_im]
  have hR0 : ∀ p, R p = 0 → p = 0 := fun p hp => by
    have h1 := congrArg (fun a : ℂ × ℂ => a.1.re) hp
    have h2 := congrArg (fun a : ℂ × ℂ => a.1.im) hp
    have h3 := congrArg (fun a : ℂ × ℂ => a.2.re) hp
    have h4 := congrArg (fun a : ℂ × ℂ => a.2.im) hp
    simp [R] at h1 h2 h3 h4
    refine Prod.ext h1 ?_
    ext i
    fin_cases i <;> simp [h2, h3, h4]
  obtain ⟨F, H, hF, hH, hH01, hH0⟩ := exists_homotopy_one_off_finite (G := fun x => L (G x))
    ((show Continuous L by fun_prop).comp hG) fun x h0 => hG0 x (by
      rw [← hRL (G x), h0]; simp [R])
  refine (homologous_of_homotopy_off_finite hu' hu hF
    (H := fun t x => frameVector e x (spinorRotation (R (H t x)) (frameCoord he x (u x))))
    ?_ (fun t ht x hx => ?_) fun x _ => ⟨?_, ?_⟩).symm
  · refine continuousOn_frameVector he continuousOn_snd ?_
    exact (continuousOn_spinorRotation (((show Continuous R by fun_prop).comp hH).continuousOn)).clm_apply
      ((continuous_frameCoord he hu.1).comp continuous_snd).continuousOn
  · refine frameVector_ne_zero he fun h0 => ?_
    exact frameCoord_ne_zero he (hu.2.1 x) (injective_spinorRotation
      (fun h1 => hH0 t ht x hx (hR0 _ h1)) (h0.trans (map_zero _).symm))
  · simp only [(hH01 x).1, hRL]
    exact (h x).symm
  · simp only [(hH01 x).2]
    have : spinorRotation (R (1, 0)) (frameCoord he x (u x)) = frameCoord he x (u x) := by
      simp [R, spinorRotation_apply]
    rw [this, frameVector_frameCoord]

/-- **Equal transition factors, one class.** -/
theorem mk_eq_mk_of_lifts {u u' : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u') {U₁ U₂ : Set M}
    (h₁ : IsClosed U₁) (h₂ : IsClosed U₂) (hU : U₁ ∪ U₂ = univ) {s₁ s₂ s₁' s₂' : M → ℂ × ℂ}
    (hs₁ : ContinuousOn s₁ U₁) (hs₂ : ContinuousOn s₂ U₂) (hs₁' : ContinuousOn s₁' U₁)
    (hs₂' : ContinuousOn s₂' U₂)
    (l₁ : ∀ x ∈ U₁, IsSpinor (frameCoord he x (u x)) (s₁ x) ∧ s₁ x ≠ 0)
    (l₂ : ∀ x ∈ U₂, IsSpinor (frameCoord he x (u x)) (s₂ x) ∧ s₂ x ≠ 0)
    (l₁' : ∀ x ∈ U₁, IsSpinor (frameCoord he x (u' x)) (s₁' x) ∧ s₁' x ≠ 0)
    (l₂' : ∀ x ∈ U₂, IsSpinor (frameCoord he x (u' x)) (s₂' x) ∧ s₂' x ≠ 0)
    (hgl : ∀ x ∈ U₁ ∩ U₂, spinorFactor (s₁ x) (s₂ x) = spinorFactor (s₁' x) (s₂' x)) :
    VectorFieldClass.mk u hu = VectorFieldClass.mk u' hu' := by
  classical
  let n : M → ℝ × ℂ := fun x => frameCoord he x (u x)
  let n' : M → ℝ × ℂ := fun x => frameCoord he x (u' x)
  have hn : ∀ x, n x ≠ 0 := fun x => frameCoord_ne_zero he (hu.2.1 x)
  have hn' : ∀ x, n' x ≠ 0 := fun x => frameCoord_ne_zero he (hu'.2.1 x)
  let G : M → ℂ × ℂ := fun x =>
    if x ∈ U₁ then relativePair (s₁ x) (s₁' x) else relativePair (s₂ x) (s₂' x)
  have hG1 : ∀ x ∈ U₁, G x = relativePair (s₁ x) (s₁' x) := fun x hx => if_pos hx
  have hG2 : ∀ x ∈ U₂, G x = relativePair (s₂ x) (s₂' x) := fun x hx => by
    by_cases hx1 : x ∈ U₁
    · have e2 := eq_spinorFactor (hn x) (l₁ x hx1).1 (l₁ x hx1).2 (l₂ x hx).1
      have e2' := eq_spinorFactor (hn' x) (l₁' x hx1).1 (l₁' x hx1).2 (l₂' x hx).1
      rw [hG1 x hx1, e2, e2', ← hgl x ⟨hx1, hx⟩]
      refine (relativePair_mul fun hμ => (l₂ x hx).2 ?_).symm
      rw [e2, hμ]
      simp
    · exact if_neg hx1
  have hG : Continuous G := by
    rw [← continuousOn_univ, ← hU]
    exact ((continuousOn_relativePair hs₁ hs₁' fun x hx => (l₁ x hx).2).congr hG1).union_of_isClosed
      ((continuousOn_relativePair hs₂ hs₂' fun x hx => (l₂ x hx).2).congr hG2) h₁ h₂
  have hcases : ∀ x, ∃ s s', IsSpinor (n x) s ∧ s ≠ 0 ∧ IsSpinor (n' x) s' ∧ s' ≠ 0 ∧
      G x = relativePair s s' := fun x => by
    rcases (hU.ge (mem_univ x) : x ∈ U₁ ∪ U₂) with hx | hx
    · exact ⟨_, _, (l₁ x hx).1, (l₁ x hx).2, (l₁' x hx).1, (l₁' x hx).2, hG1 x hx⟩
    · exact ⟨_, _, (l₂ x hx).1, (l₂ x hx).2, (l₂' x hx).1, (l₂' x hx).2, hG2 x hx⟩
  have hG0 : ∀ x, G x ≠ 0 := fun x => by
    obtain ⟨s, s', a, b, c, d, hGx⟩ := hcases x
    rw [hGx]
    exact relativePair_ne_zero (hn x) (hn' x) a b c d
  have hbd : ∀ x : M, x ∉ (𝓡 3).boundary M := fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact notMem_empty x hx
  let w : ∀ x : M, TangentSpace (𝓡 3) x := fun x => frameVector e x (spinorRotation (G x) (n x))
  have hwc : ContinuousOn (fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M)) univ :=
    continuousOn_frameVector he continuousOn_id
      ((continuousOn_spinorRotation hG.continuousOn).clm_apply
        (continuous_frameCoord he hu.1).continuousOn)
  have hw : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) w :=
    ⟨continuousOn_univ.1 hwc, fun x => frameVector_ne_zero he fun h0 =>
      hn x (injective_spinorRotation (hG0 x) (h0.trans (map_zero _).symm)),
      fun x hx => absurd hx (hbd x)⟩
  refine Quotient.sound ((homologous_frameRotation he hu hw hG hG0 fun x => rfl).trans ?_)
  -- the rotated field is a positive multiple of the other one
  refine fun x₀ => ⟨fun t x => (1 - t) • w x + t • u' x, ?_, fun t ht x _ => ⟨?_, fun hx =>
    absurd hx (hbd x)⟩, fun x _ => ⟨by simp, by simp⟩⟩
  · exact (continuous_tangent_smul_add_smul (p := fun p : ℝ × M => p.2)
      (σ := fun p : ℝ × M => w p.2) (τ := fun p : ℝ × M => u' p.2)
      (hw.1.comp continuous_snd) (hu'.1.comp continuous_snd)
      (continuous_const.sub continuous_fst) continuous_fst).continuousOn
  · obtain ⟨s, s', a, b, c, d, hGx⟩ := hcases x
    have hk := div_pos (mul_pos (len_pos (hn x)) (normSq_add_pos d))
      (mul_pos (len_pos (hn' x)) (normSq_add_pos b))
    set k := len (n x) * (Complex.normSq s'.1 + Complex.normSq s'.2) /
      (len (n' x) * (Complex.normSq s.1 + Complex.normSq s.2))
    have hwx : w x = k • u' x := by
      simp only [w, hGx, spinorRotation_relativePair (hn x) (hn' x) a b c]
      conv_rhs => rw [← frameVector_frameCoord he x (u' x)]
      show frameVector e x (k • n' x) = k • frameVector e x (n' x)
      simp only [frameVector, Fin.sum_univ_three, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Complex.smul_re, Complex.smul_im, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, smul_add, smul_smul]
    show (1 - t) • w x + t • u' x ≠ 0
    rw [hwx, smul_smul, ← add_smul]
    refine smul_ne_zero ?_ (hu'.2.1 x)
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]; simp [hk.ne']
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hk.le]

end FloerAnalysis.SpinClass
