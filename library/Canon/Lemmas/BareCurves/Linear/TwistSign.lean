/-
The sign of a curve for a twisted rotation.
-/
import Canon.Lemmas.BareCurves.Linear.OuterFramings
import Canon.Lemmas.BareCurves.Linear.PathSigns
import Canon.Lemmas.BareCurves.Linear.TwistOperators
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.FramingIndex
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.VaryingSecond
import Canon.Lemmas.InstantonFloer.ComplexAppend
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.KTheory.FredholmIndex

/-!
# The sign of a curve for a twisted rotation

The operators for a rotation of the normal planes and for its twist at a point are joined by a path
of operators.  Two unknowns and two equations at the point make a framing that is complex for the
first rotation at the beginning of the path, and, up to a reversed equation, complex for the twisted
rotation at its end.

## Main result

* `BareCurves.PointTwist.hasRotationSign_turned`: **the twisted rotation gives the other sign**.
-/

open Manifold Set SkeinCount SingularInstanton FloerAnalysis.Orientation Topology
open scoped ContDiff ComplexConjugate

noncomputable section

/-- The extended equation of two borders side by side. -/
private theorem exists_of_extend_append {U T : Type*} [AddCommGroup T]
    [Module ℝ T] {D : U → T} {b b' : Border U T} {w : U} {p : Fin (b.append b').m → ℝ}
    (h : Border.extend D (b.append b').ψ (b.append b').Q (b.append b').M (w, p) = 0) :
    ∃ (q : Fin b.m → ℝ) (q' : Fin b'.m → ℝ), (q = 0 → q' = 0 → p = 0) ∧
      D w + ∑ j, q j • b.ψ j + ∑ j, q' j • b'.ψ j = 0 ∧ b.Q w + b.M.mulVec q = 0 ∧
        b'.Q w + b'.M.mulVec q' = 0 := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨m', n', ψ', Q', N'⟩ := b'
  change Fin (m + m') → ℝ at p
  obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h
  have h3 (k : Fin (n + n')) : Fin.append (Q w) (Q' w) k + ∑ j : Fin (m + m'), (Fin.addCases
      (fun i => Fin.addCases (N i) 0 j) (fun i => Fin.addCases 0 (N' i) j) k : ℝ) * p j = 0 :=
    congrFun h2 k
  refine ⟨fun j => p (Fin.castAdd m' j), fun j => p (Fin.natAdd m j), fun h3 h4 => funext fun j =>
    Fin.addCases (fun j => congrFun h3 j) (fun j => congrFun h4 j) j, ?_, funext fun i => ?_,
      funext fun i => ?_⟩
  · have h4 : D w + ∑ j : Fin (m + m'), p j • Fin.append ψ ψ' j = 0 := h1
    rw [Fin.sum_univ_add, ← add_assoc] at h4
    simp only [Fin.append_left, Fin.append_right] at h4
    exact h4
  · have h4 := h3 (Fin.castAdd n' i)
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.addCases_left, Fin.addCases_right,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h4
    exact h4
  · have h4 := h3 (Fin.natAdd n i)
    simp only [Fin.sum_univ_add, Fin.append_right, Fin.addCases_left, Fin.addCases_right,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h4
    exact h4

/-- The real form of one complex unknown and one complex equation. -/
private theorem ofComplex_one {U T : Type*} (JT : T → T) (φ : T) (f : U → ℂ) (z : ℂ) :
    Border.ofComplex JT 1 1 (fun _ => φ) (fun w _ => f w) (Matrix.of fun _ _ => z) =
      (⟨2, 2, ![φ, JT φ], fun w => ![(f w).re, (f w).im], !![z.re, -z.im; z.im, z.re]⟩ :
        Border U T) := by
  refine Border.mk_eq_mk rfl rfl (fun j => ?_) (fun w i => ?_) fun i j => ?_
  · change Fin 2 at j
    fin_cases j <;> rfl
  · change Fin 2 at i
    fin_cases i <;> rfl
  · change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> rfl

/-- An equation of the last part of a border is reversed. -/
private theorem transportSign_negRow {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : ℝ → U → T}
    (hD : IsLinearMap ℝ fun u : U0 => D 1 u) (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0)
    {f g b : Border U T} {s : ℤ} (h : TransportSign D (U0 : Set U) T0 Q0 f (g.append b) s)
    (i : Fin b.n) : TransportSign D (U0 : Set U) T0 Q0 f (g.append (b.negRow i)) (-s) := by
  rw [Border.append_negRow]
  exact h.negRow_right hD hQ _

namespace BareCurves.PointTwist

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E} (T : PointTwist J u I)

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- **Solutions of the equations of the path** give solutions of the first equation that are equal
to them off the neighbourhood of the point. -/
theorem exists_solution (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hne : ∃ᶠ p in 𝓝 T.point, p ≠ T.point)
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : ∀ w, IsSmoothAlong u w → (∀ p, I p (I p (w p)) = -w p) →
      ∀ p ∈ T.part, ∀ v, bundleOperator J u (fun p => -(I p).comp (I p)) A w p v =
        pairMap J u T.frame p (dbar (fun q => T.coeff q (w q)) p v))
    {w : S → E} (hw : w ∈ normalSections u i I) {t : ℝ} {c : ℂ}
    {h : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hh : ∀ p ∈ T.part, h p = 0)
    (h1 : ∀ p, bundleOperator J u (fun p => -(I p).comp (I p)) (A - T.term t) w p +
      T.spread (T.source t (t * c) 0) p + h p = 0)
    (h2 : (2 - t ^ 2) * T.coeff T.point (w T.point) 1 = (1 - t ^ 2) * c) :
    ∃ w' ∈ normalSections u i I, (∀ p ∉ T.part, w' p = w p) ∧
      (∀ p, bundleOperator J u (fun p => -(I p).comp (I p)) A w' p + h p = 0) ∧
        (w' = 0 → w = 0 ∧ c = 0) := by
  let x (p : S) : Fin 2 → ℂ := T.coeff p (w p)
  have hx : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ x := T.contMDiff_coeff w hw.1
  have h3 (p) : bundleOperator J u (fun p => -(I p).comp (I p)) (A - T.term t) w p =
      bundleOperator J u (fun p => -(I p).comp (I p)) A w p - T.term t p (w p) :=
    (add_sub_assoc _ _ _).symm
  have h4 (p) (hp : p ∈ T.part) (v) :
      dbar x p v = T.form p v • T.source t (-(t * c)) (x p) p := by
    have h5 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => T.coeff p (L v)) (h1 p)
    have h6 : T.coeff p (pairMap J u T.frame p (dbar x p v) -
        pairMap J u T.frame p (T.form p v • T.source t 0 (x p) p) +
          pairMap J u T.frame p (T.form p v • T.source t (t * c) 0 p)) = 0 := by
      rw [h3, hh p hp, add_zero, add_apply, sub_apply, hA w hw.1 hw.2.1 p hp] at h5
      exact h5.trans (map_zero _)
    rw [← map_sub, ← map_add, T.coeff_pairMap p hp] at h6
    have h7 : T.source t (-(t * c)) (x p) p = T.source t 0 (x p) p - T.source t (t * c) 0 p := by
      funext k
      fin_cases k <;> simp [source] <;> ring
    rw [h7, smul_sub]
    linear_combination (norm := module) h6
  obtain ⟨y, hy, hy0, hxy, hxy0⟩ := T.exists_correction hx h4 (by linear_combination t * h2)
  have hoff (p) (hp : p ∉ T.part) : y p = 0 := hy0 p fun h => hp (T.tsupport_cut h)
  let w' (p : S) : E := w p + pairMap J u T.frame p (y p)
  have hws : IsSmoothAlong u w' := contMDiff_field_add hw.1 (contMDiff_field_of_apply
    (isSmoothAlong_pairMap hu T.isSmoothAlong_frame) contMDiff_id hy)
  have hwn (p) : I p (I p (w' p)) = -w' p := by
    rw [map_add, map_add, hw.2.1, T.normal_pairMap hu hI, neg_add]
  have hwc : (fun p => T.coeff p (w' p)) = x + y := funext fun p => by
    by_cases hp : p ∈ T.part
    · rw [map_add, T.coeff_pairMap p hp]
      rfl
    · simp [w', x, hoff p hp]
  have hw' (p) (hp : p ∉ T.part) : w' p = w p := by
    simp [w', hoff p hp]
  refine ⟨w', ⟨hws, hwn, fun p hp => ?_⟩, hw', fun p => ?_, fun h5 => ?_⟩
  · rw [hw' p fun h => ((𝓡∂ 2).disjoint_interior_boundary (M := S)).le_bot ⟨T.part_subset h, hp⟩]
    exact hw.2.2 p hp
  · by_cases hp : p ∈ T.part
    · ext v
      rw [hh p hp, add_zero, hA w' hws hwn p hp, hwc, hxy p hp, map_zero]
      rfl
    · have hp' : p ∉ tsupport T.cut := fun h => hp (T.tsupport_cut h)
      have h5 : w' =ᶠ[𝓝 p] w := by
        filter_upwards [(isClosed_tsupport T.cut).isOpen_compl.mem_nhds hp'] with q hq
        simp [w', hy0 q hq]
      have h6 := h1 p
      rw [h3, T.spread_eq_zero _ hp', add_zero] at h6
      rw [bundleOperator_congr h5, ← h6, show T.term t p (w p) = 0 from T.spread_eq_zero _ hp',
        sub_zero]
  · obtain ⟨h6, h7⟩ := hxy0 fun p _ => (congrFun hwc p).symm.trans (by
      rw [h5, Pi.zero_apply, map_zero])
    have h8 (p) (hp : p ≠ T.point) : w p = 0 := by
      by_cases hpp : p ∈ T.part
      · have h9 : T.coeff p (w p) = 0 := h7 p hpp hp
        rw [← neg_eq_zero, ← hw.2.1, ← neg_eq_zero, ← T.pairMap_coeff p hpp, h9, map_zero]
      · rw [← hw' p hpp, h5, Pi.zero_apply]
    have h9 : w = 0 := funext fun p => by
      by_cases hp : p = T.point
      · exact eq_zero_of_frequently_eq_zero (hw.1 p) (hp ▸ hne.mono h8)
      · exact h8 p hp
    refine ⟨h9, ?_⟩
    rw [h9, Pi.zero_apply, map_zero, Pi.zero_apply, mul_zero] at h2
    linear_combination -h2 - t * h6

/-- The two unknowns and equations that are added near the point. -/
private def extra (t : ℝ) : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
  ⟨2, 2, fun j => T.spread (T.source t (t * ![1, -Complex.I] j) 0),
    fun w => ![(2 - t ^ 2) * (T.coeff T.point (w T.point) 1).re,
      -((2 - t ^ 2) * (T.coeff T.point (w T.point) 1).im)],
    !![-(1 - t ^ 2), 0; 0, -(1 - t ^ 2)]⟩

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S] in
/-- The added unknowns and equations in complex terms. -/
private theorem exists_of_extra {t : ℝ} {w : S → E} {q : Fin 2 → ℝ}
    (h : (T.extra t).Q w + (T.extra t).M.mulVec q = 0) :
    ∃ c : ℂ, (c = 0 → q = 0) ∧ ∑ j, q j • (T.extra t).ψ j = T.spread (T.source t (t * c) 0) ∧
      (2 - t ^ 2) * T.coeff T.point (w T.point) 1 = (1 - t ^ 2) * c := by
  refine ⟨⟨q 0, -q 1⟩, fun h => funext (Fin.forall_fin_two.2
    ⟨congrArg Complex.re h, neg_eq_zero.1 (congrArg Complex.im h)⟩), ?_, ?_⟩
  · refine (Fin.sum_univ_two fun j : Fin 2 => q j • (T.extra t).ψ j).trans ?_
    have h1 (p) : T.source t (t * (⟨q 0, -q 1⟩ : ℂ)) 0 p =
        q 0 • T.source t (t * 1) 0 p + q 1 • T.source t (t * -Complex.I) 0 p := by
      have h2 : (⟨q 0, -q 1⟩ : ℂ) = q 0 - q 1 * Complex.I := Complex.ext (by simp) (by simp)
      rw [h2]
      funext k
      fin_cases k <;> simp [source] <;> ring
    refine funext fun p => ContinuousLinearMap.ext fun v => ?_
    change q 0 • pairMap J u T.frame p (T.form p v • T.source t (t * 1) 0 p) +
      q 1 • pairMap J u T.frame p (T.form p v • T.source t (t * -Complex.I) 0 p) =
        pairMap J u T.frame p (T.form p v • T.source t (t * (⟨q 0, -q 1⟩ : ℂ)) 0 p)
    rw [← map_smul, ← map_smul, ← map_add, h1]
    congr 1
    simp only [smul_add, smul_comm (T.form p v)]
  · set a := T.coeff T.point (w T.point) 1
    have h1 : (2 - t ^ 2) * a.re + ∑ j : Fin 2, ![-(1 - t ^ 2), 0] j * q j = 0 :=
      congrFun h (0 : Fin 2)
    have h2 : -((2 - t ^ 2) * a.im) + ∑ j : Fin 2, ![0, -(1 - t ^ 2)] j * q j = 0 :=
      congrFun h (1 : Fin 2)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have h3 : (2 - (t : ℂ) ^ 2) = (2 - t ^ 2 : ℝ) := by push_cast; rfl
    have h4 : (1 - (t : ℂ) ^ 2) = (1 - t ^ 2 : ℝ) := by push_cast; rfl
    rw [h3, h4]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      linear_combination h1
    · rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      linear_combination -h2

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S] in
/-- The added equations are multiples of fixed functions at the point. -/
private theorem exists_extra_Q : ∃ a : Fin 2 → E →L[ℝ] ℝ, ∀ t w (j : Fin 2),
    (T.extra t).Q w j = (2 - t ^ 2) * a j (w T.point) := by
  refine ⟨![Complex.reCLM.comp ((ContinuousLinearMap.proj 1).comp (T.coeff T.point)),
    -Complex.imCLM.comp ((ContinuousLinearMap.proj 1).comp (T.coeff T.point))], fun t w j => ?_⟩
  fin_cases j
  · rfl
  · exact (mul_neg _ _).symm

omit [CompactSpace S] in
/-- The added unknowns are forms with values in the normal bundle. -/
private theorem extra_mem (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I) (t : ℝ)
    (j : Fin 2) : (T.extra t).ψ j ∈ bundleForms J u fun p => -(I p).comp (I p) :=
  T.spread_mem hu hI.1 (T.contMDiff_source t _ contMDiff_const)

omit [CompactSpace S] in
/-- The added unknowns depend continuously on the parameter. -/
private theorem continuous_extra (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I)
    (j : Fin 2) : Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, (T.extra q.1).ψ j q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  T.continuous_spread hu hI.1 (y := fun t => T.source t (t * ![1, -Complex.I] j) 0)
    (fun t => T.contMDiff_source t _ contMDiff_const)
    (T.continuous_source (t := fun t => t) (β := fun t : ℝ => t * ![1, -Complex.I] j)
      (x := fun _ => 0) continuous_id (Complex.continuous_ofReal.mul continuous_const)
        continuous_const)

/-- **Framings of the path.**  A framing of the first operator by forms that vanish in the
neighbourhood gives one of each operator of the path. -/
private theorem isFraming_append_extra (hu : IsBorderedCurve J i u)
    (hI : IsBoundaryRotation J i u I) (hne : ∃ᶠ p in 𝓝 T.point, p ≠ T.point)
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u fun p => -(I p).comp (I p))
    (hAw : ∀ w, IsSmoothAlong u w → (∀ p, I p (I p (w p)) = -w p) →
      ∀ p ∈ T.part, ∀ v, bundleOperator J u (fun p => -(I p).comp (I p)) A w p v =
        pairMap J u T.frame p (dbar (fun q => T.coeff q (w q)) p v))
    {g : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hg : g.IsFraming (bundleOperator J u (fun p => -(I p).comp (I p)) A) (normalSections u i I)
      (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E))
    (hgψ : ∀ j, ∀ p ∈ T.part, g.ψ j p = 0)
    (hgQ : ∀ w w' : S → E, (∀ p ∉ T.part, w p = w' p) → g.Q w = g.Q w') (t : ℝ) :
    (g.append (T.extra t)).IsFraming
      (bundleOperator J u (fun p => -(I p).comp (I p)) (A - T.term t)) (normalSections u i I)
        (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E) := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI.1
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT0, hR, hcont, -⟩ :=
    exists_bundleRealisation hu hπ
  replace hU : (U0 : Set _) = normalSections u i I := hU.trans hsec.symm
  have hU' (w) : w ∈ U0 ↔ w ∈ normalSections u i I := Set.ext_iff.1 hU w
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT0 f
  obtain ⟨a, ha⟩ := T.exists_extra_Q
  have hψ (j) := (hT' _).2 (T.extra_mem hu hI t j)
  rw [← hU, ← hT0] at hg ⊢
  -- the index
  let C (t : ℝ) : bundlePotentials J u fun p => -(I p).comp (I p) :=
    ⟨A - T.term t, fun w hw => (hT' _).1 (T0.sub_mem ((hT' _).2 (hA w hw))
      ((hT' _).2 (T.term_mem hu hI.1 t w hw)))⟩
  have hC : Continuous fun t => L (C t) := hcont C fun w hw =>
    (continuous_field_add ((hA w hw).1.continuous.comp continuous_snd) (continuous_field_smul
      (r := fun _ => -1) continuous_const (T.continuous_term hu hI.1 hw))).congr fun q => congrArg _
        ((congrArg (_ + ·) (neg_one_smul ℝ _)).trans (sub_eq_add_neg _ _).symm)
  have hC0 : (C 0).1 = A := by
    change A - T.term 0 = A
    rw [T.term_zero, sub_zero]
  have h0 : IsLocallyConstant fun t => (L (C t)).toLinearMap.index :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      hC.continuousAt.eventually (KTheory.eventually_index_eq (hR (C t)).2)
  have h1 : (L (C t)).toLinearMap.index = (g.n : ℤ) - g.m := by
    rw [h0.apply_eq_of_preconnectedSpace t 0]
    refine R.index_eq_of_isFraming (hR (C 0)).1 (hR _).2 ?_
    rwa [hC0]
  refine R.isFraming_of_injective (hR (C t)).1 (hR _).2 (fun j => ?_) (fun j => ?_) ?_
    fun w hw q hq => ?_
  · change Fin (g.m + 2) at j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact (congrArg (· ∈ T0) (Fin.append_left g.ψ (T.extra t).ψ j)).mpr (hg.1 j)
    · exact (congrArg (· ∈ T0) (Fin.append_right g.ψ (T.extra t).ψ j)).mpr (hψ j)
  · change Fin (g.n + 2) at j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact (congrArg (· ∈ pointForms S E) (funext fun w =>
        Fin.append_left (g.Q w) ((T.extra t).Q w) j)).mpr (hg.2.1 j)
    · exact (congrArg (· ∈ pointForms S E) (funext fun w =>
        (Fin.append_right (g.Q w) ((T.extra t).Q w) j).trans (ha t w j))).mpr
          ⟨T.point, (2 - t ^ 2) • a j, rfl⟩
  · rw [h1]
    change (g.n : ℤ) - g.m + ((g.m + 2 : ℕ) : ℤ) = (g.n + 2 : ℕ)
    push_cast
    ring
  · obtain ⟨y, y', hy, h2, h3, h4⟩ := exists_of_extend_append hq
    obtain ⟨c, hc, h5, h6⟩ := T.exists_of_extra h4
    have h7 (p) (hp : p ∈ T.part) : (∑ j, y j • g.ψ j) p = 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ => by rw [Pi.smul_apply, hgψ j p hp, smul_zero]
    obtain ⟨w', hw', hww', h8, h9⟩ := T.exists_solution hu hI.1 hne hAw ((hU' w).1 hw) h7
      (fun p => by
        rw [← h5, add_right_comm]
        exact congrFun h2 p) h6
    have h10 := (hg.2.2.2.2 0 T0.zero_mem 0).unique (y₁ := (w', y)) (y₂ := 0)
      ⟨(hU' w').2 hw', Prod.ext (funext h8) ?_⟩ ⟨U0.zero_mem, ?_⟩
    · obtain ⟨h11, h12⟩ := Prod.mk_eq_zero.1 h10
      obtain ⟨h13, h14⟩ := h9 h11
      exact ⟨h13, hy h12 (hc h14)⟩
    · exact (congrArg (· + g.M.mulVec y) (hgQ w' w hww')).trans h3
    · have h11 : bundleOperator J u (fun p => -(I p).comp (I p)) A 0 = 0 :=
        (hR ⟨A, hA⟩).1.isLinearMap.map_zero
      refine Prod.ext ?_ ?_
      · change bundleOperator J u (fun p => -(I p).comp (I p)) A 0 + ∑ j, (0 : ℝ) • g.ψ j = 0
        rw [h11, zero_add]
        exact Finset.sum_eq_zero fun j _ => zero_smul _ _
      · change g.Q 0 + g.M.mulVec 0 = 0
        rw [hg.Q_zero U0.zero_mem, Matrix.mulVec_zero, add_zero]

/-- **The sign of the path** is one. -/
private theorem transportSign_extra (hu : IsBorderedCurve J i u)
    (hI : IsBoundaryRotation J i u I) (hne : ∃ᶠ p in 𝓝 T.point, p ≠ T.point)
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u fun p => -(I p).comp (I p))
    (hAw : ∀ w, IsSmoothAlong u w → (∀ p, I p (I p (w p)) = -w p) →
      ∀ p ∈ T.part, ∀ v, bundleOperator J u (fun p => -(I p).comp (I p)) A w p v =
        pairMap J u T.frame p (dbar (fun q => T.coeff q (w q)) p v))
    {g : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hg : g.IsFraming (bundleOperator J u (fun p => -(I p).comp (I p)) A) (normalSections u i I)
      (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E))
    (hgψ : ∀ j, ∀ p ∈ T.part, g.ψ j p = 0)
    (hgQ : ∀ w w' : S → E, (∀ p ∉ T.part, w p = w' p) → g.Q w = g.Q w') :
    TransportSign (fun t => bundleOperator J u (fun p => -(I p).comp (I p)) (A - T.term t))
      (normalSections u i I) (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)
        (g.append (T.extra 0)) (g.append (T.extra 1)) 1 := by
  have hfr := T.isFraming_append_extra hu hI hne hA hAw hg hgψ hgQ
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI.1
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT0, hR, hcont, -, htgt, -⟩ :=
    exists_bundleRealisation hu hπ
  replace hU : (U0 : Set _) = normalSections u i I := hU.trans hsec.symm
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT0 f
  obtain ⟨a, ha⟩ := T.exists_extra_Q
  have hψ (t) (j) := (hT' _).2 (T.extra_mem hu hI t j)
  rw [← hU, ← hT0] at hg ⊢
  simp only [← hU, ← hT0] at hfr
  let C (t : ℝ) : bundlePotentials J u fun p => -(I p).comp (I p) :=
    ⟨A - T.term t, fun w hw => (hT' _).1 (T0.sub_mem ((hT' _).2 (hA w hw))
      ((hT' _).2 (T.term_mem hu hI.1 t w hw)))⟩
  have hC : Continuous fun t => L (C t) := hcont C fun w hw =>
    (continuous_field_add ((hA w hw).1.continuous.comp continuous_snd) (continuous_field_smul
      (r := fun _ => -1) continuous_const (T.continuous_term hu hI.1 hw))).congr fun q => congrArg _
        ((congrArg (_ + ·) (neg_one_smul ℝ _)).trans (sub_eq_add_neg _ _).symm)
  choose ℓ hℓ using fun j => R.exists_form (fun w : S → E => a j (w T.point)) ⟨T.point, a j, rfl⟩
  refine R.transportSign_append (D := fun t => bundleOperator J u _ (C t).1) (L := fun t => L (C t))
    (fun t => (hR _).1) (fun t => (hR _).2) hC hg.1 hg.2.1 (ψ := fun t => (T.extra t).ψ)
    (Q := fun t => (T.extra t).Q) (M := fun t => (T.extra t).M) hψ (fun j => htgt _ ?_)
    (ℓ := fun t j => (2 - t ^ 2) • ℓ j) (fun t j w => ?_) (fun j => ?_) (fun i j => ?_)
    fun t _ => hfr t
  · exact T.continuous_extra hu hI j
  · exact (ha t w j).trans (congrArg ((2 - t ^ 2) * ·) (hℓ j w))
  · exact (by fun_prop : Continuous fun t : ℝ => 2 - t ^ 2).smul continuous_const
  · have h : Continuous fun t : ℝ => -(1 - t ^ 2) := by fun_prop
    fin_cases i <;> fin_cases j
    exacts [h, continuous_const, continuous_const, h]

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S] in
/-- At the beginning the added unknowns and equations are complex for the rotation. -/
private theorem extra_zero : T.extra 0 = Border.ofComplex (fun h p => (I p).comp (h p)) 1 1
    (fun _ => 0) (fun w _ => 2 * conj (T.coeff T.point (w T.point) 1))
      (Matrix.of fun _ _ => -1) := by
  rw [ofComplex_one]
  refine Border.mk_eq_mk rfl rfl (fun j => ?_) (fun w k => ?_) fun k j => ?_
  · have h (b : ℂ) : T.spread (T.source 0 ((0 : ℝ) * b) 0) = 0 := by
      funext p
      ext v
      have h1 : T.source 0 ((0 : ℝ) * b) 0 p = 0 := by
        funext k
        fin_cases k <;> simp [source]
      change pairMap J u T.frame p (T.form p v • T.source 0 ((0 : ℝ) * b) 0 p) = 0
      rw [h1, smul_zero, map_zero]
    rw [h]
    fin_cases j
    · rfl
    · exact funext fun p => (ContinuousLinearMap.comp_zero _).symm
  · fin_cases k <;> simp
  · fin_cases k <;> fin_cases j <;> simp

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- At the end they are complex for the twisted rotation, up to a sign. -/
private theorem extra_one (hI : IsNormalRotation J u I) :
    (T.extra 1).negRow (1 : Fin 2) = Border.ofComplex (fun h p => (T.turned p).comp (h p)) 1 1
      (fun _ => T.spread (T.source 1 1 0)) (fun w _ => T.coeff T.point (w T.point) 1)
        (Matrix.of fun _ _ => 0) := by
  rw [ofComplex_one]
  refine Border.mk_eq_mk rfl rfl (fun j => ?_) (fun w k => ?_) fun k j => ?_
  · have h1 (j : Fin 2) : (T.extra 1).ψ j = T.spread (T.source 1 (![1, -Complex.I] j) 0) := by
      change T.spread (T.source 1 ((1 : ℝ) * ![1, -Complex.I] j) 0) = _
      rw [Complex.ofReal_one, one_mul]
    refine (h1 j).trans ?_
    fin_cases j
    · rfl
    · funext p
      change T.spread (T.source 1 (-Complex.I) 0) p =
        (T.turned p).comp (T.spread (T.source 1 1 0) p)
      by_cases hp : p ∈ tsupport T.cut
      · have hp := T.tsupport_cut hp
        ext v
        rw [ContinuousLinearMap.comp_apply, T.turned_of_mem hI hp]
        change pairMap J u T.frame p (T.form p v • T.source 1 (-Complex.I) 0 p) =
          pairMap J u T.frame p (T.turnCoeff (T.coeff p (pairMap J u T.frame p
            (T.form p v • T.source 1 1 0 p))) p)
        rw [T.coeff_pairMap p hp]
        congr 1
        have h2 := T.coord_mul_inv hp
        funext k
        fin_cases k
        · simp [source, turnCoeff]
          linear_combination 2 * Complex.I * T.form p v * T.cut p * (1 + T.cut p) * h2
        · simp [source, turnCoeff]
          ring
      · rw [T.spread_eq_zero _ hp, T.spread_eq_zero _ hp, ContinuousLinearMap.comp_zero]
  · have h1 (x y : ℝ) (k : Fin 2) : Function.update ![(2 - 1 ^ 2) * x, -((2 - 1 ^ 2) * y)] 1
        (-![(2 - 1 ^ 2) * x, -((2 - 1 ^ 2) * y)] 1) k = ![x, y] k := by
      fin_cases k <;> norm_num
    exact h1 _ _ k
  · have h1 (k j : Fin 2) : Matrix.updateRow !![-(1 - 1 ^ 2), 0; 0, -(1 - 1 ^ 2)] 1
        (-(!![-(1 - 1 ^ 2), 0; 0, -(1 - 1 ^ 2)] : Matrix (Fin 2) (Fin 2) ℝ) 1) k j =
          (!![(0 : ℂ).re, -(0 : ℂ).im; (0 : ℂ).im, (0 : ℂ).re] : Matrix (Fin 2) (Fin 2) ℝ) k j := by
      fin_cases k <;> fin_cases j <;> simp [Matrix.updateRow_apply]
    exact h1 k j

omit [CompactSpace S] in
/-- The operators of the whole path. -/
private theorem path_mem (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u fun p => -(I p).comp (I p)) (r s : ℝ) :
    r • A - T.term s ∈ bundlePotentials J u fun p => -(I p).comp (I p) :=
  fun w hw => (formSpace hu _).sub_mem (x := fun p => r • A p (w p))
    ((formSpace hu _).smul_mem r (hA w hw)) (T.term_mem hu hI s w hw)

omit [CompactSpace S] in
/-- The operators of the whole path depend continuously on the parameter. -/
private theorem continuous_path (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u fun p => -(I p).comp (I p)) {r s : ℝ → ℝ} (hr : Continuous r)
    (hs : Continuous s) {w : S → E} (hw : IsSmoothAlong u w) :
    Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, (r q.1 • A - T.term (s q.1)) q.2.1 (w q.2.1) q.2.2⟩ :
        TangentBundle 𝓘(ℝ, E) X) := by
  have h := (T.continuous_term hu hI hw).comp
    (f := fun q : ℝ × TangentBundle (𝓡∂ 2) S => (s q.1, q.2)) (by fun_prop)
  refine (continuous_field_add (continuous_field_smul (r := fun q => r q.1) (by fun_prop)
    ((hA w hw).1.continuous.comp continuous_snd)) (continuous_field_smul (r := fun _ => -1)
      continuous_const h)).congr fun q => congrArg _ ?_
  exact (congrArg (_ + ·) (neg_one_smul ℝ _)).trans (sub_eq_add_neg _ _).symm

/-- **The sign of the whole path.** -/
private theorem transportSign_path (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I)
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u fun p => -(I p).comp (I p))
    (hcomm : ∀ w ∈ normalSections u i I, ∀ p,
      bundleOperator J u (fun p => -(I p).comp (I p)) A (fun q => I q (w q)) p =
        (I p).comp (bundleOperator J u (fun p => -(I p).comp (I p)) A w p))
    {g h : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hg : g.IsComplexFraming (bundleOperator J u (fun p => -(I p).comp (I p)) A)
      (fun w p => I p (w p)) (fun h p => (I p).comp (h p)) (normalSections u i I)
      (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)) {σ : ℤˣ}
    (hσ : HasRotationSign J i u I σ)
    (hgh : TransportSign (fun t => bundleOperator J u (fun p => -(I p).comp (I p)) (A - T.term t))
      (normalSections u i I) (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E) g h 1) :
    TransportSign (fun t => bundleOperator J u (fun p => -(I p).comp (I p))
        (min (2 * t) 1 • A - T.term (max 0 (2 * t - 1))))
      (normalSections u i I) (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)
        noBorder h σ := by
  have h0 : A - T.term 0 = A := by rw [T.term_zero, sub_zero]
  have hone : (1 : ℝ) • A = A := funext fun p => one_smul ℝ (A p)
  have hzero : (0 : ℝ) • A - T.term 0 = 0 := by
    rw [T.term_zero, sub_zero]
    exact funext fun p => zero_smul ℝ (A p)
  have h1 := hσ.transportSign_path hu hI (A := fun t => t • A - T.term 0)
    (fun t => T.path_mem hu hI.1 hA t 0)
    (fun w hw => T.continuous_path hu hI.1 hA continuous_id continuous_const hw) hzero
    (by rwa [hone, h0]) (by rwa [hone, h0])
  obtain ⟨-, -, -, -, -, -, -, hg⟩ := hg
  obtain ⟨⟨U0, hU, hlin⟩, T0, hT⟩ := h1.1 1 (right_mem_Icc.2 zero_le_one)
  rw [← hU, ← hT] at h1 hgh hg ⊢
  have h2 := h1.trans hlin (by rw [hone]) (by rwa [hone, h0]) hgh
  rw [mul_one] at h2
  refine transportSign_congr (fun t ht w _ => ?_) h2
  split_ifs with h3
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), hone]

/-- The whole path ends with an operator that commutes with the twisted rotation. -/
private theorem hasRotationSign_of_path (hu : IsBorderedCurve J i u)
    (hI : IsBoundaryRotation J i u I) {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u fun p => -(I p).comp (I p))
    (hAw : ∀ w, IsSmoothAlong u w → (∀ p, I p (I p (w p)) = -w p) →
      (∀ p, bundleOperator J u (fun p => -(I p).comp (I p)) A (fun q => I q (w q)) p =
        (I p).comp (bundleOperator J u (fun p => -(I p).comp (I p)) A w p)) ∧
      ∀ p ∈ T.part, ∀ v, bundleOperator J u (fun p => -(I p).comp (I p)) A w p v =
        pairMap J u T.frame p (dbar (fun q => T.coeff q (w q)) p v))
    {k l : ℕ} {ψ : Fin k → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {Q : (S → E) → Fin l → ℂ}
    {N : Matrix (Fin l) (Fin k) ℂ}
    (hQ : ∀ w ∈ normalSections u i I, ∀ j, Q (fun p => T.turned p (w p)) j = Complex.I * Q w j)
    {σ : ℤˣ} (h : TransportSign (fun t => bundleOperator J u (fun p => -(I p).comp (I p))
        (min (2 * t) 1 • A - T.term (max 0 (2 * t - 1))))
      (normalSections u i I) (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E)
        noBorder (Border.ofComplex (fun h p => (T.turned p).comp (h p)) k l ψ Q N) σ) :
    HasRotationSign J i u T.turned σ := by
  obtain ⟨hsec, hI'⟩ := T.isBoundaryRotation_turned hu hI
  have hsq : (fun p => -(I p).comp (I p)) = fun p => -(T.turned p).comp (T.turned p) :=
    funext fun p => ContinuousLinearMap.ext fun v => congrArg _ (T.turned_turned hI.1 p v).symm
  have hzero : min (2 * 0 : ℝ) 1 • A - T.term (max 0 (2 * 0 - 1)) = 0 := by
    rw [mul_zero, min_eq_left zero_le_one, max_eq_left (by norm_num), T.term_zero, sub_zero]
    exact funext fun p => zero_smul ℝ (A p)
  have hone : min (2 * 1 : ℝ) 1 • A - T.term (max 0 (2 * 1 - 1)) = A - T.term 1 := by
    rw [min_eq_right (by norm_num), max_eq_right (by norm_num),
      show (2 * 1 - 1 : ℝ) = 1 by norm_num]
    exact congrArg (· - T.term 1) (funext fun p => one_smul ℝ (A p))
  have hc := fun w (hw : w ∈ normalSections u i I) =>
    T.bundleOperator_turned hu hI.1 hAw hw.1 hw.2.1
  have hm := fun t : ℝ => T.path_mem hu hI.1 hA (min (2 * t) 1) (max 0 (2 * t - 1))
  rw [← hsec] at h hc hQ
  rw [hsq] at h
  simp only [hsq] at hc hm
  exact hasRotationSign_of_transportSign hu hI'
    (A := fun t => min (2 * t) 1 • A - T.term (max 0 (2 * t - 1))) hm
    (fun w hw => T.continuous_path hu hI.1 hA (r := fun t => min (2 * t) 1)
      (s := fun t => max 0 (2 * t - 1)) (by fun_prop) (by fun_prop) hw) hzero
    (by rwa [hone]) ⟨k, l, ψ, Q, N, rfl, hQ, (h.isFraming σ.ne_zero).2⟩ h

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- On forms that vanish in the neighbourhood both rotations are equal. -/
private theorem ofComplex_turned {k l : ℕ} {ψ : Fin k → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hψ : ∀ j, ∀ p ∈ T.part, ψ j p = 0) (Q : (S → E) → Fin l → ℂ) (N : Matrix (Fin l) (Fin k) ℂ) :
    Border.ofComplex (fun h p => (I p).comp (h p)) k l ψ Q N =
      Border.ofComplex (fun h p => (T.turned p).comp (h p)) k l ψ Q N := by
  have h (j) : (fun p => (I p).comp (ψ j p)) = fun p => (T.turned p).comp (ψ j p) := by
    funext p
    by_cases hp : p ∈ tsupport T.cut
    · rw [hψ j p (T.tsupport_cut hp), ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
    · rw [T.turned_of_notMem hp]
  exact Border.mk_eq_mk rfl rfl (fun j => if_congr Iff.rfl rfl (h _)) (fun _ _ => rfl)
    fun _ _ => rfl

/-- **The twisted rotation gives the other sign.** -/
theorem hasRotationSign_turned (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I)
    (hne : ∃ᶠ p in 𝓝 T.point, p ≠ T.point)
    (hT : ∀ p, (connectedComponent p ∩ (closure T.part)ᶜ).Nonempty) {σ : ℤˣ}
    (hσ : HasRotationSign J i u I σ) : HasRotationSign J i u T.turned (-σ : ℤˣ) := by
  obtain ⟨A, hA, hAw⟩ := T.exists_flat hu hI.1
  have hcomm (w) (hw : w ∈ normalSections u i I) := (hAw w hw.1 hw.2.1).1
  obtain ⟨k, l, ψ, Q, N, hψ, hQ, hQI, hg⟩ := exists_ofComplex_isFraming hu hI hA hcomm hT
  have h1 := T.transportSign_extra hu hI hne hA (fun w hs hn => (hAw w hs hn).2) hg
    (fun j p hp => by
      by_cases h : (j.modNat : ℕ) = 0
      · exact (congrFun (if_pos h) p).trans (hψ _ p hp)
      · refine (congrFun (if_neg h) p).trans ?_
        beta_reduce
        rw [hψ _ p hp, ContinuousLinearMap.comp_zero])
    fun w w' h => congrArg (fun q : Fin l → ℂ => fun i : Fin (l * 2) =>
      if (i.modNat : ℕ) = 0 then (q i.divNat).re else (q i.divNat).im) (hQ w w' h)
  obtain ⟨h2, -⟩ := h1.isFraming one_ne_zero
  rw [T.term_zero, sub_zero] at h2
  replace h1 := T.transportSign_path hu hI hA hcomm ⟨_, _, _, _, _,
    by rw [T.extra_zero, Border.append_ofComplex], fun w hw i => ?_, h2⟩ hσ h1
  · obtain ⟨⟨U0, hU, hlin⟩, T0, hT0⟩ := h1.1 1 (right_mem_Icc.2 zero_le_one)
    rw [← hU, ← hT0] at h1
    have h3 := transportSign_negRow hlin (fun q hq => by
      obtain ⟨p, a, rfl⟩ := hq
      exact ⟨p, -a, rfl⟩) h1 (1 : Fin 2)
    rw [T.extra_one hI.1, T.ofComplex_turned hψ, Border.append_ofComplex, hU, hT0] at h3
    refine T.hasRotationSign_of_path hu hI hA hAw (fun w hw i => ?_) h3
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left, ← hQI w hw]
      exact congrFun (hQ _ _ fun p hp => congrArg (fun L : E →L[ℝ] E => L (w p))
        (T.turned_of_notMem fun h => hp (T.tsupport_cut h))) i
    · rw [Fin.append_right, Fin.append_right]
      beta_reduce
      rw [T.turned_of_mem hI.1 T.point_mem, T.coeff_pairMap _ T.point_mem]
      simp [turnCoeff, T.coord_point, T.cut_eq_one.self_of_nhds]
      norm_num
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left, hQI w hw]
    · rw [Fin.append_right, Fin.append_right, T.coeff_turn]
      simp
      ring

end BareCurves.PointTwist
