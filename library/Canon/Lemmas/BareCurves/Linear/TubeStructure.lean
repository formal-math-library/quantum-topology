/-
Changes of the almost complex structure in a thin tube round a holomorphic curve.
-/
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.BareCurves.Linear.TubeField

/-!
# Structures near a curve

Each term of order zero in the linearised equation of a holomorphic curve that vanishes near the
double points and the boundary of the curve comes from a small change of the almost complex
structure in a thin tube round the curve.

## Main results

* `BareCurves.exists_changedStructure_of_potential`: the changed structures.
* `BareCurves.exists_structure_of_potential`: one of them.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {u : S → X} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {δ : ℝ}

variable (σ J u A δ) in
/-- The field `K` of antilinear maps vanishes on the curve `u` and has there, on tangent vectors of
the curve, the derivative `r A`.  It is bounded by `r δ`. -/
structure IsTubeField (r : X → ℝ) (K : EndoField E X) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r
  mem_Icc : ∀ x, r x ∈ Icc (0 : ℝ) 1
  isSmoothEndoAt : ∀ x, IsSmoothEndoAt K x
  apply_structure : ∀ x v, K x (J x v) = -J x (K x v)
  apply_le : ∀ x v, σ.toFun x ![K x v, J x (K x v)] ≤ (r x * δ) ^ 2 * σ.toFun x ![v, J x v]
  eq_zero : ∀ p, K (u p) = 0
  fderiv_apply : ∀ p e v, fderiv ℝ (structureInChart K (u p)) (extChartAt 𝓘(ℝ, E) (u p) (u p)) e
    (curveDeriv u p (turn v)) = r (u p) • A p e v

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The field zero. -/
theorem isTubeField_zero : IsTubeField σ J u A δ (fun _ => 0) fun _ => 0 where
  contMDiff := contMDiff_const
  mem_Icc x := by simp
  isSmoothEndoAt x := isSmoothEndoAt_zero
  apply_structure x v := by simp
  apply_le x v := by
    rw [zero_mul, zero_pow two_ne_zero, zero_mul]
    exact ((σ.toFun x).map_coord_zero 0 rfl).le
  eq_zero p := rfl
  fderiv_apply p e v := (fderiv_structureInChart_zero _ _).trans (zero_smul ℝ _).symm

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- Two such fields are combined. -/
theorem IsTubeField.union {r₁ r₂ : X → ℝ} {K₁ K₂ : EndoField E X}
    (h₁ : IsTubeField σ J u A δ r₁ K₁) (h₂ : IsTubeField σ J u A δ r₂ K₂) (hσ : σ.IsTamed J)
    (hδ : 0 ≤ δ) : IsTubeField σ J u A δ (fun x => r₁ x + (1 - r₁ x) * r₂ x)
      fun x => K₁ x + (1 - r₁ x) • K₂ x where
  contMDiff := h₁.contMDiff.add ((contMDiff_const.sub h₁.contMDiff).mul h₂.contMDiff)
  mem_Icc x := by
    obtain ⟨h1, h2⟩ := h₁.mem_Icc x
    obtain ⟨h3, h4⟩ := h₂.mem_Icc x
    constructor <;> nlinarith
  isSmoothEndoAt x := (h₁.isSmoothEndoAt x).add
    ((h₂.isSmoothEndoAt x).smul (contMDiffAt_const.sub (h₁.contMDiff x)))
  apply_structure x v := by
    simp only [add_apply, smul_apply, h₁.apply_structure, h₂.apply_structure, map_add, map_smul,
      smul_neg, neg_add]
  apply_le x v := by
    obtain ⟨h1, h2⟩ := h₁.mem_Icc x
    obtain ⟨h3, h4⟩ := h₂.mem_Icc x
    have h5 := apply_nonneg_of_isTamed σ hσ x
    have h6 := sub_nonneg.2 h2
    refine (apply_two_add_le (E := E) (f := σ.toFun x) (A := J x) h5 (v := K₁ x v)
      (w := (1 - r₁ x) • K₂ x v) (mul_nonneg h1 hδ) (t := (1 - r₁ x) * r₂ x * δ) (by positivity)
      (h5 v) (h₁.apply_le x v) ?_).trans_eq (by ring)
    refine (apply_two_smul_smul (E := E) (σ.toFun x) (J x) _ _).trans_le
      ((mul_le_mul_of_nonneg_left (h₂.apply_le x v) (sq_nonneg _)).trans_eq (by ring))
  eq_zero p := by simp [h₁.eq_zero, h₂.eq_zero]
  fderiv_apply p e v := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => 1 - r₁ x) (u p) :=
      contMDiffAt_const.sub (h₁.contMDiff (u p))
    rw [(h₁.isSmoothEndoAt (u p)).fderiv_add ((h₂.isSmoothEndoAt (u p)).smul h1), add_apply,
      add_apply, (h₂.isSmoothEndoAt (u p)).fderiv_smul (h₂.eq_zero p)
        (h1.mdifferentiableAt (by simp)), h₁.fderiv_apply, h₂.fderiv_apply]
    module

/-- Such fields near a point. -/
theorem exists_isTubeField_nhds [BorderedRiemannSurface S] [CompactSpace S]
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (huJ : ∀ p v, curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hA : ∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞
      fun v : TangentBundle (𝓡∂ 2) S => (⟨u v.1, A v.1 (w v.1) v.2⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hAJ : ∀ p e v, A p e (turn v) = -structureAt J (u p) (A p e v))
    (hA0 : ∀ p v, A p (curveDeriv u p v) = 0) {p₀ : S} (hp₀ : p₀ ∈ (𝓡∂ 2).interior S)
    (hi : Function.Injective (curveDeriv (E := E) u p₀)) (hp₀u : ∀ q, u q = u p₀ → q = p₀)
    {U : Set X} (hU : U ∈ 𝓝 (u p₀)) (hδ : 0 < δ) :
    ∃ r K, IsTubeField σ J u A δ r K ∧ (∀ x ∉ U, r x = 0) ∧ ∀ᶠ p in 𝓝 p₀, r (u p) = 1 := by
  obtain ⟨V, K, hV, hpV, hK, hKJ, hKu⟩ := exists_localTubeField hJ hu huJ hA hAJ hA0 hp₀ hi
  obtain ⟨G, hG, hGo, hpG⟩ := mem_nhds_iff.1 hKu
  have hW : V ∩ U ∩ {x | ∀ v, σ.toFun x ![K x v, J x (K x v)] ≤ δ ^ 2 * σ.toFun x ![v, J x v]} ∩
      (u '' Gᶜ)ᶜ ∈ 𝓝 (u p₀) := by
    refine inter_mem (inter_mem (inter_mem (hV.mem_nhds hpV) hU)
      ((hK _ hpV).eventually_apply_le (hG hpG).1 hJ hσ hδ))
      ((hGo.isClosed_compl.isCompact.image hu.continuous).isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨q, hq, hqp⟩
    exact hq (hp₀u q hqp ▸ hpG)
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (u p₀)).mem_iff.1 hW
  have h0 {x : X} (hx : x ∉ tsupport f) : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hf0 {x : X} (hx : x ∉ tsupport f) : ∀ᶠ y in 𝓝 x, f y • K y = 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    rw [h0 hy, zero_smul]
  refine ⟨f, fun x => f x • K x, ⟨f.contMDiff, fun x => ⟨f.nonneg, f.le_one⟩, fun x => ?_,
    fun x v => ?_, fun x v => ?_, fun p => ?_, fun p e v => ?_⟩,
    fun x hx => h0 fun hx' => hx (hf hx').1.1.2,
    (hu p₀).continuousAt.eventually f.eventuallyEq_one⟩
  · by_cases hx : x ∈ tsupport f
    · exact (hK x (hf hx).1.1.1).smul f.contMDiffAt
    · exact ContMDiffAt.congr_of_eventuallyEq isSmoothEndoAt_zero
        ((hf0 hx).mono fun y hy => congrArg _ hy)
  · simp only [smul_apply, hKJ, map_smul, smul_neg]
  · refine (apply_two_smul_smul (E := E) (σ.toFun x) (J x) _ _).trans_le ?_
    by_cases hx : x ∈ tsupport f
    · exact (mul_le_mul_of_nonneg_left ((hf hx).1.2 v) (sq_nonneg _)).trans_eq (by ring)
    · simp [h0 hx]
  · by_cases hx : u p ∈ tsupport f
    · have h1 : p ∈ G := by_contra fun hp => (hf hx).2 ⟨p, hp, rfl⟩
      rw [(hG h1).1, smul_zero]
    · rw [h0 hx, zero_smul]
  · by_cases hx : u p ∈ tsupport f
    · have h1 : p ∈ G := by_contra fun hp => (hf hx).2 ⟨p, hp, rfl⟩
      rw [(hK _ (hf hx).1.1.1).fderiv_smul (hG h1).1 (f.contMDiffAt.mdifferentiableAt (by simp)),
        (hG h1).2]
    · rw [fderiv_structureInChart_congr (L := fun _ => 0) (hf0 hx), h0 hx, zero_smul]
      exact fderiv_structureInChart_zero _ _

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {i : M → X} [BorderedRiemannSurface S] [CompactSpace S] {I : S → E →L[ℝ] E}

/-- Such fields for a given term of order zero. -/
private theorem exists_isTubeField (hσ : σ.IsTamed J) (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) {R : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hR : R ∈ bundlePotentials J u fun p => -(I p).comp (I p)) {U : Set X} (hU : IsOpen U)
    (hRU : ∀ p ∈ tsupport R, p ∈ (𝓡∂ 2).interior S ∧ u p ∈ U ∧ ∀ q, u q = u p → q = p)
    (hδ : 0 < δ) : ∃ r K, IsTubeField σ J u (fun p => -(R p).comp ((I p).comp (I p))) δ r K ∧
      (∀ x ∉ U, r x = 0) ∧ ∀ p ∈ tsupport R, r (u p) = 1 := by
  set A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E := fun p => -(R p).comp ((I p).comp (I p))
  have hA (w : S → E) (hw : IsSmoothAlong u w) : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞
      fun v : TangentBundle (𝓡∂ 2) S => (⟨u v.1, A v.1 (w v.1) v.2⟩ : TangentBundle 𝓘(ℝ, E) X) := by
    have h1 := contMDiff_field_smul (-1) (hR _ (hI.1 _ (hI.1 w hw))).1
    simp only [neg_smul, one_smul] at h1
    exact h1
  have hAJ (p : S) (e : E) (v) : A p e (turn v) = -structureAt J (u p) (A p e v) := by
    obtain ⟨w, hw, hwe⟩ := exists_isSmoothAlong hu.contMDiff p (I p (I p e))
    have h1 := ((hR w hw).2 p v).2
    beta_reduce at h1
    rw [hwe.self_of_nhds, tangentCoordChange_self (mem_extChartAt_source _)] at h1
    simp [A, h1]
  have hA0 (p : S) (v) : A p (curveDeriv u p v) = 0 := by
    simp [A, (hI.2 p _).1.2 ⟨v, rfl⟩]
  refine (isClosed_tsupport R).isCompact.induction_on (p := fun T => ∃ r K,
    IsTubeField σ J u A δ r K ∧ (∀ x ∉ U, r x = 0) ∧ ∀ p ∈ T, r (u p) = 1) ?_ ?_ ?_ fun p hp => ?_
  · exact ⟨_, _, isTubeField_zero, fun x hx => rfl, by simp⟩
  · rintro s t hst ⟨r, K, h, hrU, hr⟩
    exact ⟨r, K, h, hrU, fun p hp => hr p (hst hp)⟩
  · rintro s t ⟨r₁, K₁, h₁, hU₁, hr₁⟩ ⟨r₂, K₂, h₂, hU₂, hr₂⟩
    refine ⟨_, _, h₁.union h₂ hσ hδ.le, fun x hx => by simp [hU₁ x hx, hU₂ x hx], ?_⟩
    rintro p (hp | hp)
    · simp [hr₁ p hp]
    · simp [hr₂ p hp]
  · obtain ⟨h1, h2, h3⟩ := hRU p hp
    obtain ⟨r, K, h, hrU, hr⟩ := exists_isTubeField_nhds hu.isAlmostComplexStructure hσ hu.contMDiff
      hu.isHolomorphic hA hAJ hA0 h1 (hu.injective p) h3 (hU.mem_nhds h2) hδ
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hr, r, K, h, hrU, fun p hp => hp⟩

omit [T2Space X] in
/-- Structures that differ little from a tame structure, on a compact set only, are tame, too. -/
private theorem exists_forall_isTamed {J₀ : EndoField E X}
    (hJ₀ : IsAlmostComplexStructure J₀) (hσ₀ : σ.IsTamed J₀) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) {C : Set X} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ J' : EndoField E X, IsAlmostComplexStructure J' →
      (∀ x, IsWithin σ J δ x (J' x) (J x)) → (∀ x ∉ C, J' x = J x) →
        σ.IsTamed J' ∧ ∀ x, IsWithin σ J₀ ε x (J' x) (J x) := by
  obtain ⟨m, hm, hmC⟩ := exists_forall_abs_le (V := ℝ) (w := fun _ => 0) σ hJ hσ contMDiff_const hC
  obtain ⟨a, ha, haC⟩ := exists_forall_apply_le_mul hJ hσ hJ₀.contMDiff hC
  obtain ⟨b, hb, hbC⟩ := exists_forall_apply_le_mul hJ₀ hσ₀ hJ.contMDiff hC
  obtain ⟨δ, ⟨hδε, hδm⟩, hδ⟩ : ∃ δ : ℝ, (a * (δ ^ 2 * b) < ε ^ 2 ∧ m * δ < 1) ∧ 0 < δ := by
    have h1 : Tendsto (fun δ : ℝ => a * (δ ^ 2 * b)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h2 : Tendsto (fun δ : ℝ => m * δ) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact ((((h1.eventually_lt_const (by positivity)).and
      (h2.eventually_lt_const one_pos)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨δ, hδ, fun J' hJ' hJδ hJC => ⟨⟨hJ', fun x v hv => ?_⟩, fun x v => ?_⟩⟩
  · by_cases hx : x ∈ C
    · have h2 : σ.toFun x ![v, J' x v] = σ.toFun x ![v, J x v] + σ.toFun x ![v, (J' x - J x) v] :=
        (congrArg (fun w : E => σ.toFun x ![v, w]) (add_sub_cancel (J x v) (J' x v)).symm).trans
          (apply_two_add (E := E) (σ.toFun x) v (J x v) ((J' x - J x) v))
      have h3 : √(σ.toFun x ![(J' x - J x) v, J x ((J' x - J x) v)]) ≤
          δ * √(σ.toFun x ![v, J x v]) := by
        refine (Real.sqrt_le_sqrt (hJδ x v)).trans_eq ?_
        rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
      have h4 : |σ.toFun x ![v, (J' x - J x) v]| ≤ m * δ * σ.toFun x ![v, J x v] :=
        calc _ ≤ m * √(σ.toFun x ![v, J x v]) *
              √(σ.toFun x ![(J' x - J x) v, J x ((J' x - J x) v)]) := (hmC x hx).1 _ _
          _ ≤ m * √(σ.toFun x ![v, J x v]) * (δ * √(σ.toFun x ![v, J x v])) := by gcongr
          _ = m * δ * (√(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v, J x v])) := by ring
          _ = _ := by rw [Real.mul_self_sqrt (hσ x v hv).le]
      have h5 := mul_lt_mul_of_pos_right hδm (hσ x v hv)
      rw [h2]
      linarith [(abs_le.1 h4).1]
    · rw [hJC x hx]
      exact hσ x v hv
  · by_cases hx : x ∈ C
    · calc _ ≤ a * σ.toFun x ![(J' x - J x) v, J x ((J' x - J x) v)] := haC x hx _
        _ ≤ a * (δ ^ 2 * σ.toFun x ![v, J x v]) := by gcongr; exact hJδ x v
        _ ≤ a * (δ ^ 2 * (b * σ.toFun x ![v, J₀ x v])) := by gcongr; exact hbC x hx v
        _ = a * (δ ^ 2 * b) * σ.toFun x ![v, J₀ x v] := by ring
        _ ≤ _ := by gcongr; exact apply_nonneg_of_isTamed σ hσ₀ x v
    · rw [hJC x hx, sub_self]
      exact ((σ.toFun x).map_coord_zero 0 rfl).trans_le
        (mul_nonneg (sq_nonneg ε) (apply_nonneg_of_isTamed σ hσ₀ x v))

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The derivative of a combination of fields. -/
private theorem fderiv_structureInChart_sum {N : ℕ} {K : Fin N → EndoField E X} {x : X}
    (hK : ∀ k, IsSmoothEndoAt (K k) x) (c : Fin N → ℝ) :
    fderiv ℝ (structureInChart (fun x => ∑ k, c k • K k x) x) (extChartAt 𝓘(ℝ, E) x x) =
      ∑ k, c k • fderiv ℝ (structureInChart (K k) x) (extChartAt 𝓘(ℝ, E) x x) := by
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (hK k).hasFDerivAt.const_smul (c k)
  refine (h1.congr_of_eventuallyEq (.of_forall fun z => ?_)).fderiv
  have h2 (L M : E →L[ℝ] E) (A : Fin N → E →L[ℝ] E) :
      L.comp ((∑ k, c k • A k).comp M) = ∑ k, c k • L.comp ((A k).comp M) := by
    simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  exact h2 _ _ fun k => K k ((extChartAt 𝓘(ℝ, E) x).symm z)

/-- **Changes of the structure in a thin tube** round a holomorphic curve give all terms of order
zero in the linearised equation of the curve. Combinations of changes give combinations of terms. -/
theorem exists_changedStructure_of_potential {N : ℕ} {J₀ : EndoField E X}
    (hJ₀ : IsAlmostComplexStructure J₀) (hσ₀ : σ.IsTamed J₀) (hσ : σ.IsTamed J)
    (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    {R : Fin N → S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hR : ∀ k, R k ∈ bundlePotentials J u fun p => -(I p).comp (I p)) {U : Set X} (hU : IsOpen U)
    (hRU : ∀ k, ∀ p ∈ tsupport (R k),
      p ∈ (𝓡∂ 2).interior S ∧ u p ∈ U ∧ ∀ q, u q = u p → q = p) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Fin N → EndoField E X, (∀ k x, IsSmoothEndoAt (K k) x) ∧
      (∀ k x v, K k x (J x v) = -J x (K k x v)) ∧ (∀ k p, K k (u p) = 0) ∧
      (∃ C ⊆ U, IsCompact C ∧ ∀ k, ∀ x ∉ C, K k x = 0) ∧ ∀ c : Fin N → ℝ, (∀ k, |c k| ≤ 1) →
        let J' : EndoField E X := fun x =>
          changedStructure (E := E) (structureAt J x) (∑ k, c k • structureAt (K k) x)
        IsAlmostComplexStructure J' ∧ σ.IsTamed J' ∧ (∀ x, IsWithin σ J₀ ε x (J' x) (J x)) ∧
          ∀ w p, linearisedEquation J' u w p =
            linearisedEquation J u w p - ∑ k, c k • R k p (I p (I p (w p))) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  have hJ := hu.isAlmostComplexStructure
  obtain ⟨C, hC, hRC, hCU⟩ := exists_compact_between
    (isCompact_iUnion fun k => (isClosed_tsupport (R k)).isCompact.image hu.contMDiff.continuous) hU
      (iUnion_subset fun k => by
        rintro _ ⟨p, hp, rfl⟩
        exact (hRU k p hp).2.1)
  obtain ⟨δ, hδ, hδC⟩ := exists_forall_isTamed hJ₀ hσ₀ hJ hσ hC hε
  set δ₁ := min (δ / 2) 1
  have hδ₁ : 0 < δ₁ := by positivity
  have hN : (0 : ℝ) < N + 1 := N.cast_add_one_pos
  choose r K h hrC hr using fun k => exists_isTubeField hσ hu hI (hR k) isOpen_interior
    (fun p hp => ⟨(hRU k p hp).1, hRC (mem_iUnion.2 ⟨k, p, hp, rfl⟩), (hRU k p hp).2.2⟩)
      (div_pos hδ₁ hN)
  have h0 (k : Fin N) (x : X) (hx : x ∉ C) : K k x = 0 := ContinuousLinearMap.ext fun v => by
    by_contra hv
    have h1 := (h k).apply_le x v
    rw [hrC k x fun h => hx (interior_subset h), zero_mul, zero_pow two_ne_zero, zero_mul] at h1
    exact (hσ x _ hv).not_ge h1
  refine ⟨K, fun k => (h k).isSmoothEndoAt, fun k => (h k).apply_structure, fun k => (h k).eq_zero,
    ⟨C, hCU, hC, h0⟩, fun c hc => ?_⟩
  have h1 (x : X) (v) (s : Finset (Fin N)) : σ.toFun x ![(∑ k ∈ s, c k • K k x) v,
      J x ((∑ k ∈ s, c k • K k x) v)] ≤ (s.card * (δ₁ / (N + 1))) ^ 2 * σ.toFun x ![v, J x v] := by
    have h2 := apply_nonneg_of_isTamed σ hσ x
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, zero_pow two_ne_zero,
        zero_mul]
      exact ((σ.toFun x).map_coord_zero 0 rfl).le
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.card_insert_of_notMem hk, Nat.cast_add_one, add_comm,
        add_one_mul]
      refine apply_two_add_le (E := E) (f := σ.toFun x) (A := J x) h2 (by positivity)
        (by positivity) (h2 v) ih ?_
      refine (apply_two_smul_smul (E := E) (σ.toFun x) (J x) _ _).trans_le ?_
      obtain ⟨h3, h4⟩ := (h k).mem_Icc x
      calc c k ^ 2 * _ ≤ 1 * ((r k x * (δ₁ / (N + 1))) ^ 2 * σ.toFun x ![v, J x v]) :=
            mul_le_mul (sq_le_one_iff_abs_le_one _ |>.2 (hc k)) ((h k).apply_le x v) (h2 _)
              zero_le_one
        _ ≤ _ := by
            rw [one_mul]
            have := h2 v
            gcongr
            exact mul_le_of_le_one_left (by positivity) h4
  let L : EndoField E X := fun x => ∑ k, c k • K k x
  obtain ⟨h2, h3, h4⟩ := isAlmostComplexStructure_changedStructure hJ hσ (K := L)
    (fun x => ContMDiffAt.sum_section fun k _ =>
      ((h k).isSmoothEndoAt x).smul contMDiffAt_const) (fun x v => by
        simp [L, (h _).apply_structure]) hδ₁.le (min_le_right _ _) fun x v => (h1 x v _).trans <| by
          have := apply_nonneg_of_isTamed σ hσ x v
          gcongr
          rw [Finset.card_univ, Fintype.card_fin, mul_div_left_comm]
          exact mul_le_of_le_one_right hδ₁.le ((div_le_one hN).2 (by linarith))
  have h5 {x : X} (hx : ∀ k, K k x = 0) : L x = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hx, smul_zero]
  have h6 {x : X} (hx : ∀ k, K k x = 0) : changedStructure (E := E) (J x) (L x) = J x :=
    (congrArg (changedStructure (E := E) (J x)) (h5 hx)).trans (changedStructure_zero _)
  obtain ⟨h7, h8⟩ := hδC _ h2 (fun x => isWithin_mono hσ (by positivity)
    (by linarith [min_le_left (δ / 2) 1]) (h3 x)) fun x hx => h6 fun k => h0 k x hx
  refine ⟨h2, h7, h8, fun w p => ?_⟩
  change linearisedEquation (fun x => changedStructure (E := E) (J x) (L x)) u w p = _
  have h9 : structureAt (fun x => changedStructure (E := E) (J x) (L x)) (u p) =
    structureAt J (u p) := h6 fun k => (h k).eq_zero p
  have h10 (k : Fin N) (v) : r k (u p) • (-(R k p).comp ((I p).comp (I p))) (w p) v =
      -R k p (I p (I p (w p))) v := by
    by_cases hp : p ∈ tsupport (R k)
    · rw [hr k p hp, one_smul]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport hp]
  ext1 v
  simp only [linearisedEquation, h9, add_apply, sub_apply, ContinuousLinearMap.comp_apply]
  rw [h4 _ (h5 fun k => (h k).eq_zero p),
    fderiv_structureInChart_sum fun k => (h k).isSmoothEndoAt _]
  simp only [sum_apply, smul_apply, (h _).fderiv_apply, h10, smul_neg, Finset.sum_neg_distrib]
  abel

/-- A term of order zero comes from a change of the structure in a thin tube. -/
theorem exists_structure_of_potential {J₀ : EndoField E X} (hJ₀ : IsAlmostComplexStructure J₀)
    (hσ₀ : σ.IsTamed J₀) (hσ : σ.IsTamed J) (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) {R : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hR : R ∈ bundlePotentials J u fun p => -(I p).comp (I p)) {U : Set X} (hU : IsOpen U)
    (hRU : ∀ p ∈ tsupport R, p ∈ (𝓡∂ 2).interior S ∧ u p ∈ U ∧ ∀ q, u q = u p → q = p) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ J' : EndoField E X, IsAlmostComplexStructure J' ∧ σ.IsTamed J' ∧
      (∀ p, J' (u p) = J (u p)) ∧ (∀ x ∉ U, J' x = J x) ∧
      (∀ x, IsWithin σ J₀ ε x (J' x) (J x)) ∧
      ∀ w p, linearisedEquation J' u w p = linearisedEquation J u w p - R p (I p (I p (w p))) := by
  obtain ⟨K, -, -, hKu, ⟨C, hCU, -, hKC⟩, h⟩ := exists_changedStructure_of_potential (N := 1) hJ₀
    hσ₀ hσ hu hI (fun _ => hR) hU (fun _ => hRU) hε
  obtain ⟨h1, h2, h3, h4⟩ := h 1 (by simp)
  have h5 {x : X} (hx : structureAt (K 0) x = 0) :
      changedStructure (E := E) (structureAt J x)
        (∑ k, (1 : Fin 1 → ℝ) k • structureAt (K k) x) = structureAt J x := by
    rw [Fin.sum_univ_one, hx, smul_zero, changedStructure_zero]
  exact ⟨_, h1, h2, fun p => h5 (hKu 0 p), fun x hx => h5 (hKC 0 x fun h => hx (hCU h)), h3,
    fun w p => by simpa using h4 w p⟩

end BareCurves
