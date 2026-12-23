import Canon.AlgebraicGeometry.HodgeStructure.MumfordTate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.LinearCombination

noncomputable section

universe u v w

open CategoryTheory TensorProduct Topology Manifold Module.Free LinearMap.GeneralLinearGroup
open LinearMap (GeneralLinearGroup)

namespace HodgeStructure.MumfordTateSanity

section Action

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- `h_ℂ(z₁, z₂)` acts on `V^{p,q}` by `z₁^{-p} z₂^{-q}`. -/
theorem hodgeActionC_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ × ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z.1 : ℂ) ^ (-p) * (z.2 : ℂ) ^ (-q)) • x := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal
  have he : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q) ⟨x, hx⟩ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (A := h.component) (p, q) ⟨x, hx⟩).symm
  have hd : DFinsupp.mapRange.linearEquiv (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit
      (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) (e.symm x) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q)
        ((z.1 ^ (-p) * z.2 ^ (-q) : ℂˣ) • ⟨x, hx⟩) := by
    rw [he]
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  change e (DFinsupp.mapRange.linearEquiv _ (e.symm x)) = _
  rw [hd]
  refine (DirectSum.coeLinearMap_of (A := h.component) (p, q) _).trans ?_
  simp [Units.smul_def]

/-- Test (node, in the library's signs): `h_ℂ(r(x))` acts on `V^{p,q}` by `x^{-p}`
(Deligne 1971, with `h(z) = z^p z̄^q`: `x^p`). -/
theorem hodgeActionC_deligneTorusR_apply (h : HodgeStructure R V) (x : ℂˣ) {p q : ℤ}
    {v : ℂ ⊗[R] V} (hv : v ∈ h.component (p, q)) :
    (h.hodgeActionC (AlgebraicTorus.deligneTorusR x) : Module.End ℂ (ℂ ⊗[R] V)) v =
      ((x : ℂ) ^ (-p)) • v := by
  rw [hodgeActionC_apply_of_mem h _ hv]
  simp [AlgebraicTorus.deligneTorusR]

/-- Test (node, in the library's signs): `h_ℂ(w(x))` acts on `V^{p,q}` by `x^{p+q}`: `h ∘ w`
records the weight (Deligne 1971: `x^{-p-q}`). -/
theorem hodgeActionC_deligneTorusWeightC_apply (h : HodgeStructure R V) (x : ℂˣ) {p q : ℤ}
    {v : ℂ ⊗[R] V} (hv : v ∈ h.component (p, q)) :
    (h.hodgeActionC (AlgebraicTorus.deligneTorusWeightC x) : Module.End ℂ (ℂ ⊗[R] V)) v =
      ((x : ℂ) ^ (p + q)) • v := by
  rw [hodgeActionC_apply_of_mem h _ hv, zpow_add₀ (Units.ne_zero x)]
  simp [AlgebraicTorus.deligneTorusWeightC]

end Action

section Griffiths

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V : Type*} [AddCommGroup V] [Module R V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The Hodge filtration is decreasing. -/
theorem filtration_anti (h : HodgeStructure R V) {p p' : ℤ} (hp : p' ≤ p) :
    h.filtration p ≤ h.filtration p' := by
  unfold HodgeStructure.filtration
  exact iSup₂_le fun pq hpq => le_iSup₂_of_le pq (hp.trans hpq) le_rfl

/-- `V^{p',q} ⊆ F^p` for `p ≤ p'`. -/
theorem component_le_filtration (h : HodgeStructure R V) {p : ℤ} {pq : ℤ × ℤ} (hle : p ≤ pq.1) :
    h.component pq ≤ h.filtration p := by
  unfold HodgeStructure.filtration
  exact le_iSup₂_of_le pq hle le_rfl

theorem mfderiv_eq_zero_of_eventuallyEq_zero {f : S → ℂ} {s₀ : S} (hf : f =ᶠ[𝓝 s₀] fun _ => 0) :
    mfderiv I 𝓘(ℂ) f s₀ = 0 := by
  rw [Filter.EventuallyEq.mfderiv_eq hf]
  exact mfderiv_const

/-- Degenerate case: a constant family is Griffiths transversal. -/
theorem isGriffithsTransversal_const (h₀ : HodgeStructure R V) :
    IsGriffithsTransversal I (fun _ : S => h₀) := by
  intro p s₀ e he _ φ hφ
  apply mfderiv_eq_zero_of_eventuallyEq_zero
  filter_upwards [he] with s hs
  exact hφ _ (filtration_anti h₀ (by omega) hs)

/-- Characterisation (easiest instance): every family of type `⊆ {(1,0),(0,1)}` (weight one) is
Griffiths transversal, since `F^{p-1} = V(ℂ)` whenever `F^p ≠ 0`. -/
theorem isGriffithsTransversal_of_type_subset (h : S → HodgeStructure R V)
    (hh : ∀ s, (h s).type ⊆ {(1, 0), (0, 1)}) : IsGriffithsTransversal I h := by
  have bot : ∀ s pq, pq.1 ≠ 0 → pq.1 ≠ 1 → (h s).component pq = ⊥ := fun s pq h0 h1 => by
    by_contra hne
    rcases hh s hne with rfl | rfl <;> simp at h0 h1
  intro p s₀ e he _ φ hφ
  apply mfderiv_eq_zero_of_eventuallyEq_zero
  by_cases hp : p ≤ 1
  · have htop : (h s₀).filtration (p - 1) = ⊤ := by
      refine eq_top_iff.2 ((h s₀).isInternal.submodule_iSup_eq_top ▸ iSup_le fun pq => ?_)
      by_cases hle : p - 1 ≤ pq.1
      · exact component_le_filtration (h s₀) hle
      · rw [bot s₀ pq (by omega) (by omega)]; exact bot_le
    refine Filter.Eventually.of_forall fun s => hφ _ ?_
    rw [htop]
    exact Submodule.mem_top
  · filter_upwards [he] with s hs
    have hbot : (h s).filtration p = ⊥ := by
      unfold HodgeStructure.filtration
      exact eq_bot_iff.2 (iSup₂_le fun pq hpq => (bot s pq (by omega) (by omega)).le)
    rw [hbot, Submodule.mem_bot] at hs
    simp [hs]

end Griffiths

section Families

open Complex ComplexConjugate

/-- `ℂ ⊗_ℝ ℝ³ ≃ ℂ³`. -/
abbrev toC3 : ℂ ⊗[ℝ] (Fin 3 → ℝ) ≃ₗ[ℂ] (Fin 3 → ℂ) := TensorProduct.piScalarRight ℝ ℂ ℂ (Fin 3)

/-- Complex conjugation on `ℂ ⊗_ℝ ℝ³` is coordinatewise conjugation on `ℂ³`. -/
theorem toC3_complexConj (x : ℂ ⊗[ℝ] (Fin 3 → ℝ)) :
    toC3 (TensorProduct.complexConj ℝ (Fin 3 → ℝ) x) = star (toC3 x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    funext i
    simp [TensorProduct.complexConj, TensorProduct.piScalarRightHom_tmul, Complex.real_smul]
  | add x y hx hy => simp only [map_add, hx, hy, star_add]

/-- The Hodge structure on `ℝ³` with `V^{pq}(ℂ)` spanned by the `u i` with `ι i = pq`, for a frame
`u` of `ℂ³` whose conjugates respect the symmetry `(p, q) ↦ (q, p)`. -/
def ofFrame (u : Fin 3 → Fin 3 → ℂ) (ι : Fin 3 → ℤ × ℤ) (hu : LinearIndependent ℂ u)
    (hc : ∀ i, star (u i) ∈ Submodule.span ℂ (u '' {j | ι j = ((ι i).2, (ι i).1)})) :
    HodgeStructure ℝ (Fin 3 → ℝ) where
  component pq := Submodule.orderIsoMapComap toC3.symm (Submodule.span ℂ (u '' {i | ι i = pq}))
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨(iSupIndep_map_orderIso_iff _).2 (iSupIndep_def.2 fun pq => ?_), ?_⟩
    · refine (hu.disjoint_span_image (s := {i | ι i = pq}) (t := {i | ι i ≠ pq})
        (Set.disjoint_left.2 fun i h1 h2 => h2 h1)).mono_right (iSup₂_le fun j hj => ?_)
      exact Submodule.span_mono (Set.image_mono fun i (hi : ι i = j) h => hj (hi.symm.trans h))
    · rw [← OrderIso.map_iSup, ← OrderIso.map_top (Submodule.orderIsoMapComap toC3.symm)]
      congr 1
      refine eq_top_iff.2 ((hu.span_eq_top_of_card_eq_finrank (by simp)).ge.trans ?_)
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact le_iSup (fun pq => Submodule.span ℂ (u '' {i | ι i = pq})) (ι i)
        (Submodule.subset_span ⟨i, rfl, rfl⟩)
  conj_mem p q x hx := by
    simp only [Submodule.orderIsoMapComap_apply', Submodule.mem_comap] at hx ⊢
    change toC3 (TensorProduct.complexConj ℝ (Fin 3 → ℝ) x) ∈ _
    rw [toC3_complexConj]
    change toC3 x ∈ _ at hx
    suffices key : ∀ y ∈ Submodule.span ℂ (u '' {i | ι i = (p, q)}),
        star y ∈ Submodule.span ℂ (u '' {i | ι i = (q, p)}) from key _ hx
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      have := hc i
      rwa [show ι i = (p, q) from hi] at this
    | zero => simp
    | add y z _ _ hy hz => rw [star_add]; exact add_mem hy hz
    | smul a y _ hy => rw [star_smul]; exact Submodule.smul_mem _ _ hy

section OfFrame

variable {u : Fin 3 → Fin 3 → ℂ} {ι : Fin 3 → ℤ × ℤ} {hu : LinearIndependent ℂ u}
  {hc : ∀ i, star (u i) ∈ Submodule.span ℂ (u '' {j | ι j = ((ι i).2, (ι i).1)})}

theorem ofFrame_mem_component (i : Fin 3) :
    toC3.symm (u i) ∈ (ofFrame u ι hu hc).component (ι i) := by
  simp only [ofFrame, Submodule.orderIsoMapComap_apply', Submodule.mem_comap]
  change toC3 (toC3.symm (u i)) ∈ _
  rw [LinearEquiv.apply_symm_apply]
  exact Submodule.subset_span ⟨i, rfl, rfl⟩

theorem ofFrame_filtration_le {p : ℤ} {x : ℂ ⊗[ℝ] (Fin 3 → ℝ)}
    (hx : x ∈ (ofFrame u ι hu hc).filtration p) :
    toC3 x ∈ Submodule.span ℂ (u '' {i | p ≤ (ι i).1}) := by
  have hle : (ofFrame u ι hu hc).filtration p ≤
      (Submodule.span ℂ (u '' {i | p ≤ (ι i).1})).comap toC3.toLinearMap := by
    unfold HodgeStructure.filtration
    refine iSup₂_le fun pq hpq => ?_
    simp only [ofFrame, Submodule.orderIsoMapComap_apply']
    exact Submodule.comap_mono
      (Submodule.span_mono (Set.image_mono fun i (hi : ι i = pq) => show p ≤ (ι i).1 from hi ▸ hpq))
  exact hle hx

end OfFrame

/-- The period `ω(s) = (1+s², i(1−s²), 2s)` of the conic `Q(ω, ω) = 0`, `Q = x₁² + x₂² − x₃²`. -/
def conicω (s : ℂ) : Fin 3 → ℂ := ![1 + s ^ 2, I * (1 - s ^ 2), 2 * s]

/-- `dω/ds`. -/
def conicω' (s : ℂ) : Fin 3 → ℂ := ![2 * s, -(2 * I * s), 2]

/-- The real vector `(2 Re s, 2 Im s, 1 + |s|²)` spanning `V^{1,1} = (ω, ω̄)^⊥`. -/
def conicN (s : ℂ) : Fin 3 → ℂ := ![s + conj s, -I * (s - conj s), 1 + s * conj s]

/-- The frame `(ω, ω̄, n)` of types `(2,0)`, `(0,2)`, `(1,1)`. -/
def conicFrame (s : ℂ) : Fin 3 → Fin 3 → ℂ := ![conicω s, star (conicω s), conicN s]

/-- The types of the conic frame. -/
def conicType : Fin 3 → ℤ × ℤ := ![(2, 0), (0, 2), (1, 1)]

theorem conicFrame_det (s : ℂ) :
    (Matrix.of (conicFrame s)).det = -2 * I * (1 - s * conj s) ^ 3 := by
  simp [Matrix.det_fin_three, conicFrame, conicω, conicN]
  ring

theorem one_sub_mul_conj_ne_zero {s : ℂ} (hs : ‖s‖ < 1) : 1 - s * conj s ≠ 0 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  intro h
  have h' : ‖s‖ ^ 2 = 1 := by exact_mod_cast (sub_eq_zero.1 h).symm
  nlinarith [norm_nonneg s]

theorem conicFrame_linearIndependent {s : ℂ} (hs : ‖s‖ < 1) :
    LinearIndependent ℂ (conicFrame s) :=
  Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of (conicFrame s)) (by
    rw [conicFrame_det]
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      (pow_ne_zero _ (one_sub_mul_conj_ne_zero hs)))

theorem star_conicN (s : ℂ) : star (conicN s) = conicN s := by
  funext i
  fin_cases i <;> simp [conicN] <;> ring

theorem conicFrame_star (s : ℂ) (i : Fin 3) :
    star (conicFrame s i) ∈
      Submodule.span ℂ
        (conicFrame s '' {j | conicType j = ((conicType i).2, (conicType i).1)}) := by
  fin_cases i
  · exact Submodule.subset_span ⟨1, by simp [conicType], rfl⟩
  · exact Submodule.subset_span ⟨0, by simp [conicType], by simp [conicFrame]⟩
  · exact Submodule.subset_span ⟨2, by simp [conicType], by simp [conicFrame, star_conicN]⟩

/-- The unit disc, an open subset of `ℂ`. -/
def unitDisc : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem norm_lt_one_of_mem_unitDisc (s : unitDisc) : ‖(s : ℂ)‖ < 1 :=
  mem_ball_zero_iff.1 s.2

/-- The weight-2 conic family on `ℝ³` over the unit disc: `V^{2,0}_s = ℂω(s)`,
`V^{0,2}_s = ℂω̄(s)`, `V^{1,1}_s = (ω(s), ω̄(s))^⊥` (positive: `Q(ω, ω̄) = 2(1 − |s|²)²`). -/
def conicFamily (s : unitDisc) : HodgeStructure ℝ (Fin 3 → ℝ) :=
  ofFrame (conicFrame s) conicType (conicFrame_linearIndependent (norm_lt_one_of_mem_unitDisc s))
    (conicFrame_star s)

theorem conic_deriv_identity (s : ℂ) :
    (1 - s * conj s) • conicω' s = (-2 * conj s) • conicω s + (2 : ℂ) • conicN s := by
  funext i
  fin_cases i <;> simp [conicω', conicω, conicN] <;> ring

theorem hasDerivAt_conicω (s : ℂ) : HasDerivAt conicω (conicω' s) s := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · change HasDerivAt (fun z => 1 + z ^ 2) (2 * s) s
    have h := HasDerivAt.add (hasDerivAt_const s (1 : ℂ)) (hasDerivAt_pow 2 s)
    exact h.congr_deriv (by norm_num)
  · change HasDerivAt (fun z => I * (1 - z ^ 2)) (-(2 * I * s)) s
    have h := HasDerivAt.const_mul I (HasDerivAt.sub (hasDerivAt_const s (1 : ℂ))
      (hasDerivAt_pow 2 s))
    exact h.congr_deriv (by push_cast; ring)
  · change HasDerivAt (fun z => 2 * z) 2 s
    have h := HasDerivAt.const_mul 2 (hasDerivAt_id' s)
    exact h.congr_deriv (by ring)

/-- Characterisation (the source's examples): the weight-2 conic family with `h^{2,0} = 1` is
Griffiths transversal, as `F¹ = ω^⊥ ∋ ω'` (`Q(ω', ω) = 0`). -/
theorem isGriffithsTransversal_conicFamily : IsGriffithsTransversal 𝓘(ℂ) conicFamily := by
  intro p s₀ e he hdiff φ hφ
  set χ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := φ ∘ₗ toC3.symm.toLinearMap with hχdef
  have hχ : ∀ i, p - 1 ≤ (conicType i).1 → χ (conicFrame s₀ i) = 0 := fun i hi =>
    hφ _ (component_le_filtration _ hi (ofFrame_mem_component i))
  have hs₀ := norm_lt_one_of_mem_unitDisc s₀
  rcases lt_trichotomy p 2 with hp | rfl | hp
  · have hχ0 : χ = 0 := (basisOfLinearIndependentOfCardEqFinrank
      (conicFrame_linearIndependent hs₀) (by simp)).ext fun i => by
        simpa using hχ i (by fin_cases i <;> simp [conicType] <;> omega)
    apply mfderiv_eq_zero_of_eventuallyEq_zero
    refine Filter.Eventually.of_forall fun s => ?_
    have := LinearMap.congr_fun hχ0 (toC3 (e s))
    simp only [χ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.zero_apply] at this
    exact this
  · have hω : χ (conicω s₀) = 0 := hχ 0 (by simp [conicType])
    have hn : χ (conicN s₀) = 0 := hχ 2 (by simp [conicType])
    have hω' : χ (conicω' s₀) = 0 := by
      have h := congrArg χ (conic_deriv_identity s₀)
      rw [map_smul, map_add, map_smul, map_smul, hω, hn, smul_zero, smul_zero, add_zero] at h
      exact (smul_eq_zero.1 h).resolve_left (one_sub_mul_conj_ne_zero hs₀)
    have hsq : ∀ z : ℂ, ‖z‖ < 1 → 1 + z ^ 2 ≠ 0 := fun z hz h => by
      have h1 : ‖z ^ 2‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h]; simp
      rw [norm_pow] at h1
      nlinarith [norm_nonneg z]
    set G : ℂ → ℂ := fun z => χ (conicω z) / (1 + z ^ 2) with hGdef
    have hG : HasDerivAt G 0 s₀ := by
      have h1 : HasDerivAt (fun z => χ (conicω z)) (χ (conicω' s₀)) s₀ :=
        (LinearMap.toContinuousLinearMap χ).hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_conicω s₀)
      have h2 : HasDerivAt (fun z : ℂ => 1 + z ^ 2) (2 * (s₀ : ℂ)) s₀ :=
        (HasDerivAt.add (hasDerivAt_const (s₀ : ℂ) (1 : ℂ))
          (hasDerivAt_pow 2 (s₀ : ℂ))).congr_deriv (by norm_num)
      exact (HasDerivAt.div h1 h2 (hsq _ hs₀)).congr_deriv (by rw [hω, hω']; simp)
    set ψ : ℂ ⊗[ℝ] (Fin 3 → ℝ) →ₗ[ℂ] ℂ := LinearMap.proj 0 ∘ₗ toC3.toLinearMap
    have hF := (hdiff ψ).hasMFDerivAt
    have hGv : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ Subtype.val) s₀ 0 := by
      have h0 : HasFDerivAt G (0 : ℂ →L[ℂ] ℂ) (s₀ : ℂ) := by
        have := hG.hasFDerivAt
        rwa [ContinuousLinearMap.toSpanSingleton_zero] at this
      have h1 : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) G (s₀ : ℂ) 0 := hasMFDerivAt_iff_hasFDerivAt.2 h0
      have h2 := (contMDiff_subtype_val (I := 𝓘(ℂ)) (n := 1) (U := unitDisc)).mdifferentiable
        one_ne_zero s₀
      simpa using h1.comp s₀ h2.hasMFDerivAt
    have heq : (fun s => φ (e s)) =ᶠ[𝓝 s₀] (fun s => ψ (e s)) * (G ∘ Subtype.val) := by
      filter_upwards [he] with s hs
      have h := ofFrame_filtration_le hs
      have hle : Submodule.span ℂ (conicFrame s '' {i | 2 ≤ (conicType i).1}) ≤
          ℂ ∙ conicω s := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        fin_cases i
        · exact Submodule.mem_span_singleton_self _
        all_goals (simp [conicType] at hi)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle h)
      have hx : e s = toC3.symm (c • conicω s) := by rw [hc, LinearEquiv.symm_apply_apply]
      have h1 := hsq _ (norm_lt_one_of_mem_unitDisc s)
      simp only [Pi.mul_apply, Function.comp_apply, hGdef, hx, ψ, LinearMap.coe_comp,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.proj_apply, map_smul,
        Pi.smul_apply, smul_eq_mul]
      rw [show φ (toC3.symm (conicω s)) = χ (conicω s) from rfl]
      field_simp
      simp [conicω]
    rw [heq.mfderiv_eq, (hF.mul hGv).mfderiv]
    have hG0 : (G ∘ Subtype.val) s₀ = 0 := by simp [hGdef, hω]
    rw [hG0]
    refine ContinuousLinearMap.ext fun v => ?_
    change ψ (e s₀) * (0 : ℂ) +
      (0 : ℂ) * (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun s => ψ (e s)) s₀) v = 0
    simp
  · apply mfderiv_eq_zero_of_eventuallyEq_zero
    filter_upwards [he] with s hs
    have h := ofFrame_filtration_le hs
    have hbot : Submodule.span ℂ (conicFrame s '' {i | p ≤ (conicType i).1}) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, hi, rfl⟩
      fin_cases i <;> simp [conicType] at hi <;> omega
    rw [hbot, Submodule.mem_bot] at h
    have : e s = 0 := by rw [← toC3.symm_apply_apply (e s), h, map_zero]
    simp [this]

/-- The vector `(1, i+s, 0)` spanning `V^{1,−1}`. -/
def tiltω (s : ℂ) : Fin 3 → ℂ := ![1, I + s, 0]

/-- The frame `(ω, ω̄, e₃)` of types `(1,−1)`, `(−1,1)`, `(0,0)`. -/
def tiltFrame (s : ℂ) : Fin 3 → Fin 3 → ℂ := ![tiltω s, star (tiltω s), ![0, 0, 1]]

/-- The types of the tilted frame. -/
def tiltType : Fin 3 → ℤ × ℤ := ![(1, -1), (-1, 1), (0, 0)]

theorem tiltFrame_det (s : ℂ) : (Matrix.of (tiltFrame s)).det = conj s - s - 2 * I := by
  simp [Matrix.det_fin_three, tiltFrame, tiltω]
  ring

theorem tiltFrame_linearIndependent {s : ℂ} (hs : conj s - s - 2 * I ≠ 0) :
    LinearIndependent ℂ (tiltFrame s) :=
  Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of (tiltFrame s))
    (by rwa [tiltFrame_det])

theorem tiltFrame_star (s : ℂ) (i : Fin 3) :
    star (tiltFrame s i) ∈
      Submodule.span ℂ (tiltFrame s '' {j | tiltType j = ((tiltType i).2, (tiltType i).1)}) := by
  fin_cases i
  · exact Submodule.subset_span ⟨1, by simp [tiltType], rfl⟩
  · exact Submodule.subset_span ⟨0, by simp [tiltType], by simp [tiltFrame]⟩
  · refine Submodule.subset_span ⟨2, by simp [tiltType], ?_⟩
    funext j
    fin_cases j <;> simp [tiltFrame]

theorem tilt_ne_zero_zero : conj (0 : ℂ) - 0 - 2 * I ≠ 0 := by simp [I_ne_zero]

/-- The family of type `{(1,−1),(0,0),(−1,1)}` on `ℝ³` with `V^{1,−1}_s = ℂ(1, i+s, 0)`,
`V^{0,0} = ℂe₃`, `V^{−1,1}_s = ℂ(1, −i+s̄, 0)`, for `Im s ≠ −1` (elsewhere the structure at `0`). -/
def tiltFamily (s : ℂ) : HodgeStructure ℝ (Fin 3 → ℝ) :=
  if hs : conj s - s - 2 * I ≠ 0 then
    ofFrame (tiltFrame s) tiltType (tiltFrame_linearIndependent hs) (tiltFrame_star s)
  else ofFrame (tiltFrame 0) tiltType (tiltFrame_linearIndependent tilt_ne_zero_zero)
    (tiltFrame_star 0)

/-- Non-instance: the tilted family is not Griffiths transversal at `s = 0`: `ω'(0) = (0,1,0)` is
not in `F⁰_0 = span(ω(0), e₃)`. -/
theorem not_isGriffithsTransversal_tiltFamily : ¬ IsGriffithsTransversal 𝓘(ℂ) tiltFamily := by
  intro hT
  have hU : ∀ᶠ s in 𝓝 (0 : ℂ), conj s - s - 2 * I ≠ 0 :=
    (((Complex.continuous_conj.sub continuous_id).sub continuous_const).continuousAt
      (x := (0 : ℂ))).eventually_ne tilt_ne_zero_zero
  set χ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 1 - I • LinearMap.proj 0 with hχ
  have h := hT 1 0 (fun s => toC3.symm (tiltω s)) ?ev ?diff (χ ∘ₗ toC3.toLinearMap) ?kill
  · have hfun : (fun s : ℂ => (χ ∘ₗ toC3.toLinearMap) (toC3.symm (tiltω s))) = id := by
      funext s
      simp [χ, tiltω]
    rw [hfun, mfderiv_id] at h
    have h1 : (1 : ℂ) = 0 := DFunLike.congr_fun h (1 : ℂ)
    exact one_ne_zero h1
  case ev =>
    filter_upwards [hU] with s hs
    simp only [tiltFamily, dif_pos hs]
    exact component_le_filtration _ (by simp [tiltType]) (ofFrame_mem_component 0)
  case diff =>
    intro ψ
    rw [mdifferentiableAt_iff_differentiableAt]
    have hω : DifferentiableAt ℂ tiltω 0 :=
      differentiableAt_pi.2 fun i => by fin_cases i <;> (simp [tiltω]; try fun_prop)
    exact (LinearMap.toContinuousLinearMap (ψ ∘ₗ toC3.symm.toLinearMap)).differentiableAt.comp
      _ hω
  case kill =>
    intro x hx
    simp only [tiltFamily, dif_pos tilt_ne_zero_zero] at hx
    have h := ofFrame_filtration_le hx
    have hle : Submodule.span ℂ (tiltFrame 0 '' {i | 1 - 1 ≤ (tiltType i).1}) ≤
        LinearMap.ker χ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      fin_cases i <;> simp [tiltType, tiltFrame, tiltω, χ] at hi ⊢
    exact hle h

end Families

section AlgebraicSubgroup

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem mem_points (G : AlgebraicSubgroup k V) (A : Type u) [CommRing A] [Algebra k A]
    (g : GeneralLinearGroup A (A ⊗[k] V)) : g ∈ G.points A ↔ g ∈ zeroLocus V G.equations A :=
  Iff.rfl

variable (k V) in
/-- The equations `x_{ij} = δ_{ij}` of the trivial subgroup. -/
def trivialEquations : Set (MvPolynomial (ChooseBasisIndex k V × ChooseBasisIndex k V) k) :=
  Set.range fun ij => MvPolynomial.X ij - MvPolynomial.C (Finsupp.single ij.2 (1 : k) ij.1)

theorem mem_trivial_iff (A : Type u) [CommRing A] [Algebra k A]
    (g : GeneralLinearGroup A (A ⊗[k] V)) : g ∈ zeroLocus V (trivialEquations k V) A ↔ g = 1 := by
  set b := Algebra.TensorProduct.basis A (chooseBasis k V)
  have key : g ∈ zeroLocus V (trivialEquations k V) A ↔
      ∀ i j, coord A g (i, j) = b.repr (b j) i := by
    simp only [zeroLocus, trivialEquations, Set.mem_ofPred_eq, Set.forall_mem_range, map_sub,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero, Prod.forall, b.repr_self,
      Finsupp.single_apply]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    split_ifs <;> simp
  rw [key]
  constructor
  · intro hg
    exact Units.ext (b.ext fun j => b.ext_elem fun i => hg i j)
  · rintro rfl i j
    rfl

variable (k V) in
/-- The trivial algebraic subgroup `{1} ⊆ GL(V)`. -/
def trivialSubgroup : AlgebraicSubgroup k V where
  equations := trivialEquations k V
  one_mem A _ _ := (mem_trivial_iff A 1).2 rfl
  mul_mem A _ _ g g' hg hg' := (mem_trivial_iff A _).2 (by
    rw [(mem_trivial_iff A g).1 hg, (mem_trivial_iff A g').1 hg', mul_one])
  inv_mem A _ _ g hg := (mem_trivial_iff A _).2 (by rw [(mem_trivial_iff A g).1 hg, inv_one])

variable (k V) in
/-- The algebraic subgroup `GL(V) ⊆ GL(V)`, with no equations. -/
def fullSubgroup : AlgebraicSubgroup k V where
  equations := ∅
  one_mem _ _ _ _ hf := hf.elim
  mul_mem _ _ _ _ _ _ _ _ hf := hf.elim
  inv_mem _ _ _ _ _ _ hf := hf.elim

theorem coord_baseChange (A : Type u) [CommRing A] [Algebra k A] (e : V ≃ₗ[k] V)
    (ij : ChooseBasisIndex k V × ChooseBasisIndex k V) :
    coord A (ofLinearEquiv (e.baseChange k A V V)) ij =
      algebraMap k A ((chooseBasis k V).repr (e (chooseBasis k V ij.2)) ij.1) := by
  simp [coord, Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_repr_tmul]

/-- `H(k) → H(A)`: base change preserves the points. -/
theorem mem_points_baseChange (G : AlgebraicSubgroup k V) (A : Type u) [CommRing A] [Algebra k A]
    {e : V ≃ₗ[k] V} (he : ofLinearEquiv (e.baseChange k k V V) ∈ G.points k) :
    ofLinearEquiv (e.baseChange k A V V) ∈ G.points A := by
  intro f hf
  have hc : coord A (ofLinearEquiv (e.baseChange k A V V)) =
      algebraMap k A ∘ coord k (ofLinearEquiv (e.baseChange k k V V)) :=
    funext fun ij => by simp only [Function.comp_apply, coord_baseChange, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [hc, MvPolynomial.aeval_algebraMap_apply, he f hf, map_zero]

end AlgebraicSubgroup

section MumfordTate

variable {V : Type v} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Defining property: `h_ℂ(𝕊(ℂ)) ⊆ MT(h)(ℂ)`, i.e. `h` factors through `MT(h)_ℝ`. -/
theorem hodgeActionC_mem_mumfordTateGroup (h : HodgeStructure ℚ V) (z : ℂˣ × ℂˣ) :
    h.hodgeActionC z ∈ h.mumfordTateGroup.points ℂ :=
  fun _ ⟨_, hG, hf⟩ => hG z _ hf

/-- Degenerate case: the trivial Hodge structure of type `(0,0)` has trivial Mumford–Tate group
(`MT(A) = {1}`), not `GL(V)`. -/
theorem mem_mumfordTateGroup_pureOfType_zero_iff (A : Type) [CommRing A] [Algebra ℚ A]
    (g : GeneralLinearGroup A (A ⊗[ℚ] V)) :
    g ∈ (pureOfType ℚ V 0).mumfordTateGroup.points A ↔ g = 1 := by
  refine ⟨fun hg => (mem_trivial_iff A g).1 fun f hf => hg f ⟨trivialSubgroup ℚ V, ?_, hf⟩,
    fun hg => hg ▸ Subgroup.one_mem _⟩
  intro z
  show _ ∈ zeroLocus V (trivialEquations ℚ V) ℂ
  rw [mem_trivial_iff]
  refine Units.ext (LinearMap.ext fun x => ?_)
  rw [hodgeActionC_apply_of_mem _ z (p := 0) (q := 0) (by simp [pureOfType])]
  simp

end MumfordTate

section HStructure

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {W : Type w} [AddCommGroup W] [Module k W]

open AlgebraicSubgroup

/-- Characterisation: for the trivial group an `H`-structure is a single isomorphism, the orbit of
`t` being `{t}`. -/
theorem mem_orbit_trivialSubgroup_iff (t t' : V ≃ₗ[k] W) :
    t' ∈ (trivialSubgroup k V).orbit t ↔ t' = t := by
  change _ ∈ zeroLocus V (trivialEquations k V) k ↔ _
  rw [mem_trivial_iff]
  constructor
  · intro h1
    ext v
    have := congrArg (fun g : GeneralLinearGroup k (k ⊗[k] V) =>
      TensorProduct.lid k V ((g : Module.End k (k ⊗[k] V)) (1 ⊗ₜ v))) h1
    exact t.symm.injective (by simpa using this)
  · rintro rfl
    refine Units.ext (LinearMap.ext fun x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp
    | add x y hx hy => simp only [map_add, hx, hy]

/-- For `H = GL(V)` there is exactly one `H`-structure on `W` (no structure). -/
theorem subsingleton_hStructure_fullSubgroup :
    Subsingleton ((fullSubgroup k V).HStructure W) := by
  have huniv : ∀ t : V ≃ₗ[k] W, (fullSubgroup k V).orbit t = Set.univ := fun t =>
    Set.eq_univ_of_forall fun _ _ hf => hf.elim
  refine ⟨fun ⟨T₁, t₁, h₁⟩ ⟨T₂, t₂, h₂⟩ => ?_⟩
  subst h₁ h₂
  simp only [huniv]

/-- `t_A⁻¹` is a permitted isomorphism for the `H`-structure of `t`, for every `H` and `A`. -/
theorem symm_baseChange_mem_permittedIsom (H : AlgebraicSubgroup k V) (t : V ≃ₗ[k] W)
    (A : Type u) [CommRing A] [Algebra k A] :
    (t.baseChange k A V W).symm ∈ (HStructure.ofIso H t).permittedIsom A := by
  intro t' ht'
  rw [← LinearEquiv.baseChange_symm, ← LinearEquiv.baseChange_trans]
  exact mem_points_baseChange H A ht'

/-- Non-instance: for the trivial group, `t_A⁻¹` is the only permitted isomorphism. -/
theorem mem_permittedIsom_trivialSubgroup_iff (t : V ≃ₗ[k] W) (A : Type u) [CommRing A]
    [Algebra k A] (κ : A ⊗[k] W ≃ₗ[A] A ⊗[k] V) :
    κ ∈ (HStructure.ofIso (trivialSubgroup k V) t).permittedIsom A ↔
      κ = (t.baseChange k A V W).symm := by
  refine ⟨fun hκ => ?_, fun hκ => hκ ▸ symm_baseChange_mem_permittedIsom _ t A⟩
  have h1 := (mem_trivial_iff A _).1 (hκ t ((mem_orbit_trivialSubgroup_iff t t).2 rfl))
  ext x
  have := congrArg (fun g : GeneralLinearGroup A (A ⊗[k] V) =>
    (g : Module.End A (A ⊗[k] V)) ((t.baseChange k A V W).symm x)) h1
  simpa using this

/-- `t` lies in its own class. -/
theorem self_mem_orbit (H : AlgebraicSubgroup k V) (t : V ≃ₗ[k] W) : t ∈ H.orbit t := by
  change ofLinearEquiv ((t.trans t.symm).baseChange k k V V) ∈ H.points k
  convert (H.points k).one_mem
  refine Units.ext (LinearMap.ext fun x => ?_)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp
  | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

variable [FiniteDimensional k W]

/-- `g ∈ (t H t⁻¹)(A)` iff `t_A⁻¹ g t_A ∈ H(A)`. -/
theorem mem_transport_points_iff (H : AlgebraicSubgroup k V) (t : V ≃ₗ[k] W) (A : Type u)
    [CommRing A] [Algebra k A] (g : GeneralLinearGroup A (A ⊗[k] W)) :
    g ∈ (H.transport t).points A ↔
      (congrLinearEquiv (t.baseChange k A V W)).symm g ∈ H.points A := by
  change g ∈ zeroLocus W (MvPolynomial.bind₁ (conjEntry t) '' H.equations) A ↔ _
  have hc : (fun ij => MvPolynomial.aeval (coord A g) (conjEntry t ij)) =
      coord A ((congrLinearEquiv (t.baseChange k A V W)).symm g) := by
    funext ij
    have hg : ((congrLinearEquiv (t.baseChange k A V W)).symm g : Module.End A (A ⊗[k] V)) =
        (t.symm.toLinearMap.baseChange A ∘ₗ (g : Module.End A (A ⊗[k] W))) ∘ₗ
          t.toLinearMap.baseChange A := by
      ext v
      simp only [congrLinearEquiv_symm, congrLinearEquiv_apply, LinearEquiv.symm_symm,
        ← LinearEquiv.baseChange_symm]
      rfl
    rw [coord, ← LinearMap.toMatrix_apply, hg,
      LinearMap.toMatrix_comp (v₂ := Algebra.TensorProduct.basis A (chooseBasis k W)),
      LinearMap.toMatrix_comp (v₂ := Algebra.TensorProduct.basis A (chooseBasis k W)),
      LinearMap.toMatrix_baseChange, LinearMap.toMatrix_baseChange]
    simp only [Matrix.mul_apply, Matrix.map_apply, conjEntry, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, coord, LinearMap.toMatrix_apply]
  simp only [zeroLocus, Set.mem_ofPred_eq, Set.forall_mem_image, MvPolynomial.aeval_bind₁, hc]
  rfl

/-- `(t H t⁻¹)(A) = t_A H(A) t_A⁻¹`. -/
theorem transport_points_eq (H : AlgebraicSubgroup k V) (t : V ≃ₗ[k] W) (A : Type u)
    [CommRing A] [Algebra k A] :
    (H.transport t).points A =
      (H.points A).map (congrLinearEquiv (t.baseChange k A V W)).toMonoidHom := by
  ext g
  rw [mem_transport_points_iff, Subgroup.mem_map_equiv]

omit [FiniteDimensional k W] in
/-- `t'_A H(A) t'_A⁻¹ = t_A H(A) t_A⁻¹` for `t'` in the class of `t`. -/
theorem map_congr_eq_of_mem_orbit (H : AlgebraicSubgroup k V) {t t' : V ≃ₗ[k] W}
    (ht' : t' ∈ H.orbit t) (A : Type u) [CommRing A] [Algebra k A] :
    (H.points A).map (congrLinearEquiv (t'.baseChange k A V W)).toMonoidHom =
      (H.points A).map (congrLinearEquiv (t.baseChange k A V W)).toMonoidHom := by
  set e := (t'.trans t.symm).baseChange k A V V
  have hv : ofLinearEquiv e ∈ H.points A := mem_points_baseChange H A ht'
  have ht'A : t'.baseChange k A V W = e.trans (t.baseChange k A V W) := by
    rw [← LinearEquiv.baseChange_trans]
    congr 1
    ext v
    simp
  ext g
  have heq : (congrLinearEquiv (t'.baseChange k A V W)).symm g =
      (ofLinearEquiv e)⁻¹ * (congrLinearEquiv (t.baseChange k A V W)).symm g * ofLinearEquiv e := by
    rw [ht'A]
    refine Units.ext (LinearMap.ext fun x => ?_)
    simp [congrLinearEquiv_apply, ← ofLinearEquiv_inv]
  rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, heq]
  constructor
  · intro h
    have := (H.points A).mul_mem ((H.points A).mul_mem hv h) ((H.points A).inv_mem hv)
    simpa [mul_assoc] using this
  · intro h
    exact (H.points A).mul_mem ((H.points A).mul_mem ((H.points A).inv_mem hv) h) hv

/-- Characterisation: `H_W(A) = t_A H(A) t_A⁻¹` for every `t` in the class (so `H_W` is neither
`GL(W)` nor a group depending on the representative). -/
theorem group_points_eq {H : AlgebraicSubgroup k V} (τ : H.HStructure W) {t : V ≃ₗ[k] W}
    (ht : t ∈ τ.isos) (A : Type u) [CommRing A] [Algebra k A] :
    τ.group.points A = (H.points A).map (congrLinearEquiv (t.baseChange k A V W)).toMonoidHom := by
  have ht' : t ∈ H.orbit τ.exists_eq_orbit.choose := by
    rw [← τ.exists_eq_orbit.choose_spec]
    exact ht
  unfold HStructure.group
  rw [transport_points_eq, map_congr_eq_of_mem_orbit H ht']

/-- `t_A H(A) t_A⁻¹ ⊆ H_W(A)` for the `H`-structure of `t`: `H_W` is computed from the class. -/
theorem congrLinearEquiv_mem_group (H : AlgebraicSubgroup k V) (t : V ≃ₗ[k] W) (A : Type u)
    [CommRing A] [Algebra k A] {g : GeneralLinearGroup A (A ⊗[k] V)} (hg : g ∈ H.points A) :
    congrLinearEquiv (t.baseChange k A V W) g ∈ (HStructure.ofIso H t).group.points A := by
  rw [group_points_eq _ (self_mem_orbit H t)]
  exact Subgroup.mem_map_of_mem _ hg

end HStructure

section Scalar

variable (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The equations `x_{ij} = 0` (`i ≠ j`) and `x_{ii} - x_{jj} = 0` of the scalar matrices. -/
def scalarEquations : Set (MvPolynomial (ChooseBasisIndex k V × ChooseBasisIndex k V) k) :=
  {f | ∃ ij : ChooseBasisIndex k V × ChooseBasisIndex k V,
    (ij.1 ≠ ij.2 ∧ f = MvPolynomial.X ij) ∨
      f = MvPolynomial.X (ij.1, ij.1) - MvPolynomial.X (ij.2, ij.2)}

/-- A scalar matrix: diagonal with constant diagonal. -/
def IsScalarMatrix {ι R : Type*} [Zero R] (M : Matrix ι ι R) : Prop :=
  M.IsDiag ∧ ∀ i j, M i i = M j j

variable {k V}

theorem coord_eq_toMatrix (A : Type u) [CommRing A] [Algebra k A]
    (g : GeneralLinearGroup A (A ⊗[k] V)) (ij : ChooseBasisIndex k V × ChooseBasisIndex k V) :
    coord A g ij = LinearMap.toMatrix (Algebra.TensorProduct.basis A (chooseBasis k V))
      (Algebra.TensorProduct.basis A (chooseBasis k V)) (g : Module.End A (A ⊗[k] V)) ij.1 ij.2 :=
  (LinearMap.toMatrix_apply _ _ _ _ _).symm

theorem mem_scalar_iff (A : Type u) [CommRing A] [Algebra k A]
    (g : GeneralLinearGroup A (A ⊗[k] V)) :
    g ∈ zeroLocus V (scalarEquations k V) A ↔
      IsScalarMatrix (LinearMap.toMatrix (Algebra.TensorProduct.basis A (chooseBasis k V))
        (Algebra.TensorProduct.basis A (chooseBasis k V)) (g : Module.End A (A ⊗[k] V))) := by
  constructor
  · intro hg
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · have := hg _ ⟨(i, j), Or.inl ⟨hij, rfl⟩⟩
      rwa [MvPolynomial.aeval_X, coord_eq_toMatrix] at this
    · have := hg _ ⟨(i, j), Or.inr rfl⟩
      rwa [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, sub_eq_zero, coord_eq_toMatrix,
        coord_eq_toMatrix] at this
  · rintro ⟨hd, hc⟩ f ⟨ij, (⟨hij, rfl⟩ | rfl)⟩
    · rw [MvPolynomial.aeval_X, coord_eq_toMatrix]
      exact hd hij
    · rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, sub_eq_zero, coord_eq_toMatrix,
        coord_eq_toMatrix]
      exact hc _ _

theorem IsScalarMatrix.eq_diagonal {ι R : Type*} [DecidableEq ι] [Zero R] {M : Matrix ι ι R}
    (hM : IsScalarMatrix M) : M = Matrix.diagonal (Matrix.diag M) :=
  hM.1.diagonal_diag.symm

theorem isScalarMatrix_diagonal {ι R : Type*} [DecidableEq ι] [Zero R] (d : ι → R)
    (hd : ∀ i j, d i = d j) : IsScalarMatrix (Matrix.diagonal d) :=
  ⟨Matrix.isDiag_diagonal d, fun i j => by simp [hd i j]⟩

variable (k V) in
/-- The scalar torus `𝔾_m ⊆ GL(V)`: `H(A) = Aˣ · 1`. -/
def scalarSubgroup : LinearMap.GeneralLinearGroup.AlgebraicSubgroup k V where
  equations := scalarEquations k V
  one_mem A _ _ := (mem_scalar_iff A 1).2 (by
    rw [Units.val_one, LinearMap.toMatrix_one]
    exact ⟨Matrix.isDiag_one, fun i j => by simp⟩)
  mul_mem A _ _ g g' hg hg' := by
    rw [mem_scalar_iff] at hg hg' ⊢
    rw [Units.val_mul, LinearMap.toMatrix_mul, hg.eq_diagonal, hg'.eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact isScalarMatrix_diagonal _ fun i j => by simp [hg.2 i j, hg'.2 i j]
  inv_mem A _ _ g hg := by
    rw [mem_scalar_iff] at hg ⊢
    set b := Algebra.TensorProduct.basis A (chooseBasis k V)
    set M := LinearMap.toMatrix b b g.val
    set N := LinearMap.toMatrix b b (g⁻¹ : GeneralLinearGroup A (A ⊗[k] V)).val
    have h1 : N * Matrix.diagonal (Matrix.diag M) = 1 := by
      rw [← hg.eq_diagonal, ← LinearMap.toMatrix_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, LinearMap.toMatrix_one]
    have e : ∀ i j, N i j * M j j = (1 : Matrix _ _ A) i j := fun i j => by
      rw [← h1, Matrix.mul_diagonal]
      rfl
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · have e1 := e i j
      have e2 := e i i
      rw [Matrix.one_apply_ne hij, ← hg.2 i j] at e1
      rw [Matrix.one_apply_eq] at e2
      linear_combination (-N i j) * e2 + N i i * e1
    · have e1 := e i i
      have e2 := e j j
      rw [Matrix.one_apply_eq] at e1 e2
      rw [← hg.2 i j] at e2
      linear_combination N j j * e1 - N i i * e2

/-- `H(k)` for the scalar torus: `e ∈ H(k)` iff `e` is a scalar. -/
theorem mem_scalar_baseChange_iff [Nontrivial V] (e : V ≃ₗ[k] V) :
    ofLinearEquiv (e.baseChange k k V V) ∈ zeroLocus V (scalarEquations k V) k ↔
      ∃ c : k, ∀ v, e v = c • v := by
  rw [mem_scalar_iff]
  set b := Algebra.TensorProduct.basis k (chooseBasis k V)
  set g := (ofLinearEquiv (e.baseChange k k V V) : GeneralLinearGroup k (k ⊗[k] V))
  constructor
  · intro hM
    obtain ⟨i₀⟩ : Nonempty (ChooseBasisIndex k V) := inferInstance
    set M := LinearMap.toMatrix b b g.val
    refine ⟨M i₀ i₀, fun v => ?_⟩
    have hg : g.val = M i₀ i₀ • 1 := by
      apply (LinearMap.toMatrix b b).injective
      rw [map_smul, LinearMap.toMatrix_one]
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        exact hM.2 i i₀
      · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
        exact hM.1 hij
    have := congrArg (fun f : Module.End k (k ⊗[k] V) => TensorProduct.lid k V (f (1 ⊗ₜ v))) hg
    simpa [g] using this
  · rintro ⟨c, hc⟩
    have hg : g.val = c • 1 := by
      refine LinearMap.ext fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a v => simp [g, hc, TensorProduct.tmul_smul]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hg, map_smul, LinearMap.toMatrix_one]
    exact ⟨Matrix.isDiag_one.smul c, fun i j => by simp⟩

end Scalar

/-- The scalar torus `𝔾_m ⊆ GL₂` over `ℚ`, the Mumford–Tate group of `ℚ(1) ⊕ ℚ(1)`. -/
def scalarTorusRatTwo : LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℚ (Fin 2 → ℚ) :=
  scalarSubgroup ℚ (Fin 2 → ℚ)

/-- The `𝔾_m`-structure on `ℚ²` given by the identity — the class of isomorphisms
`ℚ² ≃ ℚ²` up to a nonzero scalar. -/
def scalarStructureRatTwo :
    LinearMap.GeneralLinearGroup.AlgebraicSubgroup.HStructure scalarTorusRatTwo (Fin 2 → ℚ) :=
  .ofIso scalarTorusRatTwo (LinearEquiv.refl ℚ (Fin 2 → ℚ))

theorem mem_scalarStructureRatTwo_iff (t : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) :
    t ∈ scalarStructureRatTwo.isos ↔ ∃ c : ℚ, ∀ v, t v = c • v :=
  mem_scalar_baseChange_iff (t.trans (LinearEquiv.refl ℚ _).symm)

/-- Non-degeneracy: the class contains `2 • id ≠ id`, so it is not one isomorphism. -/
theorem smul_two_mem_scalarStructureRatTwo :
    LinearEquiv.smulOfNeZero ℚ (Fin 2 → ℚ) 2 two_ne_zero ∈ scalarStructureRatTwo.isos :=
  (mem_scalarStructureRatTwo_iff _).2 ⟨2, fun _ => rfl⟩

/-- Non-degeneracy: the coordinate swap is not in the class, so it is not every isomorphism. -/
theorem swap_not_mem_scalarStructureRatTwo :
    LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap (0 : Fin 2) 1) ∉ scalarStructureRatTwo.isos := by
  rw [mem_scalarStructureRatTwo_iff]
  rintro ⟨c, hc⟩
  have h := congrFun (hc (Pi.single 0 1)) 1
  have h' := congrFun (hc (Pi.single 0 1)) 0
  simp [LinearEquiv.funCongrLeft_apply] at h h'

end HodgeStructure.MumfordTateSanity
