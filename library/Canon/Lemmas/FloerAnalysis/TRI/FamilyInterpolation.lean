/-
Interpolation of families of nearly symmetric structures by weights.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CayleyConvexity
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TamingForm

/-!
# Interpolation of nearly symmetric families

Let `F k`, for `k` in a finite type, be smooth families over a set `D` of parameters of nearly
symmetric structures on a symmetric product, and `c k` smooth non-negative weights on `D` of sum at
most one.  The structures whose deviations from `i` are the sums `∑ c_k μ_k` of those of the `F k`
form a smooth nearly symmetric family for the same data, which is `F k` where `c k` is one and
the other weights are zero.  This gives families over the triangle with prescribed paths at the
vertices, and joins any two families.

## Main results

* `FloerAnalysis.contMDiffOn_interpolatedFamily`: the interpolated family is smooth.
* `FloerAnalysis.isNearlySymmetricPathFor_interpolatedFamily`: it is nearly symmetric.
* `FloerAnalysis.interpolatedFamily_eq`: it takes the prescribed values.
* `FloerAnalysis.contMDiffOn_path_comp`: a path composed with a coordinate is a family.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis.Scaling

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {P : Type*}

/-- The structures whose deviations from `i` are the combinations with weights `c` of those of the
families `F`. -/
noncomputable def interpolatedFamily {ι : Type*} [Fintype ι] (c : ι → P → ℝ)
    (F : ι → P → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    P → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
  fun a x => ofDeviation (E := Fin d → ℂ) (∑ k, c k a • deviation (modelMap (F k a x)))

variable {V : Set (SymmetricProductSpace S d)}
  (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)

include hV hg in
/-- A nearly symmetric structure squares to `-1` and has `J + i` invertible at every point. -/
theorem isUnit_add_mulI_of_nearlySymmetric
    {J : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J)
    (x : SymmetricProductSpace S d) :
    modelMap (J x) * modelMap (J x) = -1 ∧ IsUnit (modelMap (J x) + mulI (Fin d → ℂ)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨ContinuousLinearMap.ext fun v => hJ.1.1 0 h0 x v, ?_⟩
  by_cases hx : x ∈ V
  · have hxJ : modelMap (J x) = mulI (Fin d → ℂ) :=
      ContinuousLinearMap.ext (hJ.2.1 0 h0 x hx)
    refine isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    rw [hxJ] at hv
    have h2 : (2 * Complex.I) • v = 0 := by rw [mul_smul, two_smul]; exact hv
    exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    obtain ⟨B, -, -, hp, hB, -⟩ := exists_form hV hg hJ h0 hx
    exact isUnit_add_mulI_of_pos B hp hB.2

variable {ι : Type*} [Fintype ι] {c : ι → P → ℝ}
  {F : ι → P → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

include hV hg in
/-- The combined deviation leaves `1 + μ` invertible; off `V` it anticommutes with `i` and shrinks
the taming form. -/
theorem combination_properties {a : P}
    (hF : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F k a)
    (hc : ∀ k, 0 ≤ c k a) (hsum : ∑ k, c k a ≤ 1) (x : SymmetricProductSpace S d) :
    IsUnit (1 + ∑ k, c k a • deviation (modelMap (F k a x))) ∧
      ∀ p : Fin d → S, SymmetricProductSpace.mk p = x → x ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
        mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p w =
          ofDeviation (∑ k, c k a • deviation (modelMap (F k a x)))
            (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v) →
        0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  by_cases hx : x ∈ V
  · refine ⟨?_, fun _ _ h => absurd hx h⟩
    have hzero : ∀ k, deviation (modelMap (F k a x)) = 0 := fun k => by
      rw [show modelMap (F k a x) = mulI (Fin d → ℂ) from
        ContinuousLinearMap.ext ((hF k).2.1 0 h0 x hx), deviation_mulI]
    simp [hzero]
  have key : ∀ p : Fin d → S, SymmetricProductSpace.mk p = x →
      IsUnit (1 + ∑ k, c k a • deviation (modelMap (F k a x))) ∧ ∀ v w : Fin d → ℂ, v ≠ 0 →
        mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p w =
          ofDeviation (∑ k, c k a • deviation (modelMap (F k a x)))
            (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v) →
        0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
    rintro p rfl
    have hinj : Function.Injective p := by_contra fun h => hx (hV ⟨p, h, rfl⟩)
    obtain ⟨B, hs, hI, hp, hiff⟩ := exists_tamingForm g hg hinj
    have htame : ∀ k b, b ≠ 0 →
        0 < B (Complex.I • b) (modelMap (F k a (SymmetricProductSpace.mk p)) b) := fun k =>
      (hiff _).2 fun v w hv hw => (hF k).2.2 0 h0 p hx v w hv hw
    have hsq := fun k => (isUnit_add_mulI_of_nearlySymmetric hV hg (hF k)
      (SymmetricProductSpace.mk p)).1
    have hlt : ∀ b, b ≠ 0 →
        B ((∑ k, c k a • deviation (modelMap (F k a (SymmetricProductSpace.mk p)))) b)
          ((∑ k, c k a • deviation (modelMap (F k a (SymmetricProductSpace.mk p)))) b) < B b b :=
      fun b hb => combination_lt B hs Finset.univ hp (fun k _ => hc k) hsum
        (fun k _ b hb => deviation_lt B hs hI hp (hsq k) (htame k) hb) hb
    refine ⟨isUnit_one_add_of_lt B hlt, (hiff _).1 fun b hb =>
      ofDeviation_pos B hs hI (combination_anticomm Finset.univ fun k _ => ?_) hlt hb⟩
    exact mulI_mul_deviation (hsq k) (isUnit_add_mulI_of_pos B hp (htame k))
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨(key p hp).1, fun p hp _ => (key p hp).2⟩

include hV hg in
/-- Where one weight is one and the others vanish the interpolated family is that family. -/
theorem interpolatedFamily_eq {a : P} {k : ι}
    (hF : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F k a)
    (h1 : c k a = 1) (h0 : ∀ j, j ≠ k → c j a = 0) : interpolatedFamily c F a = F k a := by
  funext x
  obtain ⟨hsq, hu⟩ := isUnit_add_mulI_of_nearlySymmetric hV hg hF x
  show ofDeviation (∑ j, c j a • deviation (modelMap (F j a x))) = _
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [h0 j hj, zero_smul])
    (fun h => absurd (Finset.mem_univ k) h), h1, one_smul, ofDeviation_deviation hsq hu]

include hV hg in
/-- In a chart the coefficients of the interpolated family are the combination, by deviations,
of those of the families. -/
theorem coefficients_interpolatedFamily {D : Set P}
    (hF : ∀ k, ∀ a ∈ D, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F k a)
    (hc : ∀ k, ∀ a ∈ D, 0 ≤ c k a) (hsum : ∀ a ∈ D, ∑ k, c k a ≤ 1)
    (x₀ : SymmetricProductSpace S d) {q : P × (Fin d → ℂ)}
    (hq : q ∈ D ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    let C : ι → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun k =>
      coefficients (fun _ => F k q.1) x₀ (0, q.2)
    (∀ k, IsUnit (C k + mulI (Fin d → ℂ))) ∧
      IsUnit (1 + ∑ k, c k q.1 • deviation (C k)) ∧
      coefficients (fun _ => interpolatedFamily c F q.1) x₀ ((0 : ℝ), q.2) =
        ofDeviation (∑ k, c k q.1 • deviation (C k)) := by
  intro C
  obtain ⟨a, y⟩ := q
  obtain ⟨ha, hy⟩ := hq
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hφ
  obtain ⟨u, hcomm, hcoef⟩ := exists_chartUnit x₀ hy
  set x := φ.symm y with hx
  have hu := fun k => (isUnit_add_mulI_of_nearlySymmetric hV hg (hF k a ha) x).2
  have hC : ∀ k, C k = (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * modelMap (F k a x) *
      (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := fun k => hcoef (fun _ => F k a) 0
  have hsum' : ∑ k, c k a • deviation (C k) =
      (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * (∑ k, c k a • deviation (modelMap (F k a x))) *
        (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [hC, deviation_conj u hcomm (hu k), mul_smul_comm, smul_mul_assoc]
  have hunit := (combination_properties hV hg (fun k => hF k a ha) (fun k => hc k a ha)
    (hsum a ha) x).1
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [hC, ← conj_mulI u hcomm, ← add_mul, ← mul_add]
    exact (u.isUnit.mul (hu k)).mul u⁻¹.isUnit
  · rw [hsum']
    conv => congr; congr; rw [show (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * 1 * (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) by
        rw [mul_one, u.mul_inv]]
    rw [← add_mul, ← mul_add]
    exact (u.isUnit.mul hunit).mul u⁻¹.isUnit
  · rw [hsum', ofDeviation_conj u hcomm hunit]
    exact hcoef (fun _ => interpolatedFamily c F a) 0

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P}

include hV hg in
/-- **The interpolated family is smooth.** -/
theorem contMDiffOn_interpolatedFamily
    (hFs : ∀ k, ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, F k a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (D ×ˢ univ))
    (hF : ∀ k, ∀ a ∈ D, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F k a)
    (hcs : ∀ k, ContDiffOn ℝ ∞ (c k) D) (hc : ∀ k, ∀ a ∈ D, 0 ≤ c k a)
    (hsum : ∀ a ∈ D, ∑ k, c k a ≤ 1) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, interpolatedFamily c F a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (D ×ˢ univ) := by
  refine contMDiffOn_of_coefficients_param fun x₀ => ?_
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hφ
  let C : ι → P × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun k q =>
    coefficients (fun _ => F k q.1) x₀ (0, q.2)
  have hform := fun q (hq : q ∈ D ×ˢ φ.target) =>
    coefficients_interpolatedFamily hV hg hF hc hsum x₀ hq
  intro q hq
  have hμ : ContDiffWithinAt ℝ ∞ (fun q => ∑ k, c k q.1 • deviation (C k q))
      (D ×ˢ φ.target) q := by
    refine ContDiffWithinAt.sum fun k _ => ((hcs k).comp contDiff_fst.contDiffOn
      (fun r hr => hr.1) q hq).smul ?_
    exact (contDiffAt_deviation ((hform q hq).1 k)).comp_contDiffWithinAt q
      (contDiffOn_coefficients_family (J := F k) (hFs k) x₀ q hq)
  exact (ContDiffAt.comp_contDiffWithinAt (g := ofDeviation (E := Fin d → ℂ)) q
    (contDiffAt_ofDeviation (hform q hq).2.1) hμ).congr
    (fun r hr => (hform r hr).2.2) (hform q hq).2.2

include hV hg in
/-- **The interpolated family is nearly symmetric at every parameter.** -/
theorem isNearlySymmetricPathFor_interpolatedFamily
    (hFs : ∀ k, ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, F k a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (D ×ˢ univ))
    (hF : ∀ k, ∀ a ∈ D, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F k a)
    (hcs : ∀ k, ContDiffOn ℝ ∞ (c k) D) (hc : ∀ k, ∀ a ∈ D, 0 ≤ c k a)
    (hsum : ∀ a ∈ D, ∑ k, c k a ≤ 1) {a : P} (ha : a ∈ D) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      fun _ => interpolatedFamily c F a := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hprop := combination_properties hV hg (fun k => hF k a ha) (fun k => hc k a ha) (hsum a ha)
  refine ⟨⟨fun s _ x v => ?_, ?_⟩, fun s _ x hx v => ?_, fun s _ p hp => (hprop _).2 p rfl hp⟩
  · exact ContinuousLinearMap.ext_iff.1 (ofDeviation_mul_self (hprop x).1) v
  · exact (contMDiffOn_interpolatedFamily hV hg hFs hF hcs hc hsum).comp
      (contMDiff_const.prodMk contMDiff_snd).contMDiffOn fun q _ => ⟨ha, mem_univ _⟩
  · have hzero : ∀ k, deviation (modelMap (F k a x)) = 0 := fun k => by
      rw [show modelMap (F k a x) = mulI (Fin d → ℂ) from
        ContinuousLinearMap.ext ((hF k a ha).2.1 0 h0 x hx), deviation_mulI]
    show ofDeviation (∑ k, c k a • deviation (modelMap (F k a x))) v = _
    simp [hzero, ofDeviation_zero]

/-- A path composed with a smooth coordinate with values in `[0, 1]` is a smooth family. -/
theorem contMDiffOn_path_comp
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {σ : P → ℝ} (hσ : ContDiffOn ℝ ∞ σ D)
    (hσ01 : MapsTo σ D (Icc 0 1)) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, J (σ a.1) a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (D ×ˢ univ) :=
  hJ.2.comp ((hσ.contMDiffOn.comp contMDiffOn_fst fun _ h => h.1).prodMk contMDiffOn_snd)
    fun _ h => ⟨hσ01 h.1, mem_univ _⟩

/-- The field of a nearly symmetric path at a parameter in `[0, 1]` is nearly symmetric. -/
theorem isNearlySymmetricPathFor_const {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J r :=
  ⟨⟨fun _ _ => hJ.1.1 r hr, hJ.1.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
      fun _ _ => ⟨hr, mem_univ _⟩⟩, fun _ _ => hJ.2.1 r hr, fun _ _ => hJ.2.2 r hr⟩

end FloerAnalysis
