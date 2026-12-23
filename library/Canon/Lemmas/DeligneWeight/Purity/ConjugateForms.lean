/-
Conjugates of closed forms and of their residues near a point of a normal crossings divisor.
-/
import Canon.Lemmas.DeligneWeight.Forms.Germ
import Canon.Lemmas.DeligneWeight.Local.Primitive
import Canon.Lemmas.DeligneWeight.Log.ResidueManifold
import Canon.Lemmas.DeligneWeight.Polydisc.Conjugate

/-!
# Conjugates of closed forms and their residues

Near each point, a closed form of degree `m` off a normal crossings divisor is a logarithmic form
with constant coefficients, up to an exact form.  The residues of such a form are constant, and
those of the form with the conjugate coefficients are their conjugates.  So conjugation of closed
forms is `(-1)^m` times the conjugation of their residues.

## Main results

* `FurtherNotions.DeligneWeight.IsCrossingChart.exists_constLogForm`: closed forms near a point.
* `FurtherNotions.DeligneWeight.IsCrossingChart.exists_conj_constLogForm`: their conjugates.
* `FurtherNotions.DeligneWeight.IsResidue.conj_constLogForm`: the residues of these.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d m : ℕ} {T : Finset (Fin d)}

/-! ### The model -/

section

variable {J : Fin m ↪ Fin d} {f : (Fin d → ℂ) [⋀^Fin m]→L[ℂ] ℂ} {u₀ : Fin (d - m) → ℂ}
  {a : (Fin (d - m) → ℂ) → (Fin (d - m) → ℂ) [⋀^Fin 0]→L[ℝ] ℂ}

/-- The **residue of a logarithmic form with constant coefficients** of degree `m` on an
intersection of `m` hyperplanes is the coefficient for these hyperplanes. -/
theorem isResidueAt_constLogForm_iff : IsResidueAt (k := 0) T J (constLogForm T f) a u₀ ↔
    ∀ᶠ u in 𝓝 u₀, ∀ v, a u v = f fun i => Pi.single (J i) 1 := by
  have key (u : Fin (d - m) → ℂ) (g : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin m]→L[ℂ] ℂ)
      (v : Fin 0 → Fin (d - m) → ℂ) :
      residueCoeff (k := 0) J g u v = g (extendCoord J u) fun i => Pi.single (J i) 1 := by
    rw [residueCoeff_apply, mul_zero, pow_zero, one_mul]
    exact congrArg _ (funext fun i => Fin.append_left _ _ i)
  have hf : IsLogCoeffAt T m (constLogForm T f) (fun _ => f) (extendCoord J u₀) :=
    isLogCoeffAt_constLogForm (g := fun _ => f) <| Eventually.of_forall fun z =>
      ⟨differentiableAt_const _, fun v S hS _ =>
        absurd (S.card_le_univ.trans_eq (Fintype.card_fin m)) (by exact_mod_cast hS.not_ge)⟩
  constructor
  · rintro ⟨g, hg, h⟩
    filter_upwards [h, (extendCoord J).continuous.continuousAt.eventually
      (hg.eventuallyEq hf)] with u hu hgu v
    rw [Subsingleton.elim v fun j => anchor (otherIndex T J) u (v j), hu, key, hgu]
  · exact fun h => ⟨fun _ => f, hf, h.mono fun u hu v =>
      (hu _).trans (key u (fun _ => f) v).symm⟩

/-- The residue of the form with the conjugate coefficients is the conjugate one. -/
theorem IsResidueAt.conj_constLogForm (h : IsResidueAt (k := 0) T J (constLogForm T f) a u₀) :
    IsResidueAt (k := 0) T J (constLogForm T (conjCoefficients f)) (fun u => conjForm (a u))
      u₀ := by
  rw [isResidueAt_constLogForm_iff] at h ⊢
  have h1 : (fun i => Pi.single (J i) 1 : Fin m → Fin d → ℂ) =
      fun i l => ((Pi.single (J i) 1 : Fin d → ℝ) l : ℂ) := by
    funext i l
    simp only [Pi.single_apply]
    split_ifs <;> simp
  filter_upwards [h] with u hu v
  rw [conjForm_apply, hu, h1]
  exact (conjCoefficients_apply f fun i => Pi.single (J i) 1).symm

end

/-! ### Manifolds -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M]
  {D : Set M} {x : M}

open MultiplePoint in
/-- The residue of the form that in a crossing chart has the conjugate coefficients. -/
theorem IsResidue.conj_constLogForm {e : OpenPartialHomeomorph M (Fin d → ℂ)}
    (he : IsCrossingChart D e T) {f : (Fin d → ℂ) [⋀^Fin m]→L[ℂ] ℂ} {p : MultiplePoint d D m}
    (hp : p.point ∈ e.source) {η η' : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin m]→L[ℝ] ℂ}
    (hη : ∀ᶠ y in 𝓝 p.point, y ∉ D → η y = ofChart e (constLogForm T f) y)
    (hη' : ∀ᶠ y in 𝓝 p.point, y ∉ D → η' y = ofChart e (constLogForm T (conjCoefficients f)) y)
    {α : (p : MultiplePoint d D m) → TangentSpace (𝓡 (2 * (d - m))) p [⋀^Fin 0]→L[ℝ] ℂ}
    (h : IsResidue (k := 0) η α p) : IsResidue (k := 0) η'
      (fun q => (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (α q)) p := by
  obtain ⟨J, hJ, hS⟩ := exists_contains he p hp
  have h0 := extendCoord_complexSheetChart (p₀ := p) hS
  rw [isResidue_iff hS p] at h ⊢
  have h1 : IsResidueAt (k := 0) T J (constLogForm T f)
      (inChart (complexSheetChart ⟨e, T, he, J, hJ⟩ p) α)
      (complexSheetChart ⟨e, T, he, J, hJ⟩ p p) :=
    h.congr (h0.symm ▸ (he.eventually_eq_ofChart_iff hp).1 hη) (Eventually.of_forall fun _ => rfl)
  refine h1.conj_constLogForm.congr (h0.symm ▸ ?_)
    (Eventually.of_forall fun _ => ContinuousAlternatingMap.ext fun _ => rfl)
  exact ((he.eventually_eq_ofChart_iff hp).1 hη').mono fun z hz hz0 => (hz hz0).symm

variable {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : IsCrossingChart D e T)

include he

/-- A form that in a crossing chart has constant coefficients is logarithmic. -/
theorem IsCrossingChart.isLogFormAt_constLogForm (hx : x ∈ e.source)
    {f : (Fin d → ℂ) [⋀^Fin m]→L[ℂ] ℂ} {η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin m]→L[ℝ] ℂ}
    (hη : ∀ᶠ y in 𝓝 x, y ∉ D → η y = ofChart e (constLogForm T f) y) : IsLogFormAt D m η x :=
  (he.isLogFormAt_iff hx).2 ((isLogAt_constLogForm f _).congr
    (((he.eventually_eq_ofChart_iff hx).1 hη).mono fun _ hz hz0 => (hz hz0).symm))

variable [IsManifold (𝓡 (2 * d)) ∞ M] [T2Space M] {hD : IsNormalCrossings d D}

/-- **Closed forms near a point** of a normal crossings divisor: up to an exact form, a closed form
of degree `m` has constant coefficients in a crossing chart. -/
theorem IsCrossingChart.exists_constLogForm (hx : x ∈ e.source)
    {α : openForms (𝓡 (2 * d)) hD.compl} (hα : α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl m)
    (hdα : openForms.deriv hD.compl α ∈ openForms.vanishing (𝓡 (2 * d)) hD.compl {x}) :
    ∃ f : (Fin d → ℂ) [⋀^Fin m]→L[ℂ] ℂ,
      f.compContinuousLinearMap (coordinates (T.filter fun i => e x i = 0)) = f ∧
      ∃ c ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl m,
        (∀ᶠ y in 𝓝 x, y ∉ D → c.1 m y = ofChart e (constLogForm T f) y) ∧
        ∃ u ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl (m - 1),
          α - (c + openForms.deriv hD.compl u) ∈ openForms.vanishing (𝓡 (2 * d)) hD.compl {x} := by
  cases m with
  | zero =>
    obtain ⟨f, hf⟩ := he.exists_eq_constLogForm hx hα hdα
    exact ⟨f, ContinuousAlternatingMap.ext fun v => congrArg f (Subsingleton.elim _ _), α, hα, hf,
      0, zero_mem _, by simp [zero_mem]⟩
  | succ k =>
    obtain ⟨f, hf, c, hc, hcf, u, hu, h⟩ :=
      he.exists_eq_constLogForm_add hx (by exact_mod_cast hα) hdα
    exact ⟨f, hf, c, by exact_mod_cast hc, hcf, u, by simpa using hu, h⟩

/-- **The conjugate of a logarithmic form with constant coefficients** is, up to a sign and an exact
form, the one with the conjugate coefficients. -/
theorem IsCrossingChart.exists_conj_constLogForm (hx : x ∈ e.source)
    {f : (Fin d → ℂ) [⋀^Fin m]→L[ℂ] ℂ}
    (hf : f.compContinuousLinearMap (coordinates (T.filter fun i => e x i = 0)) = f)
    {c : openForms (𝓡 (2 * d)) hD.compl} (hc : c ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl m)
    (hcf : ∀ᶠ y in 𝓝 x, y ∉ D → c.1 m y = ofChart e (constLogForm T f) y) :
    ∃ c' ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl m,
      (∀ᶠ y in 𝓝 x, y ∉ D → c'.1 m y = ofChart e (constLogForm T (conjCoefficients f)) y) ∧
      ∃ u ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl (m - 1),
        openForms.conj hD.compl c - ((-1 : ℂ) ^ m • c' + openForms.deriv hD.compl u) ∈
          openForms.vanishing (𝓡 (2 * d)) hD.compl {x} := by
  obtain ⟨c', hc', hcf'⟩ := he.exists_openForms hD hx (f := constLogForm T (conjCoefficients f)) <|
    Eventually.of_forall fun z hz => (contDiffOn_constLogForm (x := z) (r := 1) _).contDiffAt
      (isOpen_puncturedPolydisc.mem_nhds ⟨Metric.mem_ball_self one_pos, hz⟩)
  have key : ∃ u ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl (m - 1),
      ∀ᶠ z in 𝓝 (e x), (∀ i ∈ T, z i ≠ 0) → conjForm (constLogForm T f z) =
        (-1 : ℝ) ^ m • constLogForm T (conjCoefficients f) z +
          inChart e ((openForms.deriv hD.compl u).1 m) z := by
    cases m with
    | zero =>
      refine ⟨0, zero_mem _, Eventually.of_forall fun z _ => ?_⟩
      ext v
      have h1 : inChart e ((openForms.deriv hD.compl 0).1 0) z v = 0 := rfl
      rw [conjForm_apply, ContinuousAlternatingMap.add_apply, h1, pow_zero, one_smul, add_zero,
        constLogForm_apply, constLogForm_apply, Subsingleton.elim (fun j => frame T z (v j))
          fun j i => (((0 : Fin 0 → Fin d → ℝ) j i : ℝ) : ℂ), conjCoefficients_apply]
    | succ k =>
      obtain ⟨η, h⟩ := exists_eventually_conjForm_constLogForm_eq T hf
      obtain ⟨u, hu, huη⟩ := he.exists_openForms hD hx (f := η) (h.mono fun z hz h0 => (hz h0).1)
      refine ⟨u, by simpa using hu, ?_⟩
      filter_upwards [h, he.eventually_deriv_eq hx huη] with z hz huz h0
      rw [(hz h0).2, huz h0]
  obtain ⟨u, hu, h⟩ := key
  refine ⟨c', hc', hcf', u, hu, ?_⟩
  have hsub : openForms.conj hD.compl c - ((-1 : ℂ) ^ m • c' + openForms.deriv hD.compl u) ∈
      openForms.ofDegree (𝓡 (2 * d)) hD.compl m := by
    have := openForms.deriv_mem_ofDegree hu
    rw [sub_add_cancel] at this
    exact sub_mem (openForms.conj_mem_ofDegree hc) (add_mem (Submodule.smul_mem _ _ hc') this)
  rw [he.mem_vanishing_iff hx hsub]
  filter_upwards [h, (he.eventually_eq_ofChart_iff hx).1 hcf,
    (he.eventually_eq_ofChart_iff hx).1 hcf'] with z hz hcz hcz' h0
  have h1 : inChart e ((openForms.conj hD.compl c -
      ((-1 : ℂ) ^ m • c' + openForms.deriv hD.compl u)).1 m) z = conjForm (inChart e (c.1 m) z) -
        ((-1 : ℂ) ^ m • inChart e (c'.1 m) z +
          inChart e ((openForms.deriv hD.compl u).1 m) z) := rfl
  rw [h1, hcz h0, hcz' h0, hz h0]
  ext v
  simp

end FurtherNotions.DeligneWeight
