/-
The equations of data on a cobordism depend smoothly on the metric and the secondary perturbations.
-/
import Canon.Lemmas.ComplementaryLemmas.InstantonFamilies.GradientFamily
import Canon.Lemmas.FloerAnalysis.CR.MatrixSmooth
import Canon.Lemmas.InstantonFloer.CobordismEnds
import Canon.Lemmas.InstantonFloer.OrthogonalStructure

/-!
# The equations of a family of data

The left side of the perturbed equations of anti-self-duality on a cobordism, at a fixed connection
and a fixed point, for data that depend smoothly on a parameter.

## Main results

* `ComplementaryLemmas.contMDiffAt_selfDualPart`: the self-dual part of a fixed 2-form is smooth in the
  parameter if the metric is.
* `ComplementaryLemmas.contMDiffAt_perturbation`: so are the perturbation terms, if the secondary
  perturbations are given by a smooth map to a Banach space of perturbations.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton FloerAnalysis.CR
open Metric (sphere)

noncomputable section

namespace ComplementaryLemmas

/-- The Hodge star of a 2-form at a point depends smoothly on the metric. -/
private theorem contDiffAt_starElectric {M : Fin 4 → Fin 4 → ℝ} (hM : (Matrix.of M).det ≠ 0)
    (e β : Fin 3 → ℍ[ℝ]) (k : Fin 3) :
    ContDiffAt ℝ ∞ (fun M : Fin 4 → Fin 4 → ℝ => starElectric (Matrix.of M) e β k) M := by
  have h1 (i j : Fin 4) : ContDiff ℝ ∞ fun M : Fin 4 → Fin 4 → ℝ => Matrix.of M i j :=
    contDiff_apply_apply ℝ ℝ i j
  have h2 : ContDiffAt ℝ ∞ (fun M : Fin 4 → Fin 4 → ℝ => (Matrix.of M).det) M :=
    (contDiff_matrix_det h1).contDiffAt
  have h3 (i j : Fin 4) : ContDiffAt ℝ ∞ (fun M : Fin 4 → Fin 4 → ℝ => (Matrix.of M)⁻¹ i j) M := by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (h2.inv hM).mul (contDiff_matrix_adjugate h1 i j).contDiffAt
  exact (h2.sqrt hM).smul (ContDiffAt.sum fun l _ =>
    ((((h3 _ _).mul (h3 _ _)).sub ((h3 _ _).mul (h3 _ _))).smul contDiffAt_const).add
      ((((h3 _ _).mul (h3 _ _)).sub ((h3 _ _).mul (h3 _ _))).smul contDiffAt_const))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type} [TopologicalSpace P] [ChartedSpace H P] {γ : P} {t : ℝ}
  {x : ℍ[ℝ]}

/-- The self-dual part of a fixed 2-form at a point is smooth in the parameter if the coefficients
of the metrics are. -/
theorem contMDiffAt_selfDualPart {G : P → Gram4}
    (hG : ∀ μ ν, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun δ => G δ t x μ ν) γ) (h0 : (G γ t x).det ≠ 0)
    (e β : ℝ → Form) (k : Fin 3) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun δ => selfDualPart (G δ) e β t k x) γ :=
  ContMDiffAt.add contMDiffAt_const ((contDiffAt_starElectric (M := fun μ ν => G γ t x μ ν) h0
    (fun l => e t l x) (fun l => β t l x) k).contMDiffAt.comp γ (f := fun δ μ ν => G δ t x μ ν)
      (contMDiffAt_pi_space.2 fun μ => contMDiffAt_pi_space.2 fun ν => hG μ ν))

/-- The gradients of the perturbations of one end, with secondary perturbations that are given by a
smooth map to a Banach space of perturbations, are smooth in the parameter. -/
private theorem contMDiffAt_starTwo {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} {a : AuxData Γ M}
    {f : P → Form → ℝ} {F : ℕ → Form → ℝ} {C : ℕ → ℝ}
    (hF : IsPerturbationSpace Γ.complement a.metric M F C) {w : P → lp (fun _ : ℕ => ℝ) 1}
    (hw : ContMDiff I 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 1) ∞ w)
    (hf : ∀ γ, ∀ B ∈ configurationSpace Γ.complement a.metric M,
      f γ B = ∑' i, w γ i / C i * F i B) {B : Form} {r s : ℝ}
    (hB : s ≠ 0 → B ∈ configurationSpace Γ.complement a.metric M) (hx : x ∈ Γ.complement)
    (k : Fin 3) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun δ => starTwo a.metric (r • variation Γ.complement
      a.perturbation B + s • variation Γ.complement (f δ) B) k x) γ := by
  obtain ⟨-, -, hG, -, -, hM, -⟩ := a.isAdmissible
  by_cases hs : s = 0
  · simp only [hs, zero_smul]
    exact contMDiffAt_const
  · have h1 (d : Fin 3) := (contMDiff_variation hG hM hF hw hf (hB hs) d hx).contMDiffAt (x := γ)
    have h2 (s : ℝ) {g : P → ℍ[ℝ]} (hg : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ g γ) :
        ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun δ => s • g δ) γ :=
      (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun _ => s) γ).smul hg
    exact h2 _ (contMDiffAt_finsetSum fun d _ => h2 _ (contMDiffAt_const.add (h2 s (h1 d))))

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])} {c : P → CobordismData S a₁ a₀}

/-- **The perturbation terms of a family of data** are smooth in the parameter, if the secondary
perturbations of each end are given by a smooth map to a Banach space of perturbations, at every
connection of the slice that lies in the configuration space of the link where the secondary
perturbations act.  The point may lie in the complement of any data `c'` on the same cobordism. -/
theorem contMDiffAt_perturbation {F₁ F₀ : ℕ → Form → ℝ} {C₁ C₀ : ℕ → ℝ}
    (hF₁ : IsPerturbationSpace Γ₁.complement a₁.metric M₁ F₁ C₁)
    (hF₀ : IsPerturbationSpace Γ₀.complement a₀.metric M₀ F₀ C₀)
    {w₁ w₀ : P → lp (fun _ : ℕ => ℝ) 1} (hw₁ : ContMDiff I 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 1) ∞ w₁)
    (hw₀ : ContMDiff I 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 1) ∞ w₀)
    (hc₁ : ∀ δ, ∀ B ∈ configurationSpace Γ₁.complement a₁.metric M₁,
      (c δ).secondary₁ B = ∑' i, w₁ δ i / C₁ i * F₁ i B)
    (hc₀ : ∀ δ, ∀ B ∈ configurationSpace Γ₀.complement a₀.metric M₀,
      (c δ).secondary₀ B = ∑' i, w₀ δ i / C₀ i * F₀ i B) {B : Form}
    (hB₁ : t < 0 → B ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hB₀ : 1 < t → B ∈ configurationSpace Γ₀.complement a₀.metric M₀)
    {c' : CobordismData S a₁ a₀} (hx : x ∈ c'.complement t) (k : Fin 3) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun δ => (c δ).perturbation t B k x) γ := by
  have hb : endBump 0 = 0 := by
    rw [endBump, Real.smoothTransition.zero_of_nonpos (by norm_num), zero_mul]
  by_cases h0 : t ≤ 0
  · simp only [CobordismData.perturbation, endPerturbation, if_pos h0]
    exact contMDiffAt_starTwo hF₁ hw₁ hc₁
      (fun h => hB₁ (h0.lt_of_ne fun h2 => h (by rw [h2, neg_zero, hb])))
        (c'.complement_of_nonpos h0 ▸ hx) k
  · by_cases h1 : 1 ≤ t
    · simp only [CobordismData.perturbation, endPerturbation, if_neg h0, if_pos h1]
      exact contMDiffAt_starTwo hF₀ hw₀ hc₀
        (fun h => hB₀ (h1.lt_of_ne' fun h2 => h (by rw [h2, sub_self, hb])))
          (c'.complement_of_one_le h1 ▸ hx) k
    · simp only [CobordismData.perturbation, endPerturbation, if_neg h0, if_neg h1]
      exact contMDiffAt_const

end ComplementaryLemmas
