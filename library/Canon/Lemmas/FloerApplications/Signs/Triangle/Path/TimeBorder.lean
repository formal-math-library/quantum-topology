/-
Borders by the column of the time for a path of structures over the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.ColumnBorder
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.NearSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Path.TimeColumn
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularTransport

/-!
# Borders by the column of the time

For a path of structures over the triangle the linearised equation at a time and a section is
completed by a form in the time and the section.  Where the completion is a bijection the column of
the time and the form are a framing, with a sign that is constant near the time and the section.

## Main definitions

* `FarFloer.Signs.IsTrianglePath`: the paths of structures.
* `FarFloer.Signs.timeBorder`: the borders.
* `FarFloer.Signs.IsCompletion`: the forms that complete the linearised equation.

## Main results

* `FarFloer.Signs.isFraming_timeBorder`: framings.
* `FarFloer.Signs.eventually_sign_timeBorder_eq`: the constancy of the sign.
* `FarFloer.Signs.kernel_pathEquation_mem`: solutions of the linearised equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation (bordered)
open FarFloer.ContactIndependence (triangleOperator triangleSections triangleTargets triangleForms
  IsOverTriangle TriangleDeterminantOrientation)

noncomputable section

namespace FarFloer.Signs

/-- A bordered extension by one vector and one form, as a map of pairs. -/
theorem bijective_bordered_one_iff {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : W →L[ℝ] E) (e : E) (k : W →L[ℝ] ℝ) (α : ℝ) :
    Function.Bijective (bordered L (fun _ : Fin 1 => e) (fun _ : Fin 1 => k) fun _ _ => α) ↔
      Function.Bijective fun a : ℝ × W => (L a.2 + a.1 • e, k a.2 + α * a.1) := by
  have h : ⇑(bordered L (fun _ : Fin 1 => e) (fun _ : Fin 1 => k) fun _ _ => α) =
      ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) ℝ).symm) ∘
        (fun a : ℝ × W => (L a.2 + a.1 • e, k a.2 + α * a.1)) ∘
        ((Equiv.prodComm _ _).trans ((Equiv.funUnique (Fin 1) ℝ).prodCongr (Equiv.refl _))) :=
    funext fun a => (Orientation.bordered_apply L _ _ _ a).trans
      (Prod.ext (by simp) (funext fun i => by simp [Matrix.mulVec, dotProduct]))
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The border by the column of the time and the form with values `ℓ (w p₀) + α c`. -/
def timeBorder (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (f : ℝ × ℝ → Fin d → ℂ) (t : ℝ) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (α : ℝ) :
    StripBorder d :=
  columnBorder (timeColumn Φ H f t) (fun w => ℓ (w p₀)) α

/-- The equation of the path `H` for a time and a section in the chart family `Φ`. -/
abbrev pathEquation {p : ℝ≥0∞} [Fact (1 ≤ p)] (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (z : ℝ × Punctured.PuncturedSections d isSpaced_zero p) :
    Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) :=
  Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H) z

/-- The form with values `ℓ (w p₀) + α c` completes the linearised equation of the path `H` at a
time and a section to a bijection. -/
def IsCompletion {p : ℝ≥0∞} [Fact (1 ≤ p)] (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (z : ℝ × Punctured.PuncturedSections d isSpaced_zero p) (p₀ : ℝ × ℝ)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (α : ℝ) : Prop :=
  Function.Bijective fun w : ℝ × Punctured.PuncturedSections d isSpaced_zero p =>
    (fderiv ℝ (pathEquation Φ H) z w, ℓ (Punctured.rep w.2 p₀) + α * w.1)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The path `H` is continuous and of families in `𝒦` that have coefficients in every chart family
along a triangle with the vertices `x`, `y`, `v`, smooth in the time, and it does not move near the
vertices. -/
structure IsTrianglePath (Tα Tβ Tγ : Set X) (x y v : X)
    (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X))
    (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop where
  mem : ∀ t, H t ∈ 𝒦
  continuous : Continuous H
  setting : ∀ t, ∃ Jab Jbc Jac, IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac (H t)
  still : IsStillAtVertices H
  coeff : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
    IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∃ R', Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R' (triangleLead Φ H) (triangleZero Φ H)

variable {Tα Tβ Tγ : Set X} {x y v : X} {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : Punctured.PuncturedSections d isSpaced_zero p} {t : ℝ}
  {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {α : ℝ}
  (hH : IsTrianglePath Tα Tβ Tγ x y v 𝒦 H) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
include hH hp hp' hc

/-- The equation is smooth at small sections. -/
theorem contDiffAt_pathEquation (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) :
    ContDiffAt ℝ ∞ (pathEquation (p := p) Φ H) (t, ξ) := by
  obtain ⟨R', hab⟩ := hH.coeff _ _ _ _ _ _ hc
  exact (Punctured.contDiffOn_puncturedMap (hC := isSpaced_zero) hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (show (t, ξ) ∈ Punctured.puncturedDomain univ ρ from ⟨mem_univ _, hξ⟩))

/-- The linearised equation in the time and the section. -/
theorem fderiv_pathEquation_apply (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (w : ℝ × Punctured.PuncturedSections d isSpaced_zero p) :
    fderiv ℝ (pathEquation (p := p) Φ H) (t, ξ) w =
      fderiv ℝ (triangleEquation (p := p) Φ (H t)) ξ w.2 +
        w.1 • fderiv ℝ (pathEquation (p := p) Φ H) (t, ξ) (1, 0) := by
  rw [fderiv_triangleEquation_member
    ((contDiffAt_pathEquation hH hp hp' hc hξ).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, ← map_smul, ← map_add]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- The completed equation as an extension by a border. -/
theorem isCompletion_iff (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) :
    IsCompletion Φ H (t, ξ) p₀ ℓ α ↔
      Function.Bijective (bordered (fderiv ℝ (triangleEquation (p := p) Φ (H t)) ξ)
        (fun _ : Fin 1 => fderiv ℝ (pathEquation (p := p) Φ H) (t, ξ) (1, 0))
        (fun _ : Fin 1 => ℓ.comp (triangleEval hp hp' p₀)) fun _ _ => α) := by
  refine Iff.trans (iff_of_eq (congrArg Function.Bijective (funext fun w => ?_)))
    (bijective_bordered_one_iff _ _ _ α).symm
  exact Prod.ext (fderiv_pathEquation_apply hH hp hp' hc hξ w) rfl

/-- **Completions frame.**  Where a form completes the linearised equation at a good section, the
column of the time and the form frame the operator of the representative. -/
theorem isFraming_timeBorder (hf : Punctured.rep ξ ∈ triangleSections d)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) (hp₀ : p₀ ∈ ContactIndependence.triangleStrip)
    (hb : IsCompletion Φ H (t, ξ) p₀ ℓ α) :
    (fderiv ℝ (triangleEquation (p := p) Φ (H t)) ξ).IsFredholm ∧
      (triangleRealisation hp hp').Realises
        (triangleOperator (triangleRep Φ (H t) (Punctured.rep ξ)) (H t))
        (fderiv ℝ (triangleEquation (p := p) Φ (H t)) ξ) ∧
      (timeBorder Φ H (Punctured.rep ξ) t p₀ ℓ α).IsFraming
        (triangleOperator (triangleRep Φ (H t) (Punctured.rep ξ)) (H t)) (triangleSections d)
        (triangleTargets d) (triangleForms d) := by
  obtain ⟨R', hab⟩ := hH.coeff _ _ _ _ _ _ hc
  obtain ⟨_, _, _, hS⟩ := hH.setting t
  exact isFraming_of_bijective_bordered hp hp' hS hc hf hξ
    (fun _ => fderiv_time_eq hp hp' hab hH.still hf hξ t) (fun _ => ⟨p₀, ℓ, hp₀, rfl⟩)
    (fun _ u => by
      show ℓ ((u : ℝ × ℝ → Fin d → ℂ) p₀) =
        ℓ (Punctured.rep (triangleSectionEmb (p := p) hp hp' u) p₀)
      rw [rep_triangleSectionEmb]) ((isCompletion_iff hH hp hp' hc hξ).1 hb)

/-- **The sign of the completions is constant** near a good section. -/
theorem eventually_sign_timeBorder_eq (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ) (hv : v ∈ Tα ∩ Tγ) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) (hu₀ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hf : Punctured.rep ξ ∈ triangleSections d) (hp₀ : p₀ ∈ ContactIndependence.triangleStrip)
    (hb : IsCompletion Φ H (t, ξ) p₀ ℓ α) :
    ∀ᶠ z : ℝ × Punctured.PuncturedSections d isSpaced_zero p in 𝓝 (t, ξ),
      IsCompletion Φ H z p₀ ℓ α ∧ (Punctured.rep z.2 ∈ triangleSections d →
        o.sign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) (Quot.mk _ ⟨u, hu⟩) (H z.1)
            (triangleRep Φ (H z.1) (Punctured.rep z.2))
            (timeBorder Φ H (Punctured.rep z.2) z.1 p₀ ℓ α) =
          o.sign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) (Quot.mk _ ⟨u, hu⟩) (H t)
            (triangleRep Φ (H t) (Punctured.rep ξ))
            (timeBorder Φ H (Punctured.rep ξ) t p₀ ℓ α)) := by
  obtain ⟨R', hab⟩ := hH.coeff _ _ _ _ _ _ hc
  have hξ := exists_norm_rep_le_of_isTriangleSection hc hu₀
  have hsm : ∀ᶠ z : ℝ × Punctured.PuncturedSections d isSpaced_zero p in 𝓝 (t, ξ),
      ∃ r < ρ, ∀ q, ‖Punctured.rep z.2 q‖ ≤ r :=
    mem_of_superset ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (show (t, ξ) ∈ Punctured.puncturedDomain univ ρ from ⟨mem_univ _, hξ⟩)) fun _ hz => hz.2
  have h := eventually_sign_eq o hp hp' hx hy hv hc hab hH.continuous.continuousOn
    (fun c _ => ⟨hH.mem c, hH.setting c⟩) hu hu₀ (z₀ := (t, ξ)) (mem_univ t) hf hξ
    (e := fun z _ => timeColumn Φ H (Punctured.rep z.2) z.1)
    (ε := fun z (_ : Fin 1) => fderiv ℝ (pathEquation (p := p) Φ H) z (1, 0))
    (Q := fun w (_ : Fin 1) => ℓ (w p₀)) (M := fun _ _ => α)
    (ℓ := fun _ => ℓ.comp (triangleEval hp hp' p₀))
    (hsm.mono fun z hz hzf _ => fderiv_time_eq hp hp' hab hH.still hzf hz z.1)
    (hsm.mono fun z hz => continuousAt_pi.2 fun _ =>
      ((contDiffAt_pathEquation hH hp hp' hc hz).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const) (fun _ => ⟨p₀, ℓ, hp₀, rfl⟩)
    (fun _ u => by
      show ℓ ((u : ℝ × ℝ → Fin d → ℂ) p₀) =
        ℓ (Punctured.rep (triangleSectionEmb (p := p) hp hp' u) p₀)
      rw [rep_triangleSectionEmb]) ((isCompletion_iff hH hp hp' hc hξ).1 hb)
  exact (h.and hsm).mono fun z hz => ⟨(isCompletion_iff hH hp hp' hc hz.2).2 hz.1.1, hz.1.2⟩

/-- **The solutions of the linearised equation** in the time and the section are good unknowns. -/
theorem kernel_pathEquation_mem (hf : Punctured.rep ξ ∈ triangleSections d)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) (hp₀ : p₀ ∈ ContactIndependence.triangleStrip)
    (hb : IsCompletion Φ H (t, ξ) p₀ ℓ α) {c : ℝ}
    {η : Punctured.PuncturedSections d isSpaced_zero p}
    (hk : fderiv ℝ (pathEquation (p := p) Φ H) (t, ξ) (c, η) = 0) :
    Punctured.rep η ∈ triangleSections d ∧
      triangleOperator (triangleRep Φ (H t) (Punctured.rep ξ)) (H t) (Punctured.rep η) +
        c • timeColumn Φ H (Punctured.rep ξ) t = 0 := by
  obtain ⟨R', hab⟩ := hH.coeff _ _ _ _ _ _ hc
  obtain ⟨-, hR, -⟩ := isFraming_timeBorder hH hp hp' hc hf hξ hp₀ hb
  obtain ⟨hE, he⟩ := fderiv_time_eq hp hp' hab hH.still hf hξ t
  set col : triangleTargetSubmodule d := ⟨_, hE⟩
  rw [fderiv_pathEquation_apply hH hp hp' hc hξ, he] at hk
  have hη : fderiv ℝ (triangleEquation (p := p) Φ (H t)) ξ η =
      (triangleRealisation (d := d) hp hp').tgt (-(c • col)) := by
    rw [map_neg, map_smul]
    exact eq_neg_of_add_eq_zero_left hk
  obtain ⟨u, hu⟩ := hR.regular η _ hη
  obtain rfl : triangleSectionEmb (p := p) hp hp' u = η := hu
  rw [rep_triangleSectionEmb]
  refine ⟨u.2, ?_⟩
  have h0 := (triangleRealisation (d := d) hp hp').tgt_injective ((hR.comm u).symm.trans hη)
  exact eq_neg_iff_add_eq_zero.1 (congrArg Subtype.val h0)

end FarFloer.Signs
