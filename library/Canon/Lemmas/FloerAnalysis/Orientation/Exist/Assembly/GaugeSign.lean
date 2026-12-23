/-
Signs of the framings of the operators for the complex structure, read in gauges.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignConstant
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeUnique
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NoZero
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Families

/-!
# Orientations at the complex structure

For the complex structure itself the operator of a representative is a normal form in a gauge, so
orientations of the normal forms orient it.  The orientation does not depend on the gauge.

## Main definitions

* `FloerAnalysis.Orientation.complexPath`: the constant path at the complex structure.
* `FloerAnalysis.Orientation.changeBorder`: a border read after a change of the sections.
* `FloerAnalysis.Orientation.gaugeSign`: the sign of a border read in a gauge.

## Main results

* `FloerAnalysis.Orientation.gaugeSign_eq_gaugeSign`: independence of the gauge.
* `FloerAnalysis.Orientation.gaugeSign_mul_relSign`: two framings differ by their relative sign.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The border `f` read after the change of sections with the field `G` and the inverse `H`. -/
abbrev changeBorder (G H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d) :
    StripBorder d :=
  f.transport (fieldMul H) (fieldMul G)

/-- The constant path at the complex structure. -/
def complexPath (d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  fun _ _ => Gauge.mulI d

/-- The complex structure multiplies by `i`. -/
theorem complexPath_apply (s : ℝ) (z : X) (v : Fin d → ℂ) :
    complexPath d X s z v = (Complex.I • v : Fin d → ℂ) :=
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Scaling by zero gives the complex structure. -/
theorem scaledPath_zero (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    Scaling.scaledPath (fun _ _ => 0) J = complexPath d X :=
  funext fun _ => funext fun _ => Scaling.scaleToI_zero _

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
  {k k' : ℤ} {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f g : StripBorder d}

/-- The sign of the border `f` of the operator at the complex structure, read in the gauge `G`. -/
def gaugeSign (sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (F : FramedTori (d := d) Tα Tβ) (r : StripRep d X) (x y : X) (k : ℤ)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d) : ℤ :=
  sgn (F.angle x) (shiftEnd k (F.angle y)) (gaugePotential r G)
    (changeBorder G (fun p => Ring.inverse (G p)) f)

namespace IsGauge

/-- The change by a gauge carries the operator to the normal form. -/
theorem intertwines (hI : IsTamedPath Tα Tβ (complexPath d X)) (hF : F.ExtendsLocally)
    (hr : r.IsOver φ) (hG : IsGauge F r x y k G) :
    (hG.change hr).Intertwines (r.operator (complexPath d X))
      (modelOperator (gaugePotential r G)) where
  isLinearMap := (hI.realises two_lt_four four_ne_top hF hr).isLinearMap
  mapsTo u hu := (hI.realises two_lt_four four_ne_top hF hr).mapsTo ⟨u, hu⟩
  eq _ hu := hG.modelOperator_eq hr (fun s _ q v => complexPath_apply s q v) hu.1.2.1

/-- The changed border frames the normal form. -/
theorem isModelFraming (hI : IsTamedPath Tα Tβ (complexPath d X)) (hF : F.ExtendsLocally)
    (hr : r.IsOver φ) (hG : IsGauge F r x y k G)
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    IsModelFraming (changeBorder G (fun p => Ring.inverse (G p)) f) (gaugePotential r G) :=
  (hG.change hr).isFraming (hG.intertwines hI hF hr) hf

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- In dimension zero every shift will do. -/
theorem of_subsingleton (hG : IsGauge F r x y k G) (h : d = 0) : IsGauge F r x y k' G := by
  subst h
  exact ⟨hG.contDiffOn, hG.bijective, hG.map_smul_I, hG.edge_zero, hG.edge_one, hG.left,
    Subsingleton.elim (shiftEnd k' (F.angle y)) (shiftEnd k (F.angle y)) ▸ hG.right⟩

end IsGauge

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The potential in a gauge depends on the gauge on the strip only. -/
theorem eqOn_gaugePotential (h : EqOn G' G HeegaardFloer.strip) :
    EqOn (gaugePotential r G') (gaugePotential r G) HeegaardFloer.strip := fun p hp => by
  simp only [gaugePotential, h hp, fderivWithin_congr h (h hp)]

/-- A border changed by fields that agree on the strip. -/
theorem changeBorder_congr (hψ : ∀ j, f.ψ j ∈ stripTargets d)
    (hQ : ∀ i, (fun u => f.Q u i) ∈ stripForms d)
    {H H' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : EqOn G' G HeegaardFloer.strip)
    (h' : EqOn H' H HeegaardFloer.strip) : changeBorder G' H' f = changeBorder G H f := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  replace hψ : ∀ j, ψ j ∈ stripTargets d := hψ
  replace hQ : ∀ i, (fun u => Q u i) ∈ stripForms d := hQ
  have e1 : (fun j => fieldMul H' (ψ j)) = fun j => fieldMul H (ψ j) := funext fun j => funext fun p => by
    by_cases hp : p ∈ HeegaardFloer.strip
    · simp only [fieldMul_apply, h' hp]
    · simp only [fieldMul_apply, (hψ j).1 p hp, map_zero]
  have e2 : (fun u => Q (fieldMul G' u)) = fun u => Q (fieldMul G u) := funext fun u =>
    funext fun i => by
      obtain ⟨p, ℓ, hp, hl⟩ := hQ i
      have hl' : ∀ v, Q v i = ℓ (v p) := congrFun hl
      rw [hl', hl', fieldMul_apply, fieldMul_apply, h hp]
  exact congrArg₂ (fun a b => (⟨m, n, a, b, M⟩ : StripBorder d)) e1 e2

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
  (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- The hypothesis that `sgn` orients the normal forms for all generic ends. -/
abbrev IsModelSigns (sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) : Prop :=
  ∀ a b, IsGeneric a → IsGeneric b → IsModelSign a b (sgn a b)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The angles at the two ends are generic, however shifted. -/
theorem isGeneric_ends (hr : r.IsOver φ) (k : ℤ) :
    IsGeneric (F.angle x) ∧ IsGeneric (shiftEnd k (F.angle y)) :=
  ⟨F.isGeneric x (mem_inter_of_isOver hr).1,
    isGeneric_shiftEnd k (F.isGeneric y (mem_inter_of_isOver hr).2)⟩

variable (hI : IsTamedPath Tα Tβ (complexPath d X)) (hF : F.ExtendsLocally) (hr : r.IsOver φ)
  (hsgn : IsModelSigns sgn)
include hI hF hr hsgn

/-- **The sign does not depend on the gauge.** -/
theorem gaugeSign_eq_gaugeSign (hG : IsGauge F r x y k G) (hG' : IsGauge F r x y k' G')
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    gaugeSign sgn F r x y k' G' f = gaugeSign sgn F r x y k G f := by
  have hk : shiftEnd k' (F.angle y) = shiftEnd k (F.angle y) := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      exact Subsingleton.elim _ _
    · rw [hG.shift_eq h hr hG']
  have hG'' : IsGauge F r x y k G' := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact hG'.of_subsingleton h
    · exact hG.shift_eq h hr hG' ▸ hG'
  obtain ⟨Γ, h0, h1, hΓ, hΓc, hSc⟩ := hG.exists_path hr hG''
  obtain ⟨ha, hb⟩ := isGeneric_ends (F := F) hr k
  have hs := hsgn _ _ ha hb
  have hinv : IsSupContinuous (fun σ p => Ring.inverse (Γ σ p)) (Icc 0 1) :=
    hΓc.inverse (fun σ hσ p hp => (hΓ σ hσ).isUnit hp) fun σ hσ => by
      obtain ⟨C, hC⟩ := ((hΓ σ hσ).hasBoundedDeriv hr).2.2 0
      exact ⟨C, fun p hp => by simpa using hC p hp⟩
  have key : sgn _ _ (gaugePotential r (Γ 1))
      (changeBorder (Γ 1) (fun p => Ring.inverse (Γ 1 p)) f) =
      sgn _ _ (gaugePotential r (Γ 0)) (changeBorder (Γ 0) (fun p => Ring.inverse (Γ 0 p)) f) :=
    hs.fieldMul_eq ha hb (fun σ hσ => (hΓ σ hσ).isPotential hr) hSc hΓc hinv f hf.1 hf.2.1
      fun σ hσ => (hΓ σ hσ).isModelFraming hI hF hr hf
  have e0 : EqOn (fun p => Ring.inverse (Γ 0 p)) (fun p => Ring.inverse (G p))
      HeegaardFloer.strip := fun p hp => congrArg Ring.inverse (h0 hp)
  have e1 : EqOn (fun p => Ring.inverse (Γ 1 p)) (fun p => Ring.inverse (G' p))
      HeegaardFloer.strip := fun p hp => congrArg Ring.inverse (h1 hp)
  rw [changeBorder_congr hf.1 hf.2.1 h0 e0, changeBorder_congr hf.1 hf.2.1 h1 e1,
    hs.congr ha hb (hG.isPotential hr) (eqOn_gaugePotential h0) (hG.isModelFraming hI hF hr hf),
    hs.congr ha hb (hG''.isPotential hr) (eqOn_gaugePotential h1)
      (hG''.isModelFraming hI hF hr hf)] at key
  simpa only [gaugeSign, hk] using key

/-- The sign of a framing is `1` or `-1`. -/
theorem gaugeSign_eq_one_or (hG : IsGauge F r x y k G)
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    gaugeSign sgn F r x y k G f = 1 ∨ gaugeSign sgn F r x y k G f = -1 :=
  (hsgn _ _ (isGeneric_ends hr k).1 (isGeneric_ends hr k).2).eq_one_or _ _ (hG.isPotential hr)
    (hG.isModelFraming hI hF hr hf)

/-- **Two framings differ by their relative sign.** -/
theorem gaugeSign_mul_relSign (hG : IsGauge F r x y k G)
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hg : g.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    gaugeSign sgn F r x y k G g = gaugeSign sgn F r x y k G f *
      relSign (r.operator (complexPath d X)) (stripSections d) (stripTargets d) (stripForms d) f g := by
  rw [gaugeSign, gaugeSign, (hsgn _ _ (isGeneric_ends hr k).1 (isGeneric_ends hr k).2).mul_relSign
    _ _ _ (hG.isPotential hr) (hG.isModelFraming hI hF hr hf) (hG.isModelFraming hI hF hr hg)]
  exact congrArg _ ((hG.change hr).relSign_transport (hG.intertwines hI hF hr) hf hg)

end FloerAnalysis.Orientation
