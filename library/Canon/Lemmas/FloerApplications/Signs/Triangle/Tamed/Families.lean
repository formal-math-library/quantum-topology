/-
Continuity of the maps of scaled tamed families.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledContinuity
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Transported
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.FieldMap
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Fredholm
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Settle

/-!
# The maps of scaled families

For a continuous family of representatives of tamed families the maps of the fields of the scaled
pairs are continuous in the parameter and the scaling together.  The potentials, after
multiplication by the weight, are continuous in all variables and settle at the three ends: at the
outer ends they are those of the representatives, and at the middle one they are a continuous
function of the weight over the derivative of the corner, the scaled structure and the potential of
the representative read there, which does not move with the scaling.

## Main results

* `FarFloer.Signs.continuousOn_triangleFieldMap_scaled`: the maps of a family.
* `FarFloer.Signs.IsTamedTriangleFamily.continuousOn_triangleFieldMap_scaled`: those of one pair.
* `FarFloer.Signs.isTriangleFredholmFamily_scaled`: so the scaled pairs form a Fredholm family.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerDerivative scaleBy
  cornerRep IsOverTriangle IsContinuousTriangleFamily)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}

/-- Scaling in a complex structure is continuous in the scalar and the structure. -/
theorem continuous_scaleBy :
    Continuous fun a : ℂ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => scaleBy a.1 a.2 :=
  ((Complex.continuous_re.comp continuous_fst).smul continuous_const).add
    ((Complex.continuous_im.comp continuous_fst).smul continuous_snd)

section Family

variable {r : ℝ → StripRep d X} {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (hr : ∀ τ ∈ Icc (0 : ℝ) 1,
    IsTamedTriangleFamily Tα Tβ Tγ (K τ) ∧ IsOverTriangle (r τ) (K τ) ψ)
  (hKc : ∀ x₀ : X, ContinuousOn
    (fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) =>
      coefficients (fun _ => K a.1 (stripPoint a.2.1)) x₀ (0, a.2.2))
    (Icc 0 1 ×ˢ (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
  (hc : IsContinuousTriangleFamily r K x y v)
include hr hKc hc

/-- The structures before scaling are continuous in all variables. -/
theorem continuousOn_frameStructure_family :
    ContinuousOn (fun a : (ℝ × ℝ) × (ℝ × ℝ) =>
        ContactIndependence.frameStructure (r a.1.1) (K a.1.1) a.2)
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ triangleStrip) :=
  ((continuousOn_frameStructure_scaledFamily hr hKc hc).comp
    (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) => ((a.1.1, (1 : ℝ)), a.2)) (by fun_prop)
    fun a ha => ⟨⟨ha.1.1, right_mem_Icc.2 zero_le_one⟩, ha.2⟩).congr fun a ha =>
      ((hr _ ha.1.1).1.frameStructure_scaled_one _ ha.2).symm

/-- The weighted scaled potentials are continuous in all variables. -/
theorem continuousOn_weight_smul_scaledPotential :
    ContinuousOn (fun a : (ℝ × ℝ) × (ℝ × ℝ) =>
        triangleWeight a.2 • (scaledTriangleRep (r a.1.1) (K a.1.1) a.1.2).potential a.2)
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ triangleStrip) :=
  ((show ContinuousOn triangleWeight triangleStrip from fun p hp =>
      (contDiffAt_triangleWeight hp.2).continuousAt.continuousWithinAt).comp
    continuous_snd.continuousOn fun a ha => ha.2).smul
    (continuousOn_scaledTriangleRep_potential (r := fun w : ℝ × ℝ => r w.1) (t := Prod.snd)
      (K := fun w : ℝ × ℝ => K w.1)
      (hc.2.1.comp (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) => (a.1.1, a.2)) (by fun_prop)
        fun a ha => ⟨ha.1.1, ha.2⟩)
      (continuousOn_frameStructure_family hr hKc hc)
      (continuousOn_frameStructure_scaledFamily hr hKc hc))

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hr hKc in
/-- **The outer ends.**  The weighted scaled potentials settle uniformly there. -/
theorem exists_settling_weight_smul_scaledPotential (σ : ℤˣ) :
    ∀ ε > 0, ∃ R : ℝ, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
        ‖triangleWeight (s, t) • (scaledTriangleRep (r w.1) (K w.1) w.2).potential (s, t) -
          triangleWeight (s, t') • (scaledTriangleRep (r w.1) (K w.1) w.2).potential (s, t')‖ <
            ε := by
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 1 ≤ ((σ : ℤ) : ℝ) * t → (s, t) ∈ triangleStrip :=
    fun s hs t ht => ⟨⟨hs, mem_univ _⟩, fun h => by
      rw [show t = 0 from congrArg Prod.snd (mem_singleton_iff.1 h)] at ht
      norm_num at ht⟩
  have hσ : ∀ t : ℝ, 1 ≤ ((σ : ℤ) : ℝ) * t → 1 ≤ |t| := fun t ht => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at ht
    · exact ht.trans (le_abs_self t)
    · exact le_abs.2 (Or.inr (by linarith))
  have hweight : ∀ ε > 0, ∃ R : ℝ, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t t' : ℝ, R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
        ‖triangleWeight (s, t) - triangleWeight (s, t')‖ < ε := fun ε hε => by
    obtain ⟨R, hR⟩ := (endLimit_triangleWeight σ).1.exists_norm_sub_le
      (by positivity : 0 < ε / 3)
    exact ⟨R, fun w _ s hs t t' ht ht' =>
      (norm_sub_le_norm_sub_add_norm_sub _ (1 : ℝ) _).trans_lt (by
        rw [norm_sub_rev (1 : ℝ)]
        linarith [hR (s, t) ⟨hs, mem_univ _⟩ ht, hR (s, t') ⟨hs, mem_univ _⟩ ht'])⟩
  have hpot : ∀ ε > 0, ∃ R : ℝ, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t t' : ℝ, R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
        ‖(r w.1).potential (s, t) - (r w.1).potential (s, t')‖ < ε := fun ε hε => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · obtain ⟨R, hR⟩ := hc.2.2.2.1 ε hε
      exact ⟨R, fun w hw s hs t t' ht ht' => (hR w.1 hw.1 s hs t t' ht ht').2.2.2⟩
    · obtain ⟨R, hR⟩ := hc.2.2.1 ε hε
      exact ⟨R, fun w hw s hs t t' ht ht' => (hR w.1 hw.1 s hs t t' ht ht').2.2.2⟩
  have hcont : ∀ t : ℝ, 1 ≤ ((σ : ℤ) : ℝ) * t → ContinuousOn
      (fun a : (ℝ × ℝ) × ℝ => (triangleWeight (a.2, t), (r a.1.1).potential (a.2, t)))
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1) := fun t ht => by
    refine ContinuousOn.prodMk (fun a ha => ?_) (hc.2.1.comp
      (f := fun a : (ℝ × ℝ) × ℝ => (a.1.1, (a.2, t))) (by fun_prop)
      fun a ha => ⟨ha.1.1, hne _ ha.2 t ht⟩)
    exact (contDiffAt_triangleWeight (hne _ ha.2 t ht).2).continuousAt.comp_continuousWithinAt
      (f := fun a : (ℝ × ℝ) × ℝ => (a.2, t)) (by fun_prop)
  intro ε hε
  obtain ⟨R, hR⟩ := exists_settling_comp (isCompact_Icc.prod isCompact_Icc)
    (f := fun (w : ℝ × ℝ) q => (triangleWeight q, (r w.1).potential q)) hcont
    (exists_settling_prodMk hweight hpot)
    (Φ := fun a : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => a.1 • a.2)
    (continuous_fst.smul continuous_snd) ε hε
  refine ⟨max R 1, fun w hw s hs t t' ht ht' => ?_⟩
  have e : ∀ t, max R 1 ≤ ((σ : ℤ) : ℝ) * t →
      (scaledTriangleRep (r w.1) (K w.1) w.2).potential (s, t) = (r w.1).potential (s, t) :=
    fun t ht => scaledTriangleRep_potential_of_le
      (neg_one_le_snd_cornerCoordinate (hσ t ((le_max_right _ _).trans ht)))
  rw [e t ht, e t' ht']
  exact hR w hw s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')

/-- **The middle end.**  The weighted scaled potentials settle uniformly there. -/
theorem exists_settling_weight_smul_scaledPotential_corner :
    ∀ ε > 0, ∃ R : ℝ, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t → R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t' →
        ‖triangleWeight (cornerPoint (s, t)) •
            (scaledTriangleRep (r w.1) (K w.1) w.2).potential (cornerPoint (s, t)) -
          triangleWeight (cornerPoint (s, t')) •
            (scaledTriangleRep (r w.1) (K w.1) w.2).potential (cornerPoint (s, t'))‖ < ε := by
  let κ : ℝ × ℝ → ℂ := fun q => conj ((triangleWeight (cornerPoint q) : ℂ) / cornerDerivative q)
  have hκ : ∀ ε > 0, ∃ R : ℝ, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t t' : ℝ, R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t → R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t' →
        ‖κ (s, t) - κ (s, t')‖ < ε := fun ε hε => by
    obtain ⟨l, -, hl, -⟩ := exists_endLimit_cornerFactor
    obtain ⟨R, hR⟩ := (hl.comp_contDiff (Φ := fun z : ℂ => conj z)
      Complex.conjCLE.contDiff).exists_norm_sub_le (by positivity : 0 < ε / 3)
    exact ⟨R, fun w _ s hs t t' ht ht' =>
      (norm_sub_le_norm_sub_add_norm_sub _ (conj (l s)) _).trans_lt (by
        rw [norm_sub_rev (conj (l s))]
        linarith [hR (s, t) ⟨hs, mem_univ _⟩ ht, hR (s, t') ⟨hs, mem_univ _⟩ ht'])⟩
  have hneg : ∀ t : ℝ, 1 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t → t < 0 := fun t ht => by
    simp at ht; linarith
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t < 0 → cornerPoint (s, t) ∈ triangleStrip :=
    fun s hs t ht => (cornerPoint_mem (show (s, t) ∈ strip from ⟨hs, mem_univ _⟩) ht).1
  let A : ℝ × ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun w q =>
    ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1)) (cornerPoint q)
  let C : ℝ × ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun w q =>
    (cornerRep (r w.1) (K w.1)).potential q
  have hpot : ∀ ε > 0, ∃ R : ℝ, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t t' : ℝ, R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t → R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t' →
        ‖C w (s, t) - C w (s, t')‖ < ε := fun ε hε => by
    obtain ⟨R, hR⟩ := hc.2.2.2.2.1 ε hε
    exact ⟨R, fun w hw s hs t t' ht ht' => (hR w.1 hw.1 s hs t t' ht ht').2.2.2⟩
  have hA : ∀ ε > 0, ∃ R : ℝ, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t t' : ℝ, R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t → R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t' →
        ‖A w (s, t) - A w (s, t')‖ < ε :=
    (exists_settling_frameStructure_scaledFamily hr hKc hc).2
  have hcont : ∀ t : ℝ, 1 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t → ContinuousOn
      (fun a : (ℝ × ℝ) × ℝ => ((κ (a.2, t), A a.1 (a.2, t)), C a.1 (a.2, t)))
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1) := fun t ht => by
    have ht' := hneg t ht
    have hP : ContinuousOn (fun a : (ℝ × ℝ) × ℝ => cornerPoint (a.2, t))
        ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1) :=
      contDiffOn_cornerPoint.continuousOn.comp (by fun_prop) fun a _ => ht'
    have hD : ContinuousOn (fun a : (ℝ × ℝ) × ℝ => cornerDerivative (a.2, t))
        ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1) :=
      contDiffOn_cornerDerivative.continuousOn.comp (by fun_prop) fun a _ => ht'
    have hm : MapsTo (fun a : (ℝ × ℝ) × ℝ => (a.1, cornerPoint (a.2, t)))
        ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1) ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ triangleStrip) :=
      fun a ha => ⟨ha.1, hmem _ ha.2 t ht'⟩
    have hg : ContinuousOn (fun a : (ℝ × ℝ) × ℝ => (a.1, cornerPoint (a.2, t)))
        ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1) := continuous_fst.continuousOn.prodMk hP
    refine (ContinuousOn.prodMk ?_
      ((continuousOn_frameStructure_scaledFamily hr hKc hc).comp hg hm)).prodMk ?_
    · have hρ : ContinuousOn triangleWeight triangleStrip := fun p hp =>
        (contDiffAt_triangleWeight hp.2).continuousAt.continuousWithinAt
      exact Complex.continuous_conj.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn
        (hρ.comp hP fun a ha => hmem _ ha.2 t ht')).div hD
        fun a ha => cornerDerivative_ne_zero ht')
    · exact (continuous_scaleBy.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn
        hD).prodMk ((continuousOn_frameStructure_family hr hKc hc).comp hg hm))).mul
        (hc.2.1.comp (f := fun a : (ℝ × ℝ) × ℝ => (a.1.1, cornerPoint (a.2, t)))
          ((continuous_fst.comp continuous_fst).continuousOn.prodMk hP)
          fun a ha => ⟨ha.1.1, hmem _ ha.2 t ht'⟩)
  intro ε hε
  obtain ⟨R, hR⟩ := exists_settling_comp (isCompact_Icc.prod isCompact_Icc)
    (f := fun (w : ℝ × ℝ) q => ((κ q, A w q), C w q)) hcont
    (exists_settling_prodMk (f := fun (w : ℝ × ℝ) q => (κ q, A w q)) (g := C)
      (exists_settling_prodMk (f := fun (_ : ℝ × ℝ) q => κ q) (g := A) hκ hA) hpot)
    (Φ := fun a : (ℂ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
      scaleBy a.1.1 a.1.2 * a.2)
    ((continuous_scaleBy.comp continuous_fst).mul continuous_snd) ε hε
  refine ⟨max R 2, fun w hw s hs t t' ht ht' => ?_⟩
  have e : ∀ t, max R 2 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t →
      triangleWeight (cornerPoint (s, t)) •
          (scaledTriangleRep (r w.1) (K w.1) w.2).potential (cornerPoint (s, t)) =
        scaleBy (κ (s, t)) (ContactIndependence.frameStructure (r w.1)
            (scaledFamily w.2 (K w.1)) (cornerPoint (s, t))) *
          (cornerRep (r w.1) (K w.1)).potential (s, t) := fun t ht => by
    have h2 : t ≤ -2 := by
      simp at ht
      linarith [ht.2]
    obtain ⟨hK, hr'⟩ := hr w.1 hw.1
    have hA := (hK.scaled hw.2).frameStructure_mul_self hr' (hmem s hs t (by linarith))
    rw [← cornerRep_scaledTriangleRep_potential (t := w.2)
      (show ((s, t) : ℝ × ℝ) ∈ strip from ⟨hs, mem_univ _⟩) h2 hA]
    show _ = scaleBy (κ (s, t)) _ * (scaleBy (conj (cornerDerivative (s, t)))
      (ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1))
        (cornerPoint (s, t))) *
      (scaledTriangleRep (r w.1) (K w.1) w.2).potential (cornerPoint (s, t)))
    rw [← mul_assoc, scaleBy_mul_scaleBy hA, ← map_mul,
      div_mul_cancel₀ _ (cornerDerivative_ne_zero (show ((s, t) : ℝ × ℝ).2 < 0 by linarith)),
      Complex.conj_ofReal]
    ext u : 1
    simp [scaleBy]
  rw [e t ht, e t' ht']
  exact hR w hw s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')

/-- **The maps of a family.**  The maps of the fields of the scaled pairs are continuous in the
parameter and the scaling together. -/
theorem continuousOn_triangleFieldMap_scaled {F : FramedTriple (d := d) Tα Tβ Tγ}
    (hF : F.ExtendsLocally) :
    ContinuousOn (fun w : ℝ × ℝ => triangleFieldMap d
        (ContactIndependence.frameStructure (scaledTriangleRep (r w.1) (K w.1) w.2)
          (scaledFamily w.2 (K w.1)))
        (scaledTriangleRep (r w.1) (K w.1) w.2).potential)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  refine continuousOn_triangleFieldMap (fun w hw => ((hr _ hw.1).1.scaled hw.2).isTriangleField hF
    ((hr _ hw.1).1.isOverTriangle_scaled (hr _ hw.1).2 hw.2)) (fun w₀ hw₀ ε hε => ?_)
    fun w₀ hw₀ ε hε => ?_
  · obtain ⟨h₁, h₂⟩ := exists_settling_frameStructure_scaledFamily hr hKc hc
    exact eventually_forall_triangle_norm_sub_le (f := fun (w : ℝ × ℝ) p =>
      ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1)) p)
      (continuousOn_frameStructure_scaledFamily hr hKc hc) h₁ h₂ hw₀ hε
  · filter_upwards [eventually_forall_triangle_norm_sub_le (f := fun (w : ℝ × ℝ) p =>
      triangleWeight p • (scaledTriangleRep (r w.1) (K w.1) w.2).potential p)
      (continuousOn_weight_smul_scaledPotential hr hKc hc)
      (exists_settling_weight_smul_scaledPotential hc)
      (exists_settling_weight_smul_scaledPotential_corner hr hKc hc) hw₀ hε] with w hw p hp
    rw [smul_sub]
    exact hw p hp

/-- **The family.**  The scaled pairs form a continuous family of realised Fredholm operators. -/
theorem isTriangleFredholmFamily_scaled {F : FramedTriple (d := d) Tα Tβ Tγ}
    (hF : F.ExtendsLocally) :
    IsTriangleFredholmFamily (fun w : ℝ × ℝ => triangleScalingOperator (r w.1) (K w.1) w.2)
      (Icc 0 1 ×ˢ Icc 0 1) :=
  ⟨_, continuousOn_triangleFieldMap_scaled hr hKc hc hF, fun _ hw =>
    ⟨((hr _ hw.1).1.scaled hw.2).realises hF
        ((hr _ hw.1).1.isOverTriangle_scaled (hr _ hw.1).2 hw.2),
      ((hr _ hw.1).1.scaled hw.2).isFredholm hF
        ((hr _ hw.1).1.isOverTriangle_scaled (hr _ hw.1).2 hw.2)⟩⟩

end Family

namespace IsTamedTriangleFamily

/-- **One pair.**  The maps of the fields of a scaled tamed pair are continuous in the scaling. -/
theorem continuousOn_triangleFieldMap_scaled {F : FramedTriple (d := d) Tα Tβ Tγ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X}
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hF : F.ExtendsLocally)
    (hr : IsOverTriangle r K ψ) :
    ContinuousOn (fun c : ℝ => triangleFieldMap d
        (ContactIndependence.frameStructure (scaledTriangleRep r K c) (scaledFamily c K))
        (scaledTriangleRep r K c).potential) (Icc 0 1) :=
  (FarFloer.Signs.continuousOn_triangleFieldMap_scaled (r := fun _ => r) (K := fun _ => K)
    (fun _ _ => ⟨hK, hr⟩)
    (fun x₀ => (hK.contDiffOn x₀).continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2)
    (hK.isContinuousTriangleFamily_const hr) hF).comp
    (f := fun c : ℝ => ((0 : ℝ), c)) (by fun_prop) fun c hc => ⟨left_mem_Icc.2 zero_le_one, hc⟩

end IsTamedTriangleFamily

end FarFloer.Signs
