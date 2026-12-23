/-
The operators of tamed families over the triangle are Fredholm.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.OperatorFredholm
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Potentials
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.CornerShift
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.FieldMap
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Fields
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.GaugeBounds
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.TurnedEnds
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrameOperator

/-!
# The operators of tamed families are Fredholm

In a gauge along the representative moved to the complex family a tamed family is a tamed field on
the triangle, joined to `i` by scaling, whose ends are those of the tamed paths of the corners read
in the folded gauges.  Its term of order zero differs from the potential of the gauge by a term
that dies out at the ends, so the two make a framed strip and the map of the operator is Fredholm.

## Main results

* `FarFloer.Signs.IsTamedTriangleFamily.isFredholm`: the Fredholm property.
* `FarFloer.Signs.IsTamedTriangleFamily.realises`: the realisation.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter MeasureTheory HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerDerivative cornerRep scaleBy
  IsOverTriangle triangleOperator triangleSections triangleTargets triangleForms)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

open Classical in
/-- The structures `G⁻¹ A G` scaled to `i`, continued by `i` off the triangle. -/
def triangleGaugedFamily (A G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  if q.2 ∈ triangleStrip then Scaling.scaleToI q.1 (triangleGaugedLead A G q.2)
  else FloerAnalysis.Gauge.mulI d

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

namespace IsTamedTriangleFamily

variable (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ)
  (hG : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G)
include hK hr hG

/-- In the gauge the family is tamed at every point, the real vectors being isotropic on the
edges. -/
theorem exists_form_gauged {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    ∃ β, IsTamedBy β (triangleGaugedLead (ContactIndependence.frameStructure r K) G p) ∧
      (p.1 = 0 ∨ p.1 = 1 → IsIsotropicReal β) := by
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  obtain ⟨β, hβ, hiso⟩ := hK.exists_form (r.map p)
  set J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    GLUB.flatPath (fun _ => K (stripPoint p)) 0 (r.map p)
  set A := ContactIndependence.frameStructure r K p
  set M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := r.frame p * G p
  have hfu : IsUnit (r.frame p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
    ⟨⟨r.frame p, r.coframe p, (hr.2.1 p hp).1, (hr.2.1 p hp).2⟩, rfl⟩
  have hMu : IsUnit M := hfu.mul (hG.isUnit hp)
  have hfJ : r.frame p * A = J * r.frame p := ContinuousLinearMap.ext fun w =>
    DFunLike.congr_fun (hr.2.1 p hp).1 _
  have hlead : triangleGaugedLead (ContactIndependence.frameStructure r K) G p =
      Ring.inverse M * J * M := by
    show Ring.inverse (G p) * A * G p = _
    have h : M * (Ring.inverse (G p) * A * G p) = J * M := by
      show r.frame p * G p * (Ring.inverse (G p) * A * G p) = J * (r.frame p * G p)
      rw [← mul_assoc J, ← hfJ, mul_assoc (r.frame p), ← mul_assoc (G p),
        ← mul_assoc (G p), Ring.mul_inverse_cancel _ (hG.isUnit hp), one_mul, ← mul_assoc]
    rw [mul_assoc (Ring.inverse M), ← h, ← mul_assoc, Ring.inverse_mul_cancel _ hMu, one_mul]
  refine ⟨β.bilinearComp M M, hlead ▸ (hβ p hp).conj hMu fun w => hG.map_smul_I p hp w,
    fun he => ?_⟩
  obtain ⟨T, hT, him⟩ : ∃ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)),
      r.frame p '' realVectors d = tangentVectors T (r.map p) := by
    obtain ⟨s, t⟩ := p
    rcases he with h | h <;> simp only at h <;> subst h
    · rcases lt_trichotomy t 0 with ht | ht | ht
      · exact ⟨Tβ, by simp, (hr.2.2.2.2.1 t).2.1 ht⟩
      · exact absurd (by rw [ht]; rfl) hp.2
      · exact ⟨Tγ, by simp, (hr.2.2.2.2.1 t).2.2 ht⟩
    · exact ⟨Tα, by simp, (hr.2.2.2.2.1 t).1⟩
  intro u w hu hw
  exact hiso T hT (map_mem_of_image_eq him) _
    (him ▸ mem_image_of_mem _ (hG.mem_realVectors hr₀ hp he hu).1) _
    (him ▸ mem_image_of_mem _ (hG.mem_realVectors hr₀ hp he hw).1)

/-- In the gauge the complex structure of the frame is `i`. -/
theorem triangleGaugedLead_complex {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    triangleGaugedLead (ContactIndependence.frameStructure (scaledTriangleRep r K 0)
        (scaledFamily 0 K)) G p = FloerAnalysis.Gauge.mulI d := by
  rw [triangleGaugedLead, (isComplexFamily_scaledFamily_zero K).frameStructure_eq hp, mul_assoc,
    hG.frameStructure_mul (hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)) hp,
    ← mul_assoc, Ring.inverse_mul_cancel _ (hG.isUnit hp), one_mul]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hK hr hG in
/-- The potential of the gauge is the gauged term of the complex family. -/
theorem gaugePotential_eq_triangleGaugedTerm {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    gaugePotential (scaledTriangleRep r K 0) G p =
      triangleGaugedTerm (ContactIndependence.frameStructure (scaledTriangleRep r K 0)
        (scaledFamily 0 K)) (scaledTriangleRep r K 0).potential G p := by
  rw [triangleGaugedTerm, (isComplexFamily_scaledFamily_zero K).frameStructure_eq hp]
  rfl

/-- At an end of the strip the gauged term has the limit of the potential of the gauge. -/
theorem endLimit_triangleGaugedTerm {σ : ℤˣ} {a : Fin d → ℝ}
    (ha : EndLimit (gaugePotential (scaledTriangleRep r K 0) G) (fun _ => diagI a) σ) :
    EndLimit (triangleGaugedTerm (ContactIndependence.frameStructure r K) r.potential G)
      (fun _ => diagI a) σ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr₀ := hK.isOverTriangle_scaled hr h0
  obtain ⟨aA, hA⟩ := (hK.exists_endLimit_frameStructure hr).1 σ
  obtain ⟨aB, hB⟩ := ((hK.scaled h0).exists_endLimit_frameStructure hr₀).1 σ
  obtain ⟨l, hlu, hl⟩ := (hG.exists_endLimit hr₀ (isComplexFamily_scaledFamily_zero K)).1 σ
  have hdiff := (hl.inverse hlu).mul ((hA.sub hB).mul (hl.fderivWithin_apply (0, 1)))
  refine (((ha.add hdiff)).congr (T₀ := 1) fun p hp hT => ?_).congr_limit fun s _ => ?_
  · have hp1 : 1 ≤ |p.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hT
      · exact hT.trans (le_abs_self _)
      · exact le_abs.2 (Or.inr (by linarith))
    have hpt : p ∈ triangleStrip := ⟨hp, fun h => by
      rw [mem_singleton_iff.1 h] at hp1
      norm_num at hp1⟩
    rw [gaugePotential_eq_triangleGaugedTerm hpt, triangleGaugedTerm, triangleGaugedTerm,
      scaledTriangleRep_potential_of_le (neg_one_le_snd_cornerCoordinate hp1), ← mul_add]
    congr 1
    rw [sub_mul]
    abel
  · simp

/-- Deep at the middle corner the gauged term, read there, has the limit of the potential of the
gauge. -/
theorem endLimit_cornerField_gauged :
    EndLimit (cornerField (triangleGaugedLead (ContactIndependence.frameStructure r K) G)
        (triangleGaugedTerm (ContactIndependence.frameStructure r K) r.potential G))
      (fun _ => diagI (F.bc.angle y)) (-1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr₀ := hK.isOverTriangle_scaled hr h0
  have hK₀ := isComplexFamily_scaledFamily_zero K
  have hS := hG.isTrianglePotential hr₀ hK₀
  have hS' : EndLimit (cornerPotential (gaugePotential (scaledTriangleRep r K 0) G))
      (fun _ => diagI (F.bc.angle y)) (-1) :=
    endLimit_of_convergesAtEnd (R := 0) ((contDiffOn_cornerPotential hS.contDiffOn).mono
      fun q hq => ⟨hq.1, by simpa using hq.2⟩) contDiffOn_const hS.corner
  obtain ⟨aA, hA⟩ := (hK.exists_endLimit_frameStructure hr).2
  obtain ⟨aB, hB⟩ := ((hK.scaled h0).exists_endLimit_frameStructure hr₀).2
  obtain ⟨l, hlu, hl⟩ := (hG.exists_endLimit hr₀ hK₀).2
  have hdiff := (hl.inverse hlu).mul ((hA.sub hB).mul (hl.fderivWithin_apply (0, 1)))
  refine ((hS'.add hdiff).congr (T₀ := 2) fun q hq hT => ?_).congr_limit fun s _ => ?_
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    have hq0 : q.2 < 0 := by linarith
    obtain ⟨hp, -⟩ := cornerPoint_mem hq hq0
    have hd : DifferentiableWithinAt ℝ G strip (cornerPoint q) :=
      (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
        ((hG.contDiffOn _ hp).differentiableWithinAt (by simp))
    have e₀ : cornerPotential (gaugePotential (scaledTriangleRep r K 0) G) q = cornerField
        (triangleGaugedLead (ContactIndependence.frameStructure (scaledTriangleRep r K 0)
          (scaledFamily 0 K)) G)
        (triangleGaugedTerm (ContactIndependence.frameStructure (scaledTriangleRep r K 0)
          (scaledFamily 0 K)) (scaledTriangleRep r K 0).potential G) q := by
      rw [cornerField, hK.triangleGaugedLead_complex hr hG hp,
        ← gaugePotential_eq_triangleGaugedTerm hp]
      rfl
    have ecf : cornerField (ContactIndependence.frameStructure r K) r.potential q =
        cornerField (ContactIndependence.frameStructure (scaledTriangleRep r K 0)
          (scaledFamily 0 K)) (scaledTriangleRep r K 0).potential q :=
      (cornerRep_scaledTriangleRep_potential (t := 0) hq (by linarith)
        ((hK.scaled h0).frameStructure_mul_self hr hp)).symm
    rw [cornerField_triangleGauged hq hq0 hd (hG.isUnit hp) (hK.frameStructure_mul_self hr hp),
      e₀, cornerField_triangleGauged hq hq0 hd (hG.isUnit hp)
        ((hK.scaled h0).frameStructure_mul_self hr₀ hp), ecf]
    simp only [Function.comp_apply]
    rw [← mul_add]
    congr 1
    rw [sub_mul]
    abel
  · simp

/-- The gauged family is smooth and tamed. -/
theorem contDiffOn_triangleGaugedFamily :
    ContDiffOn ℝ ∞ (triangleGaugedFamily (ContactIndependence.frameStructure r K) G)
      (Icc (0 : ℝ) 1 ×ˢ triangleStrip) := by
  have hA' : ContDiffOn ℝ ∞ (triangleGaugedLead (ContactIndependence.frameStructure r K) G)
      triangleStrip :=
    ((contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp).clm_comp
      (hK.contDiffOn_frameStructure hr)).clm_comp hG.contDiffOn
  intro q hq
  obtain ⟨β, hβ, -⟩ := hK.exists_form_gauged hr hG hq.2
  refine ((Scaling.contDiffAt_scaleToI (hβ.isUnit hq.1).1 (hβ.isUnit hq.1).2).comp_contDiffWithinAt
    q (f := fun a : ℝ × ℝ × ℝ =>
      (a.1, triangleGaugedLead (ContactIndependence.frameStructure r K) G a.2))
    (contDiffWithinAt_fst.prodMk ((hA' q.2 hq.2).comp q contDiffWithinAt_snd
      fun a ha => ha.2))).congr (fun a ha => if_pos ha.2) (if_pos hq.2)

/-- The gauged family has turned ends at the ends of the strip. -/
theorem exists_isTurnedEnd_strip :
    (∃ Jl, Punctured.IsTurnedEnd atTop (shiftEnd k (F.ac.angle v))
      (triangleGaugedFamily (ContactIndependence.frameStructure r K) G)
      (triangleGaugedTerm (ContactIndependence.frameStructure r K) r.potential G) Jl) ∧
    ∃ Jl, Punctured.IsTurnedEnd atBot (F.ab.angle x)
      (triangleGaugedFamily (ContactIndependence.frameStructure r K) G)
      (triangleGaugedTerm (ContactIndependence.frameStructure r K) r.potential G) Jl := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr₀ := hK.isOverTriangle_scaled hr h0
  have hK₀ := isComplexFamily_scaledFamily_zero K
  have hS := hG.isTrianglePotential hr₀ hK₀
  obtain ⟨Jab, Jbc, Jac, φl, φr, φc, R, hR, hab, -, hac, hφl, hφr, -, hlead⟩ :=
    hK.exists_end_leads hr
  have hneg : Tendsto (fun t : ℝ => (((-1 : ℤˣ) : ℤ) : ℝ) * t) atBot atTop :=
    tendsto_neg_atBot_atTop.congr fun t => by simp
  have hpos : Tendsto (fun t : ℝ => (((1 : ℤˣ) : ℤ) : ℝ) * t) atTop atTop :=
    tendsto_id.congr fun t => by simp
  refine ⟨?_, ?_⟩
  · have tf := (show IsTamedPath Tα Tγ Jac from hac).isTamedField hφr
      (hG.isGauge_rightFold hr₀ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num))
    have hφ : shiftEnd 0 ((shiftAngle F.ac k).angle v) = shiftEnd k (F.ac.angle v) := by
      simp [shiftAngle, shiftEnd_zero]
    rw [← hφ]
    refine ⟨_, isTurnedEnd_of_tendsto tf.contDiffOn
      (fun p hp => let ⟨β, hβ, _⟩ := tf.tamed p hp; ⟨β, hβ⟩) tf.tamed_right
      tf.right.contDiffOn_limit (fun τ _ s hs => tf.right.tendsto hpos hs)
      (fun τ _ s hs => tf.right.tendsto_fderivWithin hpos hs) (U := Ioi R) isOpen_Ioi
      (Ioi_mem_atTop R) (fun q hq => ?_) fun s hs => tendsto_prod_of_endFilter ?_⟩
    · have hq2 : R < q.2.2 := hq.2.2
      have e : rightFold (1 / 4) q.2 = q.2 :=
        (rightFold_eq (by norm_num) (by norm_num) q.2).1 (Or.inl (by linarith))
      have hqt : q.2 ∈ triangleStrip := ⟨⟨hq.2.1, mem_univ _⟩, fun h => by
        rw [mem_singleton_iff.1 h] at hq2
        linarith [hq2.trans_eq (show ((0 : ℝ), (0 : ℝ)).2 = 0 from rfl)]⟩
      rw [triangleGaugedFamily, if_pos hqt]
      show _ = Scaling.scaleToI q.1 (Ring.inverse (G (rightFold (1 / 4) q.2)) * lead _ Jac q.2 *
        G (rightFold (1 / 4) q.2))
      rw [(hlead q.2 ⟨hq.2.1, mem_univ _⟩).2.1 hq2.le, e]
      rfl
    · rw [hφ]
      exact (hK.endLimit_triangleGaugedTerm hr hG (endLimit_of_convergesAtEnd (R := 0)
        (hS.contDiffOn.mono (endRegion_subset_triangleStrip 1)) contDiffOn_const hS.right)).tendsto
          hpos hs
  · have tf := hab.isTamedField hφl
      (hG.isGauge_leftFold (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num))
    refine ⟨_, isTurnedEnd_of_tendsto tf.contDiffOn
      (fun p hp => let ⟨β, hβ, _⟩ := tf.tamed p hp; ⟨β, hβ⟩) tf.tamed_left
      tf.left.contDiffOn_limit (fun τ _ s hs => tf.left.tendsto hneg hs)
      (fun τ _ s hs => tf.left.tendsto_fderivWithin hneg hs) (U := Iio (-R)) isOpen_Iio
      (Iio_mem_atBot (-R)) (fun q hq => ?_) fun s hs => tendsto_prod_of_endFilter ?_⟩
    · have hq2 : q.2.2 < -R := hq.2.2
      have e : leftFold (1 / 4) q.2 = q.2 :=
        (leftFold_eq (by norm_num) (by norm_num) q.2).1 (Or.inl (by linarith))
      have hqt : q.2 ∈ triangleStrip := ⟨⟨hq.2.1, mem_univ _⟩, fun h => by
        rw [mem_singleton_iff.1 h] at hq2
        linarith [(show ((0 : ℝ), (0 : ℝ)).2 = 0 from rfl).symm.trans_lt hq2]⟩
      rw [triangleGaugedFamily, if_pos hqt]
      show _ = Scaling.scaleToI q.1 (Ring.inverse (G (leftFold (1 / 4) q.2)) * lead _ Jab q.2 *
        G (leftFold (1 / 4) q.2))
      rw [(hlead q.2 ⟨hq.2.1, mem_univ _⟩).1 hq2.le, e]
      rfl
    · exact (hK.endLimit_triangleGaugedTerm hr hG (endLimit_of_convergesAtEnd (R := 0)
        (hS.contDiffOn.mono (endRegion_subset_triangleStrip (-1))) contDiffOn_const
          hS.left)).tendsto hneg hs

/-- The gauged family has a turned end at the middle corner. -/
theorem exists_isTurnedEnd_corner :
    ∃ Jl, Punctured.IsTurnedEnd atBot (F.bc.angle y)
      (Punctured.cornerPull 0 (triangleGaugedFamily (ContactIndependence.frameStructure r K) G))
      (Punctured.cornerPullTerm 0 (triangleGaugedFamily (ContactIndependence.frameStructure r K) G)
        (triangleGaugedTerm (ContactIndependence.frameStructure r K) r.potential G)) Jl := by
  set A := ContactIndependence.frameStructure r K
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  obtain ⟨Jab, Jbc, Jac, φl, φr, φc, R, hR, -, hbc, -, -, -, hφc, hlead⟩ :=
    hK.exists_end_leads hr
  have hneg : Tendsto (fun t : ℝ => (((-1 : ℤˣ) : ℤ) : ℝ) * t) atBot atTop :=
    tendsto_neg_atBot_atTop.congr fun t => by simp
  have tf := hbc.isTamedField hφc (hG.isGauge_cornerFold hr₀)
  set f := pathInGauge (reparam (cornerRep (scaledTriangleRep r K 0) (scaledFamily 0 K))
    cornerFold) Jbc fun q => G (cornerPoint (cornerFold q))
  set σ := holoMap sideCoordinate
  have hg := fun τ s hs => tendsto_comp_sideCoordinate (l := endLead Jbc y
    ((F.bc.frameβ y).restrictScalars ℝ) (F.bc.angle y)) tf.contDiffOn (τ₀ := τ) (s₀ := s) hs
    (tf.left.tendsto hneg hs) (tf.left.tendsto_fderivWithin hneg hs)
  -- deep at the corner the field is the gauged family
  have hdeep : ∀ w ∈ strip, w.2 < -R →
      σ (cornerFold w) = σ w ∧ σ w ∈ strip ∧ (σ w).2 < 0 ∧
        holoMap (cornerInv 0) w = cornerPoint (σ w) ∧
        holoMap (cornerInv 0) w ∈ triangleStrip ∧
        f (σ w) = triangleGaugedLead A G (holoMap (cornerInv 0) w) := fun w hw hw2 => by
    have hw0 : w.2 < 0 := by linarith
    obtain ⟨hs₁, hs₂, hs₃, -⟩ := sideCoordinate_spec hw hw0
    have hT : (σ w).2 ≤ -R := by linarith
    have e : cornerFold w = w := by
      simp [cornerFold, foldTime_of_le one_pos (show w.2 ≤ -(2 * 1) by linarith)]
    have e' : cornerFold (σ w) = σ w := by
      simp [cornerFold, foldTime_of_le one_pos (show (σ w).2 ≤ -(2 * 1) by linarith)]
    refine ⟨by rw [e], hs₁, by linarith, hs₃.symm, hs₃ ▸ (cornerPoint_mem hs₁ (by linarith)).1, ?_⟩
    show Ring.inverse (G (cornerPoint (cornerFold (σ w)))) * lead _ Jbc (σ w) *
      G (cornerPoint (cornerFold (σ w))) = _
    rw [(hlead (σ w) hs₁).2.2 hT, e', ← hs₃]
    rfl
  have hgf : ∀ w ∈ strip, w.2 < -R →
      f (σ (cornerFold w)) = triangleGaugedLead A G (holoMap (cornerInv 0) w) := fun w hw hw2 => by
    obtain ⟨h1, -, -, -, -, h2⟩ := hdeep w hw hw2
    rw [h1, h2]
  refine ⟨_, isTurnedEnd_of_tendsto (f := fun w => f (σ (cornerFold w)))
    (hg 0 0 (left_mem_Icc.2 zero_le_one)).1 (fun p hp => ?_) tf.tamed_left
    tf.left.contDiffOn_limit (fun τ _ s hs => (hg τ s hs).2.1) (fun τ _ s hs => (hg τ s hs).2.2)
    (U := Iio (-R)) isOpen_Iio (Iio_mem_atBot (-R)) (fun q hq => ?_) fun s hs => ?_⟩
  · obtain ⟨β, hβ, -⟩ :=
      tf.tamed _ (sideCoordinate_spec (cornerFold_mem hp).1 (cornerFold_mem hp).2).1
    exact ⟨β, hβ⟩
  · obtain ⟨-, -, -, -, h1, -⟩ := hdeep q.2 ⟨hq.2.1, mem_univ _⟩ hq.2.2
    rw [Punctured.cornerPull, triangleGaugedFamily, if_pos h1,
      hgf q.2 ⟨hq.2.1, mem_univ _⟩ hq.2.2]
  refine tendsto_prod_of_endFilter ?_
  have hT := ((hK.endLimit_cornerField_gauged hr hG).tendsto hneg (τ₀ := 0) hs).comp
    (tendsto_sideCoordinate_endFilter (τ₀ := 0) hs)
  have hrate : Tendsto (fun q : ℝ × ℝ × ℝ => sideRate q.2) (Gauge.endFilter 0 s atBot) (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun q =>
      norm_nonneg _) ((Punctured.eventually_end (Iio_mem_atBot (0 : ℝ))).mono fun q hq =>
        (sideRate_spec hq.2.2).2.1) ?_)
    exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)).comp
      (tendsto_snd.comp tendsto_snd)
  have hfac : Tendsto (fun q : ℝ × ℝ × ℝ =>
      Punctured.cornerFactor (f (σ (cornerFold q.2))) (sideRate q.2)) (Gauge.endFilter 0 s atBot)
      (𝓝 1) := by
    have h := (((Complex.continuous_re.tendsto (1 : ℂ)).comp hrate).smul_const
      (ContinuousLinearMap.id ℝ (Fin d → ℂ))).sub
        (((Complex.continuous_im.tendsto (1 : ℂ)).comp hrate).smul (hg 0 s hs).2.1)
    simp only [Complex.one_re, Complex.one_im, one_smul] at h
    convert h using 2
    · rfl
    · exact ((congrArg (ContinuousLinearMap.id ℝ (Fin d → ℂ) - ·) (zero_smul ℝ _)).trans
        (sub_zero (ContinuousLinearMap.id ℝ (Fin d → ℂ)))).symm
  have h := hfac.mul hT
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [Punctured.eventually_end (Iio_mem_atBot (-R))] with q hq
  have hw : q.2 ∈ strip := ⟨hq.2.1, mem_univ _⟩
  obtain ⟨-, -, hσ0, hx, hxt, -⟩ := hdeep q.2 hw hq.2.2
  have hq0 : q.2.2 < 0 := lt_of_lt_of_le hq.2.2 (by linarith)
  obtain ⟨β, hβ, -⟩ := hK.exists_form_gauged hr hG hxt
  have hone : triangleGaugedFamily A G (1, holoMap (cornerInv 0) q.2) =
      triangleGaugedLead A G (holoMap (cornerInv 0) q.2) := by
    rw [triangleGaugedFamily, if_pos hxt]
    exact Scaling.scaleToI_one hβ.sq (hβ.isUnit (right_mem_Icc.2 zero_le_one)).1
  have hne : Complex.exp (-(π * Complex.I * equivRealProdCLM.symm q.2)) ≠ 1 := fun e => by
    have h1 := inv_halfPlanePoint_mem_ball hq0
    rw [← cexp_neg_eq_inv, e, mem_ball_zero_iff, norm_one] at h1
    exact lt_irrefl _ h1
  have hκ : (cornerDeriv 0 (equivRealProdCLM.symm (holoMap (cornerInv 0) q.2)))⁻¹ =
      cornerDerivative (σ q.2) * sideRate q.2 := by
    rw [(sideRate_spec hq0).2.2, holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerDeriv,
      cornerExp_cornerInv hne, sub_sub_cancel, inv_div]
    rfl
  refine ContinuousLinearMap.ext fun u => ?_
  show Punctured.cornerFactor (f (σ (cornerFold q.2))) (sideRate q.2)
      (scaleBy (starRingEnd ℂ (cornerDerivative (σ q.2)))
          (triangleGaugedLead A G (cornerPoint (σ q.2)))
        (triangleGaugedTerm A r.potential G (cornerPoint (σ q.2)) u)) = _
  rw [Punctured.cornerPullTerm, ContinuousLinearMap.comp_apply, hone, hκ, hgf q.2 hw hq.2.2,
    scaleBy_conj, ← hx, Punctured.cornerFactor_cornerFactor
      (fun w => DFunLike.congr_fun hβ.sq w), mul_comm]

end IsTamedTriangleFamily

namespace IsTamedTriangleFamily

/-- **The operators of tamed families are Fredholm.** -/
theorem isFredholm (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hF : F.ExtendsLocally)
    (hr : IsOverTriangle r K ψ) :
    IsFredholm (triangleFieldMap d (ContactIndependence.frameStructure r K) r.potential) := by
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  have hK₀ := isComplexFamily_scaledFamily_zero K
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
    (Jac := fun _ => K 0) hF hr₀ hK₀
  obtain ⟨hxI, hyI, hvI⟩ := mem_inter_of_isOverTriangle hr
  set A := ContactIndependence.frameStructure r K
  set Kf := triangleGaugedFamily A G
  set S := triangleGaugedTerm A r.potential G
  obtain ⟨htop, hbot⟩ := hK.exists_isTurnedEnd_strip hr hG
  have hframed : Punctured.IsFramedStrip ({0} : Finset ℝ) Kf S (shiftEnd k (F.ac.angle v))
      (F.ab.angle x) fun _ => F.bc.angle y := by
    refine ⟨fun τ hτ p hp w => ?_, fun p => ?_, fun τ hτ p hp => ?_, ?_, ?_, htop, hbot,
      fun c => ?_⟩
    · rw [puncturedStrip_zero] at hp
      obtain ⟨β, hβ, -⟩ := hK.exists_form_gauged hr hG (p := p) hp
      simp only [Kf, triangleGaugedFamily, if_pos (show p ∈ triangleStrip from hp)]
      exact DFunLike.congr_fun (hβ.scale hτ).sq w
    · simp only [Kf, triangleGaugedFamily, Scaling.scaleToI_zero]
      split <;> rfl
    · rw [puncturedStrip_zero] at hp
      obtain ⟨β, hβ, hiso⟩ := hK.exists_form_gauged hr hG (p := p) hp
      refine ⟨β, fun w hw => ⟨hβ.form.pos w hw, ?_⟩, hiso⟩
      simp only [Kf, triangleGaugedFamily, if_pos (show p ∈ triangleStrip from hp)]
      exact (hβ.scale hτ).pos w hw
    · rw [puncturedStrip_zero]
      exact hK.contDiffOn_triangleGaugedFamily hr hG
    · rw [puncturedStrip_zero]
      have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ G strip) triangleStrip :=
        (hG.contDiffOn.fderivWithin uniqueDiffOn_triangleStrip le_rfl).congr fun p hp =>
          (fderivWithin_triangleStrip G hp).symm
      exact ((contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp).clm_comp
        (((hd.clm_apply contDiffOn_const).add ((hK.contDiffOn_frameStructure hr).clm_comp
          (hd.clm_apply contDiffOn_const))).add (hr.2.2.2.1.clm_comp hG.contDiffOn))).continuousOn
    · obtain ⟨c, hc⟩ := c
      obtain rfl := Finset.mem_singleton.1 hc
      exact hK.exists_isTurnedEnd_corner hr hG
  obtain ⟨hGs, hGs'⟩ := hG.isScaledGauge hr₀ hK₀
  have hinv : ∀ p ∈ openStrip, ∀ w, Ring.inverse (G p) (G p w) = w ∧
      G p (Ring.inverse (G p) w) = w := fun p hp w =>
    ⟨DFunLike.congr_fun
        (Ring.inverse_mul_cancel _ (hG.isUnit (openStrip_subset_triangleStrip hp))) w,
      DFunLike.congr_fun
        (Ring.mul_inverse_cancel _ (hG.isUnit (openStrip_subset_triangleStrip hp))) w⟩
  obtain ⟨e, e', he, he'⟩ :=
    Punctured.exists_gaugeEquiv (p := 4) (hC := isSpaced_zero) hGs hGs' hinv
  set D := triangleFieldMap d A r.potential
  set L := (e'.symm : TriangleE d →L[ℝ] TriangleE d) ∘L D ∘L
    (e : TriangleW d →L[ℝ] TriangleW d) with hLdef
  have hL : ∀ η : TriangleW d, L η =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun p =>
      ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ))) p).2.1 +
        Kf (1, p) ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ))) p).2.2 +
        Punctured.scale ({0} : Finset ℝ) p •
          S p ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ))) p).1 := by
    intro η
    filter_upwards [he' (L η), (hK.isTriangleField hF hr).coeFn_triangleFieldMap (e η), he η,
      ae_mem_openStrip] with p h₁ h₂ h₃ hp
    have hp' := openStrip_subset_triangleStrip hp
    have hLe : e' (L η) = D (e η) := by simp [hLdef]
    rw [hLe] at h₁
    refine (hinv p hp _).1.symm.trans ?_
    rw [← h₁, h₂, h₃]
    obtain ⟨β, hβ, -⟩ := hK.exists_form_gauged hr hG hp'
    have hone : Kf (1, p) = triangleGaugedLead A G p := by
      simp only [Kf, triangleGaugedFamily, if_pos hp']
      exact Scaling.scaleToI_one hβ.sq (hβ.isUnit (right_mem_Icc.2 zero_le_one)).1
    have hder : fderiv ℝ G p = fderivWithin ℝ G strip p :=
      (fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hp)
        fun q hq => (openStrip_subset_triangleStrip hq).1)).symm
    set η' := (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ))) p
    simp only [Punctured.gaugeField, CR.gaugeJet_apply, hone, hder, triangleGaugedLead, S,
      triangleGaugedTerm, mul_apply_eq_comp, add_apply, smul_apply, map_add, map_smul,
      (hinv p hp _).1, smul_add]
    abel
  obtain ⟨hFr, -⟩ := hframed.isFredholm_index isSpaced_zero two_lt_four four_ne_top
    (isGeneric_shiftEnd k (F.ac.isGeneric v hvI)) (F.ab.isGeneric x hxI)
    (fun _ => F.bc.isGeneric y hyI) hL
  obtain ⟨hF', -⟩ := FloerAnalysis.isFredholm_equiv_comp hFr e.symm e'
  have heq : (e' : TriangleE d →L[ℝ] TriangleE d) ∘L L ∘L
      (e.symm : TriangleW d →L[ℝ] TriangleW d) = D := by
    refine ContinuousLinearMap.ext fun η => ?_
    simp [hLdef]
  rwa [heq] at hF'

/-- **The realisation.** -/
theorem realises (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hF : F.ExtendsLocally)
    (hr : IsOverTriangle r K ψ) :
    (triangleSpaces d).Realises (triangleOperator r K)
      (triangleFieldMap d (ContactIndependence.frameStructure r K) r.potential) :=
  (hK.isTriangleField hF hr).realises_triangleFieldMap (hK.isFredholm hF hr)

end IsTamedTriangleFamily

end FarFloer.Signs
