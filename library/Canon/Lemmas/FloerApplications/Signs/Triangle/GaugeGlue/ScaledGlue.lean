/-
Scaling commutes with gluing on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledRep
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Static
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.CornerGlue

/-!
# Scaled glued representatives

The representative moved with the scaling differs from the old one only deep in the middle
corner, so moving commutes with gluing at the two ends, and at the middle corner, where the moved
glued representative is glued from the moved one and the strip with the scaled path.

## Main results

* `FarFloer.Signs.scaledTriangleRep_glueIncoming`,
  `FarFloer.Signs.scaledTriangleRep_glueOutgoing`: the two ends.
* `FarFloer.Signs.exists_scaledTriangleRep_glueCorner`: the middle corner, on the triangle.
* `FarFloer.Signs.isTriangleStatic_scaledTriangleRep`: moved static representatives are static.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set HeegaardFloer
open FloerAnalysis (EndomorphismFamily)
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate cornerDerivative
  cornerRep scaleBy IsTriangleStatic IsOverTriangle)
open FarFloer.ContactIndependence.TriangleOrientation (glueIncoming glueOutgoing glueCorner
  stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {t T : ℝ}

/-- The structure in the frame at a point reads the map and the frames there. -/
theorem frameStructure_congr_point {q : StripRep d X} {p : ℝ × ℝ}
    (hm : q.map p = r.map p) (hf : q.frame p = r.frame p) (hc : q.coframe p = r.coframe p)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    ContactIndependence.frameStructure q K p = ContactIndependence.frameStructure r K p := by
  show (q.coframe p).comp
    ((K (stripPoint p) (q.map p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (q.frame p)) = _
  rw [hf, hc]
  exact congrArg (fun z => (r.coframe p).comp
    ((K (stripPoint p) z : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame p))) hm

/-- A moved representative reads the map, the frames and the potential at the point. -/
theorem scaledTriangleRep_potential_congr {q : StripRep d X} {p : ℝ × ℝ}
    (hm : q.map p = r.map p) (hf : q.frame p = r.frame p) (hc : q.coframe p = r.coframe p)
    (hp : q.potential p = r.potential p) :
    (scaledTriangleRep q K t).potential p = (scaledTriangleRep r K t).potential p := by
  show q.potential p + _ = r.potential p + _
  rw [hp, frameStructure_congr_point hm hf hc, frameStructure_congr_point hm hf hc]

/-- Moving commutes with gluing at the first corner. -/
theorem scaledTriangleRep_glueIncoming (hT : 1 ≤ T) :
    scaledTriangleRep (glueIncoming r' r T) K t = glueIncoming r' (scaledTriangleRep r K t) T := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun p => ?_)))
  show (scaledTriangleRep (glueIncoming r' r T) K t).potential p =
    if p.2 ≤ -T then r'.potential (p.1, p.2 + 2 * T) else (scaledTriangleRep r K t).potential p
  split_ifs with h
  · rw [scaledTriangleRep_potential_of_le
      (neg_one_le_snd_cornerCoordinate (by linarith [neg_le_abs p.2]))]
    exact if_pos h
  · exact scaledTriangleRep_potential_congr (if_neg h) (if_neg h) (if_neg h) (if_neg h)

/-- Moving commutes with gluing at the last corner. -/
theorem scaledTriangleRep_glueOutgoing (hT : 1 ≤ T) :
    scaledTriangleRep (glueOutgoing r r' T) K t = glueOutgoing (scaledTriangleRep r K t) r' T := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun p => ?_)))
  show (scaledTriangleRep (glueOutgoing r r' T) K t).potential p =
    if T ≤ p.2 then r'.potential (p.1, p.2 - 2 * T) else (scaledTriangleRep r K t).potential p
  split_ifs with h
  · rw [scaledTriangleRep_potential_of_le
      (neg_one_le_snd_cornerCoordinate (by linarith [le_abs_self p.2]))]
    exact if_pos h
  · exact scaledTriangleRep_potential_congr (if_neg h) (if_neg h) (if_neg h) (if_neg h)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tβ Tγ : Set X} {y' y : X}
  {φ : WhitneyClass Tβ Tγ y' y} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R : ℝ}

/-- **Moving commutes with gluing at the middle corner**, on the triangle: there the strip is
read with the scaled path. -/
theorem exists_scaledTriangleRep_glueCorner (hr' : r'.IsOver φ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (w : Fin d → ℂ),
      (show Fin d → ℂ from Jbc s q (show Fin d → ℂ from Jbc s q w)) = -w) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ t : ℝ, ∀ p ∈ triangleStrip,
      (scaledTriangleRep (glueCorner r r' Jbc T) K t).potential p =
        (glueCorner (scaledTriangleRep r K t) r'
          (FloerAnalysis.Scaling.scaledPath (fun _ _ => t) Jbc) T).potential p := by
  obtain ⟨Rs, hRs1, hRs⟩ := exists_forall_cornerCoordinate_small
  refine ⟨max (max R Rs) 2, fun T hT t p hp => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨hTR, hTs⟩, hT2⟩ := hT
  by_cases h : (cornerCoordinate p).2 ≤ -T
  · obtain ⟨hm, hcp, -⟩ := hRs p hp (h.trans (neg_le_neg hTs))
    set q := stripPointAtCorner T p with hqd
    have hK : K (stripPoint p) = Jbc (cornerCoordinate p).1 := by
      have := ((hst.2 (cornerCoordinate p).1 hm.1 (cornerCoordinate p).2
        (h.trans (neg_le_neg hTR))).2.2).2.2.2
      rwa [hcp] at this
    have hq : q ∈ strip := ⟨hm.1, mem_univ _⟩
    have hA : ContactIndependence.frameStructure (glueCorner r r' Jbc T) K p =
        (r'.coframe q).comp
          ((Jbc q.1 (r'.map q) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r'.frame q)) := by
      rw [frameStructure_congr_point (q := glueCorner r r' Jbc T) (p := p)
        (r := (fun _ => r'.map q, fun _ => r'.frame q, fun _ => r'.coframe q,
          fun _ => r'.potential q)) (if_pos h) (if_pos h) (if_pos h)]
      show (r'.coframe q).comp
        ((K (stripPoint p) (r'.map q) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r'.frame q)) = _
      rw [hK]
      rfl
    have hAt : ContactIndependence.frameStructure (glueCorner r r' Jbc T) (scaledFamily t K) p =
        (r'.coframe q).comp
          ((FloerAnalysis.Scaling.scaledPath (fun _ _ => t) Jbc q.1 (r'.map q) :
            (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r'.frame q)) := by
      rw [frameStructure_congr_point (q := glueCorner r r' Jbc T) (p := p)
        (r := (fun _ => r'.map q, fun _ => r'.frame q, fun _ => r'.coframe q,
          fun _ => r'.potential q)) (if_pos h) (if_pos h) (if_pos h)]
      show (r'.coframe q).comp
        ((FloerAnalysis.Scaling.scaleToI (E := Fin d → ℂ) t (FloerAnalysis.Scaling.modelMap
          (K (stripPoint p) (r'.map q)))).comp (r'.frame q)) = _
      rw [hK]
      rfl
    have hsq' : ContactIndependence.frameStructure (glueCorner r r' Jbc T) K p *
        ContactIndependence.frameStructure (glueCorner r r' Jbc T) K p = -1 := by
      refine frameStructure_sq ?_ fun w => ?_
      · simp only [glueCorner, StripRep.coframe, StripRep.frame, if_pos h]
        exact hr'.2.1 q hq
      · rw [hK]
        exact hsq (cornerCoordinate p).1 hm.1 _ w
    show (glueCorner r r' Jbc T).potential p + Real.smoothTransition (-1 - (cornerCoordinate p).2) •
      (scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹
          (ContactIndependence.frameStructure (glueCorner r r' Jbc T) (scaledFamily t K) p) *
        (scaleBy (conj (cornerDerivative (cornerCoordinate p)))
          (ContactIndependence.frameStructure (glueCorner r r' Jbc T) K p) *
            (glueCorner r r' Jbc T).potential p) - (glueCorner r r' Jbc T).potential p) = _
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel,
      show (glueCorner r r' Jbc T).potential p =
        scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹
          (ContactIndependence.frameStructure (glueCorner r r' Jbc T) K p) * r'.potential q by
        rw [hA]
        simp only [glueCorner, StripRep.potential, if_pos h]
        rfl,
      ← mul_assoc (scaleBy (conj (cornerDerivative (cornerCoordinate p))) _),
      scaleBy_mul_scaleBy hsq',
      mul_inv_cancel₀ ((map_ne_zero _).2
        (cornerDerivative_ne_zero (show (cornerCoordinate p).2 < 0 by linarith))),
      scaleBy_one, one_mul, hAt]
    simp only [glueCorner, StripRep.potential, if_pos h]
    rfl
  · simp only [glueCorner, StripRep.potential, if_neg h]
    exact scaledTriangleRep_potential_congr (if_neg h) (if_neg h) (if_neg h) (if_neg h)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The corner of a representative reads its map and frame at the corner points. -/
private theorem map_frame_cornerRep_apply (x : StripRep d X)
    (K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (q : ℝ × ℝ) :
    (cornerRep x K').map q = x.map (cornerPoint q) ∧
      (cornerRep x K').frame q = x.frame (cornerPoint q) :=
  ⟨rfl, rfl⟩

variable {Tα : Set X} {x v : X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **A moved static representative is static**, for the scaled paths. -/
theorem isTriangleStatic_scaledTriangleRep (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hsq : ∀ p ∈ triangleStrip, ContactIndependence.frameStructure r (scaledFamily t K) p *
      ContactIndependence.frameStructure r (scaledFamily t K) p = -1) :
    IsTriangleStatic (scaledTriangleRep r K t) (scaledFamily t K)
      (FloerAnalysis.Scaling.scaledPath (fun _ _ => t) Jab)
      (FloerAnalysis.Scaling.scaledPath (fun _ _ => t) Jbc)
      (FloerAnalysis.Scaling.scaledPath (fun _ _ => t) Jac) (max R 2) := by
  refine ⟨hst.1.trans (le_max_left _ _), fun s hs u hu => ?_⟩
  have hR1 := hst.1
  have hu1 : u ≤ -R := hu.trans (neg_le_neg (le_max_left _ _))
  have hu2 : u ≤ -2 := hu.trans (neg_le_neg (le_max_right _ _))
  set M := max R 2
  have hM : -M ≤ -R := neg_le_neg (le_max_left _ _)
  have hM2 : -M ≤ -2 := neg_le_neg (le_max_right _ _)
  obtain ⟨a, b, c⟩ := hst.2 s hs u hu1
  obtain ⟨a', b', c'⟩ := hst.2 s hs (-M) hM
  rw [neg_neg] at b'
  have side : ∀ w : ℝ, 1 ≤ |w| → (scaledTriangleRep r K t).potential (s, w) = r.potential (s, w) :=
    fun w hw => scaledTriangleRep_potential_of_le (neg_one_le_snd_cornerCoordinate hw)
  have corner : ∀ w ≤ -2, (cornerRep (scaledTriangleRep r K t) (scaledFamily t K)).potential
      (s, w) = (cornerRep r K).potential (s, w) := fun w hw =>
    cornerRep_scaledTriangleRep_potential (q := (s, w)) ⟨hs, mem_univ _⟩ hw
      (hsq _ (cornerPoint_mem (q := (s, w)) ⟨hs, mem_univ _⟩ (show w < 0 by linarith)).1)
  have hc₁ : (cornerRep (scaledTriangleRep r K t) (scaledFamily t K)).map (s, u) =
      (cornerRep (scaledTriangleRep r K t) (scaledFamily t K)).map (s, -M) := by
    simp only [(map_frame_cornerRep_apply _ _ _).1]
    exact c.1.trans c'.1.symm
  have hc₂ : (cornerRep (scaledTriangleRep r K t) (scaledFamily t K)).frame (s, u) =
      (cornerRep (scaledTriangleRep r K t) (scaledFamily t K)).frame (s, -M) := by
    simp only [(map_frame_cornerRep_apply _ _ _).2]
    exact c.2.1.trans c'.2.1.symm
  refine ⟨⟨a.1.trans a'.1.symm, a.2.1.trans a'.2.1.symm, ?_, ?_⟩,
    ⟨b.1.trans b'.1.symm, b.2.1.trans b'.2.1.symm, ?_, ?_⟩, hc₁, hc₂, ?_, ?_⟩
  · rw [side u (le_abs.2 (Or.inr (by linarith))), side (-M) (le_abs.2 (Or.inr (by linarith))),
      a.2.2.1, a'.2.2.1]
  · funext q
    simp only [scaledFamily, FloerAnalysis.Scaling.scaledPath, a.2.2.2]
    rfl
  · rw [side (-u) (le_abs.2 (Or.inl (by linarith))), side M (le_abs.2 (Or.inl (by linarith))),
      b.2.2.1, b'.2.2.1]
  · funext q
    simp only [scaledFamily, FloerAnalysis.Scaling.scaledPath, b.2.2.2]
    rfl
  · rw [corner u hu2, corner (-M) hM2, c.2.2.1, c'.2.2.1]
  · funext q
    simp only [scaledFamily, FloerAnalysis.Scaling.scaledPath, c.2.2.2]
    rfl

end FarFloer.Signs
