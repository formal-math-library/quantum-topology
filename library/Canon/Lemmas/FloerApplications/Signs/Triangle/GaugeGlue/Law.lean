/-
The laws of gluing for the signs at the complex family on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Borders
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GlueBase
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystemNormal

/-!
# Gluing at the complex family

For a system of signs of the normal forms on the triangle the signs read in gauges multiply under
gluing at each corner: in the glued gauge a glued border is glued from the borders read in gauges,
one of which is turned, and a turn does not change the signs.

## Main results

* `FarFloer.Signs.IsTriangleGauge.triangleGaugeSign_turn_sides`,
  `FarFloer.Signs.IsTriangleGauge.triangleGaugeSign_turn_middle`: turns keep the signs.
* `FarFloer.Signs.exists_triangleGaugeSign_glueIncoming`,
  `FarFloer.Signs.exists_triangleGaugeSign_glueOutgoing`,
  `FarFloer.Signs.exists_triangleGaugeSign_glueCorner`: the three laws.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate cornerRep
  IsOverTriangle IsTriangleStatic triangleTargets triangleSections triangleForms triangleOperator)
open FarFloer.ContactIndependence.TriangleOrientation (glueIncoming glueOutgoing glueCorner
  incomingBorder outgoingBorder cornerBorder stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x' x y' y v v' : X} {r r' : StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {k k' : ℤ} {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f f' : StripBorder d}
  {R R' ρ ρ' : ℝ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

namespace IsTriangleGauge

/-- **The sign does not change under the turn at the two ends.** -/
theorem triangleGaugeSign_turn_sides (hsgn : IsTriangleSignSystem s sgn)
    (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K)
    (k' : ℤ) (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleGaugeSign sgn (F.turnFirst k') r x y v (k + k')
        (fun p => G p * phaseField sidePhase k' p) f = triangleGaugeSign sgn F r x y v k G f := by
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) hr k
  have hH := hG.turn_sides hr hK k'
  have e : shiftEnd (k + k') (F.ac.angle v) = shiftEnd k' (shiftEnd k (F.ac.angle v)) := by
    rw [shiftEnd_add, add_comm k k']
  have key := hsgn.turn_sides _ _ _ ha hb hc (gaugePotential r G)
    (changeBorder G (fun p => Ring.inverse (G p)) f) k' (hG.isTrianglePotential hr hK)
    (hG.isTriangleFraming hr hK hf)
  rw [← hG.changeBorder_mul_phase sidePhase k' hf.1] at key
  rw [triangleGaugeSign, triangleGaugeSign, ← key]
  obtain ⟨ha', hb', hc'⟩ := isGeneric_corners (F := F.turnFirst k') hr (k + k')
  refine (((hsgn.isModelSign _ _ _ ha' hb' hc').congr ha' hb' hc'
    (hH.isTrianglePotential hr hK) (fun p hp =>
      (hG.gaugePotential_mul_phase hr isTurnPhase_sidePhase.contDiffOn k' hp).symm)
    (hH.isTriangleFraming hr hK hf)).symm).trans ?_
  show sgn (shiftEnd k' (F.ab.angle x)) (F.bc.angle y) (shiftEnd (k + k') (F.ac.angle v)) _ _ = _
  rw [e]

/-- **The sign does not change under the turn at the middle corner and the right end.** -/
theorem triangleGaugeSign_turn_middle (hsgn : IsTriangleSignSystem s sgn)
    (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K)
    (k' : ℤ) (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleGaugeSign sgn (F.turnMiddle k') r x y v (k + k')
        (fun p => G p * phaseField middlePhase k' p) f = triangleGaugeSign sgn F r x y v k G f := by
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) hr k
  have hH := hG.turn_middle hr hK k'
  have e : shiftEnd (k + k') (F.ac.angle v) = shiftEnd k' (shiftEnd k (F.ac.angle v)) := by
    rw [shiftEnd_add, add_comm k k']
  have key := hsgn.turn_middle _ _ _ ha hb hc (gaugePotential r G)
    (changeBorder G (fun p => Ring.inverse (G p)) f) k' (hG.isTrianglePotential hr hK)
    (hG.isTriangleFraming hr hK hf)
  rw [← hG.changeBorder_mul_phase middlePhase k' hf.1] at key
  rw [triangleGaugeSign, triangleGaugeSign, ← key]
  obtain ⟨ha', hb', hc'⟩ := isGeneric_corners (F := F.turnMiddle k') hr (k + k')
  refine (((hsgn.isModelSign _ _ _ ha' hb' hc').congr ha' hb' hc'
    (hH.isTrianglePotential hr hK) (fun p hp =>
      (hG.gaugePotential_mul_phase hr isTurnPhase_middlePhase.contDiffOn k' hp).symm)
    (hH.isTriangleFraming hr hK hf)).symm).trans ?_
  show sgn (F.ab.angle x) (shiftEnd k' (F.bc.angle y)) (shiftEnd (k + k') (F.ac.angle v)) _ _ = _
  rw [e]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A static gauge turned by a phase that stands still near the corners is static. -/
theorem exists_static_mul {φ : ℝ × ℝ → ℝ} {R'' : ℝ}
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -R')))
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R'', φ (s, t) = φ (s, -R'') ∧ φ (s, -t) = φ (s, R'') ∧
      φ (cornerPoint (s, t)) = φ (cornerPoint (s, -R''))) (k' : ℤ) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -max R' R'',
      (fun p => G p * phaseField (d := d) φ k' p) (s, t) =
          (fun p => G p * phaseField (d := d) φ k' p) (s, -max R' R'') ∧
        (fun p => G p * phaseField (d := d) φ k' p) (s, -t) =
          (fun p => G p * phaseField (d := d) φ k' p) (s, max R' R'') ∧
        (fun p => G p * phaseField (d := d) φ k' p) (cornerPoint (s, t)) =
          (fun p => G p * phaseField (d := d) φ k' p) (cornerPoint (s, -max R' R'')) := by
  intro s hs t ht
  have h1 : t ≤ -R' := ht.trans (neg_le_neg (le_max_left _ _))
  have h2 : t ≤ -R'' := ht.trans (neg_le_neg (le_max_right _ _))
  have h3 : -max R' R'' ≤ -R' := neg_le_neg (le_max_left _ _)
  have h4 : -max R' R'' ≤ -R'' := neg_le_neg (le_max_right _ _)
  obtain ⟨a1, a2, a3⟩ := hGst s hs t h1
  obtain ⟨b1, b2, b3⟩ := hGst s hs _ h3
  obtain ⟨c1, c2, c3⟩ := hφ s hs t h2
  obtain ⟨d1, d2, d3⟩ := hφ s hs _ h4
  rw [neg_neg] at b2 d2
  simp only [phaseField]
  exact ⟨by rw [a1, b1, c1, d1], by rw [a2, b2, c2, d2], by rw [a3, b3, c3, d3]⟩

end IsTriangleGauge

/-- The two turns stand still near the corners. -/
theorem phases_static : ∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R,
    (sidePhase (s, t) = sidePhase (s, -R) ∧ sidePhase (s, -t) = sidePhase (s, R) ∧
      sidePhase (cornerPoint (s, t)) = sidePhase (cornerPoint (s, -R))) ∧
    middlePhase (s, t) = middlePhase (s, -R) ∧ middlePhase (s, -t) = middlePhase (s, R) ∧
      middlePhase (cornerPoint (s, t)) = middlePhase (cornerPoint (s, -R)) := by
  obtain ⟨Rp, hRp1, hRp⟩ := phases_cornerPoint
  refine ⟨Rp, fun s hs t ht => ?_⟩
  have hc : ∀ u ≤ -Rp, sidePhase (cornerPoint (s, u)) = 0 ∧
      middlePhase (cornerPoint (s, u)) = s - 1 := fun u hu => hRp (s, u) hs hu
  refine ⟨⟨?_, ?_, by rw [(hc t ht).1, (hc _ le_rfl).1]⟩, ?_, ?_,
    by rw [(hc t ht).2, (hc _ le_rfl).2]⟩
  · rw [sidePhase_tail s (by rw [abs_of_nonpos (by linarith)]; linarith),
      sidePhase_tail s (by rw [abs_of_nonpos (by linarith)]; linarith)]
  · rw [sidePhase_tail s (by rw [abs_of_nonneg (by linarith)]; linarith),
      sidePhase_tail s (by rw [abs_of_nonneg (by linarith)]; linarith)]
  · rw [(middlePhase_tail s).1 (by linarith), (middlePhase_tail s).1 (by linarith)]
  · rw [(middlePhase_tail s).2 (by linarith), (middlePhase_tail s).2 (by linarith)]

/-- **At the complex family the signs multiply under gluing at the first corner.** -/
theorem exists_triangleGaugeSign_glueIncoming (hI : IsTamedPath Tα Tβ (complexPath d X))
    (hF : F.ab.ExtendsLocally) (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn)
    {φ : WhitneyClass Tα Tβ x' x} (hr' : r'.IsOver φ) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) (hG' : IsGauge F.ab r' x' x k' G')
    (hG : IsTriangleGauge F r x y v k G) (hst' : r'.IsStaticBeyond R)
    (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = r.frame (s, -R))
    (hG'st : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G' (s, t) = G' (s, t'))
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -R')))
    (hf' : f'.IsFraming (r'.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hf'w : IsWindowed f' ρ') (hfw : IsTriangleWindowed f ρ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : FloerAnalysis.TriangleClass Tα Tβ Tγ x' y v,
      IsOverTriangle (glueIncoming r' r T) K χ →
        ∃ G'', IsTriangleGauge F (glueIncoming r' r T) x' y v (k + k') G'' ∧
          triangleGaugeSign sgn F (glueIncoming r' r T) x' y v (k + k') G''
              ((incomingBorder f' T).append f) =
            (-1) ^ (f'.m * (f.m + f.n)) *
              (gaugeSign s F.ab r' x' x k' G' f' * triangleGaugeSign sgn F r x y v k G f) := by
  set H := fun p => G p * phaseField (d := d) sidePhase k' p
  have hH : IsTriangleGauge (F.turnFirst k') r x y v (k + k') H := hG.turn_sides hr hK k'
  obtain ⟨Rp, hRp⟩ := phases_static
  have hHst := IsTriangleGauge.exists_static_mul hGst
    (φ := sidePhase) (fun s hs t ht => (hRp s hs t ht).1) k'
  obtain ⟨Ra, S', hS'e, hS', hS's⟩ := hG'.exists_static_potential hr' hst' hG'st
  obtain ⟨Rb, S, hSe, hS, hSs⟩ := hH.exists_static_potential hr hK hst hHst
  obtain ⟨ha', ha⟩ := isGeneric_ends (F := F.ab) hr' k'
  obtain ⟨-, hb, hc⟩ := isGeneric_corners (F := F) hr (k + k')
  set g' := changeBorder G' (fun p => Ring.inverse (G' p)) f'
  set g := changeBorder H (fun p => Ring.inverse (H p)) f
  have hg' : IsModelFraming g' S' := by
    show g'.IsFraming (modelOperator S') _ _ _
    rw [modelOperator_congr hS'e]
    exact hG'.isModelFraming hI hF hr' hf'
  have hg : IsTriangleFraming g S := by
    show g.IsFraming (triangleModelOperator S) _ _ _
    rw [triangleModelOperator_congr hSe]
    exact hH.isTriangleFraming hr hK hf
  have hi : IsIncomingSign (F.ab.angle x') (shiftEnd k' (F.ab.angle x)) (F.bc.angle y)
      (shiftEnd (k + k') (F.ac.angle v)) (s _ _) (sgn _ _ _) (sgn _ _ _) 1 :=
    hsgn.incoming _ _ _ _ ha' ha hb hc
  obtain ⟨T₁, hT₁⟩ := exists_gauge_glueIncoming hr' hr hK hG' hG hst' hst hseam hG'st hGst
  obtain ⟨T₂, hT₂⟩ := hi (max Ra Rb) S' S g' g hS' (hS's.mono (le_max_left _ _)) hS
    (hSs.mono (le_max_right _ _)) hg' hg
  refine ⟨max (max T₁ T₂) (max ρ ρ'), fun T hT χ hχ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hT
  obtain ⟨hK', hKp⟩ := hT₁ T h1
  obtain ⟨hfr, hval⟩ := hT₂ T h2
  refine ⟨_, hK', ?_⟩
  have heq : EqOn (incomingField S' S T)
      (gaugePotential (glueIncoming r' r T) (incomingField G' H T)) triangleStrip := by
    intro p hp
    rw [hKp hp]
    simp only [incomingField]
    split
    · exact hS'e (show (p.1, p.2 + 2 * T) ∈ strip from ⟨hp.1.1, mem_univ _⟩)
    · exact (hSe hp).trans
        (hG.gaugePotential_mul_phase hr isTurnPhase_sidePhase.contDiffOn k' hp)
  have hb' : changeBorder (incomingField G' H T)
      (fun p => Ring.inverse (incomingField G' H T p)) ((incomingBorder f' T).append f) =
      (incomingBorder g' T).append g := by
    rw [changeBorder_append, changeBorder_incomingBorder hf'w h4,
      changeBorder_eq_of_windowed hfw hf.1 (H := H) fun p _ hρ _ => ?_]
    exact if_neg fun h => by linarith [neg_abs_le p.2]
  obtain ⟨hx', -, -⟩ := isGeneric_corners (F := F) hχ (k + k')
  have hpot := (hK'.isTrianglePotential hχ hK).congr heq
  have e1 : s _ _ S' g' = gaugeSign s F.ab r' x' x k' G' f' :=
    (hs.isModelSign _ _ ha' ha).congr ha' ha (hG'.isPotential hr') hS'e
      (hG'.isModelFraming hI hF hr' hf')
  have e2 : sgn (shiftEnd k' (F.ab.angle x)) (F.bc.angle y) (shiftEnd (k + k') (F.ac.angle v)) S g =
      triangleGaugeSign sgn F r x y v k G f :=
    ((hsgn.isModelSign _ _ _ ha hb hc).congr ha hb hc (hH.isTrianglePotential hr hK) hSe
      (hH.isTriangleFraming hr hK hf)).trans (hG.triangleGaugeSign_turn_sides hsgn hr hK k' hf)
  show sgn (F.ab.angle x') (F.bc.angle y) (shiftEnd (k + k') (F.ac.angle v))
    (gaugePotential (glueIncoming r' r T) (incomingField G' H T))
    (changeBorder (incomingField G' H T) (fun p => Ring.inverse (incomingField G' H T p))
      ((incomingBorder f' T).append f)) = _
  rw [hb', (hsgn.isModelSign _ _ _ hx' hb hc).congr hx' hb hc hpot heq.symm hfr, hval, one_mul,
    e1, e2, (changeBorder_level G' _ f').1, (changeBorder_level H _ f).1,
    (changeBorder_level H _ f).2]

/-- **At the complex family the signs multiply under gluing at the last corner.** -/
theorem exists_triangleGaugeSign_glueOutgoing (hI : IsTamedPath Tα Tγ (complexPath d X))
    (hF : F.ac.ExtendsLocally) (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn)
    {φ : WhitneyClass Tα Tγ v v'} (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ)
    (hK : IsComplexFamily K) (hG : IsTriangleGauge F r x y v k G)
    (hG' : IsGauge F.ac r' v v' k' G') (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, R) = r'.frame (s, -R))
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -R')))
    (hG'st : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G' (s, t) = G' (s, t'))
    (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hf' : f'.IsFraming (r'.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hfw : IsTriangleWindowed f ρ) (hf'w : IsWindowed f' ρ') :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v',
      IsOverTriangle (glueOutgoing r r' T) K χ →
        ∃ G'', IsTriangleGauge F (glueOutgoing r r' T) x y v' (k + k') G'' ∧
          triangleGaugeSign sgn F (glueOutgoing r r' T) x y v' (k + k') G''
              (f.append (outgoingBorder f' T)) =
            (-1) ^ (f.m * (f'.m + f'.n)) *
              (triangleGaugeSign sgn F r x y v k G f * gaugeSign s F.ac r' v v' k' G' f') := by
  obtain ⟨Ra, S', hS'e, hS', hS's⟩ := hG'.exists_static_potential hr' hst' hG'st
  obtain ⟨Rb, S, hSe, hS, hSs⟩ := hG.exists_static_potential hr hK hst hGst
  obtain ⟨hv, hv'⟩ := isGeneric_ends (F := F.ac) hr' k'
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) hr k
  have hc' := hv'.shiftEnd k
  set H := fun q : ℝ × ℝ => G' q * FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1
  set g' := changeBorder G' (fun p => Ring.inverse (G' p)) f'
  set g := changeBorder G (fun p => Ring.inverse (G p)) f
  have hg' : IsModelFraming g' S' := by
    show g'.IsFraming (modelOperator S') _ _ _
    rw [modelOperator_congr hS'e]
    exact hG'.isModelFraming hI hF hr' hf'
  have hg : IsTriangleFraming g S := by
    show g.IsFraming (triangleModelOperator S) _ _ _
    rw [triangleModelOperator_congr hSe]
    exact hG.isTriangleFraming hr hK hf
  obtain ⟨T₁, hT₁⟩ := exists_gauge_glueOutgoing hr hr' hG hG' hst hst' hseam hGst hG'st
  obtain ⟨T₂, hT₂⟩ := hsgn.outgoing _ _ _ _ ha hb hc hc' (max Ra Rb) S (turnPotential k S') g
    (g'.transport (turnSection k) (turnSection (-k))) hS (hSs.mono (le_max_right _ _))
    (hS'.turn k) ((hS's.mono (le_max_left _ _)).turn k) hg (hg'.turn hv hv' hS' k)
  refine ⟨max (max T₁ T₂) (max ρ ρ'), fun T hT χ hχ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hT
  obtain ⟨hK', hKp⟩ := hT₁ T h1
  obtain ⟨hfr, hval⟩ := hT₂ T h2
  refine ⟨_, hK', ?_⟩
  have heq : EqOn (outgoingField S (turnPotential k S') T)
      (gaugePotential (glueOutgoing r r' T) (outgoingField G H T)) triangleStrip := by
    intro p hp
    rw [hKp hp]
    simp only [outgoingField]
    split
    · simp only [turnPotential,
        hS'e (show (p.1, p.2 - 2 * T) ∈ strip from ⟨hp.1.1, mem_univ _⟩)]
    · exact hSe hp
  have hb' : changeBorder (outgoingField G H T)
      (fun p => Ring.inverse (outgoingField G H T p)) (f.append (outgoingBorder f' T)) =
      g.append (outgoingBorder (g'.transport (turnSection k) (turnSection (-k))) T) := by
    rw [changeBorder_append,
      changeBorder_outgoingBorder (fun p hp => hG'.isUnit hp) k hf'.1 hf'w h4,
      changeBorder_eq_of_windowed hfw hf.1 (H := G) fun p _ hρ _ => ?_]
    exact if_neg fun h => by linarith [le_abs_self p.2]
  have hsh : shiftEnd k (shiftEnd k' (F.ac.angle v')) = shiftEnd (k + k') (F.ac.angle v') :=
    shiftEnd_add k k' _
  have hpot : IsTrianglePotential (F.ab.angle x) (F.bc.angle y)
      (shiftEnd k (shiftEnd k' (F.ac.angle v'))) (outgoingField S (turnPotential k S') T) :=
    hsh ▸ (hK'.isTrianglePotential hχ hK).congr heq
  have e1 : sgn _ _ _ S g = triangleGaugeSign sgn F r x y v k G f :=
    (hsgn.isModelSign _ _ _ ha hb hc).congr ha hb hc (hG.isTrianglePotential hr hK) hSe
      (hG.isTriangleFraming hr hK hf)
  have e2 : s _ _ S' g' = gaugeSign s F.ac r' v v' k' G' f' :=
    (hs.isModelSign _ _ hv hv').congr hv hv' (hG'.isPotential hr') hS'e
      (hG'.isModelFraming hI hF hr' hf')
  show sgn (F.ab.angle x) (F.bc.angle y) (shiftEnd (k + k') (F.ac.angle v'))
    (gaugePotential (glueOutgoing r r' T) (outgoingField G H T))
    (changeBorder (outgoingField G H T) (fun p => Ring.inverse (outgoingField G H T p))
      (f.append (outgoingBorder f' T))) = _
  rw [hb', ← hsh, (hsgn.isModelSign _ _ _ ha hb hc').congr ha hb hc' hpot heq.symm hfr, hval,
    one_mul, hs.turn _ _ hv hv' S' g' k hS' hg', e1, e2, (transport_level _ _ g').1,
    (transport_level _ _ g').2, (changeBorder_level G' _ f').1, (changeBorder_level G' _ f').2,
    (changeBorder_level G _ f).1]

/-- **At the complex family the signs multiply under gluing at the middle corner**, with the sign
of passing the first corner. -/
theorem exists_triangleGaugeSign_glueCorner (hI : IsTamedPath Tβ Tγ (complexPath d X))
    (hF : F.bc.ExtendsLocally) (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn)
    {φ : WhitneyClass Tβ Tγ y' y} (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ)
    (hK : IsComplexFamily K) (hG : IsTriangleGauge F r x y v k G)
    (hG' : IsGauge F.bc r' y' y k' G') (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R))
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -R')))
    (hG'st : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G' (s, t) = G' (s, t'))
    (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hf' : f'.IsFraming (r'.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hfw : IsTriangleWindowed f ρ) (hf'w : IsWindowed f' ρ') :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y' v,
      IsOverTriangle (glueCorner r r' (complexPath d X) T) K χ →
        ∃ G'', IsTriangleGauge F (glueCorner r r' (complexPath d X) T) x y' v (k + k') G'' ∧
          IsTriangleFraming (changeBorder G'' (fun p => Ring.inverse (G'' p))
              ((cornerBorder r' (complexPath d X) f' T).append f))
            (gaugePotential (glueCorner r r' (complexPath d X) T) G'') ∧
          triangleGaugeSign sgn F (glueCorner r r' (complexPath d X) T) x y' v (k + k') G''
              ((cornerBorder r' (complexPath d X) f' T).append f) =
            (-1) ^ (f'.m * (f.m + f.n)) *
              ((-1) ^ ((endParity (F.ab.angle x)).val * (f'.m + f'.n)) *
                (gaugeSign s F.bc r' y' y k' G' f' * triangleGaugeSign sgn F r x y v k G f)) := by
  set H := fun p => G p * phaseField (d := d) middlePhase k' p
  have hH : IsTriangleGauge (F.turnMiddle k') r x y v (k + k') H := hG.turn_middle hr hK k'
  obtain ⟨Rp, hRp⟩ := phases_static
  have hHst := IsTriangleGauge.exists_static_mul hGst
    (φ := middlePhase) (fun s hs t ht => (hRp s hs t ht).2) k'
  obtain ⟨Ra, S', hS'e, hS', hS's⟩ := hG'.exists_static_potential hr' hst' hG'st
  obtain ⟨Rb, S, hSe, hS, hSs⟩ := hH.exists_static_potential hr hK hst hHst
  obtain ⟨hy', hy⟩ := isGeneric_ends (F := F.bc) hr' k'
  obtain ⟨ha, -, hc⟩ := isGeneric_corners (F := F) hr (k + k')
  set g' := changeBorder G' (fun p => Ring.inverse (G' p)) f'
  set g := changeBorder H (fun p => Ring.inverse (H p)) f
  have hg' : IsModelFraming g' S' := by
    show g'.IsFraming (modelOperator S') _ _ _
    rw [modelOperator_congr hS'e]
    exact hG'.isModelFraming hI hF hr' hf'
  have hg : IsTriangleFraming g S := by
    show g.IsFraming (triangleModelOperator S) _ _ _
    rw [triangleModelOperator_congr hSe]
    exact hH.isTriangleFraming hr hK hf
  have hi : IsCornerSign (F.bc.angle y') (shiftEnd k' (F.bc.angle y)) (F.ab.angle x)
      (shiftEnd (k + k') (F.ac.angle v)) (s _ _) (sgn _ _ _) (sgn _ _ _) 1 :=
    hsgn.corner _ _ _ _ hy' hy ha hc
  obtain ⟨T₁, hT₁⟩ := exists_gauge_glueCorner hr hr' hK
    (fun s q w => complexPath_apply s q w) hG hG' hst hst' hseam hGst hG'st
  obtain ⟨T₂, hT₂⟩ := hi (max Ra Rb) S S' g g' hS (hSs.mono (le_max_right _ _)) hS'
    (hS's.mono (le_max_left _ _)) hg hg'
  obtain ⟨T₃, hT₃⟩ := exists_changeBorder_cornerBorder hr' hG'
    (fun s q w => complexPath_apply (X := X) s q w) hf'w
  obtain ⟨Rs, -, hRs⟩ := exists_forall_cornerCoordinate_small
  refine ⟨max (max T₁ T₂) (max (max ρ T₃) Rs), fun T hT χ hχ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hT
  obtain ⟨hK', hKp⟩ := hT₁ T h1
  obtain ⟨hfr, hval⟩ := hT₂ T h2
  refine ⟨_, hK', ?_⟩
  set Kg := fun p => if (cornerCoordinate p).2 ≤ -T then G' (stripPointAtCorner T p) else H p
  have heq : EqOn (cornerGlueField S S' T)
      (gaugePotential (glueCorner r r' (complexPath d X) T) Kg) triangleStrip := by
    intro p hp
    rw [hKp hp]
    simp only [cornerGlueField]
    split_ifs with h
    · obtain ⟨hm, -⟩ := hRs p hp (h.trans (neg_le_neg h5))
      rw [hS'e (show stripPointAtCorner T p ∈ strip from ⟨hm.1, mem_univ _⟩)]
    · exact (hSe hp).trans
        (hG.gaugePotential_mul_phase hr isTurnPhase_middlePhase.contDiffOn k' hp)
  have hb' : changeBorder Kg (fun p => Ring.inverse (Kg p))
      ((cornerBorder r' (complexPath d X) f' T).append f) =
      (cornerModelBorder g' T).append g := by
    rw [changeBorder_append, hT₃ T h4 H,
      changeBorder_eq_of_windowed hfw hf.1 (H := H) fun p _ _ hρ => ?_]
    exact if_neg fun h => by linarith
  obtain ⟨-, hy'', -⟩ := isGeneric_corners (F := F) hχ (k + k')
  have hpot := (hK'.isTrianglePotential hχ hK).congr heq
  have e1 : s _ _ S' g' = gaugeSign s F.bc r' y' y k' G' f' :=
    (hs.isModelSign _ _ hy' hy).congr hy' hy (hG'.isPotential hr') hS'e
      (hG'.isModelFraming hI hF hr' hf')
  have e2 : sgn (F.ab.angle x) (shiftEnd k' (F.bc.angle y)) (shiftEnd (k + k') (F.ac.angle v)) S g =
      triangleGaugeSign sgn F r x y v k G f :=
    ((hsgn.isModelSign _ _ _ ha hy hc).congr ha hy hc (hH.isTrianglePotential hr hK) hSe
      (hH.isTriangleFraming hr hK hf)).trans (hG.triangleGaugeSign_turn_middle hsgn hr hK k' hf)
  refine ⟨?_, ?_⟩
  · show Border.IsFraming _ (triangleModelOperator _) _ _ _
    rw [hb', ← triangleModelOperator_congr heq]
    exact hfr
  show sgn (F.ab.angle x) (F.bc.angle y') (shiftEnd (k + k') (F.ac.angle v))
    (gaugePotential (glueCorner r r' (complexPath d X) T) Kg)
    (changeBorder Kg (fun p => Ring.inverse (Kg p))
      ((cornerBorder r' (complexPath d X) f' T).append f)) = _
  rw [hb', (hsgn.isModelSign _ _ _ ha hy'' hc).congr ha hy'' hc hpot heq.symm hfr, hval, one_mul,
    e1, e2, (changeBorder_level G' _ f').1, (changeBorder_level G' _ f').2,
    (changeBorder_level H _ f).1, (changeBorder_level H _ f).2]

end FarFloer.Signs
