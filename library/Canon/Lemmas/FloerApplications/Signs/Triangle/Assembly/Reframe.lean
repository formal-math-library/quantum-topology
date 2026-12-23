/-
The orientation of the operators on the triangle is kept by changes of frame.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ReframePotential
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndSign

/-!
# Orientations and changes of frame on the triangle

A representative and a second one along the same map, with the change of frame carrying the one
operator to the other, are oriented alike.  At the family `i` the change carries a gauge to a
gauge with the same potential; the moved representatives join this case to the general one.

## Main definitions

* `FarFloer.Signs.scalingPath`: the scalings of a family, ending at the family.

## Main results

* `FarFloer.Signs.IsTriangleGauge.reframe`: a gauge carried to a second frame.
* `FarFloer.Signs.triangleOrientationSign_reframe_of_family`: the law.
-/

open scoped Manifold ContDiff
open Set Filter HeegaardFloer SingularInstanton
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (frameChange fieldMul gaugePotential changeBorder
  transportSign_congr)
open FarFloer.ContactIndependence (IsOverTriangle triangleOperator triangleSections triangleTargets
  triangleForms triangleStrip cornerPoint)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

open Classical in
/-- The family scaled by `t`, the family itself at `t = 1`. -/
def scalingPath (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (t : ℝ) :
    EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X :=
  if t = 1 then K else scaledFamily t K

/-- At the parameter one it is the family. -/
theorem scalingPath_one (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : scalingPath K 1 = K := by
  simp [scalingPath]

/-- At the parameter zero it is the family `i`. -/
theorem scalingPath_zero (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    scalingPath K 0 = scaledFamily 0 K := by
  simp [scalingPath]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {r r' q : StripRep d X} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b : StripBorder d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **A gauge carried to a second frame** along the same map. -/
theorem IsTriangleGauge.reframe (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hq : IsOverTriangle q K' ψ) (hm : ∀ p ∈ triangleStrip, q.map p = r.map p) :
    IsTriangleGauge F q x y v k (fun p => frameChange r q 0 p * G p) := by
  have happ : ∀ {p : ℝ × ℝ}, p ∈ triangleStrip → ∀ w,
      q.frame p ((frameChange r q 0 p * G p) w) = r.frame p (G p w) := fun {p} hp w => by
    rw [frameChange_zero_eq]
    exact DFunLike.congr_fun (hq.2.1 _ hp).1 _
  have hchart : ∀ {z : X} {p : ℝ × ℝ}, p ∈ triangleStrip →
      (q.frameInChart z p).comp (frameChange r q 0 p * G p) = (r.frameInChart z p).comp (G p) :=
    fun {z p} hp => ContinuousLinearMap.ext fun w => by
      show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (q.map p) :
          (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q.frame p ((frameChange r q 0 p * G p) w)) = _
      rw [happ hp, hm p hp]
      rfl
  have hedge : ∀ t : ℝ, t ≠ 0 → ((0 : ℝ), t) ∈ triangleStrip := fun t ht =>
    ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩,
      fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  have hedge1 : ∀ t : ℝ, ((1 : ℝ), t) ∈ triangleStrip := fun t =>
    ⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, fun h =>
      one_ne_zero (congrArg Prod.fst (mem_singleton_iff.1 h))⟩
  refine ⟨(contDiffOn_frameChange_zero (isFramedOn_triangle hr) (isFramedOn_triangle hq)
      hm).clm_comp hG.contDiffOn, fun p hp => ?_, fun p hp w => ?_, fun t w => ?_, fun t ht w => ?_,
    fun t ht w => ?_, ?_, ?_, ?_⟩
  · exact ContinuousLinearMap.isUnit_iff_bijective.1 (IsUnit.mul
      ⟨⟨_, _, frameChange_zero_mul (hr.2.1 p hp).1 (hq.2.1 p hp).2,
        frameChange_zero_mul (hq.2.1 p hp).1 (hr.2.1 p hp).2⟩, rfl⟩ (hG.isUnit hp))
  · rw [happ hp, happ hp]
    exact hG.map_smul_I p hp w
  · rw [happ (hedge1 t), hm _ (hedge1 t)]
    exact hG.edge_one t w
  · rw [happ (hedge t ht.ne), hm _ (hedge t ht.ne)]
    exact hG.edge_lower t ht w
  · rw [happ (hedge t ht.ne'), hm _ (hedge t ht.ne')]
    exact hG.edge_upper t ht w
  · exact FloerAnalysis.Orientation.convergesAtEnd_congr_tail hG.left (R₀ := 0) fun p hp hT =>
      hchart (mem_triangleStrip_of_end hp hT)
  · refine FloerAnalysis.Orientation.convergesAtEnd_congr_tail hG.corner (R₀ := 0) fun p hp hT => ?_
    exact hchart (cornerPoint_mem hp (by simpa using hT)).1
  · exact FloerAnalysis.Orientation.convergesAtEnd_congr_tail hG.right (R₀ := 0) fun p hp hT =>
      hchart (mem_triangleStrip_of_end hp hT)

/-- **The potential in a carried gauge** is that in the gauge, where the change of frame carries
the one operator at the family `i` to the other. -/
theorem IsTriangleGauge.gaugePotential_reframe (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hq : IsOverTriangle q K' ψ)
    (hm : ∀ p ∈ triangleStrip, q.map p = r.map p) {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (hW : fderivWithin ℝ (frameChange r q 0) strip p (1, 0) +
        FloerAnalysis.Orientation.frameStructure q p *
          fderivWithin ℝ (frameChange r q 0) strip p (0, 1) +
        q.potential p * frameChange r q 0 p = frameChange r q 0 p * r.potential p) :
    gaugePotential q (fun p => frameChange r q 0 p * G p) p = gaugePotential r G p := by
  set W := frameChange r q 0 p
  have hWu : IsUnit W := ⟨⟨_, _, frameChange_zero_mul (hr.2.1 p hp).1 (hq.2.1 p hp).2,
    frameChange_zero_mul (hq.2.1 p hp).1 (hr.2.1 p hp).2⟩, rfl⟩
  have hgu : IsUnit (G p) := hG.isUnit hp
  have hj : FloerAnalysis.Orientation.frameStructure q p * W =
      W * FloerAnalysis.Orientation.frameStructure r p := by
    ext w : 1
    simp only [W, frameChange_zero_eq]
    show q.coframe p (Complex.I • q.frame p (q.coframe p (r.frame p w))) =
      q.coframe p (r.frame p (r.coframe p (Complex.I • r.frame p w)))
    rw [show ∀ u, q.frame p (q.coframe p u) = u from DFunLike.congr_fun (hq.2.1 p hp).1,
      show ∀ u, r.frame p (r.coframe p u) = u from DFunLike.congr_fun (hr.2.1 p hp).1]
  have hd : ∀ u, fderivWithin ℝ (fun w => frameChange r q 0 w * G w) strip p u =
      W * fderivWithin ℝ G strip p u + fderivWithin ℝ (frameChange r q 0) strip p u * G p := by
    intro u
    show fderivWithin ℝ (fun w => (frameChange r q 0 w).comp (G w)) strip p u = _
    rw [fderivWithin_clm_comp (FloerAnalysis.Orientation.uniqueDiffOn_strip p hp.1)
      (differentiableWithinAt_frameChange hr hq hm hp)
      ((contDiffWithinAt_strip hG.contDiffOn hp).differentiableWithinAt (by simp))]
    rfl
  rw [FloerAnalysis.Orientation.gaugePotential_eq, FloerAnalysis.Orientation.gaugePotential_eq,
    hd, hd]
  have hinv : Ring.inverse (W * G p) = Ring.inverse (G p) * Ring.inverse W := by
    refine left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (hWu.mul hgu)) ?_
    rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ hgu, Ring.mul_inverse_cancel _ hWu]
  rw [hinv, mul_assoc]
  refine congrArg _ ?_
  calc Ring.inverse W * (W * fderivWithin ℝ G strip p (1, 0) +
        fderivWithin ℝ (frameChange r q 0) strip p (1, 0) * G p +
        FloerAnalysis.Orientation.frameStructure q p * (W * fderivWithin ℝ G strip p (0, 1) +
          fderivWithin ℝ (frameChange r q 0) strip p (0, 1) * G p) + q.potential p * (W * G p))
      = Ring.inverse W * (W * fderivWithin ℝ G strip p (1, 0) +
          FloerAnalysis.Orientation.frameStructure q p * W * fderivWithin ℝ G strip p (0, 1) +
          (fderivWithin ℝ (frameChange r q 0) strip p (1, 0) +
            FloerAnalysis.Orientation.frameStructure q p *
              fderivWithin ℝ (frameChange r q 0) strip p (0, 1) +
            q.potential p * W) * G p) := by
        simp only [mul_add, add_mul, mul_assoc]
        abel
    _ = fderivWithin ℝ G strip p (1, 0) +
          FloerAnalysis.Orientation.frameStructure r p * fderivWithin ℝ G strip p (0, 1) +
          r.potential p * G p := by
        rw [hW, hj]
        simp only [mul_add, mul_assoc, Ring.inverse_mul_cancel_left _ _ hWu]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A border carried to the second frame and read in the carried gauge is the border read in the
gauge. -/
theorem changeBorder_reframe_triangle {f : StripBorder d}
    (hinv : ∀ p ∈ triangleStrip, frameChange r q 0 p * frameChange q r 0 p = 1 ∧
      frameChange q r 0 p * frameChange r q 0 p = 1)
    (hG : ∀ p ∈ triangleStrip, IsUnit (G p)) (hψ : ∀ j, f.ψ j ∈ triangleTargets d)
    (hQ : ∀ i, (fun u => f.Q u i) ∈ triangleForms d) :
    changeBorder (fun p => frameChange r q 0 p * G p)
        (fun p => Ring.inverse (frameChange r q 0 p * G p))
        (f.transport (r.reframe q 0) (q.reframe r 0)) =
      changeBorder G (fun p => Ring.inverse (G p)) f := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  replace hψ : ∀ j, ψ j ∈ triangleTargets d := hψ
  replace hQ : ∀ i, (fun u => Q u i) ∈ triangleForms d := hQ
  have e1 : (fun j => fieldMul (fun p => Ring.inverse (frameChange r q 0 p * G p))
      (r.reframe q 0 (ψ j))) = fun j => fieldMul (fun p => Ring.inverse (G p)) (ψ j) :=
    funext fun j => funext fun p => by
      simp only [FloerAnalysis.Orientation.fieldMul_apply, reframe_zero_eq]
      by_cases hp : p ∈ triangleStrip
      · obtain ⟨w, hw⟩ : IsUnit (frameChange r q 0 p) :=
          ⟨⟨_, _, (hinv p hp).1, (hinv p hp).2⟩, rfl⟩
        obtain ⟨g, hg⟩ := hG _ hp
        rw [← hw, ← hg, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
          Units.val_mul, ← ContinuousLinearMap.comp_apply]
        show ((↑g⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * ↑w⁻¹ * ↑w) _ = _
        rw [Units.inv_mul_cancel_right]
      · simp [(hψ j).1 p hp]
  have e2 : (fun u => Q (q.reframe r 0 (fieldMul (fun p => frameChange r q 0 p * G p) u))) =
      fun u => Q (fieldMul G u) := funext fun u => funext fun i => by
    obtain ⟨p, ℓ, hp, hl⟩ := hQ i
    have hl' : ∀ w, Q w i = ℓ (w p) := congrFun hl
    rw [hl', hl', reframe_zero_eq]
    exact congrArg ℓ (DFunLike.congr_fun (hinv p hp).2 (G p (u p)))
  exact congrArg₂ (fun a b => (⟨m, n, a, b, M⟩ : StripBorder d)) e1 e2

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
  (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
  (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p)
  (hop : ∀ ξ ∈ triangleSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p)
include hK

/-- The scalings of a tamed family are tamed. -/
theorem IsTamedTriangleFamily.scalingPath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsTamedTriangleFamily Tα Tβ Tγ (Signs.scalingPath K t) := by
  unfold Signs.scalingPath
  split
  exacts [hK, hK.scaled ht]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- On the triangle the path of scalings reads as the scalings. -/
theorem IsTamedTriangleFamily.frameStructure_scalingPath (q : StripRep d X) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) (t : ℝ) :
    ContactIndependence.frameStructure q (Signs.scalingPath K t) p =
      ContactIndependence.frameStructure q (scaledFamily t K) p := by
  unfold Signs.scalingPath
  split
  · next h => rw [h, hK.frameStructure_scaled_one q hp]
  · rfl

include hr hr' hm hop

/-- The moved representatives lie over the class for the path of scalings. -/
theorem isOverTriangle_movedTriangleRep_path {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsOverTriangle (movedTriangleRep r r' K t) (scalingPath K t) ψ := by
  unfold scalingPath
  split
  · next h => rw [h, movedTriangleRep_one]; exact hr
  · exact isOverTriangle_movedTriangleRep hK hr hr' hm hop ht

/-- **The orientation is kept by changes of frame**, given the operators along the moved
representatives and the law of transport for them at the family `i`. -/
theorem triangleOrientationSign_reframe_of_family (hF : F.ExtendsLocally)
    (hsgn : IsTriangleModelSigns sgn)
    (hside : IsTriangleFredholmFamily (triangleScalingOperator r' K) (Icc 0 1))
    (hL : IsTriangleFredholmFamily
      (fun z : ℝ × ℝ =>
        triangleScalingOperator (movedTriangleRep r r' K z.1) (scalingPath K z.1) z.2)
      (Icc 0 1 ×ˢ Icc 0 1))
    (hbase : ∀ k₀ k₁ G₀ G₁ (f g : StripBorder d) σ,
      IsTriangleGauge F (scaledTriangleRep (movedTriangleRep r r' K 0) (scalingPath K 0) 0)
        x y v k₀ G₀ →
      IsTriangleGauge F (scaledTriangleRep (movedTriangleRep r r' K 1) (scalingPath K 1) 0)
        x y v k₁ G₁ →
      f.IsFraming (triangleScalingOperator (movedTriangleRep r r' K 0) (scalingPath K 0) 0)
        (triangleSections d) (triangleTargets d) (triangleForms d) →
      g.IsFraming (triangleScalingOperator (movedTriangleRep r r' K 1) (scalingPath K 1) 0)
        (triangleSections d) (triangleTargets d) (triangleForms d) →
      TransportSign
          (fun τ => triangleScalingOperator (movedTriangleRep r r' K τ) (scalingPath K τ) 0)
          (triangleSections d) (triangleTargets d) (triangleForms d) f g σ →
        triangleGaugeSign sgn F
            (scaledTriangleRep (movedTriangleRep r r' K 1) (scalingPath K 1) 0) x y v k₁ G₁ g =
          σ * triangleGaugeSign sgn F
            (scaledTriangleRep (movedTriangleRep r r' K 0) (scalingPath K 0) 0) x y v k₀ G₀ f)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleOrientationSign sgn F x y v K r' (b.transport (r.reframe r' 0) (r'.reframe r 0)) =
      triangleOrientationSign sgn F x y v K r b := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set R := movedTriangleRep r r' K
  set P := scalingPath K
  have hov : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedTriangleFamily Tα Tβ Tγ (P τ) ∧
      IsOverTriangle (R τ) (P τ) ψ := fun τ hτ =>
    ⟨hK.scalingPath hτ, isOverTriangle_movedTriangleRep_path hK hr hr' hm hop hτ⟩
  have hR1 : R 1 = r := movedTriangleRep_one r r' K
  have hP1 : P 1 = K := scalingPath_one K
  have h0 : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsOverTriangle (scaledTriangleRep (R τ) (P τ) 0) (scaledFamily 0 (P τ)) ψ := fun τ hτ =>
    (hov τ hτ).1.isOverTriangle_scaled (hov τ hτ).2 m0
  have h1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      triangleScalingOperator (R τ) (P τ) 1 = triangleOperator (R τ) (P τ) := fun τ hτ =>
    (hov τ hτ).1.triangleOperator_scaled_one (hov τ hτ).2
  -- at the family `i` scaling changes nothing
  have hsame : ∀ t, ∀ p ∈ triangleStrip,
      ContactIndependence.frameStructure (R 0) (scaledFamily t (P 0)) p =
        ContactIndependence.frameStructure (R 0) (P 0) p := fun t p _ => by
    refine congrArg (fun J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
      ((R 0).coframe p).comp (J.comp ((R 0).frame p))) ?_
    simp only [P, scalingPath_zero]
    show FloerAnalysis.Scaling.scaleToI t (FloerAnalysis.Scaling.scaleToI (E := Fin d → ℂ) 0 _) =
      FloerAnalysis.Scaling.scaleToI (E := Fin d → ℂ) 0 _
    rw [FloerAnalysis.Scaling.scaleToI_zero]
    exact FloerAnalysis.Scaling.scaleToI_mulI t
  have hsq0 : ∀ p ∈ triangleStrip, ContactIndependence.frameStructure (R 0) (P 0) p *
      ContactIndependence.frameStructure (R 0) (P 0) p = -1 := fun p hp =>
    (hov 0 m0).1.frameStructure_mul_self (hov 0 m0).2 hp
  have hconst : ∀ t, triangleScalingOperator (R 0) (P 0) t = triangleOperator (R 0) (P 0) :=
    fun t => triangleScalingOperator_of_eq (hsame t) hsq0
  have hfull : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTriangleFredholmFamily (triangleScalingOperator (R τ) (P τ)) (Icc 0 1) := fun τ hτ =>
    hL.comp (γ := fun t => (τ, t)) (continuousOn_const.prodMk continuousOn_id)
      fun t ht => ⟨hτ, ht⟩
  set D : ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ := fun τ =>
    triangleScalingOperator (R τ) (P τ) 1
  have hD : IsTriangleFredholmFamily D (Icc 0 1) :=
    hL.comp (γ := fun τ => (τ, (1 : ℝ))) (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, m1⟩
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
    (Jac := fun _ => K 0) hF (h0 0 m0) (isComplexFamily_scaledFamily_zero _)
  obtain ⟨f, hf⟩ := (hfull 0 m0).exists_framing m0
  obtain ⟨σ, hσ⟩ := hD.exists_transportSign f b
  have hf0 : f.IsFraming (triangleOperator (R 0) (P 0)) (triangleSections d) (triangleTargets d)
      (triangleForms d) := by rwa [hconst 0] at hf
  have hb1 : b.IsFraming (triangleOperator (R 1) (P 1)) (triangleSections d) (triangleTargets d)
      (triangleForms d) := by rw [hR1, hP1]; exact hb
  -- the sign of the first representative
  have hff : TransportSign (triangleScalingOperator (R 0) (P 0)) (triangleSections d)
      (triangleTargets d) (triangleForms d) f f 1 := by
    obtain ⟨L, hLc, hLz⟩ := hfull 0 m0
    exact FloerAnalysis.Orientation.transportSign_of_framing (triangleSpaces d)
      (fun t ht => (hLz t ht).1) (fun t ht => (hLz t ht).2) hLc
      fun t _ => by rw [hconst t]; exact hf0
  have e0 := triangleOrientationSign_eq (h0 0 m0) (hfull 0 m0) hsgn hG hf hff
  have e1 := triangleOrientationSign_transport hF hsgn h0 h1 hL hbase hf0 hb1
    (transportSign_congr (fun τ hτ u _ => by show D τ u = _; rw [← h1 τ hτ]) hσ)
  rw [e0, one_mul, hR1, hP1] at e1
  rw [e1]
  -- the sign of the second one
  have hDR : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u, D τ u =
      triangleOperator (R τ) (scaledFamily τ K) u := fun τ hτ u => by
    show triangleScalingOperator (R τ) (P τ) 1 u = _
    rw [h1 τ hτ]
    funext p
    by_cases hp : p ∈ triangleStrip
    · simp only [triangleOperator, if_pos hp, P, hK.frameStructure_scalingPath (R τ) hp τ]
    · simp only [triangleOperator, if_neg hp]
  have hint : ∀ τ ∈ Icc (0 : ℝ) 1,
      (triangleReframeChange hr hr' hm).Intertwines (D τ) (triangleScalingOperator r' K τ) := by
    intro τ hτ
    refine ⟨hD.isLinearMap hτ, fun u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨L, -, hLz⟩ := hD
      exact (hLz τ hτ).1.mapsTo ⟨u, hu⟩
    · have hback := (triangleReframeChange hr hr' hm).bijOn_back.mapsTo hu
      have hid : r.reframe r' 0 (r'.reframe r 0 u) = u :=
        reframe_reframe_triangle hr' hr hu.1.1
      show triangleScalingOperator r' K τ u =
        fieldMul (frameChange r r' 0) (D τ (fieldMul (frameChange r' r 0) u))
      rw [show fieldMul (frameChange r' r 0) u = r'.reframe r 0 u from
          (reframe_zero_eq r' r u).symm, hDR τ hτ,
        show ∀ g, fieldMul (frameChange r r' 0) g = r.reframe r' 0 g from
          fun g => (reframe_zero_eq r r' g).symm]
      conv_lhs => rw [← hid]
      refine triangleOperator_movedTriangleRep hK hr hr' hm hop τ ?_
      rw [show r'.reframe r 0 u = fieldMul (frameChange r' r 0) u from reframe_zero_eq r' r u]
      exact hback
  have hfD : f.IsFraming (D 0) (triangleSections d) (triangleTargets d) (triangleForms d) := by
    show f.IsFraming (triangleScalingOperator (R 0) (P 0) 1) _ _ _
    rw [hconst 1]; exact hf0
  have hbD : b.IsFraming (D 1) (triangleSections d) (triangleTargets d) (triangleForms d) := by
    show b.IsFraming (triangleScalingOperator (R 1) (P 1) 1) _ _ _
    rw [h1 1 m1]; exact hb1
  have hC := (triangleReframeChange hr hr' hm).transportSign hint hfD hbD hσ
  have hf' := (triangleReframeChange hr hr' hm).isFraming (hint 0 m0) hfD
  have hout : ∀ g, fieldMul (frameChange r r' 0) g = r.reframe r' 0 g := fun g =>
    (reframe_zero_eq r r' g).symm
  have htr : ∀ g : StripBorder d,
      g.transport (triangleReframeChange hr hr' hm).out (triangleReframeChange hr hr' hm).back =
        g.transport (r.reframe r' 0) (r'.reframe r 0) := fun g => by
    rw [show r.reframe r' 0 = ⇑(fieldMul (frameChange r r' 0)) from funext fun g => (hout g).symm,
      show r'.reframe r 0 = ⇑(fieldMul (frameChange r' r 0)) from
        funext fun g => reframe_zero_eq r' r g]
    rfl
  rw [htr] at hC hf'
  rw [htr] at hC
  set r₀ := scaledTriangleRep (R 0) (P 0) 0
  set q₀ := scaledTriangleRep r' K 0
  have hq₀ : IsOverTriangle q₀ (scaledFamily 0 K) ψ := hK.isOverTriangle_scaled hr' m0
  have hmq : ∀ p ∈ triangleStrip, q₀.map p = r₀.map p := hm
  have hG' := hG.reframe (h0 0 m0) hq₀ hmq
  have hI := isComplexFamily_scaledFamily_zero K
  have hpot : EqOn (gaugePotential r₀ G)
      (gaugePotential q₀ fun p => frameChange r₀ q₀ 0 p * G p) triangleStrip := fun p hp => by
    refine (hG.gaugePotential_reframe (h0 0 m0) hq₀ hmq hp ?_).symm
    have e := movedTriangleRep_potential_spec hK hr hr' hm hop 0 hp
    rw [movedTerm, hI.frameStructure_eq (r := r') hp] at e
    have hp0 : r₀.potential p = (R 0).potential p :=
      scaledTriangleRep_potential_of_eq (hsame 0 p hp) (hsq0 p hp)
    rw [hp0]
    show _ + FloerAnalysis.Orientation.frameStructure r' p * _ + _ = frameChange r r' 0 p * _
    rw [← e]
    show fderivWithin ℝ (frameChange r r' 0) strip p (1, 0) + _ + _ = _
    abel
  rw [triangleOrientationSign_eq hq₀ hside hsgn hG' hf' hC]
  refine congrArg (σ * ·) ?_
  have hcb : changeBorder (fun p => frameChange r₀ q₀ 0 p * G p)
      (fun p => Ring.inverse (frameChange r₀ q₀ 0 p * G p))
      (f.transport (r.reframe r' 0) (r'.reframe r 0)) =
        changeBorder G (fun p => Ring.inverse (G p)) f :=
    changeBorder_reframe_triangle (r := r) (q := r')
      (fun p hp => ⟨frameChange_zero_mul (hr.2.1 p hp).1 (hr'.2.1 p hp).2,
        frameChange_zero_mul (hr'.2.1 p hp).1 (hr.2.1 p hp).2⟩)
      (fun p hp => hG.isUnit hp) hf.1 hf.2.1
  obtain ⟨ha, hb', hc⟩ := isGeneric_corners (F := F) (h0 0 m0) k
  have hK0 := isComplexFamily_scaledFamily_zero (P 0)
  have e := (hsgn _ _ _ ha hb' hc).congr ha hb' hc
    (hG.isTrianglePotential (h0 0 m0) hK0) hpot.symm (hG.isTriangleFraming (h0 0 m0) hK0 hf)
  show sgn _ _ _ _ _ = sgn _ _ _ _ _
  rw [hcb, e]

end FarFloer.Signs

end
