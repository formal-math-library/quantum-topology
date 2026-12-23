/-
Lemmas only: the direction of the half line at a broken pair of a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.OrbitSquare
import Canon.Lemmas.FloerApplications.Signs.OrbitEndSign
import Canon.Lemmas.FloerApplications.Signs.OrbitEvalDisc

/-!
# The ends of the orbit space of a based diagram

At a path regular for the hat complex, in the orbit space of a class of index two that avoids the
basepoints, a half line that breaks into two rigid orbits runs, far out, in the direction of minus
the product of their signs (Ozsváth and Szabó, proof of Theorem 4.1).

## Main results

* `FarFloer.Based.eventually_isDirectedAt_of_isHatRegular`: the direction at a broken pair.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis
open FarFloer.Based.GLUB (BrokenPair)

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x z : D.Generator} {χ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 z.1}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}

/-- **The direction at a broken pair.**  At a path regular for the hat complex a half line of
orbits of a class of index two that avoids the basepoints and breaks into two rigid orbits runs in
the direction of minus the product of their signs. -/
theorem eventually_isDirectedAt_of_isHatRegular {W : Type*} [MetricSpace W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : Topology.IsEmbedding e)
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (TR.lowerTorus D) (TR.upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J) (hreg : D.IsHatRegular p J)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2)
    (b : BrokenPair D J χ) (w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (hw₁ : w₁ ∈ b.2.2.2.1.1) (hw₂ : w₂ ∈ b.2.2.2.2.1)
    (γ : ℝ → UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
      x.1 z.1 χ) :
    letI := he.comapMetricSpace e
    ContinuousOn γ (Ioi 0) → InjOn γ (Ioi 0) →
    (∀ ε > 0, ∀ᶠ t in atTop, ∃ u : moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D)
        (TR.upperTorus D) x.1 z.1 χ,
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
        x.1 z.1 χ u = γ t ∧
      FloerAnalysis.GLUB.IsNearBroken (FloerAnalysis.GLUB.stripCurve e w₁)
        (FloerAnalysis.GLUB.stripCurve e w₂) ε (FloerAnalysis.GLUB.stripCurve e u.1)) →
    ∀ᶠ t in atTop, FloerAnalysis.GLUB.IsDirectedAt
      {c | Signs.IsPositiveCoordinate (x := x) (y := z) o J χ c} γ
      (-(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
        o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1)) t := by
  intro hc hi hnear
  -- the direction, refuted: eliminating into `False` keeps the cases cheap
  by_contra hbad
  obtain ⟨-, hm₁⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate b.2.2.2.1.2 hw₁
  obtain ⟨-, hm₂⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate b.2.2.2.2.2 hw₂
  have hr₁ := A.isRegularDisc_of_isMaslovIndex hJ hreg b.2.1.2.1 b.2.1.2.2 one_ne_zero hm₁
  have hr₂ := A.isRegularDisc_of_isMaslovIndex hJ hreg b.2.2.1.2.1 b.2.2.1.2.2.1 one_ne_zero hm₂
  obtain ⟨hsm₁, hends₁⟩ := TR.hasSmoothDiscs A x b.1 ⟨J, hJ⟩ w₁
    ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hm₁).1
  obtain ⟨hsm₂, hends₂⟩ := TR.hasSmoothDiscs A b.1 z ⟨J, hJ⟩ w₂
    ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hm₂).1
  have hne₁ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2 b.2.1.2.2 one_ne_zero hm₁.2.1 hm₁.2.2.1
  have hne₂ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses b.1.2 b.2.2.1.2.2.1 one_ne_zero hm₂.2.1 hm₂.2.2.1
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  have hscaled := fun c (hc : c ∈ Icc (0 : ℝ) 1) =>
    h𝒥 _ (A.toNearlySymmetricData.isPath_scaledPath hJ hc)
  have hI : Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d) ∈ 𝒥 :=
    Orientation.scaledPath_zero (d := D.d) (X := SymmetricProductSpace D.Surface D.d) J ▸
      hscaled 0 (left_mem_Icc.2 zero_le_one)
  have hL := isStraightJoining_const A.toNearlySymmetricData hJ 0
  have hS : Signs.IsOrbitSetting p F J 0 χ :=
    { two_lt := hp
      ne_top := hp'
      extendsLocally := hF
      straight := hL
      eventually_class := fun _ hu => TR.eventually_class_eq hu
      discs := fun u hu => TR.hasSmoothDiscs A x z ⟨J, hJ⟩ u
        ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu).1 }
  have hu₁ := diskSign_eq_one_or_of_isRegularDisc A hp hp' h𝒥 o hJ (x := x) (y := b.1) b.2.1.2.2
    (fun u hu => A.isRegularDisc_of_isMaslovIndex hJ hreg b.2.1.2.1 b.2.1.2.2 one_ne_zero hu)
    b.2.2.2.1.2
  have hu₂ := diskSign_eq_one_or_of_isRegularDisc A hp hp' h𝒥 o hJ (x := b.1) (y := z)
    b.2.2.1.2.2.1 (fun u hu => A.isRegularDisc_of_isMaslovIndex hJ hreg b.2.2.1.2.1
      b.2.2.1.2.2.1 one_ne_zero hu) b.2.2.2.2.2
  have hC := (isOrientingFamily_positiveCoordinates_of_isHatRegular A he o hp hp' hJ (h𝒥 J hJ)
    hreg hfree hμ).1
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    GLUA.exists_joinedChart_diagram A p ⟨J, hJ⟩ x b.1 z hm₁.2.1 hsm₁ hends₁ hm₂.2.1 hsm₂ hends₂
  obtain ⟨Kj, hW⟩ := FloerAnalysis.GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ)
    hp hp' (CR.realSubspace D.d) (CR.realSubspace D.d)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have hρ : ρ / 2 < ρ := half_lt_self hj.fst.radius_pos
  have hI' := A.hasDiscIndex hp hp'
  obtain ⟨P₁, P₂, p₁, p₂, ℓ₁, ℓ₂, hP, hs₁, hs₂, ⟨k₁, hk₁, hv₁⟩, k₂, hk₂, hv₂⟩ :=
    Signs.exists_isEvalPair_of_joinedChart (o := o) (a := x) (b := b.1) (c := z) (hW := hW) hI hF
      hp hp' hL (h𝒥 J hJ) hscaled hm₁ hm₂ hsm₁ hsm₂ hends₁ hends₂ hne₁ hne₂ b.2.2.2.1.2
      b.2.2.2.2.2 hw₁ hw₂ hj hξ₁ hξ₂ hb₁ hb₂
      (GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J, hJ⟩) hp hp' hI'
        b.2.1.2.2 hm₁ hr₁ hj.fst hW hρ fun q hq => ⟨(hξ₁.eq_inverse hj.fst hq).1,
          (hξ₁.eq_inverse hj.fst hq).2.symm ▸ (hb₁ q).trans (by linarith [hj.fst.radius_pos])⟩)
      (GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J, hJ⟩) hp hp' hI'
        b.2.2.1.2.2.1 hm₂ hr₂ hj.snd hW hρ fun q hq => ⟨(hξ₂.eq_inverse hj.snd hq).1,
          (hξ₂.eq_inverse hj.snd hq).2.symm ▸ (hb₂ q).trans (by linarith [hj.fst.radius_pos])⟩)
  have hglue := GLUA.isGluable_of_isRegularDisc A (J := ⟨J, hJ⟩) hp hp' hI'
    (fun a c v hv => TR.hasSmoothDiscs A a c ⟨J, hJ⟩ v hv) Topology.IsEmbedding.id b.2.1.2.2
    b.2.2.1.2.2.1 b.2.2.1.2.2.2 hm₁ hm₂ hr₁ hr₂
  exact hbad <| hP.eventually_isDirectedAt (a := x) (a' := b.1) (a'' := z) (F := F) hI (h𝒥 J hJ)
    hscaled hS hm₁.2.2.1 hm₂.2.2.1 b.2.2.1.2.2.2 hs₁ hs₂ hu₁ hu₂ hk₁ hv₁ hk₂ hv₂
    hC hglue hc hi fun ε hε => (hnear ε hε).mono
      fun t ⟨u, hu, s, s', δ, hδ, hs, hdist⟩ => ⟨u, hu, s, s', δ, hδ, hs, fun σ τ =>
        (congrArg (dist _) (apply_ite e _ _ _)).trans_le (hdist σ τ)⟩

end FarFloer.Based

end
