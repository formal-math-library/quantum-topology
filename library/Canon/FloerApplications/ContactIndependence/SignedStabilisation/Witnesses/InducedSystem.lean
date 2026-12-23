/-
The system of orientations that a diagram induces on a stabilisation is determined.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingSection
import Canon.Lemmas.FloerApplications.ContactIndependence.DiscsOffDatum
import Canon.Lemmas.FloerApplications.ContactIndependence.StabilisedSystems

/-!
# The induced system is determined

Let the genus of a diagram be at least two.  Up to a multiple of the whole surface, the domain of
every class of a stabilisation is that of a product `u × c`, for a disc `u` of the diagram off the
point of the connected sum.  So two systems that the stabilisation induces from one have the same
signs.

## Main results

* `FurtherNotions.InducedSystem.hasSignRatio_one`: two induced systems agree.
* `FurtherNotions.InducedSystem.isStabilisedOrientation_of_hasSignRatio`: a system with the signs of an
  induced one is induced.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation FarFloer.Signs FarFloer.ContactIndependence
open FloerTheory.ConjugationDegree FloerTheory.NaturalityStabilisation
open Supplements.ContactIndependence
open SymmetricProductSpace (points)

noncomputable section

namespace FurtherNotions.InducedSystem

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface} {o : D.Orientations} {o₁ o₂ : D'.Orientations}

/-- **Two induced systems agree** over every class, when the genus is at least two. -/
theorem hasSignRatio_one (hh : K.IsPlacedBy ε D' J' h) (hgen : D'.genus = D.genus + 1)
    (hg : 1 < D.genus) (h₁ : IsStabilisedOrientation K ε h o o₁)
    (h₂ : IsStabilisedOrientation K ε h o o₂) {x y : D'.Generator}
    (ψ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) (x : D'.SymProduct) y) :
    HasSignRatio (x := x) (y := y) o₁ o₂ ψ 1 := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hd' : 0 < D'.genus + 1 - 1 := by omega
  set P := AnalyticBridge.pointed D hd
  set P' := AnalyticBridge.pointed D' hd'
  have : CompactSpace D.Surface := P.isOfType.compactSpace
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨ha', hb', hab'⟩ := RationalGrading.crossing_families D'
  obtain ⟨χ, hχ, hmul, hdom⟩ := exists_ratio_character (D := D') (by omega) o₁ o₂
  obtain ⟨E, hE⟩ := exists_generatorEquiv hh
  have hx := (hE (E.symm x) x).2 (E.apply_symm_apply x).symm
  have hy := (hE (E.symm y) y).2 (E.apply_symm_apply y).symm
  -- a disc off the disc of the datum, whose product has the domain of the class up to a constant
  obtain ⟨g, hg'⟩ := FloerAnalysis.exists_isDomain ψ
  obtain ⟨u, hu, hoff, hu'⟩ := exists_disk_notMem_disc hh hg hx hy hg'
  have hi := (AnalyticBridge.data D hd).isPath_complexStructurePath
  have hi' := (AnalyticBridge.data D' hd').isPath_complexStructurePath
  obtain ⟨v, hv, κ, r, r', f, hvu, hr, hr', him, hsp, hf, hf'⟩ :=
    (isAppendedPair_placedPart hh).exists_productRep ha hb hab P.contMDiff_lower P.contMDiff_upper
      (show D'.genus + 1 - 1 = D.genus + 1 - 1 + 1 by omega) ha' hb' hab' P'.contMDiff_lower
      P'.contMDiff_upper (D.isTamedPath hi) hu
      (fun z q hq => placedPart_source.symm.subset (hoff z q hq)) (points_of_appendsCrossing hx)
      (points_of_appendsCrossing hy)
  have hpt : ∀ {z : D.SymProduct} {w : D'.SymProduct}, K.AppendsCrossing ε h z w →
      points w = h (K.newPart ε K.crossing) ::ₘ (points z).map (placedPart h) :=
    points_of_appendsCrossing
  have hU : {z : D.SymProduct | ∀ q ∈ points z, q ∈ (placedPart h).source} =
      {z | ∀ q ∈ points z, q ∉ K.chart.symm '' closedBall 0 1} := by
    rw [placedPart_source]
    rfl
  have hxo : ∀ x : D.Generator, ∀ q ∈ points x.1, q ∉ K.chart.symm '' closedBall 0 1 := by
    rintro ⟨_, ⟨p, hp, rfl⟩, _⟩ q hq
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
    exact notMem_disc (Or.inl (mem_iUnion.2 ⟨k, hp k⟩))
  -- an induced system has the sign of the disc at the product
  have key : ∀ {o' : D'.Orientations}, IsStabilisedOrientation K ε h o o' →
      o'.sign (x := x) (y := y) (Quot.mk _ ⟨v, hv⟩) (complexStructurePath _) r' (extendBorder κ f) =
        o.sign (x := E.symm x) (y := E.symm y) (Quot.mk _ ⟨u, hu⟩) (complexStructurePath _) r f := by
    rintro o' ⟨F, hF, ho⟩
    have hFx : ∀ x : D'.Generator, F (E.symm x).1 = x.1 := fun x =>
      SymmetricProductSpace.ext ((hpt (hF _ (hxo _))).trans
        (hpt ((hE (E.symm x) x).2 (E.apply_symm_apply x).symm)).symm)
    exact ho (E.symm x) (E.symm y) x y (hFx x) (hFx y) _ _ κ r r' f hr hr'
      (fun p hp _ => (him F (fun z hz => hpt (hF z (hU ▸ hz))) p hp).2) hsp hf hf'
  have hv1 : χ (x := x) (y := y) (Quot.mk _ ⟨v, hv⟩) = 1 := by
    have h3 := hχ (x := x) (y := y) (Quot.mk _ ⟨v, hv⟩) _ r' hi' hr' _ hf'
    rw [key h₁, key h₂] at h3
    rcases o.sign_eq_one_or (x := E.symm x) (y := E.symm y) (Quot.mk _ ⟨u, hu⟩) _ r f hi hr hf with
      h4 | h4 <;> rw [h4] at h3 <;> exact Units.ext (by simpa using h3.symm)
  obtain ⟨g', hg''⟩ := FloerAnalysis.exists_isDomain
    (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper))
      (x : D'.SymProduct) y)
  obtain ⟨k, hk⟩ := hu' v hv (fun z => by
    obtain ⟨w, hw⟩ := exists_appendsCrossing (K := K) (ε := ε) (h := h) hgen (u z)
    rwa [show v z = w from SymmetricProductSpace.ext ((hvu z).trans (hpt hw).symm)]) g' hg''
  rw [← hv1, hdom (x := x) (y := y) ψ (Quot.mk _ ⟨v, hv⟩) g g' k hg' hg'' hk]
  exact hχ ψ

/-- A system with the signs of an induced one is induced. -/
theorem isStabilisedOrientation_of_hasSignRatio (hg : 0 < D'.genus)
    (h₁ : IsStabilisedOrientation K ε h o o₁) (hr : ∀ (x y : D'.Generator)
      (ψ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) (x : D'.SymProduct)
        y), HasSignRatio (x := x) (y := y) o₁ o₂ ψ 1) : IsStabilisedOrientation K ε h o o₂ :=
  let ⟨F, hF, hs⟩ := h₁
  ⟨F, hF, fun x y x' y' hx hy φ φ' e r r' b hr₁ hr₂ him hsp hb hb' =>
    (hr x' y' φ' _ r' (AnalyticBridge.data D' (by omega)).isPath_complexStructurePath hr₂ _
      hb').trans ((one_mul _).trans (hs x y x' y' hx hy φ φ' e r r' b hr₁ hr₂ him hsp hb hb'))⟩

end FurtherNotions.InducedSystem

end
