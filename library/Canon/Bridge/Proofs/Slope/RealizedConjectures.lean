import Canon.Bridge.Proofs.Slope.DiagramColoredJones
import Canon.Bridge.Proofs.Slope.InjectiveSurface
import Canon.Bridge.Proofs.Slope.Realized.Cable
import Canon.Slope.SlopeConjecture
import Canon.Lemmas.Slope.JonesSurface

/-!
# The slope conjectures from realised branches

A knot of the 3-sphere isotopic to a knot of space whose branches are realised by straight surfaces
in every tube satisfies the slope conjecture and has surfaces for every branch of both extreme
degrees.

## Main results

* `Canon.Knot.IsRealizedEverywhere.exists_isRealized`.
* `Canon.CableSurface.IsRealized.slopeConjectures`.
* `Canon.Knot.IsRealizedEverywhere.slopeConjectures`.
-/

noncomputable section

open scoped Manifold
open Set Topology Filter

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot isotopic to one realised in every tube is realised in a preferred tube about it. -/
theorem Canon.Knot.IsRealizedEverywhere.exists_isRealized
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : L.toPeriodOneKnot.IsRealizedEverywhere) (hL : K.IsotopicB L.toSphere)
    {E : Canon.LinkDiagram} (hE : E.Represents L.toPeriodOne) :
    ∃ (τ : Canon.SolidTorus → Canon.SphereThree) (hτ : Canon.IsTube τ),
      Canon.IsOrientationPreservingTube τ ∧ Canon.IsSeifertFramed τ ∧
      Canon.tubeCore τ = K.carrier ∧ Canon.CableSurface.IsRealized hτ E.coloredJones := by
  obtain ⟨τ, hτ, ho, hn, hc, hreal⟩ : ∃ (τ : Canon.SolidTorus → Canon.SphereThree)
      (hτ : Canon.IsTube τ), Canon.IsOrientationPreservingTube τ ∧ Canon.IsSeifertFramed τ ∧
      Canon.tubeCore τ = L.toPeriodOne.sphereImage ∧
      Canon.CableSurface.IsRealized hτ E.coloredJones := by
    obtain ⟨ψ, hψ, hn, hc⟩ := L.toPeriodOneKnot.exists_seifertTubeLift
    exact ⟨_, hψ.isTube, hψ.isOrientationPreservingTube, hn, hc,
      h hψ.isTube hψ.isOrientationPreservingTube hn hψ.isSmoothTube hc hE⟩
  obtain ⟨g, hg, hgK⟩ := hL.areAmbientIsotopic_carrier.symm
  have hmem : ∀ y, y ∈ Canon.knotExterior τ ↔ g y ∈ Canon.knotExterior (g ∘ τ) := fun y => by
    simp only [Canon.tubeExterior, iUnion_const, image_comp, mem_compl_iff,
      g.injective.mem_set_image]
  refine ⟨g ∘ τ, hτ.homeomorph_comp g, ho.homeomorph_comp hg.isOrientationPreservingEmbedding,
    hn.homeomorph_comp g, ?_, hreal.map (g.subtype hmem) (one_mul 1) fun x => Subtype.ext ?_⟩
  · rw [Canon.tubeCore_homeomorph_comp, hc]
    exact (congrArg (g '' ·) (Knot.Link.sphereImage_toPeriodOne L)).trans hgK
  · rw [zpow_one]
    rfl

namespace Canon.CableSurface

/-- An injective surface is a surface of the knot with that Jones slope and linear term. -/
theorem HasInjectiveSurface.hasJonesSurface {τ : SolidTorus → SphereThree} {hτ : IsTube τ}
    {r x : ℚ} (h : HasInjectiveSurface hτ r x) (ho : IsOrientationPreservingTube τ)
    (hn : IsSeifertFramed τ) (hK : tubeCore τ = K.carrier) :
    _root_.Knot.HasJonesSurface K r x := by
  obtain ⟨T, S, hS, hsl, hsph, hrat⟩ := h.exists_essentialSurface ho hn hK
    (Rat.isCoprime_num_den r) (by exact_mod_cast r.den_pos)
    (by exact_mod_cast r.num_div_den.symm)
  exact ⟨T, S, hsl.1, hsl.2.1, ⟨by exact_mod_cast r.den_pos, Int.isCoprime_iff_gcd_eq_one.1
    (Rat.isCoprime_num_den r), hS, hsph, hsl⟩, hsph, hrat⟩

/-- Branches realised in a preferred tube about a knot give the slope conjecture and surfaces for
every branch of both extreme degrees. -/
theorem IsRealized.slopeConjectures {τ : SolidTorus → SphereThree} {hτ : IsTube τ}
    {J : ℤ → LaurentPolynomial ℤ} (h : IsRealized hτ J) (ho : IsOrientationPreservingTube τ)
    (hn : IsSeifertFramed τ) (hK : tubeCore τ = K.carrier)
    (hJ : ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
      ∀ n : ℕ, LinkPoly.coloredJones D o n = J n) :
    _root_.Knot.SatisfiesSlopeConjecture K ∧ _root_.Knot.HasMaxDegreeSurfaces K ∧
      _root_.Knot.HasMinDegreeSurfaces K := by
  obtain ⟨hmax, hmin⟩ := h.branchesRealized
  have hdeg : ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K → ∀ n : ℕ,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = maxQDegree (J n) ∧
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = minQDegree (J n) :=
    fun D o hD n => by
      rw [hJ D o hD, LinkPoly.maxQDegree_toRatFunc_eq, LinkPoly.minQDegree_toRatFunc_eq]
      exact ⟨rfl, rfl⟩
  refine ⟨fun D o hD x hx => ?_, fun D o hD => ?_, fun D o hD => ?_⟩
  · obtain ⟨r, rfl, y, hy⟩ : ∃ r : ℚ, (r : ℝ) = x ∧ ∃ y, HasInjectiveSurface hτ r y := by
      rcases hx with hx | hx
      · refine CableDegree.exists_of_mem_degreeSlopes hmax ?_
        show MapClusterPt x atTop fun n : ℕ => ((4 * maxQDegree (J n) / (n : ℚ) ^ 2 : ℚ) : ℝ)
        convert (show MapClusterPt x atTop _ from hx) using 2
        rename_i n
        rw [(hdeg D o hD n).1]
        push_cast
        ring
      · obtain ⟨r, hr, y, hy⟩ := CableDegree.exists_of_mem_degreeSlopes hmin (x := x) (by
          show MapClusterPt x atTop fun n : ℕ => ((4 * minQDegree (J n) / (n : ℚ) ^ 2 : ℚ) : ℝ)
          convert (show MapClusterPt x atTop _ from hx) using 2
          rename_i n
          rw [(hdeg D o hD n).2]
          push_cast
          ring)
        exact ⟨r, hr, -y, hy⟩
    obtain ⟨a, b, hb, hr, hs⟩ := hy.exists_isBoundarySlope ho hn hK
    exact ⟨a, b, hb, by rw [hr]; push_cast; rfl, hs⟩
  · obtain ⟨a, b, c, ⟨hp, hev⟩, hS⟩ := hmax
    exact ⟨⟨a, b, c, hp⟩, hev.mono fun n hn' => ((hdeg D o hD n).1).trans hn',
      fun n => (hS n).hasJonesSurface ho hn hK⟩
  · obtain ⟨a, b, c, ⟨hp, hev⟩, hS⟩ := hmin
    exact ⟨⟨a, b, c, hp⟩, hev.mono fun n hn' => ((hdeg D o hD n).2).trans hn',
      fun n => (hS n).hasJonesSurface ho hn hK⟩

end Canon.CableSurface

/-- A knot isotopic to a knot of space realised in every tube satisfies the slope conjecture and
has surfaces for every branch of both extreme degrees. -/
theorem Canon.Knot.IsRealizedEverywhere.slopeConjectures
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : L.toPeriodOneKnot.IsRealizedEverywhere) (hL : K.IsotopicB L.toSphere) :
    _root_.Knot.SatisfiesSlopeConjecture K ∧ _root_.Knot.HasMaxDegreeSurfaces K ∧
      _root_.Knot.HasMinDegreeSurfaces K := by
  obtain ⟨E, hE⟩ := L.toPeriodOne.exists_represents
  obtain ⟨τ, hτ, ho, hn, hK, hreal⟩ := h.exists_isRealized hL hE
  exact hreal.slopeConjectures ho hn hK fun D o hD => hD.coloredJones_eq hL hE

end
