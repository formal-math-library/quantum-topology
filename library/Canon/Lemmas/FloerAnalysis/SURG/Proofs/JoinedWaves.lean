/-
Families joined to two waves in common bands have vanishing differential.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.HS.PairedGenerators
import Canon.Lemmas.FloerAnalysis.ISO.BandPairTop
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassPair

/-!
# Families joined to two waves

A band pair is admissible and its differential vanishes, and it has two generators for every
band.  So when the two families of a diagram meet only in two points for every index and are
joined, off the basepoint, to the graphs of two different waves in common bands, the diagram has
as many generators as homology classes and its differential vanishes.

## Main definitions

* `FloerAnalysis.Surgery.IsJoinedToWaves`: such families.

## Main results

* `FloerAnalysis.Isotopy.PairRealisation.isAdmissible`: band pairs are admissible.
* `FloerAnalysis.Surgery.IsJoinedToWaves.holdsForGenericPath_eq_zero`: the differential.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

namespace Isotopy.PairRealisation

/-- **A band pair is admissible**: the values of a periodic domain on the two lenses of a band add
up to zero. -/
theorem isAdmissible {D : PointedDiagram} (R : PairRealisation D) : D.IsAdmissible := by
  intro φ hφ hpos p hp
  have hoff : (univ : Set D.Surface) \ (circleSet D.lower ∪ circleSet D.upper) =
      offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rw [← compl_eq_univ_sdiff]; rfl
  rw [hoff] at hpos hp
  have hf : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
      ∀ y ∈ connectedComponentIn
          (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z, φ y = φ z :=
    fun z hz y hy => hφ.1 z (hoff.symm ▸ hz) y (hoff.symm ▸ hy)
  set v : Fin D.d × Bool → ℤ := fun n => regionValue φ (R.table.region n)
  have heq := R.table.eqOn_spread hf (fun w hw => hφ.2.1 w hw)
  have hv : ∀ n, 0 ≤ v n := fun n => by
    obtain ⟨q⟩ : Nonempty (R.table.region n) :=
      let ⟨e⟩ := R.table.disc n
      ⟨e.symm ⟨0, Metric.mem_ball_self one_pos⟩⟩
    rw [show v n = φ q from (RegionTable.apply_eq_regionValue hf (R.table.region_mem n) q.2).symm]
    exact hpos q (RegionTable.mem_offCurves (R.table.region_mem n) q.2)
  have hsum : ∀ i, pairValue v i = 0 := fun i => by
    set c : Fin D.d × Bool := (i, true)
    have hchart := R.table.isCrossingChart c
    set q : ZMod 4 → D.Surface := quadrantPoint (CornerChart.onUniv (R.table.chart c))
    have hq : ∀ j, q j ∈ HeegaardFloer.cornerSet (CornerChart.onUniv (R.table.chart c)) j :=
      fun j => ⟨_, CornerChart.middle_mem_sector j, rfl⟩
    have h := hφ.2.2 _ (R.table.crossing c).2 _ hchart q hq
    have h4 : ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) =
        φ (q 0) - φ (q 1) + φ (q 2) - φ (q 3) := by
      rw [show (∑ j : ZMod 4, (-1) ^ j.val * φ (q j)) = _ from
        Fin.sum_univ_four fun j : ZMod 4 => (-1) ^ j.val * φ (q j)]
      show (-1) ^ 0 * φ (q 0) + (-1) ^ 1 * φ (q 1) + (-1) ^ 2 * φ (q 2) + (-1) ^ 3 * φ (q 3) = _
      ring
    have hval : ∀ j, φ (q j) = R.table.quarterValue v c j := fun j => by
      rw [heq (quadrantPoint_mem_offCurves hchart j), R.table.spread_quadrantPoint]
    rw [h4, hval, hval, hval, hval, (R.quarterValue_sums v c).1] at h
    simpa [c] using h
  rw [heq hp, RegionTable.spread]
  split_ifs with hn
  · obtain ⟨i, s⟩ := hn.choose
    have h := hsum i
    have ht := hv (i, true)
    have hf' := hv (i, false)
    rw [pairValue] at h
    show v (i, s) = 0
    cases s <;> omega
  · rfl

end Isotopy.PairRealisation

namespace Surgery

open Isotopy (IsBandFamily bandCurve)

/-- The families meet only in two points for every index and are joined off `W` to the systems of
the graphs of two different small waves in common bands. -/
structure IsJoinedToWaves {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (W : Set S)
    (lower upper : Fin d → Circle → S) : Prop where
  /-- Circles of different indices do not meet. -/
  paired : ∀ i j, i ≠ j → Disjoint (range (lower i)) (range (upper j))
  /-- Circles of one index meet twice. -/
  two : ∀ i, (range (lower i) ∩ range (upper i)).ncard = 2
  /-- They are joined to the waves. -/
  waves : ∃ (G : Fin d → ℝ × ℝ → S) (v v' : ℝ × ℝ) (a b : Fin d → Circle → S),
    IsBandFamily W G ∧ |v.1| + |v.2| < 1 ∧ |v'.1| + |v'.2| < 1 ∧ v ≠ v' ∧
      MOV.IsSystem W a ∧ MOV.IsSystem W b ∧ CurveFamily.Crosses a b ∧
      (∀ i, range (a i) = range (bandCurve G v i)) ∧
      (∀ i, range (b i) = range (bandCurve G v' i)) ∧
      MOV.SystemsJoined W lower a ∧ MOV.SystemsJoined W upper b

namespace IsJoinedToWaves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {W : Set S}
  {lower upper : Fin d → Circle → S}

/-- The two families may be interchanged. -/
theorem symm (h : IsJoinedToWaves W lower upper) : IsJoinedToWaves W upper lower := by
  obtain ⟨G, v, v', a, b, hG, hv, hv', hne, ha, hb, hx, hl, hu, hja, hjb⟩ := h.waves
  exact ⟨fun i j hij => (h.paired j i hij.symm).symm, fun i => by rw [inter_comm]; exact h.two i,
    G, v', v, b, a, hG, hv', hv, hne.symm, hb, ha, Isotopy.crosses_swap hx, hu, hl, hjb, hja⟩

/-- Only the sets of points of the circles matter, as far as both families are systems. -/
theorem of_range_eq (h : IsJoinedToWaves W lower upper) {lower' upper' : Fin d → Circle → S}
    (hl : ∀ i, range (lower' i) = range (lower i)) (hu : ∀ i, range (upper' i) = range (upper i))
    (hsl : MOV.IsSystem W lower) (hsu : MOV.IsSystem W upper) (hsl' : MOV.IsSystem W lower')
    (hsu' : MOV.IsSystem W upper') : IsJoinedToWaves W lower' upper' := by
  obtain ⟨G, v, v', a, b, hG, hv, hv', hne, ha, hb, hx, hla, hub, hja, hjb⟩ := h.waves
  have hstep : ∀ {c c' : Fin d → Circle → S}, MOV.IsSystem W c → MOV.IsSystem W c' →
      (∀ i, range (c' i) = range (c i)) → MOV.SystemsJoined W c' c := fun hc hc' e =>
    Relation.ReflTransGen.single ⟨hc', hc, Or.inl (hc'.isSmoothCircleIsotopy
      (congrArg range (funext fun i => (e i).symm)))⟩
  exact ⟨fun i j hij => by rw [hl, hu]; exact h.paired i j hij,
    fun i => by rw [hl, hu]; exact h.two i, G, v, v', a, b, hG, hv, hv', hne, ha, hb, hx, hla,
    hub, (hstep hsl hsl' hl).trans hja, (hstep hsu hsu' hu).trans hjb⟩

end IsJoinedToWaves

/-- **A diagram joined to two waves with a generator for every choice of corners** has vanishing
differential for generic paths. -/
theorem holdsForGenericPath_eq_zero_of_systemsJoined (I : BP.MoveInputs) {D : PointedDiagram}
    (hk : D.k = 1) (hD : D.IsAdmissible) (hcard : Nat.card D.Generator = 2 ^ D.d)
    {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ} {a b : Fin D.d → Circle → D.Surface}
    (hG : IsBandFamily (range D.w) G) (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
    (hne : v ≠ v') (ha : MOV.IsSystem (range D.w) a) (hb : MOV.IsSystem (range D.w) b)
    (hx : CurveFamily.Crosses a b) (hl : ∀ i, range (a i) = range (bandCurve G v i))
    (hu : ∀ i, range (b i) = range (bandCurve G v' i))
    (hja : MOV.SystemsJoined (range D.w) D.lower a) (hjb : MOV.SystemsJoined (range D.w) D.upper b)
    (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => D.hatDifferential J = 0 := by
  set E : PointedDiagram := MOV.ofSystems hk rfl subset_rfl ha hb hx
  obtain ⟨G', hG', -⟩ := Isotopy.exists_isBandPair_wave (D := E) hG hv hv' hne hl hu
  obtain ⟨R, -⟩ := hG'.exists_pairRealisation
  obtain ⟨A₀⟩ := I.nonempty_data E
  obtain ⟨U, hU, hUd, hUP⟩ := counts_in_nice_diagrams_polygonDomain E A₀ R.isNiceDiagram
  have h₀ : A₀.HoldsForGenericPath fun J => E.hatDifferential J = 0 := by
    refine ⟨U, hU, hUd, fun J hJ => hG'.hatDifferential_eq_zero
      (fun x y φ f hf hw hμ hpos => Cells.isEmptyPolygon_of_index_one R.isNiceDiagram hf hpos
        ((hf.isWFree_iff E.w_notMem).1 hw) (E.maslovIndex_eq_measures x y hμ hf))
      fun x y φ hwf hμ => ?_⟩
    obtain ⟨h₁, h₂⟩ := hUP J hJ x y φ hwf hμ
    exact ⟨fun f hf hp => (h₁ f hf hp).2, h₂⟩
  have hE : Nat.card E.Generator = 2 ^ E.d := by
    rw [← Nat.card_eq_of_bijective _ R.bijective_generator]
    simp
  exact holdsForGenericPath_hatDifferential_eq_zero I hk hk (D₀ := E) rfl hD R.isAdmissible
    (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) (MOV.isOrientationPreservingOn_refl D) (image_id _)
    hja hjb (hcard.trans hE.symm) A₀ h₀ A

/-- **Families joined to two waves have vanishing differential** for generic paths. -/
theorem IsJoinedToWaves.holdsForGenericPath_eq_zero (I : BP.MoveInputs) {D : PointedDiagram}
    (h : IsJoinedToWaves (range D.w) D.lower D.upper) (hk : D.k = 1) (hD : D.IsAdmissible)
    (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => D.hatDifferential J = 0 := by
  obtain ⟨G, v, v', a, b, hG, hv, hv', hne, ha, hb, hx, hl, hu, hja, hjb⟩ := h.waves
  exact holdsForGenericPath_eq_zero_of_systemsJoined I hk hD
    (HS.natCard_generator_of_paired h.paired h.two) hG hv hv' hne ha hb hx hl hu hja hjb A

end Surgery

end FloerAnalysis

end
