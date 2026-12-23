/-
The end at a collision of two levels at a generic structure.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.AngularExists
import Canon.Lemmas.BorderedFloer.Strips.Assembly.Endgame
import Canon.Lemmas.BorderedFloer.Strips.Assembly.Genericity
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsEnds
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsLateZeros
import Canon.Lemmas.BorderedFloer.Strips.Generic.RegularModel
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The end at a collision

At a structure at which the kernels at the maps of index one move by translation and the maps of
index two form surfaces, a collision of two levels is one end of the orbits: the regular model at
the curve of the collision has the split and the zeros that the end asks for.

## Main results

* `BorderedFloer.Strips.exists_isEndAt_of_collision`: **the end**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover Function Asymptotics

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram Linear East East.LevelSplit

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The end at a collision.** -/
theorem exists_isEndAt_of_collision {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hVo : IsOpen V) (hpV : H.puncture ∈ V)
    (hVc : closure V ⊆ H.endChart.source) (K : H.structuresSplitOver V)
    (hρs : ∀ ρ ∈ ρs, ρ.Nonempty) (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs)
    (htwo : H.embeddedIndex x y n ρs = 2) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hchart : ∀ w : tautMaps H (K.1 : H.StructureFamily) x y n ρs,
      ∃ Θ : OpenPartialHomeomorph (tautMaps H (K.1 : H.StructureFamily) x y n ρs)
        (EuclideanSpace ℝ (Fin 2)), w ∈ Θ.source)
    (hmv : ∀ σ, H.embeddedIndex x y n σ = 1 →
      ∀ w ∈ tautMaps H (K.1 : H.StructureFamily) x y n σ,
        MovesByTranslation (fun K : H.structuresSplitOver V =>
          tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n σ) p K w)
    {l : ℕ} (hl : l + 1 < ρs.length)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : w ∈ tautMaps H (K.1 : H.StructureFamily) x y n
      (ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2)))
    (hend : (l, H.translates (graph H w)) ∈
      H.imageCollisionEnds (K.1 : H.StructureFamily) x y n ρs) :
    ∃ N L, Orbits.IsEndAt (M := tautMaps H (K.1 : H.StructureFamily) x y n ρs) w N L := by
  have ⟨_, hcard, hone, _⟩ := hend
  have hV : V ∈ 𝓝 H.puncture := hVo.mem_nhds hpV
  have hg : 0 < H.genus := genus_pos_of_mem_tautMaps (by simp [hone]) hw
  obtain ⟨Va, hVa⟩ := Adjunction.exists_isAngularField H
  obtain ⟨e⟩ := nonempty_flatSystem (H := H)
  have hw' := hw
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, hwT⟩ := hw'
  have := hc.source.1
  have := hc.source.2
  have hs := isSimpleCurve_of_isCurve hc
  have hne₀ : ∃ q, u q ∉ x.1 := by
    obtain ⟨c, hcρ⟩ := hc.nonempty_chords (joinChordSets ρs[l] ρs[l + 1]) (by simp)
    obtain ⟨t, lab, -, hlab, hch⟩ := hc.chords
    obtain ⟨i, hi⟩ := List.get_of_mem (show joinChordSets ρs[l] ρs[l + 1] ∈
      ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2) by simp)
    obtain ⟨q, -, -⟩ := hlab.surjOn (show (i, c) ∈ _ from (hi ▸ hcρ : c ∈ _))
    refine ⟨q, fun hx => ?_⟩
    rw [← hc.asymptotic.1.2] at hx
    obtain ⟨q', hq', he⟩ := hx
    exact disjoint_left.1 hc.punctures.2.2.2 (.inl hq')
      ((hc.eq_puncture_iff q').1 (he.trans ((hc.eq_puncture_iff _).2 q.2)))
  refine (exists_regularModel K hV hVc e hVa hg hc hn hwT hone hne₀ hp hp'
    (hmv _ hone w hw)).elim fun _ h => (h.2 1 one_pos).elim fun ι h => h.elim fun iι h =>
      h.elim fun M h => h.elim fun t' h => h.elim fun δ h => h.elim fun ξ h =>
        h.elim fun hK h => ?_
  replace h := h.2.2
  have ht' := h.1
  have hcen := h.2.1
  have hsep := h.2.2.1
  have hE := h.2.2.2.1
  have hδ := h.2.2.2.2.2.2.2.1
  have hu := h.2.2.2.2.2.2.2.2.1
  have hpatch := h.2.2.2.2.2.2.2.2.2.2.1
  have hread := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hKeq := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdom := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzero := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsurj := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hker := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hord := h.2.2.2.2.1
  have hclose := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hξ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmotion := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have := secondCountableTopology_symmetricProduct (H := H)
  let : MetricSpace (SymmetricProductSpace H.Surface H.genus) :=
    TopologicalSpace.metrizableSpaceMetric _
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  refine M.exists_isEndAt_collision hc hV K.2 rfl hm hρs htwo hl rfl hwT hn hend ht' hcen hsep hE
    hp hp' hδ hδ2 hread hu (fun i q hq => (hpatch i q hq).trans_lt (hδ2.trans_le hδ.le_radius))
    hK hKeq hdom hzero ⟨hsurj, hker⟩ hmotion (e := id) continuous_id Function.injective_id
    (exists_chart_orbits (by simp [htwo]) hchart)
    fun _ S _ _ _ hS wn hwn hlim => ?_
  obtain ⟨η₀, hη₀, hclose⟩ := hclose
  have : FiniteDimensional ℝ ((M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ M.data.Parameter _)).ker := hF.finite_ker
  exact S.exists_lateZeros hc hVo hpV K.2 rfl hm rfl hcard hS hn (by norm_num [hone, htwo]) hwT
    hord ht' hcen hsep hE (half_pos hδ.pos) hη₀ hclose hp hp' _ hξ
    (by simpa [CurveModel.structureDomain, sectionIncl_apply] using hdom) _
    (fun θ => (M.coe_structureDeriv (hv := (isSimpleCurve_of_isCurve hc).isStripMap)
      (hL := M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (hL' := SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) (hp' := hp')
      (ℓ := ContinuousLinearMap.id ℝ M.data.Parameter) hp K hdom (0, θ)).trans
        (by simp [sectionIncl_apply]))
    hF.isClosed_range hwn hlim

end BorderedFloer.Strips
