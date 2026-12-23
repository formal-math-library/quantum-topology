/-
A value of curves in the model around the standard tube.
-/
import Canon.Lemmas.BareCurves.ReducedValue
import Canon.Lemmas.BareCurves.SumHits
import Canon.Lemmas.BareCurves.Tube.ModelChains
import Canon.Lemmas.BareCurves.Value.Subring
import Canon.Lemmas.BareCurves.ValueTop

/-!
# Values of curves in the model

## Main results

* `BareCurves.exists_isCurveValue_model`: a value of curves for all times.  Curves in the standard
  tube have no hits with the four-chains.
-/

open AlgebraicTopology Manifold Set SkeinCount SkeinsOnBranes.Flat Topology
open Homfly hiding thickening
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Curves between the first two Lagrangians do not matter for the number of hits. -/
private theorem hits_sum {S : ChainSystem modelIndex modelStructure modelBrane}
    (hS : ∀ t (u : BareMap (range modelBrane)) j, S.hits j (t, 0) u univ =
      hitNumber ((halfOrientation.restrictOpens (wall (thickRing (modelRadius j)))).sum
        (halfOrientation.restrictOpens (wall (thickRing (modelRadius j))))) univ
          (fun p => coordinateRoom (u.toFun p)) ((fun z => coordinateRoom z.1) ∘
            Sum.elim (fun p => modelSheetMap 1 j (t, p)) fun p => modelSheetMap (-1) j (t, p)))
    {t : ℝ} {u v : BareMap (range modelBrane)}
    (hu : ∀ p, u.toFun p ∈ range (modelTube (modelSlope t 2)))
    (hu' : ∀ p ∈ (𝓡∂ 2).interior u.carrier, ‖(u.toFun p).1 0‖ ∈ Ioo 1 2) (j : Fin 3) :
    S.hits j (t, 0) (u.sum v) univ = S.hits j (t, 0) v univ := by
  have h1 (w : BareMap (range modelBrane)) : Continuous fun p => coordinateRoom (w.toFun p) :=
    coordinateRoom.continuous.comp (continuous_subtype_val.comp w.continuous_toFun)
  have h2 (ε : ℝ) : Continuous fun p => modelSheetMap ε j (t, p) :=
    (contMDiff_modelSheetMap ε j).continuous.comp (by fun_prop)
  have h3 (ε : ℝ) (p : u.carrier) (hp : p ∈ (𝓡∂ 2).interior u.carrier)
      (w : wall (thickRing (modelRadius j))) :
      coordinateRoom (u.toFun p) ≠ coordinateRoom (modelSheetMap ε j (t, w)) := fun h =>
    norm_notMem_of_modelSheet_eq (norm_ringCoord_fst (modelRadius_pos j) w.2) (hu p)
      (coordinateRoom.injective h).symm (hu' p hp)
  rw [hS, hS]
  refine Eq.trans (congrArg (hitNumber _ univ · _) (funext fun p => ?_)) (hitNumber_sumElim (h1 u)
    (h1 v) ((coordinateRoom.continuous.comp continuous_subtype_val).comp
      ((h2 1).sumElim (h2 (-1)))) ?_)
  · obtain p | p := p <;> rfl
  · refine eq_empty_of_forall_notMem ?_
    rintro ⟨p, w | w⟩ ⟨⟨-, hp⟩, -, h⟩
    exacts [h3 1 p hp w h, h3 (-1) p hp w h]

/-- **Values of curves in the model.**  The path of structures may be run through at any smooth
speed.  A curve `v` has certain numbers of hits with the chains, and curves in the tube have
none. -/
theorem exists_isCurveValue_model : ∃ e : ℝ → BareMap (range modelBrane) → Fin 3 → ℤ,
    ∀ {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {a : Fin 3 → Rˣ} {z : Rˣ}
      {Φ : ClosedLink modelRegion → V}, IsSkeinValue modelIndex a (z : R) Φ →
      ∃ T : ℝ × BareMap (range modelBrane) → V,
        (∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → IsCurveValue (fun t => modelStructure (τ t)) modelBrane
          (thickeningOrientation modelRegion) fun q => T (τ q.1, q.2)) ∧
        (∀ (t : ℝ) (u v : BareMap (range modelBrane)) (D : ClosedLink modelRegion),
          IsClean (Fin 3 → ℂ) (u.sum v) → IsEdgeHolomorphic (modelStructure t) (u.sum v).toFun →
          u.sum v ∈ BareMap.reduced (range modelBrane) →
          (∀ p, u.toFun p ∈ range (modelTube (modelSlope t 2))) →
          (∀ p ∈ (𝓡∂ 2).interior u.carrier, ‖(u.toFun p).1 0‖ ∈ Ioo 1 2) →
          IsBoundaryLink modelBrane (modelField t) (u.sum v).toFun D →
            T (t, u.sum v) = ((z ^ (-eulerCharacteristic (u.sum v).carrier) *
              ∏ j, a j ^ e t v j : Rˣ) : R) • Φ D) ∧
        ∀ (S : Subring R) (N : AddSubgroup V), (∀ r ∈ S, ∀ v ∈ N, r • v ∈ N) → (∀ D, Φ D ∈ N) →
          (∀ j, (a j : R) ∈ S ∧ ((a j)⁻¹ : Rˣ).val ∈ S) → ∀ q, ∃ v ∈ N,
            T q = ((z ^ (-eulerCharacteristic q.2.carrier) : Rˣ) : R) • v := by
  obtain ⟨S, hS, hS'⟩ := exists_modelChains
  obtain ⟨σ, hσ⟩ := exists_isProductForm (U := modelSpace) (fun z hz => hz) one_pos one_pos
  have hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ modelBrane :=
    FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 (isLagrangianEmbedding_modelBrane hσ).2.1
  have hpart : ∀ p ∈ Homfly.thickening modelRegion, ∀ᶠ q in 𝓝 p, modelIndex q = modelIndex p := by
    intro p hp
    filter_upwards [(thickRing _).isOpen.mem_nhds ((mem_thickRing_iff hp _).2 rfl),
      (SkeinCount.thickening modelRegion).isOpen.mem_nhds hp] with q hq hq'
    exact (mem_thickRing_iff hq' _).1 hq
  refine ⟨fun t v j => S.hits j (t, 0) v univ, fun {R V} _ _ _ a z Φ hΦ => ?_⟩
  have hb : IsHomotopyInvariant fun _ : BareMap (∅ : Set modelSpace) => (1 : R) :=
    fun _ _ _ _ _ _ _ _ => rfl
  refine ⟨S.value a z (fun _ => 1) Φ, fun τ => S.isCurveValue_comp hi hpart hΦ hb,
    fun t u v D hc he hr hu hu' hD => ?_, fun S' N h1 h2 h3 q =>
      S.exists_value_eq_smul z h1 h2 h3 (fun _ => one_mem _) q⟩
  rw [S.value_eq hpart hi hΦ hc he hr (fun m _ => hS' t m) hD]
  simp only [hits_sum hS hu hu']

end BareCurves
