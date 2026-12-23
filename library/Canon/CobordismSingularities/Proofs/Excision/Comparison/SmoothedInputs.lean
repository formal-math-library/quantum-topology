import Canon.CobordismLow.Structured.Proofs.Continuous.Transport
import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedConfig

/-!
# Cuts, heights and parts of a roomy tuple in coordinates

A roomy tuple in `ℝ^N` over the extended simplex has, in the coordinates of `ℝ^N × ℝ^n` and the
chart, disjoint open neighbourhoods of its parts, and an open condition on a point and a linear
map, met on the tuple by the projections onto its tangent spaces, under which the heights are
bounded and the map surjects onto the times over intervals enlarged by a margin which is
continuous in the parameter.

## Main results

* `CobordismSingularities.Excision.exists_cutInputs`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology

namespace CobordismSingularities.Excision

variable {n m l N : ℕ} {K : Fin n → ℕ}

/-- **The inputs of a smoothing of a roomy tuple.** Disjoint open neighbourhoods of the parts, a
bound on heights, a margin, and an open condition which keeps heights and cuts. -/
theorem exists_cutInputs {G : ParamFamily n n m K (ExtSimplex l)}
    (hGN : ∀ β, IsParamFamilyIn n N G.grid (G.part β)) (hr : IsRoomyFamily fun s ↦ G.member s) :
    ∃ (U : Fin m → Set (Coords n N × (Fin l → ℝ))) (C : ℝ) (δ : C((Fin l → ℝ), ℝ))
      (R : Set ((Coords n N × (Fin l → ℝ)) × (Coords n N →L[ℝ] Coords n N))),
      (∀ β, IsOpen (U β)) ∧ Pairwise (Function.onFun Disjoint U) ∧
      (∀ β, ∀ x : Coords n N × (Fin l → ℝ),
        paramIncl N (x.1, (ExtSimplex.chart l).symm x.2) ∈ G.part β → x ∈ U β) ∧
      (∀ s, 0 < δ s) ∧ IsOpen R ∧
      (∀ q ∈ (fun x : Coords n N × (Fin l → ℝ) ↦
          paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total,
        ∀ P : Coords n N →L[ℝ] Coords n N, IsIdempotentElem P → LinearMap.range P.toLinearMap =
          Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ (fun x : Coords n N × (Fin l → ℝ) ↦
            paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total} q.1) → (q, P) ∈ R) ∧
      ∀ x P, (x, P) ∈ R → ‖x.1.1‖ ≤ C ∧ ∀ i j, x.1.2 i ∈
        Icc (G.grid.lo i j ((ExtSimplex.chart l).symm x.2) - δ x.2)
          (G.grid.hi i j ((ExtSimplex.chart l).symm x.2) + δ x.2) →
        Function.Surjective ((lastTimes N i).comp P) := by
  let ch := ExtSimplex.chart l
  have hcont : Continuous fun x : Coords n N × (Fin l → ℝ) ↦
      paramIncl N (x.1, ch.symm x.2) := (continuous_paramIncl N).comp
    (continuous_fst.prodMk (ch.symm.continuous.comp continuous_snd))
  -- separated neighbourhoods of the parts
  obtain ⟨U, hU, hSU, hUd⟩ := exists_disjoint_open_nhds
    (fun β ↦ (fun x : Coords n N × (Fin l → ℝ) ↦ paramIncl N (x.1, ch.symm x.2)) ⁻¹' G.part β)
    fun β γ hne ↦ disjoint_left.2 fun x hx hx' ↦ disjoint_left.1 (G.disjoint hne)
      ((hGN β).isClosed _ (map_mem_closure hcont hx fun _ h ↦ h) ((hGN γ).mem_box _ hx')) hx'
  obtain ⟨C, hC⟩ := exists_forall_height_le G hGN
  -- the margin
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun v : Fin l → ℝ ↦ {δ : ℝ | 0 < δ ∧ (G.member (ch.symm v)).Cuts δ})
    (fun v ↦ OrdConnected.convex ⟨fun a ha b hb c hc ↦ ⟨ha.1.trans_le hc.1, hb.2.mono hc.2⟩⟩)
    fun v ↦ (hr.2 (ch.symm v)).imp fun c hc ↦
      (ch.symm.continuous.continuousAt.eventually hc.2).mono fun y hy ↦ ⟨hc.1, hy⟩
  let lo : ∀ i, Fin (K i + 1) → C(Fin l → ℝ, ℝ) := fun i j ↦
    (G.grid.lo i j).comp ⟨ch.symm, ch.symm.continuous⟩ - δ
  let hi : ∀ i, Fin (K i + 1) → C(Fin l → ℝ, ℝ) := fun i j ↦
    (G.grid.hi i j).comp ⟨ch.symm, ch.symm.continuous⟩ + δ
  refine ⟨U, C + 1, δ, {z | ‖z.1.1.1‖ < C + 1} ∩ {z | ∀ i j,
      z.1.1.2 i ∈ Icc (lo i j z.1.2) (hi i j z.1.2) →
        Function.Surjective ((lastTimes N i).comp z.2)},
    hU, hUd, fun β x hx ↦ hSU β hx, fun s ↦ (hδ s).1, ?_, fun q hq P _ hrange ↦ ?_,
    fun x P hx ↦ ⟨hx.1.le, fun i j hb ↦ hx.2 i j hb⟩⟩
  · exact (isOpen_lt (continuous_norm.comp (continuous_fst.comp
      (continuous_fst.comp continuous_fst))) continuous_const).inter
        (isOpen_setOfPred_surjective_lastTimes lo hi)
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
    refine ⟨(hC (q.1, ch.symm q.2) hq).trans_lt (lt_add_one C), fun i j hb ↦
      surjectsOntoTimesFrom_map_range_iff.1 ?_⟩
    have hcut : SurjectsOntoTimesFrom
        (paramTangent (G.part β) (paramIncl N (q.1, ch.symm q.2))) i :=
      (hδ q.2).2 β (paramIncl N (q.1, ch.symm q.2)).1 hβ i j hb
    obtain ⟨-, -, -, htan⟩ := chartTotal_facts hGN
    rwa [← G.paramTangent_total hβ, htan q hq, ← hrange] at hcut

end CobordismSingularities.Excision
