import Canon.CobordismLow.Structured.Proofs.Assembly.Glue
import Canon.CobordismLow.Structured.Proofs.Tower.RobustKan
import Canon.CobordismProgram.Wall.Proofs.Collar.Germ
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.HornRetraction

/-!
# Fillers with a collar

The collar is not decided at single parameters, but a family pulled back along a map into finitely
many faces has one as soon as these faces have: each face gives a neighbourhood of a point of the
wall over the closed set of parameters sent into it.  So a class decided at single parameters,
intersected with the bordisms with a collar, has Kan levels.

## Main results

* `CobordismProgram.Collar.kanComplex_inter_collarSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismGeneral (labelType)
open CobordismLow (Opens.fieldBord Opens.value Local.Sub)
open CobordismLow.DimensionOne (pullField fibre_total_pullFamily)
open scoped Topology

noncomputable section

namespace CobordismProgram.Collar

open CobordismLow

variable {n l m : ℕ} {k : Fin (n + 1) → ℕ} {L : Type} [TopologicalSpace L]

/-- A family pulled back into faces with collars has a collar. -/
theorem hasCollar_pullField_of_faces
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k ⦋l + 1⦌)
    (ρ : C(TopologicalSimplex (l + 1), TopologicalSimplex (l + 1)))
    (h : ∀ s, ∃ j, HasCollar (pullField (a := ⦋l⦌) (b := ⦋l + 1⦌)
      (TopologicalSimplex.map (SimplexCategory.δ j)) x) ∧
        ∃ t, ρ s = TopologicalSimplex.map (SimplexCategory.δ j) t) :
    HasCollar (pullField (a := ⦋l + 1⦌) (b := ⦋l + 1⦌) ρ x) := by
  let face : ∀ j : Fin (l + 2), C(TopologicalSimplex l, TopologicalSimplex (l + 1)) :=
    fun j ↦ TopologicalSimplex.map (SimplexCategory.δ j)
  have hmem : ∀ {a : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex (l + 1)))
      (z : Point (n + 1) a), z ∈ (pullField (a := ⦋a⦌) (b := ⦋l + 1⦌) u x).family.total ↔
        (z.1, u z.2) ∈ x.family.total :=
    fun u z ↦ Set.ext_iff.1 (fibre_total_pullFamily u x.family z.2) z.1
  have hframe : ∀ p : (pullField (a := ⦋l + 1⦌) (b := ⦋l + 1⦌) ρ x).family.total,
      ∃ (j : Fin (l + 2)) (t : TopologicalSimplex l)
        (hq : (p.1.1, t) ∈ (pullField (a := ⦋l⦌) (b := ⦋l + 1⦌) (face j) x).family.total),
        HasCollar (pullField (a := ⦋l⦌) (b := ⦋l + 1⦌) (face j) x) ∧
          Opens.value (pullField (a := ⦋l + 1⦌) (b := ⦋l + 1⦌) ρ x) p =
            Opens.value (pullField (a := ⦋l⦌) (b := ⦋l + 1⦌) (face j) x) ⟨(p.1.1, t), hq⟩ :=
    fun p ↦ by
    obtain ⟨j, hj, t, ht⟩ := h p.1.2
    have hx : (p.1.1, face j t) ∈ x.family.total := ht ▸ (hmem ρ p.1).1 p.2
    refine ⟨j, t, (hmem (face j) (p.1.1, t)).2 hx, hj, ?_⟩
    exact congrArg (Opens.value x) (Subtype.ext (Prod.ext rfl ht))
  refine ⟨fun p hp i ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨j, t, hq, hj, hv⟩ := hframe p
    rw [hv]
    exact hj.frame_tangent ⟨_, hq⟩ hp i
  · obtain ⟨j, t, hq, hj, hv⟩ := hframe p
    rw [hv]
    exact hj.frame_normal ⟨_, hq⟩ hp
  · have hall : ∀ j : Fin (l + 2), ∀ᶠ z in 𝓝 p.1,
        HasCollar (pullField (a := ⦋l⦌) (b := ⦋l + 1⦌) (face j) x) → ρ z.2 ∈ range (face j) →
          ((z.1, ρ z.2) ∈ x.family.total ↔ (collarShear n z.1, ρ z.2) ∈ x.family.total) := by
      intro j
      have hcl : Topology.IsClosedEmbedding (face j) :=
        (face j).continuous.isClosedEmbedding (TopologicalSimplex.map_δ_injective j)
      have hcont : Continuous fun z : Point (n + 1) (l + 1) ↦
          ((z.1, ρ z.2) : Point (n + 1) (l + 1)) :=
        continuous_fst.prodMk (ρ.continuous.comp continuous_snd)
      by_cases hs : ρ p.1.2 ∈ range (face j)
      · obtain ⟨t, ht⟩ := hs
        by_cases hj : HasCollar (pullField (a := ⦋l⦌) (b := ⦋l + 1⦌) (face j) x)
        swap
        · exact Eventually.of_forall fun _ h ↦ absurd h hj
        have hq : (p.1.1, t) ∈ (pullField (a := ⦋l⦌) (b := ⦋l + 1⦌) (face j) x).family.total :=
          (hmem (face j) (p.1.1, t)).2 (ht.symm ▸ (hmem ρ p.1).1 p.2)
        have hi : Topology.IsEmbedding (Prod.map (id : Bordism.Ambient (n + 1) → _) (face j)) :=
          Topology.IsEmbedding.id.prodMap hcl.isEmbedding
        have key := hj.product ⟨_, hq⟩ hp
        simp only [hmem] at key
        have h' : ∀ᶠ w in 𝓝[range (Prod.map id (face j))]
            ((p.1.1, face j t) : Point (n + 1) (l + 1)),
            w ∈ x.family.total ↔ (collarShear n w.1, w.2) ∈ x.family.total := by
          have hm := hi.map_nhds_eq ((p.1.1, t) : Point (n + 1) l)
          rw [show ((p.1.1, face j t) : Point (n + 1) (l + 1)) =
            Prod.map id (face j) (p.1.1, t) from rfl, ← hm]
          exact key
        rw [eventually_nhdsWithin_iff] at h'
        filter_upwards [(hcont.tendsto p.1).eventually (ht ▸ h')] with z hz _ ⟨t', ht'⟩
        exact hz ⟨(z.1, t'), Prod.ext rfl ht'⟩
      · filter_upwards [(hcont.tendsto p.1).eventually
          ((hcl.isClosed_range.preimage continuous_snd).isOpen_compl.mem_nhds
            (x := ((p.1.1, ρ p.1.2) : Point (n + 1) (l + 1))) hs)] with z hz _ hz'
        exact absurd hz' hz
    filter_upwards [eventually_all.2 hall] with z hz
    obtain ⟨j, hj, t, ht⟩ := h z.2
    rw [hmem, hmem]
    exact hz j hj ⟨t, ht.symm⟩

/-- **Fillers with a collar.** A class decided at single parameters, intersected with the
bordisms with a collar, has Kan levels. -/
theorem kanComplex_inter_collarSub (A : Local.Sub (Opens.fieldBord (labelType (n + 1) L)))
    {d : Local.Index (n + 1)}
    (hA : ∀ {l : ℕ} (x : ((Opens.fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌), A.Mem x ↔
      ∀ s : TopologicalSimplex l, A.Mem ((Stage.fieldPullbacks (labelType (n + 1) L)).pull
        (ContinuousMap.const (TopologicalSimplex 0) s) x)) :
    SSet.KanComplex ((Local.Sub.inter A (collarSub n L)).set d : SSet.{0}) := by
  have : SSet.KanComplex ((Opens.fieldBord (labelType (n + 1) L)).obj d) :=
    Canon.kanComplex_fieldStructure _ (Bridge.toCanonGamma.obj d.1, d.2)
  let P := Stage.fieldPullbacks (labelType (n + 1) L)
  refine Stage.kanComplex_of_pullback ((Local.Sub.inter A (collarSub n L)).set d) P.pull
    (fun ρ x j hj ↦ by rw [← P.pull_map, P.pull_pull, hj, P.pull_map])
    fun {l} ρ x hρ ↦ ⟨(hA _).2 fun s ↦ ?_, ?_⟩
  · obtain ⟨j, hj, t, ht⟩ := hρ s
    have h := (hA _).1 hj.1 t
    rw [← P.pull_map, P.pull_pull] at h
    rw [P.pull_pull, ρ.comp_const, ht]
    rwa [ContinuousMap.comp_const] at h
  · refine hasCollar_pullField_of_faces _ ρ fun s ↦ ?_
    obtain ⟨j, hj, ht⟩ := hρ s
    refine ⟨j, ?_, ht⟩
    have h : (collarSub n L).Mem (P.pull (TopologicalSimplex.map (SimplexCategory.δ j)) x) := by
      rw [P.pull_map]
      exact hj.2
    exact h

end CobordismProgram.Collar
