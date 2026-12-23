import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.Patch
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.PatchCritical
import Canon.Lemmas.CobordismLow.Sites.FoldRegion

/-!
# A member with a fold form is the whole fold region

The coordinates of a member with a fold form are open in the region of the plane lying over the
box, and closed in it as they are proper over the box.  When the region is connected, as it is
when the critical values are in the box, a nonempty member is the whole region.

## Main results

* `CobordismLow.Sites.IsPatchOf.setOf_eq_of_times`: members with prescribed times fill connected
  regions.
* `CobordismLow.Sites.IsPatchOf.setOf_eq_foldRegion`: a member with a fold form is the whole
  region.
* `CobordismLow.Sites.contractibleSpace_foldBox`: the region is contractible.
-/

open Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.Sites

variable {m N : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory} {σ : BordismFamily 2 m k a.len}
  {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
  {s : Canon.TopologicalSimplex a.len}

/-- The times of the points of a patch lie in the box. -/
theorem IsPatchOf.mem_box {W : Set (Point 2 a.len)} (h : IsPatchOf σ.total W dom φ)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    ((φ q).2, q.2) ∈ σ.intervals.box := by
  have h' := σ.isBordismFamily_total.mem_box _ (h.mem_inter hq).2
  simpa [timeParam, inclPoint] using h'

/-- A nonempty member with prescribed times is the whole connected region over the box. -/
theorem IsPatchOf.setOf_eq_of_times (h : IsPatchOf σ.total univ dom φ)
    {T : (Fin 2 → ℝ) → Fin 2 → ℝ} (hT : Continuous T)
    (ht : ∀ u, (u, s) ∈ dom → (φ (u, s)).2 = T u)
    (hconn : IsPreconnected {u | (T u, s) ∈ σ.intervals.box}) (hne : ∃ u, (u, s) ∈ dom) :
    {u | (u, s) ∈ dom} = {u | (T u, s) ∈ σ.intervals.box} := by
  set R := {u | (T u, s) ∈ σ.intervals.box}
  set D := {u | (u, s) ∈ dom}
  have hD : IsOpen D := h.isOpen.preimage (Continuous.prodMk_left s)
  have hDR : D ⊆ R := fun u hu ↦ by
    have h' := h.mem_box hu
    rw [ht u hu] at h'
    exact h'
  refine subset_antisymm hDR (hconn.subset_of_closure_inter_subset hD ?_ fun u hu ↦ ?_)
  · obtain ⟨u, hu⟩ := hne
    exact ⟨u, hDR hu, hu⟩
  obtain ⟨K, hKn, hKI, hK⟩ :=
    local_compact_nhds ((IntervalGrid.isOpen_box σ.intervals).mem_nhds hu.2)
  have hC := h.isCompact_inter σ.isBordismFamily_total hK hKI
  have hc : Continuous fun v ↦ (T v, s) := hT.prodMk continuous_const
  have hcl : (u, s) ∈ closure {q | q ∈ dom ∧ ((φ q).2, q.2) ∈ K} := by
    refine mem_closure_iff_nhds.2 fun V hV ↦ ?_
    obtain ⟨v, ⟨hvV, hvK⟩, hvD⟩ := mem_closure_iff_nhds.1 hu.1 _
      (inter_mem ((Continuous.prodMk_left s).continuousAt.preimage_mem_nhds hV)
        (hc.continuousAt.preimage_mem_nhds hKn))
    refine ⟨(v, s), hvV, hvD, ?_⟩
    rw [ht v hvD]
    exact hvK
  exact (hC.isClosed.closure_eq ▸ hcl).1

variable {ε : ℝ} {μ : ℝ × Canon.TopologicalSimplex a.len → ℝ}

/-- The coordinates of the fold model lying over the box at a parameter. -/
def foldBox (σ : BordismFamily 2 m k a.len) (ε : ℝ)
    (μ : ℝ × Canon.TopologicalSimplex a.len → ℝ) (s : Canon.TopologicalSimplex a.len) :
    Set (Fin 2 → ℝ) :=
  {u | (![u 0, μ (u 0, s) + ε * u 1 ^ 2], s) ∈ σ.intervals.box}

/-- The fold model over the box is a fold region, up to coordinates. -/
theorem contractibleSpace_foldBox (hε : ε = 1 ∨ ε = -1) (hμ : IsSmoothAlongFibres μ univ)
    (hcrit : ∀ x ∈ Ioo ((σ.intervals 0).lo 0 s) ((σ.intervals 0).hi (Fin.last _) s),
      deriv (fun x ↦ μ (x, s)) x = 0 →
        μ (x, s) ∈ Ioo ((σ.intervals 1).lo 0 s) ((σ.intervals 1).hi (Fin.last _) s))
    (hne : ∃ x ∈ Ioo ((σ.intervals 0).lo 0 s) ((σ.intervals 0).hi (Fin.last _) s),
      μ (x, s) ∈ Ioo ((σ.intervals 1).lo 0 s) ((σ.intervals 1).hi (Fin.last _) s)) :
    ContractibleSpace (foldBox σ ε μ s) := by
  have hm : Continuous fun x ↦ μ (x, s) :=
    (continuousOn_univ.1 hμ.continuousOn).comp (Continuous.prodMk_left s)
  obtain ⟨x₀, hx₀⟩ := hne
  set J := Ioo ((σ.intervals 0).lo 0 s) ((σ.intervals 0).hi (Fin.last _) s)
  set b₀ := (σ.intervals 1).lo 0 s
  set b₁ := (σ.intervals 1).hi (Fin.last _) s
  have hbox : ∀ u : Fin 2 → ℝ, u ∈ foldBox σ ε μ s ↔
      u 0 ∈ J ∧ μ (u 0, s) + ε * u 1 ^ 2 ∈ Ioo b₀ b₁ := fun u ↦ by
    refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun h r ↦ ?_⟩
    fin_cases r
    · exact h.1
    · exact h.2
  rcases hε with rfl | rfl
  · have := contractibleSpace_foldRegion_of_criticalValues (m := fun x ↦ μ (x, s))
      ordConnected_Ioo hm.continuousOn hcrit ⟨hx₀.1, hx₀.2.1, hx₀.2.2⟩
    exact ((Homeomorph.finTwoArrow (X := ℝ)).subtype
      (q := fun z ↦ z ∈ foldRegion (fun x ↦ μ (x, s)) J b₀ b₁)
      fun u ↦ (hbox u).trans (by simp [foldRegion])).contractibleSpace
  · have hcrit' : ∀ x ∈ J, deriv (fun x ↦ μ (x, s)) x = 0 → μ (x, s) ∈ Ioo b₀ b₁ := hcrit
    have := contractibleSpace_reflectedFoldRegion (m := fun x ↦ μ (x, s)) hm.continuousOn
      (ordConnected_setOf_lt ordConnected_Ioo hm.continuousOn fun z hz h ↦ (hcrit' z hz h).2)
      (ordConnected_setOf_gt ordConnected_Ioo hm.continuousOn fun z hz h ↦ (hcrit' z hz h).1)
      ⟨hx₀.1, hx₀.2.1, hx₀.2.2⟩
    exact ((Homeomorph.finTwoArrow (X := ℝ)).subtype
      (q := fun z ↦ z ∈ {z : ℝ × ℝ | z.1 ∈ J ∧ μ (z.1, s) - z.2 ^ 2 ∈ Ioo b₀ b₁})
      fun u ↦ (hbox u).trans (by simp [sub_eq_add_neg])).contractibleSpace

variable (h : IsPatchOf σ.total univ dom φ) (hε : ε = 1 ∨ ε = -1)
  (hμ : IsSmoothAlongFibres μ univ)
  (ht : ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2)
  (hcrit : ∀ x ∈ Ioo ((σ.intervals 0).lo 0 s) ((σ.intervals 0).hi (Fin.last _) s),
    deriv (fun x ↦ μ (x, s)) x = 0 →
      μ (x, s) ∈ Ioo ((σ.intervals 1).lo 0 s) ((σ.intervals 1).hi (Fin.last _) s))
  (hx : ∃ x ∈ Ioo ((σ.intervals 0).lo 0 s) ((σ.intervals 0).hi (Fin.last _) s),
    μ (x, s) ∈ Ioo ((σ.intervals 1).lo 0 s) ((σ.intervals 1).hi (Fin.last _) s))

include h hε hμ ht hcrit hx

/-- A nonempty member with a fold form and all critical values in the box is the whole region of
the model over the box. -/
theorem IsPatchOf.setOf_eq_foldRegion (hne : ∃ u, (u, s) ∈ dom) :
    {u | (u, s) ∈ dom} = foldBox σ ε μ s := by
  refine h.setOf_eq_of_times ?_ (fun u hu ↦ funext fun r ↦ ?_) ?_ hne
  · have hm : Continuous fun x ↦ μ (x, s) :=
      (continuousOn_univ.1 hμ.continuousOn).comp (Continuous.prodMk_left s)
    refine continuous_pi fun r ↦ ?_
    fin_cases r
    · exact continuous_apply 0
    · exact ((hm.comp (continuous_apply 0)).add
        (continuous_const.mul ((continuous_apply 1).pow 2)))
  · fin_cases r
    · exact (ht _ hu).1
    · exact (ht _ hu).2
  · have := contractibleSpace_foldBox hε hμ hcrit hx
    exact isPreconnected_iff_preconnectedSpace.2
      (inferInstance : PreconnectedSpace (foldBox σ ε μ s))

end CobordismLow.Sites
