import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarWalls
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetPoints
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowStrata

/-!
# The walls of a collar family are regular

Projected to the collar a collar family lifts continuously near each point to one of its doubles,
and over a point of the collar one class is recorded.  So near each moved point of its shadow,
also on the wall, where the points next to the wall carry the same frames, the walls of moved
points are those recorded at the lifted points, which are regular.

## Main results

* `CobordismSingularities.Collar.exists_lift_collarPoint`: the lifts.
* `CobordismSingularities.Collar.exists_get_of_movedLift`: moved points lie under recorded ones.
* `CobordismSingularities.Collar.regular_collarWalls`: regularity.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (placePoint continuous_placePoint)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep IsRegularWalls IsConfig
  IsCollarFamily IsLinkData forgetCollar collarType doublePart codim)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  (hk : k < n) (hX : IsLinkData X) (hc : IsConfig (forgetCollar τ)) (hτ : IsCollarFamily τ)
  (hσ : IsClassConfig σ) (hs : IsShadow σ τ)

include hk hX hc hτ

/-- **Lifts over the collar.** Near a point of the collar under a point of lower codimension the
points of the collar lift continuously to points recording the class recorded over them. -/
theorem exists_lift_collarPoint {p : τ.family.total} (hp : codim (value (forgetCollar τ) p) ≤ k) :
    ∃ (O : Set (Point n a.len)) (φ : Point n a.len → Point n a.len), IsOpen O ∧
      Excision.collarPoint k p.1 ∈ O ∧ ContinuousOn φ O ∧
        ∀ q : τ.family.total, codim (value (forgetCollar τ) q) ≤ k →
          Excision.collarPoint k q.1 ∈ O → ∃ h : φ (Excision.collarPoint k q.1) ∈ τ.family.total,
            (value τ ⟨_, h⟩).2.get = (value τ q).2.get := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  have hG := readCollar_collarPoint_mem hc hk hβ hp
  set g := readCollar k (Excision.collarPoint k p.1)
  obtain ⟨-, -, -, hlift⟩ := exists_chart_lift_projPoint (e := n - k)
    (bulkCoord_injective k) (wallCoord_injective k)
    (D := fun i : Fin (k + 1) ↦ doublePart (forgetCollar τ) β i)
    (fun i ↦ (hc β).isBordismFamilyOfDim_doublePart ((Nat.lt_succ_iff.1 i.isLt).trans hk.le))
    (fun i q hq ↦ (finrank_map_readVector hk hX hc hτ hq).le)
    fun g' hg' ↦ by
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hg'
      exact ⟨i, q, hq, rfl, finrank_map_readVector hk hX hc hτ hq,
        fun U hU ↦ image_readCollar_mem_nhdsWithin hk hX hc hτ hq hU⟩
  obtain ⟨i, W, s, hW, hgW, hs, hs'⟩ := hlift g hG
  -- the other parts are away
  let V : Set (Point n a.len) := ⋂ γ : {γ // γ ≠ β}, (closure (shadowDouble τ γ.1))ᶜ
  have hgV : g ∈ V := mem_iInter.2 fun γ hcl ↦ by
    have hbox : timeParam g ∈ τ.family.intervals.box :=
      (τ.family.isBordismFamily β).mem_box p.1 hβ
    obtain ⟨q, x, hq, hx, he⟩ := exists_get_of_mem_shadowDouble hc hτ
      ((isBordismFamilyOfDim_shadowDouble hk hX hc hτ γ.1).isClosed g hcl hbox)
    rw [shadowPoint_readCollar_collarPoint] at he
    have hqβ := hτ.part p q hp (codim_le_of_get hτ hx) (mem_univ _) he β hβ
    exact Set.disjoint_left.1 (τ.family.disjoint γ.2) hq hqβ
  refine ⟨readCollar k ⁻¹' (W ∩ V), fun y ↦ placePoint i (s (readCollar k y)),
    (hW.inter (isOpen_iInter_of_finite fun _ ↦ isClosed_closure.isOpen_compl)).preimage
      (continuous_projPoint _ _), ⟨hgW, hgV⟩, (continuous_placePoint _).comp_continuousOn
      (hs.comp (continuous_projPoint _ _).continuousOn fun y hy ↦ hy.1), fun q hq hqO ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
  have hqG := readCollar_collarPoint_mem hc hk hγ hq
  obtain rfl : γ = β := by
    by_contra hne
    exact mem_iInter.1 hqO.2 ⟨γ, hne⟩ (subset_closure hqG)
  obtain ⟨hD, hproj⟩ := hs' _ hqO.1
  let x : τ.family.total := ⟨_, τ.family.mem_total_of_mem_part hD⟩
  refine ⟨x.2, get_eq_of_collarPoint_eq hτ hq
    (((hc γ).codim_place hD).trans_le (Nat.lt_succ_iff.1 i.isLt)) ?_⟩
  have he : readCollar k (s (readCollar k (Excision.collarPoint k q.1))) =
      readCollar k (Excision.collarPoint k q.1) := hproj hqG
  rw [collarPoint_placePoint, he, shadowPoint_readCollar_collarPoint]

include hσ hs

omit hk hX hc hτ in
/-- A moved point lies under a point recording a class with its frame. -/
theorem exists_get_of_movedLift (hk : k < n) {β : Fin m} {c : ℕ}
    {z : Point n a.len × ((Fin n → Ambient n) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ movedLift σ β c) :
    ∃ (p : τ.family.total) (r : StratumRep X (Fin.last k).succ),
      Excision.collarPoint k p.1 = z.1 ∧ r.frame = z.2.2 ∧
        (value τ p).2.get = some (Quotient.mk _ r) := by
  obtain ⟨x, v, hx, hv, hz'⟩ := (hσ β).exists_lift_of_movedLift hk hz
  have hmem : (z.1, (moveFrame k v.2, z.2.2)) ∈ movedLift σ β k :=
    ⟨_, hx, hv, hz', rfl⟩
  rw [hs.collar] at hmem
  obtain ⟨p, hp, r, hget, hr, hcol⟩ := hmem
  exact ⟨⟨p, _⟩, r, hcol, congrArg Prod.snd hr, hget⟩

/-- **Regularity.** The walls of a collar family over the moved points of its shadow are
regular. -/
theorem regular_collarWalls (j : ℕ) : IsRegularWalls
    {w : ((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
        ((ℕ → ℝ) × (ℕ → ℝ)) |
      ∃ β c, ∃ z ∈ identifiedReps σ (collarWalls τ) β c,
        z.1 = w.1.1.1 ∧ z.2.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ z.2.walls j} := by
  refine IsRegularWalls.comap_locally (ι := Unit) (fun _ ↦ hτ.regular_walls j) ?_
  have key : ∀ w : ((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ)), (∃ β c, ∃ z ∈ identifiedReps σ (collarWalls τ) β c,
      z.1 = w.1.1.1 ∧ z.2.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ z.2.walls j) →
        ∃ (p : τ.family.total) (r : StratumRep X (Fin.last k).succ),
          Excision.collarPoint k p.1 = w.1.1.1 ∧ r.frame = w.1.1.2 ∧
            (value τ p).2.get = some (Quotient.mk _ r) ∧ (w.1.2, w.2) ∈ r.walls j := by
    rintro w ⟨β, c, _, ⟨z, hz, rfl⟩, hp, hf, hw⟩
    obtain ⟨p, r, hcol, hfr, hget⟩ := exists_get_of_movedLift hσ hs hk hz
    refine ⟨p, r, hcol.trans hp, hfr.trans hf, hget, ?_⟩
    have h := collarWalls_eq hX hc hτ (z := z.1) (Or.inr ⟨p, hcol, hget⟩)
    rw [hfr] at h
    exact h ▸ hw
  intro w₀ hw₀
  obtain ⟨p₀, r₀, hcol₀, -, hget₀, -⟩ := key w₀ hw₀
  obtain ⟨O, φ, hO, hmem, hφ, hlift⟩ :=
    exists_lift_collarPoint hk hX hc hτ (p := p₀) (codim_le_of_get hτ hget₀)
  refine ⟨(), O, φ, hO, hcol₀ ▸ hmem, hφ, fun w hw hwO ↦ ?_⟩
  obtain ⟨p, r, hcol, hf, hget, hwr⟩ := key w hw
  obtain ⟨h, he⟩ := hlift p (codim_le_of_get hτ hget) (hcol ▸ hwO)
  exact ⟨(hcol ▸ h : φ w.1.1.1 ∈ τ.family.total), r, by
    rw [← hget, ← he]
    congr 3
    exact Subtype.ext (congrArg φ hcol.symm), hf, hwr⟩

end CobordismSingularities.Collar
