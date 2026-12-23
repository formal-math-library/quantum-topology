import Canon.CobordismSingularities.Structured.Proofs.Extend.Flat
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Defs
import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Defs

/-!
# The steps of a stage over maps of extended simplices

The new values, identifications and positions of a stage, given by functions of the vectors,
commute with the maps of extended simplices when the functions do.

## Main results

* `CobordismSingularities.Extend.IsFlat.spatial`: flatness is kept.
* `CobordismSingularities.Extend.reStrata_preimage`, `reWalls_preimage`.
* `CobordismSingularities.Extend.transportStrata_preimage`, `transportWalls_preimage`.
-/

open HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l l' : ℕ} {K : Fin n → ℕ} {φ : Fin (l' + 1) → Fin (l + 1)}

/-- Flatness is kept by maps of extended simplices. -/
theorem IsFlat.spatial {X : StructuredShape n k} {W : ℝ} {p : X.Tuple m K l} (h : IsFlat W p)
    (φ : Fin (l' + 1) → Fin (l + 1)) : IsFlat W (p.spatial φ) := by
  refine ⟨fun i j β z hz => ?_, fun i i' j β zS hS eS heS y e' q q' a a' b b' => ?_⟩
  · show z ∈ GraphInf.map φ ⁻¹' _ ↔
      z ∈ X.coneGraph i j (GraphInf.map φ ⁻¹' _) (WallGraph.map φ ⁻¹' _)
    rw [X.coneGraph_preimage]
    exact h.collared i j β (GraphInf.map φ z) hz
  · exact fun ha ha1 ha' ha'1 hv hy hq hq' =>
      h.nested i i' j β (GraphInf.map φ zS) hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq
        hq'

variable (X : SingularityShape n k) (i : Fin k) (p : X.toStructured.Tuple m K l)

section Reidentify

variable {W : ℝ} {κ : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → PointVector}
  {κ' : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l' → PointVector}
  (hκ : ∀ j β z, κ' j β z = κ j β (TotalInf.map φ z.1, z.2))

include hκ in
/-- The new values commute with maps of extended simplices. -/
theorem reStrata_preimage (j : Fin (k + 1)) (β : Fin m) :
    reStrata X i W (p.spatial φ) κ' j β = GraphInf.map φ ⁻¹' reStrata X i W p κ j β := by
  by_cases h : (j : ℕ) ≤ i
  · simp only [reStrata, dif_pos h]
    ext z
    refine and_congr Iff.rfl (imp_congr Iff.rfl (and_congr Iff.rfl ?_))
    constructor
    · rintro ⟨zS, hS, h1, h2, ⟨e, he⟩, h3⟩
      refine ⟨GraphInf.map φ zS, hS, ?_, h2, ⟨e, he⟩, ?_⟩
      · exact congrArg (fun x : (Fin n → ℝ) × ExtSimplex l' => (x.1, ExtSimplex.map φ x.2)) h1
      · rw [hκ] at h3; exact h3
    · rintro ⟨zS, hS, h1, h2, ⟨e, he⟩, h3⟩
      have e1 : GraphInf.map φ (((zS.1.1.1, z.1.1.2), zS.1.2), zS.2) = zS :=
        Prod.ext (Prod.ext (Prod.ext rfl h1.symm) rfl) rfl
      refine ⟨(((zS.1.1.1, z.1.1.2), zS.1.2), zS.2), ?_, rfl, h2, ⟨e, ?_⟩, ?_⟩
      · exact e1.symm ▸ hS
      · exact (congrArg (fun x : FamilyVector n l => (((x, e),
          (Function.update z.1.1.1 (radialCoord k i) 0,
            Function.update z.1.2.1 (radialCoord k i) 0)) : WallGraph n l) ∈
              p.walls i ⟨j, Nat.lt_succ_of_le h⟩ β) (congrArg Prod.fst e1)).mpr he
      · rw [hκ]; exact h3
  · simp only [reStrata, dif_neg h]
    rfl

include hκ in
/-- The new identifications commute with maps of extended simplices. -/
theorem reWalls_preimage (i' : Fin k) (j : Fin ((i' : ℕ) + 1)) (β : Fin m) :
    reWalls X i W (p.spatial φ) κ' i' j β = WallGraph.map φ ⁻¹' reWalls X i W p κ i' j β := by
  by_cases hi : i' < i
  · simp only [reWalls, if_pos hi]
    rw [show reStrata X i W (p.spatial φ) κ' = fun j β => GraphInf.map φ ⁻¹' reStrata X i W p κ j β
      from funext fun j => funext fun β => reStrata_preimage X i p hκ j β]
    exact productWalls_preimage X φ _ i' j β
  · by_cases h : (j : ℕ) ≤ i
    · simp only [reWalls, if_neg hi, dif_pos h]
      ext w
      simp only [hκ]
      exact Iff.rfl
    · simp only [reWalls, if_neg hi, dif_neg h]
      rfl

end Reidentify

section Transport

variable {f : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → FamilyVector n l}
  {f' : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l' → FamilyVector n l'}
  (hf : ∀ j β z, (f j β z).1.2 = z.1.2 ∧ (f j β z).2.2 = z.2.2)
  (hf' : ∀ j β z, f' j β z = (((f j β (TotalInf.map φ z.1, z.2)).1.1, z.1.2),
    ((f j β (TotalInf.map φ z.1, z.2)).2.1, z.2.2)))

include hf hf' in
/-- The moved strata commute with maps of extended simplices. -/
theorem transportStrata_preimage (j : Fin (k + 1)) (β : Fin m) :
    transportStrata X i (p.spatial φ) f' j β =
      GraphInf.map φ ⁻¹' transportStrata X i p f j β := by
  by_cases h : (j : ℕ) ≤ i
  · simp only [transportStrata, dif_pos h]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨GraphInf.map φ z, hz, ?_⟩
      dsimp only
      rw [hf']
      obtain ⟨h1, h2⟩ := hf ⟨j, Nat.lt_succ_of_le h⟩ β (GraphInf.map φ z).1
      exact Prod.ext (Prod.ext (Prod.ext rfl h1) (Prod.ext rfl h2)) rfl
    · rintro ⟨z, hz, he⟩
      obtain ⟨h1, h2⟩ := hf ⟨j, Nat.lt_succ_of_le h⟩ β z.1
      have hw1 : z.1.1.2 = (w.1.1.2.1, ExtSimplex.map φ w.1.1.2.2) :=
        h1.symm.trans (congrArg (fun x => x.1.1.2) he)
      have e1 : GraphInf.map φ (((z.1.1.1, w.1.1.2), z.1.2), z.2) = z :=
        Prod.ext (Prod.ext (Prod.ext rfl hw1.symm) rfl) rfl
      refine ⟨(((z.1.1.1, w.1.1.2), z.1.2), z.2), ?_, ?_⟩
      · exact e1.symm ▸ hz
      · dsimp only
        rw [hf']
        refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)) (congrArg Prod.snd he :)
        · exact (congrArg (fun x => (f _ β x).1.1) (congrArg Prod.fst e1)).trans
            (congrArg (fun x => x.1.1.1) he)
        · exact (congrArg (fun x => (f _ β x).2.1) (congrArg Prod.fst e1)).trans
            (congrArg (fun x => x.1.2.1) he)
        · exact h2.symm.trans (congrArg (fun x => x.1.2.2) he)
  · simp only [transportStrata, dif_neg h]
    rfl

include hf hf' in
/-- The moved identifications commute with maps of extended simplices. -/
theorem transportWalls_preimage (i' : Fin k) (j : Fin ((i' : ℕ) + 1)) (β : Fin m) :
    transportWalls X i (p.spatial φ) f' i' j β =
      WallGraph.map φ ⁻¹' transportWalls X i p f i' j β := by
  by_cases hi : i' < i
  · simp only [transportWalls, if_pos hi]
    rw [show transportStrata X i (p.spatial φ) f' =
        fun j β => GraphInf.map φ ⁻¹' transportStrata X i p f j β
      from funext fun j => funext fun β => transportStrata_preimage X i p hf hf' j β]
    exact productWalls_preimage X φ _ i' j β
  · by_cases h : (j : ℕ) ≤ i
    · simp only [transportWalls, if_neg hi, dif_pos h]
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨WallGraph.map φ v, hv, ?_⟩
        dsimp only
        rw [hf']
        rfl
      · rintro ⟨v, hv, he⟩
        have h1 : v.1 = mapSource φ w.1 := congrArg Prod.fst he
        refine ⟨(w.1, v.2), ?_, ?_⟩
        · exact (congrArg (fun x => ((x, v.2) : WallGraph n l) ∈ p.walls i' j β) h1).mp hv
        · dsimp only
          rw [hf']
          refine Prod.ext rfl ?_
          obtain ⟨v, y⟩ := v
          obtain rfl : v = mapSource φ w.1 := h1
          exact (congrArg Prod.snd he :)
    · simp only [transportWalls, if_neg hi, dif_neg h]
      rfl

end Transport

end CobordismSingularities.Extend
