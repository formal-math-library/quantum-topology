import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarReps
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedFamily
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedFrames
import Canon.CobordismSingularities.Structured.Proofs.Collar.Recorded

/-!
# The shadow and the recorded walls of the family given by an identification

Over linked frames every point of the collar has points in the product with its link, which
record its class.  So the classes with which one started are the shadow of the family given by an
identification, and the walls recorded in it are those of the identification.

## Main results

* `CobordismSingularities.Collar.isShadow_identifiedFamily`: the shadow.
* `CobordismSingularities.Collar.isRecordedBy_identifiedFamily`: the recorded walls.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep TopDatum Walls
  IsLinkData IsLinkFamily forgetCollar mkValue mkValue_eq_iff foldedPoint codim productSet
  codim_le_of_mem_productSet strata)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  (hk : k < n) (hσ : IsClassConfig σ) (hω : IsIdentification σ ω) (hX : IsLinkData X)
  (hL : IsLinkFamily X)

/-- The representatives of the deepest stratum are identified ones. -/
theorem mem_identifiedReps_of_mem_strata_top {β : Fin m} {z : Point n a.len}
    {r : StratumRep X (Fin.last k).succ}
    (hz : (z, mkValue (Fin.last k).succ r) ∈
      strata (forgetCollar (identifiedFamily hk hσ hω hX hL)) β) :
    (z, r) ∈ identifiedReps σ ω β (k + 1) := by
  rw [strata_identifiedFamily] at hz
  rcases mem_identifiedStrata_codim hz with ⟨-, w, hw, rfl, h⟩ | ⟨h, -⟩
  · obtain ⟨g, rfl⟩ := mkValue_eq_iff.1 h
    exact hω.smul_mem hw g
  · exact absurd h (Nat.not_succ_le_self k)

/-- The recorded representatives are identified ones over the point of the collar. -/
theorem mem_identifiedReps_of_get {β : Fin m} {p : Point n a.len}
    (hp : p ∈ (identifiedFamily hk hσ hω hX hL).family.part β)
    {r : StratumRep X (Fin.last k).succ}
    (hr : (value (identifiedFamily hk hσ hω hX hL)
      ⟨p, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hp⟩).2.get =
        some (Quotient.mk _ r)) :
    (Excision.collarPoint k p, r) ∈ identifiedReps σ ω β k := by
  obtain ⟨hs, β', ⟨w, -, -, hget⟩ | ⟨w, hw, he, hget⟩⟩ :=
    isIdentifiedValue_value hk hσ hω hX hL
      ⟨p, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hp⟩
  · exact absurd (hget.symm.trans hr) (Option.some_ne_none _).symm
  have hmem : foldedPoint p (value (identifiedFamily hk hσ hω hX hL)
      ⟨p, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hp⟩).1 ∈
        productSet (Fin.last k) (identifiedReps σ ω β' k) := by
    obtain ⟨w', hw', h⟩ := he
    obtain rfl : w' = w := hw'
    exact ⟨w', hw, h⟩
  obtain rfl : β' = β := by
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_identifiedPart hω hσ hk (Ne.symm hne)) hp
      ⟨_, hs, Or.inr hmem⟩
  obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact
    (Option.some.inj (hr.symm.trans hget)))
  rw [collarPoint_eq_of_product hω hw he]
  exact hω.smul_mem hw g

variable (hl : ∀ β, ∀ z ∈ liftStrata σ β, IsLinked X z.2.2)

include hl in
/-- **The classes are the shadow of the family given by an identification**, over linked
frames. -/
theorem isShadow_identifiedFamily : IsShadow σ (identifiedFamily hk hσ hω hX hL) where
  intervals_eq := rfl
  top β := by
    ext ⟨z, v, u⟩
    constructor
    · intro h
      refine ⟨⟨u, v, ω z u⟩, rfl, ?_⟩
      rw [strata_identifiedFamily]
      exact Or.inl ⟨(z, ⟨u, v, ω z u⟩), mem_identifiedReps_iff.2 ⟨h, rfl⟩, rfl, rfl⟩
    · rintro ⟨r, hr, hz⟩
      have h := (mem_identifiedReps_iff.1
        (mem_identifiedReps_of_mem_strata_top hk hσ hω hX hL hz)).1
      rwa [show (r.vec, r.frame) = (v, u) from hr] at h
  collar β := by
    ext ⟨z, v, u⟩
    constructor
    · intro h
      let w : Point n a.len × StratumRep X (Fin.last k).succ := (z, ⟨u, v, ω z u⟩)
      have hw : w ∈ identifiedReps σ ω β k := mem_identifiedReps_iff.2 ⟨h, rfl⟩
      obtain ⟨zS, hS, -, -, hvu⟩ := h
      obtain ⟨j, ⟨e, r⟩, hr⟩ : IsLinked X u :=
        (show u = zS.2.2 from congrArg Prod.snd hvu) ▸ hl β zS hS
      obtain ⟨pt, r', hover⟩ := (hω.walls β k w hw).exists_offset_isOver hr
      have hx : ((((pt + z.1.1, z.1.2), z.2) : Point n a.len),
          mkValue (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le)) r') ∈
            identifiedStrata σ ω β :=
        Or.inr ⟨w, hw, j, e, r, hr, pt, r', hover, rfl, rfl⟩
      obtain ⟨p, hp, hpe⟩ := exists_foldedPoint_eq hk hσ hω hX hL hx
      have hc : codim (value (identifiedFamily hk hσ hω hX hL) p).1 ≤ k := by
        rw [show (value (identifiedFamily hk hσ hω hX hL) p).1 = _ from congrArg Prod.snd hpe]
        exact Nat.lt_succ_iff.1 j.isLt
      obtain ⟨-, β', ⟨w', -, he, -⟩ | ⟨w', hw', he, hget⟩⟩ :=
        isIdentifiedValue_value hk hσ hω hX hL p
      · exact absurd hc (by
          rw [show (value (identifiedFamily hk hσ hω hX hL) p).1 = _ from congrArg Prod.snd he]
          exact Nat.not_succ_le_self k)
      have hcp : Excision.collarPoint k p.1 = z := by
        refine collarPoint_eq_of_product hω hw (v := (value _ p).1) ?_
        rw [hpe]
        exact ⟨w, rfl, j, e, r, hr, pt, r', hover, rfl, rfl⟩
      have hmem := mem_identifiedReps_of_get hk hσ hω hX hL hp hget
      rw [hcp] at hmem
      obtain ⟨g, hg⟩ := hω.exists_smul_eq hk hσ hmem hw rfl
      refine ⟨p.1, hp, w.2, hget.trans (congrArg some (Quotient.sound ?_).symm), rfl, hcp⟩
      exact ⟨g, hg⟩
    · rintro ⟨p, hp, r, hr, hv, hz⟩
      have h := (mem_identifiedReps_iff.1 (mem_identifiedReps_of_get hk hσ hω hX hL hp hr)).1
      rwa [show (r.vec, r.frame) = (v, u) from hv,
        show Excision.collarPoint k p = z from hz] at h

/-- **The walls recorded in the family given by an identification are those of the
identification.** -/
theorem isRecordedBy_identifiedFamily : IsRecordedBy (identifiedFamily hk hσ hω hX hL) ω where
  top _ _ _ hz :=
    (mem_identifiedReps_iff.1 (mem_identifiedReps_of_mem_strata_top hk hσ hω hX hL hz)).2.symm
  collar p _ hr := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact (mem_identifiedReps_iff.1 (mem_identifiedReps_of_get hk hσ hω hX hL hβ hr)).2.symm

end CobordismSingularities.Collar
