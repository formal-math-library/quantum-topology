import Canon.CobordismSingularities.Proofs.Excision.EncodeConfig
import Canon.CobordismSingularities.Proofs.Excision.Slices
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Members
import Canon.CobordismSingularities.Structured.Proofs.Excision.Encode
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeRep

/-!
# The strata of encoded members

The folded points with values of a member of an encoded tuple are the points of its graphs with
the classes of their representatives.

## Main results

* `CobordismSingularities.Structured.Excision.exists_isRepAt_of_mem_part`: the value at a point of
  a part is a representative over the folded point.
* `CobordismSingularities.Structured.Excision.mem_part_and_value_eq`: a point with a stand-in over
  a representative has its value.
* `CobordismSingularities.Structured.Excision.mem_memberStrata_encMembers`: the strata.
-/

open Bundle Set HigherBord Canon Canon.Bordism
open CobordismLow
open CobordismSingularities.Excision (fold fold_eq_self coordPart placeCoord coordPart_placeCoord
  isStandIn_placeCoord IsStandIn mem_encSet)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k} {p : X.Tuple m K l} {β : Fin m}

/-- The point of a representative is in the orthant. -/
theorem IsRepAt.nonneg {j : Fin (k + 1)} {q : TotalInf n l} {r : StratumRep (ofShape X) j}
    (h : IsRepAt p β j q r) : ∀ x < k - (j : ℕ), 0 ≤ q.1 x := by
  obtain ⟨R, σ, -, hσ⟩ := p.2.1 j
  obtain ⟨z, hz, hzq, -⟩ := h.exists_mem
  exact nonneg_of_mem_graphPoints (hσ β).2.2 ⟨z, hz, hzq⟩

/-- **The value at a point of a part of an encoded member** is the class of a representative over
its folded point. -/
theorem exists_isRepAt_of_mem_part (hk : k ≤ n) {s : ExtSimplex l} {e : Canon.Bordism.Ambient n}
    (he : e ∈ (encMembers hk p s).base.part β) {v : ConfigValue (ofShape X)}
    (hv : (encMembers hk p s).value e = some v) :
    ∃ (j : Fin (k + 1)) (r : StratumRep (ofShape X) j), v = mkValue j r ∧ IsStandIn n j e.1 ∧
      IsRepAt p β j (fold (k - (j : ℕ)) (coordPart n e.1), e.2, s) r := by
  have hq : (e, s) ∈ (encodeTuple hk p).toFamily.part β := he
  have htot : (e, s) ∈ (encodeTuple hk p).toFamily.total := mem_iUnion.2 ⟨β, hq⟩
  rw [encMembers_value hk p htot] at hv
  obtain rfl := Option.some_injective _ hv
  obtain ⟨j, α, u, hst, hu, heq⟩ := isEncodedValue_encodeValue hk p ⟨(e, s), htot⟩
  obtain ⟨j', hj', z, hz, hzq⟩ := mem_encSet.1 (hq :)
  obtain rfl : j' = j := hj'.fin_eq hst
  obtain ⟨R, τ, -, -, hG⟩ := exists_bundleDouble (p.2.1 j')
  obtain ⟨w, hw, -⟩ := (hu.mem_iff hG z.1.2 z.2).1 (by
    rw [← hzq]
    exact mem_iUnion.2 ⟨β, hz⟩)
  obtain ⟨r, hr, hlab⟩ := exists_isRepAt hz α (congrArg TotalSpace.proj hw).symm
  have hwalls := tupleWalls_iUnion_eq p hz r.vec
  rw [hzq] at hr hwalls
  have hvec : r.vec = u := by
    refine IsVecAt.unique hG ?_ hu
    rw [← hlab]
    exact hr.1.mono (subset_iUnion (fun β ↦ p.strata j' β) β)
  refine ⟨j', r, heq.trans (congrArg (mkValue j') ?_), hst, hr⟩
  refine Rep.ext hlab.symm hvec.symm ?_
  rw [hr.2, ← hwalls, hvec]

/-- **A point with a stand-in over a representative** is a point of the member, with the class of
the representative as value. -/
theorem mem_part_and_value_eq (hk : k ≤ n) {s : ExtSimplex l} {y : ℕ → ℝ} {t : Fin n → ℝ}
    {j : Fin (k + 1)} {r : StratumRep (ofShape X) j} (hy : IsStandIn n j y)
    (h : IsRepAt p β j (fold (k - (j : ℕ)) (coordPart n y), t, s) r) :
    (y, t) ∈ (encMembers hk p s).base.part β ∧
      (encMembers hk p s).value (y, t) = some (mkValue j r) := by
  obtain ⟨z, hz, hzq, -⟩ := h.exists_mem
  have hmem : (((y, t) : Canon.Bordism.Ambient n), s) ∈ (encodeTuple hk p).toFamily.part β :=
    (mem_encSet.2 ⟨j, hy, z, hz, hzq⟩ : (y, t, s) ∈ CobordismSingularities.Excision.encSet
      fun j ↦ p.strata j β)
  refine ⟨hmem, (encMembers_value hk p (mem_iUnion.2 ⟨β, hmem⟩)).trans (congrArg some ?_)⟩
  refine encodeValue_eq hk p _ ⟨j, r.frame, r.vec, hy,
    h.1.mono (subset_iUnion (fun β ↦ p.strata j β) β), congrArg (mkValue j) ?_⟩
  have hwalls := tupleWalls_iUnion_eq p hz r.vec
  rw [hzq] at hwalls
  exact Rep.ext rfl rfl (h.2.trans hwalls.symm)

/-- **The strata of an encoded member**: the points of its graphs over the parameter with their
representatives. -/
theorem mem_memberStrata_encMembers (hk : k ≤ n) (s : ExtSimplex l)
    (z : Canon.Bordism.Ambient n × ConfigValue (ofShape X)) :
    z ∈ memberStrata (encMembers hk p s) β ↔ ∃ (j : Fin (k + 1)) (r : StratumRep (ofShape X) j),
      z.2 = mkValue j r ∧ IsRepAt p β j (z.1.1, z.1.2, s) r := by
  constructor
  · rintro ⟨e, he, v, hv, rfl⟩
    obtain ⟨j, r, rfl, -, hr⟩ := exists_isRepAt_of_mem_part hk he hv
    exact ⟨j, r, rfl, hr⟩
  · rintro ⟨j, r, hv, hr⟩
    obtain ⟨⟨u, t⟩, v⟩ := z
    obtain rfl : v = mkValue j r := hv
    have hfold : fold (k - (j : ℕ)) u = u := fold_eq_self hr.nonneg
    obtain ⟨h₁, h₂⟩ := mem_part_and_value_eq hk (y := placeCoord n j u) (t := t) (s := s) (r := r)
      (isStandIn_placeCoord (by omega) u) (by rw [coordPart_placeCoord, hfold]; exact hr)
    refine ⟨(placeCoord n j u, t), h₁, _, h₂, ?_⟩
    show ((u, t), mkValue j r) =
      ((fold (k - (j : ℕ)) (coordPart n (placeCoord n j u)), t), mkValue j r)
    rw [coordPart_placeCoord, hfold]

end CobordismSingularities.Structured.Excision
