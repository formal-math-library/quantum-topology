import Canon.CobordismSingularities.Proofs.Excision.DecodeCollar
import Canon.CobordismSingularities.Proofs.Excision.Encode

/-!
# Smooth configurations are encoded bordisms with singularities

A family of configurations over an extended simplex whose manifolds are those of a smooth tuple is
the encoding of the bordism with singularities made of the graphs of its strata.

## Main results

* `CobordismSingularities.Excision.exists_encMembers_eq`: the decoding.
-/

open Set HigherBord

noncomputable section

namespace CobordismSingularities.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}
  {v : ExtSimplex l → ConfigMember X m K} {q : StablePBordTuple n n m K l}

/-- The manifolds of the graphs of a family are those of the family. -/
theorem encSet_familyGraph (hk : k ≤ n) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) (β : Fin m) :
    encSet (fun j ↦ familyGraph v j β) = q.1.2 β := by
  ext x
  have hpart : (x.1, x.2.1) ∈ (v x.2.2).base.part β ↔ x ∈ q.1.2 β := mem_part_of_tuple_iff hq
  rw [mem_encSet, ← hpart]
  constructor
  · rintro ⟨j, hj, z, ⟨u, hu, hlab, -⟩, hzx⟩
    have hju : codim u = (j : ℕ) :=
      congrArg (fun s : Σ j, X.Label j ↦ (s.1 : ℕ)) hlab
    rw [hzx] at hu
    obtain ⟨-, hmem, hval⟩ := ((hv.member _).mem_memberStrata_iff hk).1 hu
    refine ((hv.member _).invariant β _ hmem u hval x.1 (hju ▸ hj) ?_).1
    funext p
    simp only [foldedCoord, coordPart_placeCoord, hju, fold]
    split_ifs <;> simp
  · intro hx
    obtain ⟨u, hu⟩ := exists_value_of_mem hv.fieldFamily hx
    refine ⟨u.1.ofTopology.1, (hv.member _).standIn β _ hx u hu,
      (((fold (k - codim u) (coordPart n x.1), x.2), frameMap (codim u) u 0),
        ⟨WithTopology.toTopology ⊥ u.1.ofTopology.2, 0⟩),
      ⟨u, ⟨_, hx, u, hu, rfl⟩, rfl, rfl⟩, rfl⟩

/-- **Decoding.**  A family of configurations with the manifolds of a smooth tuple is the encoding
of a bordism with singularities. -/
theorem exists_encMembers_eq (hk : k ≤ n) (hlink : ∀ i x, X.IsLink i x) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) :
    ∃ p : X.Tuple m K l, encMembers hk p = v := by
  let p : X.Tuple m K l := ⟨(q.1.1, familyGraph v), fun j ↦ isStratum_familyGraph hk hv hq j,
    ⟨fun j β z hz c hc ↦ familyGraph_support hk hv hq j β hz hc,
    fun i j β ↦ exists_width_familyGraph hk hlink hv hq i j β⟩, hlink, hk⟩
  have hT : encodeTuple hk p = q :=
    Subtype.ext (Prod.ext rfl (funext fun β ↦ encSet_familyGraph hk hv hq β))
  refine ⟨p, funext fun s ↦ ?_⟩
  have hbase : (encMembers hk p s).base = (v s).base := by
    show (encodeTuple hk p).toFamily.member s = _
    rw [hT, hq]
  refine CobordismLow.FieldMember.ext hbase (funext fun e ↦ ?_)
  by_cases he : e ∈ (v s).base.union
  swap
  · rw [(isFieldMemberFamily_encMembers hk p).value_eq_none s e (by rwa [hbase]),
      hv.fieldFamily.value_eq_none s e he]
  obtain ⟨β, hβ⟩ := mem_iUnion.1 he
  obtain ⟨u, hu⟩ := exists_value_of_mem hv.fieldFamily hβ
  have hmem : (e, s) ∈ (encodeTuple hk p).toFamily.total :=
    ParamFamily.mem_union_member.1 (show e ∈ (encMembers hk p s).base.union by rwa [hbase])
  rw [encMembers_value hk p hmem, hu]
  refine congrArg some (encodeValue_eq hk p _
    ⟨u.1.ofTopology.1, u.1.ofTopology.2, rfl, (hv.member s).standIn β e hβ u hu, ?_⟩)
  have hstrata : ((fold (k - codim u) (coordPart n e.1), e.2), u) ∈ memberStrata (v s) β :=
    ⟨e, hβ, u, hu, rfl⟩
  have hfr : IsFrameAt (familyGraph v u.1.ofTopology.1 β)
      (fold (k - codim u) (coordPart n e.1), e.2, s)
      (WithTopology.toTopology ⊥ u.1.ofTopology.2, u.2) := by
    refine ⟨⟨(((fold (k - codim u) (coordPart n e.1), e.2, s), frameMap (codim u) u 0),
      ⟨WithTopology.toTopology ⊥ u.1.ofTopology.2, 0⟩), ⟨u, hstrata, rfl, rfl⟩, rfl, rfl⟩,
      fun d ↦ ?_⟩
    by_cases hd : (d : ℕ) < n - codim u
    · exact (dif_pos (c := (d : ℕ) < n - (u.1.ofTopology.1 : ℕ)) hd).symm ▸
        ⟨u, hstrata, rfl, (frameMap_single (codim u) u ⟨d, hd⟩).symm⟩
    · refine (dif_neg (c := (d : ℕ) < n - (u.1.ofTopology.1 : ℕ)) hd).symm ▸ ?_
      obtain ⟨hpos, hmem', hval'⟩ := ((hv.member s).mem_memberStrata_iff hk).1 hstrata
      exact (((hv.member s).frame β _ hmem' u hval'
        (by rw [coordPart_placeCoord]; exact hpos)).2 d).2 (not_lt.1 hd)
  exact hfr.mono (subset_iUnion (fun β ↦ p.1.2 u.1.ofTopology.1 β) β)

end CobordismSingularities.Excision
