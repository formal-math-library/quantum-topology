import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeWidths
import Canon.CobordismSingularities.Structured.Proofs.Excision.Encode
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeRep

/-!
# Smooth structured configurations are encoded bordisms with singularities

A tuple of bordisms with structured singularities made of the graphs of the strata of a smooth
family of configurations and of the identifications read from their walls encodes this family:
the manifolds are the same, and so are the values, for the identifications read back through the
vectors of a representative are its walls.

## Main results

* `CobordismSingularities.Structured.Excision.encSet_familyGraph`: the manifolds of the graphs.
* `CobordismSingularities.Structured.Excision.tupleWalls_decodeWall`: the walls read back.
* `CobordismSingularities.Structured.Excision.encMembers_eq`: the decoding.
* `CobordismSingularities.Structured.Excision.exists_encMembers_eq`: smooth configurations are
  encoded.
-/

open Bundle Set HigherBord Canon
open CobordismSingularities.Excision (coordPart fold placeCoord coordPart_placeCoord encSet
  mem_encSet exists_value_of_mem mem_part_of_tuple_iff)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ}

/-- Walls which are zero on the radial vector are the same at vectors that agree off the radial
component. -/
theorem IsWalls.mem_of_eq_off_radial {Y : ConfigShape n k} (hY : IsLinkData Y) {i : Fin k}
    {β : StratumRep Y i.succ} (hβ : IsWalls i β) {j : ℕ}
    (hrad : ∀ e pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) →
      ((e, (0, a)), (pt, V)) ∈ β.walls j → V = 0)
    {e : ℕ → ℝ} {o : (ℕ → ℝ) × (ℕ → ℝ)} {U U' : Canon.Bordism.Ambient n}
    (h : ((e, U), o) ∈ β.walls j) (h₁ : U'.1 = U.1)
    (h₂ : ∀ d : Fin n, (d : ℕ) ≠ i → U'.2 d = U.2 d) : ((e, U'), o) ∈ β.walls j := by
  have hj : j < (i : ℕ) + 1 := by
    by_contra hj
    rw [hβ.empty j (by omega)] at h
    exact h
  obtain ⟨r, hr, hU⟩ := (hβ.domain ⟨j, hj⟩ e U).1 ⟨o, h⟩
  have hd : U' = U + (0, U'.2 - U.2) := Prod.ext (by simp [h₁]) (by simp)
  obtain ⟨o', ho'⟩ := (hβ.domain ⟨j, hj⟩ e U').2 ⟨r, hr, hd ▸ Submodule.add_mem _ hU
    (hY.exists_mem_span hr _ fun d hd ↦ by simp [h₂ d hd.ne])⟩
  obtain ⟨hp, hV⟩ := hβ.eq_of_eq_off_radial hrad h ho' h₁.symm fun d hd ↦ (h₂ d hd).symm
  rwa [show o = o' from Prod.ext hp hV]

variable {X : StructuredShape n k} {v : ExtSimplex l → ConfigMember (ofShape X) m K}
  {q : StablePBordTuple n n m K l}

/-- **The walls read back.**  Through the vectors of a representative the identifications read
from the walls give its walls. -/
theorem tupleWalls_decodeWall (hk : k ≤ n) (hY : IsLinkData (ofShape X))
    (hX : ∀ i α, X.IsLinkFibre i α) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) {j : Fin (k + 1)} {β : Fin m} {s : TotalInf n l}
    {r : StratumRep (ofShape X) j} (hr : memberRep v j β s r) :
    tupleWalls (fun i jj ↦ decodeWall X i jj (memberRep v i.succ β)) j s r.vec = r.walls := by
  obtain ⟨hpos, hmem, hval⟩ := (memberRep_iff hk hv).1 hr
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [((hv.member _).frame β _ hmem _ hval (by rw [coordPart_placeCoord]; exact hpos) 0 r rfl
      ).2.2 rfl]
    funext j'
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨i, -, hi, -⟩
    exact Fin.succ_ne_zero i hi
  obtain ⟨hw, hrad⟩ := (hv.member _).walls β _ hmem _ hval i r rfl
  have hin : (i : ℕ) < n := i.isLt.trans_le hk
  have hvec := (linearIndependent_of_memberRep hk hv hr).2
  funext j'
  ext ⟨⟨e, u, a⟩, pt, V⟩
  let b : Fin (n - (i.succ : ℕ)) → ℝ := fun q ↦ a ⟨q + (i.succ : ℕ), by omega⟩
  have hab : ∀ d : Fin n, (d : ℕ) ≠ i → ((d : ℕ) < i → a d = 0) →
      highBox (i.succ : ℕ) b d = a d := fun d hd hlow ↦ by
    unfold highBox
    split_ifs with h
    · exact congrArg a (Fin.ext (Nat.sub_add_cancel h))
    · exact (hlow (by rw [Fin.val_succ] at h; omega)).symm
  have hcomb := boxComb_eq_frameComb (c := (i.succ : ℕ)) (v := r.vec) hvec a
  constructor
  · rintro ⟨i', jj, hi, rfl, hlow, hmw⟩
    obtain rfl : i' = i := Fin.succ_injective _ hi
    obtain ⟨b', hb', pt', V', hw', he⟩ :=
      ((isWallData_memberRep hk (hX i') hv hq jj).mem_decodeWall_iff hr).1 hmw
    dsimp only at hb' he hw' hlow
    obtain rfl : b' = b :=
      (isWallData_memberRep hk (hX i') hv hq jj).injective_frameComb hr (hb'.trans hcomb)
    have hp : pt = pt' := add_left_cancel (congrArg Prod.fst he :)
    have hV : V = V' := add_left_cancel (congrArg Prod.snd he :)
    subst hp hV
    exact hw.mem_of_eq_off_radial hY (hrad jj) hw' rfl fun d hd ↦
      (hab d hd fun hlt ↦ hlow d (by rw [Fin.val_succ]; omega)).symm
  · intro h
    have hj : j' < (i : ℕ) + 1 := by
      by_contra hj
      rw [hw.empty j' (by omega)] at h
      exact h
    obtain ⟨r', hr', hU⟩ := (hw.domain ⟨j', hj⟩ e (u, a)).1 ⟨_, h⟩
    have hlow : ∀ d : Fin n, (d : ℕ) < i → a d = 0 := fun d hd ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hU
      rw [show a d = (∑ q, c q • r'.vec q).2 d from congrFun (congrArg Prod.snd hc.symm) d]
      simp [Prod.snd_sum, Finset.sum_apply, hY.vec_snd_eq_zero hr' _ hd]
    refine ⟨i, ⟨j', hj⟩, rfl, rfl, fun d hd ↦ hlow d (by rw [Fin.val_succ] at hd; omega), ?_⟩
    refine ⟨r, hr, b, hcomb.symm, pt, V, ?_, rfl⟩
    exact hw.mem_of_eq_off_radial hY (hrad j') h rfl fun d hd ↦ hab d hd fun hlt ↦ hlow d hlt

/-- The manifolds of the graphs of a family are those of the family. -/
theorem encSet_familyGraph (hk : k ≤ n) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) (β : Fin m) :
    encSet (fun j ↦ familyGraph v j β) = q.1.2 β := by
  ext x
  have hpart : (x.1, x.2.1) ∈ (v x.2.2).base.part β ↔ x ∈ q.1.2 β := mem_part_of_tuple_iff hq
  rw [mem_encSet, ← hpart]
  constructor
  · rintro ⟨j, hj, z, ⟨r, hr, -⟩, hzx⟩
    rw [hzx] at hr
    obtain ⟨-, hmem, hval⟩ := (memberRep_iff hk hv).1 hr
    refine ((hv.member _).invariant β _ hmem _ hval x.1 hj ?_).1
    show fold (k - (j : ℕ)) (coordPart n x.1) =
      fold (k - (j : ℕ)) (coordPart n (placeCoord n j _))
    funext p
    simp only [coordPart_placeCoord, fold]
    split_ifs <;> simp
  · intro hx
    obtain ⟨u, hu⟩ := exists_value_of_mem hv.fieldFamily hx
    obtain ⟨j, r, rfl⟩ := exists_mkValue u
    exact ⟨j, (hv.member _).standIn β _ hx _ hu,
      (((fold (k - (j : ℕ)) (coordPart n x.1), x.2), frameComb (j : ℕ) r.vec 0),
        ⟨r.frame.proj, _⟩),
      ⟨r, ⟨_, hx, _, hu, rfl⟩, 0, rfl, rfl⟩, rfl⟩

/-- **Decoding.**  A tuple made of the graphs of a smooth family of configurations and of the
identifications read from its walls encodes the family. -/
theorem encMembers_eq (hk : k ≤ n) (hY : IsLinkData (ofShape X))
    (hX : ∀ i α, X.IsLinkFibre i α) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) (p : X.Tuple m K l)
    (hI : p.intervals = q.1.1) (hG : ∀ j β, p.strata j β = familyGraph v j β)
    (hW : ∀ i jj β, p.walls i jj β = decodeWall X i jj (memberRep v i.succ β)) :
    encMembers hk p = v := by
  have hT : encodeTuple hk p = q := by
    refine Subtype.ext (Prod.ext hI (funext fun β ↦ ?_))
    show encSet (fun j ↦ p.strata j β) = q.1.2 β
    simp only [hG]
    exact encSet_familyGraph hk hv hq β
  funext s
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
  obtain ⟨j, r, rfl⟩ := exists_mkValue u
  have hmem : (e, s) ∈ (encodeTuple hk p).toFamily.total :=
    ParamFamily.mem_union_member.1 (show e ∈ (encMembers hk p s).base.union by rwa [hbase])
  rw [encMembers_value hk p hmem, hu]
  have hr : memberRep v j β (fold (k - (j : ℕ)) (coordPart n e.1), e.2, s) r :=
    ⟨e, hβ, _, hu, rfl⟩
  have hz : ∀ a : Fin (n - (j : ℕ)) → ℝ,
      (((fold (k - (j : ℕ)) (coordPart n e.1), e.2, s), frameComb (j : ℕ) r.vec a),
        (⟨r.frame.proj, ∑ d, a d • r.frame.basis d⟩ : (X.bundle j).Total)) ∈ p.strata j β :=
    fun a ↦ (hG j β).symm ▸ ⟨r, hr, a, rfl, rfl⟩
  refine congrArg some (encodeValue_eq hk p _ ⟨j, r.frame, r.vec,
    (hv.member s).standIn β e hβ _ hu, ⟨⟨_, mem_iUnion.2 ⟨β, hz 0⟩, rfl, rfl⟩, fun d ↦ ?_⟩,
    congrArg (mkValue j) (Rep.ext rfl rfl ?_)⟩)
  · split_ifs with hd
    · exact mem_iUnion.2 ⟨β, by simpa [frameComb, Pi.single_apply] using hz (Pi.single ⟨d, hd⟩ 1)⟩
    · exact (linearIndependent_of_memberRep hk hv hr).2 d (not_lt.1 hd)
  · show r.walls = tupleWalls (fun i jj ↦ ⋃ γ, p.walls i jj γ) j
      (fold (k - (j : ℕ)) (coordPart n e.1), e.2, s) r.vec
    refine Eq.symm ((tupleWalls_iUnion_eq p (hz 0) r.vec).trans ?_)
    simp only [hW]
    exact tupleWalls_decodeWall hk hY hX hv hq hr

/-- **Smooth configurations are encoded.**  A family of configurations with the manifolds of a
smooth tuple is the encoding of a tuple of bordisms with structured singularities. -/
theorem exists_encMembers_eq (hk : k ≤ n) (hY : IsLinkData (ofShape X))
    (hX : ∀ i α, X.IsLinkFibre i α) (hB : ∀ i, X.IsLinkBundle i) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) :
    ∃ p : X.Tuple m K l, encMembers hk p = v := by
  let p : X.Tuple m K l :=
    ⟨(q.1.1, familyGraph v, fun i j β ↦ decodeWall X i j (memberRep v i.succ β)),
      fun j ↦ isBundleStratum_familyGraph hk hv hq j,
      fun j β z hz c hc ↦ familyGraph_support hk hv hq j β hz hc,
      fun i j β ↦ isWallMap_memberRep hk (hX i) hv hq j β,
      fun i j β ↦ exists_width_familyGraph hk (hX i) hv hq j β,
      fun i i' j β ↦ exists_width_familyWalls hk hX hB hv hq i i' j β, hk, hX, hB⟩
  exact ⟨p, encMembers_eq hk hY hX hv hq p rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl⟩

end CobordismSingularities.Structured.Excision
