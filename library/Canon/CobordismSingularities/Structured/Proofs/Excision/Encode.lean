import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeTuple

/-!
# Bordisms with structured singularities as bordisms with fields

Over the topological simplices a tuple of bordisms with structured singularities becomes a
family of bordisms with the fields of structured configurations, naturally in everything.

## Main definitions

* `CobordismSingularities.Structured.Excision.encMembers hk p`: the members with values of a tuple.
* `CobordismSingularities.Structured.Excision.encodeFields hk p`: the family with fields.
* `CobordismSingularities.Structured.Excision.encode hk`: the map of diagrams.

## Main results

* `CobordismSingularities.Structured.Excision.fieldMembers_encodeFields`: the members of the family.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherBord
open CobordismLow

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l l' m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory}
  {X : StructuredShape n k}

/-- The members with values of a tuple of bordisms with singularities. -/
def encMembers (hk : k ≤ n) (p : X.Tuple m K l) :
    ExtSimplex l → FieldMember (configType (ofShape X)) m K :=
  withValue (D := configType (ofShape X)) (encodeTuple hk p).toFamily.member fun q ↦
    encodeValue hk p ⟨q.1, ParamFamily.mem_union_member.1 q.2⟩

/-- The member at a point has its value there. -/
theorem encMembers_value (hk : k ≤ n) (p : X.Tuple m K l) {e : Canon.Bordism.Ambient n}
    {s : ExtSimplex l} (h : (e, s) ∈ (encodeTuple hk p).toFamily.total) :
    (encMembers hk p s).value e = some (encodeValue hk p ⟨(e, s), h⟩) := by
  have h' : e ∈ ((encodeTuple hk p).toFamily.member s).union := ParamFamily.mem_union_member.2 h
  simp only [encMembers, withValue]
  rw [dif_pos h']
  rfl

/-- The members of a tuple form a family of members with fields. -/
theorem isFieldMemberFamily_encMembers (hk : k ≤ n) (p : X.Tuple m K l) :
    IsFieldMemberFamily (encMembers hk p) :=
  isFieldMemberFamily_withValue (D := configType (ofShape X)) ⟨(encodeTuple hk p).toFamily, rfl⟩
    (show Continuous (fun q : totalSet (encodeTuple hk p).toFamily.member ↦
        encodeValue hk p ⟨q.1, ParamFamily.mem_union_member.1 q.2⟩) from
      (continuous_encodeValue hk p).comp (continuous_subtype_val.subtype_mk _))
    fun _ ↦ trivial

/-- The members follow the change of parameters. -/
theorem encMembers_spatial (hk : k ≤ n) (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) :
    encMembers hk (p.spatial f) = encMembers hk p ∘ ExtSimplex.map f := by
  funext s
  have hbase : (encMembers hk (p.spatial f) s).base =
      (encMembers hk p (ExtSimplex.map f s)).base := by
    show (encodeTuple hk (p.spatial f)).toFamily.member s = _
    rw [encodeTuple_spatial, StablePBordTuple.toFamily_spatial, ParamFamily.member_pull]
    rfl
  refine FieldMember.ext hbase (funext fun e ↦ ?_)
  by_cases he : e ∈ (encMembers hk (p.spatial f) s).base.union
  · have he' : e ∈ (encMembers hk p (ExtSimplex.map f s)).base.union := hbase ▸ he
    rw [Function.comp_apply, encMembers_value hk _ (ParamFamily.mem_union_member.1 he),
      encMembers_value hk _ (ParamFamily.mem_union_member.1 he')]
    exact congrArg some (encodeValue_congr hk (p := p)
      ⟨(e, ExtSimplex.map f s), ParamFamily.mem_union_member.1 he'⟩
      ⟨(e, s), ParamFamily.mem_union_member.1 he⟩ rfl (fun _ _ _ _ β h ↦ ⟨β, h⟩)
        fun _ _ _ _ _ _ _ _ ↦ Iff.rfl).symm
  · rw [Function.comp_apply, (isFieldMemberFamily_encMembers hk _).value_eq_none s e he]
    exact ((isFieldMemberFamily_encMembers hk p).value_eq_none _ e (hbase ▸ he)).symm

/-- The family with fields of a tuple over the topological simplex. -/
def encodeFields (hk : k ≤ n) (p : X.Tuple m K a.len) :
    StructuredFamily (fieldStructure (configType (ofShape X))) m K a :=
  let G := (encodeTuple hk p).toFamily.pull (stdIncl a.len)
  have hmem : ∀ q : (toBordismFamily G).total,
      (q.1.1, stdToExt q.1.2) ∈ (encodeTuple hk p).toFamily.total := fun q ↦
    FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) q.2
  let φ : TangentField (configType (ofShape X)) (toBordismFamily G).total :=
    { value := fun q ↦ encodeValue hk p ⟨(q.1.1, stdToExt q.1.2), hmem q⟩
      continuous_value := (continuous_encodeValue hk p).comp
        (((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_stdToExt.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
      isAdmissible := fun _ ↦ trivial }
  ⟨toBordismFamily G, φ⟩

/-- The underlying family is the restriction of the tuple of manifolds. -/
theorem encodeFields_family (hk : k ≤ n) (p : X.Tuple m K a.len) :
    (encodeFields hk p).family.toOfDim = (encodeTuple hk p).toOfDim :=
  rfl

/-- The members of the family with fields are those of the tuple over the simplex. -/
theorem fieldMembers_encodeFields (hk : k ≤ n) (p : X.Tuple m K a.len) :
    fieldMembers (encodeFields hk p) = encMembers hk p ∘ stdToExt := by
  funext s
  have hbase : (fieldMembers (encodeFields hk p) s).base = (encMembers hk p (stdToExt s)).base :=
    congrFun ((encodeTuple hk p).toFamily.member_pull (stdIncl a.len)) s
  refine FieldMember.ext hbase (funext fun e ↦ ?_)
  by_cases he : (e, s) ∈ (encodeFields hk p).family.total
  · have he' : (e, stdToExt s) ∈ (encodeTuple hk p).toFamily.total :=
      FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) he
    rw [Function.comp_apply, fieldMembers_value _ he, encMembers_value hk p he']
    rfl
  · rw [Function.comp_apply, (isFieldMemberFamily_fieldMembers _).value_eq_none s e
      fun h ↦ he ((mem_fieldTuple _).1 h)]
    refine ((isFieldMemberFamily_encMembers hk p).value_eq_none (stdToExt s) e
      fun h ↦ he ?_).symm
    rw [← hbase] at h
    exact (mem_fieldTuple _).1 h

/-- Encoding commutes with the change of parameters. -/
theorem encodeFields_spatial (hk : k ≤ n) (f : a ⟶ b) (p : X.Tuple m K b.len) :
    encodeFields (a := a) hk (p.spatial f.toOrderHom) =
      (encodeFields hk p).reindex some (fun _ ↦ OrderHom.id) f := by
  refine fieldMembers_injective ?_
  rw [fieldMembers_reindex, fieldMembers_encodeFields, fieldMembers_encodeFields,
    encMembers_spatial]
  exact funext fun s ↦ congrArg (encMembers hk p) (stdToExt_map f s).symm

/-- Encoding commutes with the selection of intervals. -/
theorem encodeFields_reindex (hk : k ≤ n) (g : ∀ i : Fin n, Fin (K' i + 1) →o Fin (K i + 1))
    (p : X.Tuple m K a.len) :
    encodeFields (a := a) hk (p.reindex g) = (encodeFields hk p).reindex some g (𝟙 a) := by
  refine StructuredFamily.eq_of_value_eq (bordismFamily_toOfDim_injective ?_) fun q hq hq' ↦ ?_
  · refine (encodeFields_family hk (p.reindex g)).trans ?_
    rw [encodeTuple_reindex]
    exact (encodeTuple hk p).toOfDim_reindex g
  · refine (encodeValue_congr hk (p := p) (p' := p.reindex g) _ _ rfl
      (fun _ _ _ _ β h ↦ ⟨β, ?_⟩) fun i jj u γ ⟨z, hz, hzu⟩ e y y' ↦ ?_).symm
    · have hz := h.1
      simpa [IsOpenPullback.toBase, TopologicalSimplex.map_id] using hz
    · have hbox := hz.2
      simp only [mem_ofPred_eq, hzu] at hbox
      simp [StructuredShape.Tuple.reindex, StructuredShape.Tuple.walls, IsOpenPullback.toBase,
        TopologicalSimplex.map_id, hbox]

/-- Encoding commutes with the unions along maps of pointed sets. -/
theorem encodeFields_gamma (hk : k ≤ n) (f : Fin (m + 1) → Fin (m' + 1))
    (φ : Fin m → Option (Fin m')) (hφ : ∀ β j, φ β = some j ↔ f β.succ = j.succ)
    (p : X.Tuple m K a.len) :
    encodeFields (a := a) hk (p.gamma f) =
      (encodeFields hk p).reindex φ (fun _ ↦ OrderHom.id) (𝟙 a) := by
  refine StructuredFamily.eq_of_value_eq (bordismFamily_toOfDim_injective ?_) fun q hq hq' ↦ ?_
  · refine (encodeFields_family hk (p.gamma f)).trans ?_
    rw [encodeTuple_gamma]
    exact (encodeTuple hk p).toOfDim_gamma f φ hφ
  · refine (encodeValue_congr hk (p := p) (p' := p.gamma f) _ _ rfl
      (fun _ _ _ _ γ h ↦ ?_) fun i jj u γ ⟨z, hz, hzu⟩ e y y' ↦ ?_).symm
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 h
      obtain ⟨-, hz⟩ := mem_iUnion.1 hβ
      exact ⟨β, by simpa [IsOpenPullback.toBase, TopologicalSimplex.map_id] using hz⟩
    · obtain ⟨β₀, hf₀, hz₀⟩ := mem_iUnion₂.1 hz
      simp only [StructuredShape.Tuple.gamma, StructuredShape.Tuple.walls, mem_iUnion,
        exists_prop, IsOpenPullback.toBase] at hzu ⊢
      refine ⟨fun ⟨_, β, _, hw⟩ ↦ ⟨β, by simpa using hw⟩, fun ⟨β, hw⟩ ↦ ⟨γ, β, ?_, ?_⟩⟩
      · rw [p.eq_of_mem_walls hz₀ hw (by simpa using hzu.symm)]
        exact hf₀
      · simpa using hw

/-- The encoding at one level. -/
def encodeLevel (hk : k ≤ n) (m : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (X.bord.obj m).obj K ⟶
      (StructuredFamily.gammaSpace (fieldStructure (configType (ofShape X)))).obj (⟨m⟩, K) where
  app L := ↾fun p ↦ encodeFields (a := L.unop) hk p
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun p ↦ encodeFields_spatial hk f.unop p

/-- The encoding, natural in the intervals and in the pointed sets. -/
def encodeNat (hk : k ≤ n) :
    X.bord ⟶ HigherCat.Bridge.ofGammaSpace
      (StructuredFamily.gammaSpace (fieldStructure (configType (ofShape X)))) where
  app m :=
    { app := fun K ↦ encodeLevel hk m K
      naturality := fun _ _ g ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        encodeFields_reindex hk (fun i ↦ (g.unop i).toOrderHom) p }
  naturality _ _ f := NatTrans.ext <| funext fun _ ↦ SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun p ↦
      encodeFields_gamma hk f.hom.toFun (fun i ↦ finSuccEquiv _ (f.hom.toFun i.succ))
        (fun β j ↦ by rw [← (finSuccEquiv _).symm.injective.eq_iff, Equiv.symm_apply_apply,
          finSuccEquiv_symm_some]) p

variable (X) in
/-- **Bordisms with structured singularities as bordisms with fields.** -/
def encode (hk : k ≤ n) :
    Functor.uncurry.obj X.bord ⟶ CobordismLow.Opens.fieldBord (configType (ofShape X)) :=
  Functor.uncurry.map (encodeNat hk)

end CobordismSingularities.Structured.Excision
