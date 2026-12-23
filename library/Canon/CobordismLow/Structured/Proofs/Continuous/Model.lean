import Canon.CobordismLow.Structured.Proofs.Continuous.Smoothing

/-!
# Smooth families of bordisms with fields model continuous ones

Members with fields of one kind form a model of families.  Its continuous families are the
simplices of the space of bordisms with such fields over topological simplices, so a family of
simplicial sets of smooth such families maps to that space by weak equivalences.

## Main definitions

* `CobordismLow.fieldModel`: the model.
* `CobordismLow.toBordismFamily`: a tuple over a topological simplex as a family of bordisms.
* `CobordismLow.fieldContHom`: bordisms with fields as its continuous families, an isomorphism.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherBord

namespace CobordismLow

variable {n : ℕ} {D : FieldType n} {m : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory}

variable (D m k) in
/-- The model of families formed by members with fields of a kind: the smooth families are those
whose members come from tuples of disjoint bordisms. -/
noncomputable def fieldModel : FamilyModel where
  Member := FieldMember D m k
  IsFamily v := IsFieldMemberFamily v
  isFamily_comp hv φ := hv.comp φ
  isFamily_glue C hC hcov hv := IsFieldMemberFamily.of_closedCover C hC hcov hv
  IsSmooth {l} v :=
    IsFieldMemberFamily v ∧ ∃ p : StablePBordTuple n n m k l, p.toFamily.member = fun s ↦ (v s).base
  isFamily_of_isSmooth hv := hv.1
  isSmooth_comp := fun ⟨hv, p, hp⟩ f ↦
    ⟨hv.comp ⟨_, ExtSimplex.continuous_map f⟩, p.spatial f, by
      rw [StablePBordTuple.toFamily_spatial, ParamFamily.member_pull, hp]
      rfl⟩
  IsRoomy v := IsRoomyFamily fun s ↦ (v s).base
  isRoomy_comp hv φ := hv.comp φ
  isRoomy_glue C hC hcov hv := IsRoomyFamily.of_closedCover C hC hcov hv
  shrink := FieldMember.shrink
  shrink_zero μ := FieldMember.ext (FamilyMember.shrink_zero μ.base) rfl
  isFamily_shrink hv θ := hv.shrink θ
  isSmooth_shrink := fun ⟨hv, p, hp⟩ c ↦
    ⟨hv.shrink (FamilyModel.affineMap c), by
      obtain ⟨q, hq⟩ := p.exists_shrink c
      refine ⟨q, hq.trans (funext fun s ↦ ?_)⟩
      show (p.toFamily.member s).shrink _ = _
      rw [congrFun hp s]
      rfl⟩
  isRoomy_shrink_one hv := hv.isMemberFamily.isRoomyFamily_shrink_one
  isRoomy_shrink hv hr θ := hv.isMemberFamily.isRoomyFamily_shrink hr θ
  exists_smoothing {_ v} F hv hr hF := by
    obtain ⟨W, hW, h0, hs1, hr1, hF'⟩ :=
      exists_fieldSmoothing F v hv hr fun j hj l' f hf ↦ (hF j hj l' f hf).2
    exact ⟨W, hW, h0, ⟨hW.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, hs1⟩, hr1, hF'⟩

/-- The underlying tuple of a family of bordisms with a field. -/
noncomputable abbrev fieldTuple (σ : StructuredFamily (fieldStructure D) m k a) :
    ParamFamily n n m k (TopologicalSimplex a.len) :=
  ParamFamily.topologicalEquiv.symm σ.family.toOfDim

/-- The points of a member of a family of bordisms with a field. -/
theorem mem_fieldTuple (σ : StructuredFamily (fieldStructure D) m k a)
    {e : Canon.Bordism.Ambient n} {s : TopologicalSimplex a.len} :
    e ∈ ((fieldTuple σ).member s).union ↔ (e, s) ∈ σ.family.total :=
  ParamFamily.mem_union_member

/-- The members of a family of bordisms with a field. -/
noncomputable def fieldMembers (σ : StructuredFamily (fieldStructure D) m k a) :
    TopologicalSimplex a.len → FieldMember D m k :=
  withValue (fieldTuple σ).member fun p ↦
    (σ.str : TangentField D σ.family.total).value ⟨p.1, (mem_fieldTuple σ).1 p.2⟩

/-- The value of a member of a family of bordisms with a field at a point. -/
theorem fieldMembers_value (σ : StructuredFamily (fieldStructure D) m k a)
    {e : Canon.Bordism.Ambient n} {s : TopologicalSimplex a.len} (h : (e, s) ∈ σ.family.total) :
    (fieldMembers σ s).value e =
      some ((σ.str : TangentField D σ.family.total).value ⟨(e, s), h⟩) :=
  dif_pos ((mem_fieldTuple σ).2 h)

/-- The members of a family of bordisms with a field form a family. -/
theorem isFieldMemberFamily_fieldMembers (σ : StructuredFamily (fieldStructure D) m k a) :
    IsFieldMemberFamily (fieldMembers σ) := by
  refine isFieldMemberFamily_withValue ⟨_, rfl⟩
    ((σ.str : TangentField D σ.family.total).continuous_value.comp
      (continuous_subtype_val.subtype_mk _)) fun p ↦ ?_
  rw [← (fieldTuple σ).paramTangent_total_eq_span]
  exact (σ.str : TangentField D σ.family.total).isAdmissible
    ⟨p.1, (mem_fieldTuple σ).1 p.2⟩

/-- Families of bordisms with fields are determined by their members. -/
theorem fieldMembers_injective :
    Function.Injective (fieldMembers (D := D) (m := m) (k := k) (a := a)) := fun σ τ h ↦ by
  have hbase : fieldTuple σ = fieldTuple τ := ParamFamily.member_injective
    (congrArg (fun v ↦ fun s ↦ FieldMember.base (v s)) h :)
  have hfam : σ.family = τ.family :=
    bordismFamily_toOfDim_injective (ParamFamily.topologicalEquiv.symm.injective hbase)
  refine StructuredFamily.eq_of_value_eq hfam fun p hp hp' ↦ Option.some_injective _ ?_
  rw [← fieldMembers_value σ hp, ← fieldMembers_value τ hp', h]

/-- A tuple over a topological simplex, as a family of bordisms. -/
noncomputable def toBordismFamily (G : ParamFamily n n m k (TopologicalSimplex a.len)) :
    BordismFamily n m k a.len where
  intervals := G.grid.toIntervalGrid
  part := G.part
  isBordismFamily β :=
    let h := (ParamFamily.topologicalEquiv G).isBordismFamily β
    { mem_box := h.mem_box
      exists_chart := h.exists_chart
      isClosed := h.isClosed
      proper := h.proper
      bounded := h.bounded
      submersive := h.submersive }
  disjoint := G.disjoint

/-- A family of members with fields over a topological simplex comes from a family of bordisms
with a field. -/
theorem exists_fieldMembers_eq {v : TopologicalSimplex a.len → FieldMember D m k}
    (hv : IsFieldMemberFamily v) :
    ∃ σ : StructuredFamily (fieldStructure D) m k a, fieldMembers σ = v := by
  obtain ⟨⟨G, hG⟩, hnone, w, hw, hwv⟩ := hv
  let τ : BordismFamily n m k a.len := toBordismFamily G
  have hmem : ∀ p : τ.total, p.1.1 ∈ (v p.1.2).base.union := fun p ↦ by
    rw [← congrFun hG p.1.2]
    exact ParamFamily.mem_union_member.2 p.2
  let φ : TangentField D τ.total :=
    { value := fun p ↦ w ⟨p.1, hmem p⟩
      continuous_value := hw.comp (continuous_subtype_val.subtype_mk _)
      isAdmissible := fun p ↦ by
        show D.IsAdmissible (paramTangent G.total p.1) _
        rw [G.paramTangent_total_eq_span, congrFun hG p.1.2]
        exact (hwv ⟨p.1, hmem p⟩).2 }
  refine ⟨⟨τ, φ⟩, funext fun s ↦ FieldMember.ext (congrFun hG s) (funext fun e ↦ ?_)⟩
  by_cases he : (e, s) ∈ τ.total
  · rw [fieldMembers_value _ he, (hwv ⟨(e, s), hmem ⟨_, he⟩⟩).1]
  · refine (dif_neg fun h ↦ he (ParamFamily.mem_union_member.1 h)).trans (hnone s e fun h ↦ ?_).symm
    rw [← congrFun hG s] at h
    exact he (ParamFamily.mem_union_member.1 h)

/-- A change of parameters composes the members with it. -/
theorem fieldMembers_reindex (σ : StructuredFamily (fieldStructure D) m k b) (f : a ⟶ b) :
    fieldMembers (σ.reindex some (fun _ ↦ OrderHom.id) f) =
      fieldMembers σ ∘ TopologicalSimplex.map f := by
  have hbase : fieldTuple (σ.reindex some (fun _ ↦ OrderHom.id) f) =
      (fieldTuple σ).pull (TopologicalSimplex.map f) := by
    refine ParamFamily.topologicalEquiv.injective ?_
    rw [ParamFamily.topologicalEquiv_pull, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact BordismFamilyOfDim.ext rfl rfl
  funext s
  have hs : ((fieldMembers (σ.reindex some (fun _ ↦ OrderHom.id) f) s).base) =
      (fieldMembers σ (TopologicalSimplex.map f s)).base := by
    show (fieldTuple _).member s = _
    rw [hbase, ParamFamily.member_pull]
    rfl
  refine FieldMember.ext hs (funext fun e ↦ ?_)
  by_cases he : (e, s) ∈ (σ.reindex some (fun _ ↦ OrderHom.id) f).family.total
  · have he' : (e, TopologicalSimplex.map f s) ∈ σ.family.total :=
      (σ.family.isOpenPullback_reindex some (fun _ ↦ OrderHom.id) f (e, s) he).1
    rw [Function.comp_apply, fieldMembers_value _ he, fieldMembers_value _ he']
    rfl
  · have he' : (e, TopologicalSimplex.map f s) ∉ σ.family.total := fun h ↦ he <| by
      rw [← mem_fieldTuple, show (fieldTuple (σ.reindex some (fun _ ↦ OrderHom.id) f)).member s =
        (fieldTuple σ).member (TopologicalSimplex.map f s) from hs]
      exact (mem_fieldTuple σ).2 h
    simp only [Function.comp_apply, fieldMembers, withValue]
    rw [dif_neg fun h ↦ he' ((mem_fieldTuple σ).1 h), dif_neg fun h ↦ he ((mem_fieldTuple _).1 h)]

variable (D) in
/-- The simplices of the space of bordisms with fields at a level are the continuous families of
the model. -/
noncomputable def fieldContHom (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (StructuredFamily.gammaSpace (fieldStructure D)).obj (⟨m⟩, K) ⟶
      (fieldModel D m fun i ↦ (K.unop i).len).cont where
  app _ := ↾fun σ ↦ ⟨fieldMembers σ, isFieldMemberFamily_fieldMembers σ⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (fieldMembers_reindex σ f.unop)

/-- The map to the continuous families of the model is an isomorphism. -/
theorem isIso_fieldContHom (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsIso (fieldContHom D (m := m) K) := by
  have : ∀ L, IsIso ((fieldContHom D (m := m) K).app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun _ _ h ↦ fieldMembers_injective (congrArg Subtype.val h),
      fun ⟨_, hv⟩ ↦ (exists_fieldMembers_eq hv).imp fun _ h ↦ Subtype.ext h⟩
  exact NatIso.isIso_of_isIso_app _

end CobordismLow
