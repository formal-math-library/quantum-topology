import Canon.CobordismLow.Structured.Proofs.Continuous.ClassesLift
import Canon.CobordismLow.Structured.Proofs.Continuous.Model
import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# The continuous model of structured bordisms

Tuples of structured bordisms restrict to topological simplices as families of bordisms with
fields of classes of frames and vectors, naturally in the labels, the intervals and the
parameters, and this restriction is a weak equivalence at every index.

## Main definitions

* `CobordismLow.strToFields`: the restriction of a tuple.
* `CobordismLow.strToFieldBord`: the restriction, as a map of diagrams.

## Main results

* `CobordismLow.classAt_eq_of_isRepAt`
* `CobordismLow.isWeakEquivalence_strToFieldBord`
-/

open CategoryTheory Simplicial Opposite Set Bundle Canon Canon.Bordism HigherBord

namespace CobordismLow

variable {n m m' l : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- Any representative at a point gives the class there. -/
theorem classAt_eq_of_isRepAt {p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k l}
    (q : p.forget.toFamily.total)
    {x : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n)} (h : IsRepAt p q.1 x) :
    classAt p q = Quotient.mk _ x := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
  obtain ⟨r, σ, -, hG, hM⟩ := exists_strSimplex p β
  obtain ⟨y, hy⟩ := exists_strPoint p hM hβ
  obtain ⟨u, v⟩ := x
  obtain ⟨b, rfl, rfl⟩ := exists_basis_of_isRepAt hG hy h
  exact classAt_eq hG hy b

/-- Tuples whose graphs over corresponding points lie in each other's have the same classes
there. -/
theorem classAt_congr {p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k l} {l' : ℕ}
    {p' : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m' k' l'}
    (q : p.forget.toFamily.total) (q' : p'.forget.toFamily.total)
    (h : ∀ (w : Canon.Bordism.Ambient n) (z : TotalSpace (EuclideanSpace ℝ (Fin n)) E) (β : Fin m'),
      ((FramedTuple.pointInf q'.1, w), z) ∈ p'.1.2 β →
        ∃ γ, ((FramedTuple.pointInf q.1, w), z) ∈ p.1.2 γ) :
    classAt p q = classAt p' q' := by
  obtain ⟨x, β', hx⟩ : ∃ x, IsRepAt p' q'.1 x := exists_isRepAt p' q'.2
  rw [classAt_eq_of_isRepAt q' ⟨β', hx⟩]
  obtain ⟨γ, hγ⟩ := h _ _ _ (hx 0)
  refine classAt_eq_of_isRepAt q ⟨γ, fun c ↦ ?_⟩
  obtain ⟨γ', hγ'⟩ := h _ _ _ (hx c)
  obtain rfl : γ' = γ := by
    by_contra hne
    exact Set.disjoint_left.1 (p.2.2 hne) ⟨_, hγ', rfl⟩ ⟨_, hγ, rfl⟩
  exact hγ'

/-- The restriction of a tuple of structured bordisms to the topological simplex. -/
noncomputable def strToFields (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k a.len) :
    StructuredFamily (fieldStructure (structureClassType n (OrthonormalFrameB n E))) m k a :=
  let G := p.forget.toFamily.pull (stdIncl a.len)
  have hmem : ∀ q : (toBordismFamily G).total,
      (q.1.1, stdToExt q.1.2) ∈ p.forget.toFamily.total := fun q ↦
    FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) q.2
  let φ : TangentField (structureClassType n (OrthonormalFrameB n E)) (toBordismFamily G).total :=
    { value := fun q ↦ classAt p ⟨(q.1.1, stdToExt q.1.2), hmem q⟩
      continuous_value := (continuous_classAt p).comp
        (((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_stdToExt.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
      isAdmissible := fun q ↦ by
        show (structureClassType n (OrthonormalFrameB n E)).IsAdmissible
          (paramTangent G.total q.1) _
        rw [p.forget.toFamily.paramTangent_total_pull (stdIncl a.len) q.1]
        exact isAdmissible_classAt p ⟨_, hmem q⟩ }
  ⟨toBordismFamily G, φ⟩

/-- The underlying family of the restriction is the restriction of the underlying tuple. -/
theorem strToFields_family (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k a.len) :
    (strToFields p).family.toOfDim = p.forget.toOfDim :=
  rfl

/-- The members of the restriction are those of the tuple over the simplex. -/
theorem fieldMembers_strToFields (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k a.len) :
    fieldMembers (strToFields p) = strMembers p ∘ stdToExt := by
  funext s
  have hbase : (fieldMembers (strToFields p) s).base = (strMembers p (stdToExt s)).base :=
    congrFun (p.forget.toFamily.member_pull (stdIncl a.len)) s
  refine FieldMember.ext hbase (funext fun e ↦ ?_)
  by_cases he : (e, s) ∈ (strToFields p).family.total
  · have he' : (e, stdToExt s) ∈ p.forget.toFamily.total :=
      FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) he
    rw [Function.comp_apply, fieldMembers_value _ he, strMembers_value p he']
    rfl
  · rw [Function.comp_apply, (isFieldMemberFamily_fieldMembers _).value_eq_none s e
      fun h ↦ he ((mem_fieldTuple _).1 h)]
    refine ((isFieldMemberFamily_strMembers p).value_eq_none (stdToExt s) e fun h ↦ he ?_).symm
    rw [← hbase] at h
    exact (mem_fieldTuple _).1 h

/-- The members with classes of a tuple follow the change of parameters. -/
theorem strMembers_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k l) :
    strMembers (p.spatial f) = strMembers p ∘ ExtSimplex.map f := by
  funext s
  have hbase : (strMembers (p.spatial f) s).base = (strMembers p (ExtSimplex.map f s)).base := by
    show (StableStrTuple.forget (p.spatial f)).toFamily.member s = _
    rw [StableStrTuple.forget_spatial, StablePBordTuple.toFamily_spatial, ParamFamily.member_pull]
    rfl
  refine FieldMember.ext hbase (funext fun e ↦ ?_)
  by_cases he : e ∈ (strMembers (p.spatial f) s).base.union
  · have he' : e ∈ (strMembers p (ExtSimplex.map f s)).base.union := hbase ▸ he
    rw [Function.comp_apply, strMembers_value _ (ParamFamily.mem_union_member.1 he),
      strMembers_value _ (ParamFamily.mem_union_member.1 he')]
    exact congrArg some (classAt_congr (p := p)
      ⟨(e, ExtSimplex.map f s), ParamFamily.mem_union_member.1 he'⟩
      ⟨(e, s), ParamFamily.mem_union_member.1 he⟩ fun _ _ β h ↦ ⟨β, h⟩).symm
  · rw [Function.comp_apply, (isFieldMemberFamily_strMembers _).value_eq_none s e he]
    exact ((isFieldMemberFamily_strMembers p).value_eq_none _ e (hbase ▸ he)).symm

/-- Restriction commutes with the change of parameters. -/
theorem strToFields_spatial (f : a ⟶ b)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k b.len) :
    strToFields (a := a) (p.spatial f.toOrderHom) =
      (strToFields p).reindex some (fun _ ↦ OrderHom.id) f := by
  refine fieldMembers_injective ?_
  rw [fieldMembers_reindex, fieldMembers_strToFields, fieldMembers_strToFields, strMembers_spatial]
  exact funext fun s ↦ congrArg (strMembers p) (stdToExt_map f s).symm

/-- Restriction commutes with the selection of intervals. -/
theorem strToFields_reindex (g : ∀ i : Fin n, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k a.len) :
    strToFields (a := a) (p.reindex g) = (strToFields p).reindex some g (𝟙 a) := by
  refine StructuredFamily.eq_of_value_eq (bordismFamily_toOfDim_injective ?_) fun q hq hq' ↦ ?_
  · refine (strToFields_family (p.reindex g)).trans ?_
    rw [StableStrTuple.forget_reindex]
    exact p.forget.toOfDim_reindex g
  · refine (classAt_congr (p := p) (p' := p.reindex g) _ _ fun _ _ β h ↦ ⟨β, ?_⟩).symm
    have hz := h.1
    simpa [IsOpenPullback.toBase, TopologicalSimplex.map_id] using hz

/-- Restriction commutes with the unions along maps of pointed sets. -/
theorem strToFields_gamma (f : Fin (m + 1) → Fin (m' + 1))
    (φ : Fin m → Option (Fin m')) (hφ : ∀ β j, φ β = some j ↔ f β.succ = j.succ)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k a.len) :
    strToFields (a := a) (p.gamma f) =
      (strToFields p).reindex φ (fun _ ↦ OrderHom.id) (𝟙 a) := by
  refine StructuredFamily.eq_of_value_eq (bordismFamily_toOfDim_injective ?_) fun q hq hq' ↦ ?_
  · refine (strToFields_family (p.gamma f)).trans ?_
    rw [StableStrTuple.forget_gamma]
    exact p.forget.toOfDim_gamma f φ hφ
  · refine (classAt_congr (p := p) (p' := p.gamma f) _ _ fun _ _ j h ↦ ?_).symm
    obtain ⟨β, hβ⟩ := mem_iUnion.1 h
    obtain ⟨-, hz⟩ := mem_iUnion.1 hβ
    exact ⟨β, by simpa [IsOpenPullback.toBase, TopologicalSimplex.map_id] using hz⟩

variable (E) in
/-- The restriction to topological simplices at a level. -/
noncomputable def strRestrict (m : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).obj K ⟶
      (StructuredFamily.gammaSpace (fieldStructure (structureClassType n
        (OrthonormalFrameB n E)))).obj (⟨m⟩, K) where
  app L := ↾fun p ↦ strToFields (a := L.unop) p
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun p ↦ strToFields_spatial f.unop p

variable (E) in
/-- Restriction to topological simplices, natural in the intervals and in the pointed sets. -/
noncomputable def strComparison :
    PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ HigherCat.Bridge.ofGammaSpace
      (StructuredFamily.gammaSpace
        (fieldStructure (structureClassType n (OrthonormalFrameB n E)))) where
  app m :=
    { app := fun K ↦ strRestrict E m K
      naturality := fun _ _ g ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        strToFields_reindex (fun i ↦ (g.unop i).toOrderHom) p }
  naturality _ _ f := NatTrans.ext <| funext fun _ ↦ SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun p ↦
      strToFields_gamma f.hom.toFun (fun i ↦ finSuccEquiv _ (f.hom.toFun i.succ))
        (fun β j ↦ by rw [← (finSuccEquiv _).symm.injective.eq_iff, Equiv.symm_apply_apply,
          finSuccEquiv_symm_some]) p

variable (E) in
/-- Structured bordisms map to the continuous bordisms with fields of classes of frames. -/
noncomputable def strToFieldBord :
    Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶
      Opens.fieldBord (structureClassType n (OrthonormalFrameB n E)) :=
  Functor.uncurry.map (strComparison E)

/-- The restriction to topological simplices is a weak equivalence at every level. -/
theorem isWeakEquivalence_strRestrict (m : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (strRestrict E m K) := by
  let F := fieldModel (structureClassType n (OrthonormalFrameB n E)) m fun i ↦ (K.unop i).len
  let e : ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).obj K ⟶ F.smooth :=
    { app := fun _ ↦ ↾fun p ↦
        ⟨strMembers p, isFieldMemberFamily_strMembers p, p.forget, rfl⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        Subtype.ext (strMembers_spatial f.unop.toOrderHom p) }
  have : ∀ L, IsIso (e.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun _ _ h ↦ strMembers_injective (congrArg Subtype.val h),
      fun ⟨_, hv, _, hT⟩ ↦ (exists_strMembers_eq hv hT).imp fun _ h ↦ Subtype.ext h⟩
  have := NatIso.isIso_of_isIso_app e
  have := isIso_fieldContHom (D := structureClassType n (OrthonormalFrameB n E)) (m := m) K
  have h := (Canon.IsWeakEquivalence.of_isIso e).comp F.isWeakEquivalence_restrict
  rw [show e ≫ F.restrict =
      strRestrict E m K ≫ fieldContHom (structureClassType n (OrthonormalFrameB n E)) K from
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      Subtype.ext (fieldMembers_strToFields p).symm] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1 h

/-- Structured bordisms map to the continuous ones by weak equivalences. -/
theorem isWeakEquivalence_strToFieldBord
    (d : HigherCat.SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((strToFieldBord E).app d) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_strRestrict d.1 d.2)

end CobordismLow
