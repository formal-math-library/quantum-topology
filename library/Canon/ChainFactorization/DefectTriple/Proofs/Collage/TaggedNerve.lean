/-
The symmetric monoidal ∞-category of unions of pieces with tags and its split part.
-/
import Canon.Lemmas.ChainFactorization.MarkedCubesMonoidal
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TaggedCubes

/-!
# The collage of split pieces with disks with a marked subspace

The operadic nerve of the unions of tagged pieces is a symmetric monoidal ∞-category.  The
families of split unions are kept by coCartesian lifts; forgetting the tags and including the
untagged unions are symmetric monoidal maps, the former a retraction of the latter.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.taggedNerve d n`, `taggedProj d n`: the ∞-category over `N(Fin_*)`.
* `FieldTheoryResults.DefectTriple.IsSplitFamily`: the vertices all of whose unions are split.
* `FieldTheoryResults.DefectTriple.forgetTags`, `withoutTags`: the two maps.
* `FieldTheoryResults.DefectTriple.exists_isCoCartesianEdge_isSplitFamily`: lifts keep split families.
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable (d n : ℕ)

/-- The ∞-category of operators of unions of tagged pieces. -/
abbrev taggedNerve : SSet.{1} :=
  OperadicNerve (TaggedCubes.points d n) TaggedCubes.continuous_comp

/-- Its structure map to the nerve of pointed finite sets. -/
abbrev taggedProj : taggedNerve d n ⟶ NFin.{1} :=
  OperadicNerve.proj _ _

/-- Forgetting the tags of all unions of a family. -/
def forgetTags : taggedNerve d n ⟶ markedDiskOp d n :=
  operadicNerveMap TaggedCubes.keepsDisjoint_forget TaggedCubes.continuous_forget_map

/-- Families of unions without tags. -/
def withoutTags : markedDiskOp d n ⟶ taggedNerve d n :=
  operadicNerveMap TaggedCubes.keepsDisjoint_untagged TaggedCubes.continuous_untagged_map

variable {d n}

/-- All unions of the family are split. -/
def IsSplitFamily (v : (taggedNerve d n) _⦋0⦌) : Prop :=
  ∀ i, TaggedCubes.IsSplit ((OperadicNerve.family v).2 i)

/-- The empty union is split, and a morphism out of it is unique. -/
theorem exists_empty_tagged : ∃ S₀ : TaggedCubes d n, TaggedCubes.IsSplit S₀ ∧
    IsEmpty ((TaggedCubes.points d n).obj S₀) ∧ ∀ Z, Nonempty (Unique (S₀ ⟶ Z)) := by
  refine ⟨⟨MarkedCubes.empty, Fin.elim0⟩, fun c => c.elim0, ⟨fun p => p.1.elim0⟩, fun Z => ?_⟩
  obtain ⟨u⟩ := MarkedCubes.nonempty_unique_empty_hom Z.toMarked
  exact ⟨⟨⟨⟨u.default, fun c => c.elim0⟩⟩, fun f => Subtype.ext (u.uniq f.1)⟩⟩

/-- A disjoint union of two objects indexed by booleans is a binary disjoint union. -/
theorem isBinaryDisjointUnion_of_bool {C : Type*} [Category* C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type} {M : Bool → C} {S : C}
    {inc : ∀ i, M i ⟶ S} (h : IsDisjointUnion U M S inc) :
    IsBinaryDisjointUnion U (M false) (M true) S (inc false) (inc true) := by
  obtain ⟨hi, hd, hc, he, hex⟩ := h
  refine ⟨⟨hi _, hi _⟩, hd Bool.false_ne_true, ?_, fun Z => ?_, fun Z f g hf hg hfg => ?_⟩
  · rw [← hc]
    ext x
    simp
  · let e : (∀ i, M i ⟶ Z) ≃ₜ (M false ⟶ Z) × (M true ⟶ Z) :=
      { toFun := fun p => (p false, p true)
        invFun := fun p i => Bool.rec (motive := fun i => M i ⟶ Z) p.1 p.2 i
        left_inv := fun p => funext fun i => by cases i <;> rfl
        right_inv := fun p => rfl
        continuous_toFun := (continuous_apply _).prodMk (continuous_apply _)
        continuous_invFun := continuous_pi fun i => by
          cases i
          exacts [continuous_fst, continuous_snd] }
    exact e.isEmbedding.comp (he Z)
  · obtain ⟨k, hk⟩ := hex Z (fun i => Bool.rec (motive := fun i => M i ⟶ Z) f g i)
      (fun i => by cases i <;> assumption) (fun i i' hne => by
        cases i <;> cases i' <;> first
          | exact absurd rfl hne
          | exact hfg
          | exact hfg.symm)
    exact ⟨k, hk false, hk true⟩

/-- Two tagged unions have a disjoint union, which is split when they are. -/
theorem exists_isBinaryDisjointUnion_tagged (A B : TaggedCubes d n) :
    ∃ (S : TaggedCubes d n) (inl : A ⟶ S) (inr : B ⟶ S),
      IsBinaryDisjointUnion (TaggedCubes.points d n) A B S inl inr ∧
        (TaggedCubes.IsSplit A → TaggedCubes.IsSplit B → TaggedCubes.IsSplit S) := by
  obtain ⟨S, inc, hS, -, hs⟩ :=
    TaggedCubes.exists_isDisjointUnion Bool (fun i => bif i then B else A)
  exact ⟨S, inc false, inc true, isBinaryDisjointUnion_of_bool hS,
    fun hA hB => hs fun i => by cases i <;> assumption⟩

variable (d n)

/-- Unions of tagged pieces form a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_taggedProj : IsSymmetricMonoidal (taggedProj d n) :=
  OperadicNerve.isSymmetricMonoidal_proj _ _
    (exists_empty_tagged.imp fun _ h => h.2)
    fun A B => let ⟨S, inl, inr, h, _⟩ := exists_isBinaryDisjointUnion_tagged A B
      ⟨S, inl, inr, h⟩

/-- Forgetting the tags is symmetric monoidal. -/
theorem isSymMonFunctor_forgetTags :
    IsSymMonFunctor (taggedProj d n) (markedDiskOp.proj d n) (forgetTags d n) :=
  isSymMonFunctor_operadicNerveMap _ _ fun ι _ M =>
    let ⟨S, inc, h, h', _⟩ := TaggedCubes.exists_isDisjointUnion ι M
    ⟨S, inc, h, h'⟩

/-- The inclusion of the untagged unions is symmetric monoidal. -/
theorem isSymMonFunctor_withoutTags :
    IsSymMonFunctor (markedDiskOp.proj d n) (taggedProj d n) (withoutTags d n) := by
  refine isSymMonFunctor_operadicNerveMap _ _ fun ι _ M => ?_
  let e := Finite.equivFin (Σ i, Fin (M i).card)
  let S : MarkedCubes d n :=
    ⟨Nat.card (Σ i, Fin (M i).card), fun c => (M (e.symm c).1).marked (e.symm c).2⟩
  have hS : ∀ i c, S.marked (e ⟨i, c⟩) = (M i).marked c :=
    fun i c => congrArg (fun p => (M p.1).marked p.2) (e.symm_apply_apply ⟨i, c⟩)
  exact ⟨S, MarkedCubes.inclOf (M := M) e hS,
    MarkedCubes.isDisjointUnion_inclOf (M := M) (S := S) e hS,
    TaggedCubes.isDisjointUnion_inclOf (M := fun i => (TaggedCubes.untagged d n).obj (M i))
      (S := (TaggedCubes.untagged d n).obj S) e hS fun _ _ => rfl⟩

/-- Including the untagged unions and forgetting the tags gives the families back. -/
theorem withoutTags_forgetTags : withoutTags d n ≫ forgetTags d n = 𝟙 _ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (σ.map i j ≫ ·) ?_).trans (Category.comp_id _))
  refine (TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map ?_).trans
    (TopCat.toSSet.map_id _))
  ext F
  refine Subtype.ext (funext fun k => ?_)
  show componentMap (TaggedCubes.forget d n) (componentMap (TaggedCubes.untagged d n) (F.1 k)) =
    F.1 k
  rcases F.1 k with c | ⟨l, f⟩ <;> rfl

variable {d n}

/-- Coordinatewise lifts of maps of pointed finite sets keep the split families. -/
theorem exists_isCoCartesianEdge_isSplitFamily (v : (taggedNerve d n) _⦋0⦌)
    (f : NFin.{1} _⦋1⦌) (hf : NFin.δ 1 f = (taggedProj d n).app _ v) (hv : IsSplitFamily v) :
    ∃ e : (taggedNerve d n) _⦋1⦌, (taggedNerve d n).δ 1 e = v ∧
      (taggedProj d n).app _ e = f ∧ IsCoCartesianEdge (taggedProj d n) e ∧
      IsSplitFamily ((taggedNerve d n).δ 0 e) := by
  have hf' : NFin.δ 1 f = NFin.pt (OperadicNerve.family v).1 := by
    rw [hf, ← OperadicNerve.proj_app_vertex (OperadicNerve.family v), OperadicNerve.vertex_family]
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  obtain ⟨Y, e, hY, he, hcc⟩ := OperadicNerve.exists_isCoCartesianEdge_edge
    (TaggedCubes.points d n) TaggedCubes.continuous_comp TaggedCubes.IsSplit exists_empty_tagged
    (fun A B hA hB => let ⟨S, inl, inr, h, h'⟩ := exists_isBinaryDisjointUnion_tagged A B
      ⟨S, inl, inr, h' hA hB, h⟩) (OperadicNerve.family v) hv α
  refine ⟨OperadicNerve.edge e, (OperadicNerve.δ_one_edge e).trans (OperadicNerve.vertex_family v),
    ?_, hcc, ?_⟩
  · refine (OperadicNerve.proj_app_edge e).trans ?_
    rw [he]
  · show IsSplitFamily _
    rw [OperadicNerve.δ_zero_edge]
    exact hY

end FieldTheoryResults.DefectTriple

end
