import Canon.AlgebraicGeometry.IndCoh.UnitalStructure.CorrespondenceSpace
import Canon.Lemmas.ComplementaryLemmas.PlaneCorrespondence.Closed

/-!
# The powers of the line with their zero sections

The affine schemes `T_x`, the `x`-th powers of the line, are a factorization space.  For `x ⊆ x'`
the points of `T_x'` whose coordinates vanish on `x' ∖ x` are a copy of `T_x`, closed in `T_x'`.  As
a correspondence from `T_x` to `T_x'` it has the identity as its projection to `T_x`, so only closed
embeddings occur.

## Main definitions

* `ComplementaryLemmas.PlaneCorrespondence.lineSpace`, with `lineSpace_small`, `surjective_lineSpace_big`
  and `surjective_lineSpace_compSnd`.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace ComplementaryLemmas.PlaneCorrespondence

variable {P : Type u} [DecidableEq P]

/-- The projections of powers of the line compose, as long as no coordinate is lost on the way. -/
theorem op_restrict_empty_comp {B B' B'' : Finset P} (h : ∀ p ∈ B, p ∈ B'' → p ∈ B') :
    (restrict ∅ B' ∅ B'').op ≫ (restrict ∅ B ∅ B').op = (restrict ∅ B ∅ B'').op :=
  op_restrict_comp (fun _ hp _ => hp) h

instance isIso_restrict_op (B : Finset P) : IsIso (restrict ∅ B ∅ B).op := by
  rw [restrict_self]
  infer_instance

/-- For disjoint configurations the power of the line at the union is the product of the powers. -/
noncomputable def isLimitRestrictEmpty {B B' : Finset P} (h : Disjoint B B') :
    IsLimit (BinaryFan.mk (restrict ∅ B ∅ (B ∪ B')).op (restrict ∅ B' ∅ (B ∪ B')).op) :=
  Finset.union_idempotent (∅ : Finset P) ▸ isLimitRestrict (Finset.disjoint_empty_left ∅) h

variable (P) in
/-- `T_x` is the `x`-th power of the line, and the correspondence from `T_x` to `T_x'` is `T_x`,
embedded into `T_x'` by zeros. -/
noncomputable def lineSpace : UnitalCorrespondenceSpace P CommRingCat.{u}ᵒᵖ where
  obj S := .op (planes ∅ S)
  isTerminalEmpty := terminalOpOfInitial (IsInitial.ofUniqueHom (fun _ => desc isEmptyElim)
    fun _ _ => hom_ext isEmptyElim isEmptyElim)
  proj _ := (restrict _ _ _ _).op
  proj_refl _ := congrArg Quiver.Hom.op restrict_self
  proj_trans h _ := op_restrict_empty_comp fun _ hp _ => h hp
  isLimitFactor _ _ h := isLimitRestrictEmpty h
  corr {S _} _ := .op (planes ∅ S)
  small _ := (restrict _ _ _ _).op
  big _ := (restrict _ _ _ _).op
  corrId _ := Iso.refl _
  small_id _ := congrArg Quiver.Hom.op restrict_self
  big_id _ := congrArg Quiver.Hom.op restrict_self
  compFst _ _ := (restrict _ _ _ _).op
  compSnd _ _ := (restrict _ _ _ _).op
  isPullback _ _ := IsPullback.of_horiz_isIso ⟨(op_restrict_empty_comp fun _ _ hp => hp).trans
    (op_restrict_empty_comp fun _ hp _ => hp).symm⟩
  small_comp _ _ := (op_restrict_empty_comp fun _ hp _ => hp).symm
  big_comp f _ := (op_restrict_empty_comp fun _ _ hp => leOfHom f hp).symm
  compFst_id _ := congrArg Quiver.Hom.op restrict_self
  compSnd_id _ := congrArg Quiver.Hom.op restrict_self
  compFst_assoc _ _ _ := op_restrict_empty_comp fun _ hp _ => hp
  compFst_compSnd _ _ _ := (op_restrict_empty_comp fun _ _ hp => hp).trans
    (op_restrict_empty_comp fun _ hp _ => hp).symm
  compSnd_assoc f _ _ := op_restrict_empty_comp fun _ _ hp => leOfHom f hp
  corrProj _ _ _ _ _ := (restrict _ _ _ _).op
  corrProj_refl _ := congrArg Quiver.Hom.op restrict_self
  corrProj_trans _ _ _ hA _ _ _ _ _ := op_restrict_empty_comp fun _ hp _ => hA hp
  corrProj_small _ _ _ _ _ := (op_restrict_empty_comp fun _ hp _ => hp).trans
    (op_restrict_empty_comp fun _ _ hp => hp).symm
  corrProj_big _ g _ _ h := (op_restrict_empty_comp fun _ hp hp' =>
    h (Finset.mem_inter.2 ⟨hp', hp⟩)).trans
      (op_restrict_empty_comp fun _ _ hp => leOfHom g hp).symm
  corrProj_compFst _ _ _ _ _ _ _ _ _ _ := (op_restrict_empty_comp fun _ hp _ => hp).trans
    (op_restrict_empty_comp fun _ _ hp => hp).symm
  corrProj_compSnd _ _ g _ _ _ _ h _ _ := (op_restrict_empty_comp fun _ hp hp' =>
    h (Finset.mem_inter.2 ⟨hp', hp⟩)).trans
      (op_restrict_empty_comp fun _ _ hp => leOfHom g hp).symm
  isLimitCorrFactor hS hT h' := isLimitRestrictEmpty (h'.mono hS hT)

variable {S₀ S₁ S₂ : Finset P}

/-- A correspondence between powers of the line is closed in its end. -/
theorem surjective_lineSpace_big (f : S₀ ⟶ S₁) :
    Function.Surjective ((lineSpace P).big f).unop.hom :=
  surjective_restrict subset_rfl (leOfHom f)

/-- A composite of correspondences between powers of the line is closed in the second one. -/
theorem surjective_lineSpace_compSnd (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) :
    Function.Surjective ((lineSpace P).compSnd f g).unop.hom :=
  surjective_restrict subset_rfl (leOfHom f)

/-- A correspondence between powers of the line is of finite presentation over its end. -/
theorem finitePresentation_lineSpace_big (f : S₀ ⟶ S₁) :
    ((lineSpace P).big f).unop.hom.FinitePresentation :=
  finitePresentation_restrict subset_rfl (leOfHom f)

/-- A composite of correspondences is of finite presentation over the second one. -/
theorem finitePresentation_lineSpace_compSnd (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) :
    ((lineSpace P).compSnd f g).unop.hom.FinitePresentation :=
  finitePresentation_restrict subset_rfl (leOfHom f)

/-- The projection of a correspondence between powers of the line to its start is the identity. -/
theorem lineSpace_small (f : S₀ ⟶ S₁) : (lineSpace P).small f = 𝟙 _ :=
  congrArg Quiver.Hom.op restrict_self

/-- So it is flat. -/
theorem flat_lineSpace_small (f : S₀ ⟶ S₁) : ((lineSpace P).small f).unop.hom.Flat :=
  flat_restrict subset_rfl subset_rfl

end ComplementaryLemmas.PlaneCorrespondence
