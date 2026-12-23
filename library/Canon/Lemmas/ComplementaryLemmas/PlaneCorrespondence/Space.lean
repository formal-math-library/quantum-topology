import Canon.AlgebraicGeometry.IndCoh.UnitalStructure.CorrespondenceSpace
import Canon.Lemmas.ComplementaryLemmas.PlaneCorrespondence.Rings

/-!
# The powers of the plane with their correspondences

The affine schemes `T_x`, the `x`-th powers of the plane, are a factorization space.  For `x ⊆ x'`
the points of `T_x'` whose second coordinates vanish on `x' ∖ x` are a correspondence from `T_x` to
`T_x'`: its projection to `T_x` forgets the new first coordinates, and it is closed in `T_x'`.

## Main definitions

* `ComplementaryLemmas.PlaneCorrespondence.planeSpace`, with `flat_small` and `flat_compFst`.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace ComplementaryLemmas.PlaneCorrespondence

variable {P : Type u} [DecidableEq P]

/-- The projections compose, as long as no coordinate is lost on the way. -/
theorem op_restrict_comp {A B A' B' A'' B'' : Finset P} (h : ∀ p ∈ A, p ∈ A'' → p ∈ A')
    (h' : ∀ p ∈ B, p ∈ B'' → p ∈ B') :
    (restrict A' B' A'' B'').op ≫ (restrict A B A' B').op = (restrict A B A'' B'').op :=
  congrArg Quiver.Hom.op (restrict_comp h h')

variable (P) in
/-- `T_x` is the `x`-th power of the plane, and the correspondence from `T_x` to `T_x'` consists of
the points of `T_x'` whose second coordinates vanish outside `x`. -/
noncomputable def planeSpace : UnitalCorrespondenceSpace P CommRingCat.{u}ᵒᵖ where
  obj S := .op (planes S S)
  isTerminalEmpty := terminalOpOfInitial (IsInitial.ofUniqueHom (fun _ => desc isEmptyElim)
    fun _ _ => hom_ext isEmptyElim isEmptyElim)
  proj _ := (restrict _ _ _ _).op
  proj_refl _ := congrArg Quiver.Hom.op restrict_self
  proj_trans h _ := op_restrict_comp (fun _ hp _ => h hp) fun _ hp _ => h hp
  isLimitFactor _ _ h := isLimitRestrict h h
  corr {S S'} _ := .op (planes S' S)
  small _ := (restrict _ _ _ _).op
  big _ := (restrict _ _ _ _).op
  corrId _ := Iso.refl _
  small_id _ := congrArg Quiver.Hom.op restrict_self
  big_id _ := congrArg Quiver.Hom.op restrict_self
  compFst _ _ := (restrict _ _ _ _).op
  compSnd _ _ := (restrict _ _ _ _).op
  isPullback _ g := (isPushout_restrict _ (leOfHom g)).op.flip
  small_comp f _ := (op_restrict_comp (fun _ hp _ => leOfHom f hp) fun _ hp _ => hp).symm
  big_comp f _ := (op_restrict_comp (fun _ hp _ => hp) fun _ _ hp => leOfHom f hp).symm
  compFst_id _ := congrArg Quiver.Hom.op restrict_self
  compSnd_id _ := congrArg Quiver.Hom.op restrict_self
  compFst_assoc _ g _ := op_restrict_comp (fun _ hp _ => leOfHom g hp) fun _ hp _ => hp
  compFst_compSnd _ _ _ := (op_restrict_comp (fun _ hp _ => hp) fun _ _ hp => hp).trans
    (op_restrict_comp (fun _ _ hp => hp) fun _ hp _ => hp).symm
  compSnd_assoc f _ _ := op_restrict_comp (fun _ hp _ => hp) fun _ _ hp => leOfHom f hp
  corrProj _ _ _ _ _ := (restrict _ _ _ _).op
  corrProj_refl _ := congrArg Quiver.Hom.op restrict_self
  corrProj_trans _ _ _ hA hA' _ _ _ _ :=
    op_restrict_comp (fun _ hp _ => hA' hp) fun _ hp _ => hA hp
  corrProj_small f _ hA _ _ := (op_restrict_comp (fun _ hp _ => leOfHom f hp) fun _ hp _ =>
    hp).trans (op_restrict_comp (fun _ hp _ => hA hp) fun _ _ hp => hp).symm
  corrProj_big _ _ _ hA' h := (op_restrict_comp (fun _ hp _ => hp) fun _ hp hp' =>
    h (Finset.mem_inter.2 ⟨hp', hp⟩)).trans
      (op_restrict_comp (fun _ _ hp => hp) fun _ hp _ => hA' hp).symm
  corrProj_compFst _ f' _ _ _ hA' _ _ _ _ := (op_restrict_comp (fun _ hp _ => leOfHom f' hp)
    fun _ hp _ => hp).trans (op_restrict_comp (fun _ hp _ => hA' hp) fun _ _ hp => hp).symm
  corrProj_compSnd _ _ _ _ _ hA' _ h _ _ := (op_restrict_comp (fun _ hp _ => hp) fun _ hp hp' =>
    h (Finset.mem_inter.2 ⟨hp', hp⟩)).trans
      (op_restrict_comp (fun _ _ hp => hp) fun _ hp _ => hA' hp).symm
  isLimitCorrFactor hS hT h' := isLimitRestrict h' (h'.mono hS hT)

variable {S₀ S₁ S₂ : Finset P}

/-- The projection of a correspondence to its start forgets coordinates, so it is flat. -/
theorem flat_small (f : S₀ ⟶ S₁) : ((planeSpace P).small f).unop.hom.Flat :=
  flat_restrict (leOfHom f) subset_rfl

/-- The projection of a composite to its first factor forgets coordinates, so it is flat. -/
theorem flat_compFst (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) : ((planeSpace P).compFst f g).unop.hom.Flat :=
  flat_restrict (leOfHom g) subset_rfl

end ComplementaryLemmas.PlaneCorrespondence
