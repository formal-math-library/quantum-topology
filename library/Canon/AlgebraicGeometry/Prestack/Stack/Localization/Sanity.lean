import Canon.AlgebraicGeometry.Prestack.Stack.Localization
import Canon.AlgebraicGeometry.Prestack.Truncation.Classical
import Mathlib.CategoryTheory.Sites.Localization
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

universe w v u v' u'

open CategoryTheory Opposite

namespace AlgebraicGeometry.Prestack

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (A : Type u') [Category.{v'} A]

section Stackification

variable [HasWeakSheafify J A]

/-- Every value `L(P)` of stackification is a stack.
Catalogue: ht-con-sheafification. -/
theorem isSheaf_stackification_obj (P : Cᵒᵖ ⥤ A) :
    Presheaf.IsSheaf J ((stackification J A).obj P) :=
  ((presheafToSheaf J A).obj P).property

/-- A map of prestacks is an étale (local) equivalence if and only if `L` sends it to an
isomorphism.
Catalogue: ht-con-sheafification. -/
theorem W_iff_isIso_stackification_map {P₁ P₂ : Cᵒᵖ ⥤ A} (f : P₁ ⟶ P₂) :
    J.W f ↔ IsIso ((stackification J A).map f) := by
  rw [J.W_iff]
  exact (isIso_iff_of_reflects_iso ((presheafToSheaf J A).map f) (sheafToPresheaf J A)).symm

/-- Stackification does not change a prestack that is already a stack: `L(P) ≅ P`.
Catalogue: ht-con-sheafification. -/
theorem nonempty_stackification_obj_iso_of_isSheaf {P : Cᵒᵖ ⥤ A} (hP : Presheaf.IsSheaf J P) :
    Nonempty ((stackification J A).obj P ≅ P) :=
  haveI := isIso_toSheafify J hP
  ⟨(asIso (toSheafify J P)).symm⟩

end Stackification

section Truncation

variable (coconn : ℕ → ObjectProperty C) (n : ℕ)

section LeftAdjoint

variable [∀ F : (coconn n).FullSubcategoryᵒᵖ ⥤ A, (coconn n).ι.op.HasLeftKanExtension F]
  [HasWeakSheafify J A]

/-- `L ∘ LKE` is left adjoint to the restriction `Stk → ≤ⁿStk`.
Catalogue: ht-con-left-adjoint-to-the-truncation-functor-stk-stk. -/
theorem nonempty_truncationLeftAdjoint_adjunction :
    Nonempty (truncationLeftAdjoint J A coconn n ⊣
      (coconn n).ι.sheafPushforwardContinuous A ((coconn n).ι.inducedTopology J) J) :=
  ⟨Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _⟩

/-- `L ∘ LKE` agrees with Mathlib's pullback of sheaves along `≤ⁿSch^aff ↪ Sch^aff`, the chosen
left adjoint of the restriction.
Catalogue: ht-con-left-adjoint-to-the-truncation-functor-stk-stk. -/
theorem nonempty_truncationLeftAdjoint_iso_sheafPullback :
    Nonempty (truncationLeftAdjoint J A coconn n ≅
      (coconn n).ι.sheafPullback A ((coconn n).ι.inducedTopology J) J) :=
  ⟨(Functor.sheafPullbackConstruction.sheafPullbackIso _ _ _ _).symm⟩

/-- As a functor to prestacks, `ᴸτ≤ⁿ = L ∘ τ≤ⁿ`, with `τ≤ⁿ` restriction to `≤ⁿSch^aff` followed by
the left Kan extension back.
Catalogue: ht-con-colocalization-functor-on-stacks. -/
theorem nonempty_truncationColocalization_comp_iso :
    Nonempty (truncationColocalization J A coconn n ⋙ sheafToPresheaf J A ≅
      sheafToPresheaf J A ⋙ (Functor.whiskeringLeft _ _ A).obj (coconn n).ι.op ⋙
        (coconn n).ι.op.lan ⋙ stackification J A) :=
  ⟨Iso.refl _⟩

/-- The counit `ᴸτ≤ⁿ(Y) → Y` is an isomorphism if and only if `Y` is an `n`-coconnective
stack.
Catalogue: ht-con-colocalization-functor-on-stacks. -/
theorem isIso_counit_iff_isCoconnectiveStack
    (adj : truncationLeftAdjoint J A coconn n ⊣
      (coconn n).ι.sheafPushforwardContinuous A ((coconn n).ι.inducedTopology J) J)
    (Y : Sheaf J A) :
    IsIso (adj.counit.app Y : (truncationColocalization J A coconn n).obj Y ⟶ Y) ↔
      IsCoconnectiveStack J coconn n Y := by
  have key : ∀ Z : Sheaf J A,
      Function.Bijective (fun f : Y ⟶ Z => Functor.whiskerLeft (coconn n).ι.op f.hom) ↔
        Function.Bijective (fun f : Y ⟶ Z => adj.counit.app Y ≫ f) := by
    intro Z
    have h1 : ∀ f : Y ⟶ Z, adj.homEquiv _ _ (adj.counit.app Y ≫ f) =
        ((coconn n).ι.sheafPushforwardContinuous A ((coconn n).ι.inducedTopology J) J).map f :=
      fun f => by
        rw [Adjunction.homEquiv_unit, Functor.map_comp, Adjunction.right_triangle_components_assoc]
    have h : (fun f : Y ⟶ Z => Functor.whiskerLeft (coconn n).ι.op f.hom) =
        (sheafToPresheaf _ A).map ∘ (adj.homEquiv _ Z) ∘
          (fun f : Y ⟶ Z => adj.counit.app Y ≫ f) := by
      funext f
      exact (congrArg (fun g => (sheafToPresheaf _ A).map g) (h1 f)).symm
    rw [h]
    exact (Function.Bijective.of_comp_iff'
      ((fullyFaithfulSheafToPresheaf _ A).map_bijective _ _) _).trans
        (Function.Bijective.of_comp_iff' (adj.homEquiv _ _).bijective _)
  refine ⟨fun hε Z => (key Z).2 ⟨fun f g hfg => (cancel_epi (adj.counit.app Y)).1 hfg,
    fun g => ⟨inv (adj.counit.app Y) ≫ g, by simp⟩⟩, fun hY => ?_⟩
  obtain ⟨g, hg⟩ := ((key _).1 (hY _)).2 (𝟙 _)
  have hg' : adj.counit.app Y ≫ g = 𝟙 _ := hg
  refine ⟨⟨g, hg', ((key Y).1 (hY Y)).1 ?_⟩⟩
  dsimp only
  rw [← Category.assoc, hg', Category.id_comp, Category.comp_id]

/-- Degenerate case: if every affine is `n`-coconnective, then `ᴸτ≤ⁿ(Y) → Y` is an isomorphism
for every stack `Y`.
Catalogue: ht-con-colocalization-functor-on-stacks. -/
theorem isIso_counit_of_forall_coconn (hc : ∀ X : C, coconn n X)
    (adj : truncationLeftAdjoint J A coconn n ⊣
      (coconn n).ι.sheafPushforwardContinuous A ((coconn n).ι.inducedTopology J) J)
    (Y : Sheaf J A) :
    IsIso (adj.counit.app Y : (truncationColocalization J A coconn n).obj Y ⟶ Y) := by
  rw [isIso_counit_iff_isCoconnectiveStack]
  intro Z
  refine ⟨fun f g hfg => Sheaf.hom_ext (NatTrans.ext (funext fun X =>
    NatTrans.congr_app hfg (op ⟨X.unop, hc X.unop⟩))), fun φ => ?_⟩
  refine ⟨ObjectProperty.homMk
    { app := fun X => φ.app (op ⟨X.unop, hc X.unop⟩)
      naturality := fun X X' g => φ.naturality
        (ObjectProperty.homMk (X := ⟨X'.unop, hc X'.unop⟩) (Y := ⟨X.unop, hc X.unop⟩) g.unop).op },
    ?_⟩
  ext X
  rfl

end LeftAdjoint

variable (ft : ObjectProperty C)

/-- The restriction of a stack to `≤ⁿSch^aff_ft` is an object of `≤ⁿNearStk^lft`.
Catalogue: ht-con-localization-of-n-truncated-finite-type-prestacks-for-tale-d. -/
theorem exists_truncatedNearStackLft_restriction (Y : Sheaf J A) :
    ∃ Y' : TruncatedNearStackLft J A coconn n ft, Y'.obj = (coconn n ⊓ ft).ι.op ⋙ Y.obj :=
  ⟨⟨_, Functor.op_comp_isSheaf _ _ J Y⟩, rfl⟩

/-- `≤ⁿL^lft` takes values in `≤ⁿNearStk^lft`.
Catalogue: ht-con-localization-of-n-truncated-finite-type-prestacks-for-tale-d. -/
theorem exists_truncatedNearStackLft_localization
    [HasWeakSheafify ((coconn n ⊓ ft).ι.inducedTopology J) A]
    (P : (coconn n ⊓ ft).FullSubcategoryᵒᵖ ⥤ A) :
    ∃ Y' : TruncatedNearStackLft J A coconn n ft,
      Y'.obj = (truncatedLftLocalization J A coconn n ft).obj P :=
  ⟨(presheafToSheaf _ A).obj P, rfl⟩

/-- Degenerate case: over an empty site `≤ⁿSch^aff_ft` (`coconn n ⊓ ft = ⊥`) any two objects of
`≤ⁿNearStk^lft` are isomorphic.
Catalogue: ht-con-localization-of-n-truncated-finite-type-prestacks-for-tale-d. -/
theorem nonempty_truncatedNearStackLft_iso_of_eq_bot (h : coconn n ⊓ ft = ⊥)
    (Y₁ Y₂ : TruncatedNearStackLft J A coconn n ft) : Nonempty (Y₁ ≅ Y₂) := by
  have hE : IsEmpty (coconn n ⊓ ft).FullSubcategoryᵒᵖ :=
    ⟨fun X => (congrArg (· X.unop.obj) h).mp X.unop.property⟩
  exact ⟨(fullyFaithfulSheafToPresheaf _ A).preimageIso
    (NatIso.ofComponents (fun X => isEmptyElim X) (fun {X} => isEmptyElim X))⟩

/-- `≤ⁿL^lft` inverts exactly the étale equivalences of `≤ⁿPreStk^lft`.
Catalogue: ht-con-localization-of-n-truncated-finite-type-prestacks-for-tale-d. -/
theorem W_iff_isIso_truncatedLftLocalization_map
    [HasWeakSheafify ((coconn n ⊓ ft).ι.inducedTopology J) A]
    {P₁ P₂ : (coconn n ⊓ ft).FullSubcategoryᵒᵖ ⥤ A} (f : P₁ ⟶ P₂) :
    ((coconn n ⊓ ft).ι.inducedTopology J).W f ↔
      IsIso ((truncatedLftLocalization J A coconn n ft).map f) :=
  W_iff_isIso_stackification_map _ A f

end Truncation

section Laft

variable (coconn : ℕ → ObjectProperty C) (ft : ObjectProperty C)

/-- The restriction of a stack to `<∞Sch^aff_ft` is an object of `NearStk^laft`.
Catalogue: ht-con-localization-of-prestacks-locally-almost-of-finite-type-for. -/
theorem exists_nearStackLaft_restriction (Y : Sheaf J A) :
    ∃ Y' : NearStackLaft J A coconn ft, Y'.obj = ((⨆ n, coconn n) ⊓ ft).ι.op ⋙ Y.obj :=
  ⟨⟨_, Functor.op_comp_isSheaf _ _ J Y⟩, rfl⟩

/-- `L^laft` takes values in `NearStk^laft`.
Catalogue: ht-con-localization-of-prestacks-locally-almost-of-finite-type-for. -/
theorem exists_nearStackLaft_localization
    [HasWeakSheafify (((⨆ n, coconn n) ⊓ ft).ι.inducedTopology J) A]
    (P : ((⨆ n, coconn n) ⊓ ft).FullSubcategoryᵒᵖ ⥤ A) :
    ∃ Y' : NearStackLaft J A coconn ft, Y'.obj = (laftLocalization J A coconn ft).obj P :=
  ⟨(presheafToSheaf _ A).obj P, rfl⟩

/-- Degenerate case: `L^laft` does not change a functor on `(<∞Sch^aff_ft)ᵒᵖ` that is already a
near-stack, up to isomorphism.
Catalogue: ht-con-localization-of-prestacks-locally-almost-of-finite-type-for. -/
theorem nonempty_laftLocalization_obj_iso_of_isSheaf
    [HasWeakSheafify (((⨆ n, coconn n) ⊓ ft).ι.inducedTopology J) A]
    {P : ((⨆ n, coconn n) ⊓ ft).FullSubcategoryᵒᵖ ⥤ A}
    (hP : Presheaf.IsSheaf (((⨆ n, coconn n) ⊓ ft).ι.inducedTopology J) P) :
    Nonempty ((laftLocalization J A coconn ft).obj P ≅ P) :=
  nonempty_stackification_obj_iso_of_isSheaf _ A hP

/-- `L^laft` inverts exactly the étale equivalences of `PreStk^laft`.
Catalogue: ht-con-localization-of-prestacks-locally-almost-of-finite-type-for. -/
theorem W_iff_isIso_laftLocalization_map
    [HasWeakSheafify (((⨆ n, coconn n) ⊓ ft).ι.inducedTopology J) A]
    {P₁ P₂ : ((⨆ n, coconn n) ⊓ ft).FullSubcategoryᵒᵖ ⥤ A} (f : P₁ ⟶ P₂) :
    (((⨆ n, coconn n) ⊓ ft).ι.inducedTopology J).W f ↔
      IsIso ((laftLocalization J A coconn ft).map f) :=
  W_iff_isIso_stackification_map _ A f

/-- The site of `NearStk^laft` is cut out by eventual coconnectivity as well as by `ft`: on
`Discrete Bool` with `coconn n = {true}` and `ft = ⊤`, every object of the site on which some
`Type`-valued near-stack has a point lies over `true`.
Catalogue: ht-con-localization-of-prestacks-locally-almost-of-finite-type-for. -/
theorem nearStackLaft_site_obj_eq_true :
    ∀ (Y : NearStackLaft (⊥ : GrothendieckTopology (Discrete Bool)) Type
        (fun _ X => X.as = true) ⊤) (Z) (_ : Y.obj.obj Z), Z.unop.obj.as = true := by
  intro Y Z _
  obtain ⟨_, h⟩ := (ObjectProperty.prop_iSup_iff _ _).1 Z.unop.property.1
  exact h

/-- If `J`-covers of objects of `<∞Sch^aff_ft` are refined by arrows from it (`LocallyCoverDense`)
and the inclusion is continuous for the restricted topology (close to the conclusion), a sieve covers for the induced topology iff its image covers for `J`.
The continuity hypothesis is assumed, not derived from LocallyCoverDense; under it this is
Mathlib's restrictedTopology_eq_inducedTopology.
Catalogue: ht-con-localization-of-prestacks-locally-almost-of-finite-type-for. -/
theorem mem_nearStackLaft_site_iff [((⨆ n, coconn n) ⊓ ft).ι.LocallyCoverDense J]
    [((⨆ n, coconn n) ⊓ ft).ι.IsContinuous
      (((⨆ n, coconn n) ⊓ ft).ι.restrictedTopology J) J]
    {X : ((⨆ n, coconn n) ⊓ ft).FullSubcategory} (S : Sieve X) :
    S ∈ ((⨆ n, coconn n) ⊓ ft).ι.inducedTopology J X ↔
      S.functorPushforward ((⨆ n, coconn n) ⊓ ft).ι ∈ J (((⨆ n, coconn n) ⊓ ft).ι.obj X) := by
  rw [← Functor.restrictedTopology_eq_inducedTopology, Functor.mem_restrictedTopology_iff]

/-- Degenerate case: if every affine is of finite type (`ft = ⊤`), a stack is laft if and only if
it is convergent, i.e. a right Kan extension of its restriction to eventually coconnective affines.
Catalogue: ht-def-stack-locally-almost-of-finite-type. -/
theorem isStackLaft_top_iff (Y : Sheaf J A) :
    IsStackLaft J A coconn ⊤ Y ↔
      Y.obj.IsRightKanExtension (𝟙 ((⨆ n, coconn n).ι.op ⋙ Y.obj)) := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have : (ObjectProperty.ιOfLE (inf_le_left : (⨆ n, coconn n) ⊓ ⊤ ≤ _)).EssSurj :=
    ⟨fun X => ⟨⟨X.obj, X.property, trivial⟩, ⟨Iso.refl _⟩⟩⟩
  have : (ObjectProperty.ιOfLE (inf_le_left : (⨆ n, coconn n) ⊓ ⊤ ≤ _)).IsEquivalence := { }
  infer_instance

/-- Exclusion case: if no affine is of finite type (`ft = ⊥`), a `Type`-valued stack with a point
over some eventually coconnective affine is not laft (its restriction there is a left Kan
extension of the empty functor, hence empty).
Catalogue: ht-def-stack-locally-almost-of-finite-type. -/
theorem not_isStackLaft_bot_of_nonempty (Y : Sheaf J (Type w)) {X : C}
    (hX : (⨆ n, coconn n) X) (y : Y.obj.obj (op X)) : ¬ IsStackLaft J (Type w) coconn ⊥ Y := by
  rintro ⟨-, h⟩
  have hE : IsEmpty ((⨆ n, coconn n) ⊓ ⊥).FullSubcategoryᵒᵖ :=
    ⟨fun Z => by simpa using Z.unop.property⟩
  let β : (ObjectProperty.ιOfLE (inf_le_left : (⨆ n, coconn n) ⊓ ⊥ ≤ _)).op ⋙
      (⨆ n, coconn n).ι.op ⋙ Y.obj ⟶
        (ObjectProperty.ιOfLE inf_le_left).op ⋙ (Functor.const _).obj PEmpty :=
    { app := fun Z => isEmptyElim Z
      naturality := fun Z => isEmptyElim Z }
  exact (((⨆ n, coconn n).ι.op ⋙ Y.obj).descOfIsLeftKanExtension (𝟙 _)
    ((Functor.const _).obj PEmpty) β).app (op ⟨X, hX⟩) y |>.elim

/-- Exclusion case on `Stk^laft`: if `ft = ⊥`, every `Type`-valued object of `Stk^laft` is empty
over every eventually coconnective affine.
Catalogue: ht-def-stack-locally-almost-of-finite-type. -/
theorem isEmpty_stackLaft_obj_of_bot (Y : StackLaft J (Type w) coconn ⊥) {X : C}
    (hX : (⨆ n, coconn n) X) : IsEmpty (Y.obj.obj.obj (op X)) :=
  ⟨fun y => not_isStackLaft_bot_of_nonempty J coconn Y.obj hX y Y.property⟩

end Laft

end AlgebraicGeometry.Prestack
