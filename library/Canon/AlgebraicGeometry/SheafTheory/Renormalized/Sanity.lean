import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Compact.Sanity
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Duality.Sanity
import Canon.AlgebraicGeometry.SheafTheory.Renormalized

namespace SheafTheoryRenormalizedSanity

universe w' t w v u

open ComplementaryLemmas CategoryTheory Limits MonoidalCategory AlgebraicGeometry ZeroObject
  MicrolocalSheafTheory SingularSupportBettiCompactSanity
open SingularSupportBettiDualitySanity (isHomCoproductCompact_of_iso)

variable {k : Type u} [Field k]

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- Characterisation: the subcategory presenting `C` as an ind-completion is determined by `C` (it
is the compact objects), so `Shv(Y)^constr` is recovered from `Shv(Y)`.
Catalogue: rt-def-sheaves-quasi-compact-scheme-ind-constructible-objects. -/
theorem isIndCompletion_unique {P Q : ObjectProperty C} (hP : P.IsIndCompletion.{t})
    (hQ : Q.IsIndCompletion.{t}) : P = Q :=
  funext fun X => propext ((hP.2.1 X).trans (hQ.2.1 X).symm)

/-- Degenerate case: `Ind(0) = 0`; if every object of `P` is zero, so is every object of `C`.
Catalogue: rt-def-sheaves-quasi-compact-scheme-ind-constructible-objects. -/
theorem isZero_of_isIndCompletion {P : ObjectProperty C} (hP : P.IsIndCompletion.{t})
    (h0 : ∀ c, P c → IsZero c) (X : C) : IsZero X :=
  hP.2.2 X fun c hc n _ => ((shiftFunctor C n).map_isZero (h0 c hc)).eq_of_src _ _

/-- Non-instance: the empty subcategory never presents `C` (the zero object is compact).
Catalogue: rt-def-sheaves-quasi-compact-scheme-ind-constructible-objects. -/
theorem not_isIndCompletion_bot [HasZeroObject C] :
    ¬ (⊥ : ObjectProperty C).IsIndCompletion.{t} := fun h =>
  (h.2.1 0).2 (isHomCoproductCompact_of_isZero (isZero_zero C))

/-- Degenerate case: a category of zero objects with coproducts is `Ind` of itself.
Catalogue: rt-def-sheaves-quasi-compact-scheme-ind-constructible-objects. -/
theorem isIndCompletion_top_of_isZero (hC : ∀ J : Type t, HasColimitsOfShape (Discrete J) C)
    (h : ∀ X : C, IsZero X) : (⊤ : ObjectProperty C).IsIndCompletion.{t} :=
  ⟨hC, fun X => ⟨fun _ => isHomCoproductCompact_of_isZero (h X), fun _ => trivial⟩, fun X _ => h X⟩

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Characterisation: `un-ren` is fully faithful on `ins(P)`: `Hom(ins c, ins c') ≃ Hom(c, c')`.
Catalogue: rt-def-renormalized-category-sheaves-shv-ren. -/
theorem bijective_unRen_map {P : ObjectProperty C} (R : P.Renormalization.{w', t})
    (c c' : P.FullSubcategory) :
    Function.Bijective fun g : R.ins.obj c ⟶ R.ins.obj c' => R.unRen.map g := by
  let e := (R.fullyFaithful.homEquiv.symm.trans
    (Functor.FullyFaithful.ofFullyFaithful P.ι).homEquiv).trans
      ((R.insUnRen.app c).symm.homCongr (R.insUnRen.app c').symm)
  have key : (fun g : R.ins.obj c ⟶ R.ins.obj c' => R.unRen.map g) = ⇑e := by
    funext g
    obtain ⟨f, rfl⟩ := R.fullyFaithful.map_surjective g
    have h := NatIso.naturality_2 R.insUnRen f
    rw [Functor.comp_map] at h
    rw [← h]
    simp only [Functor.comp_obj, ObjectProperty.ι_obj, ObjectProperty.ι_map, Equiv.trans_apply,
      Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.preimage_map,
      Iso.homCongr_apply, Iso.symm_inv, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
      NatIso.cancel_natIso_hom_left, e]
    rfl
  rw [key]
  exact e.bijective

/-- Characterisation: each `ins c` is compact in `Ind(P)`.
Catalogue: rt-def-renormalized-category-sheaves-shv-ren. -/
theorem isCompact_ins {P : ObjectProperty C} (R : P.Renormalization.{w', t})
    (c : P.FullSubcategory) :
    IsHomCoproductCompact (R.ins.obj c) :=
  (R.isIndCompletion.2.1 _).1 ⟨c, ⟨Iso.refl _⟩⟩

/-- `ins` sends zero objects to zero objects (it is fully faithful). -/
theorem isZero_ins {P : ObjectProperty C} (R : P.Renormalization.{w', t}) {c : P.FullSubcategory}
    (hc : IsZero c) : IsZero (R.ins.obj c) :=
  (IsZero.iff_id_eq_zero _).2 (by
    simpa only [Functor.FullyFaithful.map_preimage] using congrArg R.ins.map
      (hc.eq_of_src (R.fullyFaithful.preimage (𝟙 (R.ins.obj c))) (R.fullyFaithful.preimage 0)))

/-- If `C = Ind(P)` already, then `Ind(P)` is `C`, with `un-ren` the identity: renormalization
changes nothing.
Catalogue: rt-def-renormalized-category-sheaves-shv-ren. -/
noncomputable def renormalizationOfIsIndCompletion {P : ObjectProperty C}
    [P.IsClosedUnderIsomorphisms]
    (hP : P.IsIndCompletion.{t}) : P.Renormalization.{u, t} where
  Ren := C
  ins := P.ι
  fullyFaithful := .ofFullyFaithful _
  isIndCompletion := by
    have h : P.ι.essImage = P := funext fun X => propext
      ⟨fun ⟨c, ⟨e⟩⟩ => P.prop_of_iso e c.property, fun hX => ⟨⟨X, hX⟩, ⟨Iso.refl _⟩⟩⟩
    exact h.symm ▸ hP
  unRen := 𝟭 C
  commShift := Functor.CommShift.id C
  isTriangulated := inferInstanceAs (𝟭 C).IsTriangulated
  preservesCoproducts _ := inferInstanceAs (PreservesColimitsOfShape _ (𝟭 C))
  insUnRen := Functor.rightUnitor _

end General

section Context

variable (𝒞 : SheafTheoreticContext.{w, v, u} k) (Y : Over (Spec (.of k)))

/-- Agreement: on a quasi-compact scheme `Shv(Y)^constr` is the compact objects of `Shv(Y)` (the
library's convention `Shv(S)^c = Shv(S)^constr`).
Catalogue: rt-con-ind-completion-constructible-sheaves. -/
theorem constr_iff_isHomCoproductCompact [CompactSpace Y.left] (F : 𝒞.Shv Y) :
    𝒞.constr Y F ↔ IsHomCoproductCompact F :=
  (𝒞.isIndCompletion Y).2.1 F

/-- Characterisation: on a quasi-compact scheme the `⊗^!`-unit (the dualizing sheaf) is compact.
Catalogue: rt-con-ind-completion-constructible-sheaves. -/
theorem isCompact_shriek_unit [CompactSpace Y.left] :
    IsHomCoproductCompact (@tensorUnit _ _ (𝒞.shriek Y).toMonoidalCategoryStruct) :=
  (constr_iff_isHomCoproductCompact 𝒞 Y _).1 (𝒞.shriek_unit Y)

/-- Characterisation: on a quasi-compact scheme `c ⊗^! c'` is compact for constructible `c`, `c'`.
Catalogue: rt-con-ind-completion-constructible-sheaves. -/
theorem isCompact_shriek_tensor [CompactSpace Y.left] {F G : 𝒞.Shv Y} (hF : 𝒞.constr Y F)
    (hG : 𝒞.constr Y G) :
    IsHomCoproductCompact (@tensorObj _ _ (𝒞.shriek Y).toMonoidalCategoryStruct F G) :=
  (constr_iff_isHomCoproductCompact 𝒞 Y _).1 (𝒞.shriek_constr Y hF hG)

/-- Characterisation: `F ⊗^! 0 = 0`, because `F ⊗^! -` preserves the empty coproduct. Catches a
`⊗^!` that is not continuous (for example `F ⊗^! G := F`).
Catalogue: rt-con-ind-completion-constructible-sheaves. -/
theorem isZero_shriek_tensor_zero (F : 𝒞.Shv Y) :
    IsZero (@tensorObj _ _ (𝒞.shriek Y).toMonoidalCategoryStruct F 0) := by
  let := 𝒞.shriek Y
  have := 𝒞.shriek_continuous Y F PEmpty
  have := preservesColimitsOfShape_of_equiv (emptyEquivalence.{v, 0}) (tensorLeft F)
  exact (IsInitial.isInitialObj (tensorLeft F) _ (isZero_zero (𝒞.Shv Y)).isInitial).isZero

/-- Characterisation: `F ⊗^! G[n] = 0` iff `F ⊗^! G = 0`, since `F ⊗^! -` commutes with the
shift. Catches a `⊗^!` that is not exact in the second variable.
Catalogue: rt-con-ind-completion-constructible-sheaves. -/
theorem isZero_shriek_tensor_shift_iff (F G : 𝒞.Shv Y) (n : ℤ) :
    IsZero (@tensorObj _ _ (𝒞.shriek Y).toMonoidalCategoryStruct F (G⟦n⟧)) ↔
      IsZero (@tensorObj _ _ (𝒞.shriek Y).toMonoidalCategoryStruct F G) := by
  let := 𝒞.shriek Y
  let := 𝒞.shriek_commShift Y F
  have e : F ⊗ G⟦n⟧ ≅ (F ⊗ G)⟦n⟧ := ((tensorLeft F).commShiftIso n).app G
  refine ⟨fun h => ?_, fun h => (shiftFunctor _ n).map_isZero h |>.of_iso e⟩
  exact ((shiftFunctor _ (-n)).map_isZero (h.of_iso e.symm)).of_iso
    ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app _).symm

/-- Characterisation: `F ⊗^* -` is additive (`F ⊗^* (G ⊞ G') ≅ F ⊗^* G ⊞ F ⊗^* G'`), since it
is triangulated. Catches a `⊗^*` that is only monoidal, not exact.
Catalogue: rt-con-ind-completion-constructible-sheaves. -/
theorem star_tensorLeft_additive (F : 𝒞.Shv Y) : (@tensorLeft _ _ (𝒞.star Y) F).Additive := by
  let := 𝒞.star_commShift Y F
  have := 𝒞.star_isTriangulated Y F
  infer_instance

/-- Degenerate case: `Shv_{T*Y}(Y)_constr = Shv(Y)_constr` (no condition for `N = T*Y`).
Catalogue: rt-def-shv-n-constr-shv-n-access. -/
theorem constrWithSingSupp_univ : 𝒞.constrWithSingSupp Y Set.univ = 𝒞.constr Y :=
  funext fun _ => propext ⟨fun h => h.1, fun h => ⟨h, Set.subset_univ _⟩⟩

/-- Characterisation: `N ↦ Shv_N(Y)_constr` is monotone.
Catalogue: rt-def-shv-n-constr-shv-n-access. -/
theorem constrWithSingSupp_mono {N N' : Set (CotangentVector Y)} (hN : N ⊆ N') :
    𝒞.constrWithSingSupp Y N ≤ 𝒞.constrWithSingSupp Y N' :=
  fun _ h => ⟨h.1, h.2.trans hN⟩

/-- Characterisation: (E.9) sends `ins c` to a sheaf with singular support in `N`.
Catalogue: rt-def-shv-n-constr-shv-n-access. -/
theorem singSupp_unRen_ins_subset (N) (R : 𝒞.AccessWithSingSupp Y N)
    (c : (𝒞.constrWithSingSupp Y N.1).FullSubcategory) :
    𝒞.singSupp (R.unRen.obj (R.ins.obj c)) ⊆ N.1 :=
  (𝒞.singSupp_eq_of_iso (R.insUnRen.app c)).subset.trans c.property.2

end Context

section Stack

open SheavesOnStack

variable {P : MicrolocalSheafTheory.{w, v, u} k} [SheafFamily P] {𝒳 : ArtinStack (Spec (.of k))}

/-- Characterisation: `F ∈ Shv_N(Y)` implies `SingSupp(F) ⊆ N`.
Catalogue: rt-def-category-sheaves-stack-singular-support-n. -/
theorem singSupp_subset {F : P.SheavesOnStack 𝒳} (N : ArtinStack.ConicalSubset 𝒳)
    (h : withSingSupp N F) : singSupp F ⊆ N.1 :=
  Set.iInter₂_subset N h

/-- On an affine scheme `T` as a stack, `SingSupp(F)` contains the singular support of the sheaf `F`
on `T`.
Catalogue: rt-def-category-sheaves-stack-singular-support-n. -/
theorem singSupp_upperShriek_subset (T : Over (Spec (.of k))) [IsAffine T.left]
    (F : P.SheavesOnStack (ofScheme T.hom)) :
    P.singSupp ((upperShriek (𝒳 := ofScheme T.hom) (𝟙 T)).obj F) ⊆ singSupp F :=
  Set.subset_iInter₂ fun N h => singSupp_subset_of_withSingSupp T N h

/-- A zero object has empty singular support.
Catalogue: rt-def-category-sheaves-stack-singular-support-n. -/
theorem singSupp_eq_empty_of_isZero {F : P.SheavesOnStack 𝒳} (hF : IsZero F) : singSupp F = ∅ :=
  Set.subset_empty_iff.1 (singSupp_subset ⟨∅, isClosed_empty, fun _ h => h.elim, by
    simp only [codiffImage, Set.preimage_empty, Set.image_empty]⟩ (withSingSupp_of_isZero _ hF))

/-- Degenerate case: `Shv_∅(Y) = 0` for `Y` locally of finite type over an algebraically closed
field.
Catalogue: rt-def-constructible-renormalized-singular-support-categories-quasi. -/
theorem isZero_of_withSingSupp_empty [IsAlgClosed k] [LocallyOfFiniteType 𝒳.toBase]
    {N : ArtinStack.ConicalSubset 𝒳} (hN : N.1 = ∅) {F : P.SheavesOnStack 𝒳}
    (hF : withSingSupp N F) : IsZero F :=
  isZero_of_forall_smooth fun S _ f hf => by
    have h := hF S f hf
    simp only [hN, codiffImage, Set.preimage_empty, Set.image_empty, Set.subset_empty_iff] at h
    have : LocallyOfFiniteType S.hom := by
      rw [← Over.w f]
      exact inferInstanceAs (LocallyOfFiniteType (f.left ≫ 𝒳.toBase))
    exact P.isZero_of_singSupp_eq_empty h

/-- Degenerate case: `Shv_∅(Y)^ren = 0` for `Y` locally of finite type over an algebraically closed
field.
Catalogue: rt-def-constructible-renormalized-singular-support-categories-quasi. -/
theorem isZero_renormalizedWithSingSupp_empty [IsAlgClosed k] [LocallyOfFiniteType 𝒳.toBase]
    {N : ArtinStack.ConicalSubset 𝒳} (hN : N.1 = ∅) (hY : 𝒳.IsQuasiCompact)
    (R : RenormalizedWithSingSupp.{w'} P N hY) (X : R.Ren) : IsZero X :=
  isZero_of_isIndCompletion R.isIndCompletion (fun _ ⟨c, ⟨e⟩⟩ => (isZero_ins R
    (IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) c
      (isZero_of_withSingSupp_empty hN c.property.1))).of_iso e.symm) X

/-- Characterisation: `un-ren_Y(ins c)` is constructible, `c ∈ Shv(Y)_constr`.
Catalogue: rt-def-renormalized-category-sheaves-shv-ren. -/
theorem constructible_unRen_ins {hY : 𝒳.IsQuasiCompact} (R : Renormalized.{w'} P hY)
    (c : (constructible (P := P) (𝒳 := 𝒳)).FullSubcategory) :
    constructible (R.unRen.obj (R.ins.obj c)) :=
  fun R' _ f hf => isHomCoproductCompact_of_iso ((upperShriek f).mapIso (R.insUnRen.app c).symm)
    (c.property R' f hf)

variable {ρ : QuasiCompactRestriction 𝒳}

/-- Characterisation: `j^* ∘ j_! ≅ 𝟭` (the unit of `j_! ⊣ j^*` is invertible), as `j_!` is fully
faithful. Catches `Shv(Y)^ren` not receiving the `Shv(Y_V)^ren` (`Shv(Y)^ren = 0`, `j_! = 0`).
Catalogue: rt-def-renormalized-category-sheaves-general-algebraic-stack. -/
theorem isIso_adj_unit (R : ρ.Renormalized.{w'} P) (V : 𝒳.QuasiCompactOpen) :
    IsIso (R.adj V).unit := by
  have := (R.extend_fullyFaithful V).full
  have := (R.extend_fullyFaithful V).faithful
  infer_instance

/-- Characterisation: `j_!(ins F) ≠ 0` for `F ∈ Shv(Y_V)_constr` nonzero (`ins`, `j_!` fully
faithful, `un-ren ∘ ins` the inclusion). Catches `j_!` allowed to kill objects.
Catalogue: rt-def-renormalized-category-sheaves-general-algebraic-stack. -/
theorem not_isZero_extend_ins (R : ρ.Renormalized.{w'} P) (V : 𝒳.QuasiCompactOpen)
    (c : (constructible (P := P) (𝒳 := ρ.stack V)).FullSubcategory) (hc : ¬ IsZero c.obj) :
    ¬ IsZero ((R.extend V).obj ((R.ren V).ins.obj c)) := fun h => by
  have := (R.extend_fullyFaithful V).full
  have := (R.extend_fullyFaithful V).faithful
  exact hc (((R.ren V).unRen.map_isZero (IsZero.of_full_of_faithful_of_isZero (R.extend V) _
    h)).of_iso ((R.ren V).insUnRen.app c).symm)

/-- Agreement: `Shv(Y)^ren ≠ 0` as soon as some `Shv(Y_V)_constr ≠ 0`.
Catalogue: rt-def-renormalized-category-sheaves-general-algebraic-stack. -/
theorem exists_not_isZero (R : ρ.Renormalized.{w'} P)
    (h : ∃ V, ∃ c : (constructible (P := P) (𝒳 := ρ.stack V)).FullSubcategory, ¬ IsZero c.obj) :
    ∃ X : R.Ren, ¬ IsZero X :=
  let ⟨V, c, hc⟩ := h
  ⟨_, not_isZero_extend_ins R V c hc⟩

/-- Degenerate case: if every `Shv(Y_V)^ren` is zero (e.g. `Y = ∅`), so is `Shv(Y)^ren`.
Catalogue: rt-def-renormalized-category-sheaves-general-algebraic-stack. -/
theorem isZero_of_forall_isZero (R : ρ.Renormalized.{w'} P)
    (h : ∀ V (X : (R.ren V).Ren), IsZero X) (X : R.Ren) : IsZero X :=
  isZero_of_isIndCompletion R.isIndCompletion (fun _ ⟨V, c, ⟨e⟩⟩ => by
    have := (R.adj V).isLeftAdjoint
    exact ((R.extend V).map_isZero (h V _)).of_iso e.symm) X

end Stack

section Pullback

open SheavesOnStack

variable {P : MicrolocalSheafTheory.{w, v, u} k} [SheafFamily P] {𝒳 𝒴 : ArtinStack (Spec (.of k))}
  {φ : 𝒳.Hom 𝒴} {h₁ : 𝒳.IsQuasiCompact} {h₂ : 𝒴.IsQuasiCompact} {R₁ : Renormalized.{w'} P h₁}
  {R₂ : Renormalized.{w'} P h₂} [MonoidalCategory R₁.Ren] [SymmetricCategory R₁.Ren]
  [MonoidalCategory R₂.Ren] [SymmetricCategory R₂.Ren]

/-- Characterisation: if `(φ ∘ f)^! un-ren(X) = 0` on every smooth affine chart `f` of `Y/G`, then
`un-ren(φ^! X) = 0` (the charts of `Y/G` detect zero).
Catalogue: rt-con-monoidal-pullback-functor-shv-ren-shv-ren. -/
theorem isZero_unRen_pullback (M : MonoidalShriekPullback φ R₁ R₂) (X : R₂.Ren)
    (h : ∀ (S : Over (Spec (.of k))) [IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳),
      Smooth f.left → IsZero ((upperShriek (f ≫ ArtinStack.atlasMap φ)).obj (R₂.unRen.obj X))) :
    IsZero (R₁.unRen.obj (M.functor.obj X)) := by
  refine IsZero.of_iso (isZero_of_forall_smooth fun S _ f hf => ?_) (M.functorUnRen.app X)
  have h' := h S f hf
  rw [← pullback_comp_upperShriek] at h'
  exact h'

/-- Characterisation: `φ^!` preserves compact objects (`Shv(pt/G)^ren` → `Shv(Y/G)^ren`). Catches a
`φ^!` that is not the ind-extension of `φ^!` on `Shv^constr`.
Catalogue: rt-con-monoidal-pullback-functor-shv-ren-shv-ren. -/
theorem isCompact_pullback (M : MonoidalShriekPullback φ R₁ R₂) (X : R₂.Ren)
    (hX : IsHomCoproductCompact X) : IsHomCoproductCompact (M.functor.obj X) :=
  (R₁.isIndCompletion.2.1 _).1 (M.functor_ins X ((R₂.isIndCompletion.2.1 X).2 hX))

end Pullback

noncomputable section Degenerate

/-- In a category of zero objects every cocone is a colimit. -/
def isColimitOfIsZero {C : Type u} [Category.{v} C] (h : ∀ X : C, IsZero X) {J : Type*}
    [Category J] {F : J ⥤ C} (c : Cocone F) : IsColimit c where
  desc s := (h c.pt).to_ s.pt
  fac _ _ := (h _).eq_of_src _ _
  uniq _ _ _ := (h _).eq_of_src _ _

/-- The cocone with vertex `0`. -/
def zeroCocone {C : Type u} [Category.{v} C] [HasZeroObject C] (h : ∀ X : C, IsZero X)
    {J : Type*} [Category J] (F : J ⥤ C) : Cocone F where
  pt := 0
  ι := { app := fun _ => (h _).to_ _, naturality := fun _ _ _ => (h _).eq_of_src _ _ }

/-- A category of zero objects has all colimits. -/
theorem hasColimitsOfShape_of_isZero {C : Type u} [Category.{v} C] [HasZeroObject C]
    (h : ∀ X : C, IsZero X) (J : Type*) [Category J] : HasColimitsOfShape J C :=
  ⟨fun F => ⟨⟨⟨zeroCocone h F, isColimitOfIsZero h _⟩⟩⟩⟩

/-- A functor into a category of zero objects preserves all colimits. -/
theorem preservesColimitsOfShape_of_isZero {C : Type u} [Category.{v} C] {D : Type*}
    [Category D] (h : ∀ X : D, IsZero X) (G : C ⥤ D) (J : Type*) [Category J] :
    PreservesColimitsOfShape J G :=
  ⟨fun {_} => ⟨fun {_} _ => ⟨isColimitOfIsZero h _⟩⟩⟩

/-- Any two functors into a category of zero objects are isomorphic. -/
def isoOfIsZero {C : Type u} [Category.{v} C] {D : Type*} [Category D] (h : ∀ X : D, IsZero X)
    (F G : C ⥤ D) : F ≅ G :=
  NatIso.ofComponents (fun _ => (h _).iso (h _)) (fun _ => (h _).eq_of_src _ _)

/-- A functor into a category of zero objects commutes with the shift. -/
abbrev commShiftOfIsZero {C : Type u} [Category.{v} C] {D : Type*} [Category D] [HasShift C ℤ]
    [HasShift D ℤ] (h : ∀ X : D, IsZero X) (G : C ⥤ D) : G.CommShift ℤ where
  commShiftIso _ := isoOfIsZero h _ _
  commShiftIso_zero := Iso.ext (NatTrans.ext (funext fun _ => (h _).eq_of_src _ _))
  commShiftIso_add _ _ := Iso.ext (NatTrans.ext (funext fun _ => (h _).eq_of_src _ _))

/-- A functor into a pretriangulated category of zero objects is triangulated. -/
theorem isTriangulated_of_isZero {C : Type u} [Category.{v} C] {D : Type*} [Category D]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (h : ∀ X : D, IsZero X)
    (G : C ⥤ D) (hG : G.CommShift ℤ) :
    letI := hG
    G.IsTriangulated :=
  letI := hG
  ⟨fun _ _ => Pretriangulated.isomorphic_distinguished _
    (Pretriangulated.contractible_distinguished (0 : D)) _
    (Pretriangulated.Triangle.isoMk _ _ ((h _).iso (h _)) ((h _).iso (h _)) ((h _).iso (h _))
      ((h _).eq_of_src _ _) ((h _).eq_of_src _ _) ((h _).eq_of_src _ _))⟩

/-- The trivial monoidal structure `X ⊗ Y = X` on a category of zero objects. -/
abbrev zeroMonoidal {C : Type u} [Category.{v} C] [HasZeroObject C] (h : ∀ X : C, IsZero X) :
    MonoidalCategory C where
  tensorObj X _ := X
  whiskerLeft X _ _ _ := 𝟙 X
  whiskerRight f _ := f
  tensorHom f _ := f
  tensorUnit := 0
  associator X _ _ := Iso.refl X
  leftUnitor X := (h _).iso (h X)
  rightUnitor X := Iso.refl X
  tensorHom_def := by intros; exact (h _).eq_of_src _ _
  id_tensorHom_id := by intros; exact (h _).eq_of_src _ _
  tensorHom_comp_tensorHom := by intros; exact (h _).eq_of_src _ _
  whiskerLeft_id := by intros; exact (h _).eq_of_src _ _
  id_whiskerRight := by intros; exact (h _).eq_of_src _ _
  associator_naturality := by intros; exact (h _).eq_of_src _ _
  leftUnitor_naturality := by intros; exact (h _).eq_of_src _ _
  rightUnitor_naturality := by intros; exact (h _).eq_of_src _ _
  pentagon := by intros; exact (h _).eq_of_src _ _
  triangle := by intros; exact (h _).eq_of_src _ _

/-- The trivial symmetric structure on `zeroMonoidal`. -/
abbrev zeroSymmetric {C : Type u} [Category.{v} C] [HasZeroObject C] (h : ∀ X : C, IsZero X) :
    @SymmetricCategory C _ (zeroMonoidal h) :=
  letI := zeroMonoidal h
  { braiding := fun X Y => (h X).iso (h Y)
    braiding_naturality_right := by intros; exact (h _).eq_of_src _ _
    braiding_naturality_left := by intros; exact (h _).eq_of_src _ _
    hexagon_forward := by intros; exact (h _).eq_of_src _ _
    hexagon_reverse := by intros; exact (h _).eq_of_src _ _
    symmetry := by intros; exact (h _).eq_of_src _ _ }

/-- Every object property of a category of zero objects with coproducts that holds of
every object presents it as an ind-completion. -/
theorem isIndCompletion_of_isZero {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] (h : ∀ X : C, IsZero X) (P : ObjectProperty C) (hP : ∀ X, P X) :
    P.IsIndCompletion.{t} := by
  have e : P = ⊤ := funext fun X => propext ⟨fun _ => trivial, fun _ => hP X⟩
  exact e ▸ isIndCompletion_top_of_isZero (fun J => hasColimitsOfShape_of_isZero h _) h

attribute [local instance] HasDerivedCategory.standard

/-- `D(0-mod)`, the derived category of modules over the zero ring. -/
abbrev D0 : Type 1 := DerivedCategory (ModuleCat.{0} PUnit.{1})

/-- Every object of `D(0-mod)` is zero (every module over the zero ring is). -/
theorem isZero_D0 (X : D0) : IsZero X := by
  have hK : IsZero (DerivedCategory.Q.objPreimage X) := (IsZero.iff_id_eq_zero _).2
    (HomologicalComplex.hom_ext _ _ fun n => by
      have : Subsingleton ((DerivedCategory.Q.objPreimage X).X n) :=
        Module.subsingleton PUnit.{1} _
      exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _)
  exact (DerivedCategory.Q.map_isZero hK).of_iso (DerivedCategory.Q.objObjPreimageIso X).symm

/-- The zero sheaf theory: `Shv(Y) = D(0-mod)`, `SingSupp = ∅`. -/
def zeroTheory : MicrolocalSheafTheory.{1, 1, 0} ℚ where
  Shv _ := D0
  tStructure _ := DerivedCategory.TStructure.t
  singSupp _ := ∅
  isClosed_singSupp _ _ := isClosed_empty
  conical_singSupp _ _ h := h.elim
  singSupp_eq_empty _ := rfl
  isZero_of_singSupp_eq_empty _ := isZero_D0 _
  singSupp_eq_of_iso _ := rfl
  singSupp_truncLE_subset _ _ := subset_rfl
  singSupp_truncGE_subset _ _ := subset_rfl
  singSupp_shift _ _ := rfl
  singSupp_subset_union_of_distinguished _ _ := Set.empty_subset _

/-- Degenerate witness: the zero sheaf theory with `Shv(Y)^constr = Shv(Y) = 0` and the trivial
symmetric monoidal `⊗^* = ⊗^!`. Shows the fields of `SheafTheoreticContext` are jointly
satisfiable; the source's constructible sheaf theory is not constructible here.
Catalogue: rt-con-ind-completion-constructible-sheaves. -/
def zeroContext : SheafTheoreticContext.{1, 1, 0} ℚ where
  toMicrolocalSheafTheory := zeroTheory
  constr _ := ⊤
  isIndCompletion _ _ :=
    isIndCompletion_top_of_isZero (fun _ => hasColimitsOfShape_of_isZero isZero_D0 _) isZero_D0
  star _ := zeroMonoidal isZero_D0
  shriek _ := zeroMonoidal isZero_D0
  starSymmetric _ := zeroSymmetric isZero_D0
  shriekSymmetric _ := zeroSymmetric isZero_D0
  star_continuous _ _ _ := preservesColimitsOfShape_of_isZero isZero_D0 _ _
  shriek_continuous _ _ _ := preservesColimitsOfShape_of_isZero isZero_D0 _ _
  star_commShift _ _ := commShiftOfIsZero isZero_D0 _
  shriek_commShift _ _ := commShiftOfIsZero isZero_D0 _
  star_isTriangulated _ _ := isTriangulated_of_isZero isZero_D0 _ _
  shriek_isTriangulated _ _ := isTriangulated_of_isZero isZero_D0 _ _
  star_constr _ _ _ _ _ := trivial
  shriek_constr _ _ _ _ _ := trivial
  star_unit _ := trivial
  shriek_unit _ := trivial

end Degenerate

end SheafTheoryRenormalizedSanity

