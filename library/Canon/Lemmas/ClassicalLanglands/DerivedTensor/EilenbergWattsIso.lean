import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsComparison
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorTensor
import Canon.Lemmas.LanglandsStatement.Semipurity.FreeStalks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The theorem of Eilenberg and Watts for sheaves of modules

A functor that takes maps bijective on the stalk at `f x` to maps bijective on the stalk at `x` is
local along `f`. If it is additive and preserves cokernels and direct sums then it is the tensor
product with its bimodule: the comparison is invertible at `R`, hence at the free sheaves on opens,
of which every module is a cokernel.

## Main results

* `ClassicalLanglands.IsStalkLocalAlong.isLocalAlong`.
* `ClassicalLanglands.IsStalkLocalAlong.isIso_comparison_of_stalk`: the criterion on stalks.
* `ClassicalLanglands.IsStalkLocalAlong.isIso_comparison`: the theorem.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

universe u

namespace ClassicalLanglands

section Colimit

variable {C D J : Type*} [Category* C] [Category* D] [Category* J] {F G : C ⥤ D} (τ : F ⟶ G)
  {K : J ⥤ C} {c : Cocone K} (hc : IsColimit c)

include hc in
/-- A natural map invertible on a diagram is invertible at its colimit, if both functors preserve
it. -/
theorem isIso_app_of_isColimit [PreservesColimit K F] [PreservesColimit K G]
    (h : ∀ j, IsIso (τ.app (K.obj j))) : IsIso (τ.app c.pt) := by
  have : IsIso (Functor.whiskerLeft K τ) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun j ↦ h j
  have e : τ.app c.pt = ((isColimitOfPreserves F hc).coconePointsIsoOfNatIso
      (isColimitOfPreserves G hc) (asIso (Functor.whiskerLeft K τ))).hom :=
    (isColimitOfPreserves F hc).hom_ext fun j ↦ by
      rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
      exact τ.naturality (c.ι.app j)
  rw [e]
  infer_instance

end Colimit

/-- A natural map invertible on the source and on a cover of the kernel of an epimorphism is
invertible at its target, if both functors preserve cokernels. -/
theorem isIso_app_of_epi {A B : Type*} [Category* A] [Abelian A] [Category* B] {F G : A ⥤ B}
    (τ : F ⟶ G) [PreservesColimitsOfShape WalkingParallelPair F]
    [PreservesColimitsOfShape WalkingParallelPair G] {P Q M : A} (π : P ⟶ M) [Epi π]
    (ρ : Q ⟶ kernel π) [Epi ρ] (hP : IsIso (τ.app P)) (hQ : IsIso (τ.app Q)) :
    IsIso (τ.app M) := by
  have h0 : IsColimit (CokernelCofork.ofπ π (kernel.condition π)) :=
    Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι π) (kernel.condition π))
      (kernelIsKernel π)
  refine isIso_app_of_isColimit τ (isCokernelEpiComp h0 ρ rfl) fun j ↦ ?_
  rcases j with _ | _
  · exact hQ
  · exact hP

section Stalks

variable {Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- A map bijective on the opens inside `V` is bijective on the stalks at the points of `V`. -/
theorem bijective_stalkAb_map_of_app {M N : SheafOfModules.{u} R} (φ : M ⟶ N) {V : Opens Y}
    (h : ∀ W ≤ V, Function.Bijective (φ.val.app (op W)).hom) {y : Y} (hy : y ∈ V) :
    Function.Bijective ((stalkAb R y).map φ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨W, hW, s, rfl⟩ := exists_stalkGerm_eq t
    rw [stalkAb_map_stalkGerm] at ht
    obtain ⟨W', hW', i, j, e⟩ := TopCat.Presheaf.germ_eq N.val.presheaf y hW hW
      (φ.val.app (op W) s) 0 (ht.trans (map_zero (stalkGerm N W y hW)).symm)
    rw [map_zero] at e
    have h0 : resHom M (inf_le_right.trans i.le : V ⊓ W' ≤ W) s = 0 := by
      refine (h _ inf_le_left).1 (Eq.trans ?_ (map_zero (φ.val.app (op (V ⊓ W'))).hom).symm)
      refine (PresheafOfModules.naturality_apply φ.val
        (homOfLE (inf_le_right.trans i.le : V ⊓ W' ≤ W)).op s).trans ?_
      refine (N.val.map_comp_apply i.op (homOfLE (inf_le_right : V ⊓ W' ≤ W')).op _).trans ?_
      exact (congrArg _ e).trans (map_zero _)
    refine (TopCat.Presheaf.germ_res_apply M.val.presheaf
      (homOfLE (inf_le_right.trans i.le : V ⊓ W' ≤ W)) y ⟨hy, hW'⟩ s).symm.trans ?_
    exact (congrArg (stalkGerm M (V ⊓ W') y ⟨hy, hW'⟩) h0).trans (map_zero _)
  · obtain ⟨W, hW, s, rfl⟩ := exists_stalkGerm_eq t
    obtain ⟨s', hs'⟩ := (h _ inf_le_left).2 (resHom N (inf_le_right : V ⊓ W ≤ W) s)
    refine ⟨stalkGerm M (V ⊓ W) y ⟨hy, hW⟩ s', (stalkAb_map_stalkGerm φ _ y _ s').trans ?_⟩
    exact (congrArg (stalkGerm N (V ⊓ W) y ⟨hy, hW⟩) hs').trans
      (TopCat.Presheaf.germ_res_apply N.val.presheaf
        (homOfLE (inf_le_right : V ⊓ W ≤ W)) y ⟨hy, hW⟩ s)

variable (R) in
/-- The map from the free sheaf on the whole space to `R` at the section `1`. -/
def freeOnTopToUnit : freeOn R ⊤ ⟶ SheafOfModules.unit R :=
  (freeOnEquiv ⊤ _).symm (1 : R.obj.obj (op (⊤ : Opens Y)))

variable (R) in
/-- The inverse: the map at the universal section. -/
def unitToFreeOnTop : SheafOfModules.unit R ⟶ freeOn R ⊤ :=
  homOfApp (M := SheafOfModules.unit R)
    (fun W ↦ show R.obj.obj (op W) →+ (freeOn R ⊤).val.obj (op W) from AddMonoidHom.mk'
      (fun r ↦ r • resHom (freeOn R ⊤) (le_top : W ≤ ⊤) (freeOnSection R ⊤))
      fun r r' ↦ add_smul r r' _)
    (fun {W V} h (r : R.obj.obj (op W)) ↦ by
      change R.obj.map (homOfLE h).op r • resHom (freeOn R ⊤) (le_top : V ≤ ⊤) _ =
        resHom (freeOn R ⊤) h (r • resHom (freeOn R ⊤) (le_top : W ≤ ⊤) _)
      rw [resHom_smul, resHom_resHom])
    fun W r (s : R.obj.obj (op W)) ↦ mul_smul r s _

theorem resHom_unit_one {W : Opens Y} :
    resHom (SheafOfModules.unit R) (le_top : W ≤ ⊤) (1 : R.obj.obj (op (⊤ : Opens Y))) =
      (1 : R.obj.obj (op W)) :=
  map_one (R.obj.map (homOfLE (le_top : W ≤ ⊤)).op).hom

/-- The free sheaf on the whole space is `R`. -/
theorem isIso_freeOnTopToUnit : IsIso (freeOnTopToUnit R) := by
  refine ⟨unitToFreeOnTop R, (freeOnEquiv ⊤ _).injective ?_, SheafOfModules.hom_ext ?_⟩
  · rw [freeOnEquiv_comp, freeOnTopToUnit]
    refine (congrArg _ ((freeOnEquiv ⊤ _).apply_symm_apply _)).trans ?_
    change (1 : R.obj.obj (op (⊤ : Opens Y))) •
      resHom (freeOn R ⊤) (le_top : (⊤ : Opens Y) ≤ ⊤) _ = _
    rw [one_smul, resHom_rfl]
    rfl
  · refine PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext <|
      LinearMap.ext fun (r : R.obj.obj (op W.unop)) ↦ ?_
    change ((freeOnTopToUnit R).val.app (op W.unop)).hom
      (r • resHom (freeOn R ⊤) (le_top : W.unop ≤ ⊤) (freeOnSection R ⊤)) = r
    refine (LinearMap.map_smul _ r _).trans ?_
    have e : ((freeOnTopToUnit R).val.app (op W.unop)).hom
        (resHom (freeOn R ⊤) (le_top : W.unop ≤ ⊤) (freeOnSection R ⊤)) =
          (1 : R.obj.obj (op W.unop)) := by
      refine (PresheafOfModules.naturality_apply (freeOnTopToUnit R).val
        (homOfLE (le_top : W.unop ≤ ⊤)).op (freeOnSection R ⊤)).trans ?_
      refine Eq.trans ?_ (resHom_unit_one (R := R) (W := W.unop))
      refine congrArg (resHom (SheafOfModules.unit R) (le_top : W.unop ≤ ⊤)) ?_
      exact (app_freeOnSection (freeOnTopToUnit R)).trans ((freeOnEquiv ⊤ _).apply_symm_apply _)
    exact (congrArg (r • ·) e).trans (mul_one r)

variable (R) in
/-- The map from a free sheaf on an open to `R` at the section `1`. -/
def freeOnToUnit (V : Opens Y) : freeOn R V ⟶ SheafOfModules.unit R :=
  freeOnMap R (le_top : V ≤ ⊤) ≫ freeOnTopToUnit R

/-- It is bijective on the stalks at the points of the open. -/
theorem bijective_stalkAb_freeOnToUnit {V : Opens Y} {y : Y} (hy : y ∈ V) :
    Function.Bijective ((stalkAb R y).map (freeOnToUnit R V)) := by
  have := isIso_stalkAb_freeOnMap (R := R) (le_top : V ≤ ⊤) hy
  have := isIso_freeOnTopToUnit (R := R)
  rw [← ConcreteCategory.isIso_iff_bijective, freeOnToUnit, Functor.map_comp]
  infer_instance

variable (R) in
/-- The free sheaves on opens with a section of `M`. -/
abbrev generators (M : SheafOfModules.{u} R) : (Σ V : Opens Y, M.val.obj (op V)) →
    SheafOfModules.{u} R :=
  fun p ↦ freeOn R p.1

variable (R) in
/-- The canonical map to a module from the sum of free sheaves on opens. -/
def fromGenerators (M : SheafOfModules.{u} R) : ∐ generators R M ⟶ M :=
  Sigma.desc fun p ↦ (freeOnEquiv p.1 M).symm p.2

/-- Every module is a quotient of a sum of free sheaves on opens. -/
theorem epi_fromGenerators (M : SheafOfModules.{u} R) : Epi (fromGenerators R M) := by
  refine Preadditive.epi_of_cancel_zero _ fun {N} g hg ↦ SheafOfModules.hom_ext <|
    PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦ ?_
  have h := Sigma.ι (generators R M) ⟨W.unop, m⟩ ≫= hg
  rw [fromGenerators, Sigma.ι_desc_assoc, comp_zero] at h
  have h' := congrArg (freeOnEquiv W.unop N) h
  rw [map_zero, freeOnEquiv_comp, AddEquiv.apply_symm_apply] at h'
  exact h'

end Stalks

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- A functor of sheaves of modules is local on stalks along `f` if it takes maps bijective at
`f x` to maps bijective at `x`. -/
def IsStalkLocalAlong (Θ : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) : Prop :=
  ∀ ⦃M N : SheafOfModules.{u} R⦄ (φ : M ⟶ N) (x : X),
    Function.Bijective ((stalkAb R (f x)).map φ) →
      Function.Bijective ((stalkAb S x).map (Θ.map φ))

variable {f}

/-- The tensor product with a bimodule is local on stalks. -/
theorem isStalkLocalAlong_sheafTensor (T : RelativeBimodule f S.obj R.obj) :
    IsStalkLocalAlong f (SheafOfModules.forget R ⋙ T.sheafTensor) := fun M N φ x h ↦ by
  have : IsIso ((DerivedTensor.moduleStalk R.obj (f x)).map φ.val) :=
    (ConcreteCategory.isIso_iff_bijective _).2 h
  have e := (T.sheafTensorStalkIso x).hom.naturality φ.val
  have : IsIso ((DerivedTensor.moduleStalk R.obj (f x) ⋙ T.stalkTensor x).map φ.val) :=
    Functor.map_isIso (T.stalkTensor x) _
  have h' : IsIso ((T.sheafTensor ⋙ stalkAb S x).map φ.val) := by
    rw [← cancel_mono ((T.sheafTensorStalkIso x).inv.app N.val)] at e
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at e
    rw [e]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).1 h'

namespace IsStalkLocalAlong

variable {Θ : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S} (hΘ : IsStalkLocalAlong f Θ)

include hΘ in
/-- Locality on stalks implies locality. -/
theorem isLocalAlong : IsLocalAlong f Θ := fun _ _ φ _ h U hU ↦
  TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective
    ((toTopSheaf S).map (Θ.map φ)) U fun x hx ↦
      hΘ φ x (bijective_stalkAb_map_of_app φ h (hU hx))

variable [Θ.Additive]

/-- The comparison of Eilenberg and Watts. -/
abbrev comparison :
    SheafOfModules.forget R ⋙ hΘ.isLocalAlong.bimodule.sheafTensor ⟶ Θ :=
  hΘ.isLocalAlong.comparison

/-- The comparison is invertible where it is so on all stalks. -/
theorem isIso_comparison_of_stalk (M : SheafOfModules.{u} R)
    (h : ∀ x, Function.Bijective ((stalkAb S x).map (hΘ.comparison.app M))) :
    IsIso (hΘ.comparison.app M) :=
  isIso_of_stalkAb _ fun x ↦ (ConcreteCategory.isIso_iff_bijective _).2 (h x)

/-- The comparison is invertible at the free sheaves on opens. -/
theorem isIso_comparison_freeOn (V : Opens Y) : IsIso (hΘ.comparison.app (freeOn R V)) := by
  let F := SheafOfModules.forget R ⋙ hΘ.isLocalAlong.bimodule.sheafTensor
  have hF : IsStalkLocalAlong f F := isStalkLocalAlong_sheafTensor _
  refine hΘ.isIso_comparison_of_stalk _ fun x ↦ ?_
  by_cases hx : f x ∈ V
  · have h₁ := hF (freeOnToUnit R V) x (bijective_stalkAb_freeOnToUnit hx)
    have h₂ := hΘ (freeOnToUnit R V) x (bijective_stalkAb_freeOnToUnit hx)
    rw [← ConcreteCategory.isIso_iff_bijective] at h₁ h₂ ⊢
    have := hΘ.isLocalAlong.isIso_comparison_unit
    have e := congrArg (stalkAb S x).map (hΘ.comparison.naturality (freeOnToUnit R V))
    rw [Functor.map_comp, Functor.map_comp] at e
    have h₃ : IsIso ((stalkAb S x).map (F.map (freeOnToUnit R V)) ≫
        (stalkAb S x).map (hΘ.comparison.app (SheafOfModules.unit R))) :=
      IsIso.comp_isIso' h₁ (Functor.map_isIso _ _)
    rw [e] at h₃
    exact IsIso.of_isIso_comp_right _ ((stalkAb S x).map (Θ.map (freeOnToUnit R V)))
  · have hsub : Subsingleton ((stalkAb R (f x)).obj (freeOn R V)) :=
      AddCommGrpCat.subsingleton_of_isZero (isZero_stalkAb_freeOn hx)
    have h0 : Function.Bijective ((stalkAb R (f x)).map (0 : freeOn R V ⟶ freeOn R V)) :=
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun t ↦ ⟨t, Subsingleton.elim _ _⟩⟩
    have key : ∀ (G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) [G.Additive],
        IsStalkLocalAlong f G → Subsingleton ((stalkAb S x).obj (G.obj (freeOn R V))) := by
      intro G _ hG
      have h := (hG _ x h0).1
      rw [G.map_zero, Functor.map_zero] at h
      exact ⟨fun s t ↦ h rfl⟩
    exact ⟨fun s t _ ↦ @Subsingleton.elim _ (key F hF) s t,
      fun t ↦ ⟨0, @Subsingleton.elim _ (key Θ hΘ) _ t⟩⟩

/-- The comparison is invertible at sums of free sheaves on opens. -/
theorem isIso_comparison_sigma (P : SheafOfModules.{u} R)
    [PreservesColimitsOfShape (Discrete (Σ V : Opens Y, P.val.obj (op V))) Θ] :
    IsIso (hΘ.comparison.app (∐ generators R P)) := by
  have : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.forget R ⋙ hΘ.isLocalAlong.bimodule.sheafTensor) :=
    hΘ.isLocalAlong.bimodule.sheafTensorAdjunction.leftAdjoint_preservesColimits
  exact isIso_app_of_isColimit hΘ.comparison (coproductIsCoproduct (generators R P))
    fun p ↦ hΘ.isIso_comparison_freeOn p.as.1

/-- **Eilenberg and Watts.** A functor local on stalks that preserves cokernels and direct sums is
the tensor product with its bimodule. -/
theorem isIso_comparison [PreservesColimitsOfShape WalkingParallelPair Θ]
    (hsum : ∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) Θ) : IsIso hΘ.comparison := by
  have : PreservesColimitsOfSize.{0, 0}
      (SheafOfModules.forget R ⋙ hΘ.isLocalAlong.bimodule.sheafTensor) :=
    hΘ.isLocalAlong.bimodule.sheafTensorAdjunction.leftAdjoint_preservesColimits
  suffices h : ∀ M, IsIso (hΘ.comparison.app M) from NatIso.isIso_of_isIso_app _
  intro M
  have hiso : ∀ P : SheafOfModules.{u} R, IsIso (hΘ.comparison.app (∐ generators R P)) := fun P ↦
    have := hsum (Σ V : Opens Y, P.val.obj (op V))
    hΘ.isIso_comparison_sigma P
  have := epi_fromGenerators (R := R) M
  have := epi_fromGenerators (R := R) (kernel (fromGenerators R M))
  exact isIso_app_of_epi hΘ.comparison (fromGenerators R M) (fromGenerators R _) (hiso M) (hiso _)

end IsStalkLocalAlong

end ClassicalLanglands

end
