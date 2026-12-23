/-
External products commute with direct sums.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductAssoc
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Reindex
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# External products commute with direct sums

On a product of opens the sections of weight `k` of an external product are the sums of the
tensor products of sections with weights adding up to `k`, so external products commute with
arbitrary direct sums in each variable.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.External.weightTmul`: the tensor of two sections.
* the instances that `externalProduct X Y` preserves direct sums in each variable.
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Limits TensorProduct DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

namespace External

variable (M : X.Modules) (N : Y.Modules)

/-- The tensor of two sections with weights adding up to that of `A`. -/
def weightTmul (A : (X.prod Y).Site) {i j : ℤ} (h : i + j = A.wt) :
    M.obj.obj (⟨A.pos.1, i⟩ : X.Site) →ₗ[ℂ]
      N.obj.obj (⟨A.pos.2, j⟩ : Y.Site) →ₗ[ℂ] weightPart M N A :=
  LinearMap.mk₂ ℂ
    (fun x y => ⟨totOf M A.pos.1 i x ⊗ₜ[ℂ] totOf N A.pos.2 j y,
      Submodule.subset_span ⟨i, j, x, y, h, rfl⟩⟩)
    (fun x x' y => Subtype.ext (by simp [TensorProduct.add_tmul]))
    (fun c x y => Subtype.ext (by simp [TensorProduct.smul_tmul']))
    (fun x y y' => Subtype.ext (by simp [TensorProduct.tmul_add]))
    (fun c x y => Subtype.ext (by simp [TensorProduct.tmul_smul]))

theorem coe_weightTmul (A : (X.prod Y).Site) {i j : ℤ} (h : i + j = A.wt)
    (x : M.obj.obj (⟨A.pos.1, i⟩ : X.Site)) (y : N.obj.obj (⟨A.pos.2, j⟩ : Y.Site)) :
    (weightTmul M N A h x y).1 = totOf M A.pos.1 i x ⊗ₜ[ℂ] totOf N A.pos.2 j y :=
  rfl

/-- Linear maps from a weight part agree if they do on tensors of sections. -/
theorem weightPart_ext {A : (X.prod Y).Site} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {f g : weightPart M N A →ₗ[ℂ] W}
    (h : ∀ i j (hij : i + j = A.wt) x y,
      f (weightTmul M N A hij x y) = g (weightTmul M N A hij x y)) : f = g := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, hz⟩ := z
  induction hz using Submodule.span_induction with
  | zero => exact (map_zero f).trans (map_zero g).symm
  | add a b ha hb ha' hb' =>
    exact (map_add f ⟨a, ha⟩ ⟨b, hb⟩).trans
      ((congrArg₂ (· + ·) ha' hb').trans (map_add g ⟨a, ha⟩ ⟨b, hb⟩).symm)
  | smul c a ha ha' =>
    exact (map_smul f c ⟨a, ha⟩).trans ((congrArg (c • ·) ha').trans (map_smul g c ⟨a, ha⟩).symm)
  | mem a ha =>
    obtain ⟨i, j, x, y, hij, rfl⟩ := ha
    exact h i j hij x y

variable {M N} {N' : Y.Modules}

theorem map_weightTmul (ψ : N ⟶ N') (A : (X.prod Y).Site) {i j : ℤ} (h : i + j = A.wt)
    (x : M.obj.obj (⟨A.pos.1, i⟩ : X.Site)) (y : N.obj.obj (⟨A.pos.2, j⟩ : Y.Site)) :
    (map (𝟙 M) ψ).hom.app A (weightTmul M N A h x y) =
      weightTmul M N' A h x (ψ.hom.app _ y) :=
  Subtype.ext (pairTotMap_totOf (𝟙 M) ψ A.pos i j x y)

end External

open External

section Colimit

variable {J : Type} {K : Discrete J ⥤ Y.Modules} {c : Cocone K} (M : X.Modules)
  (hc : ∀ B : Y.Site, IsColimit ((RightModule.valueAt ℂ B).mapCocone c)) (A : (X.prod Y).Site)
  (s : Cocone (K ⋙ (externalProduct X Y).obj M ⋙ RightModule.valueAt ℂ A))

/-- A leg of a cocone on the external products, on their weight part. -/
def coconeLeg (b : Discrete J) : weightPart M (K.obj b) A →ₗ[ℂ] s.pt :=
  (s.ι.app b).hom

/-- The cocone on one value of the modules of a direct sum. -/
def externalCocone {i j : ℤ} (h : i + j = A.wt) (x : M.obj.obj (⟨A.pos.1, i⟩ : X.Site)) :
    Cocone (K ⋙ RightModule.valueAt ℂ (⟨A.pos.2, j⟩ : Y.Site)) where
  pt := s.pt
  ι := Discrete.natTrans fun b =>
    ModuleCat.ofHom (coconeLeg M A s b ∘ₗ weightTmul M (K.obj b) A h x)

/-- A cocone on the external products, on tensors with one section. -/
def externalDesc₁ {i j : ℤ} (h : i + j = A.wt) (x : M.obj.obj (⟨A.pos.1, i⟩ : X.Site)) :
    c.pt.obj.obj (⟨A.pos.2, j⟩ : Y.Site) →ₗ[ℂ] s.pt :=
  ((hc _).desc (externalCocone M A s h x)).hom

theorem externalDesc₁_ι {i j : ℤ} (h : i + j = A.wt) (x : M.obj.obj (⟨A.pos.1, i⟩ : X.Site))
    (b : Discrete J) (y : (K.obj b).obj.obj (⟨A.pos.2, j⟩ : Y.Site)) :
    externalDesc₁ M hc A s h x ((c.ι.app b).hom.app _ y) =
      (coconeLeg M A s b ∘ₗ weightTmul M (K.obj b) A h x) y :=
  ConcreteCategory.congr_hom ((hc _).fac (externalCocone M A s h x) b) y

theorem externalDesc₁_ext {j : ℤ} {W : ModuleCat.{0} ℂ}
    {f g : c.pt.obj.obj (⟨A.pos.2, j⟩ : Y.Site) →ₗ[ℂ] W}
    (h : ∀ (b : Discrete J) y, f ((c.ι.app b).hom.app _ y) = g ((c.ι.app b).hom.app _ y))
    (hc : ∀ B : Y.Site, IsColimit ((RightModule.valueAt ℂ B).mapCocone c)) : f = g :=
  congrArg ModuleCat.Hom.hom ((hc _).hom_ext (f := ModuleCat.ofHom f) (f' := ModuleCat.ofHom g)
    fun b => ModuleCat.hom_ext (LinearMap.ext (h b)))

/-- A cocone on the external products, on tensors of sections. -/
def externalDesc₂ {i j : ℤ} (h : i + j = A.wt) :
    M.obj.obj (⟨A.pos.1, i⟩ : X.Site) →ₗ[ℂ]
      c.pt.obj.obj (⟨A.pos.2, j⟩ : Y.Site) →ₗ[ℂ] s.pt where
  toFun := externalDesc₁ M hc A s h
  map_add' x x' := externalDesc₁_ext A (hc := hc) fun b y => by
    rw [LinearMap.add_apply, externalDesc₁_ι, externalDesc₁_ι, externalDesc₁_ι, map_add,
      LinearMap.comp_add, LinearMap.add_apply]
  map_smul' r x := externalDesc₁_ext A (hc := hc) fun b y => by
    rw [RingHom.id_apply, LinearMap.smul_apply, externalDesc₁_ι, externalDesc₁_ι, map_smul,
      LinearMap.comp_smul, LinearMap.smul_apply]

open scoped Classical in
/-- The map from the external product with the direct sum. -/
def externalDesc : weightPart M c.pt A →ₗ[ℂ] s.pt :=
  TensorProduct.lift (DirectSum.toModule ℂ ℤ _ fun i =>
    (DirectSum.toModule ℂ ℤ (M.obj.obj (⟨A.pos.1, i⟩ : X.Site) →ₗ[ℂ] s.pt) fun j =>
      if h : i + j = A.wt then (externalDesc₂ M hc A s h).flip else 0).flip) ∘ₗ
    (weightPart M c.pt A).subtype

theorem externalDesc_weightTmul {i j : ℤ} (h : i + j = A.wt)
    (x : M.obj.obj (⟨A.pos.1, i⟩ : X.Site)) (y : c.pt.obj.obj (⟨A.pos.2, j⟩ : Y.Site)) :
    externalDesc M hc A s (weightTmul M c.pt A h x y) = externalDesc₂ M hc A s h x y := by
  classical
  rw [externalDesc, LinearMap.comp_apply, Submodule.subtype_apply, coe_weightTmul,
    TensorProduct.lift.tmul, DirectSum.toModule_lof, LinearMap.flip_apply,
    DirectSum.toModule_lof, dif_pos h, LinearMap.flip_apply]

/-- The external product with a direct sum is a direct sum, on every value. -/
def isColimitExternalValue :
    IsColimit (((externalProduct X Y).obj M ⋙ RightModule.valueAt ℂ A).mapCocone c) where
  desc s := ModuleCat.ofHom (externalDesc M hc A s)
  fac s b := ModuleCat.hom_ext <| weightPart_ext M (K.obj b) fun i j h x y => by
    show externalDesc M hc A s
      ((map (𝟙 M) (c.ι.app b)).hom.app A (weightTmul M (K.obj b) A h x y)) = _
    refine (congrArg (externalDesc M hc A s) (map_weightTmul (c.ι.app b) A h x y)).trans
      ((externalDesc_weightTmul M hc A s h x _).trans ?_)
    exact externalDesc₁_ι M hc A s h x b y
  uniq s m hm := ModuleCat.hom_ext <| weightPart_ext M c.pt fun i j h x y => by
    show m.hom (weightTmul M c.pt A h x y) = externalDesc M hc A s (weightTmul M c.pt A h x y)
    rw [externalDesc_weightTmul]
    have key : ModuleCat.ofHom (m.hom ∘ₗ weightTmul M c.pt A h x) =
        (hc _).desc (externalCocone M A s h x) :=
      (hc _).uniq (externalCocone M A s h x) _ fun b =>
        ModuleCat.hom_ext (LinearMap.ext fun y => by
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (hm b) (weightTmul M (K.obj b) A h x y))
          exact congrArg m.hom (map_weightTmul (c.ι.app b) A h x y).symm)
    exact ConcreteCategory.congr_hom key y

end Colimit

/-- External products commute with direct sums in the second variable. -/
instance preservesCoproducts_externalProduct_obj (J : Type) (M : X.Modules) :
    PreservesColimitsOfShape (Discrete J) ((externalProduct X Y).obj M) where
  preservesColimit := ⟨fun hc => ⟨isColimitOfReflects
    (IsLinearCopresheaf ℂ (X.prod Y).Site).ι (evaluationJointlyReflectsColimits _ fun A =>
      isColimitExternalValue M (fun _ => isColimitOfPreserves _ hc) A)⟩⟩

/-- External products commute with direct sums in the first variable. -/
instance preservesCoproducts_externalProduct_flip (J : Type) (N : Y.Modules) :
    PreservesColimitsOfShape (Discrete J) ((externalProduct X Y).flip.obj N) :=
  preservesColimitsOfShape_of_natIso (NatIso.ofComponents
    (F := (externalProduct X Y).flip.obj N)
    (G := (externalProduct Y X).obj N ⋙ RightModule.restrict (k := ℂ) (Map.swapFunctor X Y))
    (fun M => ((externalProductSwap X Y).app M).app N)
    fun φ => congrArg (fun t => t.app N) ((externalProductSwap X Y).hom.naturality φ)).symm

end AlgebraicGeometry.GradedRingDiagram

end
