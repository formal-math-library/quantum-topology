/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.InvariantAlong
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.KashiwaraEquivalence
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionHolonomic

/-!
# The tensor product with the transfer bimodule is the inverse image

For a morphism `f : X → Y` of smooth schemes and a quasi-coherent D-module `M` on `Y` the module
`D_{X→Y} ⊗ f⁻¹M` receives `M` universally: as an `O`-module it is the pullback of `M`, and a map
over `f` is compatible with vector fields by the chain rule, as `m ↦ 1 ⊗ m` is.

## Main results

* `DifferentialFrame.map_smul_of_closure_generators`
* `DerivedGeometry.DModuleMap.operatorSMul_restrict_app`: the chain rule for a map over `f`.
* `ClassicalLanglands.isUniversal_transferUnit`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n) {M N ι : Type*}
  [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N]

/-- An additive map linear over functions and commuting with the derivations on generators over
the functions is linear over the operators. -/
theorem map_smul_of_closure_generators (g : M →+ N) (hcoeff : ∀ a t, g (Φ.coeff a • t) = Φ.coeff a • g t)
    (u : ι → M) (hu : AddSubgroup.closure (Set.range fun p : R × ι => Φ.coeff p.1 • u p.2) = ⊤)
    (hop : ∀ i j, g (Φ.op i • u j) = Φ.op i • g (u j)) (P : D) (t : M) : g (P • t) = P • g t := by
  refine Φ.map_smul_of_generators g hcoeff (fun i t => ?_) P t
  have ht := hu.ge (AddSubgroup.mem_top t)
  induction ht using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨⟨b, j⟩, rfl⟩ := ht
    dsimp only
    rw [← mul_smul, Φ.op_coeff, add_smul, mul_smul, map_add, hcoeff, hcoeff, hcoeff, hop,
      ← mul_smul (Φ.op i), Φ.op_coeff, add_smul, mul_smul]
  | zero => simp
  | add p q _ _ hp hq => rw [smul_add, map_add, hp, hq, map_add, smul_add]
  | neg p _ hp => rw [smul_neg, map_neg, hp, map_neg, smul_neg]

end DifferentialFrame

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- In coordinates of the target vector fields act on the image of a map over `f` by the chain
rule. -/
theorem _root_.DerivedGeometry.DModuleMap.operatorSMul_restrict_app (φ : DModuleMap f M N)
    {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) {W : X.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
    {v : differentialOperatorsOn X W} (hv : IsVectorField v) (m : DSections M V) :
    operatorSMul N v (restrictDSection N h (φ.app V m)) =
      ∑ l, functionSMul N (v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l)))
        (restrictDSection N h
          (φ.app V (operatorSMul M ((differentialFrameOn Y hV c).op l) m))) := by
  let D (i : Fin n) : differentialOperatorsOn Y V := (differentialFrameOn Y hV c).op i
  have hrep : RepresentsDerivative M V m c.coord fun i => operatorSMul M (D i) m := by
    intro U' hU' v' hv'
    refine (congrArg (fun P => operatorSMul M P (restrictDSection M hU' m))
      (vectorField_eq_sum hV c hU' hv')).trans ?_
    refine (Finset.sum_smul (R := (differentialOperatorSheaf Y).obj.obj (op U'))).trans
      (Finset.sum_congr rfl fun l _ => ?_)
    refine (mul_smul (α := (differentialOperatorSheaf Y).obj.obj (op U')) _ _ _).trans ?_
    exact congrArg (functionSMul M _) (restrictDSection_operatorSMul hU' (D l) m).symm
  refine (φ.app_derivative V m _ _ hrep W h v hv).trans (Finset.sum_congr rfl fun l _ => ?_)
  refine congrArg (fun a => functionSMul N (v.1 ⟨W, le_rfl⟩ a) _) ?_
  rw [Scheme.Hom.app_eq_appLE]
  exact restrict_pullbackSections f le_rfl h (c.coord l)

variable [Smooth Y.hom] [Smooth X.hom]

omit [Smooth X.hom] in
/-- A map of the underlying modules out of the inverse image that extends a map over `f` commutes
with the operators of a chart over a chart. -/
theorem map_operatorSMul_of_extends_chart (hM : isQuasicoherentDModule Y M) (φ : DModuleMap f M N)
    (g : (forgetAction X).obj (transferPullback f M) ⟶ (forgetAction X).obj N)
    (hg : ∀ {U : Y.left.Opens} {A : X.left.Opens} (h : A ≤ f.left ⁻¹ᵁ U) (m : DSections M U),
      g.app A (transferUnitOn f M h m) = restrictDSection N h (φ.app U m))
    {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) {A : X.left.Opens} (hA : IsAffineOpen A) {d : ℕ}
    (e : CoordinateSystem k Γ(X.left, A) (Fin d)) (h : A ≤ f.left ⁻¹ᵁ V)
    (P : differentialOperatorsOn X A) (t : DSections (transferPullback f M) A) :
    g.app A (operatorSMul (transferPullback f M) P t) = operatorSMul N P (g.app A t) := by
  let gA : dSections (transferPullback f M) A →+ dSections N A := (g.app A).hom
  refine (differentialFrameOn X hA e).map_smul_of_closure_generators gA (fun a t => ?_)
    (fun m : DSections M V => (transferUnitOn f M h m : dSections (transferPullback f M) A)) ?_
    (fun i m => ?_) P t
  · rw [coe_differentialFrameOn_coeff]
    exact Scheme.Modules.Hom.app_smul g a t
  · refine Eq.trans ?_ (closure_range_transferUnitOn f hM hV hA h)
    refine congrArg (fun s => AddSubgroup.closure (Set.range s)) (funext fun p => ?_)
    rw [coe_differentialFrameOn_coeff]
    rfl
  · have hv := fun T => isVectorField_restrictOperators_op hA e (le_refl A) i T
    show g.app A (operatorSMul (transferPullback f M) ((differentialFrameOn X hA e).op i)
      (transferUnitOn f M h m)) = operatorSMul N _ (g.app A (transferUnitOn f M h m))
    rw [operatorSMul_transferUnitOn f hV c h (v := (differentialFrameOn X hA e).op i) hv M m,
      hg h m, φ.operatorSMul_restrict_app f hV c h (v := (differentialFrameOn X hA e).op i) hv m]
    refine (map_sum (g.app A).hom _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    exact (Scheme.Modules.Hom.app_smul g _ _).trans (congrArg (functionSMul N _) (hg h _))

/-- A map of the underlying modules out of the inverse image that extends a map over `f` commutes
with operators. -/
theorem map_operatorSMul_of_extends (hM : isQuasicoherentDModule Y M) (φ : DModuleMap f M N)
    (g : (forgetAction X).obj (transferPullback f M) ⟶ (forgetAction X).obj N)
    (hg : ∀ {U : Y.left.Opens} {A : X.left.Opens} (h : A ≤ f.left ⁻¹ᵁ U) (m : DSections M U),
      g.app A (transferUnitOn f M h m) = restrictDSection N h (φ.app U m))
    {W : X.left.Opens} (P : differentialOperatorsOn X W)
    (s : DSections (transferPullback f M) W) :
    g.app W (operatorSMul (transferPullback f M) P s) = operatorSMul N P (g.app W s) := by
  let T := transferPullback f M
  have hres : ∀ {W A : X.left.Opens} (h : A ≤ W) (t : DSections T W),
      restrictDSection N h (g.app W t) = g.app A (restrictDSection T h t) := fun h t =>
    (ConcreteCategory.congr_hom (g.mapPresheaf.naturality (homOfLE h).op) t).symm
  refine dSections_ext_nhds fun x hx => ?_
  obtain ⟨V, hxV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
  obtain ⟨A, hxA, hAW, hA, d, ⟨e⟩⟩ :=
    exists_coordinateSystem_le (Y := X) (show x ∈ W ⊓ f.left ⁻¹ᵁ V from ⟨hx, hxV⟩)
  have h₁ : A ≤ W := hAW.trans inf_le_left
  have h₂ : A ≤ f.left ⁻¹ᵁ V := hAW.trans inf_le_right
  refine ⟨A, h₁, hxA, ?_⟩
  refine (hres h₁ _).trans ?_
  refine (congrArg (g.app A) (restrictDSection_operatorSMul h₁ P s)).trans ?_
  refine Eq.trans ?_ (restrictDSection_operatorSMul (M := N) h₁ P (g.app W s)).symm
  refine Eq.trans ?_ (congrArg (operatorSMul N (restrictOperators X h₁ P)) (hres h₁ s)).symm
  exact map_operatorSMul_of_extends_chart f hM φ g hg hV c hA e h₂ _ _

/-- **`m ↦ 1 ⊗ m` is the inverse image.** -/
theorem isUniversal_transferUnit (hM : isQuasicoherentDModule Y M) :
    (transferUnit f M).IsUniversal := by
  intro N φ
  have : ((forgetAction Y).obj M).IsQuasicoherent := hM
  have hiso : IsIso (transferUnit f M).pullbackHom :=
    DModuleMap.isIso_pullbackHom_of_bijective (bijective_stalkBaseChange_transferUnit f M)
  let g := inv (transferUnit f M).pullbackHom ≫ φ.pullbackHom
  have hg : ∀ {U : Y.left.Opens} {A : X.left.Opens} (h : A ≤ f.left ⁻¹ᵁ U) (m : DSections M U),
      g.app A (transferUnitOn f M h m) = restrictDSection N h (φ.app U m) := by
    intro U A h m
    rw [← φ.pullbackHom_app_pullbackSection h m]
    have h' : transferUnitOn f M h m = (transferUnit f M).pullbackHom.app A
        (Scheme.Modules.pullbackSectionHom f.left ((forgetAction Y).obj M) h m) :=
      ((transferUnit f M).pullbackHom_app_pullbackSection h m).trans
        (restrict_transferUnitOn f M le_rfl h m) |>.symm
    rw [h']
    exact congr(($(IsIso.hom_inv_id_assoc (transferUnit f M).pullbackHom φ.pullbackHom)).app A _)
  let gD : transferPullback f M ⟶ N :=
    ⟨PresheafOfModules.homMk g.mapPresheaf fun _ P s =>
      map_operatorSMul_of_extends f hM φ g hg P s⟩
  refine ⟨gD, fun U m => ?_, fun g' hg' => ?_⟩
  · exact (hg le_rfl m).trans (ConcreteCategory.congr_hom (N.val.presheaf.map_id _) _)
  refine SheafOfModules.hom_ext (PresheafOfModules.Hom.ext (funext fun W => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun s => dSections_ext_nhds fun x hx => ?_)
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show f.left x ∈ (⊤ : Y.left.Opens) from trivial)
  obtain ⟨A, hA, hxA, hAW⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ W.unop ⊓ f.left ⁻¹ᵁ V from ⟨hx, hxV⟩)
  have hA₁ : A ≤ W.unop := fun y hy => (hAW hy).1
  have hA₂ : A ≤ f.left ⁻¹ᵁ V := fun y hy => (hAW hy).2
  refine ⟨A, hA₁, hxA, ?_⟩
  refine ((PresheafOfModules.naturality_apply g'.val (homOfLE hA₁).op s).symm.trans ?_).trans
    (PresheafOfModules.naturality_apply gD.val (homOfLE hA₁).op s)
  suffices H : ∀ t : DSections (transferPullback f M) A,
      g'.val.app (op A) t = gD.val.app (op A) t from H _
  intro t
  have ht : t ∈ AddSubgroup.closure _ :=
    (closure_range_transferUnitOn f hM hV hA hA₂).ge (AddSubgroup.mem_top t)
  induction ht using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨⟨b, m⟩, rfl⟩ := ht
    refine ((g'.val.app (op A)).hom.map_smul _ _).trans
      (Eq.trans ?_ ((gD.val.app (op A)).hom.map_smul _ _).symm)
    refine congrArg _ (Eq.trans ?_ (hg hA₂ m).symm)
    rw [← restrict_transferUnitOn f M le_rfl hA₂ m]
    exact (PresheafOfModules.naturality_apply g'.val (homOfLE hA₂).op _).trans
      (congrArg (restrictDSection N hA₂) (hg' V m))
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq]
  | neg p _ hp => rw [map_neg, map_neg, hp]

end ClassicalLanglands

end
