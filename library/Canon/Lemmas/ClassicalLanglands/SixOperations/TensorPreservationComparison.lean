import Canon.Lemmas.Algebra.Homology.HomologyComparison
import Canon.Lemmas.ClassicalLanglands.Koszul.ScalarLocalisation
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationPairing
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact

/-!
# Computing a tensor product with the bidifferential operators by a Koszul complex

Let a ring `Z` map to pairs of operators and to operators on an affine chart as in the pairing
with multiplication, with central `aₗ` whose images form a regular sequence on stalks and cut out
the annihilator of multiplication up to a scalar `η`. Let `Q ⟶ E` be a resolution of a module
over the pairs with projective stalks and `L ⟶ E(U)` a map which is bijective on stalks up to
scalars. Then the homology of the Koszul complex of `L` maps to the sections of the cohomology of
`T ⊗ Q`, and on stalks this is surjective up to the scalars with kernel fixed by `η`.

## Main results

* `ClassicalLanglands.pairingComparison`
* `ClassicalLanglands.pairingComparison_germ`
-/

universe u v

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex TensorProduct

/-- On a projective module a regular element stays regular modulo combinations. -/
theorem Module.Projective.mem_iSup_range_smul {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    [Module A M] [Module.Projective A M] {ι : Type*} (a : ι → A) (b : A)
    (h : ∀ r, b * r ∈ ⨆ l, (AddMonoidHom.mulLeft (a l)).range →
      r ∈ ⨆ l, (AddMonoidHom.mulLeft (a l)).range) {m : M}
    (hm : b • m ∈ ⨆ l, (DistribSMul.toAddMonoidHom M (a l)).range) :
    m ∈ ⨆ l, (DistribSMul.toAddMonoidHom M (a l)).range := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective A M)
  have hc : ∀ y ∈ ⨆ l, (DistribSMul.toAddMonoidHom M (a l)).range, ∀ i,
      s y i ∈ ⨆ l, (AddMonoidHom.mulLeft (a l)).range := fun y hy i => by
    induction hy using AddSubgroup.iSup_induction' with
    | hp l y hy =>
      obtain ⟨z, rfl⟩ := hy
      refine AddSubgroup.mem_iSup_of_mem l ⟨s z i, ?_⟩
      rw [DistribSMul.toAddMonoidHom_apply, map_smul]
      rfl
    | h1 => rw [map_zero]; exact zero_mem _
    | hadd y y' _ _ h₁ h₂ => rw [map_add, Finsupp.add_apply]; exact add_mem h₁ h₂
  have hmem : ∀ i, s m i ∈ ⨆ l, (AddMonoidHom.mulLeft (a l)).range := fun i => h _ (by
    have := hc _ hm i
    rwa [map_smul] at this)
  have e := LinearMap.congr_fun hs m
  rw [LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.id_apply] at e
  rw [← e]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  generalize s m i = r, hmem i = hr
  induction hr using AddSubgroup.iSup_induction' with
  | hp l r hr =>
    obtain ⟨z, rfl⟩ := hr
    exact AddSubgroup.mem_iSup_of_mem l ⟨z • id i, (mul_smul (a l) z (id i)).symm⟩
  | h1 => rw [zero_smul]; exact zero_mem _
  | hadd r r' _ _ h₁ h₂ => rw [add_smul]; exact add_mem h₁ h₂

/-- If `e d - d` is a combination of the `aₗ`, then so is `e • d • q - d • q`. -/
theorem RingHom.smul_smul_sub_eq_sum {R A M : Type*} [Ring R] [Ring A] [AddCommGroup M]
    [Module A M] (g : R →+* A) {e d : R} {ι : Type*} [Fintype ι] (a z : ι → R)
    (h : e * d - d = ∑ l, a l * z l) (q : M) :
    g e • g d • q - g d • q = ∑ l, g (a l) • g (z l) • q := by
  rw [smul_smul, ← map_mul, ← sub_smul, ← map_sub, h, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_smul]

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

open DerivedTensor (stalkObj moduleStalk moduleGerm preservesHomology_moduleStalk)

section Ring

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}
  {x : X.left} (hx : x ∈ U) {Z : Type u} [Ring Z] (τ : Z →+* differentialOperatorsOn X U)

instance preservesZeroMorphisms_operatorSectionsFunctor :
    (operatorSectionsFunctor U τ).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance preservesFiniteLimits_operatorSectionsFunctor :
    PreservesFiniteLimits (operatorSectionsFunctor U τ) := by
  have : PreservesFiniteLimits (SheafOfModules.forget (differentialOperatorSheaf X)) :=
    inferInstance
  have : PreservesFiniteLimits (ModuleCat.restrictScalars.{u}
      (S := (differentialOperatorSheaf X).obj.obj (op U)) τ) :=
    ⟨fun J _ _ => ⟨fun {F} => ModuleCat.preservesLimit_restrictScalars _ F⟩⟩
  have : PreservesFiniteLimits (PresheafOfModules.evaluation.{u} (differentialOperatorSheaf X).obj
      (op U)) := inferInstance
  have h := comp_preservesFiniteLimits
    (PresheafOfModules.evaluation.{u} (differentialOperatorSheaf X).obj
      (op U)) (ModuleCat.restrictScalars.{u} (S := (differentialOperatorSheaf X).obj.obj (op U)) τ)
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ (SheafOfModules.forget _) _ inferInstance h

instance preservesZeroMorphisms_sheafTensor_operatorSections :
    ((bidifferentialBimodule X).sheafTensor ⋙
      operatorSectionsFunctor U τ).PreservesZeroMorphisms := by
  have : (operatorSectionsFunctor U τ).PreservesZeroMorphisms := inferInstance
  exact inferInstance

instance preservesZeroMorphisms_sheafTensor_operatorStalk :
    ((bidifferentialBimodule X).sheafTensor ⋙
      operatorStalkFunctor hx τ).PreservesZeroMorphisms := by
  have : (operatorStalkFunctor hx τ).PreservesZeroMorphisms := inferInstance
  exact inferInstance

end Ring

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} {x : X.left} (hx : x ∈ U) {Z : Type u} [Ring Z]
  (σ : Z →+* BiOperators X U) (τ : Z →+* differentialOperatorsOn X U)

omit [CharZero k] in
theorem preservesHomology_pairSectionsFunctor : (pairSectionsFunctor U σ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      ((DerivedTensor.exact_iff_forall_function_exact S).1 hS (op U))

omit [CharZero k] in
theorem preservesHomology_pairStalkFunctor : (pairStalkFunctor hx σ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS => by
    have := preservesHomology_moduleStalk (R := (biOperatorSheaf X).obj) (y := x)
    exact (ShortComplex.exact_iff_exact_map_forget₂ _).2
      ((ShortComplex.exact_iff_exact_map_forget₂
        (S.map (moduleStalk (biOperatorSheaf X).obj x))).1 (hS.map _))

omit [CharZero k] in
theorem preservesHomology_operatorStalkFunctor : (operatorStalkFunctor hx τ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS => by
    have h := hS.map (SheafOfModules.stalkAb (differentialOperatorSheaf X) x)
    exact (ShortComplex.exact_iff_exact_map_forget₂ _).2 h

variable (hστ : ∀ z, mulPrecomp U (σ z) = bidifferentialPostcomp (τ z) (bidifferentialMul X U))
  {n : ℕ} (a : Fin n → Subring.center Z) (ha : ∀ l, τ (a l : Z) = 0)
  {Q : CochainComplex (PresheafOfModules.{u} (biOperatorSheaf X).obj) ℤ}
  {E : PresheafOfModules.{u} (biOperatorSheaf X).obj}
  (ε : Q ⟶ (single _ (ComplexShape.up ℤ) 0).obj E) [hε : QuasiIso ε]
  {L : ModuleCat.{u} Z} (ν : L ⟶ (pairSectionsFunctor U σ).obj E)

/-- `mul ⊗` in every degree. -/
abbrev mulPairingComplex (Q : CochainComplex (PresheafOfModules.{u}
      (biOperatorSheaf X).obj) ℤ) :
    ((pairSectionsFunctor U σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q ⟶
      (((bidifferentialBimodule X).sheafTensor ⋙
        operatorSectionsFunctor U τ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q :=
  haveI := preservesZeroMorphisms_sheafTensor_operatorSections (U := U) τ
  (NatTrans.mapHomologicalComplex (mulPairingTrans σ τ hστ) (ComplexShape.up ℤ)).app Q

/-- `mul ⊗` on stalks in every degree. -/
abbrev mulPairingStalkComplex (Q : CochainComplex (PresheafOfModules.{u}
      (biOperatorSheaf X).obj) ℤ) :
    ((pairStalkFunctor hx σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q ⟶
      (((bidifferentialBimodule X).sheafTensor ⋙
        operatorStalkFunctor hx τ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q :=
  haveI := preservesZeroMorphisms_sheafTensor_operatorStalk hx τ
  (NatTrans.mapHomologicalComplex (mulPairingStalkTrans hx σ τ hστ) (ComplexShape.up ℤ)).app Q

omit [CharZero k] in
include ha in
/-- Tensoring with multiplication kills the central elements. -/
theorem scalarEnd_comp_mulPairing (l : Fin n) :
    CochainComplex.scalarEnd (a l)
        (((pairSectionsFunctor U σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q) ≫
      mulPairingComplex σ τ hστ Q = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  refine (((mulPairingTrans σ τ hστ).app (Q.X p)).hom.map_smul (a l : Z) m).trans ?_
  exact (congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op U) =>
    r • mulTensor (Q.X p) (le_refl U) m) (ha l)).trans
      (zero_smul ((differentialOperatorSheaf X).obj.obj (op U))
        (mulTensor (Q.X p) (le_refl U) m))

/-- `L ⟶ E(U)` in degree zero. -/
abbrev singleToSections :
    (single (ModuleCat.{u} Z) (ComplexShape.up ℤ) 0).obj L ⟶
      ((pairSectionsFunctor U σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((single _ (ComplexShape.up ℤ) 0).obj E) :=
  (single _ (ComplexShape.up ℤ) 0).map ν ≫
    (singleMapHomologicalComplex (pairSectionsFunctor U σ) (ComplexShape.up ℤ) 0).inv.app E

/-- The homology of the Koszul complex maps to the sections of the cohomology of `T ⊗ Q`. -/
def pairingComparison (i : ℤ) :
    (CochainComplex.scalarCone a ((single (ModuleCat.{u} Z) (ComplexShape.up ℤ) 0).obj L)).homology
        i ⟶
      (operatorSectionsFunctor U τ).obj
        ((((bidifferentialBimodule X).sheafTensor.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          Q).homology i) :=
  haveI := preservesHomology_pairSectionsFunctor σ
  haveI := preservesZeroMorphisms_operatorSectionsFunctor (U := U) τ
  haveI := preservesFiniteLimits_operatorSectionsFunctor (U := U) τ
  haveI : QuasiIso (((pairSectionsFunctor U σ).mapHomologicalComplex _).map ε) := inferInstance
  CochainComplex.coneHomologyComparison a (singleToSections σ ν)
      (((pairSectionsFunctor U σ).mapHomologicalComplex _).map ε)
      (mulPairingComplex σ τ hστ Q)
      (scalarEnd_comp_mulPairing σ τ hστ a ha) i ≫
    ((((bidifferentialBimodule X).sheafTensor.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      Q).sc i).mapHomologyComparison (operatorSectionsFunctor U τ)

set_option maxHeartbeats 800000 in
omit [CharZero k] in
/-- Central elements with images regular on stalks are regular on projective stalks. -/
theorem mem_iSup_range_scalarEnd (K : CochainComplex (PresheafOfModules.{u}
      (biOperatorSheaf X).obj) ℤ) (p : ℤ) [Projective ((moduleStalk _ x).obj (K.X p))]
    (j : Fin n)
    (hreg : ∀ r : biStalk X x, biGerm x U hx (σ (a j : Z)) * r ∈
        ⨆ l : {l // l < j}, (AddMonoidHom.mulLeft (biGerm x U hx (σ (a l.1 : Z)))).range →
      r ∈ ⨆ l : {l // l < j}, (AddMonoidHom.mulLeft (biGerm x U hx (σ (a l.1 : Z)))).range)
    (m : (((pairStalkFunctor hx σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X p)
    (hm : (a j : Z) • m ∈ ⨆ l : {l // l < j}, LinearMap.range
      ((CochainComplex.scalarEnd (a l.1)
        (((pairStalkFunctor hx σ).mapHomologicalComplex _).obj K)).f p).hom) :
    m ∈ ⨆ l : {l // l < j}, LinearMap.range ((CochainComplex.scalarEnd (a l.1)
      (((pairStalkFunctor hx σ).mapHomologicalComplex _).obj K)).f p).hom := by
  have : Module.Projective (DerivedTensor.ringStalk (biOperatorSheaf X).obj x)
      (stalkObj (K.X p) x) :=
    (IsProjective.iff_projective ((moduleStalk _ x).obj (K.X p))).2 ‹_›
  let b : {l // l < j} → DerivedTensor.ringStalk (biOperatorSheaf X).obj x :=
    fun l => biGerm x U hx (σ (a l.1 : Z))
  have h₁ : ∀ y : stalkObj (K.X p) x, y ∈ (⨆ l : {l // l < j},
      LinearMap.range ((CochainComplex.scalarEnd (a l.1)
      (((pairStalkFunctor hx σ).mapHomologicalComplex _).obj K)).f p).hom) →
      y ∈ ⨆ l, (DistribSMul.toAddMonoidHom (stalkObj (K.X p) x) (b l)).range := fun y hy => by
    induction hy using Submodule.iSup_induction' with
    | mem l y hy =>
      obtain ⟨z, rfl⟩ := hy
      exact AddSubgroup.mem_iSup_of_mem l ⟨z, rfl⟩
    | zero => exact zero_mem _
    | add y y' _ _ h h' => exact add_mem h h'
  have h := @Module.Projective.mem_iSup_range_smul _ _ (stalkObj (K.X p) x) _ inferInstance this _ b
    (biGerm x U hx (σ (a j : Z))) hreg _ (h₁ _ hm)
  clear hm
  generalize (show stalkObj (K.X p) x from m) = y at h ⊢
  induction h using AddSubgroup.iSup_induction' with
  | hp l y hy =>
    obtain ⟨z, rfl⟩ := hy
    exact Submodule.mem_iSup_of_mem l ⟨z, rfl⟩
  | h1 => exact Submodule.zero_mem _
  | hadd y y' _ _ h h' => exact Submodule.add_mem _ h h'

omit [CharZero k] in
include ha in
/-- Tensoring with multiplication on stalks kills the central elements. -/
theorem scalarEnd_comp_mulPairingStalk (l : Fin n) :
    CochainComplex.scalarEnd (a l)
        (((pairStalkFunctor hx σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q) ≫
      mulPairingStalkComplex hx σ τ hστ Q = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  refine (((mulPairingStalkTrans hx σ τ hστ).app (Q.X p)).hom.map_smul (a l : Z) m).trans ?_
  exact (congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op U) =>
    DerivedTensor.ringGerm _ x U hx r • mulTensorStalk (Q.X p) hx m) (ha l)).trans
      ((congrArg (· • mulTensorStalk (Q.X p) hx m) (map_zero _)).trans (zero_smul _ _))

omit [CharZero k] in
/-- Tensoring with multiplication commutes with germs in every degree. -/
theorem mulPairingComplex_germ :
    mulPairingComplex σ τ hστ Q ≫
        (NatTrans.mapHomologicalComplex (operatorGermTrans hx τ) (ComplexShape.up ℤ)).app
          (((bidifferentialBimodule X).sheafTensor.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            Q) =
      (NatTrans.mapHomologicalComplex (pairGermTrans hx σ) (ComplexShape.up ℤ)).app Q ≫
        mulPairingStalkComplex hx σ τ hστ Q :=
  HomologicalComplex.hom_ext _ _ fun p =>
    NatTrans.congr_app (mulPairingTrans_germ hx σ τ hστ) (Q.X p)

omit [CharZero k] in
/-- The germ of the comparison. -/
theorem operatorGermTrans_pairingComparison (i : ℤ) :
    haveI := preservesHomology_pairSectionsFunctor σ
    haveI := preservesHomology_operatorStalkFunctor hx τ
    haveI := fun K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ =>
      Functor.PreservesHomology.preservesKernel (operatorStalkFunctor hx τ) (K.sc i).g
    let K :=
      ((bidifferentialBimodule X).sheafTensor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q
    ∀ v, (operatorGermTrans hx τ).app _ (pairingComparison σ τ hστ a ha ε ν i v) =
      (K.sc i).mapHomologyComparison (operatorStalkFunctor hx τ) (homologyMap
        ((NatTrans.mapHomologicalComplex (operatorGermTrans hx τ) (ComplexShape.up ℤ)).app K) i
        (CochainComplex.coneHomologyComparison a (singleToSections σ ν)
          (((pairSectionsFunctor U σ).mapHomologicalComplex _).map ε) (mulPairingComplex σ τ hστ Q)
          (scalarEnd_comp_mulPairing σ τ hστ a ha) i v)) := by
  intro K v
  have := preservesHomology_pairSectionsFunctor σ
  have := preservesHomology_operatorStalkFunctor hx τ
  have := preservesZeroMorphisms_operatorSectionsFunctor (U := U) τ
  have := preservesFiniteLimits_operatorSectionsFunctor (U := U) τ
  have := Functor.PreservesHomology.preservesKernel (operatorStalkFunctor hx τ) (K.sc i).g
  exact (congrArg (fun φ : ((K.sc i).map (operatorSectionsFunctor U τ)).homology ⟶
      (operatorStalkFunctor hx τ).obj (K.sc i).homology =>
        φ (CochainComplex.coneHomologyComparison a (singleToSections σ ν)
          (((pairSectionsFunctor U σ).mapHomologicalComplex _).map ε) (mulPairingComplex σ τ hστ Q)
          (scalarEnd_comp_mulPairing σ τ hστ a ha) i v))
      ((K.sc i).mapHomologyComparison_naturality (operatorSectionsFunctor U τ)
        (operatorStalkFunctor hx τ) (operatorGermTrans hx τ))).symm

variable (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (η : Z)

set_option maxHeartbeats 800000 in
include hU c in
/-- A scalar fixing the `f ⊗ 1 - 1 ⊗ f` up to the central elements fixes the kernel. -/
theorem smul_sub_mem_of_mulTensorStalk_eq_zero
    (hdiag : ∀ f : Γ(X.left, U), ∃ z : Fin n → Z,
      σ η * (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f) -
          (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f) =
        ∑ l, σ (a l : Z) * σ (z l))
    (K : CochainComplex (PresheafOfModules.{u} (biOperatorSheaf X).obj) ℤ) (p : ℤ)
    (m : (((pairStalkFunctor hx σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X p)
    (hm : mulTensorStalk (K.X p) hx m = 0) :
    η • m - m ∈ ⨆ l, LinearMap.range ((CochainComplex.scalarEnd (a l)
      (((pairStalkFunctor hx σ).mapHomologicalComplex _).obj K)).f p).hom := by
  let g : BiOperators X U →+* DerivedTensor.ringStalk (biOperatorSheaf X).obj x := biGerm x U hx
  suffices h' : ∀ y : stalkObj (K.X p) x, y ∈ _ → (show
      (((pairStalkFunctor hx σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X p from
        g (σ η) • y - y) ∈ _ from h' m (mem_of_mulTensorStalk_eq_zero hU c hx (K.X p) m hm)
  intro y h
  induction h using AddSubgroup.iSup_induction' with
  | hp f y hy =>
    obtain ⟨q, rfl⟩ := hy
    obtain ⟨z, hz⟩ := hdiag f
    refine (congrArg (fun t : (((pairStalkFunctor hx σ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).X p => t ∈ _) (g.smul_smul_sub_eq_sum (fun l => σ (a l : Z))
      (fun l => σ (z l)) hz (show stalkObj (K.X p) x from q))).mpr ?_
    exact Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem l
      ⟨show (((pairStalkFunctor hx σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X p from
        g (σ (z l)) • (show stalkObj (K.X p) x from q), rfl⟩
  | h1 =>
    refine (congrArg (fun t : (((pairStalkFunctor hx σ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).X p => t ∈ _)
      ((congrArg (· - (0 : stalkObj (K.X p) x)) (smul_zero _)).trans
      (sub_zero _))).mpr ?_
    exact Submodule.zero_mem _
  | hadd y y' _ _ h h' =>
    refine (congrArg (fun t : (((pairStalkFunctor hx σ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).X p => t ∈ _)
      ((congrArg (· - (y + y')) (smul_add (g (σ η)) y y')).trans
      (add_sub_add_comm _ _ _ _))).mpr ?_
    exact Submodule.add_mem _ h h'

variable (S : Submonoid Z)

set_option maxHeartbeats 800000 in
omit [CharZero k] in
/-- Bijectivity up to scalars in degree zero gives it in every degree. -/
theorem bijectiveUpTo_singleToSections
    (hν : CochainComplex.BijectiveUpTo S (ν ≫ (pairGermTrans hx σ).app E)) (p : ℤ) :
    CochainComplex.BijectiveUpTo S ((singleToSections σ ν ≫
      (NatTrans.mapHomologicalComplex (pairGermTrans hx σ) (ComplexShape.up ℤ)).app
        ((single _ (ComplexShape.up ℤ) 0).obj E)).f p) := by
  by_cases hp : p = 0
  · subst hp
    let e₁ := singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) L
    let e₂ := (pairStalkFunctor hx σ).mapIso (singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) E)
    have h : (singleToSections σ ν ≫ (NatTrans.mapHomologicalComplex (pairGermTrans hx σ)
        (ComplexShape.up ℤ)).app ((single _ (ComplexShape.up ℤ) 0).obj E)).f 0 =
        e₁.hom ≫ (ν ≫ (pairGermTrans hx σ).app E) ≫ e₂.inv := by
      simp [e₁, e₂, single_map_f_self, singleMapHomologicalComplex_inv_app_self]
      refine congrArg (fun t => e₁.hom ≫ ν ≫ t) ?_
      refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
      refine (Iso.inv_hom_id_assoc _ _).trans ?_
      exact (pairGermTrans hx σ).naturality (singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) E).inv
    rw [h]
    obtain ⟨h₁, h₂⟩ := hν
    obtain ⟨b₁, b₁'⟩ := (ConcreteCategory.isIso_iff_bijective e₁.hom).1 inferInstance
    obtain ⟨b₂, b₂'⟩ := (ConcreteCategory.isIso_iff_bijective e₂.inv).1 inferInstance
    refine ⟨fun y => ?_, fun m hm => ?_⟩
    · obtain ⟨y, rfl⟩ := b₂' y
      obtain ⟨s, hs, v, hv⟩ := h₁ y
      obtain ⟨w, rfl⟩ := b₁' v
      exact ⟨s, hs, w, (congrArg e₂.inv hv).trans (map_smul e₂.inv.hom s y)⟩
    · obtain ⟨s, hs, hsm⟩ := h₂ (e₁.hom m) (b₂ (hm.trans (map_zero e₂.inv.hom).symm))
      exact ⟨s, hs, b₁ ((map_smul e₁.hom.hom s m).trans (hsm.trans (map_zero e₁.hom.hom).symm))⟩
  · have h₁ := isZero_single_obj_X (ComplexShape.up ℤ) (0 : ℤ) L p hp
    have h₂ := (pairStalkFunctor hx σ).map_isZero
      (isZero_single_obj_X (ComplexShape.up ℤ) (0 : ℤ) E p hp)
    have := ModuleCat.subsingleton_of_isZero h₁
    have : Subsingleton ((((pairStalkFunctor hx σ).mapHomologicalComplex _).obj
        ((single _ (ComplexShape.up ℤ) 0).obj E)).X p) := ModuleCat.subsingleton_of_isZero h₂
    exact ⟨fun y => ⟨1, one_mem _, 0, Subsingleton.elim (α := _) _ _⟩,
      fun m _ => ⟨1, one_mem _, Subsingleton.elim (α := _) _ _⟩⟩

omit [CharZero k] in
/-- An element killed by `τ` kills the stalks of sheaves of `D_X`-modules. -/
theorem operatorStalk_smul_eq_zero {z : Z} (hz : τ z = 0)
    (P : SheafOfModules.{u} (differentialOperatorSheaf X))
    (y : (operatorStalkFunctor hx τ).obj P) : z • y = 0 :=
  (congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op U) =>
    DerivedTensor.ringGerm _ x U hx r • (show stalkObj P.val x from y)) hz).trans
      ((congrArg (· • (show stalkObj P.val x from y)) (RingHom.map_zero _)).trans
        (zero_smul _ (show stalkObj P.val x from y)))

include hU c in
/-- The localisation of the comparison in homology. -/
theorem coneHomologyComparison_germ [∀ p, Projective ((moduleStalk _ x).obj (Q.X p))]
    (hS : ∀ s ∈ S, ∀ t ∈ S, Commute s t)
    (hν : CochainComplex.BijectiveUpTo S (ν ≫ (pairGermTrans hx σ).app E))
    (hreg : ∀ (j : Fin n) (r : biStalk X x), biGerm x U hx (σ (a j : Z)) * r ∈
        ⨆ l : {l // l < j}, (AddMonoidHom.mulLeft (biGerm x U hx (σ (a l.1 : Z)))).range →
      r ∈ ⨆ l : {l // l < j}, (AddMonoidHom.mulLeft (biGerm x U hx (σ (a l.1 : Z)))).range)
    (hη : τ η = 0)
    (hdiag : ∀ f : Γ(X.left, U), ∃ z : Fin n → Z,
      σ η * (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f) -
          (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f) =
        ∑ l, σ (a l : Z) * σ (z l)) (i : ℤ) :
    haveI := preservesHomology_pairSectionsFunctor σ
    let γ := (NatTrans.mapHomologicalComplex (operatorGermTrans hx τ) (ComplexShape.up ℤ)).app
      (((bidifferentialBimodule X).sheafTensor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q)
    let Ψ := CochainComplex.coneHomologyComparison a (singleToSections σ ν)
      (((pairSectionsFunctor U σ).mapHomologicalComplex _).map ε) (mulPairingComplex σ τ hστ Q)
      (scalarEnd_comp_mulPairing σ τ hστ a ha) i
    (∀ y, ∃ s ∈ S, ∃ v, homologyMap γ i (Ψ v) = s • y) ∧
      ∀ v, homologyMap γ i (Ψ v) = 0 → ∃ s ∈ S, s • η • v = s • v := by
  intro γ Ψ
  have := preservesHomology_pairSectionsFunctor σ
  have := preservesHomology_pairStalkFunctor hx σ
  exact CochainComplex.coneHomologyComparison_localisation (S := S) a
    (singleToSections σ ν) (((pairSectionsFunctor U σ).mapHomologicalComplex _).map ε)
    (mulPairingComplex σ τ hστ Q) (scalarEnd_comp_mulPairing σ τ hστ a ha)
    ((NatTrans.mapHomologicalComplex (pairGermTrans hx σ) (ComplexShape.up ℤ)).app
      ((single _ (ComplexShape.up ℤ) 0).obj E))
    (((pairStalkFunctor hx σ).mapHomologicalComplex _).map ε)
    (mulPairingStalkComplex hx σ τ hστ Q) (scalarEnd_comp_mulPairingStalk hx σ τ hστ a ha)
    ((NatTrans.mapHomologicalComplex (pairGermTrans hx σ) (ComplexShape.up ℤ)).app Q) γ
    ((NatTrans.mapHomologicalComplex (pairGermTrans hx σ) (ComplexShape.up ℤ)).naturality ε).symm
    (mulPairingComplex_germ hx σ τ hστ) hS η (bijectiveUpTo_singleToSections hx σ ν S hν)
    (fun p j m hm => mem_iSup_range_scalarEnd hx σ a Q p j (hreg j) m hm)
    (fun p => surjective_mulTensorStalk hU c hx (Q.X p))
    (fun p m hm => smul_sub_mem_of_mulTensorStalk_eq_zero hx σ a hU c η hdiag Q p m hm)
    (fun p y => operatorStalk_smul_eq_zero hx τ hη
      ((bidifferentialBimodule X).sheafTensor.obj (Q.X p)) y) i

set_option maxHeartbeats 800000 in
include hU c in
/-- **On stalks the comparison is surjective up to the scalars and `η` fixes its kernel.** -/
theorem pairingComparison_germ [∀ p, Projective ((moduleStalk _ x).obj (Q.X p))]
    (hS : ∀ s ∈ S, ∀ t ∈ S, Commute s t)
    (hν : CochainComplex.BijectiveUpTo S (ν ≫ (pairGermTrans hx σ).app E))
    (hreg : ∀ (j : Fin n) (r : biStalk X x), biGerm x U hx (σ (a j : Z)) * r ∈
        ⨆ l : {l // l < j}, (AddMonoidHom.mulLeft (biGerm x U hx (σ (a l.1 : Z)))).range →
      r ∈ ⨆ l : {l // l < j}, (AddMonoidHom.mulLeft (biGerm x U hx (σ (a l.1 : Z)))).range)
    (hη : τ η = 0)
    (hdiag : ∀ f : Γ(X.left, U), ∃ z : Fin n → Z,
      σ η * (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f) -
          (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f) =
        ∑ l, σ (a l : Z) * σ (z l)) (i : ℤ) :
    (∀ y, ∃ s ∈ S, ∃ v, (operatorGermTrans hx τ).app _
        (pairingComparison σ τ hστ a ha ε ν i v) = s • y) ∧
      ∀ v, (operatorGermTrans hx τ).app _ (pairingComparison σ τ hστ a ha ε ν i v) = 0 →
        ∃ s ∈ S, s • η • v = s • v := by
  have := preservesHomology_pairSectionsFunctor σ
  have := preservesHomology_operatorStalkFunctor hx τ
  let K := ((bidifferentialBimodule X).sheafTensor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q
  let Fx := operatorStalkFunctor hx τ
  obtain ⟨h₁, h₂⟩ := coneHomologyComparison_germ hx σ τ hστ a ha ε ν hU c η S hS hν hreg hη hdiag i
  have := Functor.PreservesHomology.preservesKernel Fx (K.sc i).g
  have := Functor.PreservesHomology.preservesCokernel Fx (K.sc i).toCycles
  have := (K.sc i).isIso_mapHomologyComparison Fx
  obtain ⟨hinj, hsur⟩ :=
    (ConcreteCategory.isIso_iff_bijective ((K.sc i).mapHomologyComparison Fx)).1 inferInstance
  let φ := ((K.sc i).mapHomologyComparison Fx).hom
  have hnat := operatorGermTrans_pairingComparison hx σ τ hστ a ha ε ν i
  refine ⟨fun y => ?_, fun v hv => h₂ v (hinj ((hnat v).symm.trans (hv.trans φ.map_zero.symm)))⟩
  obtain ⟨y, rfl⟩ := hsur y
  obtain ⟨s, hs, v, hv⟩ := h₁ y
  exact ⟨s, hs, v, (hnat v).trans ((congrArg φ hv).trans (φ.map_smul s y))⟩

end ClassicalLanglands

end
