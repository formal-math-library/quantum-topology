/-
The bar complex of a bimodule with free values.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Derived
import Canon.Lemmas.Algebra.Homology.TotalisationQuasiIso
import Canon.Lemmas.Algebra.Homology.TotalisationTermwise
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly

/-!
# The bar complex of a bimodule with free values

The tensor product `M ⊗_C K` with a bimodule is the cokernel of the first differential of the bar
complex.  If at each object `B` of `D` the left module `A ↦ K A B` is free, the bar complex is
contracted at `B` onto it, so it is exact in the module and the derived tensor product is the
tensor product applied termwise, for complexes bounded or not.

## Main definitions

* `CategoryTheory.Linear.RightModule.tensorWith`: the tensor product with a bimodule.
* `CategoryTheory.Linear.RightModule.HasFreeValues`: the values of a bimodule are free.

## Main results

* `CategoryTheory.Linear.RightModule.quasiIso_barToTensor`
* `CategoryTheory.Linear.RightModule.derivedTotalisationBarIso`
-/

universe v

open CategoryTheory Limits TensorProduct DirectSum ZeroObject ComplexShape

noncomputable section

namespace CategoryTheory.Linear.RightModule

open AugmentedResolution (power)

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  (K : PreBimodule k C D) [IsLinearBimodule K]

/-- The relations of the tensor product: the action less the action on the module. -/
abbrev tensorRel (M : RightModule k C) :
    (bimoduleSum K).obj ((freeCover k C).obj M) ⟶ (bimoduleSum K).obj M :=
  actMap K M - (bimoduleSum K).map (AugmentedResolution.aug (freeCounit k C) M)

theorem tensorRel_naturality {M N : RightModule k C} (φ : M ⟶ N) :
    (bimoduleSum K).map ((freeCover k C).map φ) ≫ tensorRel K N =
      tensorRel K M ≫ (bimoduleSum K).map φ :=
  map_comp_actMap_sub K φ (AugmentedResolution.map_comp_aug (freeCounit k C) φ)

/-- **The tensor product with a bimodule.** -/
def tensorWith : RightModule k C ⥤ RightModule k D where
  obj M := cokernel (tensorRel K M)
  map φ := cokernel.map _ _ _ _ (tensorRel_naturality K φ).symm
  map_id M := coequalizer.hom_ext (by simp [cokernel.map])
  map_comp φ ψ := coequalizer.hom_ext (by simp [cokernel.map])

/-- The projection to the tensor product. -/
def tensorProj : bimoduleSum K ⟶ tensorWith K where
  app M := cokernel.π (tensorRel K M)
  naturality _ _ _ := (cokernel.π_desc _ _ _).symm

instance (M : RightModule k C) : Epi ((tensorProj K).app M) :=
  inferInstanceAs (Epi (cokernel.π (tensorRel K M)))

theorem tensorRel_comp_tensorProj (M : RightModule k C) :
    tensorRel K M ≫ (tensorProj K).app M = 0 :=
  cokernel.condition _

instance : (tensorWith K).Additive where
  map_add {M N φ ψ} := (cancel_epi ((tensorProj K).app M)).1 <| by
    rw [Preadditive.comp_add]
    erw [← (tensorProj K).naturality, ← (tensorProj K).naturality, ← (tensorProj K).naturality]
    rw [(bimoduleSum K).map_add, Preadditive.add_comp]

/-- The projection, out of the bar complex in degree zero. -/
def barProj (M : RightModule k C) : ((bar K).obj M).X 0 ⟶ (tensorWith K).obj M :=
  (tensorProj K).app M

theorem barProj_naturality {M N : RightModule k C} (φ : M ⟶ N) :
    ((bar K).map φ).f 0 ≫ barProj K N = barProj K M ≫ (tensorWith K).map φ :=
  (tensorProj K).naturality φ

theorem bar_d_comp_barProj (M : RightModule k C) :
    ((bar K).obj M).d (-1) 0 ≫ barProj K M = 0 :=
  (congrArg (fun g => g ≫ (tensorProj K).app M)
    (CochainComplex.of_d (barObj K M) (barD K M) (-1))).trans (tensorRel_comp_tensorProj K M)

/-- The augmentation of the bar complex to the tensor product in degree zero. -/
def barToTensor : bar K ⟶ tensorWith K ⋙ HomologicalComplex.single _ (up ℤ) 0 where
  app M := HomologicalComplex.mkHomToSingle (barProj K M) fun i hi => by
    obtain rfl : i = -1 := by
      have h : i + 1 = 0 := hi
      omega
    exact bar_d_comp_barProj K M
  naturality M N φ := HomologicalComplex.to_single_hom_ext <| by
    simp [HomologicalComplex.mkHomToSingle_f, HomologicalComplex.single_map_f_self,
      reassoc_of% (barProj_naturality K φ)]

/-- **The values of the bimodule are free**: at every object `B` of `D` the left module
`A ↦ K A B` is free on some family of elements. -/
class HasFreeValues : Prop where
  exists_basis : ∀ B : D, ∃ (ι : Type v) (_ : DecidableEq ι) (a : ι → C)
      (u : ∀ i, (K.obj (Opposite.op (a i))).obj.obj B),
    ∀ A : C, Function.Bijective (DirectSum.toModule k ι ((K.obj (Opposite.op A)).obj.obj B)
      fun i => (leftActLin K A (a i) B).comp ((TensorProduct.mk k _ _).flip (u i)))

section Split

variable {B : D} {ι : Type v} [DecidableEq ι] {a : ι → C}
  (e : ∀ A : C, (⨁ i, (A ⟶ a i)) ≃ₗ[k] (K.obj (Opposite.op A)).obj.obj B)
  (u : ∀ i, (K.obj (Opposite.op (a i))).obj.obj B)
  (X : RightModule k C)

open scoped Classical in
/-- Moving the coefficient of a free value to the module. -/
def coordSplit :
    ((bimoduleSum K).obj X).obj.obj B →ₗ[k]
      ((bimoduleSum K).obj ((freeCover k C).obj X)).obj.obj B :=
  DirectSum.toModule k C _ fun A =>
    DirectSum.toModule k ι _ (fun i =>
        incl (fun A => K.obj (Opposite.op A)) ((freeCover k C).obj X) (a i) B ∘ₗ
          (TensorProduct.mk k _ _).flip (u i) ∘ₗ incl (corep k) X A (a i)) ∘ₗ
      (TensorProduct.directSumRight k k (X.obj.obj A) fun i => (A ⟶ a i)).toLinearMap ∘ₗ
        (e A).symm.toLinearMap.lTensor (X.obj.obj A)

variable {e u}
  (he : ∀ (A : C) (i : ι) (f : A ⟶ a i),
    e A (DirectSum.lof k ι _ i f) = (K.map f.op).hom.app B (u i))

include he

omit [IsLinearBimodule K] in
theorem coordSplit_incl (A : C) (i : ι) (f : A ⟶ a i) (x : X.obj.obj A) :
    coordSplit K e u X (incl _ X A B (x ⊗ₜ (K.map f.op).hom.app B (u i))) =
      incl _ ((freeCover k C).obj X) (a i) B (incl (corep k) X A (a i) (x ⊗ₜ f) ⊗ₜ u i) := by
  classical
  rw [← he A i f]
  unfold coordSplit
  show DirectSum.toModule k C _ _ (DirectSum.lof k C _ A _) = _
  rw [DirectSum.toModule_lof]
  show DirectSum.toModule k ι _ _ (TensorProduct.directSumRight k k (X.obj.obj A)
    (fun i => (A ⟶ a i))
    (x ⊗ₜ (e A).symm (e A (DirectSum.lof k ι _ i f)))) = _
  erw [LinearEquiv.symm_apply_apply, TensorProduct.directSumRight_tmul_lof, DirectSum.toModule_lof]
  rfl

omit [IsLinearBimodule K] in
/-- Maps out of a sum agree if they do on the generators of the free values. -/
theorem freeValues_hom_ext {W : Type v} [AddCommGroup W] [Module k W]
    {φ ψ : ((bimoduleSum K).obj X).obj.obj B →ₗ[k] W}
    (h : ∀ (A : C) (i : ι) (f : A ⟶ a i) (x : X.obj.obj A),
      φ (incl _ X A B (x ⊗ₜ (K.map f.op).hom.app B (u i))) =
        ψ (incl _ X A B (x ⊗ₜ (K.map f.op).hom.app B (u i)))) : φ = ψ := by
  classical
  refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
  obtain ⟨c, rfl⟩ := (e A).surjective y
  induction c using DirectSum.induction_on with
  | zero => simp
  | of i f =>
    rw [← DirectSum.lof_eq_of k, he A i f]
    exact h A i f x
  | add c c' hc hc' => simp only [map_add, TensorProduct.tmul_add, hc, hc']

omit [IsLinearBimodule K] in
/-- The splitting is natural. -/
theorem coordSplit_naturality {Y : RightModule k C} (φ : X ⟶ Y) :
    coordSplit K e u Y ∘ₗ (((bimoduleSum K).map φ).hom.app B).hom =
      (((bimoduleSum K).map ((freeCover k C).map φ)).hom.app B).hom ∘ₗ coordSplit K e u X := by
  refine freeValues_hom_ext K X he fun A i f x => ?_
  show coordSplit K e u Y (((bimoduleSum K).map φ).hom.app B
      (incl _ X A B (x ⊗ₜ (K.map f.op).hom.app B (u i)))) =
    ((bimoduleSum K).map ((freeCover k C).map φ)).hom.app B
      (coordSplit K e u X (incl _ X A B (x ⊗ₜ (K.map f.op).hom.app B (u i))))
  erw [familySum_map_app_incl, coordSplit_incl K Y he, coordSplit_incl K X he,
    familySum_map_app_incl, familySum_map_app_incl]

/-- It splits the action. -/
theorem actAt_coordSplit : actAt K X B ∘ₗ coordSplit K e u X = LinearMap.id := by
  refine freeValues_hom_ext K X he fun A i f x => ?_
  show actAt K X B (coordSplit K e u X (incl _ X A B (x ⊗ₜ (K.map f.op).hom.app B (u i)))) = _
  erw [coordSplit_incl K X he, actAt_incl]
  rfl

/-- It commutes with the action up to the action on the module. -/
theorem coordSplit_actAt :
    coordSplit K e u X ∘ₗ actAt K X B =
      (((bimoduleSum K).map ((freeCounit k C).app ((freeCover k C).obj X))).hom.app B).hom ∘ₗ
        coordSplit K e u ((freeCover k C).obj X) := by
  classical
  refine freeValues_hom_ext K _ he fun A i g z => ?_
  have key : (coordSplit K e u X ∘ₗ actAt K X B ∘ₗ
        incl _ ((freeCover k C).obj X) A B) ∘ₗ
        (TensorProduct.mk k _ _).flip ((K.map g.op).hom.app B (u i)) =
      (incl _ ((freeCover k C).obj X) (a i) B ∘ₗ (TensorProduct.mk k _ _).flip (u i)) ∘ₗ
        (((freeCover k C).obj X).obj.map g).hom := by
    refine DirectSum.linearMap_ext k fun A' => TensorProduct.ext' fun x f => ?_
    show coordSplit K e u X (actAt K X B (incl _ _ A B (incl (corep k) X A' A (x ⊗ₜ f) ⊗ₜ _))) =
      incl _ ((freeCover k C).obj X) (a i) B
        (((freeCover k C).obj X).obj.map g (incl (corep k) X A' A (x ⊗ₜ f)) ⊗ₜ u i)
    change A' ⟶ A at f
    refine (congrArg (coordSplit K e u X) ((actAt_incl K X A' A B x f _).trans
      (congrArg (fun y => incl _ X A' B (x ⊗ₜ y)) (ConcreteCategory.congr_hom
          (congrArg (fun φ => φ.hom.app B) (K.map_comp g.op f.op)) (u i)).symm))).trans ?_
    refine (coordSplit_incl K X he A' i (f ≫ g) x).trans ?_
    erw [familySum_map_incl]
    rfl
  show coordSplit K e u X (actAt K X B (incl _ _ A B (z ⊗ₜ (K.map g.op).hom.app B (u i)))) =
    ((bimoduleSum K).map ((freeCounit k C).app ((freeCover k C).obj X))).hom.app B
      (coordSplit K e u ((freeCover k C).obj X)
        (incl _ _ A B (z ⊗ₜ (K.map g.op).hom.app B (u i))))
  refine (LinearMap.congr_fun key z).trans ?_
  erw [coordSplit_incl K _ he, familySum_map_app_incl, freeCounit_app_incl]
  rfl

end Split

variable [HasFreeValues K]

/-- The bar complex has a splitting at every object, natural in the module. -/
theorem exists_split (B : D) :
    ∃ s : ∀ X : RightModule k C, (valueAt k B).obj ((bimoduleSum K).obj X) ⟶
        (valueAt k B).obj ((bimoduleSum K).obj ((freeCover k C).obj X)),
      (∀ {X Y : RightModule k C} (φ : X ⟶ Y), (valueAt k B).map ((bimoduleSum K).map φ) ≫ s Y =
        s X ≫ (valueAt k B).map ((bimoduleSum K).map ((freeCover k C).map φ))) ∧
      (∀ X, s X ≫ (valueAt k B).map (actMap K X) = 𝟙 _) ∧
      ∀ X, (valueAt k B).map (actMap K X) ≫ s X = s ((freeCover k C).obj X) ≫
        (valueAt k B).map ((bimoduleSum K).map ((freeCounit k C).app ((freeCover k C).obj X))) := by
  classical
  obtain ⟨ι, _, a, u, hu⟩ := HasFreeValues.exists_basis (K := K) B
  let e : ∀ A : C, (⨁ i, (A ⟶ a i)) ≃ₗ[k] (K.obj (Opposite.op A)).obj.obj B :=
    fun A => LinearEquiv.ofBijective _ (hu A)
  have he : ∀ (A : C) (i : ι) (f : A ⟶ a i),
      e A (DirectSum.lof k ι _ i f) = (K.map f.op).hom.app B (u i) := fun A i f => by
    show DirectSum.toModule k ι _ _ (DirectSum.lof k ι (fun i => A ⟶ a i) i f) = _
    rw [DirectSum.toModule_lof]
    rfl
  exact ⟨fun X => ModuleCat.ofHom (coordSplit K e u X),
    fun {X Y} φ => ModuleCat.hom_ext (coordSplit_naturality K X he φ),
    fun X => ModuleCat.hom_ext (actAt_coordSplit K X he),
    fun X => ModuleCat.hom_ext (coordSplit_actAt K X he)⟩

section Contract

variable (B : D)

/-- The relations split off a natural idempotent. -/
theorem exists_split_tensorRel :
    ∃ (s : ∀ X : RightModule k C, (valueAt k B).obj ((bimoduleSum K).obj X) ⟶
        (valueAt k B).obj ((bimoduleSum K).obj ((freeCover k C).obj X)))
      (p : ∀ X : RightModule k C, (valueAt k B).obj ((bimoduleSum K).obj X) ⟶
        (valueAt k B).obj ((bimoduleSum K).obj X)),
      (∀ {X Y : RightModule k C} (φ : X ⟶ Y), (valueAt k B).map ((bimoduleSum K).map φ) ≫ p Y =
        p X ≫ (valueAt k B).map ((bimoduleSum K).map φ)) ∧
      (∀ X, s X ≫ (valueAt k B).map (tensorRel K X) + p X = 𝟙 _) ∧
      (∀ X, (valueAt k B).map (tensorRel K X) ≫ p X = 0) ∧
      ∀ (X : RightModule k C) (d : (freeCover k C).obj X ⟶ X),
        (valueAt k B).map (actMap K X - (bimoduleSum K).map d) ≫ s X +
          s ((freeCover k C).obj X) ≫ (valueAt k B).map (actMap K ((freeCover k C).obj X) -
            (bimoduleSum K).map (AugmentedResolution.step (freeCounit k C) d)) = 𝟙 _ := by
  obtain ⟨s, hnat, hact, hcomm⟩ := exists_split K B
  let ε (X : RightModule k C) : (freeCover k C).obj X ⟶ X :=
    AugmentedResolution.aug (freeCounit k C) X
  have hε {X Y : RightModule k C} (φ : X ⟶ Y) : (freeCover k C).map φ ≫ ε Y = ε X ≫ φ :=
    AugmentedResolution.map_comp_aug (freeCounit k C) φ
  refine ⟨s, fun X => s X ≫ (valueAt k B).map ((bimoduleSum K).map (ε X)),
    fun {X Y} φ => ?_, fun X => ?_, fun X => ?_, fun X d => ?_⟩
  · rw [← Category.assoc, hnat, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, hε, Functor.map_comp, Functor.map_comp]
  · show s X ≫ (valueAt k B).map (actMap K X - (bimoduleSum K).map (ε X)) + _ = _
    rw [Functor.map_sub, Preadditive.comp_sub, hact]
    exact sub_add_cancel _ _
  · show (valueAt k B).map (actMap K X - (bimoduleSum K).map (ε X)) ≫
      s X ≫ (valueAt k B).map ((bimoduleSum K).map (ε X)) = 0
    rw [Functor.map_sub, Preadditive.sub_comp, sub_eq_zero, ← Category.assoc, hcomm,
      ← Category.assoc, hnat, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hε]
    rfl
  · show (valueAt k B).map (actMap K X - (bimoduleSum K).map d) ≫ s X +
      s ((freeCover k C).obj X) ≫ (valueAt k B).map (actMap K ((freeCover k C).obj X) -
        (bimoduleSum K).map (ε ((freeCover k C).obj X) - (freeCover k C).map d)) = _
    rw [(bimoduleSum K).map_sub, Functor.map_sub, Functor.map_sub, Functor.map_sub,
      Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, hact, hnat]
    rw [show (valueAt k B).map (actMap K X) ≫ s X = s ((freeCover k C).obj X) ≫
      (valueAt k B).map ((bimoduleSum K).map (ε ((freeCover k C).obj X))) from hcomm X]
    abel

omit [HasFreeValues K] in
/-- At `B` the kernel of the projection to the tensor product is spanned by the relations. -/
theorem exact_map_tensorRel (M : RightModule k C) :
    ((ShortComplex.mk _ _ (tensorRel_comp_tensorProj K M)).map (valueAt k B)).Exact :=
  ((ShortComplex.exact_cokernel (tensorRel K M))).map (valueAt k B)

theorem exists_of_barDiff_eq_zero (M : RightModule k C) (n : ℕ)
    (z : (valueAt k B).obj ((bimoduleSum K).obj ((freeCover k C).obj
      (power (freeCover k C) M n))))
    (hz : (valueAt k B).map (barDiff K M n) z = 0) :
    ∃ w, (valueAt k B).map (barDiff K M (n + 1)) w = z := by
  obtain ⟨s, p, -, -, -, hs⟩ := exists_split_tensorRel K B
  refine ⟨s _ z, ?_⟩
  have h := ConcreteCategory.congr_hom
    (hs (power (freeCover k C) M n) (coverDiff M n)) z
  refine Eq.trans ?_ h
  refine Eq.symm ((congrArg₂ (· + ·) ((congrArg (s (power (freeCover k C) M n)) hz).trans
    (map_zero _)) rfl).trans (zero_add _))

end Contract

omit [HasFreeValues K] in
theorem bar_d_negSucc_succ (M : RightModule k C) (n : ℕ) :
    ((bar K).obj M).d (Int.negSucc (n + 1)) (Int.negSucc n) = barDiff K M (n + 1) :=
  CochainComplex.of_d (barObj K M) (barD K M) (Int.negSucc (n + 1))

omit [HasFreeValues K] in
theorem bar_d_negSucc_zero (M : RightModule k C) :
    ((bar K).obj M).d (Int.negSucc 0) 0 = barDiff K M 0 :=
  CochainComplex.of_d (barObj K M) (barD K M) (Int.negSucc 0)

/-- Away from degree zero the bar complex is exact. -/
theorem exactAt_bar (M : RightModule k C) {i : ℤ} (hi : i ≠ 0) : ((bar K).obj M).ExactAt i := by
  rcases lt_or_gt_of_ne hi with h | h
  swap
  · exact HomologicalComplex.ExactAt.of_isZero (isZero_bar_X K M h)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = Int.negSucc n := ⟨(-i - 1).toNat, by omega⟩
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' _ (Int.negSucc 1) (Int.negSucc 0) 0 (by simp) (by simp)]
    refine exact_of_evaluation fun B => (ShortComplex.moduleCat_exact_iff _).2 fun z hz => ?_
    obtain ⟨w, hw⟩ := exists_of_barDiff_eq_zero K B M 0 z
      ((ConcreteCategory.congr_hom
        (congrArg (valueAt k B).map (bar_d_negSucc_zero K M)) z).symm.trans
        hz)
    exact ⟨w, (ConcreteCategory.congr_hom (congrArg (valueAt k B).map
      (bar_d_negSucc_succ K M 0)) w).trans hw⟩
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' _ (Int.negSucc (n + 2)) (Int.negSucc (n + 1))
      (Int.negSucc n) (by simp) (by simp; omega)]
    refine exact_of_evaluation fun B => (ShortComplex.moduleCat_exact_iff _).2 fun z hz => ?_
    obtain ⟨w, hw⟩ := exists_of_barDiff_eq_zero K B M (n + 1) z
      ((ConcreteCategory.congr_hom
        (congrArg (valueAt k B).map (bar_d_negSucc_succ K M n)) z).symm.trans
        hz)
    exact ⟨w, (ConcreteCategory.congr_hom (congrArg (valueAt k B).map
      (bar_d_negSucc_succ K M (n + 1))) w).trans hw⟩

omit [HasFreeValues K] in
/-- **In degree zero the bar complex resolves the tensor product.** -/
theorem quasiIsoAt_zero_barToTensor (M : RightModule k C) :
    QuasiIsoAt ((barToTensor K).app M) 0 := by
  rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp),
    ShortComplex.quasiIso_iff_of_zeros']
  · have hf : ((barToTensor K).app M).f 0 = barProj K M ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 ((tensorWith K).obj M)).inv :=
      HomologicalComplex.mkHomToSingle_f (barProj K M) fun i hi => by
        obtain rfl : i = -1 := by
          have h : i + 1 = 0 := hi
          omega
        exact bar_d_comp_barProj K M
    refine ⟨?_, ?_⟩
    · refine ShortComplex.exact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 ((tensorWith K).obj M)).symm ?_ ?_)
        (ShortComplex.exact_cokernel (tensorRel K M))
      · exact (Category.id_comp _).trans
          ((bar_d_negSucc_zero K M).trans (Category.comp_id _).symm)
      · exact (Category.id_comp _).trans hf
    · show Epi (((barToTensor K).app M).f 0)
      rw [hf]
      have : Epi (barProj K M) := inferInstanceAs (Epi ((tensorProj K).app M))
      infer_instance
  · exact (isZero_bar_X K M zero_lt_one).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 ((tensorWith K).obj M) (-1)
      (by simp)).eq_of_src _ _
  · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 ((tensorWith K).obj M) 1
      (by simp)).eq_of_tgt _ _

omit [HasFreeValues K] in
/-- A bar complex exact away from degree zero resolves the tensor product. -/
theorem quasiIso_barToTensor_of_exactAt {M : RightModule k C}
    (h : ∀ i ≠ 0, ((bar K).obj M).ExactAt i) : QuasiIso ((barToTensor K).app M) := by
  refine ⟨fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    exact quasiIsoAt_zero_barToTensor K M
  · rw [quasiIsoAt_iff_exactAt _ _ (h i hi)]
    exact HomologicalComplex.exactAt_single_obj (up ℤ) 0 ((tensorWith K).obj M) i hi

/-- **The bar complex of a bimodule with free values resolves the tensor product.** -/
theorem quasiIso_barToTensor (M : RightModule k C) : QuasiIso ((barToTensor K).app M) :=
  quasiIso_barToTensor_of_exactAt K fun _ hi => exactAt_bar K M hi

end CategoryTheory.Linear.RightModule

namespace CategoryTheory.Linear.RightModule

section Field

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  (K : PreBimodule k C D) [IsLinearBimodule K] [HasFreeValues K]

/-- The tensor product with a bimodule with free values is exact. -/
theorem exact_map_tensorWith {S : ShortComplex (RightModule k C)} (hS : S.Exact) :
    (S.map (tensorWith K)).Exact := by
  refine exact_of_evaluation fun B => (ShortComplex.moduleCat_exact_iff _).2 fun t ht => ?_
  obtain ⟨s, p, hp, hsp, hrel, -⟩ := exists_split_tensorRel K B
  let π (X : RightModule k C) := (valueAt k B).map ((tensorProj K).app X)
  have hπ (X : RightModule k C) (z : (valueAt k B).obj ((bimoduleSum K).obj X)) :
      π X (p X z) = π X z := by
    have h := congrArg (π X) (ConcreteCategory.congr_hom (hsp X) z)
    change π X ((valueAt k B).map (tensorRel K X) (s X z) + p X z) = π X z at h
    rwa [map_add, show π X ((valueAt k B).map (tensorRel K X) (s X z)) = 0 from
      (ShortComplex.moduleCat_zero_apply
        ((ShortComplex.mk _ _ (tensorRel_comp_tensorProj K X)).map (valueAt k B)) _), zero_add] at h
  have hsurj : Function.Surjective (π S.X₂) :=
    (ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi ((valueAt k B).map _)))
  obtain ⟨z, rfl⟩ := hsurj t
  have h3 : π S.X₃ ((valueAt k B).map ((bimoduleSum K).map S.g) z) = 0 := by
    refine Eq.trans ?_ ht
    exact ConcreteCategory.congr_hom
      (congrArg (valueAt k B).map ((tensorProj K).naturality S.g)) z
  obtain ⟨r, hr⟩ := (ShortComplex.moduleCat_exact_iff _).1 (exact_map_tensorRel K B S.X₃) _ h3
  change (valueAt k B).map (tensorRel K S.X₃) r = _ at hr
  have hpz : (valueAt k B).map ((bimoduleSum K).map S.g) (p S.X₂ z) = 0 := by
    refine (ConcreteCategory.congr_hom (hp S.g) z).symm.trans ?_
    show p S.X₃ ((valueAt k B).map ((bimoduleSum K).map S.g) z) = 0
    rw [← hr]
    exact ConcreteCategory.congr_hom (hrel S.X₃) r
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((exact_map_familySum (fun A => K.obj (Opposite.op A)) hS).map (valueAt k B)) _ hpz
  refine ⟨π S.X₁ w, ?_⟩
  rw [← hπ S.X₂ z, ← hw]
  exact (ConcreteCategory.congr_hom
    (congrArg (valueAt k B).map ((tensorProj K).naturality S.f)) w).symm

instance : (tensorWith K).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS => exact_map_tensorWith K hS

instance : PreservesFiniteLimits (tensorWith K) :=
  (tensorWith K).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteColimits (tensorWith K) :=
  (tensorWith K).preservesFiniteColimits_of_preservesHomology

/-- Values detect isomorphisms. -/
theorem jointlyReflectIsomorphisms_valueAt :
    JointlyReflectIsomorphisms fun B : D => valueAt k B where
  isIso {X Y} f h := by
    have : ∀ B, IsIso (f.hom.app B) := h
    have : IsIso f.hom := NatIso.isIso_of_isIso_app _
    have : IsIso ((IsLinearCopresheaf k D).ι.map f) := ‹IsIso f.hom›
    exact isIso_of_reflects_iso f (IsLinearCopresheaf k D).ι

omit [HasFreeValues K] in
/-- Over a field the bar complex preserves monomorphisms. -/
instance preservesMonomorphisms_bar : (bar K).PreservesMonomorphisms where
  preserves {M N} f _ := by
    refine @HomologicalComplex.mono_of_mono_f _ _ _ _ _ _ _ _ fun q => ?_
    let G := bar K ⋙ HomologicalComplex.eval _ (up ℤ) q
    have : G.PreservesHomology := Functor.preservesHomology_of_map_exact _ fun S hS =>
      exact_map_bar_eval K hS q
    exact inferInstanceAs (Mono (G.map f))

/-- The augmentation is a quasi-isomorphism on every complex. -/
theorem quasiIso_totalisationMap_barToTensor (L : CochainComplex (RightModule k C) ℤ) :
    QuasiIso ((HomologicalComplex₂.totalisationMap (barToTensor K)).app L) := by
  exact HomologicalComplex₂.quasiIso_totalisationMap_app_of_jointlyReflect
    (jointlyReflectIsomorphisms_valueAt (k := k) (D := D)) (barToTensor K)
    (quasiIso_barToTensor K) L

variable [HasDerivedCategory (RightModule k C)] [HasDerivedCategory (RightModule k D)]

/-- **For free values the derived tensor product is the tensor product.** -/
def derivedTotalisationBarIso :
    HomologicalComplex₂.derivedTotalisation (bar K) (isInvertedBy_totalisation_bar K) ≅
      (tensorWith K).mapDerivedCategory :=
  HomologicalComplex₂.derivedTotalisationIsoMap (tensorWith K) (barToTensor K)
    (quasiIso_totalisationMap_barToTensor K) _

end Field

end CategoryTheory.Linear.RightModule

end
